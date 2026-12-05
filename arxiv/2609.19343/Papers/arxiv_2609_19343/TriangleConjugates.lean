module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmaya Karmarkar, Yves Lucet,
   "Computing the convex envelope of bivariate piecewise linear-quadratic functions in linear
   time", arXiv:2609.19343 (v1), https://arxiv.org/abs/2609.19343. Original paper copyright
   (c) 2026 Tanmaya Karmarkar, Yves Lucet, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19343.Preliminaries
public import Papers.arxiv_2609_19343.TriangleEnvelopes
public import Papers.arxiv_2609_19343.TwoConvexAndConjugates
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Convex.Join

/-!
# Conjugates of Bilinear Envelopes over Triangles (Appendix B)

Formalizes Appendix B (`\label{s:conjugate_formulae}`, lines 1049–1087) of Tanmaya Karmarkar and
Yves Lucet, *"Computing the convex envelope of bivariate piecewise linear-quadratic functions in
linear time"*, `arXiv:2609.19343v1` (`biconjugate.tex`):

- **Triangles with zero convex edges (Appendix B.1, lines 1052–1053)**:
  exact maximum-of-vertices formula for `(bilinearProd + charIndicator T)^*`
  (`fenchelConjugate_bilinearProd_triangleNoConvex`) together with the three unbounded polyhedral
  dual regions (`triangleNoConvexDualPiece`,
  `fenchelConjugate_bilinearProd_triangleNoConvex_subdivision`).
- **Triangles with one convex edge (Appendix B.2, lines 1055–1080)**:
  exact factorization as the maximum of the opposite-vertex conjugate and the convex-edge
  segment conjugate (`fenchelConjugate_bilinearProd_triangleOneConvex`), with parabolic vs.
  affine boundary separation governed by `oneConvexParabolaPoly`
  (`fenchelConjugate_bilinearProd_triangleOneConvex_parabola`).
- **Triangles with two convex edges (Appendix B.3, lines 1082–1086)**:
  exact reduction to the maximum of the two convex-edge segment conjugates for any triangle
  whose third edge has nonpositive slope (`fenchelConjugate_bilinearProd_triangleTwoConvex`).

## Main declarations

- `Papers.arxiv_2609_19343.fenchelConjugate_bilinearProd_segment_endpoints`.
- `Papers.arxiv_2609_19343.fenchelConjugate_bilinearProd_triangleNoConvex`,
  `Papers.arxiv_2609_19343.triangleNoConvexDualPiece`,
  `Papers.arxiv_2609_19343.fenchelConjugate_bilinearProd_triangleNoConvex_subdivision`.
- `Papers.arxiv_2609_19343.fenchelConjugate_bilinearProd_triangleOneConvex`,
  `Papers.arxiv_2609_19343.fenchelConjugate_bilinearProd_triangleOneConvex_parabola`.
- `Papers.arxiv_2609_19343.fenchelConjugate_bilinearProd_triangleTwoConvex_eq_max_segments`,
  `Papers.arxiv_2609_19343.fenchelConjugate_bilinearProd_triangleTwoConvex`,
  `Papers.arxiv_2609_19343.fenchelConjugate_bilinearProd_triangleThreeConvex_split`.

## Source correspondence

Anchored to Appendix B (`\label{s:conjugate_formulae}`,
lines 1049–1087) of `biconjugate.tex` (`arXiv:2609.19343v1`):

- Segment helper: `fenchelConjugate_bilinearProd_segment_endpoints`.
- Appendix B.1 (lines 1052–1053): `fenchelConjugate_bilinearProd_triangleNoConvex`,
  `triangleNoConvexDualPiece`, `fenchelConjugate_bilinearProd_triangleNoConvex_subdivision`.
- Appendix B.2 (lines 1055–1080): `fenchelConjugate_bilinearProd_triangleOneConvex`,
  `fenchelConjugate_bilinearProd_triangleOneConvex_parabola`.
- Appendix B.3 (lines 1082–1086):
  `fenchelConjugate_bilinearProd_triangleTwoConvex_eq_max_segments`,
  `fenchelConjugate_bilinearProd_triangleTwoConvex`, and Appendix A.4 split conjugate
  `fenchelConjugate_bilinearProd_triangleThreeConvex_split`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_19343

open Set VariationalAnalysis

private noncomputable def affPlanarTC (a b c : ℝ) : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ :=
  a • (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0).toContinuousAffineMap +
    b • (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) c

private lemma affPlanarTC_apply (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    affPlanarTC a b c x = a * x 0 + b * x 1 + c := rfl

private lemma mem_convexHull_triple_tc {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v₁ v₂ v₃ x : E} :
    x ∈ convexHull ℝ ({v₁, v₂, v₃} : Set E) ↔
      ∃ w₁ w₂ w₃ : ℝ, 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₁ + w₂ + w₃ = 1 ∧
        w₁ • v₁ + w₂ • v₂ + w₃ • v₃ = x := by
  rw [convexHull_insert (Set.insert_nonempty _ _), convexHull_pair, mem_convexJoin]
  constructor
  · rintro ⟨_, rfl, z, ⟨a₂, b₂, ha₂, hb₂, hab₂, rfl⟩, a₁, b₁, ha₁, hb₁, hab₁, rfl⟩
    refine ⟨a₁, b₁ * a₂, b₁ * b₂, ha₁, mul_nonneg hb₁ ha₂, mul_nonneg hb₁ hb₂, ?_, ?_⟩
    · linear_combination b₁ * hab₂ + hab₁
    · simp only [smul_add, mul_smul, add_assoc]
  · rintro ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hsum, rfl⟩
    rcases eq_or_lt_of_le (add_nonneg hw₂ hw₃) with h0 | hpos
    · have hw₂0 : w₂ = 0 := le_antisymm (by linarith) hw₂
      have hw₃0 : w₃ = 0 := le_antisymm (by linarith) hw₃
      have hw₁1 : w₁ = 1 := by linarith
      refine ⟨v₁, rfl, v₂, left_mem_segment ℝ v₂ v₃, 1, 0, zero_le_one, le_rfl, add_zero 1, ?_⟩
      simp [hw₁1, hw₂0, hw₃0]
    · refine ⟨v₁, rfl, (w₂ / (w₂ + w₃)) • v₂ + (w₃ / (w₂ + w₃)) • v₃,
        ⟨w₂ / (w₂ + w₃), w₃ / (w₂ + w₃), div_nonneg hw₂ hpos.le, div_nonneg hw₃ hpos.le,
          by rw [← add_div, div_self hpos.ne'], rfl⟩,
        w₁, w₂ + w₃, hw₁, hpos.le, by linarith, ?_⟩
      have hne : w₂ + w₃ ≠ 0 := hpos.ne'
      simp only [smul_add, smul_smul, mul_div_cancel₀ _ hne, add_assoc]

private lemma mem_convexHull_triple_ray_tc {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v₁ v₂ v₃ x : E} (hx : x ∈ convexHull ℝ ({v₁, v₂, v₃} : Set E)) :
    x = v₁ ∨ ∃ s a b : ℝ, 0 < s ∧ s ≤ 1 ∧ 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
      x = (1 - s) • v₁ + s • (a • v₂ + b • v₃) := by
  rcases mem_convexHull_triple_tc.mp hx with ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hsum, rfl⟩
  set s := w₂ + w₃
  by_cases hs0 : s = 0
  · left
    have hw₂0 : w₂ = 0 := le_antisymm (by linarith) hw₂
    have hw₃0 : w₃ = 0 := le_antisymm (by linarith) hw₃
    have hw₁1 : w₁ = 1 := by linarith
    simp [hw₁1, hw₂0, hw₃0]
  · right
    have hs_pos : 0 < s := lt_of_le_of_ne (add_nonneg hw₂ hw₃) (Ne.symm hs0)
    refine ⟨s, w₂ / s, w₃ / s, hs_pos, by linarith, div_nonneg hw₂ hs_pos.le,
      div_nonneg hw₃ hs_pos.le, by rw [← add_div, div_self hs_pos.ne'], ?_⟩
    have hw₁_eq : w₁ = 1 - s := by linarith
    simp only [hw₁_eq, smul_add, smul_smul, mul_div_cancel₀ _ hs_pos.ne', add_assoc]

private lemma segment_eq_setOf_line_Icc {m q : ℝ} {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u 1 = m * u 0 + q) (hv : v 1 = m * v 0 + q) :
    segment ℝ u v =
      {x : EuclideanSpace ℝ (Fin 2) | min (u 0) (v 0) ≤ x 0 ∧ x 0 ≤ max (u 0) (v 0) ∧
        x 1 = m * x 0 + q} := by
  ext x
  rw [segment_eq_image, Set.mem_image]
  simp only [Set.mem_Icc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hline : ((1 - t) • u + t • v) 1 = m * ((1 - t) • u + t • v) 0 + q := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [hu, hv]; ring
    have hx0 : ((1 - t) • u + t • v) 0 = (1 - t) * u 0 + t * v 0 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hx0]
    refine ⟨?_, ?_, hline⟩
    · nlinarith [min_le_left (u 0) (v 0), min_le_right (u 0) (v 0)]
    · nlinarith [le_max_left (u 0) (v 0), le_max_right (u 0) (v 0)]
  · rintro ⟨hmin, hmax, hx1⟩
    rcases lt_trichotomy (u 0) (v 0) with hlt | heq | hgt
    · have hu_min : min (u 0) (v 0) = u 0 := min_eq_left hlt.le
      have hv_max : max (u 0) (v 0) = v 0 := max_eq_right hlt.le
      rw [hu_min] at hmin; rw [hv_max] at hmax
      have hden_pos : 0 < v 0 - u 0 := sub_pos.mpr hlt
      let t : ℝ := (x 0 - u 0) / (v 0 - u 0)
      refine ⟨t, ⟨div_nonneg (by linarith) hden_pos.le,
        (div_le_one hden_pos).mpr (by linarith)⟩, ext_vec2 ?_ ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
        field_simp [hden_pos.ne']; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
        rw [hu, hv, hx1]; field_simp [hden_pos.ne']; ring
    · have hu_min : min (u 0) (v 0) = u 0 := by rw [heq, min_self]
      have hv_max : max (u 0) (v 0) = u 0 := by rw [heq, max_self]
      rw [hu_min] at hmin; rw [hv_max] at hmax
      have hx0 : x 0 = u 0 := le_antisymm hmax hmin
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ext_vec2 ?_ ?_⟩
      · simp [hx0]
      · simp [hx1, hx0, hu]
    · have hv_min : min (u 0) (v 0) = v 0 := min_eq_right hgt.le
      have hu_max : max (u 0) (v 0) = u 0 := max_eq_left hgt.le
      rw [hv_min] at hmin; rw [hu_max] at hmax
      have hden_pos : 0 < u 0 - v 0 := sub_pos.mpr hgt
      let t : ℝ := (u 0 - x 0) / (u 0 - v 0)
      refine ⟨t, ⟨div_nonneg (by linarith) hden_pos.le,
        (div_le_one hden_pos).mpr (by linarith)⟩, ext_vec2 ?_ ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
        field_simp [hden_pos.ne']; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
        rw [hu, hv, hx1]; field_simp [hden_pos.ne']; ring

/-- Exact conjugate of `bilinearProd + charIndicator (segment ℝ u v)` along any positive-slope
segment (`m > 0`) connecting `u` and `v` on $x_1 = m x_0 + q$, without coordinate ordering
assumptions. -/
theorem fenchelConjugate_bilinearProd_segment_endpoints {m q : ℝ}
    {u v : EuclideanSpace ℝ (Fin 2)} (hm : 0 < m)
    (hu : u 1 = m * u 0 + q) (hv : v 1 = m * v 0 + q) (s : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (bilinearProd x : EReal) + charIndicator (segment ℝ u v) x) s =
      ((let a := min (u 0) (v 0)
        let b := max (u 0) (v 0)
        if (s 0 + m * s 1 - q) / (2 * m) < a then
          s 0 * a + s 1 * (m * a + q) - a * (m * a + q)
        else if b < (s 0 + m * s 1 - q) / (2 * m) then
          s 0 * b + s 1 * (m * b + q) - b * (m * b + q)
        else
          bilinearEdgeConjParabolic m q s : ℝ) : EReal) := by
  rw [segment_eq_setOf_line_Icc hu hv]
  exact fenchelConjugate_bilinearProd_segment q hm min_le_max s

/-! ### 1. Appendix B.1: Triangle with No Convex Edges (lines 1052–1053) -/

section AppendixBNoConvex

/-- **Appendix B.1 (Triangle with no convex edges, lines 1052–1053)**: for a non-degenerate
triangle $T = \mathrm{conv}\{v_1, v_2, v_3\}$ having no strictly convex edges, the conjugate of
`bilinearProd + charIndicator T` at `s` equals the pointwise maximum of the three vertex
conjugates $s_0 v_{i,0} + s_1 v_{i,1} - v_{i,0} v_{i,1}$. -/
theorem fenchelConjugate_bilinearProd_triangleNoConvex
    {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)} (hdet : triangleDet v₁ v₂ v₃ ≠ 0)
    (h12 : (v₂ 0 - v₁ 0) * (v₂ 1 - v₁ 1) ≤ 0)
    (h23 : (v₃ 0 - v₂ 0) * (v₃ 1 - v₂ 1) ≤ 0)
    (h13 : (v₃ 0 - v₁ 0) * (v₃ 1 - v₁ 1) ≤ 0)
    (s : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (bilinearProd x : EReal) +
        charIndicator (convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2)))) x) s =
      ((max (s 0 * v₁ 0 + s 1 * v₁ 1 - v₁ 0 * v₁ 1)
        (max (s 0 * v₂ 0 + s 1 * v₂ 1 - v₂ 0 * v₂ 1)
          (s 0 * v₃ 0 + s 1 * v₃ 1 - v₃ 0 * v₃ 1)) : ℝ) : EReal) := by
  let T : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ ({v₁, v₂, v₃} : Set _)
  have henv := isConvexEnvelopeOn_triangleNoConvexEnv hdet h12 h23 h13
  let env := triangleNoConvexEnv v₁ v₂ v₃
  let c := triangleAffineC v₁ v₂ v₃
  have henv_v1 : env v₁ = v₁ 0 * v₁ 1 := by
    simpa [env, bilinearProd_apply] using triangleNoConvexEnv_vertex_one hdet
  have henv_v2 : env v₂ = v₂ 0 * v₂ 1 := by
    simpa [env, bilinearProd_apply] using triangleNoConvexEnv_vertex_two hdet
  have henv_v3 : env v₃ = v₃ 0 * v₃ 1 := by
    simpa [env, bilinearProd_apply] using triangleNoConvexEnv_vertex_three hdet
  rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm (iSup_le fun x ↦ ?_) ?_
  · by_cases hx : x ∈ T
    · rw [charIndicator_of_mem hx, add_zero, innerₗ_apply_apply, inner_vec2, bilinearProd_apply,
        ← EReal.coe_sub, EReal.coe_le_coe_iff]
      rcases mem_convexHull_triple_tc.mp hx with ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hsum, rfl⟩
      have hle_b := henv.le_of_mem hx
      rw [bilinearProd_apply] at hle_b
      have haff : env (w₁ • v₁ + w₂ • v₂ + w₃ • v₃) =
          w₁ * (v₁ 0 * v₁ 1) + w₂ * (v₂ 0 * v₂ 1) + w₃ * (v₃ 0 * v₃ 1) := by
        change triangleNoConvexEnv v₁ v₂ v₃ (w₁ • v₁ + w₂ • v₂ + w₃ • v₃) = _
        rw [triangleNoConvexEnv_apply]
        have he1 : triangleNoConvexEnv v₁ v₂ v₃ v₁ = v₁ 0 * v₁ 1 := henv_v1
        have he2 : triangleNoConvexEnv v₁ v₂ v₃ v₂ = v₂ 0 * v₂ 1 := henv_v2
        have he3 : triangleNoConvexEnv v₁ v₂ v₃ v₃ = v₃ 0 * v₃ 1 := henv_v3
        rw [triangleNoConvexEnv_apply] at he1 he2 he3
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination w₁ * he1 + w₂ * he2 + w₃ * he3 - c * hsum
      have hlin : (w₁ • v₁ + w₂ • v₂ + w₃ • v₃) 0 * s 0 +
          (w₁ • v₁ + w₂ • v₂ + w₃ • v₃) 1 * s 1 =
          w₁ * (s 0 * v₁ 0 + s 1 * v₁ 1) + w₂ * (s 0 * v₂ 0 + s 1 * v₂ 1) +
            w₃ * (s 0 * v₃ 0 + s 1 * v₃ 1) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      let M := max (s 0 * v₁ 0 + s 1 * v₁ 1 - v₁ 0 * v₁ 1)
        (max (s 0 * v₂ 0 + s 1 * v₂ 1 - v₂ 0 * v₂ 1) (s 0 * v₃ 0 + s 1 * v₃ 1 - v₃ 0 * v₃ 1))
      have hm1 : s 0 * v₁ 0 + s 1 * v₁ 1 - v₁ 0 * v₁ 1 ≤ M := le_max_left _ _
      have hm2 : s 0 * v₂ 0 + s 1 * v₂ 1 - v₂ 0 * v₂ 1 ≤ M :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hm3 : s 0 * v₃ 0 + s 1 * v₃ 1 - v₃ 0 * v₃ 1 ≤ M :=
        (le_max_right _ _).trans (le_max_right _ _)
      have h1m : w₁ * (s 0 * v₁ 0 + s 1 * v₁ 1 - v₁ 0 * v₁ 1) ≤ w₁ * M :=
        mul_le_mul_of_nonneg_left hm1 hw₁
      have h2m : w₂ * (s 0 * v₂ 0 + s 1 * v₂ 1 - v₂ 0 * v₂ 1) ≤ w₂ * M :=
        mul_le_mul_of_nonneg_left hm2 hw₂
      have h3m : w₃ * (s 0 * v₃ 0 + s 1 * v₃ 1 - v₃ 0 * v₃ 1) ≤ w₃ * M :=
        mul_le_mul_of_nonneg_left hm3 hw₃
      have hM_sum : w₁ * M + w₂ * M + w₃ * M = M := by linear_combination M * hsum
      change _ ≤ M
      have hle_b' : env (w₁ • v₁ + w₂ • v₂ + w₃ • v₃) ≤
          (w₁ • v₁ + w₂ • v₂ + w₃ • v₃) 0 * (w₁ • v₁ + w₂ • v₂ + w₃ • v₃) 1 := hle_b
      linarith
    · rw [charIndicator_of_notMem hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.sub_top]
      exact bot_le
  · have hv_le : ∀ v ∈ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2))),
        ((s 0 * v 0 + s 1 * v 1 - v 0 * v 1 : ℝ) : EReal) ≤
          ⨆ x, (((innerₗ (EuclideanSpace ℝ (Fin 2)) x s : ℝ) : EReal) -
            ((bilinearProd x : EReal) + charIndicator T x)) := fun v hv ↦ by
      refine le_trans ?_ (le_iSup (fun x ↦
        ((innerₗ (EuclideanSpace ℝ (Fin 2)) x s : ℝ) : EReal) -
          ((bilinearProd x : EReal) + charIndicator T x)) v)
      rw [charIndicator_of_mem (subset_convexHull ℝ _ hv), add_zero, innerₗ_apply_apply,
        inner_vec2, bilinearProd_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
    have h1 : ((s 0 * v₁ 0 + s 1 * v₁ 1 - v₁ 0 * v₁ 1 : ℝ) : EReal) ≤ _ :=
      hv_le v₁ (by simp)
    have h2 : ((s 0 * v₂ 0 + s 1 * v₂ 1 - v₂ 0 * v₂ 1 : ℝ) : EReal) ≤ _ :=
      hv_le v₂ (by simp)
    have h3 : ((s 0 * v₃ 0 + s 1 * v₃ 1 - v₃ 0 * v₃ 1 : ℝ) : EReal) ≤ _ :=
      hv_le v₃ (by simp)
    change ((max (s 0 * v₁ 0 + s 1 * v₁ 1 - v₁ 0 * v₁ 1)
        (max (s 0 * v₂ 0 + s 1 * v₂ 1 - v₂ 0 * v₂ 1)
          (s 0 * v₃ 0 + s 1 * v₃ 1 - v₃ 0 * v₃ 1)) : ℝ) : EReal) ≤ _
    dsimp only [T] at h1 h2 h3
    rcases max_cases (s 0 * v₁ 0 + s 1 * v₁ 1 - v₁ 0 * v₁ 1)
        (max (s 0 * v₂ 0 + s 1 * v₂ 1 - v₂ 0 * v₂ 1)
          (s 0 * v₃ 0 + s 1 * v₃ 1 - v₃ 0 * v₃ 1)) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]; exact h1
    · rw [hm]
      rcases max_cases (s 0 * v₂ 0 + s 1 * v₂ 1 - v₂ 0 * v₂ 1)
          (s 0 * v₃ 0 + s 1 * v₃ 1 - v₃ 0 * v₃ 1) with ⟨hm2, _⟩ | ⟨hm2, _⟩
      · rw [hm2]; exact h2
      · rw [hm2]; exact h3

/-- The unbounded polyhedral dual piece associated with vertex `i : Fin 3` of a triangle
`![v₁, v₂, v₃]`. -/
def triangleNoConvexDualPiece (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {s | ∀ j : Fin 3,
    s 0 * (v j) 0 + s 1 * (v j) 1 - (v j) 0 * (v j) 1 ≤
      s 0 * (v i) 0 + s 1 * (v i) 1 - (v i) 0 * (v i) 1}

theorem triangleNoConvexDualPiece_def (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    triangleNoConvexDualPiece v i = {s | ∀ j : Fin 3,
      s 0 * (v j) 0 + s 1 * (v j) 1 - (v j) 0 * (v j) 1 ≤
        s 0 * (v i) 0 + s 1 * (v i) 1 - (v i) 0 * (v i) 1} := (rfl)

@[simp, grind =]
theorem mem_triangleNoConvexDualPiece_iff {v : Fin 3 → EuclideanSpace ℝ (Fin 2)} {i : Fin 3}
    {s : EuclideanSpace ℝ (Fin 2)} :
    s ∈ triangleNoConvexDualPiece v i ↔ ∀ j : Fin 3,
      s 0 * (v j) 0 + s 1 * (v j) 1 - (v j) 0 * (v j) 1 ≤
        s 0 * (v i) 0 + s 1 * (v i) 1 - (v i) 0 * (v i) 1 := Iff.rfl

/-- **Appendix B.1 dual subdivision**: for a non-degenerate triangle with no convex edges, the
three sets `triangleNoConvexDualPiece ![v₁, v₂, v₃] i` are unbounded convex polyhedra covering
$\mathbb{R}^2$ on each of which `(bilinearProd + charIndicator T)^*` equals the vertex conjugate
$s_0 v_{i,0} + s_1 v_{i,1} - v_{i,0} v_{i,1}$. -/
theorem fenchelConjugate_bilinearProd_triangleNoConvex_subdivision
    {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)} (hdet : triangleDet v₁ v₂ v₃ ≠ 0)
    (h12 : (v₂ 0 - v₁ 0) * (v₂ 1 - v₁ 1) ≤ 0)
    (h23 : (v₃ 0 - v₂ 0) * (v₃ 1 - v₂ 1) ≤ 0)
    (h13 : (v₃ 0 - v₁ 0) * (v₃ 1 - v₁ 1) ≤ 0) :
    let v : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![v₁, v₂, v₃]
    let T : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ ({v₁, v₂, v₃} : Set _)
    (⋃ i : Fin 3, triangleNoConvexDualPiece v i) = Set.univ ∧
      (∀ i : Fin 3, TauCeti.IsConvexPolyhedron (triangleNoConvexDualPiece v i) ∧
        ¬ Bornology.IsBounded (triangleNoConvexDualPiece v i)) ∧
      (∀ i : Fin 3, ∀ s ∈ triangleNoConvexDualPiece v i,
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun x ↦ (bilinearProd x : EReal) + charIndicator T x) s =
          ((s 0 * (v i) 0 + s 1 * (v i) 1 - (v i) 0 * (v i) 1 : ℝ) : EReal)) := by
  intro v T
  have hcov : (⋃ i : Fin 3, triangleNoConvexDualPiece v i) = Set.univ := by
    ext s; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, mem_triangleNoConvexDualPiece_iff]
    let f : Fin 3 → ℝ := fun j ↦ s 0 * (v j) 0 + s 1 * (v j) 1 - (v j) 0 * (v j) 1
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    exact ⟨i, fun j ↦ hi j (Finset.mem_univ j)⟩
  have hpoly : ∀ i : Fin 3, TauCeti.IsConvexPolyhedron (triangleNoConvexDualPiece v i) := by
    intro i
    let g : Fin 3 → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ) := fun j ↦
      affPlanarTC ((v j) 0 - (v i) 0) ((v j) 1 - (v i) 1)
        ((v i) 0 * (v i) 1 - (v j) 0 * (v j) 1)
    convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
    ext s; simp only [mem_triangleNoConvexDualPiece_iff, Set.mem_ofPred_eq, g, affPlanarTC_apply]
    exact forall_congr' fun j ↦ by constructor <;> intro h <;> linarith
  have hunbdd : ∀ i : Fin 3, ¬ Bornology.IsBounded (triangleNoConvexDualPiece v i) := by
    intro i hb
    obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    let j₁ : Fin 3 := i + 1
    let j₂ : Fin 3 := i + 2
    let D : ℝ := ((v j₁) 0 - (v i) 0) * ((v j₂) 1 - (v i) 1) -
      ((v j₂) 0 - (v i) 0) * ((v j₁) 1 - (v i) 1)
    have hD_ne : D ≠ 0 := by
      have hid : D = triangleDet v₁ v₂ v₃ := by
        dsimp only [D]
        fin_cases i <;> simp [v, j₁, j₂, triangleDet_apply] <;> ring
      rw [hid]; exact hdet
    let dir : EuclideanSpace ℝ (Fin 2) :=
      vec2 (((v j₂) 1 - (v i) 1) * (-1) - ((v j₁) 1 - (v i) 1) * (-1))
           (-((v j₂) 0 - (v i) 0) * (-1) + ((v j₁) 0 - (v i) 0) * (-1))
    let dir' : EuclideanSpace ℝ (Fin 2) := (1 / D) • dir
    have hd1 : dir 0 * ((v j₁) 0 - (v i) 0) + dir 1 * ((v j₁) 1 - (v i) 1) = -D := by
      dsimp only [dir, D]; rw [vec2_zero, vec2_one]; ring
    have hd2 : dir 0 * ((v j₂) 0 - (v i) 0) + dir 1 * ((v j₂) 1 - (v i) 1) = -D := by
      dsimp only [dir, D]; rw [vec2_zero, vec2_one]; ring
    have hdot1 : dir' 0 * ((v j₁) 0 - (v i) 0) + dir' 1 * ((v j₁) 1 - (v i) 1) = -1 := by
      simp only [dir', PiLp.smul_apply, smul_eq_mul]
      rw [show (1 / D) * dir 0 * ((v j₁) 0 - (v i) 0) + (1 / D) * dir 1 * ((v j₁) 1 - (v i) 1) =
          (1 / D) * (dir 0 * ((v j₁) 0 - (v i) 0) + dir 1 * ((v j₁) 1 - (v i) 1)) by ring, hd1]
      field_simp [hD_ne]
    have hdot2 : dir' 0 * ((v j₂) 0 - (v i) 0) + dir' 1 * ((v j₂) 1 - (v i) 1) = -1 := by
      simp only [dir', PiLp.smul_apply, smul_eq_mul]
      rw [show (1 / D) * dir 0 * ((v j₂) 0 - (v i) 0) + (1 / D) * dir 1 * ((v j₂) 1 - (v i) 1) =
          (1 / D) * (dir 0 * ((v j₂) 0 - (v i) 0) + dir 1 * ((v j₂) 1 - (v i) 1)) by ring, hd2]
      field_simp [hD_ne]
    have hdir_ne : dir' ≠ 0 := fun h0 ↦ by rw [h0] at hdot1; simp at hdot1
    have hnorm_pos : 0 < ‖dir'‖ := norm_pos_iff.mpr hdir_ne
    let C₁ : ℝ := (v i) 0 * (v i) 1 - (v j₁) 0 * (v j₁) 1
    let C₂ : ℝ := (v i) 0 * (v i) 1 - (v j₂) 0 * (v j₂) 1
    let t : ℝ := (max R 0 + 1) / ‖dir'‖ + max |C₁| |C₂| + 1
    have ht_pos : 0 < t := by positivity
    let s : EuclideanSpace ℝ (Fin 2) := t • dir'
    have hs_mem : s ∈ triangleNoConvexDualPiece v i := by
      rw [mem_triangleNoConvexDualPiece_iff]
      intro j
      have hj_cases : j = i ∨ j = j₁ ∨ j = j₂ := by
        fin_cases i <;> fin_cases j <;> simp [j₁, j₂]
      rcases hj_cases with rfl | rfl | rfl
      · exact le_rfl
      · have hmul : s 0 * ((v j₁) 0 - (v i) 0) + s 1 * ((v j₁) 1 - (v i) 1) = -t := by
          simp only [s, PiLp.smul_apply, smul_eq_mul]
          linear_combination t * hdot1
        have hle_C1 : C₁ ≤ t := by
          have hdiv_nn : 0 ≤ (max R 0 + 1) / ‖dir'‖ := div_nonneg (by positivity) hnorm_pos.le
          have hc_le : C₁ ≤ max |C₁| |C₂| := (le_abs_self C₁).trans (le_max_left |C₁| |C₂|)
          dsimp only [t]; linarith
        have hdiff : s 0 * (v j₁) 0 + s 1 * (v j₁) 1 - (v j₁) 0 * (v j₁) 1 -
            (s 0 * (v i) 0 + s 1 * (v i) 1 - (v i) 0 * (v i) 1) =
            (s 0 * ((v j₁) 0 - (v i) 0) + s 1 * ((v j₁) 1 - (v i) 1)) + C₁ := by
          dsimp only [C₁]; ring
        rw [← sub_nonpos, hdiff, hmul]
        linarith
      · have hmul : s 0 * ((v j₂) 0 - (v i) 0) + s 1 * ((v j₂) 1 - (v i) 1) = -t := by
          simp only [s, PiLp.smul_apply, smul_eq_mul]
          linear_combination t * hdot2
        have hle_C2 : C₂ ≤ t := by
          have hdiv_nn : 0 ≤ (max R 0 + 1) / ‖dir'‖ := div_nonneg (by positivity) hnorm_pos.le
          have hc_le : C₂ ≤ max |C₁| |C₂| := (le_abs_self C₂).trans (le_max_right |C₁| |C₂|)
          dsimp only [t]; linarith
        have hdiff : s 0 * (v j₂) 0 + s 1 * (v j₂) 1 - (v j₂) 0 * (v j₂) 1 -
            (s 0 * (v i) 0 + s 1 * (v i) 1 - (v i) 0 * (v i) 1) =
            (s 0 * ((v j₂) 0 - (v i) 0) + s 1 * ((v j₂) 1 - (v i) 1)) + C₂ := by
          dsimp only [C₂]; ring
        rw [← sub_nonpos, hdiff, hmul]
        linarith
    have hball : ‖s‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hs_mem
    have hsnorm : ‖s‖ = t * ‖dir'‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    have ht_ge : (max R 0 + 1) / ‖dir'‖ ≤ t := by
      have hmc : 0 ≤ max |C₁| |C₂| := le_trans (abs_nonneg C₁) (le_max_left _ _)
      dsimp only [t]; linarith
    have hge : max R 0 + 1 ≤ t * ‖dir'‖ := (div_le_iff₀ hnorm_pos).mp ht_ge
    linarith [le_max_left R 0]
  refine ⟨hcov, fun i ↦ ⟨hpoly i, hunbdd i⟩, fun i s hs ↦ ?_⟩
  rw [fenchelConjugate_bilinearProd_triangleNoConvex hdet h12 h23 h13 s, EReal.coe_eq_coe_iff]
  rw [mem_triangleNoConvexDualPiece_iff] at hs
  have h0 : v 0 = v₁ := rfl
  have h1 : v 1 = v₂ := rfl
  have h2 : v 2 = v₃ := rfl
  have hs0 := h0 ▸ hs 0
  have hs1 := h1 ▸ hs 1
  have hs2 := h2 ▸ hs 2
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · rw [h0] at hs1 hs2 ⊢
    exact le_antisymm (max_le le_rfl (max_le hs1 hs2)) (le_max_left _ _)
  · rw [h1] at hs0 hs2 ⊢
    exact le_antisymm (max_le hs0 (max_le le_rfl hs2)) ((le_max_left _ _).trans (le_max_right _ _))
  · rw [h2] at hs0 hs1 ⊢
    exact le_antisymm (max_le hs0 (max_le hs1 le_rfl)) ((le_max_right _ _).trans (le_max_right _ _))

end AppendixBNoConvex

/-! ### 2. Appendix B.2: Triangle with One Convex Edge (lines 1055–1080) -/

section AppendixBOneConvex

/-- **Appendix B.2 (Triangle with one convex edge, lines 1055–1080)**: for a triangle
$T = \mathrm{conv}\{v_1, v_2, v_3\}$ with one strictly convex edge $[v_2, v_3]$ on $y = m x + q$
($m > 0$) opposite vertex $v_1$ and non-convex incident edges $[v_1, v_2], [v_1, v_3]$, the
conjugate of `bilinearProd + charIndicator T` at `s` equals the maximum of the vertex conjugate
at $v_1$ and the positive-slope segment conjugate along $[v_2, v_3]$. -/
theorem fenchelConjugate_bilinearProd_triangleOneConvex {m q : ℝ}
    {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)} (hm : 0 < m)
    (hv₂ : v₂ 1 = m * v₂ 0 + q) (hv₃ : v₃ 1 = m * v₃ 0 + q)
    (he₁₂ : (v₂ 0 - v₁ 0) * (v₂ 1 - v₁ 1) ≤ 0)
    (he₁₃ : (v₃ 0 - v₁ 0) * (v₃ 1 - v₁ 1) ≤ 0)
    (s : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (bilinearProd x : EReal) +
        charIndicator (convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2)))) x) s =
      ((let a := min (v₂ 0) (v₃ 0)
        let b := max (v₂ 0) (v₃ 0)
        let segConj :=
          if (s 0 + m * s 1 - q) / (2 * m) < a then
            s 0 * a + s 1 * (m * a + q) - a * (m * a + q)
          else if b < (s 0 + m * s 1 - q) / (2 * m) then
            s 0 * b + s 1 * (m * b + q) - b * (m * b + q)
          else
            bilinearEdgeConjParabolic m q s
        max (s 0 * v₁ 0 + s 1 * v₁ 1 - v₁ 0 * v₁ 1) segConj : ℝ) : EReal) := by
  let T : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ ({v₁, v₂, v₃} : Set _)
  have hseg_sub : segment ℝ v₂ v₃ ⊆ T := by
    rw [← convexHull_pair]
    exact convexHull_mono (by
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)
  have hseg_eq := fenchelConjugate_bilinearProd_segment_endpoints hm hv₂ hv₃ s
  let a := min (v₂ 0) (v₃ 0)
  let b := max (v₂ 0) (v₃ 0)
  let segConj : ℝ :=
    if (s 0 + m * s 1 - q) / (2 * m) < a then
      s 0 * a + s 1 * (m * a + q) - a * (m * a + q)
    else if b < (s 0 + m * s 1 - q) / (2 * m) then
      s 0 * b + s 1 * (m * b + q) - b * (m * b + q)
    else
      bilinearEdgeConjParabolic m q s
  change TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (bilinearProd x : EReal) + charIndicator T x) s =
      ((max (s 0 * v₁ 0 + s 1 * v₁ 1 - v₁ 0 * v₁ 1) segConj : ℝ) : EReal)
  have hv₁_le : ((s 0 * v₁ 0 + s 1 * v₁ 1 - v₁ 0 * v₁ 1 : ℝ) : EReal) ≤
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ (bilinearProd x : EReal) + charIndicator T x) s := by
    rw [TauCeti.fenchelConjugate_apply]
    refine le_trans ?_ (le_iSup (fun x ↦
      ((innerₗ (EuclideanSpace ℝ (Fin 2)) x s : ℝ) : EReal) -
        ((bilinearProd x : EReal) + charIndicator T x)) v₁)
    rw [charIndicator_of_mem (subset_convexHull ℝ _ (by simp)), add_zero, innerₗ_apply_apply,
      inner_vec2, bilinearProd_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith
  have hseg_le : (segConj : EReal) ≤
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ (bilinearProd x : EReal) + charIndicator T x) s := by
    rw [← hseg_eq]
    exact TauCeti.fenchelConjugate_antitone _ (fun x ↦ by
      by_cases hx : x ∈ segment ℝ v₂ v₃
      · rw [charIndicator_of_mem (hseg_sub hx), charIndicator_of_mem hx]
      · rw [charIndicator_of_notMem hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top) s
  refine le_antisymm ?_ ?_
  · rw [TauCeti.fenchelConjugate_apply]
    refine iSup_le fun x ↦ ?_
    by_cases hx : x ∈ T
    · rw [charIndicator_of_mem hx, add_zero, innerₗ_apply_apply, inner_vec2, bilinearProd_apply,
        ← EReal.coe_sub, EReal.coe_le_coe_iff]
      rcases mem_convexHull_triple_ray_tc hx with rfl | ⟨t, α, β, ht_pos, ht_le1, hα, hβ, hab, rfl⟩
      · exact (le_max_left _ _).trans_eq' (by ring)
      · let z : EuclideanSpace ℝ (Fin 2) := α • v₂ + β • v₃
        have hz_seg : z ∈ segment ℝ v₂ v₃ := ⟨α, β, hα, hβ, hab, rfl⟩
        have hz_edge_nonpos : (z 0 - v₁ 0) * (z 1 - v₁ 1) ≤ 0 := by
          have hident : (z 0 - v₁ 0) * (z 1 - v₁ 1) =
              α * ((v₂ 0 - v₁ 0) * (v₂ 1 - v₁ 1)) +
                β * ((v₃ 0 - v₁ 0) * (v₃ 1 - v₁ 1)) -
                α * β * m * (v₃ 0 - v₂ 0) ^ 2 := by
            have hβ_eq : β = 1 - α := by linarith
            simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            rw [hv₂, hv₃, hβ_eq]; ring
          have ht1 := mul_nonpos_of_nonneg_of_nonpos hα he₁₂
          have ht2 := mul_nonpos_of_nonneg_of_nonpos hβ he₁₃
          have ht3 : 0 ≤ α * β * m * (v₃ 0 - v₂ 0) ^ 2 :=
            mul_nonneg (mul_nonneg (mul_nonneg hα hβ) hm.le) (sq_nonneg _)
          linarith
        have hcomb := bilinearProd_combo v₁ z (a := 1 - t) (b := t) (by ring)
        have hprod_nonpos : (1 - t) * t * ((z 0 - v₁ 0) * (z 1 - v₁ 1)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) ht_pos.le) hz_edge_nonpos
        have hbil_ge : (1 - t) * bilinearProd v₁ + t * bilinearProd z ≤
            bilinearProd ((1 - t) • v₁ + t • z) := by linarith
        have hz_bound : z 0 * s 0 + z 1 * s 1 - z 0 * z 1 ≤ segConj := by
          have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
            (fun y ↦ (bilinearProd y : EReal) + charIndicator (segment ℝ v₂ v₃) y) z s
          rw [hseg_eq, charIndicator_of_mem hz_seg, add_zero, innerₗ_apply_apply, inner_vec2,
            bilinearProd_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsub
          exact hsub
        have hlin_comb : ((1 - t) • v₁ + t • z) 0 * s 0 + ((1 - t) • v₁ + t • z) 1 * s 1 -
            ((1 - t) • v₁ + t • z) 0 * ((1 - t) • v₁ + t • z) 1 ≤
            (1 - t) * (s 0 * v₁ 0 + s 1 * v₁ 1 - v₁ 0 * v₁ 1) +
              t * (z 0 * s 0 + z 1 * s 1 - z 0 * z 1) := by
          rw [bilinearProd_apply, bilinearProd_apply] at hbil_ge
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hbil_ge ⊢
          linarith
        have hle_max1 : s 0 * v₁ 0 + s 1 * v₁ 1 - v₁ 0 * v₁ 1 ≤
            max (s 0 * v₁ 0 + s 1 * v₁ 1 - v₁ 0 * v₁ 1) segConj := le_max_left _ _
        have hle_max2 : z 0 * s 0 + z 1 * s 1 - z 0 * z 1 ≤
            max (s 0 * v₁ 0 + s 1 * v₁ 1 - v₁ 0 * v₁ 1) segConj :=
          hz_bound.trans (le_max_right _ _)
        nlinarith [show (0 : ℝ) ≤ 1 - t by linarith]
    · rw [charIndicator_of_notMem hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.sub_top]
      exact bot_le
  · rcases max_cases (s 0 * v₁ 0 + s 1 * v₁ 1 - v₁ 0 * v₁ 1) segConj with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]; exact hv₁_le
    · rw [hm]; exact hseg_le

/-- **Appendix B.2 parabolic boundary trichotomy (lines 1058–1080)**:
on the vertex side $0 \le \mathrm{oneConvexParabolaPoly}(m, q, v_{1,0}, v_{1,1}, s)$, the
conjugate of `bilinearProd + charIndicator T` equals the vertex conjugate
$s_0 v_{1,0} + s_1 v_{1,1} - v_{1,0} v_{1,1}$; on the parabolic-edge side
$\mathrm{oneConvexParabolaPoly} \le 0$ within the active strip
$(s_0 + m s_1 - q)/(2 m) \in [\min(v_{2,0}, v_{3,0}), \max(v_{2,0}, v_{3,0})]$, it equals
`bilinearEdgeConjParabolic m q s`; and outside the active strip it equals the maximum of $v_1$
and the corresponding endpoint vertex conjugate (`v₂` or `v₃`). -/
theorem fenchelConjugate_bilinearProd_triangleOneConvex_parabola {m q : ℝ}
    {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)} (hm : 0 < m)
    (hv₂ : v₂ 1 = m * v₂ 0 + q) (hv₃ : v₃ 1 = m * v₃ 0 + q)
    (he₁₂ : (v₂ 0 - v₁ 0) * (v₂ 1 - v₁ 1) ≤ 0)
    (he₁₃ : (v₃ 0 - v₁ 0) * (v₃ 1 - v₁ 1) ≤ 0)
    (s : EuclideanSpace ℝ (Fin 2)) :
    let T := convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2)))
    let F_conj := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (bilinearProd x : EReal) + charIndicator T x) s
    let a := min (v₂ 0) (v₃ 0)
    let b := max (v₂ 0) (v₃ 0)
    (0 ≤ oneConvexParabolaPoly m q (v₁ 0) (v₁ 1) s →
      F_conj = ((s 0 * v₁ 0 + s 1 * v₁ 1 - v₁ 0 * v₁ 1 : ℝ) : EReal)) ∧
    (oneConvexParabolaPoly m q (v₁ 0) (v₁ 1) s ≤ 0 →
      a ≤ (s 0 + m * s 1 - q) / (2 * m) → (s 0 + m * s 1 - q) / (2 * m) ≤ b →
      F_conj = (bilinearEdgeConjParabolic m q s : EReal)) ∧
    ((s 0 + m * s 1 - q) / (2 * m) < a →
      F_conj = ((max (s 0 * v₁ 0 + s 1 * v₁ 1 - v₁ 0 * v₁ 1)
        (s 0 * a + s 1 * (m * a + q) - a * (m * a + q)) : ℝ) : EReal)) ∧
    (b < (s 0 + m * s 1 - q) / (2 * m) →
      F_conj = ((max (s 0 * v₁ 0 + s 1 * v₁ 1 - v₁ 0 * v₁ 1)
        (s 0 * b + s 1 * (m * b + q) - b * (m * b + q)) : ℝ) : EReal)) := by
  intro T F_conj a b
  have hmain := fenchelConjugate_bilinearProd_triangleOneConvex hm hv₂ hv₃ he₁₂ he₁₃ s
  refine ⟨fun hpoly ↦ ?_, fun hpoly hlo hhi ↦ ?_, fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have hle_v1 := (nonneg_oneConvexParabolaPoly_iff_le_vertex_conj v₁ s hm).mp hpoly
    have hseg_le_line :
        (if (s 0 + m * s 1 - q) / (2 * m) < a then
          s 0 * a + s 1 * (m * a + q) - a * (m * a + q)
        else if b < (s 0 + m * s 1 - q) / (2 * m) then
          s 0 * b + s 1 * (m * b + q) - b * (m * b + q)
        else bilinearEdgeConjParabolic m q s) ≤ bilinearEdgeConjParabolic m q s := by
      have hseg_mem_line :
          segment ℝ v₂ v₃ ⊆ {x : EuclideanSpace ℝ (Fin 2) | x 1 = m * x 0 + q} := by
        rw [segment_eq_setOf_line_Icc hv₂ hv₃]; exact fun _ hx ↦ hx.2.2
      have hle_fn :
          (fun x ↦ (bilinearProd x : EReal) +
            charIndicator {x : EuclideanSpace ℝ (Fin 2) | x 1 = m * x 0 + q} x) ≤
          (fun x ↦ (bilinearProd x : EReal) + charIndicator (segment ℝ v₂ v₃) x) := fun x ↦ by
        dsimp only
        by_cases hx : x ∈ segment ℝ v₂ v₃
        · rw [charIndicator_of_mem (hseg_mem_line hx), charIndicator_of_mem hx]
        · rw [charIndicator_of_notMem hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
          exact le_top
      have hcomp := TauCeti.fenchelConjugate_antitone (innerₗ (EuclideanSpace ℝ (Fin 2))) hle_fn s
      rw [fenchelConjugate_bilinearProd_segment_endpoints hm hv₂ hv₃ s,
        fenchelConjugate_bilinearProd_line q hm s, EReal.coe_le_coe_iff] at hcomp
      exact hcomp
    dsimp only [F_conj, T]
    rw [hmain, EReal.coe_eq_coe_iff]
    exact max_eq_left (hseg_le_line.trans hle_v1)
  · have hv1_le : s 0 * v₁ 0 + s 1 * v₁ 1 - v₁ 0 * v₁ 1 ≤ bilinearEdgeConjParabolic m q s := by
      rw [oneConvexParabolaPoly_eq_four_mul_sub q (v₁ 0) (v₁ 1) hm.ne'] at hpoly
      have h4m : 0 < 4 * m := by positivity
      linarith [nonpos_of_mul_nonpos_right hpoly h4m]
    have hnot_lt : ¬ (s 0 + m * s 1 - q) / (2 * m) < a := not_lt.mpr hlo
    have hnot_gt : ¬ b < (s 0 + m * s 1 - q) / (2 * m) := not_lt.mpr hhi
    dsimp only [F_conj, T]
    rw [hmain]; dsimp only
    rw [ite_eq_right hnot_lt, ite_eq_right hnot_gt, max_eq_right hv1_le]
  · dsimp only [F_conj, T]
    rw [hmain]; dsimp only; rw [ite_eq_left hlt]
  · dsimp only [F_conj, T]
    have hle_ab : a ≤ b := min_le_max
    rw [hmain]; dsimp only
    rw [ite_eq_right (not_lt.mpr (hle_ab.trans hgt.le)), ite_eq_left hgt]

end AppendixBOneConvex

/-! ### 3. Appendix B.3: Triangle with Two (and Split Three) Convex Edges (lines 1082–1086) -/

section AppendixBTwoConvex

/-- **Appendix B.3 segment reduction (lines 1082–1086)**: for any triangle
$T = \mathrm{conv}\{v_1, v_2, v_3\}$ whose opposite edge $[v_2, v_3]$ satisfies
$(v_{3,0} - v_{2,0})(v_{3,1} - v_{2,1}) \le 0$ (concave/affine opposite edge, covering in
particular every triangle with two strictly convex edges meeting at $v_1$), the conjugate of
`bilinearProd + charIndicator T` reduces to the maximum of the conjugates over the two edges
$[v_1, v_2]$ and $[v_1, v_3]$. -/
theorem fenchelConjugate_bilinearProd_triangleTwoConvex_eq_max_segments
    {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)}
    (h23 : (v₃ 0 - v₂ 0) * (v₃ 1 - v₂ 1) ≤ 0) (s : EuclideanSpace ℝ (Fin 2)) :
    let T := convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2)))
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (bilinearProd x : EReal) + charIndicator T x) s =
      max
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun x ↦ (bilinearProd x : EReal) + charIndicator (segment ℝ v₁ v₂) x) s)
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun x ↦ (bilinearProd x : EReal) + charIndicator (segment ℝ v₁ v₃) x) s) := by
  intro T
  have h12_sub : segment ℝ v₁ v₂ ⊆ T := by
    rw [← convexHull_pair]
    exact convexHull_mono (by
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)
  have h13_sub : segment ℝ v₁ v₃ ⊆ T := by
    rw [← convexHull_pair]
    exact convexHull_mono (by
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)
  have hmono12 : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (bilinearProd x : EReal) + charIndicator (segment ℝ v₁ v₂) x) s ≤
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ (bilinearProd x : EReal) + charIndicator T x) s :=
    TauCeti.fenchelConjugate_antitone _ (fun x ↦ by
      by_cases hx : x ∈ segment ℝ v₁ v₂
      · rw [charIndicator_of_mem (h12_sub hx), charIndicator_of_mem hx]
      · rw [charIndicator_of_notMem hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top) s
  have hmono13 : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (bilinearProd x : EReal) + charIndicator (segment ℝ v₁ v₃) x) s ≤
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ (bilinearProd x : EReal) + charIndicator T x) s :=
    TauCeti.fenchelConjugate_antitone _ (fun x ↦ by
      by_cases hx : x ∈ segment ℝ v₁ v₃
      · rw [charIndicator_of_mem (h13_sub hx), charIndicator_of_mem hx]
      · rw [charIndicator_of_notMem hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top) s
  refine le_antisymm ?_ (max_le hmono12 hmono13)
  rw [TauCeti.fenchelConjugate_apply]
  refine iSup_le fun x ↦ ?_
  by_cases hx : x ∈ T
  · rw [charIndicator_of_mem hx, add_zero, innerₗ_apply_apply, inner_vec2, bilinearProd_apply,
      ← EReal.coe_sub]
    rcases mem_convexHull_triple_ray_tc hx with hx_eq |
        ⟨t, a, b, ht_pos, ht_le1, ha, hb, hab, hx_eq⟩
    · rw [hx_eq]
      refine le_trans ?_ (le_max_left _ _)
      rw [TauCeti.fenchelConjugate_apply]
      refine le_trans ?_ (le_iSup (fun y ↦
        ((innerₗ (EuclideanSpace ℝ (Fin 2)) y s : ℝ) : EReal) -
          ((bilinearProd y : EReal) + charIndicator (segment ℝ v₁ v₂) y)) v₁)
      rw [charIndicator_of_mem (left_mem_segment ℝ v₁ v₂), add_zero, innerₗ_apply_apply,
        inner_vec2, bilinearProd_apply, ← EReal.coe_sub]
    · rw [hx_eq]
      let z₂ : EuclideanSpace ℝ (Fin 2) := (1 - t) • v₁ + t • v₂
      let z₃ : EuclideanSpace ℝ (Fin 2) := (1 - t) • v₁ + t • v₃
      have hz₂_seg : z₂ ∈ segment ℝ v₁ v₂ := ⟨1 - t, t, by linarith, ht_pos.le, by ring, rfl⟩
      have hz₃_seg : z₃ ∈ segment ℝ v₁ v₃ := ⟨1 - t, t, by linarith, ht_pos.le, by ring, rfl⟩
      have hx_comb : (1 - t) • v₁ + t • (a • v₂ + b • v₃) = a • z₂ + b • z₃ := by
        ext i; simp only [z₂, z₃, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination -(v₁ i * (1 - t)) * hab
      have hz_slope : (z₃ 0 - z₂ 0) * (z₃ 1 - z₂ 1) ≤ 0 := by
        have hid : (z₃ 0 - z₂ 0) * (z₃ 1 - z₂ 1) =
            t ^ 2 * ((v₃ 0 - v₂ 0) * (v₃ 1 - v₂ 1)) := by
          simp only [z₂, z₃, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hid]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) h23
      have hcomb := bilinearProd_combo z₂ z₃ hab
      have hprod_nonpos : a * b * ((z₃ 0 - z₂ 0) * (z₃ 1 - z₂ 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hb) hz_slope
      have hbil_ge :
          a * bilinearProd z₂ + b * bilinearProd z₃ ≤ bilinearProd (a • z₂ + b • z₃) := by
        linarith
      have hobj_le : (((a • z₂ + b • z₃) 0 * s 0 + (a • z₂ + b • z₃) 1 * s 1 -
          (a • z₂ + b • z₃) 0 * (a • z₂ + b • z₃) 1 : ℝ) : EReal) ≤
          ((a * (z₂ 0 * s 0 + z₂ 1 * s 1 - z₂ 0 * z₂ 1) +
            b * (z₃ 0 * s 0 + z₃ 1 * s 1 - z₃ 0 * z₃ 1) : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff]
        rw [bilinearProd_apply, bilinearProd_apply, bilinearProd_apply] at hbil_ge
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hbil_ge ⊢
        linarith
      have hz₂_le := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun y ↦ (bilinearProd y : EReal) + charIndicator (segment ℝ v₁ v₂) y) z₂ s
      have hz₃_le := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun y ↦ (bilinearProd y : EReal) + charIndicator (segment ℝ v₁ v₃) y) z₃ s
      rw [charIndicator_of_mem hz₂_seg, add_zero, innerₗ_apply_apply, inner_vec2,
        bilinearProd_apply, ← EReal.coe_sub] at hz₂_le
      rw [charIndicator_of_mem hz₃_seg, add_zero, innerₗ_apply_apply, inner_vec2,
        bilinearProd_apply, ← EReal.coe_sub] at hz₃_le
      set C₂ := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun y ↦ (bilinearProd y : EReal) + charIndicator (segment ℝ v₁ v₂) y) s
      set C₃ := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun y ↦ (bilinearProd y : EReal) + charIndicator (segment ℝ v₁ v₃) y) s
      have hM_ne_bot : max C₂ C₃ ≠ ⊥ := by
        intro hbot
        have h1 : C₂ = ⊥ := le_bot_iff.mp ((le_max_left C₂ C₃).trans_eq hbot)
        rw [h1] at hz₂_le; exact EReal.coe_ne_bot _ (le_bot_iff.mp hz₂_le)
      have hM_ne_top_or : max C₂ C₃ = ⊤ ∨ ∃ M : ℝ, max C₂ C₃ = (M : EReal) := by
        rcases eq_or_ne (max C₂ C₃) ⊤ with htop | hntop
        · exact Or.inl htop
        · exact Or.inr ⟨(max C₂ C₃).toReal, (EReal.coe_toReal hntop hM_ne_bot).symm⟩
      rcases hM_ne_top_or with htop | ⟨M, hM⟩
      · rw [htop]; exact le_top
      · have hle2 : ((z₂ 0 * s 0 + z₂ 1 * s 1 - z₂ 0 * z₂ 1 : ℝ) : EReal) ≤ (M : EReal) :=
          hz₂_le.trans ((le_max_left C₂ C₃).trans_eq hM)
        have hle3 : ((z₃ 0 * s 0 + z₃ 1 * s 1 - z₃ 0 * z₃ 1 : ℝ) : EReal) ≤ (M : EReal) :=
          hz₃_le.trans ((le_max_right C₂ C₃).trans_eq hM)
        rw [EReal.coe_le_coe_iff] at hle2 hle3
        rw [hx_comb]
        refine hobj_le.trans ?_
        rw [hM, EReal.coe_le_coe_iff]
        have h2m := mul_le_mul_of_nonneg_left hle2 ha
        have h3m := mul_le_mul_of_nonneg_left hle3 hb
        have hsum : a * M + b * M = M := by linear_combination M * hab
        linarith
  · rw [charIndicator_of_notMem hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.sub_top]
    exact bot_le

/-- **Appendix B.3 (Triangle with two convex edges, lines 1082–1086)**: when two convex edges
$y = m_h x + q_h$ (`[v₁, v₂]`, $m_h > 0$) and $y = m_w x + q_w$ (`[v₁, v₃]`, $m_w > 0$) meet at
$v_1$ and the opposite edge $[v_2, v_3]$ has nonpositive slope
$(v_{3,0} - v_{2,0})(v_{3,1} - v_{2,1}) \le 0$, the conjugate `(bilinearProd + charIndicator T)^*`
equals the maximum of the two positive-slope segment conjugates (`bilinearEdgeConjParabolic m_h q_h`
and `bilinearEdgeConjParabolic m_w q_w` in their active strips, and vertex linear conjugates
outside). -/
theorem fenchelConjugate_bilinearProd_triangleTwoConvex
    {m_h q_h m_w q_w : ℝ} {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)}
    (hm_h : 0 < m_h) (hm_w : 0 < m_w)
    (hv₁_h : v₁ 1 = m_h * v₁ 0 + q_h) (hv₂_h : v₂ 1 = m_h * v₂ 0 + q_h)
    (hv₁_w : v₁ 1 = m_w * v₁ 0 + q_w) (hv₃_w : v₃ 1 = m_w * v₃ 0 + q_w)
    (h23 : (v₃ 0 - v₂ 0) * (v₃ 1 - v₂ 1) ≤ 0)
    (s : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (bilinearProd x : EReal) +
        charIndicator (convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2)))) x) s =
      ((let a₁ := min (v₁ 0) (v₂ 0)
        let b₁ := max (v₁ 0) (v₂ 0)
        let seg₁ :=
          if (s 0 + m_h * s 1 - q_h) / (2 * m_h) < a₁ then
            s 0 * a₁ + s 1 * (m_h * a₁ + q_h) - a₁ * (m_h * a₁ + q_h)
          else if b₁ < (s 0 + m_h * s 1 - q_h) / (2 * m_h) then
            s 0 * b₁ + s 1 * (m_h * b₁ + q_h) - b₁ * (m_h * b₁ + q_h)
          else
            bilinearEdgeConjParabolic m_h q_h s
        let a₂ := min (v₁ 0) (v₃ 0)
        let b₂ := max (v₁ 0) (v₃ 0)
        let seg₂ :=
          if (s 0 + m_w * s 1 - q_w) / (2 * m_w) < a₂ then
            s 0 * a₂ + s 1 * (m_w * a₂ + q_w) - a₂ * (m_w * a₂ + q_w)
          else if b₂ < (s 0 + m_w * s 1 - q_w) / (2 * m_w) then
            s 0 * b₂ + s 1 * (m_w * b₂ + q_w) - b₂ * (m_w * b₂ + q_w)
          else
            bilinearEdgeConjParabolic m_w q_w s
        max seg₁ seg₂ : ℝ) : EReal) := by
  rw [fenchelConjugate_bilinearProd_triangleTwoConvex_eq_max_segments h23 s,
    fenchelConjugate_bilinearProd_segment_endpoints hm_h hv₁_h hv₂_h s,
    fenchelConjugate_bilinearProd_segment_endpoints hm_w hv₁_w hv₃_w s]
  rfl

/-- **Three-convex-edge triangle horizontal split conjugate (Appendix A.4 & B.3)**: splitting a
three-convex-edge triangle $T = \mathrm{conv}\{v_1, v_2, v_3\}$ ($v_{1,0} < v_{2,0} < v_{3,0}$,
$v_{1,1} < v_{2,1} < v_{3,1}$) along the horizontal segment through $v_2$ and
$v^\star = \mathrm{horizSplitPoint}\; v_1\; v_2\; v_3$ expresses
`(bilinearProd + charIndicator T)^*` as the maximum of the conjugates over the two resulting
two-convex-edge subtriangles. -/
theorem fenchelConjugate_bilinearProd_triangleThreeConvex_split
    {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)}
    (hx₁₂ : v₁ 0 < v₂ 0) (hx₂₃ : v₂ 0 < v₃ 0)
    (hy₁₂ : v₁ 1 < v₂ 1) (hy₂₃ : v₂ 1 < v₃ 1)
    (s : EuclideanSpace ℝ (Fin 2)) :
    let v_star := horizSplitPoint v₁ v₂ v₃
    let T := convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2)))
    let T₁ := convexHull ℝ ({v₁, v₂, v_star} : Set (EuclideanSpace ℝ (Fin 2)))
    let T₂ := convexHull ℝ ({v₃, v₂, v_star} : Set (EuclideanSpace ℝ (Fin 2)))
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (bilinearProd x : EReal) + charIndicator T x) s =
      max
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun x ↦ (bilinearProd x : EReal) + charIndicator T₁ x) s)
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun x ↦ (bilinearProd x : EReal) + charIndicator T₂ x) s) ∧
      StrictConvexOn ℝ (segment ℝ v₁ v₂) bilinearProd ∧
      StrictConvexOn ℝ (segment ℝ v₁ v_star) bilinearProd ∧
      StrictConvexOn ℝ (segment ℝ v₂ v₃) bilinearProd ∧
      StrictConvexOn ℝ (segment ℝ v_star v₃) bilinearProd ∧
      ConcaveOn ℝ (segment ℝ v₂ v_star) bilinearProd := by
  intro v_star T T₁ T₂
  have hunion : T = T₁ ∪ T₂ := by
    have hu := convexHull_eq_union_horizSplitPoint hy₁₂.le hy₂₃.le (hy₁₂.trans hy₂₃)
    have hset : ({v₂, v_star, v₃} : Set (EuclideanSpace ℝ (Fin 2))) = {v₃, v₂, v_star} := by
      ext z; simp [or_comm, or_left_comm]
    dsimp only [T, T₁, T₂, v_star]
    rw [← hset]
    exact hu
  have h1 : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (bilinearProd x : EReal) + charIndicator T₁ x) s ≤
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ (bilinearProd x : EReal) + charIndicator T x) s :=
    TauCeti.fenchelConjugate_antitone _ (fun x ↦ by
      by_cases hx : x ∈ T₁
      · rw [charIndicator_of_mem (hunion ▸ Set.mem_union_left T₂ hx), charIndicator_of_mem hx]
      · rw [charIndicator_of_notMem hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top) s
  have h2 : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (bilinearProd x : EReal) + charIndicator T₂ x) s ≤
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ (bilinearProd x : EReal) + charIndicator T x) s :=
    TauCeti.fenchelConjugate_antitone _ (fun x ↦ by
      by_cases hx : x ∈ T₂
      · rw [charIndicator_of_mem (hunion ▸ Set.mem_union_right T₁ hx), charIndicator_of_mem hx]
      · rw [charIndicator_of_notMem hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top) s
  refine ⟨le_antisymm ?_ (max_le h1 h2),
    strictConvexOn_subedges_horizSplitPoint hx₁₂ hx₂₃ hy₁₂ hy₂₃⟩
  rw [TauCeti.fenchelConjugate_apply]
  refine iSup_le fun x ↦ ?_
  by_cases hx : x ∈ T
  · rw [hunion] at hx
    rcases hx with hx1 | hx2
    · refine le_trans ?_ (le_max_left _ _)
      rw [TauCeti.fenchelConjugate_apply]
      refine le_trans ?_ (le_iSup (fun y ↦
        ((innerₗ (EuclideanSpace ℝ (Fin 2)) y s : ℝ) : EReal) -
          ((bilinearProd y : EReal) + charIndicator T₁ y)) x)
      rw [charIndicator_of_mem (hunion ▸ Set.mem_union_left T₂ hx1), charIndicator_of_mem hx1]
    · refine le_trans ?_ (le_max_right _ _)
      rw [TauCeti.fenchelConjugate_apply]
      refine le_trans ?_ (le_iSup (fun y ↦
        ((innerₗ (EuclideanSpace ℝ (Fin 2)) y s : ℝ) : EReal) -
          ((bilinearProd y : EReal) + charIndicator T₂ y)) x)
      rw [charIndicator_of_mem (hunion ▸ Set.mem_union_right T₁ hx2), charIndicator_of_mem hx2]
  · rw [charIndicator_of_notMem hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.sub_top]
    exact bot_le

end AppendixBTwoConvex

end Papers.arxiv_2609_19343

end
