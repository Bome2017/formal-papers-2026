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


public import Papers.arxiv_2603_28822.TriangleIdentities
import Mathlib.Geometry.Euclidean.Volume.Basic

/-!
# Orthic Triangle Identities, Circumcircle, Area Ratios, and Inradius

Proves the orthic-triangle identities needed for Sections 5.1 and Polar Circles of
`arXiv:2603.28822v1` under standard Lean axioms:
- Orthogonality and circumsphere (`ninePointCircle`, radius `R / 2`) of the orthic triangle
- Lemma 5.1 (`eq:5.3`), Corollaries 5.5 (`eq:5.4`) and 5.6 (`eq:5.5`, repaired denominator)
- Interior angles of the orthic triangle in acute and obtuse triangles
- Triangle identity `cos A + cos B + cos C = 1 + r / R` (`eq:5.8`) and orthic inradius
  `(R^2 - |OH|^2)/(4R)` (`eq:5.9c`) for acute triangles.

## Main declarations

* `dist_orthocenter_altitudeFoot_mul`: Lemma 5.1 (`eq:5.3`)
* `prod_dist_orthocenter`: Corollary 5.5 (`eq:5.4`)
* `area_div_orthic_area_repaired`: Corollary 5.6 (`eq:5.5`, repaired denominator)
* `orthicTriangle`, `orthic_circumcenter`, `orthic_circumradius`, `orthic_inradius_acute`

## Source correspondence

* `main.tex` (`arXiv:2603.28822v1`):
  Lemma `lemm:5.1` (`eq:5.3`), Corollaries `cor:5.5` (`eq:5.4`) and `cor:5.6` (`eq:5.5`), and
  Equations `eq:5.8`--`eq:5.9`.

## Formalization Notes

* Corollary `cor:5.6` (`eq:5.5`): for an obtuse oblique triangle, `R^2 - |OH|^2 < 0`, so the
  positive ratio of triangle areas equals `4R^2 / |R^2 - |OH|^2|` (repaired here; counterexample
  in `ErrataWitnesses.lean`).
-/

public section

namespace Papers.arxiv_2603_28822

open Matrix EuclideanGeometry InnerProductSpace Real
open scoped RealInnerProductSpace

section OrthicIdentities

/-- Cosine of interior angle at `i` is nonzero whenever `T` is oblique. -/
theorem cos_interiorAngle_ne_zero_of_oblique {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) (i : Fin 3) : Real.cos (interiorAngle T i) ≠ 0 := by
  rw [isObliqueTriangle_iff] at hob
  intro hcos
  exact hob i ((cos_eq_zero_iff_eq_pi_div_two (interiorAngle_pos T i)
    (interiorAngle_lt_pi T i)).mp hcos)

/-- Orthocenter is distinct from every vertex of an oblique triangle. -/
theorem orthocenter_ne_vertex_of_oblique {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) (i : Fin 3) : T.orthocenter ≠ T.points i := by
  have hd := dist_vertex_orthocenter_eq T i
  have hR := circumradius_pos T
  have hc := cos_interiorAngle_ne_zero_of_oblique hob i
  have hpos : 0 < dist (T.points i) T.orthocenter := by
    rw [hd]
    exact mul_pos (mul_pos (by norm_num) hR) (abs_pos.mpr hc)
  exact (dist_pos.mp hpos).symm

/-- Vector from `H_i` to `H` is orthogonal to `sideline T i`. -/
theorem orthocenter_sub_altitudeFoot_isOrtho (T : Affine.Triangle ℝ Plane)
    {i j : Fin 3} (hij : i ≠ j) :
    ⟪T.orthocenter - T.altitudeFoot i, T.points j - T.altitudeFoot i⟫ = 0 := by
  have h1 : ⟪T.points i - T.altitudeFoot i, T.points j - T.altitudeFoot i⟫ = 0 := by
    rw [real_inner_comm]
    simpa [vsub_eq_sub] using T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hij
  have hmem_orth : T.orthocenter -ᵥ T.points i ∈ (T.altitude i).direction :=
    AffineSubspace.vsub_mem_direction T.orthocenter_mem_altitude (T.mem_altitude i)
  have hmem_foot : T.points j -ᵥ T.altitudeFoot i ∈ vectorSpan ℝ (T.points '' {i}ᶜ) := by
    rw [← Affine.Simplex.range_faceOpposite_points, ← direction_affineSpan]
    refine AffineSubspace.vsub_mem_direction ?_ (T.altitudeFoot_mem_affineSpan_faceOpposite i)
    refine subset_affineSpan ℝ _ ?_
    rw [Affine.Simplex.range_faceOpposite_points]
    exact ⟨j, hij.symm, rfl⟩
  have h2 : ⟪T.orthocenter - T.points i, T.points j - T.altitudeFoot i⟫ = 0 := by
    rw [real_inner_comm]
    simpa [vsub_eq_sub] using
      (T.vectorSpan_isOrtho_altitude_direction i).symm hmem_orth _ hmem_foot
  calc ⟪T.orthocenter - T.altitudeFoot i, T.points j - T.altitudeFoot i⟫
      = ⟪(T.orthocenter - T.points i) + (T.points i - T.altitudeFoot i),
          T.points j - T.altitudeFoot i⟫ := by simp
    _ = ⟪T.orthocenter - T.points i, T.points j - T.altitudeFoot i⟫ +
          ⟪T.points i - T.altitudeFoot i, T.points j - T.altitudeFoot i⟫ :=
        inner_add_left _ _ _
    _ = 0 := by rw [h2, h1, add_zero]

/-- `T.altitudeFoot i` lies at distance `R / 2` from `ninePointCenter T`. -/
theorem dist_altitudeFoot_ninePointCenter (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    dist (T.altitudeFoot i) (ninePointCenter T) = T.circumradius / 2 := by
  have hmem := T.altitudeFoot_mem_ninePointCircle i
  rw [EuclideanGeometry.mem_sphere, Affine.Simplex.ninePointCircle_radius,
    ← ninePointCenter_eq_ninePointCircle_center] at hmem
  simpa [Nat.cast_ofNat] using hmem

/-- Power of the orthocenter with respect to the circumcircle:
`⟪T.points i - T.orthocenter, T.orthocenter - T.altitudeFoot i⟫ =
(T.circumradius ^ 2 - dist T.circumcenter T.orthocenter ^ 2) / 2`. -/
theorem inner_vertex_sub_orthocenter_orthocenter_sub_foot (T : Affine.Triangle ℝ Plane)
    (i : Fin 3) :
    ⟪T.points i - T.orthocenter, T.orthocenter - T.altitudeFoot i⟫ =
      (T.circumradius ^ 2 - dist T.circumcenter T.orthocenter ^ 2) / 2 := by
  let j : Fin 3 := match i with | 0 => 1 | 1 => 2 | 2 => 0
  let k : Fin 3 := match i with | 0 => 2 | 1 => 0 | 2 => 1
  have hij : i ≠ j := by fin_cases i <;> decide
  have hik : i ≠ k := by fin_cases i <;> decide
  let O := T.circumcenter
  let R := T.circumradius
  let H := T.orthocenter
  let F := T.altitudeFoot i
  let A := T.points i
  let B := T.points j
  let C := T.points k
  let a := A - O
  let b := B - O
  let c := C - O
  have hb : ⟪b, b⟫ = R ^ 2 := inner_vertex_sub_circumcenter_self T j
  have hc : ⟪c, c⟫ = R ^ 2 := inner_vertex_sub_circumcenter_self T k
  have hHO : H - O = a + b + c := by
    have hs := orthocenter_sub_circumcenter_eq T
    fin_cases i
    · change H - O = (T.points 0 - O) + (T.points 1 - O) + (T.points 2 - O)
      exact hs
    · change H - O = (T.points 1 - O) + (T.points 2 - O) + (T.points 0 - O)
      rw [hs]; abel
    · change H - O = (T.points 2 - O) + (T.points 0 - O) + (T.points 1 - O)
      rw [hs]; abel
  have hAH : A - H = -(b + c) := by
    calc A - H = (A - O) - (H - O) := by abel
      _ = a - (a + b + c) := by rw [hHO]
      _ = -(b + c) := by abel
  have hF_affine : ∃ t : ℝ, F - O = (1 - t) • b + t • c := by
    have hf := T.altitudeFoot_mem_affineSpan_faceOpposite i
    have hset : Set.range (T.faceOpposite i).points = ({B, C} : Set Plane) := by
      rw [Affine.Simplex.range_faceOpposite_points]
      ext p
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
      constructor
      · rintro ⟨m, hm, rfl⟩
        rcases eq_or_ne m j with rfl | hmj
        · left; rfl
        · have hmk : m = k := by
            rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl <;>
            rcases (show m = 0 ∨ m = 1 ∨ m = 2 by fin_cases m <;> simp) with rfl | rfl | rfl <;>
            simp_all [j, k]
          right; rw [hmk]
      · rintro (rfl | rfl)
        · exact ⟨j, hij.symm, rfl⟩
        · exact ⟨k, hik.symm, rfl⟩
    rw [hset] at hf
    change F ∈ line[ℝ, B, C] at hf
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hf
    obtain ⟨t, ht⟩ := hf
    refine ⟨t, ?_⟩
    rw [← ht, AffineMap.lineMap_apply_module]
    ext m
    simp only [b, c, B, C, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  obtain ⟨t, htF⟩ := hF_affine
  have hHF : H - F = a + t • b + (1 - t) • c := by
    calc H - F = (H - O) - (F - O) := by abel
      _ = (a + b + c) - ((1 - t) • b + t • c) := by rw [hHO, htF]
      _ = a + t • b + (1 - t) • c := by
          ext m; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hHO_sq : dist O H ^ 2 =
      3 * R ^ 2 + 2 * (⟪a, b⟫ + ⟪a, c⟫ + ⟪b, c⟫) := by
    have ha : ⟪a, a⟫ = R ^ 2 := inner_vertex_sub_circumcenter_self T i
    rw [dist_comm, dist_eq_norm, ← real_inner_self_eq_norm_sq, hHO]
    simp only [inner_add_left, inner_add_right, ha, hb, hc, real_inner_comm b a,
      real_inner_comm c a, real_inner_comm c b]
    ring
  rw [hAH, hHF, hHO_sq]
  simp only [inner_neg_left, inner_add_left, inner_add_right, inner_smul_right, hb, hc,
    real_inner_comm b a, real_inner_comm c a, real_inner_comm c b]
  ring

/-- Lemma `lemm:5.1` (`eq:5.3`): `|A_i H| * |H H_i| = (1/2) * |R^2 - |OH|^2|`. -/
theorem dist_orthocenter_altitudeFoot_mul (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    dist (T.points i) T.orthocenter * dist T.orthocenter (T.altitudeFoot i) =
      |T.circumradius ^ 2 - dist T.circumcenter T.orthocenter ^ 2| / 2 := by
  let H := T.orthocenter
  let F := T.altitudeFoot i
  let A := T.points i
  have hAF_ne : A - F ≠ 0 := fun h ↦ T.ne_altitudeFoot i (sub_eq_zero.mp h)
  have hcol : ∃ c : ℝ, F - H = c • (A - F) := by
    have hsp : (Submodule.span ℝ {A -ᵥ F}) = (T.altitude i).direction := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact AffineSubspace.vsub_mem_direction (T.mem_altitude i) (T.altitudeFoot_mem_altitude i)
      · rw [T.finrank_direction_altitude i,
          finrank_span_singleton (by simpa [vsub_eq_sub] using hAF_ne)]
    have hmem : F -ᵥ H ∈ Submodule.span ℝ {A -ᵥ F} := hsp ▸
      AffineSubspace.vsub_mem_direction (T.altitudeFoot_mem_altitude i) T.orthocenter_mem_altitude
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    exact ⟨c, by simpa [vsub_eq_sub] using hc.symm⟩
  rcases hcol with ⟨c, hc⟩
  have h1 : A - H = (1 + c) • (A - F) := by
    calc A - H = (A - F) + (F - H) := by abel
      _ = (A - F) + c • (A - F) := by rw [hc]
      _ = (1 + c) • (A - F) := by ext m; simp [smul_eq_mul]; ring
  have h2 : H - F = (-c) • (A - F) := by
    ext m
    have hm := congr_arg (fun p : Plane ↦ p m) hc
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hm ⊢
    linarith
  have h_abs_inner : |⟪A - H, H - F⟫| = dist A H * dist H F := by
    rw [h1, h2, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg ‖A - F‖), dist_eq_norm, dist_eq_norm, h1, h2, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [starRingEnd_apply, star_trivial]
    ring
  rw [← h_abs_inner, inner_vertex_sub_orthocenter_orthocenter_sub_foot T i, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Corollary `cor:5.5` (`eq:5.4`): `|AH| * |BH| * |CH| = R * |R^2 - |OH|^2|`. -/
theorem prod_dist_orthocenter (T : Affine.Triangle ℝ Plane) :
    dist (T.points 0) T.orthocenter * dist (T.points 1) T.orthocenter *
      dist (T.points 2) T.orthocenter =
      T.circumradius * |T.circumradius ^ 2 - dist T.circumcenter T.orthocenter ^ 2| := by
  have h0 := dist_vertex_orthocenter_eq T 0
  have h1 := dist_vertex_orthocenter_eq T 1
  have h2 := dist_vertex_orthocenter_eq T 2
  have hprod := eight_mul_circumradius_sq_mul_prod_cos T
  have hR := circumradius_pos T
  have hR8 : 0 ≤ 8 * T.circumradius ^ 2 := by positivity
  rw [h0, h1, h2]
  have habs :
      (2 * T.circumradius * |Real.cos (interiorAngle T 0)|) *
        (2 * T.circumradius * |Real.cos (interiorAngle T 1)|) *
        (2 * T.circumradius * |Real.cos (interiorAngle T 2)|) =
      T.circumradius *
        |8 * T.circumradius ^ 2 * (Real.cos (interiorAngle T 0) * Real.cos (interiorAngle T 1) *
          Real.cos (interiorAngle T 2))| := by
    rw [abs_mul, abs_of_nonneg hR8, abs_mul, abs_mul]
    ring
  rw [habs, hprod]

/-- In an oblique triangle, the three altitude feet `T.altitudeFoot` are affinely independent,
forming the nondegenerate orthic triangle. -/
theorem orthic_affineIndependent_of_oblique {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) : AffineIndependent ℝ T.altitudeFoot := by
  have hinj : Function.Injective T.altitudeFoot := by
    intro i j hij
    by_contra hne
    have h1 := T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hne
    simp only [vsub_eq_sub, hij] at h1
    obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide
    have hc_perp : ⟪T.points i - T.altitudeFoot i, T.points j - T.altitudeFoot i⟫ = 0 := by
      rw [real_inner_comm]
      simpa [hij] using h1
    have hpi : T.altitudeFoot i ∈ affineSpan ℝ (T.points '' {i}ᶜ) :=
      T.altitudeFoot_mem_affineSpan_image_compl i
    have hpj : T.altitudeFoot i ∈ affineSpan ℝ (T.points '' {j}ᶜ) := by
      rw [hij]; exact T.altitudeFoot_mem_affineSpan_image_compl j
    have h_eq_k : T.altitudeFoot i = T.points k := by
      have hspan_i : affineSpan ℝ (T.points '' {i}ᶜ) = line[ℝ, T.points j, T.points k] := by
        congr 1; ext p; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff,
          Set.mem_insert_iff]
        constructor
        · rintro ⟨m, hm, rfl⟩
          rcases eq_or_ne m j with rfl | hmj
          · left; rfl
          · have hmk : m = k := by
              clear h1 hc_perp hpi hpj
              fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp_all
            right; rw [hmk]
        · rintro (rfl | rfl)
          · exact ⟨j, Ne.symm hne, rfl⟩
          · exact ⟨k, hki, rfl⟩
      have hspan_j : affineSpan ℝ (T.points '' {j}ᶜ) = line[ℝ, T.points i, T.points k] := by
        congr 1; ext p; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff,
          Set.mem_insert_iff]
        constructor
        · rintro ⟨m, hm, rfl⟩
          rcases eq_or_ne m i with rfl | hmi
          · left; rfl
          · have hmk : m = k := by
              clear h1 hc_perp hpi hpj hspan_i
              fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp_all
            right; rw [hmk]
        · rintro (rfl | rfl)
          · exact ⟨i, hne, rfl⟩
          · exact ⟨k, hkj, rfl⟩
      rw [hspan_i] at hpi
      rw [hspan_j] at hpj
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hpi hpj
      obtain ⟨t₁, ht₁⟩ := hpi
      obtain ⟨t₂, ht₂⟩ := hpj
      by_contra hnk
      have heq_pts : AffineMap.lineMap (T.points j) (T.points k) t₁ =
          AffineMap.lineMap (T.points i) (T.points k) t₂ := ht₁.trans ht₂.symm
      have ht1_ne : 1 - t₁ ≠ 0 := by
        intro hz
        have ht1 : t₁ = 1 := by linarith
        rw [ht1, AffineMap.lineMap_apply_one] at ht₁
        exact hnk ht₁.symm
      have h_in_span : T.points j ∈ line[ℝ, T.points i, T.points k] := by
        have hv : (1 - t₁) • (T.points j - T.points k) =
            (1 - t₂) • (T.points i - T.points k) := by
          have : (1 - t₁) • T.points j + t₁ • T.points k =
              (1 - t₂) • T.points i + t₂ • T.points k := by
            simpa [AffineMap.lineMap_apply_module] using heq_pts
          ext m
          have hm := congr_arg (fun p : Plane ↦ p m) this
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hm ⊢
          linarith
        have hlin :
            T.points j = ((1 - t₂) / (1 - t₁)) • (T.points i - T.points k) + T.points k := by
          ext m
          have hm := congr_arg (fun p : Plane ↦ p m) hv
          simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul] at hm ⊢
          field_simp [ht1_ne]
          linarith
        rw [hlin, mem_affineSpan_pair_iff_exists_lineMap_eq]
        refine ⟨1 - (1 - t₂) / (1 - t₁), ?_⟩
        rw [AffineMap.lineMap_apply_module]
        ext m; simp [smul_eq_mul]; ring
      have hcol : Collinear ℝ ({T.points i, T.points k, T.points j} : Set Plane) := by
        rw [collinear_iff_exists_forall_eq_smul_vadd]
        refine ⟨T.points i, T.points k - T.points i, ?_⟩
        rintro p (rfl | rfl | rfl)
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at h_in_span
          rcases h_in_span with ⟨s, hs⟩
          refine ⟨s, ?_⟩
          rw [← hs, AffineMap.lineMap_apply_module]
          ext m; simp [vadd_eq_add, smul_eq_mul]; ring
      exact not_collinear_triple T hki.symm hne hkj hcol
    have hk_orth : ⟪T.points i - T.points k, T.points j - T.points k⟫ = 0 := by
      rw [← h_eq_k]; exact hc_perp
    have hcos_k : Real.cos (interiorAngle T k) = 0 := by
      have hc := cos_interiorAngle_eq_inner T k
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk_cases with rfl | rfl | rfl
      · have hne0 : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
          clear h1 hc_perp hk_orth hc hpi hpj h_eq_k
          fin_cases i <;> fin_cases j <;> simp_all
        rcases hne0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · dsimp at hc; rw [hc, hk_orth, zero_div]
        · dsimp at hc; rw [hc, real_inner_comm, hk_orth, zero_div]
      · have hne1 : (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 2) := by
          clear h1 hc_perp hk_orth hc hpi hpj h_eq_k
          fin_cases i <;> fin_cases j <;> simp_all
        rcases hne1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · dsimp at hc; rw [hc, hk_orth, zero_div]
        · dsimp at hc; rw [hc, real_inner_comm, hk_orth, zero_div]
      · have hne2 : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
          clear h1 hc_perp hk_orth hc hpi hpj h_eq_k
          fin_cases i <;> fin_cases j <;> simp_all
        rcases hne2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · dsimp at hc; rw [hc, hk_orth, zero_div]
        · dsimp at hc; rw [hc, real_inner_comm, hk_orth, zero_div]
    exact cos_interiorAngle_ne_zero_of_oblique hob k hcos_k
  rw [affineIndependent_iff_not_collinear]
  intro hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  rcases hcol with ⟨p₀, v, hv⟩
  obtain ⟨t₀, ht₀⟩ := hv (T.altitudeFoot 0) (Set.mem_range_self 0)
  obtain ⟨t₁, ht₁⟩ := hv (T.altitudeFoot 1) (Set.mem_range_self 1)
  obtain ⟨t₂, ht₂⟩ := hv (T.altitudeFoot 2) (Set.mem_range_self 2)
  have ht01 : t₀ ≠ t₁ := by
    intro h
    have hpt : T.altitudeFoot 0 = T.altitudeFoot 1 := ht₀.trans (by rw [h, ← ht₁])
    exact absurd (hinj hpt) (by decide)
  have ht02 : t₀ ≠ t₂ := by
    intro h
    have hpt : T.altitudeFoot 0 = T.altitudeFoot 2 := ht₀.trans (by rw [h, ← ht₂])
    exact absurd (hinj hpt) (by decide)
  have ht12 : t₁ ≠ t₂ := by
    intro h
    have hpt : T.altitudeFoot 1 = T.altitudeFoot 2 := ht₁.trans (by rw [h, ← ht₂])
    exact absurd (hinj hpt) (by decide)
  have hnorm (t : ℝ) (ht : t • v +ᵥ p₀ ∈ T.ninePointCircle) :
      t ^ 2 * ⟪v, v⟫ + 2 * t * ⟪v, p₀ - T.ninePointCircle.center⟫ +
        (⟪p₀ - T.ninePointCircle.center, p₀ - T.ninePointCircle.center⟫ -
          (T.circumradius / 2) ^ 2) = 0 := by
    rw [EuclideanGeometry.mem_sphere, Affine.Simplex.ninePointCircle_radius, dist_eq_norm] at ht
    have hvec :
        t • v + (p₀ - T.ninePointCircle.center) = (t • v +ᵥ p₀) - T.ninePointCircle.center := by
      rw [vadd_eq_add, add_sub_assoc]
    have hsq : ‖(t • v +ᵥ p₀) - T.ninePointCircle.center‖ ^ 2 = (T.circumradius / 2) ^ 2 := by
      rw [ht]; norm_num
    have heq : ‖t • v + (p₀ - T.ninePointCircle.center)‖ ^ 2 = (T.circumradius / 2) ^ 2 := by
      rw [hvec, hsq]
    rw [← real_inner_self_eq_norm_sq] at heq
    have hlin : ⟪t • v + (p₀ - T.ninePointCircle.center), t • v + (p₀ - T.ninePointCircle.center)⟫ =
        t ^ 2 * ⟪v, v⟫ + 2 * t * ⟪v, p₀ - T.ninePointCircle.center⟫ +
          ⟪p₀ - T.ninePointCircle.center, p₀ - T.ninePointCircle.center⟫ := by
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
        inner_smul_right, inner_smul_left, real_inner_comm (p₀ - T.ninePointCircle.center) v]
      simp only [starRingEnd_apply, star_trivial]
      ring
    linarith
  have hm0 : t₀ • v +ᵥ p₀ ∈ T.ninePointCircle := ht₀.symm ▸ T.altitudeFoot_mem_ninePointCircle 0
  have hm1 : t₁ • v +ᵥ p₀ ∈ T.ninePointCircle := ht₁.symm ▸ T.altitudeFoot_mem_ninePointCircle 1
  have hm2 : t₂ • v +ᵥ p₀ ∈ T.ninePointCircle := ht₂.symm ▸ T.altitudeFoot_mem_ninePointCircle 2
  have hq0 := hnorm t₀ hm0
  have hq1 := hnorm t₁ hm1
  have hq2 := hnorm t₂ hm2
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h01 : T.altitudeFoot 0 = T.altitudeFoot 1 := by
      have a0 : T.altitudeFoot 0 = p₀ := by simpa [hv0] using ht₀
      have a1 : T.altitudeFoot 1 = p₀ := by simpa [hv0] using ht₁
      exact a0.trans a1.symm
    exact absurd (hinj h01) (by decide)
  have hvv : ⟪v, v⟫ ≠ 0 := inner_self_ne_zero.mpr hv_ne
  have hdiff01 : (t₀ - t₁) * ((t₀ + t₁) * ⟪v, v⟫ + 2 * ⟪v, p₀ - T.ninePointCircle.center⟫) = 0 := by
    linear_combination hq0 - hq1
  have hdiff02 : (t₀ - t₂) * ((t₀ + t₂) * ⟪v, v⟫ + 2 * ⟪v, p₀ - T.ninePointCircle.center⟫) = 0 := by
    linear_combination hq0 - hq2
  have hs01 : (t₀ + t₁) * ⟪v, v⟫ + 2 * ⟪v, p₀ - T.ninePointCircle.center⟫ = 0 :=
    (mul_eq_zero.mp hdiff01).resolve_left (sub_ne_zero.mpr ht01)
  have hs02 : (t₀ + t₂) * ⟪v, v⟫ + 2 * ⟪v, p₀ - T.ninePointCircle.center⟫ = 0 :=
    (mul_eq_zero.mp hdiff02).resolve_left (sub_ne_zero.mpr ht02)
  have hfinal : (t₁ - t₂) * ⟪v, v⟫ = 0 := by linear_combination hs01 - hs02
  exact (sub_ne_zero.mpr ht12) ((mul_eq_zero.mp hfinal).resolve_right hvv)

/-- The nondegenerate orthic triangle `△ H_A H_B H_C` of an oblique triangle `T`. -/
noncomputable def orthicTriangle {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) : Affine.Triangle ℝ Plane :=
  ⟨T.altitudeFoot, orthic_affineIndependent_of_oblique hob⟩

@[simp]
theorem orthicTriangle_points {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) (i : Fin 3) :
    (orthicTriangle hob).points i = T.altitudeFoot i := by rfl

/-- The circumcircle of the orthic triangle of an oblique triangle is `T.ninePointCircle`. -/
theorem orthicTriangle_circumsphere {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) :
    (orthicTriangle hob).circumsphere = T.ninePointCircle := by
  symm
  refine (orthicTriangle hob).circumsphere_unique_dist_eq.2 T.ninePointCircle ⟨?_, ?_⟩
  · have hmem : T.ninePointCircle.center ∈ affineSpan ℝ (Set.range T.points) :=
      T.ninePointCircle_center_mem_affineSpan
    have hdir : (affineSpan ℝ (Set.range (orthicTriangle hob).points)).direction = ⊤ := by
      rw [direction_affineSpan]
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [(orthicTriangle hob).independent.finrank_vectorSpan (Fintype.card_fin 3),
        finrank_euclideanSpace_fin]
    have htop : affineSpan ℝ (Set.range (orthicTriangle hob).points) = ⊤ :=
      (AffineSubspace.direction_eq_top_iff_of_nonempty
        ⟨(orthicTriangle hob).points 0, subset_affineSpan ℝ _ (Set.mem_range_self 0)⟩).mp hdir
    rw [htop]
    trivial
  · rw [Set.range_subset_iff]
    intro i
    exact T.altitudeFoot_mem_ninePointCircle i

/-- The circumcenter of the orthic triangle of an oblique triangle is `ninePointCenter T`. -/
theorem orthic_circumcenter {T : Affine.Triangle ℝ Plane} (hob : IsObliqueTriangle T) :
    (orthicTriangle hob).circumcenter = ninePointCenter T := by
  have h := congr_arg EuclideanGeometry.Sphere.center (orthicTriangle_circumsphere hob)
  simpa [Affine.Simplex.circumsphere_center, ninePointCenter_eq_ninePointCircle_center] using h

/-- The circumradius of the orthic triangle of an oblique triangle is `R / 2`. -/
theorem orthic_circumradius {T : Affine.Triangle ℝ Plane} (hob : IsObliqueTriangle T) :
    (orthicTriangle hob).circumradius = T.circumradius / 2 := by
  have h := congr_arg EuclideanGeometry.Sphere.radius (orthicTriangle_circumsphere hob)
  simpa [Affine.Simplex.circumsphere_radius, Affine.Simplex.ninePointCircle_radius,
    Nat.cast_ofNat] using h

/-- Side lengths of the orthic triangle satisfy `|H_j H_k| = |A_j A_k| * |cos A_i|`. -/
theorem dist_orthic_side_eq (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    let j : Fin 3 := match i with | 0 => 1 | 1 => 2 | 2 => 0
    let k : Fin 3 := match i with | 0 => 2 | 1 => 0 | 2 => 1
    dist (T.altitudeFoot j) (T.altitudeFoot k) =
      dist (T.points j) (T.points k) * |Real.cos (interiorAngle T i)| := by
  let j : Fin 3 := match i with | 0 => 1 | 1 => 2 | 2 => 0
  let k : Fin 3 := match i with | 0 => 2 | 1 => 0 | 2 => 1
  have hij : i ≠ j := by fin_cases i <;> decide
  have hik : i ≠ k := by fin_cases i <;> decide
  have hjk : j ≠ k := by fin_cases i <;> decide
  let A := T.points i
  let B := T.points j
  let C := T.points k
  let F_B := T.altitudeFoot j
  let F_C := T.altitudeFoot k
  let u := C - A
  let v := B - A
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr (vertices_ne T hik.symm)
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr (vertices_ne T hij.symm)
  have huu : ⟪u, u⟫ ≠ 0 := inner_self_ne_zero.mpr hu_ne
  have hvv : ⟪v, v⟫ ≠ 0 := inner_self_ne_zero.mpr hv_ne
  have hFB_on : ∃ tB : ℝ, F_B - A = tB • u := by
    have hf := T.altitudeFoot_mem_affineSpan_faceOpposite j
    have hset : Set.range (T.faceOpposite j).points = ({A, C} : Set Plane) := by
      rw [Affine.Simplex.range_faceOpposite_points]
      ext p
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
      constructor
      · rintro ⟨m, hm, rfl⟩
        rcases eq_or_ne m i with rfl | hmi
        · left; rfl
        · have hmk : m = k := by
            rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl <;>
            rcases (show m = 0 ∨ m = 1 ∨ m = 2 by fin_cases m <;> simp) with rfl | rfl | rfl <;>
            simp_all [j, k]
          right; rw [hmk]
      · rintro (rfl | rfl)
        · exact ⟨i, hij, rfl⟩
        · exact ⟨k, hjk.symm, rfl⟩
    rw [hset] at hf
    change F_B ∈ line[ℝ, A, C] at hf
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hf
    obtain ⟨t, ht⟩ := hf
    refine ⟨t, ?_⟩
    rw [← ht, AffineMap.lineMap_apply_module]
    ext m; simp [A, C, u, smul_eq_mul]; ring
  have hFC_on : ∃ tC : ℝ, F_C - A = tC • v := by
    have hf := T.altitudeFoot_mem_affineSpan_faceOpposite k
    have hset : Set.range (T.faceOpposite k).points = ({A, B} : Set Plane) := by
      rw [Affine.Simplex.range_faceOpposite_points]
      ext p
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
      constructor
      · rintro ⟨m, hm, rfl⟩
        rcases eq_or_ne m i with rfl | hmi
        · left; rfl
        · have hmj : m = j := by
            rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl <;>
            rcases (show m = 0 ∨ m = 1 ∨ m = 2 by fin_cases m <;> simp) with rfl | rfl | rfl <;>
            simp_all [j, k]
          right; rw [hmj]
      · rintro (rfl | rfl)
        · exact ⟨i, hik, rfl⟩
        · exact ⟨j, hjk, rfl⟩
    rw [hset] at hf
    change F_C ∈ line[ℝ, A, B] at hf
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hf
    obtain ⟨t, ht⟩ := hf
    refine ⟨t, ?_⟩
    rw [← ht, AffineMap.lineMap_apply_module]
    ext m; simp [A, B, v, smul_eq_mul]; ring
  obtain ⟨tB, htB⟩ := hFB_on
  obtain ⟨tC, htC⟩ := hFC_on
  have htB_val : tB = ⟪v, u⟫ / ⟪u, u⟫ := by
    have hperp1 := T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hij.symm
    have hperp2 := T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hjk
    simp only [vsub_eq_sub] at hperp1 hperp2
    have hAF_B : A - F_B = (-tB) • u := by
      ext m; have hm := congr_arg (fun p : Plane ↦ p m) htB
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hm ⊢; linarith
    have hCF_B : C - F_B = (1 - tB) • u := by
      have h1 : C - F_B = (C - A) - (F_B - A) := by abel
      rw [h1, htB]; ext m; simp [u, smul_eq_mul]; ring
    have hBF_B : B - F_B = v - tB • u := by
      calc B - F_B = (B - A) - (F_B - A) := by abel
        _ = v - tB • u := by rw [htB]
    have hp1 : (-tB) * (⟪u, v⟫ - tB * ⟪u, u⟫) = 0 := by
      have h := hperp1
      change ⟪A - F_B, B - F_B⟫ = 0 at h
      rw [hAF_B, hBF_B, inner_smul_left, inner_sub_right, inner_smul_right,
        starRingEnd_apply, star_trivial] at h
      exact h
    have hp2 : (1 - tB) * (⟪u, v⟫ - tB * ⟪u, u⟫) = 0 := by
      have h := hperp2
      change ⟪C - F_B, B - F_B⟫ = 0 at h
      rw [hCF_B, hBF_B, inner_smul_left, inner_sub_right, inner_smul_right,
        starRingEnd_apply, star_trivial] at h
      exact h
    have hsub : ⟪u, v⟫ - tB * ⟪u, u⟫ = 0 := by linarith
    have ht_eq : tB * ⟪u, u⟫ = ⟪v, u⟫ := by linarith [hsub, real_inner_comm u v]
    exact (eq_div_iff huu).mpr ht_eq
  have htC_val : tC = ⟪u, v⟫ / ⟪v, v⟫ := by
    have hperp1 := T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hik.symm
    have hperp2 := T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hjk.symm
    simp only [vsub_eq_sub] at hperp1 hperp2
    have hAF_C : A - F_C = (-tC) • v := by
      ext m; have hm := congr_arg (fun p : Plane ↦ p m) htC
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hm ⊢; linarith
    have hBF_C : B - F_C = (1 - tC) • v := by
      have h1 : B - F_C = (B - A) - (F_C - A) := by abel
      rw [h1, htC]; ext m; simp [v, smul_eq_mul]; ring
    have hCF_C : C - F_C = u - tC • v := by
      calc C - F_C = (C - A) - (F_C - A) := by abel
        _ = u - tC • v := by rw [htC]
    have hp1 : (-tC) * (⟪v, u⟫ - tC * ⟪v, v⟫) = 0 := by
      have h := hperp1
      change ⟪A - F_C, C - F_C⟫ = 0 at h
      rw [hAF_C, hCF_C, inner_smul_left, inner_sub_right, inner_smul_right,
        starRingEnd_apply, star_trivial] at h
      exact h
    have hp2 : (1 - tC) * (⟪v, u⟫ - tC * ⟪v, v⟫) = 0 := by
      have h := hperp2
      change ⟪B - F_C, C - F_C⟫ = 0 at h
      rw [hBF_C, hCF_C, inner_smul_left, inner_sub_right, inner_smul_right,
        starRingEnd_apply, star_trivial] at h
      exact h
    have hsub : ⟪v, u⟫ - tC * ⟪v, v⟫ = 0 := by linarith
    have ht_eq : tC * ⟪v, v⟫ = ⟪u, v⟫ := by linarith [hsub, real_inner_comm u v]
    exact (eq_div_iff hvv).mpr ht_eq
  have hcos : Real.cos (interiorAngle T i) = ⟪v, u⟫ / (dist B A * dist C A) := by
    have hc := cos_interiorAngle_eq_inner T i
    dsimp [j, k] at hc
    exact hc
  have hsq : dist F_B F_C ^ 2 = (dist B C * |Real.cos (interiorAngle T i)|) ^ 2 := by
    have hdiff : F_B - F_C = tB • u - tC • v := by
      calc F_B - F_C = (F_B - A) - (F_C - A) := by abel
        _ = tB • u - tC • v := by rw [htB, htC]
    have hinner_diff : ⟪tB • u - tC • v, tB • u - tC • v⟫ =
        tB ^ 2 * ⟪u, u⟫ - 2 * tB * tC * ⟪v, u⟫ + tC ^ 2 * ⟪v, v⟫ := by
      calc ⟪tB • u - tC • v, tB • u - tC • v⟫
          = ⟪tB • u, tB • u⟫ - ⟪tB • u, tC • v⟫ - ⟪tC • v, tB • u⟫ + ⟪tC • v, tC • v⟫ := by
              rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
        _ = tB ^ 2 * ⟪u, u⟫ - 2 * tB * tC * ⟪v, u⟫ + tC ^ 2 * ⟪v, v⟫ := by
              simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
              rw [real_inner_comm u v]; ring
    have hdist_u : dist C A ^ 2 = ⟪u, u⟫ := by rw [dist_eq_norm, ← real_inner_self_eq_norm_sq]
    have hdist_v : dist B A ^ 2 = ⟪v, v⟫ := by rw [dist_eq_norm, ← real_inner_self_eq_norm_sq]
    have hdist_BC : dist B C ^ 2 = ⟪u, u⟫ + ⟪v, v⟫ - 2 * ⟪v, u⟫ := by
      have hcb : C - B = u - v := by simp only [u, v]; abel
      calc dist B C ^ 2 = dist C B ^ 2 := by rw [dist_comm]
        _ = ‖C - B‖ ^ 2 := by rw [dist_eq_norm]
        _ = ⟪C - B, C - B⟫ := by rw [← real_inner_self_eq_norm_sq]
        _ = ⟪u - v, u - v⟫ := by rw [hcb]
        _ = ⟪u - v, u⟫ - ⟪u - v, v⟫ := inner_sub_right _ _ _
        _ = (⟪u, u⟫ - ⟪v, u⟫) - (⟪u, v⟫ - ⟪v, v⟫) := by
              rw [inner_sub_left (x := u) (y := v) (z := u),
                inner_sub_left (x := u) (y := v) (z := v)]
        _ = ⟪u, u⟫ + ⟪v, v⟫ - 2 * ⟪v, u⟫ := by rw [real_inner_comm u v]; ring
    have hcos_sq : (Real.cos (interiorAngle T i)) ^ 2 = ⟪v, u⟫ ^ 2 / (⟪v, v⟫ * ⟪u, u⟫) := by
      rw [hcos, div_pow, mul_pow, hdist_u, hdist_v]
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, hdiff, hinner_diff, htB_val, htC_val,
      mul_pow, sq_abs, hcos_sq, hdist_BC, real_inner_comm u v]
    field_simp [huu, hvv]
    ring
  have hnn : 0 ≤ dist B C * |Real.cos (interiorAngle T i)| :=
    mul_nonneg dist_nonneg (abs_nonneg _)
  dsimp [j, k, B, C, F_B, F_C] at hsq hnn ⊢
  nlinarith [dist_nonneg (x := T.altitudeFoot j) (y := T.altitudeFoot k)]

/-- Area formula `Area(△ ABC) = 2 R^2 sin A sin B sin C`. -/
theorem triangle_volume_eq_two_sq_circumradius_mul_prod_sin (T : Affine.Triangle ℝ Plane) :
    T.volume = 2 * T.circumradius ^ 2 *
      (Real.sin (interiorAngle T 0) * Real.sin (interiorAngle T 1) *
        Real.sin (interiorAngle T 2)) := by
  have hv := T.volume_eq_mul_sin (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)
  have h01 := side_eq_two_mul_circumradius_mul_sin T 2
  have h12 := side_eq_two_mul_circumradius_mul_sin T 0
  dsimp at h01 h12
  rw [hv, h01, h12, EuclideanGeometry.angle_comm (T.points 0) (T.points 1) (T.points 2),
    ← interiorAngle_one]
  ring

/-- Sine of interior angles of the orthic triangle in an oblique triangle. -/
theorem sin_orthic_interiorAngle_eq {T : Affine.Triangle ℝ Plane} (hob : IsObliqueTriangle T)
    (i : Fin 3) :
    Real.sin (interiorAngle (orthicTriangle hob) i) =
      2 * Real.sin (interiorAngle T i) * |Real.cos (interiorAngle T i)| := by
  have h1 := side_eq_two_mul_circumradius_mul_sin (orthicTriangle hob) i
  have h2 := dist_orthic_side_eq T i
  have h3 := side_eq_two_mul_circumradius_mul_sin T i
  have hR := circumradius_pos T
  have hRh := orthic_circumradius hob
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl <;>
    · dsimp at h1 h2 h3
      simp only [orthicTriangle_points] at h1
      rw [h2, h3, hRh] at h1
      exact mul_left_cancel₀ hR.ne' (by linarith)

/-- Ratio of orthic triangle area to triangle area:
`Area(△ H_A H_B H_C) = 2 * |cos A * cos B * cos C| * Area(△ ABC)`. -/
theorem orthic_volume_eq {T : Affine.Triangle ℝ Plane} (hob : IsObliqueTriangle T) :
    (orthicTriangle hob).volume =
      2 * |Real.cos (interiorAngle T 0) * Real.cos (interiorAngle T 1) *
        Real.cos (interiorAngle T 2)| * T.volume := by
  have hvT := triangle_volume_eq_two_sq_circumradius_mul_prod_sin T
  have hvH := triangle_volume_eq_two_sq_circumradius_mul_prod_sin (orthicTriangle hob)
  have hs0 := sin_orthic_interiorAngle_eq hob 0
  have hs1 := sin_orthic_interiorAngle_eq hob 1
  have hs2 := sin_orthic_interiorAngle_eq hob 2
  have hRh := orthic_circumradius hob
  rw [hvH, hRh, hs0, hs1, hs2, hvT]
  rw [abs_mul (Real.cos (interiorAngle T 0) * Real.cos (interiorAngle T 1))
    (Real.cos (interiorAngle T 2)),
    abs_mul (Real.cos (interiorAngle T 0)) (Real.cos (interiorAngle T 1))]
  ring

/-- Corollary `cor:5.6` (`eq:5.5`, repaired): for an oblique triangle,
`Area(△ ABC) / Area(△ H_A H_B H_C) = 4 R^2 / |R^2 - |OH|^2|`. -/
theorem area_div_orthic_area_repaired {T : Affine.Triangle ℝ Plane} (hob : IsObliqueTriangle T) :
    T.volume / (orthicTriangle hob).volume =
      4 * T.circumradius ^ 2 / |T.circumradius ^ 2 - dist T.circumcenter T.orthocenter ^ 2| := by
  have hv := orthic_volume_eq hob
  have hprod := eight_mul_circumradius_sq_mul_prod_cos T
  have hR := circumradius_pos T
  have hc_ne : Real.cos (interiorAngle T 0) * Real.cos (interiorAngle T 1) *
      Real.cos (interiorAngle T 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (cos_interiorAngle_ne_zero_of_oblique hob 0)
      (cos_interiorAngle_ne_zero_of_oblique hob 1)) (cos_interiorAngle_ne_zero_of_oblique hob 2)
  have hv_pos : 0 < T.volume := Affine.Simplex.volume_pos T
  have habs_pos : 0 < |Real.cos (interiorAngle T 0) * Real.cos (interiorAngle T 1) *
      Real.cos (interiorAngle T 2)| := abs_pos.mpr hc_ne
  rw [hv]
  have hden : |T.circumradius ^ 2 - dist T.circumcenter T.orthocenter ^ 2| =
      8 * T.circumradius ^ 2 * |Real.cos (interiorAngle T 0) * Real.cos (interiorAngle T 1) *
        Real.cos (interiorAngle T 2)| := by
    rw [← hprod, abs_mul, abs_of_pos (by positivity)]
  rw [hden]
  field_simp [hv_pos.ne', habs_pos.ne', hR.ne']
  ring

/-- Helper extracting obliqueness from acuteness. -/
theorem IsAcuteTriangle.isOblique {T : Affine.Triangle ℝ Plane} (hacute : IsAcuteTriangle T) :
    IsObliqueTriangle T := by
  rw [isObliqueTriangle_iff]
  rw [isAcuteTriangle_iff] at hacute
  exact fun i hi ↦ (hacute i).ne hi

/-- Orthic interior angles for an acute triangle:
`interiorAngle (orthicTriangle hob) i = π - 2 * A_i`. -/
theorem orthic_interiorAngle_of_acute {T : Affine.Triangle ℝ Plane} (hacute : IsAcuteTriangle T)
    (hob : IsObliqueTriangle T := hacute.isOblique) (i : Fin 3) :
    interiorAngle (orthicTriangle hob) i = Real.pi - 2 * interiorAngle T i := by
  rw [isAcuteTriangle_iff] at hacute
  have sin_eq_cases : ∀ k : Fin 3,
      interiorAngle (orthicTriangle hob) k = Real.pi - 2 * interiorAngle T k ∨
      interiorAngle (orthicTriangle hob) k = 2 * interiorAngle T k := by
    intro k
    have hk_sin := sin_orthic_interiorAngle_eq hob k
    have hk0 : 0 < interiorAngle T k := interiorAngle_pos T k
    have hk_lt : interiorAngle T k < Real.pi / 2 := hacute k
    have hcos_k : 0 < Real.cos (interiorAngle T k) :=
      (cos_pos_iff_lt_pi_div_two hk0 (interiorAngle_lt_pi T k)).mpr hk_lt
    rw [abs_of_pos hcos_k,
      show 2 * Real.sin (interiorAngle T k) * Real.cos (interiorAngle T k) =
        Real.sin (2 * interiorAngle T k) by rw [Real.sin_two_mul]] at hk_sin
    set θ := interiorAngle (orthicTriangle hob) k
    set φ := Real.pi - 2 * interiorAngle T k
    have hθ_pos : 0 < θ := interiorAngle_pos (orthicTriangle hob) k
    have hθ_lt : θ < Real.pi := interiorAngle_lt_pi (orthicTriangle hob) k
    have hφ_pos : 0 < φ := by dsimp [φ]; linarith
    have hφ_lt : φ < Real.pi := by dsimp [φ]; linarith
    have hsin_eq : Real.sin θ = Real.sin φ := by
      rw [hk_sin, Real.sin_pi_sub]
    have hcos2 : Real.cos θ ^ 2 = Real.cos φ ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq θ
      have h2 := Real.sin_sq_add_cos_sq φ
      rw [hsin_eq] at h1
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcos2 with hc | hc
    · left
      exact Real.injOn_cos ⟨hθ_pos.le, hθ_lt.le⟩ ⟨hφ_pos.le, hφ_lt.le⟩ hc
    · right
      have hc' : Real.cos θ = Real.cos (Real.pi - φ) := by rw [Real.cos_pi_sub]; exact hc
      have h2_eq := Real.injOn_cos ⟨hθ_pos.le, hθ_lt.le⟩ ⟨by linarith, by linarith⟩ hc'
      dsimp [φ] at h2_eq
      linarith
  have hsumT := sum_interiorAngle_eq_pi T
  have hsumH := sum_interiorAngle_eq_pi (orthicTriangle hob)
  have hA0 := interiorAngle_pos T 0; have hA0' := hacute 0
  have hA1 := interiorAngle_pos T 1; have hA1' := hacute 1
  have hA2 := interiorAngle_pos T 2; have hA2' := hacute 2
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases sin_eq_cases 0 with c0 | c0 <;>
  rcases sin_eq_cases 1 with c1 | c1 <;>
  rcases sin_eq_cases 2 with c2 | c2 <;>
  rcases hi with rfl | rfl | rfl <;> first | exact c0 | exact c1 | exact c2 | linarith

/-- Orthic interior angles for an obtuse triangle with obtuse angle at `i₀`:
`α_H = 2 A_{i₀} - π` at `i₀` and `β_H = 2 A_j` at the acute vertices `j ≠ i₀`. -/
theorem orthic_interiorAngle_of_obtuse {T : Affine.Triangle ℝ Plane} {i₀ : Fin 3}
    (hobt : Real.pi / 2 < interiorAngle T i₀)
    (hob : IsObliqueTriangle T) (i : Fin 3) :
    interiorAngle (orthicTriangle hob) i =
      if i = i₀ then 2 * interiorAngle T i₀ - Real.pi else 2 * interiorAngle T i := by
  have sin_eq_cases : ∀ k : Fin 3,
      (k = i₀ → interiorAngle (orthicTriangle hob) k = 2 * interiorAngle T k - Real.pi ∨
        interiorAngle (orthicTriangle hob) k = 2 * Real.pi - 2 * interiorAngle T k) ∧
      (k ≠ i₀ → interiorAngle (orthicTriangle hob) k = 2 * interiorAngle T k ∨
        interiorAngle (orthicTriangle hob) k = Real.pi - 2 * interiorAngle T k) := by
    intro k
    have hk_sin := sin_orthic_interiorAngle_eq hob k
    have hk0 : 0 < interiorAngle T k := interiorAngle_pos T k
    have hk_pi : interiorAngle T k < Real.pi := interiorAngle_lt_pi T k
    set θ := interiorAngle (orthicTriangle hob) k
    have hθ_pos : 0 < θ := interiorAngle_pos (orthicTriangle hob) k
    have hθ_lt : θ < Real.pi := interiorAngle_lt_pi (orthicTriangle hob) k
    constructor
    · intro hk
      subst hk
      have hcos_neg : Real.cos (interiorAngle T k) < 0 :=
        (cos_neg_iff_pi_div_two_lt hk0 hk_pi).mpr hobt
      rw [abs_of_neg hcos_neg] at hk_sin
      set φ := 2 * interiorAngle T k - Real.pi
      have hφ_pos : 0 < φ := by dsimp [φ]; linarith
      have hφ_lt : φ < Real.pi := by dsimp [φ]; linarith
      have hsin_eq : Real.sin θ = Real.sin φ := by
        rw [hk_sin, show φ = 2 * interiorAngle T k - Real.pi from rfl, Real.sin_sub_pi,
          Real.sin_two_mul]
        ring
      have hcos2 : Real.cos θ ^ 2 = Real.cos φ ^ 2 := by
        have h1 := Real.sin_sq_add_cos_sq θ; have h2 := Real.sin_sq_add_cos_sq φ
        rw [hsin_eq] at h1; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcos2 with hc | hc
      · left; exact Real.injOn_cos ⟨hθ_pos.le, hθ_lt.le⟩ ⟨hφ_pos.le, hφ_lt.le⟩ hc
      · right
        have hc' : Real.cos θ = Real.cos (Real.pi - φ) := by rw [Real.cos_pi_sub]; exact hc
        have h2_eq := Real.injOn_cos ⟨hθ_pos.le, hθ_lt.le⟩ ⟨by linarith, by linarith⟩ hc'
        dsimp [φ] at h2_eq; linarith
    · intro hk
      have hk_lt : interiorAngle T k < Real.pi / 2 :=
        angle_lt_half_pi_of_other_ge (Ne.symm hk) hobt.le
      have hcos_pos : 0 < Real.cos (interiorAngle T k) :=
        (cos_pos_iff_lt_pi_div_two hk0 hk_pi).mpr hk_lt
      rw [abs_of_pos hcos_pos,
        show 2 * Real.sin (interiorAngle T k) * Real.cos (interiorAngle T k) =
          Real.sin (2 * interiorAngle T k) by rw [Real.sin_two_mul]] at hk_sin
      set φ := 2 * interiorAngle T k
      have hφ_pos : 0 < φ := by dsimp [φ]; linarith
      have hφ_lt : φ < Real.pi := by dsimp [φ]; linarith
      have hsin_eq : Real.sin θ = Real.sin φ := hk_sin
      have hcos2 : Real.cos θ ^ 2 = Real.cos φ ^ 2 := by
        have h1 := Real.sin_sq_add_cos_sq θ; have h2 := Real.sin_sq_add_cos_sq φ
        rw [hsin_eq] at h1; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcos2 with hc | hc
      · left; exact Real.injOn_cos ⟨hθ_pos.le, hθ_lt.le⟩ ⟨hφ_pos.le, hφ_lt.le⟩ hc
      · right
        have hc' : Real.cos θ = Real.cos (Real.pi - φ) := by rw [Real.cos_pi_sub]; exact hc
        have h2_eq := Real.injOn_cos ⟨hθ_pos.le, hθ_lt.le⟩ ⟨by linarith, by linarith⟩ hc'
        dsimp [φ] at h2_eq; exact h2_eq
  have hsumT := sum_interiorAngle_eq_pi T
  have hsumH := sum_interiorAngle_eq_pi (orthicTriangle hob)
  have hA0 := interiorAngle_pos T 0
  have hA1 := interiorAngle_pos T 1
  have hA2 := interiorAngle_pos T 2
  have hi0 : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2 := by fin_cases i₀ <;> simp
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi0 with rfl | rfl | rfl <;>
  · have s0 := sin_eq_cases 0; have s1 := sin_eq_cases 1; have s2 := sin_eq_cases 2
    rcases hi with rfl | rfl | rfl <;> simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    · first
      | (rcases s0.1 rfl with c0 | c0 <;> rcases s1.2 (by decide) with c1 | c1 <;>
          rcases s2.2 (by decide) with c2 | c2 <;> first | exact c0 | linarith)
      | (rcases s0.2 (by decide) with c0 | c0 <;> rcases s1.1 rfl with c1 | c1 <;>
          rcases s2.2 (by decide) with c2 | c2 <;> first | exact c0 | linarith)
      | (rcases s0.2 (by decide) with c0 | c0 <;> rcases s1.2 (by decide) with c1 | c1 <;>
          rcases s2.1 rfl with c2 | c2 <;> first | exact c0 | linarith)
    · first
      | (rcases s0.1 rfl with c0 | c0 <;> rcases s1.2 (by decide) with c1 | c1 <;>
          rcases s2.2 (by decide) with c2 | c2 <;> first | exact c1 | linarith)
      | (rcases s0.2 (by decide) with c0 | c0 <;> rcases s1.1 rfl with c1 | c1 <;>
          rcases s2.2 (by decide) with c2 | c2 <;> first | exact c1 | linarith)
      | (rcases s0.2 (by decide) with c0 | c0 <;> rcases s1.2 (by decide) with c1 | c1 <;>
          rcases s2.1 rfl with c2 | c2 <;> first | exact c1 | linarith)
    · first
      | (rcases s0.1 rfl with c0 | c0 <;> rcases s1.2 (by decide) with c1 | c1 <;>
          rcases s2.2 (by decide) with c2 | c2 <;> first | exact c2 | linarith)
      | (rcases s0.2 (by decide) with c0 | c0 <;> rcases s1.1 rfl with c1 | c1 <;>
          rcases s2.2 (by decide) with c2 | c2 <;> first | exact c2 | linarith)
      | (rcases s0.2 (by decide) with c0 | c0 <;> rcases s1.2 (by decide) with c1 | c1 <;>
          rcases s2.1 rfl with c2 | c2 <;> first | exact c2 | linarith)

/-- Classical identity `eq:5.8`: `cos A + cos B + cos C = 1 + r / R` for any triangle `T`. -/
theorem sum_cos_interiorAngle_eq_one_add_inradius_div_circumradius
    (T : Affine.Triangle ℝ Plane) :
    Real.cos (interiorAngle T 0) + Real.cos (interiorAngle T 1) + Real.cos (interiorAngle T 2) =
      1 + T.inradius / T.circumradius := by
  let a := dist (T.points 1) (T.points 2)
  let b := dist (T.points 2) (T.points 0)
  let c := dist (T.points 0) (T.points 1)
  have hV0 :=
    T.volume_eq_height_mul (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)
  have hV1 :=
    T.volume_eq_height_mul (i₁ := 1) (i₂ := 2) (i₃ := 0) (by decide) (by decide) (by decide)
  have hV2 :=
    T.volume_eq_height_mul (i₁ := 2) (i₂ := 0) (i₃ := 1) (by decide) (by decide) (by decide)
  have hh0 : 0 < T.height 0 := T.height_pos 0
  have hh1 : 0 < T.height 1 := T.height_pos 1
  have hh2 : 0 < T.height 2 := T.height_pos 2
  have hVpos : 0 < T.volume := Affine.Simplex.volume_pos T
  have ha : (T.height 0)⁻¹ = a / (2 * T.volume) := by
    field_simp [hh0.ne', hVpos.ne']
    dsimp [a]; linarith
  have hb : (T.height 1)⁻¹ = b / (2 * T.volume) := by
    field_simp [hh1.ne', hVpos.ne']
    dsimp [b]; linarith
  have hc : (T.height 2)⁻¹ = c / (2 * T.volume) := by
    field_simp [hh2.ne', hVpos.ne']
    dsimp [c]; linarith
  have hr : T.inradius = 2 * T.volume / (a + b + c) := by
    rw [T.inradius_eq_abs_inv_sum, Fin.sum_univ_three]
    simp only [Affine.Simplex.excenterWeightsUnnorm_empty_apply, ha, hb, hc]
    have hapos : 0 < a := dist_pos.mpr (vertices_ne T (by decide))
    have hbpos : 0 < b := dist_pos.mpr (vertices_ne T (by decide))
    have hcpos : 0 < c := dist_pos.mpr (vertices_ne T (by decide))
    have hsum_pos : 0 < a + b + c := by linarith
    have hinv : (a / (2 * T.volume) + b / (2 * T.volume) + c / (2 * T.volume))⁻¹ =
        2 * T.volume / (a + b + c) := by
      field_simp [hVpos.ne', hsum_pos.ne']
    rw [hinv, abs_of_pos (div_pos (by positivity) hsum_pos)]
  have hlaw0 := side_eq_two_mul_circumradius_mul_sin T 0
  have hlaw1 := side_eq_two_mul_circumradius_mul_sin T 1
  have hlaw2 := side_eq_two_mul_circumradius_mul_sin T 2
  dsimp at hlaw0 hlaw1 hlaw2
  have hVtrig := triangle_volume_eq_two_sq_circumradius_mul_prod_sin T
  have hR := circumradius_pos T
  have hs0 := sin_interiorAngle_pos T 0
  have hs1 := sin_interiorAngle_pos T 1
  have hs2 := sin_interiorAngle_pos T 2
  have hs_sum : 0 < Real.sin (interiorAngle T 0) + Real.sin (interiorAngle T 1) +
      Real.sin (interiorAngle T 2) := by linarith
  have h_rR : T.inradius / T.circumradius =
      2 * (Real.sin (interiorAngle T 0) * Real.sin (interiorAngle T 1) *
        Real.sin (interiorAngle T 2)) /
        (Real.sin (interiorAngle T 0) + Real.sin (interiorAngle T 1) +
          Real.sin (interiorAngle T 2)) := by
    rw [hr, hVtrig]
    have habc : a + b + c = 2 * T.circumradius * (Real.sin (interiorAngle T 0) +
        Real.sin (interiorAngle T 1) + Real.sin (interiorAngle T 2)) := by
      dsimp [a, b, c]; rw [hlaw0, hlaw1, hlaw2]; ring
    rw [habc]
    field_simp [hR.ne', hs_sum.ne']
  rw [h_rR]
  have hC : interiorAngle T 2 = Real.pi - (interiorAngle T 0 + interiorAngle T 1) := by
    linarith [sum_interiorAngle_eq_pi T]
  have htrig :
      (Real.cos (interiorAngle T 0) + Real.cos (interiorAngle T 1) +
          Real.cos (interiorAngle T 2) - 1) *
        (Real.sin (interiorAngle T 0) + Real.sin (interiorAngle T 1) +
          Real.sin (interiorAngle T 2)) =
      2 * (Real.sin (interiorAngle T 0) * Real.sin (interiorAngle T 1) *
        Real.sin (interiorAngle T 2)) := by
    rw [hC, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_add, Real.cos_add]
    have p0 := Real.sin_sq_add_cos_sq (interiorAngle T 0)
    have p1 := Real.sin_sq_add_cos_sq (interiorAngle T 1)
    set s0 := Real.sin (interiorAngle T 0)
    set c0 := Real.cos (interiorAngle T 0)
    set s1 := Real.sin (interiorAngle T 1)
    set c1 := Real.cos (interiorAngle T 1)
    have hid :
        (c0 + c1 - (c0 * c1 - s0 * s1) - 1) * (s0 + s1 + (s0 * c1 + c0 * s1)) -
          2 * (s0 * s1 * (s0 * c1 + c0 * s1)) =
        (s0 ^ 2 + c0 ^ 2 - 1) * (-c1 * s1 + s1) +
          (s1 ^ 2 + c1 ^ 2 - 1) * (-c0 * s0 + s0) := by ring
    have hz : (s0 ^ 2 + c0 ^ 2 - 1) * (-c1 * s1 + s1) +
        (s1 ^ 2 + c1 ^ 2 - 1) * (-c0 * s0 + s0) = 0 := by
      rw [p0, p1]; ring
    linarith
  field_simp [hs_sum.ne']
  linarith

/-- Orthic inradius for an acute triangle (`eq:5.9b` & `eq:5.9c`):
`r_H = 2 R cos A cos B cos C = (R^2 - |OH|^2) / (4 R)`. -/
theorem orthic_inradius_acute {T : Affine.Triangle ℝ Plane} (hacute : IsAcuteTriangle T)
    (hob : IsObliqueTriangle T := hacute.isOblique) :
    (orthicTriangle hob).inradius =
      2 * T.circumradius * (Real.cos (interiorAngle T 0) * Real.cos (interiorAngle T 1) *
        Real.cos (interiorAngle T 2)) ∧
    (orthicTriangle hob).inradius =
      (T.circumradius ^ 2 - dist T.circumcenter T.orthocenter ^ 2) / (4 * T.circumradius) := by
  have hid := sum_cos_interiorAngle_eq_one_add_inradius_div_circumradius (orthicTriangle hob)
  have ha0 := orthic_interiorAngle_of_acute hacute hob 0
  have ha1 := orthic_interiorAngle_of_acute hacute hob 1
  have ha2 := orthic_interiorAngle_of_acute hacute hob 2
  have hRh := orthic_circumradius hob
  have hR := circumradius_pos T
  rw [ha0, ha1, ha2, hRh] at hid
  simp only [Real.cos_pi_sub] at hid
  have hsum_cos : -Real.cos (2 * interiorAngle T 0) - Real.cos (2 * interiorAngle T 1) -
      Real.cos (2 * interiorAngle T 2) - 1 =
      4 * Real.cos (interiorAngle T 0) * Real.cos (interiorAngle T 1) *
        Real.cos (interiorAngle T 2) := by
    have hC : interiorAngle T 2 = Real.pi - (interiorAngle T 0 + interiorAngle T 1) := by
      linarith [sum_interiorAngle_eq_pi T]
    rw [hC, Real.cos_pi_sub]
    have h20 : Real.cos (2 * interiorAngle T 0) = 2 * Real.cos (interiorAngle T 0) ^ 2 - 1 :=
      Real.cos_two_mul _
    have h21 : Real.cos (2 * interiorAngle T 1) = 2 * Real.cos (interiorAngle T 1) ^ 2 - 1 :=
      Real.cos_two_mul _
    have h22 : Real.cos (2 * (Real.pi - (interiorAngle T 0 + interiorAngle T 1))) =
        2 * Real.cos (interiorAngle T 0 + interiorAngle T 1) ^ 2 - 1 := by
      rw [show 2 * (Real.pi - (interiorAngle T 0 + interiorAngle T 1)) =
        2 * Real.pi - 2 * (interiorAngle T 0 + interiorAngle T 1) by ring,
        Real.cos_two_pi_sub, Real.cos_two_mul]
    rw [h20, h21, h22, Real.cos_add]
    have p0 := Real.sin_sq_add_cos_sq (interiorAngle T 0)
    have p1 := Real.sin_sq_add_cos_sq (interiorAngle T 1)
    nlinarith
  have hr1 : (orthicTriangle hob).inradius =
      2 * T.circumradius * (Real.cos (interiorAngle T 0) * Real.cos (interiorAngle T 1) *
        Real.cos (interiorAngle T 2)) := by
    have h1 : (orthicTriangle hob).inradius / (T.circumradius / 2) =
        4 * Real.cos (interiorAngle T 0) * Real.cos (interiorAngle T 1) *
          Real.cos (interiorAngle T 2) := by
      linarith [hid, hsum_cos]
    field_simp [hR.ne'] at h1 ⊢
    linarith
  refine ⟨hr1, ?_⟩
  have he8 := eight_mul_circumradius_sq_mul_prod_cos T
  rw [hr1]
  field_simp [hR.ne']
  linarith

end OrthicIdentities

end Papers.arxiv_2603_28822
