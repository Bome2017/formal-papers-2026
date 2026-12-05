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

public import Papers.arxiv_2602_16104.DiscreteDiagramSemigroup

/-!
# The Discrete Diagram: Remark 4.6 and Section 4 Entrypoint

This module completes Section 4 of `arXiv:2602.16104` (`HS-problem-four-polygons-2-9-26.tex`),
re-exporting `DiscreteDiagramGap` and `DiscreteDiagramSemigroup` and formalizing Remark 4.6 on
the section `(w₁, w₂) = (30, 50)`: the explicit quadrilateral realization of `7`, the inclusion
`{0, 3} ∪ ℤ_{≥ 5} ⊆ Φ_{30, 50}`, the exclusion of segment, homothetic, and Figure 4.4 pairs from
realizing `(30, 4, 50)` or `(50, 4, 30)`, and the complete unconditional characterization
`4 ∉ Φ_{30, 50}` and `Φ_{30, 50} = {0, 3} ∪ ℤ_{≥ 5}`.

## Main declarations

- `seven_mem_diagramSection_30_50`: explicit realization `7 ∈ diagramSection ![0, 1] 30 50`.
- `diagramSection_30_50_supset`: containment `{0, 3} ∪ ℤ_{≥ 5} ⊆ diagramSection ![0, 1] 30 50`.
- `remark_4_6_not_realized_by_seg`: exclusion of the infinite lattice-segment family for `V = 4`.
- `remark_4_6_not_realized_by_homothetic`: exclusion of homothetic lattice-polygon pairs.
- `fig44Pair`, `remark_4_6_not_realized_by_fig_4_4`: exclusion of the three non-homothetic
  mixed-area-4 pairs depicted in Figure 4.4 under arbitrary affine unimodular transformations.
- `four_not_mem_diagramSection_30_50`, `diagramSection_30_50_eq`,
  `diagramSection_30_50_eq_of_isPrimitiveVec`: unconditional proof that `4 ∉ Φ_{30, 50}` and
  `Φ_{30, 50} = {0, 3} ∪ ℤ_{≥ 5}` in any primitive direction `u`.

## Source correspondence (`HS-problem-four-polygons-2-9-26.tex`)

- Section 4, Remark 4.6:
  `seven_mem_diagramSection_30_50`, `diagramSection_30_50_supset`,
  `remark_4_6_not_realized_by_seg`, `remark_4_6_not_realized_by_homothetic`, `fig44Pair`,
  `remark_4_6_not_realized_by_fig_4_4`, `four_not_mem_diagramSection_30_50`,
  `diagramSection_30_50_eq`, `diagramSection_30_50_eq_of_isPrimitiveVec`.

## Formalization Notes

See `DiscreteDiagramSemigroup.lean` and `README.md#formalization-notes` for Proposition 4.3 and
Theorem 4.5(2).
-/

public section

open AlgebraicGeometry MeasureTheory Metric Set
open scoped BigOperators Matrix Pointwise RealInnerProductSpace

namespace Papers.arxiv_2602_16104

/-! ### Private helpers for Remark 4.6 -/

private lemma isPrimitiveVec_e2 : LatticePolytope.IsPrimitiveVec (![0, 1] : Fin 2 → ℤ) :=
  LatticePolytope.IsPrimitiveVec.of_apply_eq_one (i := 1) rfl

private lemma isPrimitiveVec_of_int_gcd_one (u : Fin 2 → ℤ) (h : Int.gcd (u 0) (u 1) = 1) :
    LatticePolytope.IsPrimitiveVec u := by
  rw [LatticePolytope.isPrimitiveVec_iff,
    show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
    Finset.gcd_insert, Finset.gcd_singleton]
  simp only [normalize_apply, normUnit_eq_one, Units.val_one, mul_one]
  exact h

private lemma vec2_ne_of_zero {a b : Fin 2 → ℤ} (h : a 0 ≠ b 0) : a ≠ b :=
  fun heq ↦ h (congrFun heq 0)

private lemma vec2_ne_of_one {a b : Fin 2 → ℤ} (h : a 1 ≠ b 1) : a ≠ b :=
  fun heq ↦ h (congrFun heq 1)

private lemma sup'_triple (a b c : Fin 2 → ℤ) (f : (Fin 2 → ℤ) → ℤ) :
    ({a, b, c} : Finset (Fin 2 → ℤ)).sup' ⟨a, by simp⟩ f = max (f a) (max (f b) (f c)) := by
  rw [Finset.sup'_insert ⟨b, by simp⟩, Finset.sup'_insert ⟨c, by simp⟩, Finset.sup'_singleton]

private lemma sup'_quad (a b c d : Fin 2 → ℤ) (f : (Fin 2 → ℤ) → ℤ) :
    ({a, b, c, d} : Finset (Fin 2 → ℤ)).sup' ⟨a, by simp⟩ f =
      max (f a) (max (f b) (max (f c) (f d))) := by
  rw [Finset.sup'_insert ⟨b, by simp⟩, Finset.sup'_insert ⟨c, by simp⟩,
    Finset.sup'_insert ⟨d, by simp⟩, Finset.sup'_singleton]

private lemma dirLatticeWidth_latticePolytope_triple (a b c u : Fin 2 → ℤ) :
    dirLatticeWidth u (AlgebraicGeometry.latticePolytope ({a, b, c} : Finset (Fin 2 → ℤ))) =
      ((max (a 0 * u 0 + a 1 * u 1)
          (max (b 0 * u 0 + b 1 * u 1) (c 0 * u 0 + c 1 * u 1)) +
        max (a 0 * (-u 0) + a 1 * (-u 1))
          (max (b 0 * (-u 0) + b 1 * (-u 1)) (c 0 * (-u 0) + c 1 * (-u 1))) : ℤ) : ℝ) := by
  rw [dirLatticeWidth_latticePolytope ⟨a, by simp⟩ u, sup'_triple, sup'_triple]

private lemma dirLatticeWidth_latticePolytope_quad (a b c d u : Fin 2 → ℤ) :
    dirLatticeWidth u (AlgebraicGeometry.latticePolytope ({a, b, c, d} : Finset (Fin 2 → ℤ))) =
      ((max (a 0 * u 0 + a 1 * u 1)
          (max (b 0 * u 0 + b 1 * u 1)
            (max (c 0 * u 0 + c 1 * u 1) (d 0 * u 0 + d 1 * u 1))) +
        max (a 0 * (-u 0) + a 1 * (-u 1))
          (max (b 0 * (-u 0) + b 1 * (-u 1))
            (max (c 0 * (-u 0) + c 1 * (-u 1)) (d 0 * (-u 0) + d 1 * (-u 1)))) : ℤ) : ℝ) := by
  rw [dirLatticeWidth_latticePolytope ⟨a, by simp⟩ u, sup'_quad, sup'_quad]

private lemma check_quad_edge_normal (x₁ x₂ y₁ ux : Fin 2 → ℤ) {v : Fin 2 → ℤ} (hx12 : x₁ ≠ x₂)
    (hux : LatticePolytope.IsPrimitiveVec ux) (hv : LatticePolytope.IsPrimitiveVec v)
    (hux_eq : x₁ 0 * ux 0 + x₁ 1 * ux 1 = x₂ 0 * ux 0 + x₂ 1 * ux 1)
    (hux_lt : y₁ 0 * ux 0 + y₁ 1 * ux 1 < x₁ 0 * ux 0 + x₁ 1 * ux 1)
    (hv_eq : x₁ 0 * v 0 + x₁ 1 * v 1 = x₂ 0 * v 0 + x₂ 1 * v 1)
    (hv_le : y₁ 0 * v 0 + y₁ 1 * v 1 ≤ x₁ 0 * v 0 + x₁ 1 * v 1) : v = ux := by
  have hdet : ux 0 * v 1 - ux 1 * v 0 = 0 := by
    have hdx : (x₂ 0 - x₁ 0) * ux 0 + (x₂ 1 - x₁ 1) * ux 1 = 0 := by linarith
    have hdv : (x₂ 0 - x₁ 0) * v 0 + (x₂ 1 - x₁ 1) * v 1 = 0 := by linarith
    have h1 : (x₂ 0 - x₁ 0) * (ux 0 * v 1 - ux 1 * v 0) = 0 := by
      linear_combination v 1 * hdx - ux 1 * hdv
    have h2 : (x₂ 1 - x₁ 1) * (ux 0 * v 1 - ux 1 * v 0) = 0 := by
      linear_combination -v 0 * hdx + ux 0 * hdv
    by_contra hne
    have h00 := (mul_eq_zero.mp h1).resolve_right hne
    have h11 := (mul_eq_zero.mp h2).resolve_right hne
    exact hx12 (funext fun i ↦ by fin_cases i <;> [exact (sub_eq_zero.mp h00).symm;
      exact (sub_eq_zero.mp h11).symm])
  rcases int_prim_eq_or_neg_of_det_zero hux hv hdet with rfl | rfl
  · rfl
  · exfalso
    simp only [Pi.neg_apply, mul_neg] at hv_le
    linarith

private lemma outerSupportFace_quad_eq {a b c d u p q : Fin 2 → ℤ} {M : ℤ}
    (hS : ({a, b, c, d} : Finset (Fin 2 → ℤ)).Nonempty)
    (hM : ({a, b, c, d} : Finset (Fin 2 → ℤ)).sup' hS (fun w ↦ w 0 * u 0 + w 1 * u 1) = M)
    (hfilt : ∀ z : Fin 2 → ℤ,
      ((z = a ∨ z = b ∨ z = c ∨ z = d) ∧ z 0 * u 0 + z 1 * u 1 = M) ↔ (z = p ∨ z = q)) :
    outerSupportFace (AlgebraicGeometry.latticePolytope ({a, b, c, d} : Finset (Fin 2 → ℤ))) u =
      latticeSeg p q := by
  rw [outerSupportFace_latticePolytope_eq hS u, latticeSeg_eq_latticePolytope]
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hM]
  exact hfilt z

/-! ### Explicit realization of `7 ∈ Φ_{30, 50}` and `{0, 3} ∪ ℤ_{≥ 5} ⊆ Φ_{30, 50}` -/

/-- Explicit realization of `7 ∈ diagramSection ![0, 1] 30 50` using the quadrilaterals
`P = conv {(0,0), (3,30), (1,11), (0,1)}` and `Q = conv {(0,0), (5,50), (3,31), (0,2)}`. -/
theorem seven_mem_diagramSection_30_50 : 7 ∈ diagramSection ![0, 1] 30 50 := by
  rw [mem_diagramSection_iff, mem_discreteDiagram_iff]
  let SP : Finset (Fin 2 → ℤ) := {![0, 0], ![3, 30], ![1, 11], ![0, 1]}
  let SQ : Finset (Fin 2 → ℤ) := {![0, 0], ![5, 50], ![3, 31], ![0, 2]}
  let P := AlgebraicGeometry.latticePolytope SP
  let Q := AlgebraicGeometry.latticePolytope SQ
  have hSP : SP.Nonempty := ⟨![0, 0], by simp [SP]⟩
  have hSQ : SQ.Nonempty := ⟨![0, 0], by simp [SQ]⟩
  have hP : IsLatticePolygon P := isLatticePolygon_latticePolytope hSP
  have hQ : IsLatticePolygon Q := isLatticePolygon_latticePolytope hSQ
  have hPw : dirLatticeWidth ![0, 1] P = 30 := by
    rw [dirLatticeWidth_latticePolytope_quad]; norm_num
  have hQw : dirLatticeWidth ![0, 1] Q = 50 := by
    rw [dirLatticeWidth_latticePolytope_quad]; norm_num
  let u₁ : Fin 2 → ℤ := ![10, -1]; let u₂ : Fin 2 → ℤ := ![-19, 2]
  let u₃ : Fin 2 → ℤ := ![-29, 3]; let u₄ : Fin 2 → ℤ := ![-1, 0]
  have hu₁ : LatticePolytope.IsPrimitiveVec u₁ := isPrimitiveVec_of_int_gcd_one u₁ (by decide)
  have hu₂ : LatticePolytope.IsPrimitiveVec u₂ := isPrimitiveVec_of_int_gcd_one u₂ (by decide)
  have hu₃ : LatticePolytope.IsPrimitiveVec u₃ := isPrimitiveVec_of_int_gcd_one u₃ (by decide)
  have hu₄ : LatticePolytope.IsPrimitiveVec u₄ := isPrimitiveVec_of_int_gcd_one u₄ (by decide)
  have hsupQ1 : SQ.sup' hSQ (fun w ↦ w 0 * u₁ 0 + w 1 * u₁ 1) = 0 := by
    rw [sup'_quad]; norm_num [u₁]
  have hsupQ2 : SQ.sup' hSQ (fun w ↦ w 0 * u₂ 0 + w 1 * u₂ 1) = 5 := by
    rw [sup'_quad]; norm_num [u₂]
  have hsupQ3 : SQ.sup' hSQ (fun w ↦ w 0 * u₃ 0 + w 1 * u₃ 1) = 6 := by
    rw [sup'_quad]; norm_num [u₃]
  have hsupQ4 : SQ.sup' hSQ (fun w ↦ w 0 * u₄ 0 + w 1 * u₄ 1) = 0 := by
    rw [sup'_quad]; norm_num [u₄]
  have hface1 : outerSupportFace Q u₁ = latticeSeg ![0, 0] ![5, 50] :=
    outerSupportFace_quad_eq hSQ hsupQ1 fun z ↦
      ⟨by rintro ⟨rfl | rfl | rfl | rfl, hz⟩ <;> simp [u₁] at hz ⊢,
       by rintro (rfl | rfl) <;> simp [u₁]⟩
  have hface2 : outerSupportFace Q u₂ = latticeSeg ![5, 50] ![3, 31] :=
    outerSupportFace_quad_eq hSQ hsupQ2 fun z ↦
      ⟨by rintro ⟨rfl | rfl | rfl | rfl, hz⟩ <;> simp [u₂] at hz ⊢,
       by rintro (rfl | rfl) <;> simp [u₂]⟩
  have hface3 : outerSupportFace Q u₃ = latticeSeg ![3, 31] ![0, 2] :=
    outerSupportFace_quad_eq hSQ hsupQ3 fun z ↦
      ⟨by rintro ⟨rfl | rfl | rfl | rfl, hz⟩ <;> simp [u₃] at hz ⊢,
       by rintro (rfl | rfl) <;> simp [u₃]⟩
  have hface4 : outerSupportFace Q u₄ = latticeSeg ![0, 2] ![0, 0] :=
    outerSupportFace_quad_eq hSQ hsupQ4 fun z ↦
      ⟨by rintro ⟨rfl | rfl | rfl | rfl, hz⟩ <;> simp [u₄] at hz ⊢,
       by rintro (rfl | rfl) <;> simp [u₄]⟩
  have hU : primitiveOuterNormals Q = {u₁, u₂, u₃, u₄} := by
    ext v
    rw [mem_primitiveOuterNormals_iff hQ, outerSupportFace_latticePolytope_eq hSQ v,
      nontrivial_latticePolytope_iff]
    constructor
    · rintro ⟨hv, p, hp, q, hq, hpq⟩
      rw [Finset.mem_filter] at hp hq
      have hp_ge : ∀ w ∈ SQ, w 0 * v 0 + w 1 * v 1 ≤ p 0 * v 0 + p 1 * v 1 := fun w hw ↦ by
        rw [hp.2]
        exact Finset.le_sup' (fun z : Fin 2 → ℤ ↦ z 0 * v 0 + z 1 * v 1) hw
      have heq_pq : p 0 * v 0 + p 1 * v 1 = q 0 * v 0 + q 1 * v 1 := hp.2.trans hq.2.symm
      have hpS := hp.1; have hqS := hq.1
      simp only [SQ, Finset.mem_insert, Finset.mem_singleton] at hpS hqS
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have h0 := hp_ge ![0, 0] (by simp [SQ]); have h1 := hp_ge ![5, 50] (by simp [SQ])
      have h2 := hp_ge ![3, 31] (by simp [SQ]); have h3 := hp_ge ![0, 2] (by simp [SQ])
      have hv_ne : v 0 = 0 → v 1 = 0 → False := fun hv0 hv1 ↦
        hv.ne_zero (funext fun i ↦ by fin_cases i <;> assumption)
      rcases hpS with rfl | rfl | rfl | rfl <;> rcases hqS with rfl | rfl | rfl | rfl <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at heq_pq h0 h1 h2 h3
      · exact absurd rfl hpq
      · exact Or.inl (check_quad_edge_normal ![0, 0] ![5, 50] ![3, 31] u₁
          (vec2_ne_of_zero (by norm_num)) hu₁ hv (by norm_num [u₁]) (by norm_num [u₁])
          (by simpa using heq_pq) (by simpa using h2))
      · exact False.elim (hv_ne (by omega) (by omega))
      · exact Or.inr (Or.inr (Or.inr (check_quad_edge_normal ![0, 2] ![0, 0] ![5, 50] u₄
          (vec2_ne_of_one (by norm_num)) hu₄ hv (by norm_num [u₄]) (by norm_num [u₄])
          (by simpa using heq_pq.symm)
          (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith))))
      · exact Or.inl (check_quad_edge_normal ![0, 0] ![5, 50] ![3, 31] u₁
          (vec2_ne_of_zero (by norm_num)) hu₁ hv (by norm_num [u₁]) (by norm_num [u₁])
          (by simpa using heq_pq.symm)
          (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith))
      · exact absurd rfl hpq
      · exact Or.inr (Or.inl (check_quad_edge_normal ![5, 50] ![3, 31] ![0, 0] u₂
          (vec2_ne_of_zero (by norm_num)) hu₂ hv (by norm_num [u₂]) (by norm_num [u₂])
          (by simpa using heq_pq) (by simpa using h0)))
      · exact False.elim (hv_ne (by omega) (by omega))
      · exact False.elim (hv_ne (by omega) (by omega))
      · exact Or.inr (Or.inl (check_quad_edge_normal ![5, 50] ![3, 31] ![0, 0] u₂
          (vec2_ne_of_zero (by norm_num)) hu₂ hv (by norm_num [u₂]) (by norm_num [u₂])
          (by simpa using heq_pq.symm)
          (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)))
      · exact absurd rfl hpq
      · exact Or.inr (Or.inr (Or.inl (check_quad_edge_normal ![3, 31] ![0, 2] ![0, 0] u₃
          (vec2_ne_of_zero (by norm_num)) hu₃ hv (by norm_num [u₃]) (by norm_num [u₃])
          (by simpa using heq_pq) (by simpa using h0))))
      · exact Or.inr (Or.inr (Or.inr (check_quad_edge_normal ![0, 2] ![0, 0] ![5, 50] u₄
          (vec2_ne_of_one (by norm_num)) hu₄ hv (by norm_num [u₄]) (by norm_num [u₄])
          (by simpa using heq_pq) (by simpa using h1))))
      · exact False.elim (hv_ne (by omega) (by omega))
      · exact Or.inr (Or.inr (Or.inl (check_quad_edge_normal ![3, 31] ![0, 2] ![0, 0] u₃
          (vec2_ne_of_zero (by norm_num)) hu₃ hv (by norm_num [u₃]) (by norm_num [u₃])
          (by simpa using heq_pq.symm)
          (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith))))
      · exact absurd rfl hpq
    · intro hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨hu₁, ![0, 0], Finset.mem_filter.mpr ⟨by simp [SQ], by rw [hsupQ1]; norm_num [u₁]⟩,
          ![5, 50], Finset.mem_filter.mpr ⟨by simp [SQ], by rw [hsupQ1]; norm_num [u₁]⟩,
          vec2_ne_of_zero (by norm_num)⟩
      · exact ⟨hu₂, ![5, 50], Finset.mem_filter.mpr ⟨by simp [SQ], by rw [hsupQ2]; norm_num [u₂]⟩,
          ![3, 31], Finset.mem_filter.mpr ⟨by simp [SQ], by rw [hsupQ2]; norm_num [u₂]⟩,
          vec2_ne_of_zero (by norm_num)⟩
      · exact ⟨hu₃, ![3, 31], Finset.mem_filter.mpr ⟨by simp [SQ], by rw [hsupQ3]; norm_num [u₃]⟩,
          ![0, 2], Finset.mem_filter.mpr ⟨by simp [SQ], by rw [hsupQ3]; norm_num [u₃]⟩,
          vec2_ne_of_zero (by norm_num)⟩
      · exact ⟨hu₄, ![0, 2], Finset.mem_filter.mpr ⟨by simp [SQ], by rw [hsupQ4]; norm_num [u₄]⟩,
          ![0, 0], Finset.mem_filter.mpr ⟨by simp [SQ], by rw [hsupQ4]; norm_num [u₄]⟩,
          vec2_ne_of_one (by norm_num)⟩
  have hu1_not : u₁ ∉ ({u₂, u₃, u₄} : Finset (Fin 2 → ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨vec2_ne_of_zero (by norm_num [u₁, u₂]), vec2_ne_of_zero (by norm_num [u₁, u₃]),
      vec2_ne_of_zero (by norm_num [u₁, u₄])⟩
  have hu2_not : u₂ ∉ ({u₃, u₄} : Finset (Fin 2 → ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨vec2_ne_of_zero (by norm_num [u₂, u₃]), vec2_ne_of_zero (by norm_num [u₂, u₄])⟩
  have hu3_not : u₃ ∉ ({u₄} : Finset (Fin 2 → ℤ)) := by
    simp only [Finset.mem_singleton]
    exact vec2_ne_of_zero (by norm_num [u₃, u₄])
  have hmv : normMixedArea P Q = 7 := by
    rw [normMixedArea_eq_sum_supportVal_mul_latticeSegLength_latticePolygon hP hQ, hU,
      Finset.sum_insert hu1_not, Finset.sum_insert hu2_not, Finset.sum_insert hu3_not,
      Finset.sum_singleton, hface1, hface2, hface3, hface4,
      latticeSegLength_latticeSeg, latticeSegLength_latticeSeg,
      latticeSegLength_latticeSeg, latticeSegLength_latticeSeg,
      supportVal_latticePolytope hSP u₁, supportVal_latticePolytope hSP u₂,
      supportVal_latticePolytope hSP u₃, supportVal_latticePolytope hSP u₄]
    have h1 : SP.sup' hSP (fun z ↦ z 0 * u₁ 0 + z 1 * u₁ 1) = 0 := by rw [sup'_quad]; norm_num [u₁]
    have h2 : SP.sup' hSP (fun z ↦ z 0 * u₂ 0 + z 1 * u₂ 1) = 3 := by rw [sup'_quad]; norm_num [u₂]
    have h3 : SP.sup' hSP (fun z ↦ z 0 * u₃ 0 + z 1 * u₃ 1) = 4 := by rw [sup'_quad]; norm_num [u₃]
    have h4 : SP.sup' hSP (fun z ↦ z 0 * u₄ 0 + z 1 * u₄ 1) = 0 := by rw [sup'_quad]; norm_num [u₄]
    have l1 : Int.gcd ((![5, 50] : Fin 2 → ℤ) 0 - ![0, 0] 0)
        ((![5, 50] : Fin 2 → ℤ) 1 - ![0, 0] 1) = 5 := by decide
    have l2 : Int.gcd ((![3, 31] : Fin 2 → ℤ) 0 - ![5, 50] 0)
        ((![3, 31] : Fin 2 → ℤ) 1 - ![5, 50] 1) = 1 := by decide
    have l3 : Int.gcd ((![0, 2] : Fin 2 → ℤ) 0 - ![3, 31] 0)
        ((![0, 2] : Fin 2 → ℤ) 1 - ![3, 31] 1) = 1 := by decide
    have l4 : Int.gcd ((![0, 0] : Fin 2 → ℤ) 0 - ![0, 2] 0)
        ((![0, 0] : Fin 2 → ℤ) 1 - ![0, 2] 1) = 2 := by decide
    rw [h1, h2, h3, h4, l1, l2, l3, l4]; norm_num
  exact ⟨P, Q, hP, hQ, by norm_num [hPw], by norm_num [hmv], by norm_num [hQw]⟩

/-- Remark 4.6: `{0, 3} ∪ ℤ_{≥ 5} ⊆ diagramSection ![0, 1] 30 50`. -/
theorem diagramSection_30_50_supset {v : ℕ} (hv : v = 0 ∨ v = 3 ∨ 5 ≤ v) :
    v ∈ diagramSection ![0, 1] 30 50 := by
  have hsemi := prop_4_3_semigroup isPrimitiveVec_e2 (w₁ := 30) (w₂ := 50)
    (Or.inl ⟨by decide, by decide⟩)
  have hgen : ∀ m₁ m₂ : ℕ, 3 * m₁ + 5 * m₂ ∈ diagramSection ![0, 1] 30 50 := by
    intro m₁ m₂
    have h := hsemi m₁ m₂
    have h3 : 30 / Nat.gcd 30 50 = 3 := by decide
    have h5 : 50 / Nat.gcd 30 50 = 5 := by decide
    rw [h3, h5, mul_comm m₁ 3, mul_comm m₂ 5] at h
    exact h
  rcases hv with rfl | rfl | hv5
  · exact hgen 0 0
  · exact hgen 1 0
  · by_cases h7 : v = 7
    · exact h7 ▸ seven_mem_diagramSection_30_50
    · by_cases h5 : v = 5
      · exact h5 ▸ hgen 0 1
      · by_cases h6 : v = 6
        · exact h6 ▸ hgen 2 0
        · have hv8 : 8 ≤ v := by omega
          have hr : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2 := by omega
          rcases hr with hr0 | hr1 | hr2
          · exact (show 3 * (v / 3) + 5 * 0 = v by omega) ▸ hgen (v / 3) 0
          · exact (show 3 * ((v - 10) / 3) + 5 * 2 = v by omega) ▸ hgen ((v - 10) / 3) 2
          · exact (show 3 * ((v - 5) / 3) + 5 * 1 = v by omega) ▸ hgen ((v - 5) / 3) 1

/-! ### Exclusion of segment, homothetic, and Figure 4.4 families for `(30, 4, 50)` -/

private lemma remark_4_6_seg_left_aux {P Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hQ : IsLatticePolygon Q) {u : Fin 2 → ℤ} (hu : LatticePolytope.IsPrimitiveVec u)
    (hPseg : IsLatticeSeg P) (hv : normMixedArea P Q = 4)
    {w₁ w₂ : ℕ} (hw12 : (w₁ = 30 ∧ w₂ = 50) ∨ (w₁ = 50 ∧ w₂ = 30))
    (hPu : dirLatticeWidth u P = (w₁ : ℝ)) (hQu : dirLatticeWidth u Q = (w₂ : ℝ)) : False := by
  classical
  obtain ⟨a, b, rfl⟩ := isLatticeSeg_iff.mp hPseg
  have hne : b - a ≠ 0 := by
    intro h0
    have hab : a = b := (sub_eq_zero.mp h0).symm
    subst hab
    rw [dirLatticeWidth_latticeSeg] at hPu
    simp only [sub_self, zero_mul, add_zero, Int.cast_zero, abs_zero] at hPu
    rcases hw12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num at hPu
  obtain ⟨g, w, hg_pos, hw_prim, hba_eq, _⟩ := LatticePolytope.exists_primitiveVec_direction hne
  have hba0 : b 0 - a 0 = (g : ℤ) * w 0 := congrFun hba_eq 0
  have hba1 : b 1 - a 1 = (g : ℤ) * w 1 := congrFun hba_eq 1
  have hlen : latticeSegLength (latticeSeg a b) = g := by
    rw [latticeSegLength_latticeSeg, hba0, hba1, Int.gcd_mul_left, Int.natAbs_natCast,
      int_gcd_eq_of_isPrimitiveVec hw_prim, mul_one]
  let uP : Fin 2 → ℤ := ![-w 1, w 0]
  have huP : LatticePolytope.IsPrimitiveVec uP := by
    apply isPrimitiveVec_of_int_gcd_one
    simpa [uP, Int.gcd_comm] using int_gcd_eq_of_isPrimitiveVec hw_prim
  have horth : (b 0 - a 0) * uP 0 + (b 1 - a 1) * uP 1 = 0 := by
    simp only [uP, hba0, hba1, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hmv := normMixedArea_latticePolygon_latticeSeg hQ huP horth
  rw [normMixedArea_comm, hv, hlen] at hmv
  obtain ⟨h, hh⟩ := hQ.exists_nat_eq_dirLatticeWidth uP
  rw [hh] at hmv
  have hhg : h * g = 4 := by exact_mod_cast hmv.symm
  let M : ℤ := w 0 * u 0 + w 1 * u 1
  have hP_width : g * M.natAbs = w₁ := by
    rw [dirLatticeWidth_latticeSeg] at hPu
    have hdot : (b 0 - a 0) * u 0 + (b 1 - a 1) * u 1 = (g : ℤ) * M := by
      simp only [hba0, hba1, M]; ring
    rw [hdot] at hPu
    have hcast : ((g * M.natAbs : ℕ) : ℝ) = |(((g : ℤ) * M : ℤ) : ℝ)| := by
      rw [Nat.cast_mul, Int.cast_mul, Int.cast_natCast, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg g), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [← hcast] at hPu
    exact_mod_cast hPu
  have hg_le : g = 1 ∨ g = 2 := by
    have hg_le4 : g ≤ 4 := Nat.le_of_dvd (by decide) ⟨h, by linarith⟩
    interval_cases g
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega
    · rcases hw12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hQ_alt := hQ
  rw [isLatticePolygon_iff] at hQ_alt
  obtain ⟨⟨S, rfl⟩, hSne⟩ := hQ_alt
  have hS : S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty.mp h0, AlgebraicGeometry.latticePolytope_empty] at hSne
    exact Set.not_nonempty_empty hSne
  obtain ⟨p, hpS, hp_max⟩ := S.exists_mem_eq_sup' hS (fun z : Fin 2 → ℤ ↦ z 0 * u 0 + z 1 * u 1)
  obtain ⟨q, hqS, hq_min⟩ := S.exists_mem_eq_inf' hS (fun z : Fin 2 → ℤ ↦ z 0 * u 0 + z 1 * u 1)
  have hQu_eq : (p 0 - q 0) * u 0 + (p 1 - q 1) * u 1 = (w₂ : ℤ) := by
    rw [dirLatticeWidth_latticePolytope hS u] at hQu
    have hs1 : S.sup' hS (fun z : Fin 2 → ℤ ↦ z 0 * u 0 + z 1 * u 1) = p 0 * u 0 + p 1 * u 1 :=
      hp_max
    have hs2 : S.sup' hS (fun z : Fin 2 → ℤ ↦ z 0 * (-u 0) + z 1 * (-u 1)) =
        -(q 0 * u 0 + q 1 * u 1) := by
      refine le_antisymm (Finset.sup'_le _ _ fun z hz ↦ ?_) ?_
      · have := Finset.inf'_le (fun y : Fin 2 → ℤ ↦ y 0 * u 0 + y 1 * u 1) hz
        rw [hq_min] at this; linarith
      · have := Finset.le_sup' (fun y : Fin 2 → ℤ ↦ y 0 * (-u 0) + y 1 * (-u 1)) hqS
        linarith
    rw [hs1, hs2] at hQu
    have hZ : p 0 * u 0 + p 1 * u 1 + -(q 0 * u 0 + q 1 * u 1) = (w₂ : ℤ) := by
      exact_mod_cast hQu
    linarith
  let B : ℤ := (p 0 - q 0) * uP 0 + (p 1 - q 1) * uP 1
  have hB_abs : B.natAbs ≤ h := by
    rw [dirLatticeWidth_latticePolytope hS uP] at hh
    have h1 := Finset.le_sup' (fun z : Fin 2 → ℤ ↦ z 0 * uP 0 + z 1 * uP 1) hpS
    have h2 := Finset.le_sup' (fun z : Fin 2 → ℤ ↦ z 0 * (-uP 0) + z 1 * (-uP 1)) hqS
    have h3 := Finset.le_sup' (fun z : Fin 2 → ℤ ↦ z 0 * uP 0 + z 1 * uP 1) hqS
    have h4 := Finset.le_sup' (fun z : Fin 2 → ℤ ↦ z 0 * (-uP 0) + z 1 * (-uP 1)) hpS
    have hhZ : S.sup' hS (fun z : Fin 2 → ℤ ↦ z 0 * uP 0 + z 1 * uP 1) +
        S.sup' hS (fun z : Fin 2 → ℤ ↦ z 0 * (-uP 0) + z 1 * (-uP 1)) = (h : ℤ) := by
      exact_mod_cast hh
    have hle1 : B ≤ (h : ℤ) := by dsimp only [B]; linarith
    have hle2 : -B ≤ (h : ℤ) := by dsimp only [B]; linarith
    omega
  have hA0 : u 0 * B = (p 1 - q 1) * M - (w₂ : ℤ) * w 1 := by
    simp only [B, uP, M, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -w 1 * hQu_eq
  have hA1 : u 1 * B = -(p 0 - q 0) * M + (w₂ : ℤ) * w 0 := by
    simp only [B, uP, M, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination w 0 * hQu_eq
  have h5_dvd_M : (5 : ℤ) ∣ M := by
    have h5_dvd_abs : 5 ∣ M.natAbs := by
      rcases hw12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hg_le with rfl | rfl <;> omega
    exact Int.natCast_dvd.mpr h5_dvd_abs
  have h5_dvd_w2 : (5 : ℤ) ∣ (w₂ : ℤ) := by
    rcases hw12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h5_dvd_u0B : (5 : ℤ) ∣ u 0 * B := by
    rw [hA0]
    exact dvd_sub (dvd_mul_of_dvd_right h5_dvd_M _) (dvd_mul_of_dvd_left h5_dvd_w2 _)
  have h5_dvd_u1B : (5 : ℤ) ∣ u 1 * B := by
    rw [hA1]
    exact dvd_add (dvd_mul_of_dvd_right h5_dvd_M _) (dvd_mul_of_dvd_left h5_dvd_w2 _)
  have h5_dvd_B : (5 : ℤ) ∣ B := by
    have hbez := Int.gcd_eq_gcd_ab (u 0) (u 1)
    rw [int_gcd_eq_of_isPrimitiveVec hu, Int.natCast_one] at hbez
    have hlin : B = (u 0).gcdA (u 1) * (u 0 * B) + (u 0).gcdB (u 1) * (u 1 * B) := by
      linear_combination B * hbez
    rw [hlin]
    exact dvd_add (dvd_mul_of_dvd_right h5_dvd_u0B _) (dvd_mul_of_dvd_right h5_dvd_u1B _)
  have hB_zero : B = 0 := by
    have h5_nat : 5 ∣ B.natAbs := Int.natCast_dvd.mp h5_dvd_B
    have hh_le : h ≤ 4 := by rcases hg_le with rfl | rfl <;> omega
    rcases h5_nat with ⟨k, hk⟩
    omega
  rw [hB_zero, mul_zero] at hA0 hA1
  have hM_dvd_w2 : M ∣ (w₂ : ℤ) := by
    have hbez := Int.gcd_eq_gcd_ab (w 0) (w 1)
    rw [int_gcd_eq_of_isPrimitiveVec hw_prim, Int.natCast_one] at hbez
    have hlin : (w₂ : ℤ) =
        (w 0).gcdA (w 1) * ((w₂ : ℤ) * w 0) + (w 0).gcdB (w 1) * ((w₂ : ℤ) * w 1) := by
      linear_combination (w₂ : ℤ) * hbez
    rw [hlin]
    have hd0 : M ∣ (w₂ : ℤ) * w 0 := ⟨p 0 - q 0, by linarith⟩
    have hd1 : M ∣ (w₂ : ℤ) * w 1 := ⟨p 1 - q 1, by linarith⟩
    exact dvd_add (dvd_mul_of_dvd_right hd0 _) (dvd_mul_of_dvd_right hd1 _)
  have hM_nat_dvd : M.natAbs ∣ w₂ := by
    simpa using Int.natAbs_dvd_natAbs.mpr hM_dvd_w2
  rcases hM_nat_dvd with ⟨k, hk⟩
  rcases hw12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hg_le with rfl | rfl
  · have hM : M.natAbs = 30 := by omega
    rw [hM] at hk; omega
  · have hM : M.natAbs = 15 := by omega
    rw [hM] at hk; omega
  · have hM : M.natAbs = 50 := by omega
    rw [hM] at hk; omega
  · have hM : M.natAbs = 25 := by omega
    rw [hM] at hk; omega

/-- Remark 4.6 (infinite segment family): no pair `(P, Q)` of lattice polygons with `V(P, Q) = 4`
where at least one polygon is a lattice segment can have directional lattice widths `(30, 50)` or
`(50, 30)` along any primitive vector `u`. -/
theorem remark_4_6_not_realized_by_seg {P Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsLatticePolygon P) (hQ : IsLatticePolygon Q)
    {u : Fin 2 → ℤ} (hu : LatticePolytope.IsPrimitiveVec u)
    (hseg : IsLatticeSeg P ∨ IsLatticeSeg Q) (hv : normMixedArea P Q = 4) :
    (dirLatticeWidth u P, dirLatticeWidth u Q) ≠ ((30 : ℝ), (50 : ℝ)) ∧
      (dirLatticeWidth u P, dirLatticeWidth u Q) ≠ ((50 : ℝ), (30 : ℝ)) := by
  constructor <;> intro hpair
  · have hPu : dirLatticeWidth u P = 30 := congrArg Prod.fst hpair
    have hQu : dirLatticeWidth u Q = 50 := congrArg Prod.snd hpair
    rcases hseg with hPs | hQs
    · exact remark_4_6_seg_left_aux hQ hu hPs hv (Or.inl ⟨rfl, rfl⟩) hPu hQu
    · exact remark_4_6_seg_left_aux hP hu hQs (by rw [normMixedArea_comm, hv])
        (Or.inr ⟨rfl, rfl⟩) hQu hPu
  · have hPu : dirLatticeWidth u P = 50 := congrArg Prod.fst hpair
    have hQu : dirLatticeWidth u Q = 30 := congrArg Prod.snd hpair
    rcases hseg with hPs | hQs
    · exact remark_4_6_seg_left_aux hQ hu hPs hv (Or.inr ⟨rfl, rfl⟩) hPu hQu
    · exact remark_4_6_seg_left_aux hP hu hQs (by rw [normMixedArea_comm, hv])
        (Or.inl ⟨rfl, rfl⟩) hQu hPu

/-- Remark 4.6 (homothetic family): if one lattice polygon is a lattice translate of a natural
multiple of the other, then their directional lattice widths cannot be `(30, 50)` or `(50, 30)`. -/
theorem remark_4_6_not_realized_by_homothetic {P Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsLatticePolygon P) (hQ : IsLatticePolygon Q) (u : Fin 2 → ℤ)
    (hhom : (∃ (lam : ℕ) (b : Fin 2 → ℤ),
        Q = AlgebraicGeometry.intToEuclidean 2 b +ᵥ ((lam : ℝ) • P)) ∨
      (∃ (lam : ℕ) (b : Fin 2 → ℤ),
        P = AlgebraicGeometry.intToEuclidean 2 b +ᵥ ((lam : ℝ) • Q))) :
    (dirLatticeWidth u P, dirLatticeWidth u Q) ≠ ((30 : ℝ), (50 : ℝ)) ∧
      (dirLatticeWidth u P, dirLatticeWidth u Q) ≠ ((50 : ℝ), (30 : ℝ)) := by
  have hmul : ∀ {A B : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsLatticePolygon A)
      (lam : ℕ) (b : Fin 2 → ℤ),
      B = AlgebraicGeometry.intToEuclidean 2 b +ᵥ ((lam : ℝ) • A) →
      dirLatticeWidth u B = (lam : ℝ) * dirLatticeWidth u A := by
    intro A B hA lam b rfl
    have hcoe : (((0 : ℝ) • hA.toConvexBody + (lam : ℝ) • hA.toConvexBody :
        ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) =
        (lam : ℝ) • A := by
      rw [ConvexBody.coe_add, ConvexBody.coe_smul, ConvexBody.coe_smul, hA.coe_toConvexBody,
        zero_smul_set hA.nonempty]
      simp
    have hsmul_ne : ((lam : ℝ) • A).Nonempty := hA.nonempty.smul_set
    have hsmul_bdd : Bornology.IsBounded ((lam : ℝ) • A) := by
      rw [← hcoe]
      exact ((0 : ℝ) • hA.toConvexBody + (lam : ℝ) • hA.toConvexBody).isBounded
    rw [dirLatticeWidth_def, dirLatticeWidth_def,
      dirWidth_vadd (AlgebraicGeometry.intToEuclidean 2 b) hsmul_ne hsmul_bdd,
      ← hcoe, dirWidth_add_smul _ le_rfl (Nat.cast_nonneg lam) hA.toConvexBody hA.toConvexBody,
      hA.coe_toConvexBody]
    ring
  constructor <;> intro hpair
  · have hPu : dirLatticeWidth u P = 30 := congrArg Prod.fst hpair
    have hQu : dirLatticeWidth u Q = 50 := congrArg Prod.snd hpair
    rcases hhom with ⟨lam, b, hQeq⟩ | ⟨lam, b, hPeq⟩
    · have h50 : (50 : ℝ) = (lam : ℝ) * 30 := by rw [← hQu, hmul hP lam b hQeq, hPu]
      have hnat : 50 = lam * 30 := by exact_mod_cast h50
      omega
    · have h30 : (30 : ℝ) = (lam : ℝ) * 50 := by rw [← hPu, hmul hQ lam b hPeq, hQu]
      have hnat : 30 = lam * 50 := by exact_mod_cast h30
      omega
  · have hPu : dirLatticeWidth u P = 50 := congrArg Prod.fst hpair
    have hQu : dirLatticeWidth u Q = 30 := congrArg Prod.snd hpair
    rcases hhom with ⟨lam, b, hQeq⟩ | ⟨lam, b, hPeq⟩
    · have h30 : (30 : ℝ) = (lam : ℝ) * 50 := by rw [← hQu, hmul hP lam b hQeq, hPu]
      have hnat : 30 = lam * 50 := by exact_mod_cast h30
      omega
    · have h50 : (50 : ℝ) = (lam : ℝ) * 30 := by rw [← hPu, hmul hQ lam b hPeq, hQu]
      have hnat : 50 = lam * 30 := by exact_mod_cast h50
      omega

/-- The three non-homothetic pairs of lattice polygons of normalized mixed area `4` depicted in
Figure 4.4 of `arXiv:2602.16104`. -/
noncomputable def fig44Pair :
    Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) × Set (EuclideanSpace ℝ (Fin 2))
  | 0 => (AlgebraicGeometry.latticePolytope ({![0, 0], ![2, 0], ![1, 1], ![0, 1]} : Finset _),
          AlgebraicGeometry.latticePolytope ({![0, 0], ![3, 0], ![2, 1], ![0, 1]} : Finset _))
  | 1 => (AlgebraicGeometry.latticePolytope ({![0, 0], ![3, 0], ![0, 1]} : Finset _),
          AlgebraicGeometry.latticePolytope ({![0, 0], ![4, 0], ![0, 1]} : Finset _))
  | 2 => (AlgebraicGeometry.latticePolytope ({![0, 0], ![1, 0], ![1, 1], ![0, 1]} : Finset _),
          AlgebraicGeometry.latticePolytope ({![0, 0], ![3, 0], ![3, 1], ![0, 1]} : Finset _))

/-- Remark 4.6 (non-homothetic Figure 4.4 pairs): none of the three pairs in `fig44Pair`, under
any affine unimodular transformation `(A, b)` and any primitive direction `u`, has directional
lattice widths `(30, 50)` or `(50, 30)`. -/
theorem remark_4_6_not_realized_by_fig_4_4 (k : Fin 3)
    (A : Matrix.GeneralLinearGroup (Fin 2) ℤ) (b : Fin 2 → ℤ)
    {u : Fin 2 → ℤ} (hu : LatticePolytope.IsPrimitiveVec u) :
    (dirLatticeWidth u (unimodularAffine A b '' (fig44Pair k).1),
      dirLatticeWidth u (unimodularAffine A b '' (fig44Pair k).2)) ≠ ((30 : ℝ), (50 : ℝ)) ∧
    (dirLatticeWidth u (unimodularAffine A b '' (fig44Pair k).1),
      dirLatticeWidth u (unimodularAffine A b '' (fig44Pair k).2)) ≠ ((50 : ℝ), (30 : ℝ)) := by
  let v : Fin 2 → ℤ := (A : Matrix (Fin 2) (Fin 2) ℤ)ᵀ *ᵥ u
  have hv_prim : LatticePolytope.IsPrimitiveVec v :=
    hu.mulVec_gl (LatticePolytope.transposeGL A)
  have hv_gcd : Int.gcd (v 0) (v 1) = 1 := int_gcd_eq_of_isPrimitiveVec hv_prim
  have hne : ∀ (w₁ w₂ : ℕ), (w₁ = 30 ∧ w₂ = 50) ∨ (w₁ = 50 ∧ w₂ = 30) →
      dirLatticeWidth v (fig44Pair k).1 = (w₁ : ℝ) →
      dirLatticeWidth v (fig44Pair k).2 = (w₂ : ℝ) → False := by
    intro w₁ w₂ hw12 h1 h2
    fin_cases k
    · dsimp only [fig44Pair] at h1 h2
      rw [dirLatticeWidth_latticePolytope_quad] at h1 h2
      have h1Z := Int.cast_injective (α := ℝ) (h1.trans (Int.cast_natCast w₁).symm)
      have h2Z := Int.cast_injective (α := ℝ) (h2.trans (Int.cast_natCast w₂).symm)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1Z h2Z
      rcases hw12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · dsimp only [fig44Pair] at h1 h2
      rw [dirLatticeWidth_latticePolytope_triple] at h1 h2
      have h1Z := Int.cast_injective (α := ℝ) (h1.trans (Int.cast_natCast w₁).symm)
      have h2Z := Int.cast_injective (α := ℝ) (h2.trans (Int.cast_natCast w₂).symm)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1Z h2Z
      rcases hw12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · dsimp only [fig44Pair] at h1 h2
      rw [dirLatticeWidth_latticePolytope_quad] at h1 h2
      have h1Z := Int.cast_injective (α := ℝ) (h1.trans (Int.cast_natCast w₁).symm)
      have h2Z := Int.cast_injective (α := ℝ) (h2.trans (Int.cast_natCast w₂).symm)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1Z h2Z
      rcases hw12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hv_cases : (v 0 = 10 ∨ v 0 = -10) ∧ (v 1 = 20 ∨ v 1 = -20) := by omega
        rcases hv_cases with ⟨h0 | h0, h1c | h1c⟩ <;>
          rw [h0, h1c] at hv_gcd <;> exact absurd hv_gcd (by decide)
      · omega
  have hP_lat : IsLatticePolygon (fig44Pair k).1 := by
    fin_cases k <;> exact isLatticePolygon_latticePolytope ⟨![0, 0], by simp⟩
  have hQ_lat : IsLatticePolygon (fig44Pair k).2 := by
    fin_cases k <;> exact isLatticePolygon_latticePolytope ⟨![0, 0], by simp⟩
  rw [dirLatticeWidth_image_unimodularAffine A b u hP_lat.nonempty hP_lat.isBounded,
    dirLatticeWidth_image_unimodularAffine A b u hQ_lat.nonempty hQ_lat.isBounded]
  constructor <;> intro hpair
  · exact hne 30 50 (Or.inl ⟨rfl, rfl⟩) (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)
  · exact hne 50 30 (Or.inr ⟨rfl, rfl⟩) (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)

/-- Remark 4.6: `4 ∉ Φ_{30, 50}` (no pair of lattice polygons with widths `(30, 50)` along
`e₂` has normalized mixed area `4`). -/
theorem four_not_mem_diagramSection_30_50 : 4 ∉ diagramSection ![0, 1] 30 50 := by
  rw [mem_diagramSection_iff, mem_discreteDiagram_iff]
  rintro ⟨P, Q, hP, hQ, hw1, hv, hw2⟩
  have hseg_or := normMixedArea_lt_gcd_e2_imp_isLatticeSeg_or_div_le hP hQ
    (by decide : 0 < 30) (by decide : 0 < 50)
    (by simpa using hw1) (by simpa using hw2) (by simpa using hv)
    (by decide : 0 < 4) (by decide : 4 < Nat.gcd 30 50)
  have hPseg : IsLatticeSeg P := by
    rcases hseg_or with ⟨hseg, _⟩ | hbad
    · exact hseg
    · exact absurd hbad (by decide)
  have hneq := (remark_4_6_not_realized_by_seg hP hQ isPrimitiveVec_e2 (Or.inl hPseg)
    (by norm_num [← hv])).1
  exact hneq (Prod.ext (by norm_num [← hw1]) (by norm_num [← hw2]))

/-- Remark 4.6: complete characterization `Φ_{30, 50} = {0, 3} ∪ ℤ_{≥ 5}` in direction `e₂`. -/
theorem diagramSection_30_50_eq :
    diagramSection ![0, 1] 30 50 = {v : ℕ | v = 0 ∨ v = 3 ∨ 5 ≤ v} := by
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hmem
    by_cases hv4 : v = 4
    · exact absurd (hv4 ▸ hmem) four_not_mem_diagramSection_30_50
    rw [mem_diagramSection_iff, mem_discreteDiagram_iff] at hmem
    rcases hmem with ⟨P, Q, hP, hQ, hw1, hv, hw2⟩
    dsimp only at hw1 hv hw2
    rcases prop_4_2_diagram_gap hP hQ isPrimitiveVec_e2 hw1 hw2 hv with rfl | hle
    · exact Or.inl rfl
    · have hmin : min (Nat.gcd 30 50) (min (30 / Nat.gcd 30 50) (50 / Nat.gcd 30 50)) = 3 := by
        decide
      rw [hmin] at hle
      omega
  · exact diagramSection_30_50_supset

/-- Remark 4.6: complete characterization `Φ_{30, 50} = {0, 3} ∪ ℤ_{≥ 5}` in any primitive
direction `u`. -/
theorem diagramSection_30_50_eq_of_isPrimitiveVec {u : Fin 2 → ℤ}
    (hu : LatticePolytope.IsPrimitiveVec u) :
    diagramSection u 30 50 = {v : ℕ | v = 0 ∨ v = 3 ∨ 5 ≤ v} := by
  rw [diagramSection_eq_of_isPrimitiveVec hu isPrimitiveVec_e2, diagramSection_30_50_eq]

end Papers.arxiv_2602_16104
