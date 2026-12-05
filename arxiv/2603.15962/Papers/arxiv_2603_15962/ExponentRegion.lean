module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ana Čolović, Xinyu Gao, "Boundedness of
   Bilinear Bessel Potentials", arXiv:2603.15962, https://arxiv.org/abs/2603.15962. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15962.CriticalFiber
public import Papers.arxiv_2603_15962.FractionalSurface
public import Papers.arxiv_2603_15962.NecessaryConditions

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Geometry of the Exponent Region and Complete Boundedness Classification

Section 8 ("Geometry of the Exponent Region") and Section 1 synthesis of Ana Čolović and
Xinyu Gao, *Notes on Bilinear Bessel Potentials* (`arXiv:2603.15962v1`), proved under standard Lean
axioms:

1. **Section 8 polytope vertices and region predicates**:
   defines the nine Section 8 polytope vertices in `(1 / p, 1 / q, 1 / r)` reciprocal coordinates
   (`polytopeP0`, `polytopeP01`, `polytopeP10`, `polytopeP11` on the Lebesgue plane, and
   `polytopeQ1`, `polytopeQ2`, `polytopeQ3`, `polytopeQ4`, `polytopeQ5` on the fractional plane),
   together with the exact weak-type region predicate `IsWeakPolytopeExponent`, the red fractional
   boundary `IsRedBoundaryExponent`, and the strong-type region predicate
   `IsStrongPolytopeExponent`, plus vertex and boundary edge membership lemmas.
2. **Complete polytope boundedness and exact `↔` characterizations**:
   * `exists_eLorentzNorm_bilinearBesselPotential_weakPolytope` and
     `memLorentz_bilinearBesselPotential_weakPolytope` establish weak-type `L^p × L^q → L^{r, ∞}`
     boundedness across the full weak polytope.
   * `exists_eLpNorm_bilinearBesselPotential_strongPolytope` and
     `memLp_bilinearBesselPotential_strongPolytope` establish strong-type `L^p × L^q → L^r`
     boundedness across the full blue polytope.
   * `exists_bilinearBesselPotential_weak_bound_iff` and
     `exists_bilinearBesselPotential_strong_bound_iff` give exact `↔` characterizations of
     weak-type and strong-type boundedness across all `1 ≤ p, q ≤ ∞` and `r ≠ 0`.
   * Exact fractional Lorentz index `↔` characterizations across all fractional regimes
     (`exists_bilinearBesselPotential_fractional_interior_lorentz_iff`,
     `exists_bilinearBesselPotential_fractional_top_right_lorentz_iff`,
     `exists_bilinearBesselPotential_fractional_top_left_lorentz_iff`,
     `exists_bilinearBesselPotential_fractional_one_right_lorentz_iff`,
     `exists_bilinearBesselPotential_fractional_one_left_lorentz_iff`,
     `exists_bilinearBesselPotential_fractional_one_top_lorentz_iff`,
     `exists_bilinearBesselPotential_fractional_top_one_lorentz_iff`).
3. **Intended-domain non-vacuity on `EuclideanSpace ℝ (Fin 2)`**:
   verifies every face, edge, and failure boundary of the Section 8 polytope at `d = 2, s = 1`
   together with explicit `MemLp` indicator witnesses.

## Main declarations

* `Papers.arxiv_2603_15962.polytopeP0`, `Papers.arxiv_2603_15962.polytopeP01`,
  `Papers.arxiv_2603_15962.polytopeP10`, `Papers.arxiv_2603_15962.polytopeP11`,
  `Papers.arxiv_2603_15962.polytopeQ1`, `Papers.arxiv_2603_15962.polytopeQ2`,
  `Papers.arxiv_2603_15962.polytopeQ3`, `Papers.arxiv_2603_15962.polytopeQ4`,
  `Papers.arxiv_2603_15962.polytopeQ5`.
* `Papers.arxiv_2603_15962.IsWeakPolytopeExponent`,
  `Papers.arxiv_2603_15962.IsRedBoundaryExponent`,
  `Papers.arxiv_2603_15962.IsStrongPolytopeExponent`,
  `Papers.arxiv_2603_15962.vertices_invCoords_eq_polytope`,
  `Papers.arxiv_2603_15962.mem_convexHull_polytopeVertices_iff`,
  `Papers.arxiv_2603_15962.isWeakPolytopeExponent_iff_mem_convexHull`.
* `Papers.arxiv_2603_15962.exists_eLorentzNorm_bilinearBesselPotential_weakPolytope`,
  `Papers.arxiv_2603_15962.memLorentz_bilinearBesselPotential_weakPolytope`,
  `Papers.arxiv_2603_15962.exists_eLpNorm_bilinearBesselPotential_strongPolytope`,
  `Papers.arxiv_2603_15962.memLp_bilinearBesselPotential_strongPolytope`.
* `Papers.arxiv_2603_15962.exists_bilinearBesselPotential_weak_bound_iff`,
  `Papers.arxiv_2603_15962.exists_bilinearBesselPotential_strong_bound_iff`.
* `Papers.arxiv_2603_15962.exists_bilinearBesselPotential_fractional_interior_lorentz_iff`,
  `Papers.arxiv_2603_15962.exists_bilinearBesselPotential_fractional_top_right_lorentz_iff`,
  `Papers.arxiv_2603_15962.exists_bilinearBesselPotential_fractional_top_left_lorentz_iff`,
  `Papers.arxiv_2603_15962.exists_bilinearBesselPotential_fractional_one_right_lorentz_iff`,
  `Papers.arxiv_2603_15962.exists_bilinearBesselPotential_fractional_one_left_lorentz_iff`,
  `Papers.arxiv_2603_15962.exists_bilinearBesselPotential_fractional_one_top_lorentz_iff`,
  `Papers.arxiv_2603_15962.exists_bilinearBesselPotential_fractional_top_one_lorentz_iff`.
* `Papers.arxiv_2603_15962.eucl2_polytope_regions_inhabited`.

## Source correspondence

* `arxiv-version_1_.tex` (`arXiv:2603.15962v1`):
  Section 1 (lines 125–143) and Section 8 (lines 1245–1385).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15962

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Real

/-! ### Section 1: Section 8 Polytope Vertices and Region Predicates -/

section PolytopeGeometry

/-- Section 8 polytope vertex `P₀ = (0, 0, 0)` corresponding to `(p, q, r) = (∞, ∞, ∞)`. -/
def polytopeP0 : ℝ × ℝ × ℝ := (0, 0, 0)

/-- Definitional unfolding of `polytopeP0`. -/
@[simp, grind =] theorem polytopeP0_def : polytopeP0 = (0, 0, 0) := by rfl

/-- Section 8 polytope vertex `P₀₁` in `(1 / p, 1 / q, 1 / r)` coordinates `(1, 0, 1)`,
corresponding to `(p, q, r) = (1, ∞, 1)`. -/
def polytopeP01 : ℝ × ℝ × ℝ := (1, 0, 1)

/-- Definitional unfolding of `polytopeP01`. -/
@[simp, grind =] theorem polytopeP01_def : polytopeP01 = (1, 0, 1) := by rfl

/-- Section 8 polytope vertex `P₁₀` in `(1 / p, 1 / q, 1 / r)` coordinates `(0, 1, 1)`,
corresponding to `(p, q, r) = (∞, 1, 1)`. -/
def polytopeP10 : ℝ × ℝ × ℝ := (0, 1, 1)

/-- Definitional unfolding of `polytopeP10`. -/
@[simp, grind =] theorem polytopeP10_def : polytopeP10 = (0, 1, 1) := by rfl

/-- Section 8 polytope vertex `P₁₁ = (1, 1, 2)` corresponding to `(p, q, r) = (1, 1, 1 / 2)`. -/
def polytopeP11 : ℝ × ℝ × ℝ := (1, 1, 2)

/-- Definitional unfolding of `polytopeP11`. -/
@[simp, grind =] theorem polytopeP11_def : polytopeP11 = (1, 1, 2) := by rfl

/-- Section 8 polytope critical hollow vertex `Q₁ = (s / d, 0, 0)` corresponding to
`(p, q, r) = (d / s, ∞, ∞)`. -/
def polytopeQ1 (d s : ℝ) : ℝ × ℝ × ℝ := (s / d, 0, 0)

/-- Definitional unfolding of `polytopeQ1`. -/
@[simp, grind =] theorem polytopeQ1_def (d s : ℝ) : polytopeQ1 d s = (s / d, 0, 0) := by rfl

/-- Section 8 polytope critical hollow vertex `Q₂ = (0, s / d, 0)` corresponding to
`(p, q, r) = (∞, d / s, ∞)`. -/
def polytopeQ2 (d s : ℝ) : ℝ × ℝ × ℝ := (0, s / d, 0)

/-- Definitional unfolding of `polytopeQ2`. -/
@[simp, grind =] theorem polytopeQ2_def (d s : ℝ) : polytopeQ2 d s = (0, s / d, 0) := by rfl

/-- Section 8 polytope red vertex `Q₃ = (1, 0, 1 - s / d)` corresponding to
`(p, q, r) = (1, ∞, d / (d - s))`. -/
def polytopeQ3 (d s : ℝ) : ℝ × ℝ × ℝ := (1, 0, 1 - s / d)

/-- Definitional unfolding of `polytopeQ3`. -/
@[simp, grind =] theorem polytopeQ3_def (d s : ℝ) : polytopeQ3 d s = (1, 0, 1 - s / d) := by rfl

/-- Section 8 polytope red vertex `Q₄ = (0, 1, 1 - s / d)` corresponding to
`(p, q, r) = (∞, 1, d / (d - s))`. -/
def polytopeQ4 (d s : ℝ) : ℝ × ℝ × ℝ := (0, 1, 1 - s / d)

/-- Definitional unfolding of `polytopeQ4`. -/
@[simp, grind =] theorem polytopeQ4_def (d s : ℝ) : polytopeQ4 d s = (0, 1, 1 - s / d) := by rfl

/-- Section 8 polytope red vertex `Q₅ = (1, 1, 2 - s / d)` corresponding to
`(p, q, r) = (1, 1, d / (2 d - s))`. -/
def polytopeQ5 (d s : ℝ) : ℝ × ℝ × ℝ := (1, 1, 2 - s / d)

/-- Definitional unfolding of `polytopeQ5`. -/
@[simp, grind =] theorem polytopeQ5_def (d s : ℝ) : polytopeQ5 d s = (1, 1, 2 - s / d) := by rfl

/-- Weak-type exponent polytope for `𝒥_s`: `1 ≤ p, q ≤ ∞`, `r ≠ 0`, the admissible strip
`1 / p + 1 / q - s / d ≤ 1 / r ≤ 1 / p + 1 / q`, and exclusion of `1 / p + 1 / q ≥ s / d` when
`r = ∞` (the dashed critical segment `[Q₁, Q₂]` and supercritical `L^∞` boundary). -/
def IsWeakPolytopeExponent (d s : ℝ) (p q r : ℝ≥0∞) : Prop :=
  1 ≤ p ∧ 1 ≤ q ∧ r ≠ 0 ∧ IsAdmissibleExponentStrip d s p q r ∧
    (r = ∞ → IsSubcriticalLinftyExponent d s p q)

/-- Definitional unfolding of `IsWeakPolytopeExponent`. -/
@[simp, grind =]
theorem isWeakPolytopeExponent_iff (d s : ℝ) (p q r : ℝ≥0∞) :
    IsWeakPolytopeExponent d s p q r ↔
      1 ≤ p ∧ 1 ≤ q ∧ r ≠ 0 ∧ IsAdmissibleExponentStrip d s p q r ∧
        (r = ∞ → IsSubcriticalLinftyExponent d s p q) := by rfl

/-- Red boundary of the Section 8 polytope (`Q₃, Q₄, Q₅` and segments `(Q₃, Q₅)`, `(Q₄, Q₅)`):
exponents with `p = 1` or `q = 1` on the positive-`1 / r` fractional face `1 / r = 1 / p + 1 / q
- s / d`, where weak-type `L^{r, ∞}` holds while strong `L^r` fails. -/
def IsRedBoundaryExponent (d s : ℝ) (p q r : ℝ≥0∞) : Prop :=
  1 ≤ p ∧ 1 ≤ q ∧ (p = 1 ∨ q = 1) ∧ r ≠ 0 ∧ r ≠ ∞ ∧ IsFractionalExponent d s p q r

/-- Definitional unfolding of `IsRedBoundaryExponent`. -/
@[simp, grind =]
theorem isRedBoundaryExponent_iff (d s : ℝ) (p q r : ℝ≥0∞) :
    IsRedBoundaryExponent d s p q r ↔
      1 ≤ p ∧ 1 ≤ q ∧ (p = 1 ∨ q = 1) ∧ r ≠ 0 ∧ r ≠ ∞ ∧ IsFractionalExponent d s p q r := by rfl

/-- Blue strong-type exponent polytope of Section 8: weak-type polytope exponents outside the red
fractional boundary `IsRedBoundaryExponent`. -/
def IsStrongPolytopeExponent (d s : ℝ) (p q r : ℝ≥0∞) : Prop :=
  IsWeakPolytopeExponent d s p q r ∧ ¬ IsRedBoundaryExponent d s p q r

/-- Definitional unfolding of `IsStrongPolytopeExponent`. -/
@[simp, grind =]
theorem isStrongPolytopeExponent_iff (d s : ℝ) (p q r : ℝ≥0∞) :
    IsStrongPolytopeExponent d s p q r ↔
      IsWeakPolytopeExponent d s p q r ∧ ¬ IsRedBoundaryExponent d s p q r := by rfl

/-- Reciprocal coordinates of a triple `(p, q, r)` satisfy the polytope vertex equations. -/
theorem vertices_mem_polytope_summary {d s : ℝ} (hs : 0 < s) (hsd : s < d) :
    IsStrongPolytopeExponent d s ∞ ∞ ∞ ∧
      IsStrongPolytopeExponent d s 1 ∞ 1 ∧
      IsStrongPolytopeExponent d s ∞ 1 1 ∧
      IsStrongPolytopeExponent d s 1 1 (1 / 2) ∧
      ¬ IsWeakPolytopeExponent d s (ENNReal.ofReal (d / s)) ∞ ∞ ∧
      ¬ IsWeakPolytopeExponent d s ∞ (ENNReal.ofReal (d / s)) ∞ ∧
      IsRedBoundaryExponent d s 1 ∞ (ENNReal.ofReal (d / (d - s))) ∧
      IsRedBoundaryExponent d s ∞ 1 (ENNReal.ofReal (d / (d - s))) ∧
      IsRedBoundaryExponent d s 1 1 (ENNReal.ofReal (d / (2 * d - s))) := by
  have hd : 0 < d := hs.trans hsd
  have hsd0 : 0 < s / d := div_pos hs hd
  have hsd1 : s / d < 1 := (div_lt_one hd).mpr hsd
  have hds_pos : 0 < d - s := sub_pos.mpr hsd
  have h2ds_pos : 0 < 2 * d - s := by linarith
  have h12_0 : (1 / 2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h12_inv : ((1 / 2 : ℝ≥0∞)⁻¹).toReal = 2 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num
  have hds_inv : ((ENNReal.ofReal (d / s))⁻¹).toReal = s / d := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (div_pos hd hs).le, inv_div]
  have hq3_inv : ((ENNReal.ofReal (d / (d - s)))⁻¹).toReal = 1 - s / d := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (div_pos hd hds_pos).le, inv_div]
    field_simp [hd.ne']
  have hq5_inv : ((ENNReal.ofReal (d / (2 * d - s)))⁻¹).toReal = 2 - s / d := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (div_pos hd h2ds_pos).le, inv_div]
    field_simp [hd.ne']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨le_top, le_top, ENNReal.top_ne_zero, ?_, ?_⟩, fun h ↦ by
      simp [isFractionalExponent_iff, hsd0.ne'] at h⟩
    · simp only [isAdmissibleExponentStrip_iff, ENNReal.inv_top, ENNReal.toReal_zero, add_zero]
      exact ⟨by linarith, le_rfl⟩
    · intro _; simp only [isSubcriticalLinftyExponent_iff, ENNReal.inv_top, ENNReal.toReal_zero,
        add_zero]; exact hsd0
  · refine ⟨⟨le_rfl, le_top, one_ne_zero, ?_, fun h ↦ absurd h ENNReal.one_ne_top⟩, fun h ↦ ?_⟩
    · simp [isAdmissibleExponentStrip_iff, hsd0.le]
    · simp only [isRedBoundaryExponent_iff, isFractionalExponent_iff, inv_one, ENNReal.toReal_one,
        ENNReal.inv_top, ENNReal.toReal_zero, add_zero] at h
      linarith [h.2.2.2.2.2]
  · refine ⟨⟨le_top, le_rfl, one_ne_zero, ?_, fun h ↦ absurd h ENNReal.one_ne_top⟩, fun h ↦ ?_⟩
    · simp [isAdmissibleExponentStrip_iff, hsd0.le]
    · simp only [isRedBoundaryExponent_iff, isFractionalExponent_iff, inv_one, ENNReal.toReal_one,
        ENNReal.inv_top, ENNReal.toReal_zero, zero_add] at h
      linarith [h.2.2.2.2.2]
  · refine ⟨⟨le_rfl, le_rfl, h12_0, ?_, fun h ↦ absurd h (by simp)⟩, fun h ↦ ?_⟩
    · simp only [isAdmissibleExponentStrip_iff, h12_inv, inv_one, ENNReal.toReal_one]
      exact ⟨by linarith, by norm_num⟩
    · simp only [isRedBoundaryExponent_iff, isFractionalExponent_iff, inv_one, ENNReal.toReal_one,
        h12_inv] at h
      linarith [h.2.2.2.2.2]
  · intro h
    have hsub := h.2.2.2.2 rfl
    simp only [isSubcriticalLinftyExponent_iff, hds_inv, ENNReal.inv_top, ENNReal.toReal_zero,
      add_zero] at hsub
    exact lt_irrefl _ hsub
  · intro h
    have hsub := h.2.2.2.2 rfl
    simp only [isSubcriticalLinftyExponent_iff, hds_inv, ENNReal.inv_top, ENNReal.toReal_zero,
      zero_add] at hsub
    exact lt_irrefl _ hsub
  · refine ⟨le_rfl, le_top, Or.inl rfl, (ENNReal.ofReal_pos.mpr (div_pos hd hds_pos)).ne',
      ENNReal.ofReal_ne_top, ?_⟩
    simp [isFractionalExponent_iff, hq3_inv]
  · refine ⟨le_top, le_rfl, Or.inr rfl, (ENNReal.ofReal_pos.mpr (div_pos hd hds_pos)).ne',
      ENNReal.ofReal_ne_top, ?_⟩
    simp [isFractionalExponent_iff, hq3_inv]
  · refine ⟨le_rfl, le_rfl, Or.inl rfl, (ENNReal.ofReal_pos.mpr (div_pos hd h2ds_pos)).ne',
      ENNReal.ofReal_ne_top, ?_⟩
    simp only [isFractionalExponent_iff, hq5_inv, inv_one, ENNReal.toReal_one]; ring

/-- Exact identification of the nine Section 8 vertex triples `(p, q, r)` with the reciprocal
polytope points `polytopeP0..Q5` in `(1 / p, 1 / q, 1 / r)` coordinates. -/
theorem vertices_invCoords_eq_polytope {d s : ℝ} (hs : 0 < s) (hsd : s < d) :
    (((∞ : ℝ≥0∞)⁻¹).toReal, ((∞ : ℝ≥0∞)⁻¹).toReal, ((∞ : ℝ≥0∞)⁻¹).toReal) = polytopeP0 ∧
      (((1 : ℝ≥0∞)⁻¹).toReal, ((∞ : ℝ≥0∞)⁻¹).toReal, ((1 : ℝ≥0∞)⁻¹).toReal) = polytopeP01 ∧
      (((∞ : ℝ≥0∞)⁻¹).toReal, ((1 : ℝ≥0∞)⁻¹).toReal, ((1 : ℝ≥0∞)⁻¹).toReal) = polytopeP10 ∧
      (((1 : ℝ≥0∞)⁻¹).toReal, ((1 : ℝ≥0∞)⁻¹).toReal, (((1 / 2 : ℝ≥0∞)⁻¹).toReal)) =
        polytopeP11 ∧
      (((ENNReal.ofReal (d / s))⁻¹).toReal, ((∞ : ℝ≥0∞)⁻¹).toReal, ((∞ : ℝ≥0∞)⁻¹).toReal) =
        polytopeQ1 d s ∧
      (((∞ : ℝ≥0∞)⁻¹).toReal, ((ENNReal.ofReal (d / s))⁻¹).toReal, ((∞ : ℝ≥0∞)⁻¹).toReal) =
        polytopeQ2 d s ∧
      (((1 : ℝ≥0∞)⁻¹).toReal, ((∞ : ℝ≥0∞)⁻¹).toReal,
        ((ENNReal.ofReal (d / (d - s)))⁻¹).toReal) = polytopeQ3 d s ∧
      (((∞ : ℝ≥0∞)⁻¹).toReal, ((1 : ℝ≥0∞)⁻¹).toReal,
        ((ENNReal.ofReal (d / (d - s)))⁻¹).toReal) = polytopeQ4 d s ∧
      (((1 : ℝ≥0∞)⁻¹).toReal, ((1 : ℝ≥0∞)⁻¹).toReal,
        ((ENNReal.ofReal (d / (2 * d - s)))⁻¹).toReal) = polytopeQ5 d s := by
  have hd : 0 < d := hs.trans hsd
  have hds_pos : 0 < d - s := sub_pos.mpr hsd
  have h2ds_pos : 0 < 2 * d - s := by linarith
  have hds_inv : ((ENNReal.ofReal (d / s))⁻¹).toReal = s / d := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (div_pos hd hs).le, inv_div]
  have hq3_inv : ((ENNReal.ofReal (d / (d - s)))⁻¹).toReal = 1 - s / d := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (div_pos hd hds_pos).le, inv_div]
    field_simp [hd.ne']
  have hq5_inv : ((ENNReal.ofReal (d / (2 * d - s)))⁻¹).toReal = 2 - s / d := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (div_pos hd h2ds_pos).le, inv_div]
    field_simp [hd.ne']
  simp [polytopeP0_def, polytopeP01_def, polytopeP10_def, polytopeP11_def,
    polytopeQ1_def, polytopeQ2_def, polytopeQ3_def, polytopeQ4_def, polytopeQ5_def,
    hds_inv, hq3_inv, hq5_inv]

private lemma convexHull_combo {S : Set (ℝ × ℝ × ℝ)} (hS : Convex ℝ S) {x y : ℝ × ℝ × ℝ}
    (hx : x ∈ S) (hy : y ∈ S) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • y ∈ S :=
  hS hx hy (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

/-- **Convex-hull characterization of the Section 8 polytope in `(1 / p, 1 / q, 1 / r)` space:**
for `0 < s < d`, a point `(x, y, z) : ℝ × ℝ × ℝ` belongs to the convex hull of the nine vertices
`{P₀, P₀₁, P₁₀, P₁₁, Q₁, Q₂, Q₃, Q₄, Q₅}` if and only if `0 ≤ x, y ≤ 1`, `0 ≤ z`, and
`x + y - s / d ≤ z ≤ x + y`. -/
theorem mem_convexHull_polytopeVertices_iff {d s x y z : ℝ} (hs : 0 < s) (hsd : s < d) :
    ((x, y, z) : ℝ × ℝ × ℝ) ∈
        convexHull ℝ ({polytopeP0, polytopeP01, polytopeP10, polytopeP11,
          polytopeQ1 d s, polytopeQ2 d s, polytopeQ3 d s, polytopeQ4 d s, polytopeQ5 d s} :
          Set (ℝ × ℝ × ℝ)) ↔
      0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ z ∧ x + y - s / d ≤ z ∧ z ≤ x + y := by
  set V : Set (ℝ × ℝ × ℝ) :=
    {polytopeP0, polytopeP01, polytopeP10, polytopeP11,
      polytopeQ1 d s, polytopeQ2 d s, polytopeQ3 d s, polytopeQ4 d s, polytopeQ5 d s}
  set P : Set (ℝ × ℝ × ℝ) :=
    {v | 0 ≤ v.1 ∧ v.1 ≤ 1 ∧ 0 ≤ v.2.1 ∧ v.2.1 ≤ 1 ∧ 0 ≤ v.2.2 ∧
      v.1 + v.2.1 - s / d ≤ v.2.2 ∧ v.2.2 ≤ v.1 + v.2.1}
  have hd : 0 < d := hs.trans hsd
  have hsd0 : 0 < s / d := div_pos hs hd
  have hsd1 : s / d < 1 := (div_lt_one hd).mpr hsd
  constructor
  · intro hv
    have hPconv : Convex ℝ P := by
      rintro v hv w hw a b ha hb hab
      simp only [P, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at hv hw ⊢
      refine ⟨by nlinarith [hv.1, hw.1], by nlinarith [hv.2.1, hw.2.1],
        by nlinarith [hv.2.2.1, hw.2.2.1], by nlinarith [hv.2.2.2.1, hw.2.2.2.1],
        by nlinarith [hv.2.2.2.2.1, hw.2.2.2.2.1], ?_, ?_⟩
      · have h1 := mul_le_mul_of_nonneg_left hv.2.2.2.2.2.1 ha
        have h2 := mul_le_mul_of_nonneg_left hw.2.2.2.2.2.1 hb
        nlinarith [hab]
      · have h1 := mul_le_mul_of_nonneg_left hv.2.2.2.2.2.2 ha
        have h2 := mul_le_mul_of_nonneg_left hw.2.2.2.2.2.2 hb
        nlinarith
    have hVP : V ⊆ P := by
      rintro v (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        simp only [P, mem_ofPred_eq, polytopeP0_def, polytopeP01_def, polytopeP10_def,
          polytopeP11_def, polytopeQ1_def, polytopeQ2_def, polytopeQ3_def, polytopeQ4_def,
          polytopeQ5_def] <;>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    exact convexHull_min hVP hPconv hv
  · rintro ⟨hx0, hx1, hy0, hy1, hz0, hzlo, hzhi⟩
    have hconv : Convex ℝ (convexHull ℝ V) := convex_convexHull ℝ V
    have hp0 : polytopeP0 ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have hp01 : polytopeP01 ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have hp10 : polytopeP10 ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have hp11 : polytopeP11 ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have hq1 : polytopeQ1 d s ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have hq2 : polytopeQ2 d s ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have hq3 : polytopeQ3 d s ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have hq4 : polytopeQ4 d s ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have hq5 : polytopeQ5 d s ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have htop : (x, y, x + y) ∈ convexHull ℝ V := by
      have hx00 : (x, 0, x) ∈ convexHull ℝ V := by
        simpa [polytopeP0_def, polytopeP01_def] using
          convexHull_combo hconv hp0 hp01 hx0 hx1
      have hx11 : (x, 1, x + 1) ∈ convexHull ℝ V := by
        convert convexHull_combo hconv hp10 hp11 hx0 hx1 using 1
        ext <;> simp [polytopeP10_def, polytopeP11_def]; ring
      convert convexHull_combo hconv hx00 hx11 hy0 hy1 using 1
      ext <;> simp <;> ring
    set m : ℝ := max 0 (x + y - s / d)
    have hbot : (x, y, m) ∈ convexHull ℝ V := by
      dsimp [m]
      rcases le_or_gt (x + y) (s / d) with hle | hgt
      · rw [max_eq_left (sub_nonpos.mpr hle)]
        rcases eq_or_lt_of_le (add_nonneg hx0 hy0) with hxy0 | hxy0
        · have hx0' : x = 0 := by linarith
          have hy0' : y = 0 := by linarith
          rw [hx0', hy0']
          simpa [polytopeP0_def] using hp0
        · set u : ℝ := x / (x + y)
          have hu0 : 0 ≤ u := div_nonneg hx0 hxy0.le
          have hu1 : u ≤ 1 := div_le_one_of_le₀ (by linarith) hxy0.le
          have hq12 : (u * (s / d), (1 - u) * (s / d), 0) ∈ convexHull ℝ V := by
            convert convexHull_combo hconv hq2 hq1 hu0 hu1 using 1
            ext <;> simp [polytopeQ1_def, polytopeQ2_def]
          set t : ℝ := (x + y) / (s / d)
          have ht0 : 0 ≤ t := div_nonneg hxy0.le hsd0.le
          have ht1 : t ≤ 1 := (div_le_one hsd0).mpr hle
          convert convexHull_combo hconv hp0 hq12 ht0 ht1 using 1
          ext
          · simp [polytopeP0_def, u, t]; field_simp [hxy0.ne', hsd0.ne']
          · simp [polytopeP0_def, u, t]; field_simp [hxy0.ne', hsd0.ne']; ring
          · simp [polytopeP0_def]
      · rw [max_eq_right (sub_pos.mpr hgt).le]
        rcases le_or_gt (x + y) 1 with hle1 | hgt1
        · have hxy0 : 0 < x + y := hsd0.trans hgt
          set u : ℝ := x / (x + y)
          have hu0 : 0 ≤ u := div_nonneg hx0 hxy0.le
          have hu1 : u ≤ 1 := div_le_one_of_le₀ (by linarith) hxy0.le
          have hq12 : (u * (s / d), (1 - u) * (s / d), 0) ∈ convexHull ℝ V := by
            convert convexHull_combo hconv hq2 hq1 hu0 hu1 using 1
            ext <;> simp [polytopeQ1_def, polytopeQ2_def]
          have hq34 : (u, 1 - u, 1 - s / d) ∈ convexHull ℝ V := by
            convert convexHull_combo hconv hq4 hq3 hu0 hu1 using 1
            ext <;> simp [polytopeQ3_def, polytopeQ4_def]; ring
          set t : ℝ := (x + y - s / d) / (1 - s / d)
          have h1sd : 0 < 1 - s / d := sub_pos.mpr hsd1
          have ht0 : 0 ≤ t := div_nonneg (sub_pos.mpr hgt).le h1sd.le
          have ht1 : t ≤ 1 := (div_le_one h1sd).mpr (by linarith)
          convert convexHull_combo hconv hq12 hq34 ht0 ht1 using 1
          ext <;> simp [u, t] <;> field_simp [hxy0.ne', h1sd.ne'] <;> ring
        · rcases eq_or_lt_of_le (by linarith : x + y ≤ 2) with hxy2 | hxy2
          · have hx1' : x = 1 := by linarith
            have hy1' : y = 1 := by linarith
            rw [hx1', hy1']
            convert hq5 using 1
            simp [polytopeQ5_def]; ring
          · have hw0 : 0 < 2 - x - y := by linarith
            set u : ℝ := (1 - y) / (2 - x - y)
            have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hy1) hw0.le
            have hu1 : u ≤ 1 := div_le_one_of_le₀ (by linarith) hw0.le
            have hq34 : (u, 1 - u, 1 - s / d) ∈ convexHull ℝ V := by
              convert convexHull_combo hconv hq4 hq3 hu0 hu1 using 1
              ext <;> simp [polytopeQ3_def, polytopeQ4_def]; ring
            set t : ℝ := x + y - 1
            have ht0 : 0 ≤ t := by dsimp [t]; linarith
            have ht1 : t ≤ 1 := by dsimp [t]; linarith
            convert convexHull_combo hconv hq34 hq5 ht0 ht1 using 1
            ext
            · simp [polytopeQ5_def, u, t]; field_simp [hw0.ne']; ring
            · simp [polytopeQ5_def, u, t]; field_simp [hw0.ne']; ring
            · simp [polytopeQ5_def, t]; ring
    have hzbot_le : m ≤ z := max_le hz0 hzlo
    rcases eq_or_lt_of_le (hzbot_le.trans hzhi) with hsame | hdiff
    · have hz_eq : z = x + y := by linarith
      simpa [hz_eq] using htop
    · set t : ℝ := (z - m) / ((x + y) - m)
      have hden : 0 < (x + y) - m := sub_pos.mpr hdiff
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hzbot_le) hden.le
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
      convert convexHull_combo hconv hbot htop ht0 ht1 using 1
      ext
      · simp [t]; field_simp [hden.ne']; ring
      · simp [t]; field_simp [hden.ne']; ring
      · simp [t]; field_simp [hden.ne']; ring

/-- **Polytope convex-hull equivalence for `IsWeakPolytopeExponent`:** for `0 < s < d`,
`(p, q, r)` lies in the weak-type polytope if and only if `1 ≤ p, q`, `r ≠ 0`,
`((p⁻¹).toReal, (q⁻¹).toReal, (r⁻¹).toReal)` lies in `convexHull ℝ {P₀..Q₅}`, and
`r = ∞` avoids `[Q₁, Q₂]` via `IsSubcriticalLinftyExponent d s p q`. -/
theorem isWeakPolytopeExponent_iff_mem_convexHull {d s : ℝ} (hs : 0 < s) (hsd : s < d)
    (p q r : ℝ≥0∞) :
    IsWeakPolytopeExponent d s p q r ↔
      1 ≤ p ∧ 1 ≤ q ∧ r ≠ 0 ∧
        (((p⁻¹).toReal, (q⁻¹).toReal, (r⁻¹).toReal) : ℝ × ℝ × ℝ) ∈
          convexHull ℝ ({polytopeP0, polytopeP01, polytopeP10, polytopeP11,
            polytopeQ1 d s, polytopeQ2 d s, polytopeQ3 d s, polytopeQ4 d s, polytopeQ5 d s} :
            Set (ℝ × ℝ × ℝ)) ∧
        (r = ∞ → IsSubcriticalLinftyExponent d s p q) := by
  rw [isWeakPolytopeExponent_iff, mem_convexHull_polytopeVertices_iff hs hsd,
    isAdmissibleExponentStrip_iff]
  constructor
  · rintro ⟨hp1, hq1, hr0, hstrip, hsub⟩
    have hp_le1 : (p⁻¹).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hp1)
    have hq_le1 : (q⁻¹).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hq1)
    exact ⟨hp1, hq1, hr0, ⟨ENNReal.toReal_nonneg, hp_le1, ENNReal.toReal_nonneg, hq_le1,
      ENNReal.toReal_nonneg, hstrip.1, hstrip.2⟩, hsub⟩
  · rintro ⟨hp1, hq1, hr0, hcoords, hsub⟩
    exact ⟨hp1, hq1, hr0, ⟨hcoords.2.2.2.2.2.1, hcoords.2.2.2.2.2.2⟩, hsub⟩

end PolytopeGeometry

/-! ### Section 2: Unified Boundedness and Exact `↔` Polytope Characterizations -/

section PolytopeClassification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma inv_toReal_pos_of_ne {r : ℝ≥0∞} (hr0 : r ≠ 0) (hrtop : r ≠ ∞) :
    0 < (r⁻¹).toReal := by
  rw [ENNReal.toReal_inv]; exact inv_pos.mpr (ENNReal.toReal_pos hr0 hrtop)

private lemma eLpNorm_top_eq_eLorentzNorm_top_top {f : E → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm f ∞ volume = eLorentzNorm f ∞ ∞ volume := by
  rw [eLorentzNorm_top_top_eq_eLpNormEssSup, eLpNorm_exponent_top hf]

private lemma not_exists_bilinearBesselPotential_top_right_one_top {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {α : ℝ≥0∞} (hα0 : α ≠ 0) (hαtop : α ≠ ∞) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ, MemLp f ∞ volume → MemLp g 1 volume →
      eLorentzNorm (bilinearBesselPotential s f g)
        (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s))) α volume ≤
        ENNReal.ofReal C * eLpNorm f ∞ volume * eLpNorm g 1 volume := by
  rintro ⟨C, hC, hbound⟩
  refine not_exists_bilinearBesselPotential_lorentz_bound_one_top (E := E) hs hsd hα0 hαtop
    ⟨C, hC, fun f g hf hg ↦ ?_⟩
  rw [show bilinearBesselPotential s f g = bilinearBesselPotential s g f from
    funext (bilinearBesselPotential_swap s f g)]
  exact (hbound g f hg hf).trans_eq (mul_right_comm _ _ _)

/-- **Strong-type boundedness across the entire blue polytope:** for `0 < s < dim E` and any
`(p, q, r)` satisfying `IsStrongPolytopeExponent (dim E) s p q r`, `𝒥_s` maps
`L^p(E) × L^q(E) → L^r(E)` boundedly on all a.e. strongly measurable functions. -/
theorem exists_eLpNorm_bilinearBesselPotential_strongPolytope {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r : ℝ≥0∞}
    (hstrong : IsStrongPolytopeExponent (Module.finrank ℝ E : ℝ) s p q r) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ,
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLpNorm (bilinearBesselPotential s f g) r volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g q volume := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  rcases hstrong with ⟨⟨hp1, hq1, hr0, hstrip, htop_sub⟩, hnot_red⟩
  rw [isAdmissibleExponentStrip_iff] at hstrip
  rcases eq_or_ne r ∞ with rfl | hrtop
  · exact exists_eLpNorm_bilinearBesselPotential_top_le_of_isSubcriticalLinftyExponent
      (E := E) hs hsd hp1 hq1 (htop_sub rfl)
  have hr_pos : 0 < (r⁻¹).toReal := inv_toReal_pos_of_ne hr0 hrtop
  rcases eq_or_lt_of_le hstrip.2 with hleb | hr_lt
  · exact exists_eLpNorm_bilinearBesselPotential_le_of_isLebesgueExponent (E := E) hs hsd
      hp1 hq1 hr0 ((isLebesgueExponent_iff p q r).mpr hleb)
  rcases eq_or_lt_of_le hstrip.1 with hfrac_eq | hr_gt
  · have hfrac : IsFractionalExponent d s p q r :=
      (isFractionalExponent_iff d s p q r).mpr hfrac_eq.symm
    have hp_ne1 : p ≠ 1 := fun h1 ↦ hnot_red ⟨hp1, hq1, Or.inl h1, hr0, hrtop, hfrac⟩
    have hq_ne1 : q ≠ 1 := fun h1 ↦ hnot_red ⟨hp1, hq1, Or.inr h1, hr0, hrtop, hfrac⟩
    have hp1_lt : 1 < p := lt_of_le_of_ne hp1 hp_ne1.symm
    have hq1_lt : 1 < q := lt_of_le_of_ne hq1 hq_ne1.symm
    have hpq_gt : s / d < (p⁻¹).toReal + (q⁻¹).toReal := by linarith
    rcases eq_or_ne p ∞ with rfl | hptop
    · have hqtop : q ≠ ∞ := fun hq_inf ↦ by
        simp only [hq_inf, ENNReal.inv_top, ENNReal.toReal_zero, add_zero] at hpq_gt
        exact (div_pos hs (hs.trans hsd)).not_ge hpq_gt.le
      have hqsd : s / d < (q⁻¹).toReal := by simpa using hpq_gt
      have hqr : (r⁻¹).toReal = (q⁻¹).toReal - s / d := by
        simpa using (isFractionalExponent_iff d s ∞ q r).mp hfrac
      have hq_le_r : q ≤ r := by
        rw [← inv_inv q, ← inv_inv r, ENNReal.inv_le_inv,
          ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hr0),
          ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (zero_lt_one.trans hq1_lt).ne')]
        exact ENNReal.ofReal_le_ofReal (by rw [hqr]; linarith [div_pos hs (hs.trans hsd)])
      obtain ⟨C, hC, hbound⟩ := exists_eLorentzNorm_bilinearBesselPotential_top_left_le
        (E := E) hs hsd hq1_lt hqsd hqr hq_le_r
      refine ⟨C, hC, fun f g hf hg ↦ ?_⟩
      rw [← eLorentzNorm_same_eq_eLpNorm (aestronglyMeasurable_bilinearBesselPotential hs hf hg) r]
      exact hbound f g hf hg
    rcases eq_or_ne q ∞ with rfl | hqtop
    · have hpsd : s / d < (p⁻¹).toReal := by simpa using hpq_gt
      have hpr : (r⁻¹).toReal = (p⁻¹).toReal - s / d := by
        simpa using (isFractionalExponent_iff d s p ∞ r).mp hfrac
      have hp_le_r : p ≤ r := by
        rw [← inv_inv p, ← inv_inv r, ENNReal.inv_le_inv,
          ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hr0),
          ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (zero_lt_one.trans hp1_lt).ne')]
        exact ENNReal.ofReal_le_ofReal (by rw [hpr]; linarith [div_pos hs (hs.trans hsd)])
      obtain ⟨C, hC, hbound⟩ := exists_eLorentzNorm_bilinearBesselPotential_top_right_le
        (E := E) hs hsd hp1_lt hpsd hpr hp_le_r
      refine ⟨C, hC, fun f g hf hg ↦ ?_⟩
      rw [← eLorentzNorm_same_eq_eLpNorm (aestronglyMeasurable_bilinearBesselPotential hs hf hg) r]
      exact hbound f g hf hg
    · exact exists_eLpNorm_bilinearBesselPotential_fractional_interior (E := E) hs hsd
        hp1_lt hptop hq1_lt hqtop hpq_gt hfrac
  · rcases lt_trichotomy ((p⁻¹).toReal + (q⁻¹).toReal) (s / d) with hsub | hcrit | hsup
    · exact exists_eLpNorm_bilinearBesselPotential_le_of_subcritical (E := E) hs hsd hp1 hq1
        ((isSubcriticalLinftyExponent_iff d s p q).mpr hsub) hr0 hrtop hr_lt
    · exact exists_eLpNorm_bilinearBesselPotential_criticalFiber (E := E) hs hsd hp1 hq1
        ((isCriticalLinftyExponent_iff d s p q).mpr hcrit) hr_pos (by linarith)
    · exact exists_eLpNorm_bilinearBesselPotential_supercritical_openStrip (E := E) hs hsd
        hp1 hq1 hsup hr_gt hr_lt

/-- **Strong-type `MemLp` across the entire blue polytope:** for `0 < s < dim E` and
`IsStrongPolytopeExponent (dim E) s p q r`, `f ∈ L^p(E)` and `g ∈ L^q(E)` imply
`𝒥_s(f, g) ∈ L^r(E)`. -/
theorem memLp_bilinearBesselPotential_strongPolytope {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r : ℝ≥0∞}
    (hstrong : IsStrongPolytopeExponent (Module.finrank ℝ E : ℝ) s p q r)
    {f g : E → ℝ} (hf : MemLp f p volume) (hg : MemLp g q volume) :
    MemLp (bilinearBesselPotential s f g) r volume := by
  obtain ⟨C, _, hbound⟩ := exists_eLpNorm_bilinearBesselPotential_strongPolytope (E := E) hs hsd
    hstrong
  exact memLp_iff.mpr <| (hbound f g hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt <|
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)
      hg.eLpNorm_lt_top

/-- **Weak-type boundedness across the full Section 8 polytope:** for `0 < s < dim E` and any
`(p, q, r)` satisfying `IsWeakPolytopeExponent (dim E) s p q r`, `𝒥_s` maps
`L^p(E) × L^q(E) → L^{r, ∞}(E)` boundedly on all a.e. strongly measurable functions. -/
theorem exists_eLorentzNorm_bilinearBesselPotential_weakPolytope {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r : ℝ≥0∞}
    (hweak : IsWeakPolytopeExponent (Module.finrank ℝ E : ℝ) s p q r) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ,
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLorentzNorm (bilinearBesselPotential s f g) r ∞ volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g q volume := by
  by_cases hred : IsRedBoundaryExponent (Module.finrank ℝ E : ℝ) s p q r
  · rcases hweak with ⟨hp1, hq1, _, _, _⟩
    rcases hred with ⟨_, _, _, hr0, hrtop, hfrac⟩
    have hr_pos : 0 < (r⁻¹).toReal := inv_toReal_pos_of_ne hr0 hrtop
    have hpq_gt : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal + (q⁻¹).toReal := by
      rw [(isFractionalExponent_iff _ _ _ _ _).mp hfrac] at hr_pos; linarith
    exact exists_eLorentzNorm_bilinearBesselPotential_fractional_weak (E := E) hs hsd hp1 hq1
      hpq_gt hfrac
  · obtain ⟨C, hC, hbound⟩ := exists_eLpNorm_bilinearBesselPotential_strongPolytope (E := E) hs hsd
      ⟨hweak, hred⟩
    refine ⟨C, hC, fun f g hf hg ↦ ?_⟩
    rcases eq_or_ne r ∞ with rfl | _
    · rw [← eLpNorm_top_eq_eLorentzNorm_top_top
        (aestronglyMeasurable_bilinearBesselPotential hs hf hg)]
      exact hbound f g hf hg
    · exact (eLorentzNorm_top_right_le_same _ r volume).trans
        ((eLorentzNorm_same_eq_eLpNorm (aestronglyMeasurable_bilinearBesselPotential hs hf hg)
          r).le.trans (hbound f g hf hg))

/-- **Weak-type `MemLorentz` membership across the full Section 8 polytope:** for `0 < s < dim E`
and `IsWeakPolytopeExponent (dim E) s p q r`, `f ∈ L^p(E)` and `g ∈ L^q(E)` imply
`𝒥_s(f, g) ∈ L^{r, ∞}(E)`. -/
theorem memLorentz_bilinearBesselPotential_weakPolytope {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r : ℝ≥0∞}
    (hweak : IsWeakPolytopeExponent (Module.finrank ℝ E : ℝ) s p q r)
    {f g : E → ℝ} (hf : MemLp f p volume) (hg : MemLp g q volume) :
    MemLorentz (bilinearBesselPotential s f g) r ∞ volume := by
  obtain ⟨C, _, hbound⟩ := exists_eLorentzNorm_bilinearBesselPotential_weakPolytope (E := E) hs hsd
    hweak
  refine memLorentz_iff.mpr ⟨aestronglyMeasurable_bilinearBesselPotential hs
    hf.aestronglyMeasurable hg.aestronglyMeasurable, ?_⟩
  exact (hbound f g hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)
      hg.eLpNorm_lt_top)

/-- **Exact weak-type characterization across the Section 8 polytope:** for `0 < s < dim E`,
`1 ≤ p, q ≤ ∞`, and `r ≠ 0`, `𝒥_s` maps `L^p(E) × L^q(E) → L^{r, ∞}(E)` boundedly if and only if
`IsWeakPolytopeExponent (dim E) s p q r`. -/
theorem exists_bilinearBesselPotential_weak_bound_iff {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hr0 : r ≠ 0) :
    (∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ, MemLp f p volume → MemLp g q volume →
      eLorentzNorm (bilinearBesselPotential s f g) r ∞ volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g q volume) ↔
      IsWeakPolytopeExponent (Module.finrank ℝ E : ℝ) s p q r := by
  constructor
  · rintro ⟨C, hC, hbound⟩
    rcases eq_or_ne r ∞ with rfl | hrtop
    · have htop_bd : ∃ C' : ℝ, 0 < C' ∧ ∀ f g : E → ℝ, MemLp f p volume → MemLp g q volume →
          eLpNorm (bilinearBesselPotential s f g) ∞ volume ≤
            ENNReal.ofReal C' * eLpNorm f p volume * eLpNorm g q volume := by
        refine ⟨C, hC, fun f g hf hg ↦ ?_⟩
        rw [eLpNorm_top_eq_eLorentzNorm_top_top (aestronglyMeasurable_bilinearBesselPotential hs
          hf.aestronglyMeasurable hg.aestronglyMeasurable)]
        exact hbound f g hf hg
      rcases lt_trichotomy ((p⁻¹).toReal + (q⁻¹).toReal) (s / (Module.finrank ℝ E : ℝ)) with
          hsub | hcrit | hsup
      · refine ⟨hp1, hq1, ENNReal.top_ne_zero, ?_,
          fun _ ↦ (isSubcriticalLinftyExponent_iff _ _ _ _).mpr hsub⟩
        rw [isAdmissibleExponentStrip_iff, ENNReal.inv_top, ENNReal.toReal_zero]
        exact ⟨by linarith, by positivity⟩
      · exact absurd htop_bd (not_exists_bilinearBesselPotential_top_bound_critical hs hsd hp1 hq1
          ((isCriticalLinftyExponent_iff _ _ _ _).mpr hcrit))
      · exact absurd htop_bd
          (not_exists_bilinearBesselPotential_top_bound_of_supercritical hs hsd hsup)
    · exact ⟨hp1, hq1, hr0, isAdmissibleExponentStrip_of_memLp_weak_bound hs hsd hp1 hq1 hr0 hrtop
        ⟨C, hC, hbound⟩, fun h ↦ absurd h hrtop⟩
  · intro hweak
    obtain ⟨C, hC, hbound⟩ := exists_eLorentzNorm_bilinearBesselPotential_weakPolytope (E := E)
      hs hsd hweak
    exact ⟨C, hC, fun f g hf hg ↦ hbound f g hf.aestronglyMeasurable hg.aestronglyMeasurable⟩

/-- **Exact strong-type characterization across the Section 8 polytope:** for `0 < s < dim E`,
`1 ≤ p, q ≤ ∞`, and `r ≠ 0`, `𝒥_s` maps `L^p(E) × L^q(E) → L^r(E)` boundedly if and only if
`IsStrongPolytopeExponent (dim E) s p q r`. -/
theorem exists_bilinearBesselPotential_strong_bound_iff {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hr0 : r ≠ 0) :
    (∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ, MemLp f p volume → MemLp g q volume →
      eLpNorm (bilinearBesselPotential s f g) r volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g q volume) ↔
      IsStrongPolytopeExponent (Module.finrank ℝ E : ℝ) s p q r := by
  constructor
  · rintro ⟨C, hC, hbound⟩
    have hweak : IsWeakPolytopeExponent (Module.finrank ℝ E : ℝ) s p q r := by
      refine (exists_bilinearBesselPotential_weak_bound_iff (E := E) hs hsd hp1 hq1 hr0).mp
        ⟨C, hC, fun f g hf hg ↦ ?_⟩
      have hm := aestronglyMeasurable_bilinearBesselPotential hs
        hf.aestronglyMeasurable hg.aestronglyMeasurable
      rcases eq_or_ne r ∞ with rfl | _
      · rw [← eLpNorm_top_eq_eLorentzNorm_top_top hm]; exact hbound f g hf hg
      · exact (eLorentzNorm_top_right_le_same _ r volume).trans
          ((eLorentzNorm_same_eq_eLpNorm hm r).le.trans (hbound f g hf hg))
    refine ⟨hweak, fun hred ↦ ?_⟩
    rcases hred with ⟨_, _, hp_or_q, _, hrtop, hfrac⟩
    have hlor_bd : ∃ C' : ℝ, 0 < C' ∧ ∀ f g : E → ℝ, MemLp f p volume → MemLp g q volume →
        eLorentzNorm (bilinearBesselPotential s f g) r r volume ≤
          ENNReal.ofReal C' * eLpNorm f p volume * eLpNorm g q volume := by
      refine ⟨C, hC, fun f g hf hg ↦ ?_⟩
      rw [eLorentzNorm_same_eq_eLpNorm (aestronglyMeasurable_bilinearBesselPotential hs
        hf.aestronglyMeasurable hg.aestronglyMeasurable) r]
      exact hbound f g hf hg
    have hd : 0 < (Module.finrank ℝ E : ℝ) := hs.trans hsd
    have hsd1 : s / (Module.finrank ℝ E : ℝ) < 1 := (div_lt_one hd).mpr hsd
    rcases hp_or_q with rfl | rfl
    · rcases eq_or_ne q ∞ with rfl | hqtop
      · have hr_eq : r = ENNReal.ofReal
            ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s)) := by
          have hr_inv : (r⁻¹).toReal = 1 - s / (Module.finrank ℝ E : ℝ) := by
            simpa using (isFractionalExponent_iff _ _ _ _ _).mp hfrac
          have h1 : r⁻¹ = (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) /
              ((Module.finrank ℝ E : ℝ) - s)))⁻¹ := by
            rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hr0), hr_inv,
              ← ENNReal.ofReal_inv_of_pos (div_pos hd (sub_pos.mpr hsd)), inv_div]
            congr 1; field_simp [hd.ne']
          exact (inv_inv r).symm.trans (congr_arg Inv.inv h1 |>.trans (inv_inv _))
        have hlor_bd' : ∃ C' : ℝ, 0 < C' ∧ ∀ f g : E → ℝ, MemLp f 1 volume → MemLp g ∞ volume →
            eLorentzNorm (bilinearBesselPotential s f g)
                (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s))) r
                volume ≤
              ENNReal.ofReal C' * eLpNorm f 1 volume * eLpNorm g ∞ volume := by
          obtain ⟨C', hC', hb⟩ := hlor_bd
          refine ⟨C', hC', fun f g hf hg ↦ ?_⟩
          have h1 := hb f g hf hg
          nth_rw 1 [hr_eq] at h1
          exact h1
        exact not_exists_bilinearBesselPotential_lorentz_bound_one_top (E := E) hs hsd hr0 hrtop
          hlor_bd'
      · have hr_lt_q : r < q := by
          rw [← inv_inv r, ← inv_inv q, ENNReal.inv_lt_inv,
            ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hq1).ne'),
            ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hr0)]
          refine (ENNReal.ofReal_lt_ofReal_iff (inv_toReal_pos_of_ne hr0 hrtop)).mpr ?_
          have hr_inv : (r⁻¹).toReal = 1 + (q⁻¹).toReal - s / (Module.finrank ℝ E : ℝ) := by
            simpa using (isFractionalExponent_iff _ _ _ _ _).mp hfrac
          linarith
        exact not_exists_bilinearBesselPotential_lorentz_bound_one_left_all (E := E) hs hsd hq1
          hqtop hfrac hr0 hr_lt_q hlor_bd
    · rcases eq_or_ne p ∞ with rfl | hptop
      · have hr_eq : r = ENNReal.ofReal
            ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s)) := by
          have hr_inv : (r⁻¹).toReal = 1 - s / (Module.finrank ℝ E : ℝ) := by
            simpa using (isFractionalExponent_iff _ _ _ _ _).mp hfrac
          have h1 : r⁻¹ = (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) /
              ((Module.finrank ℝ E : ℝ) - s)))⁻¹ := by
            rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hr0), hr_inv,
              ← ENNReal.ofReal_inv_of_pos (div_pos hd (sub_pos.mpr hsd)), inv_div]
            congr 1; field_simp [hd.ne']
          exact (inv_inv r).symm.trans (congr_arg Inv.inv h1 |>.trans (inv_inv _))
        have hlor_bd' : ∃ C' : ℝ, 0 < C' ∧ ∀ f g : E → ℝ, MemLp f ∞ volume → MemLp g 1 volume →
            eLorentzNorm (bilinearBesselPotential s f g)
                (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s))) r
                volume ≤
              ENNReal.ofReal C' * eLpNorm f ∞ volume * eLpNorm g 1 volume := by
          obtain ⟨C', hC', hb⟩ := hlor_bd
          refine ⟨C', hC', fun f g hf hg ↦ ?_⟩
          have h1 := hb f g hf hg
          nth_rw 1 [hr_eq] at h1
          exact h1
        exact not_exists_bilinearBesselPotential_top_right_one_top (E := E) hs hsd hr0 hrtop
          hlor_bd'
      · have hr_lt_p : r < p := by
          rw [← inv_inv r, ← inv_inv p, ENNReal.inv_lt_inv,
            ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hp1).ne'),
            ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hr0)]
          refine (ENNReal.ofReal_lt_ofReal_iff (inv_toReal_pos_of_ne hr0 hrtop)).mpr ?_
          have hr_inv : (r⁻¹).toReal = (p⁻¹).toReal + 1 - s / (Module.finrank ℝ E : ℝ) := by
            simpa using (isFractionalExponent_iff _ _ _ _ _).mp hfrac
          linarith
        exact not_exists_bilinearBesselPotential_lorentz_bound_one_right_all (E := E) hs hsd hp1
          hptop hfrac hr0 hr_lt_p hlor_bd
  · intro hstrong
    obtain ⟨C, hC, hbound⟩ := exists_eLpNorm_bilinearBesselPotential_strongPolytope (E := E)
      hs hsd hstrong
    exact ⟨C, hC, fun f g hf hg ↦ hbound f g hf.aestronglyMeasurable hg.aestronglyMeasurable⟩

/-- **Exact Lorentz index characterization on the interior fractional surface:** for
`0 < s < dim E`, `1 < p, q < ∞`, `s / dim E < 1 / p + 1 / q`,
`IsFractionalExponent (dim E) s p q r`, and `α ≠ 0`, `𝒥_s : L^p × L^q → L^{r, α}` boundedly if
and only if `(p⁻¹ + q⁻¹)⁻¹ ≤ α`. -/
theorem exists_bilinearBesselPotential_fractional_interior_lorentz_iff {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r α : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ∞)
    (hq1 : 1 < q) (hqtop : q ≠ ∞)
    (hpq_gt : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal + (q⁻¹).toReal)
    (hfrac : IsFractionalExponent (Module.finrank ℝ E : ℝ) s p q r) (hα0 : α ≠ 0) :
    (∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ, MemLp f p volume → MemLp g q volume →
      eLorentzNorm (bilinearBesselPotential s f g) r α volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g q volume) ↔
      (p⁻¹ + q⁻¹)⁻¹ ≤ α := by
  constructor
  · intro hbd
    by_contra hlt
    rw [not_le] at hlt
    have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
    have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
    have hpq_ne0 : p⁻¹ + q⁻¹ ≠ 0 := add_ne_zero.mpr (.inl (ENNReal.inv_ne_zero.mpr hptop))
    have htop_inv : (p⁻¹ + q⁻¹)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hpq_ne0
    have hαtop : α ≠ ∞ := (hlt.trans_le le_top).ne
    have hlt_inv : (p⁻¹).toReal + (q⁻¹).toReal < (α⁻¹).toReal := by
      rw [← ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hq0),
        ← inv_inv (p⁻¹ + q⁻¹)]
      exact ENNReal.toReal_strict_mono (ENNReal.inv_ne_top.mpr hα0)
        (ENNReal.inv_lt_inv.mpr hlt)
    have hr_pos : 0 < (r⁻¹).toReal := by
      rw [(isFractionalExponent_iff _ _ _ _ _).mp hfrac]; linarith
    have hr0 : r ≠ 0 := fun h ↦ by simp [h] at hr_pos
    have hrtop : r ≠ ∞ := fun h ↦ by simp [h] at hr_pos
    exact not_exists_bilinearBesselPotential_lorentz_bound_inside (E := E) hs hsd hp1 hptop
      hq1 hqtop hr0 hrtop hfrac hα0 hlt_inv hbd
  · intro hα
    obtain ⟨C, hC, hbound⟩ := exists_eLorentzNorm_bilinearBesselPotential_fractional_sharp (E := E)
      hs hsd hp1 hptop hq1 hqtop hpq_gt hfrac hα
    exact ⟨C, hC, fun f g hf hg ↦ hbound f g hf.aestronglyMeasurable hg.aestronglyMeasurable⟩

/-- **Exact Lorentz index characterization on the `(p, ∞)` fractional edge:** for
`0 < s < dim E`, `1 < p < dim E / s`, `IsFractionalExponent (dim E) s p ∞ r`, and `α ≠ 0`,
`𝒥_s : L^p × L^∞ → L^{r, α}` boundedly if and only if `p ≤ α`. -/
theorem exists_bilinearBesselPotential_fractional_top_right_lorentz_iff {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p r α : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ∞)
    (hpsd : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal)
    (hfrac : IsFractionalExponent (Module.finrank ℝ E : ℝ) s p ∞ r) (hα0 : α ≠ 0) :
    (∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ, MemLp f p volume → MemLp g ∞ volume →
      eLorentzNorm (bilinearBesselPotential s f g) r α volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g ∞ volume) ↔
      p ≤ α := by
  have hpr : (r⁻¹).toReal = (p⁻¹).toReal - s / (Module.finrank ℝ E : ℝ) := by
    simpa using (isFractionalExponent_iff _ _ _ _ _).mp hfrac
  constructor
  · intro hbd
    by_contra hlt
    rw [not_le] at hlt
    have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    have hps : p.toReal < (Module.finrank ℝ E : ℝ) / s := by
      rw [ENNReal.toReal_inv, ← one_div] at hpsd
      have h1 : p.toReal * s < (Module.finrank ℝ E : ℝ) := by
        have h2 := mul_lt_mul_of_pos_right hpsd (mul_pos (hs.trans hsd) hp_pos)
        have hL : s / (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) * p.toReal) =
            p.toReal * s := by
          field_simp [(hs.trans hsd).ne']
        have hR : 1 / p.toReal * ((Module.finrank ℝ E : ℝ) * p.toReal) =
            (Module.finrank ℝ E : ℝ) := by
          field_simp [hp_pos.ne']
        linarith
      exact (lt_div_iff₀ hs).mpr h1
    have hr_pos : 0 < (r⁻¹).toReal := by linarith
    have hr0 : r ≠ 0 := fun h ↦ by simp [h] at hr_pos
    have hrtop : r ≠ ∞ := fun h ↦ by simp [h] at hr_pos
    exact not_exists_bilinearBesselPotential_lorentz_bound_endpoint (E := E) hs hsd hp1 hptop hps
      (Or.inr rfl) hr0 hrtop hfrac hα0 hlt hbd
  · intro hpα
    obtain ⟨C, hC, hbound⟩ := exists_eLorentzNorm_bilinearBesselPotential_top_right_le (E := E)
      hs hsd hp1 hpsd hpr hpα
    exact ⟨C, hC, fun f g hf hg ↦ hbound f g hf.aestronglyMeasurable hg.aestronglyMeasurable⟩

/-- **Exact Lorentz index characterization on the `(∞, q)` fractional edge:** for
`0 < s < dim E`, `1 < q < dim E / s`, `IsFractionalExponent (dim E) s ∞ q r`, and `α ≠ 0`,
`𝒥_s : L^∞ × L^q → L^{r, α}` boundedly if and only if `q ≤ α`. -/
theorem exists_bilinearBesselPotential_fractional_top_left_lorentz_iff {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {q r α : ℝ≥0∞} (hq1 : 1 < q) (hqtop : q ≠ ∞)
    (hqsd : s / (Module.finrank ℝ E : ℝ) < (q⁻¹).toReal)
    (hfrac : IsFractionalExponent (Module.finrank ℝ E : ℝ) s ∞ q r) (hα0 : α ≠ 0) :
    (∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ, MemLp f ∞ volume → MemLp g q volume →
      eLorentzNorm (bilinearBesselPotential s f g) r α volume ≤
        ENNReal.ofReal C * eLpNorm f ∞ volume * eLpNorm g q volume) ↔
      q ≤ α := by
  have hfrac' : IsFractionalExponent (Module.finrank ℝ E : ℝ) s q ∞ r := by
    rw [isFractionalExponent_iff] at hfrac ⊢; linarith
  have heq : (∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ, MemLp f ∞ volume → MemLp g q volume →
      eLorentzNorm (bilinearBesselPotential s f g) r α volume ≤
        ENNReal.ofReal C * eLpNorm f ∞ volume * eLpNorm g q volume) ↔
      (∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ, MemLp f q volume → MemLp g ∞ volume →
        eLorentzNorm (bilinearBesselPotential s f g) r α volume ≤
          ENNReal.ofReal C * eLpNorm f q volume * eLpNorm g ∞ volume) := by
    constructor <;> rintro ⟨C, hC, hb⟩ <;> refine ⟨C, hC, fun f g hf hg ↦ ?_⟩ <;>
      rw [show bilinearBesselPotential s f g = bilinearBesselPotential s g f from
        funext (bilinearBesselPotential_swap s f g)] <;>
      exact (hb g f hg hf).trans_eq (mul_right_comm _ _ _)
  exact heq.trans (exists_bilinearBesselPotential_fractional_top_right_lorentz_iff (E := E) hs hsd
    hq1 hqtop hqsd hfrac' hα0)

/-- **Exact Lorentz index characterization on the `(p, 1)` red fractional edge:** for
`0 < s < dim E`, `1 < p < ∞`, `IsFractionalExponent (dim E) s p 1 r`, and `α ≠ 0`,
`𝒥_s : L^p × L^1 → L^{r, α}` boundedly if and only if `p ≤ α`. -/
theorem exists_bilinearBesselPotential_fractional_one_right_lorentz_iff {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p r α : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ∞)
    (hfrac : IsFractionalExponent (Module.finrank ℝ E : ℝ) s p 1 r) (hα0 : α ≠ 0) :
    (∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ, MemLp f p volume → MemLp g 1 volume →
      eLorentzNorm (bilinearBesselPotential s f g) r α volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g 1 volume) ↔
      p ≤ α := by
  have hpr : (p⁻¹).toReal + 1 = (r⁻¹).toReal + s / (Module.finrank ℝ E : ℝ) := by
    have := (isFractionalExponent_iff _ _ _ _ _).mp hfrac
    simp only [inv_one, ENNReal.toReal_one] at this; linarith
  constructor
  · intro hbd
    by_contra hlt
    rw [not_le] at hlt
    exact not_exists_bilinearBesselPotential_lorentz_bound_one_right_all (E := E) hs hsd
      hp1.le hptop hfrac hα0 hlt hbd
  · intro hpα
    obtain ⟨C, hC, hbound⟩ := exists_eLorentzNorm_bilinearBesselPotential_one_right_le (E := E)
      hs hsd hp1 hptop hpr hpα
    exact ⟨C, hC, fun f g hf hg ↦ hbound f g hf.aestronglyMeasurable hg.aestronglyMeasurable⟩

/-- **Exact Lorentz index characterization on the `(1, q)` red fractional edge:** for
`0 < s < dim E`, `1 < q < ∞`, `IsFractionalExponent (dim E) s 1 q r`, and `α ≠ 0`,
`𝒥_s : L^1 × L^q → L^{r, α}` boundedly if and only if `q ≤ α`. -/
theorem exists_bilinearBesselPotential_fractional_one_left_lorentz_iff {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {q r α : ℝ≥0∞} (hq1 : 1 < q) (hqtop : q ≠ ∞)
    (hfrac : IsFractionalExponent (Module.finrank ℝ E : ℝ) s 1 q r) (hα0 : α ≠ 0) :
    (∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ, MemLp f 1 volume → MemLp g q volume →
      eLorentzNorm (bilinearBesselPotential s f g) r α volume ≤
        ENNReal.ofReal C * eLpNorm f 1 volume * eLpNorm g q volume) ↔
      q ≤ α := by
  have hqr : 1 + (q⁻¹).toReal = (r⁻¹).toReal + s / (Module.finrank ℝ E : ℝ) := by
    have := (isFractionalExponent_iff _ _ _ _ _).mp hfrac
    simp only [inv_one, ENNReal.toReal_one] at this; linarith
  constructor
  · intro hbd
    by_contra hlt
    rw [not_le] at hlt
    exact not_exists_bilinearBesselPotential_lorentz_bound_one_left_all (E := E) hs hsd
      hq1.le hqtop hfrac hα0 hlt hbd
  · intro hqα
    obtain ⟨C, hC, hbound⟩ := exists_eLorentzNorm_bilinearBesselPotential_one_left_le (E := E)
      hs hsd hq1 hqtop hqr hqα
    exact ⟨C, hC, fun f g hf hg ↦ hbound f g hf.aestronglyMeasurable hg.aestronglyMeasurable⟩

/-- **Exact Lorentz index characterization at the `(1, ∞)` red vertex `Q₃`:** for
`0 < s < dim E` and `α ≠ 0`, `𝒥_s : L^1 × L^∞ → L^{d / (d - s), α}` boundedly if and only if
`α = ∞`. -/
theorem exists_bilinearBesselPotential_fractional_one_top_lorentz_iff {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {α : ℝ≥0∞} (hα0 : α ≠ 0) :
    (∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ, MemLp f 1 volume → MemLp g ∞ volume →
      eLorentzNorm (bilinearBesselPotential s f g)
          (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s))) α
          volume ≤
        ENNReal.ofReal C * eLpNorm f 1 volume * eLpNorm g ∞ volume) ↔
      α = ∞ := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd : 0 < d := hs.trans hsd
  have hds : 0 < d - s := sub_pos.mpr hsd
  constructor
  · intro hbd
    by_contra hαtop
    exact not_exists_bilinearBesselPotential_lorentz_bound_one_top (E := E) hs hsd hα0 hαtop hbd
  · rintro rfl
    have hpsd : s / d < ((1 : ℝ≥0∞)⁻¹).toReal := by
      simpa using (div_lt_one hd).mpr hsd
    have hpr : ((ENNReal.ofReal (d / (d - s)))⁻¹).toReal =
        ((1 : ℝ≥0∞)⁻¹).toReal - s / d := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (div_pos hd hds).le, inv_div, inv_one,
        ENNReal.toReal_one]
      field_simp [hd.ne']
    obtain ⟨C, hC, hbound⟩ := exists_eLorentzNorm_bilinearBesselPotential_top_right_top_le
      (E := E) hs hsd le_rfl hpsd hpr
    exact ⟨C, hC, fun f g hf hg ↦ hbound f g hf.aestronglyMeasurable hg.aestronglyMeasurable⟩

/-- **Exact Lorentz index characterization at the `(∞, 1)` red vertex `Q₄`:** for
`0 < s < dim E` and `α ≠ 0`, `𝒥_s : L^∞ × L^1 → L^{d / (d - s), α}` boundedly if and only if
`α = ∞`. -/
theorem exists_bilinearBesselPotential_fractional_top_one_lorentz_iff {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {α : ℝ≥0∞} (hα0 : α ≠ 0) :
    (∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ, MemLp f ∞ volume → MemLp g 1 volume →
      eLorentzNorm (bilinearBesselPotential s f g)
          (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s))) α
          volume ≤
        ENNReal.ofReal C * eLpNorm f ∞ volume * eLpNorm g 1 volume) ↔
      α = ∞ := by
  have heq : (∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ, MemLp f ∞ volume → MemLp g 1 volume →
      eLorentzNorm (bilinearBesselPotential s f g)
          (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s))) α
          volume ≤
        ENNReal.ofReal C * eLpNorm f ∞ volume * eLpNorm g 1 volume) ↔
      (∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ, MemLp f 1 volume → MemLp g ∞ volume →
        eLorentzNorm (bilinearBesselPotential s f g)
            (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s))) α
            volume ≤
          ENNReal.ofReal C * eLpNorm f 1 volume * eLpNorm g ∞ volume) := by
    constructor <;> rintro ⟨C, hC, hb⟩ <;> refine ⟨C, hC, fun f g hf hg ↦ ?_⟩ <;>
      rw [show bilinearBesselPotential s f g = bilinearBesselPotential s g f from
        funext (bilinearBesselPotential_swap s f g)] <;>
      exact (hb g f hg hf).trans_eq (mul_right_comm _ _ _)
  exact heq.trans (exists_bilinearBesselPotential_fractional_one_top_lorentz_iff (E := E) hs hsd
    hα0)

end PolytopeClassification

/-! ### Section 3: Non-Vacuity on `EuclideanSpace ℝ (Fin 2)` -/

section ConcreteNonVacuity

private lemma finrank_eucl2 : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by
  simp

/-- **Intended-domain non-vacuity on `EuclideanSpace ℝ (Fin 2)` (`d = 2, s = 1`):**
simultaneously verifies that every region of the Section 8 polytope is nonempty and exercises the
classification theorems on explicit `L^p(E)` indicator functions `𝟙_{B(0, 1)}`:
1. Supercritical interior (`(3, 3, 3)`): strong `L^3` boundedness holds and `𝒥_1(𝟙_B, 𝟙_B) ∈ L^3`.
2. Subcritical `L^∞` triangle (`(5, 5, ∞)`): strong `L^∞` boundedness holds.
3. Critical vertical fiber (`(4, 4, 4)`): strong `L^4` boundedness holds.
4. Open blue fractional edge `(Q₁, Q₃)` (`(3/2, ∞, 6)`): strong `L^6` boundedness holds.
5. Red vertex `Q₅` (`(1, 1, 2/3)`): weak `L^{2/3, ∞}` holds while strong `L^{2/3}` fails.
6. Hollow critical vertex `Q₁` (`(2, ∞, ∞)`): weak `L^∞` fails. -/
theorem eucl2_polytope_regions_inhabited :
    let B : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ := B.indicator 1
    IsStrongPolytopeExponent 2 1 3 3 3 ∧
      IsStrongPolytopeExponent 2 1 5 5 ∞ ∧
      IsStrongPolytopeExponent 2 1 4 4 4 ∧
      IsStrongPolytopeExponent 2 1 (3 / 2) ∞ 6 ∧
      IsWeakPolytopeExponent 2 1 1 1 (2 / 3) ∧
      IsRedBoundaryExponent 2 1 1 1 (2 / 3) ∧
      ¬ IsStrongPolytopeExponent 2 1 1 1 (2 / 3) ∧
      ¬ IsWeakPolytopeExponent 2 1 2 ∞ ∞ ∧
      MemLp f₀ 3 volume ∧
      MemLp (bilinearBesselPotential 1 f₀ f₀) 3 volume ∧
      MemLp (bilinearBesselPotential 1 f₀ f₀) ∞ volume ∧
      MemLp (bilinearBesselPotential 1 f₀ f₀) 4 volume ∧
      MemLorentz (bilinearBesselPotential 1 f₀ f₀) (2 / 3) ∞ volume ∧
      (¬ ∃ C : ℝ, 0 < C ∧ ∀ f g : EuclideanSpace ℝ (Fin 2) → ℝ,
        MemLp f 1 volume → MemLp g 1 volume →
          eLpNorm (bilinearBesselPotential 1 f g) (2 / 3) volume ≤
            ENNReal.ofReal C * eLpNorm f 1 volume * eLpNorm g 1 volume) ∧
      (¬ ∃ C : ℝ, 0 < C ∧ ∀ f g : EuclideanSpace ℝ (Fin 2) → ℝ,
        MemLp f 2 volume → MemLp g ∞ volume →
          eLorentzNorm (bilinearBesselPotential 1 f g) ∞ ∞ volume ≤
            ENNReal.ofReal C * eLpNorm f 2 volume * eLpNorm g ∞ volume) := by
  intro B f₀
  have hs : (0 : ℝ) < 1 := one_pos
  have hsd : (1 : ℝ) < (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) := by
    rw [finrank_eucl2]; norm_num
  have h3_inv : ((3 : ℝ≥0∞)⁻¹).toReal = 1 / 3 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
  have h4_inv : ((4 : ℝ≥0∞)⁻¹).toReal = 1 / 4 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
  have h5_inv : ((5 : ℝ≥0∞)⁻¹).toReal = 1 / 5 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
  have h6_inv : ((6 : ℝ≥0∞)⁻¹).toReal = 1 / 6 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
  have h2_inv : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
  have h32_inv : (((3 : ℝ≥0∞) / 2)⁻¹).toReal = 2 / 3 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
    norm_num
  have h23_inv : (((2 : ℝ≥0∞) / 3)⁻¹).toReal = 3 / 2 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
    norm_num
  have h32_gt1 : (1 : ℝ≥0∞) < 3 / 2 :=
    (ENNReal.lt_div_iff_mul_lt (.inl (by norm_num)) (.inl ENNReal.ofNat_ne_top)).mpr (by norm_num)
  have h23_ne0 : (2 : ℝ≥0∞) / 3 ≠ 0 := by norm_num
  have h23_netop : (2 : ℝ≥0∞) / 3 ≠ ∞ := ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)
  have h3strong : IsStrongPolytopeExponent 2 1 3 3 3 := by
    refine ⟨⟨by norm_num, by norm_num, by norm_num, ?_, fun h ↦ absurd h (by norm_num)⟩,
      fun h ↦ by rcases h with ⟨_, _, h1 | h1, _⟩ <;> norm_num at h1⟩
    simp only [isAdmissibleExponentStrip_iff, h3_inv]; constructor <;> norm_num
  have h5strong : IsStrongPolytopeExponent 2 1 5 5 ∞ := by
    refine ⟨⟨by norm_num, by norm_num, ENNReal.top_ne_zero, ?_, ?_⟩,
      fun h ↦ by rcases h with ⟨_, _, h1 | h1, _⟩ <;> norm_num at h1⟩
    · simp only [isAdmissibleExponentStrip_iff, h5_inv, ENNReal.inv_top, ENNReal.toReal_zero]
      constructor <;> norm_num
    · intro _; simp only [isSubcriticalLinftyExponent_iff, h5_inv]; norm_num
  have h4strong : IsStrongPolytopeExponent 2 1 4 4 4 := by
    refine ⟨⟨by norm_num, by norm_num, by norm_num, ?_, fun h ↦ absurd h (by norm_num)⟩,
      fun h ↦ by rcases h with ⟨_, _, h1 | h1, _⟩ <;> norm_num at h1⟩
    simp only [isAdmissibleExponentStrip_iff, h4_inv]; constructor <;> norm_num
  have h32strong : IsStrongPolytopeExponent 2 1 (3 / 2) ∞ 6 := by
    refine ⟨⟨h32_gt1.le, le_top, by norm_num, ?_, fun h ↦ absurd h (by norm_num)⟩, fun h ↦ ?_⟩
    · simp only [isAdmissibleExponentStrip_iff, h32_inv, h6_inv, ENNReal.inv_top,
        ENNReal.toReal_zero]
      constructor <;> norm_num
    · rcases h with ⟨_, _, h1 | h1, _⟩
      · exact h32_gt1.ne' h1
      · norm_num at h1
  have h23red : IsRedBoundaryExponent 2 1 1 1 (2 / 3) := by
    refine ⟨le_rfl, le_rfl, Or.inl rfl, h23_ne0, h23_netop, ?_⟩
    simp only [isFractionalExponent_iff, h23_inv, inv_one, ENNReal.toReal_one]; norm_num
  have h23weak : IsWeakPolytopeExponent 2 1 1 1 (2 / 3) := by
    refine ⟨le_rfl, le_rfl, h23_ne0, ?_, fun h ↦ absurd h h23_netop⟩
    simp only [isAdmissibleExponentStrip_iff, h23_inv, inv_one, ENNReal.toReal_one]
    constructor <;> norm_num
  have h23nstrong : ¬ IsStrongPolytopeExponent 2 1 1 1 (2 / 3) := fun h ↦ h.2 h23red
  have h2nweak : ¬ IsWeakPolytopeExponent 2 1 2 ∞ ∞ := fun h ↦ by
    have hsub := h.2.2.2.2 rfl
    simp only [isSubcriticalLinftyExponent_iff, h2_inv, ENNReal.inv_top, ENNReal.toReal_zero,
      add_zero] at hsub
    norm_num at hsub
  have hf₀_mem : ∀ p : ℝ≥0∞, MemLp f₀ p volume := fun p ↦
    memLp_indicator_const p (measurableSet_ball : MeasurableSet B).nullMeasurableSet 1
      (Or.inr measure_ball_lt_top.ne)
  have h3strong_e : IsStrongPolytopeExponent
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) 1 3 3 3 := by
    rw [finrank_eucl2]; exact h3strong
  have h5strong_e : IsStrongPolytopeExponent
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) 1 5 5 ∞ := by
    rw [finrank_eucl2]; exact h5strong
  have h4strong_e : IsStrongPolytopeExponent
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) 1 4 4 4 := by
    rw [finrank_eucl2]; exact h4strong
  have h23weak_e : IsWeakPolytopeExponent
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) 1 1 1 (2 / 3) := by
    rw [finrank_eucl2]; exact h23weak
  have h23nstrong_e : ¬ IsStrongPolytopeExponent
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) 1 1 1 (2 / 3) := by
    rw [finrank_eucl2]; exact h23nstrong
  have h2nweak_e : ¬ IsWeakPolytopeExponent
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) 1 2 ∞ ∞ := by
    rw [finrank_eucl2]; exact h2nweak
  refine ⟨h3strong, h5strong, h4strong, h32strong, h23weak, h23red, h23nstrong, h2nweak,
    hf₀_mem 3,
    memLp_bilinearBesselPotential_strongPolytope hs hsd h3strong_e (hf₀_mem 3) (hf₀_mem 3),
    memLp_bilinearBesselPotential_strongPolytope hs hsd h5strong_e (hf₀_mem 5) (hf₀_mem 5),
    memLp_bilinearBesselPotential_strongPolytope hs hsd h4strong_e (hf₀_mem 4) (hf₀_mem 4),
    memLorentz_bilinearBesselPotential_weakPolytope hs hsd h23weak_e (hf₀_mem 1) (hf₀_mem 1),
    ?_, ?_⟩
  · intro hbd
    exact h23nstrong_e ((exists_bilinearBesselPotential_strong_bound_iff hs hsd le_rfl le_rfl
      h23_ne0).mp hbd)
  · intro hbd
    exact h2nweak_e ((exists_bilinearBesselPotential_weak_bound_iff hs hsd (by norm_num) le_top
      ENNReal.top_ne_zero).mp hbd)

end ConcreteNonVacuity

end Papers.arxiv_2603_15962
