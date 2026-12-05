module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Lemmermeyer, "On the Babylonian
   Division of Trapezoids", arXiv:2608.29659 (v1), https://arxiv.org/abs/2608.29659. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Basic
public import PaperLib.Geometry.Polygon.SignedArea
public import PaperLib.Geometry.Polygon.Convex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import PaperLib.Geometry.Polygon.Convex.FanDissection

/-!
# Four Bricks Identities, Planar Area Decompositions, and Mean Inequalities

Formalization of the algebraic identities, planar rectangle dissections, and arithmetic-geometric
and arithmetic-quadratic mean inequalities from the Four Bricks section of
`trapez.tex` (`arXiv:2608.29659v1`), proved under standard Lean
axioms.

## Main declarations

- `add_sq_eq`, `add_sq_eq_sub_sq_add_four_mul`, `sub_sq_eq`, `add_sq_add_sub_sq_eq`,
  `euclid_prop_II_7`: Four Bricks binomial identities over arbitrary commutative rings.
- `axisRect`, `fourBricks_left_partition`, `fourBricks_left_area`, `fourBricks_middle_partition`,
  `fourBricks_middle_area`, `fourBricks_right_partition`, `fourBricks_right_area`: planar Lebesgue
  hull partitions and inclusion-exclusion identities for the three panels of `\label{Abb4B1}`.
- `am_gm_ineq_of_pos`, `am_gm_eq_iff`, `am_gm_of_pos`, `am_qm_ineq_of_pos`, `am_qm_eq_iff`: the
  two-variable AM-GM and AM-QM inequalities and equality criteria.

## Source correspondence

- `trapez.tex` (`arXiv:2608.29659v1`), subsections "Some Identities"
  (lines 275-368, `\label{E4B1}`-`\label{E4B4}`) and "The AGM Inequality"
  (lines 370-394).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_29659

open Module Set MeasureTheory EuclideanGeometry
open scoped Real RealInnerProductSpace EuclideanGeometry

/-! ### Section 1: Four Bricks Identities & Planar Area Decompositions -/

section Identities

variable {R : Type*} [CommRing R]

/-- Expansion of the square of a sum over a commutative ring. -/
theorem add_sq_eq (a b : R) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring

/-- Four Bricks identity relating the square of a sum and the square of a difference. -/
theorem add_sq_eq_sub_sq_add_four_mul (a b : R) :
    (a + b) ^ 2 = (a - b) ^ 2 + 4 * a * b := by ring

/-- Expansion of the square of a difference over a commutative ring. -/
theorem sub_sq_eq (a b : R) : (a - b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2 := by ring

/-- Parallelogram identity relating `(a + b) ^ 2 + (a - b) ^ 2` and `2 * a ^ 2 + 2 * b ^ 2`. -/
theorem add_sq_add_sub_sq_eq (a b : R) :
    (a + b) ^ 2 + (a - b) ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 := by ring

/-- Geometric algebraic identity `(a - b) ^ 2 + 2 * a * b = a ^ 2 + b ^ 2`. -/
theorem euclid_prop_II_7 (a b : R) : (a - b) ^ 2 + 2 * a * b = a ^ 2 + b ^ 2 := by ring

end Identities

section AxisRectangles

/-- Counterclockwise axis-aligned rectangle `[x₀, x₁] × [y₀, y₁]` as a planar `4`-gon in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def axisRect (x₀ x₁ y₀ y₁ : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[x₀, y₀], !₂[x₁, y₀], !₂[x₁, y₁], !₂[x₀, y₁]]⟩

/-- Definitional expansion of `axisRect`. -/
theorem axisRect_def (x₀ x₁ y₀ y₁ : ℝ) :
    axisRect x₀ x₁ y₀ y₁ = ⟨![!₂[x₀, y₀], !₂[x₁, y₀], !₂[x₁, y₁], !₂[x₀, y₁]]⟩ := by rfl

/-- Vertex `0` of `axisRect x₀ x₁ y₀ y₁` is `(x₀, y₀)`. -/
@[simp, grind =]
theorem axisRect_zero (x₀ x₁ y₀ y₁ : ℝ) : axisRect x₀ x₁ y₀ y₁ 0 = !₂[x₀, y₀] := by rfl

/-- Vertex `1` of `axisRect x₀ x₁ y₀ y₁` is `(x₁, y₀)`. -/
@[simp, grind =]
theorem axisRect_one (x₀ x₁ y₀ y₁ : ℝ) : axisRect x₀ x₁ y₀ y₁ 1 = !₂[x₁, y₀] := by rfl

/-- Vertex `2` of `axisRect x₀ x₁ y₀ y₁` is `(x₁, y₁)`. -/
@[simp, grind =]
theorem axisRect_two (x₀ x₁ y₀ y₁ : ℝ) : axisRect x₀ x₁ y₀ y₁ 2 = !₂[x₁, y₁] := by rfl

/-- Vertex `3` of `axisRect x₀ x₁ y₀ y₁` is `(x₀, y₁)`. -/
@[simp, grind =]
theorem axisRect_three (x₀ x₁ y₀ y₁ : ℝ) : axisRect x₀ x₁ y₀ y₁ 3 = !₂[x₀, y₁] := by rfl

private lemma isStrictlyPosConvex_four {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h02 : 0 < stdPlaneOrientation.areaForm (poly 1 - poly 0) (poly 2 - poly 0))
    (h03 : 0 < stdPlaneOrientation.areaForm (poly 1 - poly 0) (poly 3 - poly 0))
    (h10 : 0 < stdPlaneOrientation.areaForm (poly 2 - poly 1) (poly 0 - poly 1))
    (h13 : 0 < stdPlaneOrientation.areaForm (poly 2 - poly 1) (poly 3 - poly 1))
    (h20 : 0 < stdPlaneOrientation.areaForm (poly 3 - poly 2) (poly 0 - poly 2))
    (h21 : 0 < stdPlaneOrientation.areaForm (poly 3 - poly 2) (poly 1 - poly 2))
    (h31 : 0 < stdPlaneOrientation.areaForm (poly 0 - poly 3) (poly 1 - poly 3))
    (h32 : 0 < stdPlaneOrientation.areaForm (poly 0 - poly 3) (poly 2 - poly 3)) :
    poly.IsStrictlyPosConvex stdPlaneOrientation := by
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub]
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, finRotate_apply,
      Fin.reduceAdd] at hki hkr ⊢
  all_goals first
    | exact (hki rfl).elim
    | exact (hkr (by decide)).elim
    | assumption

/-- Oriented signed area of `axisRect x₀ x₁ y₀ y₁` equals `(x₁ - x₀) * (y₁ - y₀)`. -/
theorem signedArea_axisRect (x₀ x₁ y₀ y₁ : ℝ) :
    (axisRect x₀ x₁ y₀ y₁).signedArea stdPlaneOrientation = (x₁ - x₀) * (y₁ - y₀) := by
  rw [Polygon.signedArea_four_eq_diag]
  simp only [axisRect_zero, axisRect_one, axisRect_two, axisRect_three, vsub_eq_sub,
    stdPlaneOrientation_areaForm_apply]
  dsimp
  ring

/-- Every nondegenerate axis-aligned rectangle `axisRect x₀ x₁ y₀ y₁` (`x₀ < x₁`, `y₀ < y₁`) is
strictly positively convex under `stdPlaneOrientation`. -/
theorem isStrictlyPosConvex_axisRect {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    (axisRect x₀ x₁ y₀ y₁).IsStrictlyPosConvex stdPlaneOrientation := by
  have hpos : 0 < (x₁ - x₀) * (y₁ - y₀) := mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)
  refine isStrictlyPosConvex_four ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · simp only [axisRect_zero, axisRect_one, axisRect_two, axisRect_three,
        stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
      dsimp
      linarith

private lemma linear_comb_le (c₀ c₁ d : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (hp : c₀ * p 0 + c₁ * p 1 ≤ d) (hq : c₀ * q 0 + c₁ * q 1 ≤ d) :
    c₀ * (u * p 0 + v * q 0) + c₁ * (u * p 1 + v * q 1) ≤ d := by
  calc c₀ * (u * p 0 + v * q 0) + c₁ * (u * p 1 + v * q 1)
      = u * (c₀ * p 0 + c₁ * p 1) + v * (c₀ * q 0 + c₁ * q 1) := by ring
    _ ≤ u * d + v * d := by gcongr
    _ = d := by rw [← add_mul, huv, one_mul]

/-- The planar convex hull of `axisRect x₀ x₁ y₀ y₁` (`x₀ ≤ x₁`, `y₀ ≤ y₁`) equals the Cartesian
box `{p | x₀ ≤ p 0 ∧ p 0 ≤ x₁ ∧ y₀ ≤ p 1 ∧ p 1 ≤ y₁}`. -/
theorem axisRect_hull_eq {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) :
    (axisRect x₀ x₁ y₀ y₁).hull ℝ =
      {p : EuclideanSpace ℝ (Fin 2) | x₀ ≤ p 0 ∧ p 0 ≤ x₁ ∧ y₀ ≤ p 1 ∧ p 1 ≤ y₁} := by
  refine Subset.antisymm ?_ ?_
  · let B : Set (EuclideanSpace ℝ (Fin 2)) :=
      {p | x₀ ≤ p 0 ∧ p 0 ≤ x₁ ∧ y₀ ≤ p 1 ∧ p 1 ≤ y₁}
    have hB : Convex ℝ B := by
      intro p hp q hq a b ha hb hab
      dsimp only [B, mem_ofPred_eq] at hp hq ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h := linear_comb_le (-1) 0 (-x₀) p q ha hb hab
          (by linarith [hp.1]) (by linarith [hq.1])
        change x₀ ≤ a * p.ofLp 0 + b * q.ofLp 0; linarith
      · have h := linear_comb_le 1 0 x₁ p q ha hb hab
          (by linarith [hp.2.1]) (by linarith [hq.2.1])
        change a * p.ofLp 0 + b * q.ofLp 0 ≤ x₁; linarith
      · have h := linear_comb_le 0 (-1) (-y₀) p q ha hb hab
          (by linarith [hp.2.2.1]) (by linarith [hq.2.2.1])
        change y₀ ≤ a * p.ofLp 1 + b * q.ofLp 1; linarith
      · have h := linear_comb_le 0 1 y₁ p q ha hb hab
          (by linarith [hp.2.2.2]) (by linarith [hq.2.2.2])
        change a * p.ofLp 1 + b * q.ofLp 1 ≤ y₁; linarith
    rw [Polygon.hull_def]
    refine convexHull_min ?_ hB
    rintro _ ⟨i, rfl⟩
    fin_cases i <;>
      simp only [mem_ofPred_eq, axisRect_zero, axisRect_one, axisRect_two, axisRect_three,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith, by dsimp; linarith⟩
  · rintro p ⟨hx₀, hx₁, hy₀, hy₁⟩
    let α : ℝ := if x₀ = x₁ then 0 else (p 0 - x₀) / (x₁ - x₀)
    let β : ℝ := if y₀ = y₁ then 0 else (p 1 - y₀) / (y₁ - y₀)
    have hα0 : 0 ≤ α := by
      dsimp [α]; split_ifs with h
      · exact le_rfl
      · exact div_nonneg (sub_nonneg.mpr hx₀) (sub_nonneg.mpr hx)
    have hα1 : α ≤ 1 := by
      dsimp [α]; split_ifs with h
      · exact zero_le_one
      · rw [div_le_one (sub_pos.mpr (lt_of_le_of_ne hx h))]; linarith
    have hβ0 : 0 ≤ β := by
      dsimp [β]; split_ifs with h
      · exact le_rfl
      · exact div_nonneg (sub_nonneg.mpr hy₀) (sub_nonneg.mpr hy)
    have hβ1 : β ≤ 1 := by
      dsimp [β]; split_ifs with h
      · exact zero_le_one
      · rw [div_le_one (sub_pos.mpr (lt_of_le_of_ne hy h))]; linarith
    let w : Fin 4 → ℝ := ![(1 - α) * (1 - β), α * (1 - β), α * β, (1 - α) * β]
    have hw_sum : ∑ i : Fin 4, w i = 1 := by
      rw [Fin.sum_univ_four]
      dsimp [w]
      ring
    have hx_comb : (1 - α) * (1 - β) * x₀ + α * (1 - β) * x₁ +
        α * β * x₁ + (1 - α) * β * x₀ = p 0 := by
      dsimp [α]; split_ifs with h
      · subst h
        have hp0 : p 0 = x₀ := le_antisymm hx₁ hx₀
        rw [hp0]; ring
      · have hne : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
        field_simp [hne]; ring
    have hy_comb : (1 - α) * (1 - β) * y₀ + α * (1 - β) * y₀ +
        α * β * y₁ + (1 - α) * β * y₁ = p 1 := by
      dsimp [β]; split_ifs with h
      · subst h
        have hp1 : p 1 = y₀ := le_antisymm hy₁ hy₀
        rw [hp1]; ring
      · have hne : y₁ - y₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
        field_simp [hne]; ring
    have hcomb : Finset.univ.affineCombination ℝ (axisRect x₀ x₁ y₀ y₁).vertices w = p := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_four]
      ext j
      fin_cases j
      · change (((1 - α) * (1 - β)) • !₂[x₀, y₀] + (α * (1 - β)) • !₂[x₁, y₀] +
          (α * β) • !₂[x₁, y₁] + ((1 - α) * β) • !₂[x₀, y₁]) 0 = p 0
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hx_comb
      · change (((1 - α) * (1 - β)) • !₂[x₀, y₀] + (α * (1 - β)) • !₂[x₁, y₀] +
          (α * β) • !₂[x₁, y₁] + ((1 - α) * β) • !₂[x₀, y₁]) 1 = p 1
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hy_comb
    rw [Polygon.hull_def, Polygon.vertexSet_def, ← hcomb]
    refine affineCombination_mem_convexHull (fun i _ ↦ ?_) hw_sum
    fin_cases i <;> dsimp [w]
    · exact mul_nonneg (sub_nonneg.mpr hα1) (sub_nonneg.mpr hβ1)
    · exact mul_nonneg hα0 (sub_nonneg.mpr hβ1)
    · exact mul_nonneg hα0 hβ0
    · exact mul_nonneg (sub_nonneg.mpr hα1) hβ0

/-- Every proper affine line `{p | a * p 0 + b * p 1 = c}` in `EuclideanSpace ℝ (Fin 2)` has
Lebesgue measure `0`. -/
private lemma volume_linear_eq_zero (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    volume {p : EuclideanSpace ℝ (Fin 2) | a * p 0 + b * p 1 = c} = 0 := by
  have hsq : a ^ 2 + b ^ 2 ≠ 0 := by
    rcases hab with ha | hb
    · positivity
    · positivity
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ a * p 0 + b * p 1
      map_add' := fun p q ↦ by simp only [PiLp.add_apply]; ring
      map_smul' := fun r p ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let p₀ : EuclideanSpace ℝ (Fin 2) := (c / (a ^ 2 + b ^ 2)) • !₂[a, b]
  have hp₀ : f p₀ = c := by
    change a * ((c / (a ^ 2 + b ^ 2)) * a) + b * ((c / (a ^ 2 + b ^ 2)) * b) = c
    field_simp [hsq]
  let S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := AffineSubspace.mk' p₀ (LinearMap.ker f)
  have hS_set : (S : Set (EuclideanSpace ℝ (Fin 2))) = {p | a * p 0 + b * p 1 = c} := by
    ext p
    change p -ᵥ p₀ ∈ LinearMap.ker f ↔ a * p 0 + b * p 1 = c
    rw [LinearMap.mem_ker, vsub_eq_sub, map_sub, hp₀, sub_eq_zero]
    rfl
  have hne : S ≠ ⊤ := by
    intro htop
    have hmem : p₀ + !₂[a, b] ∈ (S : Set (EuclideanSpace ℝ (Fin 2))) := by rw [htop]; trivial
    have hker : p₀ + !₂[a, b] -ᵥ p₀ ∈ LinearMap.ker f := hmem
    rw [vsub_eq_sub, add_sub_cancel_left, LinearMap.mem_ker] at hker
    have hfa : f !₂[a, b] = a ^ 2 + b ^ 2 := by
      change a * a + b * b = a ^ 2 + b ^ 2; ring
    exact hsq (hfa ▸ hker)
  rw [← hS_set]
  exact Measure.addHaar_affineSubspace volume S hne

/-- Lebesgue area `volume.real` of the hull of `axisRect x₀ x₁ y₀ y₁` (`x₀ < x₁`, `y₀ < y₁`)
equals `(x₁ - x₀) * (y₁ - y₀)`. -/
theorem axisRect_measureReal_hull {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    volume.real ((axisRect x₀ x₁ y₀ y₁).hull ℝ) = (x₁ - x₀) * (y₁ - y₀) := by
  rw [(isStrictlyPosConvex_axisRect hx hy).measureReal_hull_eq_signedArea, signedArea_axisRect]

/-- Lebesgue area `volume.real` of the hull of `axisRect x₀ x₁ y₀ y₁` (`x₀ ≤ x₁`, `y₀ ≤ y₁`)
equals `(x₁ - x₀) * (y₁ - y₀)`, including degenerate rectangles of width or height `0`. -/
theorem axisRect_measureReal_hull_le {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) :
    volume.real ((axisRect x₀ x₁ y₀ y₁).hull ℝ) = (x₁ - x₀) * (y₁ - y₀) := by
  rcases lt_or_eq_of_le hx with hx_lt | rfl
  · rcases lt_or_eq_of_le hy with hy_lt | rfl
    · exact axisRect_measureReal_hull hx_lt hy_lt
    · have hsub : (axisRect x₀ x₁ y₀ y₀).hull ℝ ⊆ {p | 0 * p 0 + 1 * p 1 = y₀} := by
        rw [axisRect_hull_eq hx le_rfl]
        rintro p ⟨_, _, hy₁, hy₂⟩
        simp only [mem_ofPred_eq, zero_mul, one_mul, zero_add]
        exact le_antisymm hy₂ hy₁
      have hvol : volume ((axisRect x₀ x₁ y₀ y₀).hull ℝ) = 0 :=
        measure_mono_null hsub (volume_linear_eq_zero 0 1 y₀ (Or.inr one_ne_zero))
      rw [measureReal_def, hvol, ENNReal.toReal_zero, sub_self, mul_zero]
  · have hsub : (axisRect x₀ x₀ y₀ y₁).hull ℝ ⊆ {p | 1 * p 0 + 0 * p 1 = x₀} := by
      rw [axisRect_hull_eq le_rfl hy]
      rintro p ⟨hx₁, hx₂, _, _⟩
      simp only [mem_ofPred_eq, one_mul, zero_mul, add_zero]
      exact le_antisymm hx₂ hx₁
    have hvol : volume ((axisRect x₀ x₀ y₀ y₁).hull ℝ) = 0 :=
      measure_mono_null hsub (volume_linear_eq_zero 1 0 x₀ (Or.inl one_ne_zero))
    rw [measureReal_def, hvol, ENNReal.toReal_zero, sub_self, zero_mul]

private lemma measureReal_union_null_inter {s t : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : IsCompact s) (ht : IsCompact t) (hint : volume (s ∩ t) = 0) :
    volume.real (s ∪ t) = volume.real s + volume.real t :=
  measureReal_union₀ ht.isClosed.measurableSet.nullMeasurableSet hint
    hs.measure_lt_top.ne ht.measure_lt_top.ne

/-- Left panel partition: for `0 < a` and `0 < b`, `[0, a + b]^2` is the union of `[0, a]^2`,
`[a, a + b]^2`, `[0, a] × [a, a + b]`, and `[a, a + b] × [0, a]`. -/
theorem fourBricks_left_partition {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (axisRect 0 a 0 a).hull ℝ ∪ (axisRect a (a + b) a (a + b)).hull ℝ ∪
        (axisRect 0 a a (a + b)).hull ℝ ∪ (axisRect a (a + b) 0 a).hull ℝ =
      (axisRect 0 (a + b) 0 (a + b)).hull ℝ := by
  have hab : 0 ≤ a + b := by linarith
  have ha1 : a ≤ a + b := by linarith
  rw [axisRect_hull_eq ha.le ha.le, axisRect_hull_eq ha1 ha1, axisRect_hull_eq ha.le ha1,
    axisRect_hull_eq ha1 ha.le, axisRect_hull_eq hab hab]
  ext p
  simp only [mem_union, mem_ofPred_eq]
  constructor
  · rintro (((h | h) | h) | h) <;> refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hp0, hp0', hp1, hp1'⟩
    by_cases h0 : p 0 ≤ a <;> by_cases h1 : p 1 ≤ a
    · exact Or.inl (Or.inl (Or.inl ⟨hp0, h0, hp1, h1⟩))
    · exact Or.inl (Or.inr ⟨hp0, h0, le_of_not_ge h1, hp1'⟩)
    · exact Or.inr ⟨le_of_not_ge h0, hp0', hp1, h1⟩
    · exact Or.inl (Or.inl (Or.inr ⟨le_of_not_ge h0, hp0', le_of_not_ge h1, hp1'⟩))

/-- Left panel null overlaps and area sum: the four tiles of `[0, a + b]^2` have pairwise
Lebesgue-null intersections and their areas sum to `(a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2`. -/
theorem fourBricks_left_area {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let Q₁ := (axisRect 0 a 0 a).hull ℝ
    let Q₂ := (axisRect a (a + b) a (a + b)).hull ℝ
    let R₁ := (axisRect 0 a a (a + b)).hull ℝ
    let R₂ := (axisRect a (a + b) 0 a).hull ℝ
    (volume (Q₁ ∩ Q₂) = 0 ∧ volume (Q₁ ∩ R₁) = 0 ∧ volume (Q₁ ∩ R₂) = 0 ∧
      volume (Q₂ ∩ R₁) = 0 ∧ volume (Q₂ ∩ R₂) = 0 ∧ volume (R₁ ∩ R₂) = 0) ∧
    (volume.real ((axisRect 0 (a + b) 0 (a + b)).hull ℝ) =
      volume.real Q₁ + volume.real Q₂ + volume.real R₁ + volume.real R₂) ∧
    (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  intro Q₁ Q₂ R₁ R₂
  have hab : 0 < a + b := by linarith
  have ha1 : a < a + b := by linarith
  have hQ₁ : Q₁ = {p | 0 ≤ p 0 ∧ p 0 ≤ a ∧ 0 ≤ p 1 ∧ p 1 ≤ a} := axisRect_hull_eq ha.le ha.le
  have hQ₂ : Q₂ = {p | a ≤ p 0 ∧ p 0 ≤ a + b ∧ a ≤ p 1 ∧ p 1 ≤ a + b} :=
    axisRect_hull_eq ha1.le ha1.le
  have hR₁ : R₁ = {p | 0 ≤ p 0 ∧ p 0 ≤ a ∧ a ≤ p 1 ∧ p 1 ≤ a + b} :=
    axisRect_hull_eq ha.le ha1.le
  have hR₂ : R₂ = {p | a ≤ p 0 ∧ p 0 ≤ a + b ∧ 0 ≤ p 1 ∧ p 1 ≤ a} :=
    axisRect_hull_eq ha1.le ha.le
  have hn12 : volume (Q₁ ∩ Q₂) = 0 := measure_mono_null (by
    rw [hQ₁, hQ₂]; rintro p ⟨⟨_, h0, _, _⟩, ⟨h0', _, _, _⟩⟩
    change 1 * p 0 + 0 * p 1 = a; linarith) (volume_linear_eq_zero 1 0 a (Or.inl one_ne_zero))
  have hn13 : volume (Q₁ ∩ R₁) = 0 := measure_mono_null (by
    rw [hQ₁, hR₁]; rintro p ⟨⟨_, _, _, h1⟩, ⟨_, _, h1', _⟩⟩
    change 0 * p 0 + 1 * p 1 = a; linarith) (volume_linear_eq_zero 0 1 a (Or.inr one_ne_zero))
  have hn14 : volume (Q₁ ∩ R₂) = 0 := measure_mono_null (by
    rw [hQ₁, hR₂]; rintro p ⟨⟨_, h0, _, _⟩, ⟨h0', _, _, _⟩⟩
    change 1 * p 0 + 0 * p 1 = a; linarith) (volume_linear_eq_zero 1 0 a (Or.inl one_ne_zero))
  have hn23 : volume (Q₂ ∩ R₁) = 0 := measure_mono_null (by
    rw [hQ₂, hR₁]; rintro p ⟨⟨h0, _, _, _⟩, ⟨_, h0', _, _⟩⟩
    change 1 * p 0 + 0 * p 1 = a; linarith) (volume_linear_eq_zero 1 0 a (Or.inl one_ne_zero))
  have hn24 : volume (Q₂ ∩ R₂) = 0 := measure_mono_null (by
    rw [hQ₂, hR₂]; rintro p ⟨⟨_, _, h1, _⟩, ⟨_, _, _, h1'⟩⟩
    change 0 * p 0 + 1 * p 1 = a; linarith) (volume_linear_eq_zero 0 1 a (Or.inr one_ne_zero))
  have hn34 : volume (R₁ ∩ R₂) = 0 := measure_mono_null (by
    rw [hR₁, hR₂]; rintro p ⟨⟨_, h0, _, _⟩, ⟨h0', _, _, _⟩⟩
    change 1 * p 0 + 0 * p 1 = a; linarith) (volume_linear_eq_zero 1 0 a (Or.inl one_ne_zero))
  have hc1 : IsCompact Q₁ := (axisRect 0 a 0 a).isCompact_hull
  have hc2 : IsCompact Q₂ := (axisRect a (a + b) a (a + b)).isCompact_hull
  have hc3 : IsCompact R₁ := (axisRect 0 a a (a + b)).isCompact_hull
  have hc4 : IsCompact R₂ := (axisRect a (a + b) 0 a).isCompact_hull
  have hvol_eq : volume.real ((axisRect 0 (a + b) 0 (a + b)).hull ℝ) =
      volume.real Q₁ + volume.real Q₂ + volume.real R₁ + volume.real R₂ := by
    rw [← fourBricks_left_partition ha hb,
      measureReal_union_null_inter ((hc1.union hc2).union hc3) hc4 (by
        simp only [union_inter_distrib_right, measure_union_null_iff]
        exact ⟨⟨hn14, hn24⟩, hn34⟩),
      measureReal_union_null_inter (hc1.union hc2) hc3 (by
        simp only [union_inter_distrib_right, measure_union_null_iff]
        exact ⟨hn13, hn23⟩),
      measureReal_union_null_inter hc1 hc2 hn12]
  have halg : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
    have hbig := axisRect_measureReal_hull hab hab
    have hq1 := axisRect_measureReal_hull ha ha
    have hq2 := axisRect_measureReal_hull ha1 ha1
    have hr1 := axisRect_measureReal_hull ha ha1
    have hr2 := axisRect_measureReal_hull ha1 ha
    rw [hvol_eq, hq1, hq2, hr1, hr2] at hbig
    linarith
  exact ⟨⟨hn12, hn13, hn14, hn23, hn24, hn34⟩, hvol_eq, halg⟩

/-- Middle panel (Four Bricks) partition: for `0 < b ≤ a`, `[0, a + b]^2` is the union of the four
`a × b` / `b × a` bricks and the central square `[b, a]^2`. -/
theorem fourBricks_middle_partition {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    (axisRect b a b a).hull ℝ ∪ (axisRect 0 a 0 b).hull ℝ ∪
        (axisRect a (a + b) 0 a).hull ℝ ∪ (axisRect b (a + b) a (a + b)).hull ℝ ∪
        (axisRect 0 b b (a + b)).hull ℝ =
      (axisRect 0 (a + b) 0 (a + b)).hull ℝ := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have hab : 0 ≤ a + b := by linarith
  have ha1 : a ≤ a + b := by linarith
  have hb1 : b ≤ a + b := by linarith
  rw [axisRect_hull_eq hba hba, axisRect_hull_eq ha.le hb.le, axisRect_hull_eq ha1 ha.le,
    axisRect_hull_eq hb1 ha1, axisRect_hull_eq hb.le hb1, axisRect_hull_eq hab hab]
  ext p
  simp only [mem_union, mem_ofPred_eq]
  constructor
  · rintro ((((h | h) | h) | h) | h) <;>
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hp0, hp0', hp1, hp1'⟩
    by_cases h0a : p 0 ≤ a
    · by_cases h1b : p 1 ≤ b
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hp0, h0a, hp1, h1b⟩)))
      · by_cases h0b : p 0 ≤ b
        · exact Or.inr ⟨hp0, h0b, le_of_not_ge h1b, hp1'⟩
        · by_cases h1a : p 1 ≤ a
          · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨le_of_not_ge h0b, h0a, le_of_not_ge h1b, h1a⟩)))
          · exact Or.inl (Or.inr ⟨le_of_not_ge h0b, hp0', le_of_not_ge h1a, hp1'⟩)
    · by_cases h1a : p 1 ≤ a
      · exact Or.inl (Or.inl (Or.inr ⟨le_of_not_ge h0a, hp0', hp1, h1a⟩))
      · exact Or.inl (Or.inr ⟨by linarith, hp0', le_of_not_ge h1a, hp1'⟩)

/-- Middle panel (Four Bricks) null overlaps and area identity: the central square `[b, a]^2` and
the four bricks have pairwise Lebesgue-null intersections, and summing their areas yields
`(a + b) ^ 2 = (a - b) ^ 2 + 4 * a * b`. -/
theorem fourBricks_middle_area {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    let C := (axisRect b a b a).hull ℝ
    let B₀ := (axisRect 0 a 0 b).hull ℝ
    let B₁ := (axisRect a (a + b) 0 a).hull ℝ
    let B₂ := (axisRect b (a + b) a (a + b)).hull ℝ
    let B₃ := (axisRect 0 b b (a + b)).hull ℝ
    (volume (C ∩ B₀) = 0 ∧ volume (C ∩ B₁) = 0 ∧ volume (C ∩ B₂) = 0 ∧ volume (C ∩ B₃) = 0 ∧
      volume (B₀ ∩ B₁) = 0 ∧ volume (B₀ ∩ B₂) = 0 ∧ volume (B₀ ∩ B₃) = 0 ∧
      volume (B₁ ∩ B₂) = 0 ∧ volume (B₁ ∩ B₃) = 0 ∧ volume (B₂ ∩ B₃) = 0) ∧
    (volume.real ((axisRect 0 (a + b) 0 (a + b)).hull ℝ) =
      volume.real C + volume.real B₀ + volume.real B₁ + volume.real B₂ + volume.real B₃) ∧
    (a + b) ^ 2 = (a - b) ^ 2 + 4 * a * b := by
  intro C B₀ B₁ B₂ B₃
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have hab : 0 < a + b := by linarith
  have hC : C = {p | b ≤ p 0 ∧ p 0 ≤ a ∧ b ≤ p 1 ∧ p 1 ≤ a} := axisRect_hull_eq hba hba
  have hB₀ : B₀ = {p | 0 ≤ p 0 ∧ p 0 ≤ a ∧ 0 ≤ p 1 ∧ p 1 ≤ b} := axisRect_hull_eq ha.le hb.le
  have hB₁ : B₁ = {p | a ≤ p 0 ∧ p 0 ≤ a + b ∧ 0 ≤ p 1 ∧ p 1 ≤ a} :=
    axisRect_hull_eq (by linarith) ha.le
  have hB₂ : B₂ = {p | b ≤ p 0 ∧ p 0 ≤ a + b ∧ a ≤ p 1 ∧ p 1 ≤ a + b} :=
    axisRect_hull_eq (by linarith) (by linarith)
  have hB₃ : B₃ = {p | 0 ≤ p 0 ∧ p 0 ≤ b ∧ b ≤ p 1 ∧ p 1 ≤ a + b} :=
    axisRect_hull_eq hb.le (by linarith)
  have hnC0 : volume (C ∩ B₀) = 0 := measure_mono_null (by
    rw [hC, hB₀]; rintro p ⟨⟨_, _, h1, _⟩, ⟨_, _, _, h1'⟩⟩
    change 0 * p 0 + 1 * p 1 = b; linarith) (volume_linear_eq_zero 0 1 b (Or.inr one_ne_zero))
  have hnC1 : volume (C ∩ B₁) = 0 := measure_mono_null (by
    rw [hC, hB₁]; rintro p ⟨⟨_, h0, _, _⟩, ⟨h0', _, _, _⟩⟩
    change 1 * p 0 + 0 * p 1 = a; linarith) (volume_linear_eq_zero 1 0 a (Or.inl one_ne_zero))
  have hnC2 : volume (C ∩ B₂) = 0 := measure_mono_null (by
    rw [hC, hB₂]; rintro p ⟨⟨_, _, _, h1⟩, ⟨_, _, h1', _⟩⟩
    change 0 * p 0 + 1 * p 1 = a; linarith) (volume_linear_eq_zero 0 1 a (Or.inr one_ne_zero))
  have hnC3 : volume (C ∩ B₃) = 0 := measure_mono_null (by
    rw [hC, hB₃]; rintro p ⟨⟨h0, _, _, _⟩, ⟨_, h0', _, _⟩⟩
    change 1 * p 0 + 0 * p 1 = b; linarith) (volume_linear_eq_zero 1 0 b (Or.inl one_ne_zero))
  have hn01 : volume (B₀ ∩ B₁) = 0 := measure_mono_null (by
    rw [hB₀, hB₁]; rintro p ⟨⟨_, h0, _, _⟩, ⟨h0', _, _, _⟩⟩
    change 1 * p 0 + 0 * p 1 = a; linarith) (volume_linear_eq_zero 1 0 a (Or.inl one_ne_zero))
  have hn02 : volume (B₀ ∩ B₂) = 0 := measure_mono_null (by
    rw [hB₀, hB₂]; rintro p ⟨⟨_, _, _, h1⟩, ⟨_, _, h1', _⟩⟩
    change 0 * p 0 + 1 * p 1 = a; linarith) (volume_linear_eq_zero 0 1 a (Or.inr one_ne_zero))
  have hn03 : volume (B₀ ∩ B₃) = 0 := measure_mono_null (by
    rw [hB₀, hB₃]; rintro p ⟨⟨_, _, _, h1⟩, ⟨_, _, h1', _⟩⟩
    change 0 * p 0 + 1 * p 1 = b; linarith) (volume_linear_eq_zero 0 1 b (Or.inr one_ne_zero))
  have hn12 : volume (B₁ ∩ B₂) = 0 := measure_mono_null (by
    rw [hB₁, hB₂]; rintro p ⟨⟨_, _, _, h1⟩, ⟨_, _, h1', _⟩⟩
    change 0 * p 0 + 1 * p 1 = a; linarith) (volume_linear_eq_zero 0 1 a (Or.inr one_ne_zero))
  have hn13 : volume (B₁ ∩ B₃) = 0 := measure_mono_null (by
    rw [hB₁, hB₃]; rintro p ⟨⟨h0, _, _, _⟩, ⟨_, h0', _, _⟩⟩
    change 1 * p 0 + 0 * p 1 = b; linarith) (volume_linear_eq_zero 1 0 b (Or.inl one_ne_zero))
  have hn23 : volume (B₂ ∩ B₃) = 0 := measure_mono_null (by
    rw [hB₂, hB₃]; rintro p ⟨⟨h0, _, _, _⟩, ⟨_, h0', _, _⟩⟩
    change 1 * p 0 + 0 * p 1 = b; linarith) (volume_linear_eq_zero 1 0 b (Or.inl one_ne_zero))
  have hcC : IsCompact C := (axisRect b a b a).isCompact_hull
  have hc0 : IsCompact B₀ := (axisRect 0 a 0 b).isCompact_hull
  have hc1 : IsCompact B₁ := (axisRect a (a + b) 0 a).isCompact_hull
  have hc2 : IsCompact B₂ := (axisRect b (a + b) a (a + b)).isCompact_hull
  have hc3 : IsCompact B₃ := (axisRect 0 b b (a + b)).isCompact_hull
  have hvol_eq : volume.real ((axisRect 0 (a + b) 0 (a + b)).hull ℝ) =
      volume.real C + volume.real B₀ + volume.real B₁ + volume.real B₂ + volume.real B₃ := by
    rw [← fourBricks_middle_partition hb hba,
      measureReal_union_null_inter (((hcC.union hc0).union hc1).union hc2) hc3 (by
        simp only [union_inter_distrib_right, measure_union_null_iff]
        exact ⟨⟨⟨hnC3, hn03⟩, hn13⟩, hn23⟩),
      measureReal_union_null_inter ((hcC.union hc0).union hc1) hc2 (by
        simp only [union_inter_distrib_right, measure_union_null_iff]
        exact ⟨⟨hnC2, hn02⟩, hn12⟩),
      measureReal_union_null_inter (hcC.union hc0) hc1 (by
        simp only [union_inter_distrib_right, measure_union_null_iff]
        exact ⟨hnC1, hn01⟩),
      measureReal_union_null_inter hcC hc0 hnC0]
  have halg : (a + b) ^ 2 = (a - b) ^ 2 + 4 * a * b := by
    have hbig := axisRect_measureReal_hull hab hab
    have hc_area := axisRect_measureReal_hull_le hba hba
    have hb0_area := axisRect_measureReal_hull ha hb
    have hb1_area := axisRect_measureReal_hull (by linarith : a < a + b) ha
    have hb2_area := axisRect_measureReal_hull (by linarith : b < a + b) (by linarith : a < a + b)
    have hb3_area := axisRect_measureReal_hull hb (by linarith : b < a + b)
    rw [hvol_eq, hc_area, hb0_area, hb1_area, hb2_area, hb3_area] at hbig
    linarith
  exact ⟨⟨hnC0, hnC1, hnC2, hnC3, hn01, hn02, hn03, hn12, hn13, hn23⟩, hvol_eq, halg⟩

/-- Right panel partition: for `0 < b ≤ a`, `[0, a + b]^2` is covered by two `a × a` squares
`[0, a]^2` and `[b, a + b]^2` together with two `b × b` squares `[a, a + b] × [0, b]` and
`[0, b] × [a, a + b]`. -/
theorem fourBricks_right_partition {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    (axisRect 0 a 0 a).hull ℝ ∪ (axisRect b (a + b) b (a + b)).hull ℝ ∪
        (axisRect a (a + b) 0 b).hull ℝ ∪ (axisRect 0 b a (a + b)).hull ℝ =
      (axisRect 0 (a + b) 0 (a + b)).hull ℝ := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have hab : 0 ≤ a + b := by linarith
  have ha1 : a ≤ a + b := by linarith
  have hb1 : b ≤ a + b := by linarith
  rw [axisRect_hull_eq ha.le ha.le, axisRect_hull_eq hb1 hb1, axisRect_hull_eq ha1 hb.le,
    axisRect_hull_eq hb.le ha1, axisRect_hull_eq hab hab]
  ext p
  simp only [mem_union, mem_ofPred_eq]
  constructor
  · rintro (((h | h) | h) | h) <;> refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hp0, hp0', hp1, hp1'⟩
    by_cases h0a : p 0 ≤ a <;> by_cases h1a : p 1 ≤ a
    · exact Or.inl (Or.inl (Or.inl ⟨hp0, h0a, hp1, h1a⟩))
    · by_cases h0b : p 0 ≤ b
      · exact Or.inr ⟨hp0, h0b, le_of_not_ge h1a, hp1'⟩
      · exact Or.inl (Or.inl (Or.inr ⟨le_of_not_ge h0b, hp0', by linarith, hp1'⟩))
    · by_cases h1b : p 1 ≤ b
      · exact Or.inl (Or.inr ⟨le_of_not_ge h0a, hp0', hp1, h1b⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨by linarith, hp0', le_of_not_ge h1b, hp1'⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨by linarith, hp0', by linarith, hp1'⟩))

/-- Right panel inclusion-exclusion area identity: the two `a × a` squares overlap precisely on
`[b, a]^2` while all other pairwise overlaps are Lebesgue-null, yielding
`(a + b) ^ 2 + (a - b) ^ 2 = 2 * a ^ 2 + 2 * b ^ 2`. -/
theorem fourBricks_right_area {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    let G₁ := (axisRect 0 a 0 a).hull ℝ
    let G₂ := (axisRect b (a + b) b (a + b)).hull ℝ
    let R₁ := (axisRect a (a + b) 0 b).hull ℝ
    let R₂ := (axisRect 0 b a (a + b)).hull ℝ
    let C := (axisRect b a b a).hull ℝ
    (G₁ ∩ G₂ = C ∧ volume (G₁ ∩ R₁) = 0 ∧ volume (G₁ ∩ R₂) = 0 ∧
      volume (G₂ ∩ R₁) = 0 ∧ volume (G₂ ∩ R₂) = 0 ∧ volume (R₁ ∩ R₂) = 0) ∧
    (volume.real ((axisRect 0 (a + b) 0 (a + b)).hull ℝ) + volume.real C =
      volume.real G₁ + volume.real G₂ + volume.real R₁ + volume.real R₂) ∧
    (a + b) ^ 2 + (a - b) ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 := by
  intro G₁ G₂ R₁ R₂ C
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have hab : 0 < a + b := by linarith
  have hG₁ : G₁ = {p | 0 ≤ p 0 ∧ p 0 ≤ a ∧ 0 ≤ p 1 ∧ p 1 ≤ a} := axisRect_hull_eq ha.le ha.le
  have hG₂ : G₂ = {p | b ≤ p 0 ∧ p 0 ≤ a + b ∧ b ≤ p 1 ∧ p 1 ≤ a + b} :=
    axisRect_hull_eq (by linarith) (by linarith)
  have hR₁ : R₁ = {p | a ≤ p 0 ∧ p 0 ≤ a + b ∧ 0 ≤ p 1 ∧ p 1 ≤ b} :=
    axisRect_hull_eq (by linarith) hb.le
  have hR₂ : R₂ = {p | 0 ≤ p 0 ∧ p 0 ≤ b ∧ a ≤ p 1 ∧ p 1 ≤ a + b} :=
    axisRect_hull_eq hb.le (by linarith)
  have hC : C = {p | b ≤ p 0 ∧ p 0 ≤ a ∧ b ≤ p 1 ∧ p 1 ≤ a} := axisRect_hull_eq hba hba
  have h12 : G₁ ∩ G₂ = C := by
    rw [hG₁, hG₂, hC]; ext p; simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨_, h0a, _, h1a⟩, ⟨h0b, _, h1b, _⟩⟩; exact ⟨h0b, h0a, h1b, h1a⟩
    · rintro ⟨h0b, h0a, h1b, h1a⟩
      exact ⟨⟨by linarith, h0a, by linarith, h1a⟩, ⟨h0b, by linarith, h1b, by linarith⟩⟩
  have hn13 : volume (G₁ ∩ R₁) = 0 := measure_mono_null (by
    rw [hG₁, hR₁]; rintro p ⟨⟨_, h0, _, _⟩, ⟨h0', _, _, _⟩⟩
    change 1 * p 0 + 0 * p 1 = a; linarith) (volume_linear_eq_zero 1 0 a (Or.inl one_ne_zero))
  have hn14 : volume (G₁ ∩ R₂) = 0 := measure_mono_null (by
    rw [hG₁, hR₂]; rintro p ⟨⟨_, _, _, h1⟩, ⟨_, _, h1', _⟩⟩
    change 0 * p 0 + 1 * p 1 = a; linarith) (volume_linear_eq_zero 0 1 a (Or.inr one_ne_zero))
  have hn23 : volume (G₂ ∩ R₁) = 0 := measure_mono_null (by
    rw [hG₂, hR₁]; rintro p ⟨⟨_, _, h1, _⟩, ⟨_, _, _, h1'⟩⟩
    change 0 * p 0 + 1 * p 1 = b; linarith) (volume_linear_eq_zero 0 1 b (Or.inr one_ne_zero))
  have hn24 : volume (G₂ ∩ R₂) = 0 := measure_mono_null (by
    rw [hG₂, hR₂]; rintro p ⟨⟨h0, _, _, _⟩, ⟨_, h0', _, _⟩⟩
    change 1 * p 0 + 0 * p 1 = b; linarith) (volume_linear_eq_zero 1 0 b (Or.inl one_ne_zero))
  have hn34 : volume (R₁ ∩ R₂) = 0 := measure_mono_null (by
    rw [hR₁, hR₂]; rintro p ⟨⟨h0, _, _, _⟩, ⟨_, h0', _, _⟩⟩
    change 1 * p 0 + 0 * p 1 = a; linarith) (volume_linear_eq_zero 1 0 a (Or.inl one_ne_zero))
  have hc1 : IsCompact G₁ := (axisRect 0 a 0 a).isCompact_hull
  have hc2 : IsCompact G₂ := (axisRect b (a + b) b (a + b)).isCompact_hull
  have hc3 : IsCompact R₁ := (axisRect a (a + b) 0 b).isCompact_hull
  have hc4 : IsCompact R₂ := (axisRect 0 b a (a + b)).isCompact_hull
  have h12_eq : volume.real (G₁ ∪ G₂) + volume.real C = volume.real G₁ + volume.real G₂ := by
    rw [← h12]
    exact measureReal_union_add_inter₀ hc2.isClosed.measurableSet.nullMeasurableSet
      hc1.measure_lt_top.ne hc2.measure_lt_top.ne
  have hvol_eq : volume.real ((axisRect 0 (a + b) 0 (a + b)).hull ℝ) + volume.real C =
      volume.real G₁ + volume.real G₂ + volume.real R₁ + volume.real R₂ := by
    rw [← fourBricks_right_partition hb hba,
      measureReal_union_null_inter ((hc1.union hc2).union hc3) hc4 (by
        simp only [union_inter_distrib_right, measure_union_null_iff]
        exact ⟨⟨hn14, hn24⟩, hn34⟩),
      measureReal_union_null_inter (hc1.union hc2) hc3 (by
        simp only [union_inter_distrib_right, measure_union_null_iff]
        exact ⟨hn13, hn23⟩)]
    linarith
  have halg : (a + b) ^ 2 + (a - b) ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 := by
    have hbig := axisRect_measureReal_hull hab hab
    have hC_area := axisRect_measureReal_hull_le hba hba
    have hG1_area := axisRect_measureReal_hull ha ha
    have hG2_area := axisRect_measureReal_hull (by linarith : b < a + b) (by linarith : b < a + b)
    have hR1_area := axisRect_measureReal_hull (by linarith : a < a + b) hb
    have hR2_area := axisRect_measureReal_hull hb (by linarith : a < a + b)
    rw [hbig, hC_area, hG1_area, hG2_area, hR1_area, hR2_area] at hvol_eq
    linarith
  exact ⟨⟨h12, hn13, hn14, hn23, hn24, hn34⟩, hvol_eq, halg⟩

end AxisRectangles

/-! ### Section 2: Arithmetic-Geometric and Quadratic-Arithmetic Mean Inequalities -/

section Means

/-- The arithmetic-geometric mean inequality for positive reals, proved directly from the Four
Bricks identity `(a + b) ^ 2 = (a - b) ^ 2 + 4 * a * b`. -/
theorem am_gm_ineq_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a * b) ≤ (a + b) / 2 := by
  have hid := add_sq_eq_sub_sq_add_four_mul a b
  have hsq : a * b ≤ ((a + b) / 2) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  exact Real.sqrt_le_iff.mpr ⟨by linarith, hsq⟩

/-- Equality holds in the two-variable AM-GM inequality for positive reals if and only if
`a = b`. -/
theorem am_gm_eq_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a * b) = (a + b) / 2 ↔ a = b := by
  constructor
  · intro heq
    have hsq : Real.sqrt (a * b) ^ 2 = ((a + b) / 2) ^ 2 := congrArg (· ^ 2) heq
    rw [Real.sq_sqrt (mul_nonneg ha.le hb.le)] at hsq
    have hid := add_sq_eq_sub_sq_add_four_mul a b
    have hdiff : (a - b) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
  · rintro rfl
    have h2 : a * a = a ^ 2 := by ring
    rw [h2, Real.sqrt_sq ha.le]
    ring

/-- Combined AM-GM inequality and equality criterion for positive reals. -/
theorem am_gm_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a * b) ≤ (a + b) / 2 ∧ (Real.sqrt (a * b) = (a + b) / 2 ↔ a = b) :=
  ⟨am_gm_ineq_of_pos ha hb, am_gm_eq_iff ha hb⟩

/-- The arithmetic-quadratic mean inequality for positive reals, proved directly from
`(a + b) ^ 2 + (a - b) ^ 2 = 2 * a ^ 2 + 2 * b ^ 2`. -/
theorem am_qm_ineq_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a + b) / 2 ≤ Real.sqrt ((a ^ 2 + b ^ 2) / 2) := by
  have hid := add_sq_add_sub_sq_eq a b
  have hsq : ((a + b) / 2) ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 := by nlinarith [sq_nonneg (a - b)]
  have hpos : 0 ≤ (a + b) / 2 := by linarith
  exact (Real.le_sqrt hpos (by positivity)).mpr hsq

/-- Equality holds in the two-variable AM-QM inequality for positive reals if and only if
`a = b`. -/
theorem am_qm_eq_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a + b) / 2 = Real.sqrt ((a ^ 2 + b ^ 2) / 2) ↔ a = b := by
  constructor
  · intro heq
    have hsq : ((a + b) / 2) ^ 2 = Real.sqrt ((a ^ 2 + b ^ 2) / 2) ^ 2 :=
      congrArg (· ^ 2) heq
    rw [Real.sq_sqrt (by positivity)] at hsq
    have hid := add_sq_add_sub_sq_eq a b
    have hdiff : (a - b) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
  · rintro rfl
    have h2 : (a ^ 2 + a ^ 2) / 2 = a ^ 2 := by ring
    rw [h2, Real.sqrt_sq ha.le]
    ring

end Means

end Papers.arxiv_2608_29659
