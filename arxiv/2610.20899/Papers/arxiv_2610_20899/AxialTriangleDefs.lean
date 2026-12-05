module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Aldrich, Daniel Gulbrandsen, Clara
   Keddy, "Enumerating Integral Points on Triangles in $\mathbb{R}^3$", arXiv:2610.20899,
   https://arxiv.org/abs/2610.20899. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Pick
public import PaperLib.NumberTheory.Denumerant.Binner
public import PaperLib.NumberTheory.GeometryOfNumbers.PlaneLattice

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Axial Triangles in `ℝ³`, Octant Reflections, Plane Shifts, and Denumerant Bridges

This module defines axial triangles in `EuclideanSpace ℝ (Fin 3)` together with their boundaries,
relative interiors, coordinate-sign octant reflection isometries, plane-shift embeddings into
two-dimensional integer plane lattices `ZLattice.planeSubmodule`, and cardinality bridges to
Sylvester's denumerant `Nat.denumerant`, formalizing the geometric setup of Section 1 and
Section 3.1 of Aldrich, Gulbrandsen, and Keddy (`arXiv:2610.20899`).

## Main declarations

- `Papers.arxiv_2610_20899.axialTriangleVertices`,
  `Papers.arxiv_2610_20899.axialAffineTriangle`,
  `Papers.arxiv_2610_20899.axialTriangle`,
  `Papers.arxiv_2610_20899.IsAxialTriangle`,
  `Papers.arxiv_2610_20899.isAxialTriangle_iff_exists_vertices`,
  `Papers.arxiv_2610_20899.axialTriangleBoundary`,
  `Papers.arxiv_2610_20899.axialTriangleRelInterior`,
  `Papers.arxiv_2610_20899.mem_axialTriangle_iff_nonneg`,
  `Papers.arxiv_2610_20899.axialTriangleRelInterior_eq_filter_pos`.
- `Papers.arxiv_2610_20899.coordSignIsometry`,
  `Papers.arxiv_2610_20899.exists_octant_isometry_axialTriangle`,
  `Papers.arxiv_2610_20899.axialShiftIsometry`,
  `Papers.arxiv_2610_20899.axialShiftedPolygon`,
  `Papers.arxiv_2610_20899.axialShiftedPolygon_hull_eq`,
  `Papers.arxiv_2610_20899.axialShiftedPolygon_frontier_hull_eq`,
  `Papers.arxiv_2610_20899.axialShiftedPolygon_interior_hull_eq`.
- `Papers.arxiv_2610_20899.ncard_axialTriangle_inter_stdIntLattice_eq_denumerant`,
  `Papers.arxiv_2610_20899.ncard_axialTriangleRelInterior_inter_stdIntLattice_eq_denumerant`.

## Source correspondence

`main.tex` (`arXiv:2610.20899`), Section 1 (`L68-100`) and
Section `\label{subsec:axial triangles}` (`L383-388`, `L486-545`), including axial triangle
definitions (`L384-387`), plane equation `\label{eqn:T}`, octant sign reflections (`L488-493`),
and the shifted plane triangle (`L596-615`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_20899

open Set Submodule Module MeasureTheory AlgebraicGeometry
open PaperLib.EuclideanLattice (stdIntLattice mem_stdIntLattice_iff)
open scoped Matrix ZLattice

/-! ### Section 1: Axial Triangles, Boundary, and Relative Interior -/

/-- The three vertices `(a, 0, 0)`, `(0, b, 0)`, and `(0, 0, c)` of an axial triangle in `ℝ³`. -/
noncomputable def axialTriangleVertices (a b c : ℤ) : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[(a : ℝ), 0, 0], !₂[0, (b : ℝ), 0], !₂[0, 0, (c : ℝ)]]

/-- Definitional unfolding of `axialTriangleVertices`. -/
theorem axialTriangleVertices_def (a b c : ℤ) :
    axialTriangleVertices a b c =
      ![!₂[(a : ℝ), 0, 0], !₂[0, (b : ℝ), 0], !₂[0, 0, (c : ℝ)]] := by rfl

/-- Vertex `0` of `axialTriangleVertices a b c` is `(a, 0, 0)`. -/
@[simp, grind =] theorem axialTriangleVertices_zero (a b c : ℤ) :
    axialTriangleVertices a b c 0 = !₂[(a : ℝ), 0, 0] := by rfl

/-- Vertex `1` of `axialTriangleVertices a b c` is `(0, b, 0)`. -/
@[simp, grind =] theorem axialTriangleVertices_one (a b c : ℤ) :
    axialTriangleVertices a b c 1 = !₂[0, (b : ℝ), 0] := by rfl

/-- Vertex `2` of `axialTriangleVertices a b c` is `(0, 0, c)`. -/
@[simp, grind =] theorem axialTriangleVertices_two (a b c : ℤ) :
    axialTriangleVertices a b c 2 = !₂[0, 0, (c : ℝ)] := by rfl

/-- Every vertex of `axialTriangleVertices a b c` lies in `EuclideanLattice.stdIntLattice 3`. -/
theorem axialTriangleVertices_mem_stdIntLattice (a b c : ℤ) (i : Fin 3) :
    axialTriangleVertices a b c i ∈ stdIntLattice 3 := by
  rw [mem_stdIntLattice_iff]
  fin_cases i <;> intro j <;> fin_cases j <;>
    first | exact ⟨a, rfl⟩ | exact ⟨b, rfl⟩ | exact ⟨c, rfl⟩ |
      exact ⟨0, by simp [axialTriangleVertices]⟩

/-- When `b` and `c` are nonzero, `(a, 0, 0)`, `(0, b, 0)`, `(0, 0, c)` are affinely independent
over `ℝ`. -/
theorem affineIndependent_axialTriangleVertices {a b c : ℤ} (hb : b ≠ 0)
    (hc : c ≠ 0) : AffineIndependent ℝ (axialTriangleVertices a b c) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro f hf
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  rw [huniv, Finset.sum_pair (by decide)] at hf
  have hp1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) hf
  have hp2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) hf
  simp only [vsub_eq_sub, axialTriangleVertices_one, axialTriangleVertices_zero,
    axialTriangleVertices_two, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero,
    mul_zero, add_zero, zero_add] at hp1 hp2
  have hf1 : f ⟨1, by decide⟩ = 0 := (mul_eq_zero.mp hp1).resolve_right (Int.cast_ne_zero.mpr hb)
  have hf2 : f ⟨2, by decide⟩ = 0 := (mul_eq_zero.mp hp2).resolve_right (Int.cast_ne_zero.mpr hc)
  rintro ⟨i, hi⟩; fin_cases i; exacts [(hi rfl).elim, hf1, hf2]

/-- The nondegenerate `Affine.Triangle` spanned by `(a, 0, 0)`, `(0, b, 0)`, and `(0, 0, c)` for
nonzero `b, c`. -/
noncomputable def axialAffineTriangle (a b c : ℤ) (hb : b ≠ 0) (hc : c ≠ 0) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)) :=
  ⟨axialTriangleVertices a b c, affineIndependent_axialTriangleVertices hb hc⟩

/-- Definitional unfolding of `axialAffineTriangle`. -/
theorem axialAffineTriangle_def (a b c : ℤ) (hb : b ≠ 0) (hc : c ≠ 0) :
    axialAffineTriangle a b c hb hc =
      ⟨axialTriangleVertices a b c, affineIndependent_axialTriangleVertices hb hc⟩ := by rfl

/-- Vertices of `axialAffineTriangle`. -/
@[simp, grind =] theorem axialAffineTriangle_points (a b c : ℤ) (hb : b ≠ 0)
    (hc : c ≠ 0) (i : Fin 3) :
    (axialAffineTriangle a b c hb hc).points i = axialTriangleVertices a b c i := by rfl

/-- The axial triangle `conv {(a, 0, 0), (0, b, 0), (0, 0, c)}` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def axialTriangle (a b c : ℤ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ (Set.range (axialTriangleVertices a b c))

/-- Definitional unfolding of `axialTriangle`. -/
theorem axialTriangle_def (a b c : ℤ) :
    axialTriangle a b c = convexHull ℝ (Set.range (axialTriangleVertices a b c)) := by rfl

/-- Barycentric membership characterization for `axialTriangle`. -/
@[simp, grind =] theorem mem_axialTriangle_iff {a b c : ℤ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ axialTriangle a b c ↔
      ∃ t₀ t₁ t₂ : ℝ, 0 ≤ t₀ ∧ 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ t₀ + t₁ + t₂ = 1 ∧
        p 0 = t₀ * (a : ℝ) ∧ p 1 = t₁ * (b : ℝ) ∧ p 2 = t₂ * (c : ℝ) := by
  rw [axialTriangle_def]; constructor
  · intro hp
    let S : Set (EuclideanSpace ℝ (Fin 3)) := {q | ∃ t₀ t₁ t₂ : ℝ, 0 ≤ t₀ ∧ 0 ≤ t₁ ∧ 0 ≤ t₂ ∧
      t₀ + t₁ + t₂ = 1 ∧ q 0 = t₀ * (a : ℝ) ∧ q 1 = t₁ * (b : ℝ) ∧ q 2 = t₂ * (c : ℝ)}
    have hconv : Convex ℝ S := fun x ⟨x₀, x₁, x₂, hx₀, hx₁, hx₂, hxs, h0, h1, h2⟩
        y ⟨y₀, y₁, y₂, hy₀, hy₁, hy₂, hys, k0, k1, k2⟩ u v hu hv huv ↦
      ⟨u * x₀ + v * y₀, u * x₁ + v * y₁, u * x₂ + v * y₂, by positivity, by positivity,
        by positivity, by linear_combination u * hxs + v * hys + huv,
        by simp [h0, k0]; ring, by simp [h1, k1]; ring, by simp [h2, k2]; ring⟩
    refine convexHull_min ?_ hconv hp
    rintro _ ⟨i, rfl⟩; fin_cases i
    · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp, by simp, by simp⟩
    · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp, by simp, by simp⟩
    · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp, by simp, by simp⟩
  · rintro ⟨t₀, t₁, t₂, ht₀, ht₁, ht₂, hsum, hp0, hp1, hp2⟩
    let w : Fin 3 → ℝ := ![t₀, t₁, t₂]
    have hw_sum : ∑ i : Fin 3, w i = 1 := by simpa [Fin.sum_univ_three, w] using hsum
    rw [show p = Finset.univ.affineCombination ℝ (axialTriangleVertices a b c) w by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_three]
      ext j; fin_cases j <;> simp [w, hp0, hp1, hp2]]
    exact affineCombination_mem_convexHull (fun i _ ↦ by fin_cases i <;> assumption) hw_sum

/-- For nonzero `b, c`, `(axialAffineTriangle a b c hb hc).closedInterior = axialTriangle a b c`. -/
theorem axialAffineTriangle_closedInterior_eq (a b c : ℤ) (hb : b ≠ 0) (hc : c ≠ 0) :
    (axialAffineTriangle a b c hb hc).closedInterior = axialTriangle a b c := by
  rw [← (axialAffineTriangle a b c hb hc).convexHull_eq_closedInterior, axialTriangle_def,
    axialAffineTriangle_def]

/-- Every `axialTriangle a b c` is compact. -/
theorem isCompact_axialTriangle (a b c : ℤ) : IsCompact (axialTriangle a b c) := by
  rw [axialTriangle_def]
  exact (Set.finite_range _).isCompact_convexHull ℝ

/-- Every `axialTriangle a b c` is convex. -/
theorem convex_axialTriangle (a b c : ℤ) : Convex ℝ (axialTriangle a b c) := by
  rw [axialTriangle_def]
  exact convex_convexHull ℝ _

/-- Normalized coordinate characterization of `axialTriangle a b c` for nonzero `a, b, c : ℤ`. -/
theorem mem_axialTriangle_iff_of_ne_zero {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ axialTriangle a b c ↔
      0 ≤ p 0 / (a : ℝ) ∧ 0 ≤ p 1 / (b : ℝ) ∧ 0 ≤ p 2 / (c : ℝ) ∧
        p 0 / (a : ℝ) + p 1 / (b : ℝ) + p 2 / (c : ℝ) = 1 := by
  have ha' : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hb' : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hc' : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
  rw [mem_axialTriangle_iff]
  refine ⟨fun ⟨t₀, t₁, t₂, ht₀, ht₁, ht₂, hsum, hp0, hp1, hp2⟩ ↦ ?_,
    fun ⟨h0, h1, h2, hsum⟩ ↦ ⟨p 0 / a, p 1 / b, p 2 / c, h0, h1, h2, hsum,
      (div_mul_cancel₀ _ ha').symm, (div_mul_cancel₀ _ hb').symm, (div_mul_cancel₀ _ hc').symm⟩⟩
  rw [hp0, hp1, hp2, mul_div_cancel_right₀ _ ha', mul_div_cancel_right₀ _ hb',
    mul_div_cancel_right₀ _ hc']; exact ⟨ht₀, ht₁, ht₂, hsum⟩

/-- Plane-equation and nonnegativity characterization of `axialTriangle a b c` for positive
`a, b, c : ℕ`. -/
theorem mem_axialTriangle_iff_nonneg {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ axialTriangle a b c ↔
      0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧
        ((b * c : ℕ) : ℝ) * p 0 + ((a * c : ℕ) : ℝ) * p 1 + ((a * b : ℕ) : ℝ) * p 2 =
          ((a * b * c : ℕ) : ℝ) := by
  have hap : (0 : ℝ) < a := by exact_mod_cast ha
  have hbp : (0 : ℝ) < b := by exact_mod_cast hb
  have hcp : (0 : ℝ) < c := by exact_mod_cast hc
  rw [mem_axialTriangle_iff_of_ne_zero (by omega) (by omega) (by omega)]
  have hsum_eq : p 0 / ((a : ℤ) : ℝ) + p 1 / ((b : ℤ) : ℝ) + p 2 / ((c : ℤ) : ℝ) = 1 ↔
      ((b * c : ℕ) : ℝ) * p 0 + ((a * c : ℕ) : ℝ) * p 1 + ((a * b : ℕ) : ℝ) * p 2 =
        ((a * b * c : ℕ) : ℝ) := by
    push_cast; rw [← mul_left_inj' (by positivity : ((a : ℝ) * b * c) ≠ 0), one_mul]
    rw [show (p 0 / a + p 1 / b + p 2 / c) * ((a : ℝ) * b * c) =
        b * c * p 0 + a * c * p 1 + a * b * p 2 by field_simp [hap.ne', hbp.ne', hcp.ne']]
  simp only [Int.cast_natCast]
  exact ⟨fun ⟨h0, h1, h2, hsum⟩ ↦ ⟨(div_nonneg_iff.mp h0).elim (·.1) (fun h ↦ by linarith),
      (div_nonneg_iff.mp h1).elim (·.1) (fun h ↦ by linarith),
      (div_nonneg_iff.mp h2).elim (·.1) (fun h ↦ by linarith), hsum_eq.mp hsum⟩,
    fun ⟨h0, h1, h2, hsum⟩ ↦
      ⟨div_nonneg h0 hap.le, div_nonneg h1 hbp.le, div_nonneg h2 hcp.le, hsum_eq.mpr hsum⟩⟩

/-- Predicate characterizing axial triangles in `ℝ³`. -/
def IsAxialTriangle (T : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ a b c : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ T = axialTriangle a b c

/-- Definitional unfolding of `IsAxialTriangle`. -/
theorem isAxialTriangle_def (T : Set (EuclideanSpace ℝ (Fin 3))) :
    IsAxialTriangle T ↔ ∃ a b c : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ T = axialTriangle a b c := by rfl

/-- Characterization of `IsAxialTriangle`. -/
@[simp, grind =] theorem isAxialTriangle_iff {T : Set (EuclideanSpace ℝ (Fin 3))} :
    IsAxialTriangle T ↔ ∃ a b c : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ T = axialTriangle a b c := by rfl

/-- Any `axialTriangle a b c` with `a ≠ 0`, `b ≠ 0`, `c ≠ 0` satisfies `IsAxialTriangle`. -/
theorem isAxialTriangle_axialTriangle {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    IsAxialTriangle (axialTriangle a b c) := by exact ⟨a, b, c, ha, hb, hc, rfl⟩

/-- Geometric characterization of `IsAxialTriangle`: `T` is the convex hull of three integral
vertices, each lying on a coordinate axis, with each coordinate axis containing a unique vertex. -/
theorem isAxialTriangle_iff_exists_vertices {T : Set (EuclideanSpace ℝ (Fin 3))} :
    IsAxialTriangle T ↔
      ∃ p : Fin 3 → EuclideanSpace ℝ (Fin 3),
        T = convexHull ℝ (Set.range p) ∧ (∀ i, p i ∈ stdIntLattice 3) ∧
        (∀ i, (p i 1 = 0 ∧ p i 2 = 0) ∨ (p i 0 = 0 ∧ p i 2 = 0) ∨ (p i 0 = 0 ∧ p i 1 = 0)) ∧
        (∃! i, p i 1 = 0 ∧ p i 2 = 0) ∧ (∃! i, p i 0 = 0 ∧ p i 2 = 0) ∧
        (∃! i, p i 0 = 0 ∧ p i 1 = 0) := by
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, rfl⟩
    have ha' : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
    have hb' : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
    have hc' : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
    refine ⟨axialTriangleVertices a b c, axialTriangle_def a b c,
      axialTriangleVertices_mem_stdIntLattice a b c,
      fun i ↦ by fin_cases i <;> simp,
      ⟨0, ⟨by simp, by simp⟩,
        fun j h ↦ by fin_cases j; exacts [rfl, absurd h.1 hb', absurd h.2 hc']⟩,
      ⟨1, ⟨by simp, by simp⟩,
        fun j h ↦ by fin_cases j; exacts [absurd h.1 ha', rfl, absurd h.2 hc']⟩,
      ⟨2, ⟨by simp, by simp⟩,
        fun j h ↦ by fin_cases j; exacts [absurd h.1 ha', absurd h.2 hb', rfl]⟩⟩
  · rintro ⟨p, rfl, hp_int, hp_ax, ⟨i₀, hi₀, hi₀u⟩, ⟨i₁, hi₁, hi₁u⟩, ⟨i₂, hi₂, hi₂u⟩⟩
    have hzero : ∀ k : Fin 3, p k = 0 → False := fun k hk ↦ by
      obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ k := by
        fin_cases k <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
      rcases hp_ax j with h | h | h
      · exact hj ((hi₀u j h).trans (hi₀u k ⟨by simp [hk], by simp [hk]⟩).symm)
      · exact hj ((hi₁u j h).trans (hi₁u k ⟨by simp [hk], by simp [hk]⟩).symm)
      · exact hj ((hi₂u j h).trans (hi₂u k ⟨by simp [hk], by simp [hk]⟩).symm)
    have h01 : i₀ ≠ i₁ := fun e ↦
      hzero i₀ (by ext j; fin_cases j <;> simp [hi₀.1, hi₀.2, e ▸ hi₁.1])
    have h02 : i₀ ≠ i₂ := fun e ↦
      hzero i₀ (by ext j; fin_cases j <;> simp [hi₀.1, hi₀.2, e ▸ hi₂.1])
    have h12 : i₁ ≠ i₂ := fun e ↦
      hzero i₁ (by ext j; fin_cases j <;> simp [hi₁.1, hi₁.2, e ▸ hi₂.2])
    simp only [mem_stdIntLattice_iff] at hp_int
    obtain ⟨a, ha_eq⟩ := hp_int i₀ 0; obtain ⟨b, hb_eq⟩ := hp_int i₁ 1
    obtain ⟨c, hc_eq⟩ := hp_int i₂ 2
    have hpi : p i₀ = !₂[(a : ℝ), 0, 0] ∧ p i₁ = !₂[0, (b : ℝ), 0] ∧
        p i₂ = !₂[0, 0, (c : ℝ)] :=
      ⟨by ext j; fin_cases j <;> simp [ha_eq, hi₀.1, hi₀.2],
       by ext j; fin_cases j <;> simp [hb_eq, hi₁.1, hi₁.2],
       by ext j; fin_cases j <;> simp [hc_eq, hi₂.1, hi₂.2]⟩
    refine ⟨a, b, c, fun h ↦ hzero i₀ (by simp [hpi.1, h]),
      fun h ↦ hzero i₁ (by simp [hpi.2.1, h]), fun h ↦ hzero i₂ (by simp [hpi.2.2, h]), ?_⟩
    rw [axialTriangle_def]; congr 1; ext x; simp only [Set.mem_range]; constructor
    · rintro ⟨i, rfl⟩
      have hi : i = i₀ ∨ i = i₁ ∨ i = i₂ := by
        fin_cases i <;> fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
            exact (h01 rfl).elim | exact (h02 rfl).elim | exact (h12 rfl).elim
      rcases hi with rfl | rfl | rfl
      · exact ⟨0, hpi.1.symm⟩
      · exact ⟨1, hpi.2.1.symm⟩
      · exact ⟨2, hpi.2.2.symm⟩
    · rintro ⟨j, rfl⟩; fin_cases j
      · exact ⟨i₀, hpi.1⟩
      · exact ⟨i₁, hpi.2.1⟩
      · exact ⟨i₂, hpi.2.2⟩

/-- The boundary of `axialTriangle a b c`, the union of its three closed edge segments. -/
noncomputable def axialTriangleBoundary (a b c : ℤ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  segment ℝ (axialTriangleVertices a b c 0) (axialTriangleVertices a b c 1) ∪
  segment ℝ (axialTriangleVertices a b c 1) (axialTriangleVertices a b c 2) ∪
  segment ℝ (axialTriangleVertices a b c 2) (axialTriangleVertices a b c 0)

/-- Definitional unfolding of `axialTriangleBoundary`. -/
theorem axialTriangleBoundary_def (a b c : ℤ) :
    axialTriangleBoundary a b c =
      segment ℝ (axialTriangleVertices a b c 0) (axialTriangleVertices a b c 1) ∪
      segment ℝ (axialTriangleVertices a b c 1) (axialTriangleVertices a b c 2) ∪
      segment ℝ (axialTriangleVertices a b c 2) (axialTriangleVertices a b c 0) := by rfl

/-- Membership characterization for `axialTriangleBoundary`. -/
@[simp, grind =] theorem mem_axialTriangleBoundary_iff {a b c : ℤ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ axialTriangleBoundary a b c ↔
      p ∈ segment ℝ !₂[(a : ℝ), 0, 0] !₂[0, (b : ℝ), 0] ∨
      p ∈ segment ℝ !₂[0, (b : ℝ), 0] !₂[0, 0, (c : ℝ)] ∨
      p ∈ segment ℝ !₂[0, 0, (c : ℝ)] !₂[(a : ℝ), 0, 0] := by
  rw [axialTriangleBoundary_def, axialTriangleVertices_zero, axialTriangleVertices_one,
    axialTriangleVertices_two]; simp only [Set.mem_union, or_assoc]

/-- The boundary of an axial triangle lies inside the axial triangle. -/
theorem axialTriangleBoundary_subset_axialTriangle (a b c : ℤ) :
    axialTriangleBoundary a b c ⊆ axialTriangle a b c := by
  rw [axialTriangleBoundary_def, axialTriangle_def]
  exact Set.union_subset (Set.union_subset
    ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ ⟨0, rfl⟩)
      (subset_convexHull ℝ _ ⟨1, rfl⟩))
    ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ ⟨1, rfl⟩)
      (subset_convexHull ℝ _ ⟨2, rfl⟩)))
    ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ ⟨2, rfl⟩)
      (subset_convexHull ℝ _ ⟨0, rfl⟩))

/-- For nonzero `a, b, c`, `p ∈ axialTriangleBoundary a b c` iff `p ∈ axialTriangle a b c` and
at least one coordinate of `p` is `0`. -/
theorem mem_axialTriangleBoundary_iff_coord_zero {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ axialTriangleBoundary a b c ↔
      p ∈ axialTriangle a b c ∧ (p 0 = 0 ∨ p 1 = 0 ∨ p 2 = 0) := by
  have hsub := axialTriangleBoundary_subset_axialTriangle a b c
  rw [mem_axialTriangleBoundary_iff]
  refine ⟨fun hp ↦ ⟨hsub (mem_axialTriangleBoundary_iff.mpr hp), ?_⟩, fun ⟨hp, hp0⟩ ↦ ?_⟩
  · rcases hp with ⟨s, t, _, _, _, rfl⟩ | ⟨s, t, _, _, _, rfl⟩ | ⟨s, t, _, _, _, rfl⟩ <;> simp
  · obtain ⟨h0, h1, h2, hsum⟩ := (mem_axialTriangle_iff_of_ne_zero ha hb hc).mp hp
    have ha' := Int.cast_ne_zero (α := ℝ).mpr ha; have hb' := Int.cast_ne_zero (α := ℝ).mpr hb
    have hc' := Int.cast_ne_zero (α := ℝ).mpr hc
    rcases hp0 with hz | hz | hz
    · exact Or.inr (Or.inl ⟨p 1 / b, p 2 / c, h1, h2, by linarith [show p 0 / a = 0 by simp [hz]],
        by ext i; fin_cases i <;> simp [hz, div_mul_cancel₀ _ hb', div_mul_cancel₀ _ hc']⟩)
    · exact Or.inr (Or.inr ⟨p 2 / c, p 0 / a, h2, h0, by linarith [show p 1 / b = 0 by simp [hz]],
        by ext i; fin_cases i <;> simp [hz, div_mul_cancel₀ _ ha', div_mul_cancel₀ _ hc']⟩)
    · exact Or.inl ⟨p 0 / a, p 1 / b, h0, h1, by linarith [show p 2 / c = 0 by simp [hz]],
        by ext i; fin_cases i <;> simp [hz, div_mul_cancel₀ _ ha', div_mul_cancel₀ _ hb']⟩

/-- The relative interior `axialTriangle a b c \ axialTriangleBoundary a b c`. -/
noncomputable def axialTriangleRelInterior (a b c : ℤ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  axialTriangle a b c \ axialTriangleBoundary a b c

/-- Definitional unfolding of `axialTriangleRelInterior`. -/
theorem axialTriangleRelInterior_def (a b c : ℤ) :
    axialTriangleRelInterior a b c = axialTriangle a b c \ axialTriangleBoundary a b c := by rfl

/-- Membership characterization for `axialTriangleRelInterior`. -/
@[simp, grind =] theorem mem_axialTriangleRelInterior_iff {a b c : ℤ}
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ axialTriangleRelInterior a b c ↔
      (∃ t₀ t₁ t₂ : ℝ, 0 ≤ t₀ ∧ 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ t₀ + t₁ + t₂ = 1 ∧
        p 0 = t₀ * (a : ℝ) ∧ p 1 = t₁ * (b : ℝ) ∧ p 2 = t₂ * (c : ℝ)) ∧
      p ∉ segment ℝ !₂[(a : ℝ), 0, 0] !₂[0, (b : ℝ), 0] ∧
      p ∉ segment ℝ !₂[0, (b : ℝ), 0] !₂[0, 0, (c : ℝ)] ∧
      p ∉ segment ℝ !₂[0, 0, (c : ℝ)] !₂[(a : ℝ), 0, 0] := by
  rw [axialTriangleRelInterior_def, Set.mem_sdiff, mem_axialTriangle_iff,
    mem_axialTriangleBoundary_iff, not_or, not_or]

/-- Membership characterization of `axialTriangleRelInterior` as set difference. -/
theorem mem_axialTriangleRelInterior_iff_sdiff {a b c : ℤ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ axialTriangleRelInterior a b c ↔
      p ∈ axialTriangle a b c ∧ p ∉ axialTriangleBoundary a b c := by
  rw [axialTriangleRelInterior_def, Set.mem_sdiff]

/-- For positive `a, b, c : ℕ`, `p ∈ axialTriangleRelInterior a b c` iff `p ∈ axialTriangle a b c`
and `0 < p 0 ∧ 0 < p 1 ∧ 0 < p 2`. -/
theorem mem_axialTriangleRelInterior_iff_pos {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ axialTriangleRelInterior a b c ↔
      p ∈ axialTriangle a b c ∧ 0 < p 0 ∧ 0 < p 1 ∧ 0 < p 2 := by
  rw [mem_axialTriangleRelInterior_iff_sdiff,
    mem_axialTriangleBoundary_iff_coord_zero (by omega) (by omega) (by omega)]
  refine ⟨fun ⟨hp, hnot⟩ ↦ ?_,
    fun ⟨hp, h0, h1, h2⟩ ↦ ⟨hp, fun ⟨_, hz⟩ ↦ by rcases hz with h | h | h <;> linarith⟩⟩
  have hnn := (mem_axialTriangle_iff_nonneg ha hb hc).mp hp
  exact ⟨hp, lt_of_le_of_ne hnn.1 fun h ↦ hnot ⟨hp, Or.inl h.symm⟩,
    lt_of_le_of_ne hnn.2.1 fun h ↦ hnot ⟨hp, Or.inr (Or.inl h.symm)⟩,
    lt_of_le_of_ne hnn.2.2.1 fun h ↦ hnot ⟨hp, Or.inr (Or.inr h.symm)⟩⟩

/-- For positive `a, b, c : ℕ`, `axialTriangleRelInterior a b c` equals
`{p ∈ axialTriangle a b c | 0 < p 0 ∧ 0 < p 1 ∧ 0 < p 2}`. -/
theorem axialTriangleRelInterior_eq_filter_pos {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    axialTriangleRelInterior a b c = {p ∈ axialTriangle a b c | 0 < p 0 ∧ 0 < p 1 ∧ 0 < p 2} :=
  Set.ext fun _ ↦ mem_axialTriangleRelInterior_iff_pos ha hb hc

/-! ### Section 2: Octant Reflection Isometries and Shifted Plane Embeddings -/

private lemma coord_sign_sq {s : ℤ} (hs : s = 1 ∨ s = -1) : (s : ℝ) * (s : ℝ) = 1 := by
  rcases hs with rfl | rfl <;> norm_num

/-- Coordinatewise sign-reflection linear isometry on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def coordSignIsometry (s : Fin 3 → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ (s i : ℝ) * x i)
    invFun := fun x ↦ WithLp.toLp 2 (fun i ↦ (s i : ℝ) * x i)
    map_add' := fun x y ↦ by ext i; simp [mul_add]
    map_smul' := fun r x ↦ by ext i; simp [mul_left_comm]
    left_inv := fun x ↦ by ext i; dsimp; rw [← mul_assoc, coord_sign_sq (hs i), one_mul]
    right_inv := fun x ↦ by ext i; dsimp; rw [← mul_assoc, coord_sign_sq (hs i), one_mul]
    norm_map' := fun x ↦ by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have habs : |(s i : ℝ)| = 1 := by rcases hs i with h | h <;> simp [h]
      change ‖(s i : ℝ) * x i‖ ^ 2 = ‖x i‖ ^ 2; rw [norm_mul, Real.norm_eq_abs, habs, one_mul] }

/-- Definitional unfolding of `coordSignIsometry`. -/
theorem coordSignIsometry_def (s : Fin 3 → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (x : EuclideanSpace ℝ (Fin 3)) :
    coordSignIsometry s hs x = WithLp.toLp 2 (fun i ↦ (s i : ℝ) * x i) := by rfl

/-- Coordinate evaluation of `coordSignIsometry`. -/
@[simp, grind =] theorem coordSignIsometry_apply (s : Fin 3 → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (coordSignIsometry s hs x) i = (s i : ℝ) * x i := by rfl

/-- `coordSignIsometry` is an involution. -/
@[simp, grind =] theorem coordSignIsometry_symm (s : Fin 3 → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (coordSignIsometry s hs).symm = coordSignIsometry s hs := by rfl

/-- Every `coordSignIsometry` preserves `EuclideanLattice.stdIntLattice 3`. -/
theorem coordSignIsometry_mem_stdIntLattice_iff (s : Fin 3 → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    {x : EuclideanSpace ℝ (Fin 3)} :
    coordSignIsometry s hs x ∈ stdIntLattice 3 ↔ x ∈ stdIntLattice 3 := by
  have hmem : ∀ y : EuclideanSpace ℝ (Fin 3),
      y ∈ stdIntLattice 3 → coordSignIsometry s hs y ∈ stdIntLattice 3 := fun y hy ↦ by
    rw [mem_stdIntLattice_iff] at hy ⊢
    intro i; obtain ⟨z, hz⟩ := hy i; exact ⟨s i * z, by simp [hz]⟩
  exact ⟨fun h ↦ (by ext i; simp only [coordSignIsometry_apply, ← mul_assoc, coord_sign_sq (hs i),
    one_mul] : coordSignIsometry s hs (coordSignIsometry s hs x) = x) ▸ hmem _ h, hmem x⟩

/-- There exists a linear isometry equivalence preserving `EuclideanLattice.stdIntLattice 3` and
mapping `axialTriangle a b c` (with boundary and relative interior) onto
`axialTriangle a.natAbs b.natAbs c.natAbs`. -/
theorem exists_octant_isometry_axialTriangle (a b c : ℤ) :
    ∃ e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ x, e x ∈ stdIntLattice 3 ↔ x ∈ stdIntLattice 3) ∧
      e '' axialTriangle a b c = axialTriangle a.natAbs b.natAbs c.natAbs ∧
      e '' axialTriangleBoundary a b c = axialTriangleBoundary a.natAbs b.natAbs c.natAbs ∧
      e '' axialTriangleRelInterior a b c =
        axialTriangleRelInterior a.natAbs b.natAbs c.natAbs := by
  let s : Fin 3 → ℤ := ![if 0 ≤ a then 1 else -1, if 0 ≤ b then 1 else -1, if 0 ≤ c then 1 else -1]
  have hs : ∀ i, s i = 1 ∨ s i = -1 := fun i ↦ by fin_cases i <;> dsimp [s] <;> split_ifs <;> simp
  let e := coordSignIsometry s hs
  have habs (k : ℤ) : (if 0 ≤ k then (k : ℝ) else -(k : ℝ)) = |(k : ℝ)| := by
    split_ifs with h
    · exact (abs_of_nonneg (by exact_mod_cast h)).symm
    · exact (abs_of_neg (by exact_mod_cast not_le.mp h)).symm
  have hv : ∀ i : Fin 3, e (axialTriangleVertices a b c i) =
      axialTriangleVertices a.natAbs b.natAbs c.natAbs i := fun i ↦ by
    fin_cases i <;> ext j <;> fin_cases j <;> simp [e, s, habs]
  let f : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) := e.toLinearEquiv.toAffineMap
  have htri : e '' axialTriangle a b c = axialTriangle a.natAbs b.natAbs c.natAbs := by
    change ⇑f '' axialTriangle a b c = _
    rw [axialTriangle_def, axialTriangle_def, f.image_convexHull, ← Set.range_comp]
    exact congrArg (convexHull ℝ) (congrArg Set.range (funext hv))
  have hbd : e '' axialTriangleBoundary a b c =
      axialTriangleBoundary a.natAbs b.natAbs c.natAbs := by
    change ⇑f '' axialTriangleBoundary a b c = _
    rw [axialTriangleBoundary_def, axialTriangleBoundary_def, Set.image_union, Set.image_union,
      image_segment ℝ f, image_segment ℝ f, image_segment ℝ f]
    change segment ℝ (e _) (e _) ∪ segment ℝ (e _) (e _) ∪ segment ℝ (e _) (e _) = _
    rw [hv 0, hv 1, hv 2]
  exact ⟨e, fun x ↦ coordSignIsometry_mem_stdIntLattice_iff s hs, htri, hbd, by
    rw [axialTriangleRelInterior_def, axialTriangleRelInterior_def,
      Set.image_sdiff e.injective, htri, hbd]⟩

/-- The affine isometric involution `(x, y, z) ↦ (a - x, y, z)` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def axialShiftIsometry (a : ℤ) :
    EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (coordSignIsometry ![-1, 1, 1] (fun i ↦ by fin_cases i <;> simp)).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.vaddConst ℝ !₂[(a : ℝ), 0, 0])

/-- Definitional unfolding of `axialShiftIsometry`. -/
theorem axialShiftIsometry_def (a : ℤ) :
    axialShiftIsometry a =
      (coordSignIsometry ![-1, 1, 1] (fun i ↦ by fin_cases i <;> simp)).toAffineIsometryEquiv.trans
        (AffineIsometryEquiv.vaddConst ℝ !₂[(a : ℝ), 0, 0]) := by rfl

/-- Coordinate evaluation of `axialShiftIsometry`. -/
@[simp, grind =] theorem axialShiftIsometry_apply (a : ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    axialShiftIsometry a x = !₂[(a : ℝ) - x 0, x 1, x 2] := by
  ext i; fin_cases i <;> simp [axialShiftIsometry_def, sub_eq_add_neg, add_comm]

/-- `axialShiftIsometry a` is an involution. -/
@[simp, grind =] theorem axialShiftIsometry_symm (a : ℤ) :
    (axialShiftIsometry a).symm = axialShiftIsometry a :=
  AffineIsometryEquiv.ext fun x ↦ (AffineIsometryEquiv.symm_apply_eq _).mpr (by
    ext i; fin_cases i <;> simp)

/-- `axialShiftIsometry a` preserves `EuclideanLattice.stdIntLattice 3`. -/
theorem axialShiftIsometry_mem_stdIntLattice_iff (a : ℤ) {x : EuclideanSpace ℝ (Fin 3)} :
    axialShiftIsometry a x ∈ stdIntLattice 3 ↔ x ∈ stdIntLattice 3 := by
  have hmem : ∀ y : EuclideanSpace ℝ (Fin 3),
      y ∈ stdIntLattice 3 → axialShiftIsometry a y ∈ stdIntLattice 3 := fun y hy ↦ by
    rw [mem_stdIntLattice_iff] at hy ⊢
    intro i; fin_cases i
    · obtain ⟨z, hz⟩ := hy 0; exact ⟨a - z, by simp [hz]⟩
    · obtain ⟨z, hz⟩ := hy 1; exact ⟨z, by simp [hz]⟩
    · obtain ⟨z, hz⟩ := hy 2; exact ⟨z, by simp [hz]⟩
  exact ⟨fun h ↦ (by ext i; fin_cases i <;> simp :
    axialShiftIsometry a (axialShiftIsometry a x) = x) ▸ hmem _ h, hmem x⟩

/-- The image of `axialTriangle a b c` under `axialShiftIsometry a` as a `3`-gon in
`ZLattice.planeSubmodule (b * c) (-(a * c)) (-(a * b))`. -/
noncomputable def axialShiftedPolygon (a b c : ℤ) :
    Polygon (ZLattice.planeSubmodule (b * c) (-(a * c)) (-(a * b))) 3 :=
  ⟨![⟨!₂[0, 0, 0], by simp⟩,
    ⟨!₂[(a : ℝ), (b : ℝ), 0], by simp [ZLattice.mem_planeSubmodule_iff]; ring⟩,
    ⟨!₂[(a : ℝ), 0, (c : ℝ)], by simp [ZLattice.mem_planeSubmodule_iff]; ring⟩]⟩

/-- Definitional unfolding of `axialShiftedPolygon`. -/
theorem axialShiftedPolygon_def (a b c : ℤ) :
    axialShiftedPolygon a b c =
      ⟨![⟨!₂[0, 0, 0], by simp⟩,
        ⟨!₂[(a : ℝ), (b : ℝ), 0], by simp [ZLattice.mem_planeSubmodule_iff]; ring⟩,
        ⟨!₂[(a : ℝ), 0, (c : ℝ)], by simp [ZLattice.mem_planeSubmodule_iff]; ring⟩]⟩ := by rfl

/-- Vertex `0` of `axialShiftedPolygon` is `(0, 0, 0)`. -/
@[simp, grind =] theorem axialShiftedPolygon_zero (a b c : ℤ) :
    ((axialShiftedPolygon a b c 0 : ZLattice.planeSubmodule (b * c) (-(a * c)) (-(a * b))) :
      EuclideanSpace ℝ (Fin 3)) = !₂[0, 0, 0] := by rfl

/-- Vertex `1` of `axialShiftedPolygon` is `(a, b, 0)`. -/
@[simp, grind =] theorem axialShiftedPolygon_one (a b c : ℤ) :
    ((axialShiftedPolygon a b c 1 : ZLattice.planeSubmodule (b * c) (-(a * c)) (-(a * b))) :
      EuclideanSpace ℝ (Fin 3)) = !₂[(a : ℝ), (b : ℝ), 0] := by rfl

/-- Vertex `2` of `axialShiftedPolygon` is `(a, 0, c)`. -/
@[simp, grind =] theorem axialShiftedPolygon_two (a b c : ℤ) :
    ((axialShiftedPolygon a b c 2 : ZLattice.planeSubmodule (b * c) (-(a * c)) (-(a * b))) :
      EuclideanSpace ℝ (Fin 3)) = !₂[(a : ℝ), 0, (c : ℝ)] := by rfl

/-- Embedded vertices of `axialShiftedPolygon` equal the images of `axialTriangleVertices` under
`axialShiftIsometry a`. -/
theorem axialShiftedPolygon_vertices_map (a b c : ℤ) (i : Fin 3) :
    ((axialShiftedPolygon a b c i : ZLattice.planeSubmodule (b * c) (-(a * c)) (-(a * b))) :
      EuclideanSpace ℝ (Fin 3)) = axialShiftIsometry a (axialTriangleVertices a b c i) := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp

/-- For nonzero `b, c`, `axialShiftedPolygon a b c` is strictly positively convex for a
suitable orientation of `ZLattice.planeSubmodule (b * c) (-(a * c)) (-(a * b))`. -/
theorem axialShiftedPolygon_isStrictlyPosConvex {a b c : ℤ} (hb : b ≠ 0) (hc : c ≠ 0) :
    let V := ZLattice.planeSubmodule (b * c) (-(a * c)) (-(a * b))
    have : Fact (Module.finrank ℝ V = 2) :=
      ZLattice.fact_finrank_planeSubmodule (Or.inl (mul_ne_zero hb hc))
    ∃ o : Orientation ℝ V (Fin 2), (axialShiftedPolygon a b c).IsStrictlyPosConvex o := by
  intro V hfact
  have haff : AffineIndependent ℝ (axialShiftedPolygon a b c).vertices := by
    let g : V →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (axialShiftIsometry a).symm.toAffineMap.comp V.subtype.toAffineMap
    have hcomp : g ∘ (axialShiftedPolygon a b c).vertices = axialTriangleVertices a b c := by
      ext i j; exact congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p j) (by
        change (axialShiftIsometry a).symm ((axialShiftedPolygon a b c i : V) : _) = _
        rw [axialShiftedPolygon_vertices_map, (axialShiftIsometry a).symm_apply_apply])
    exact AffineIndependent.of_comp g (hcomp ▸ affineIndependent_axialTriangleVertices hb hc)
  let t : Affine.Triangle ℝ V := ⟨(axialShiftedPolygon a b c).vertices, haff⟩
  let o₀ : Orientation ℝ V (Fin 2) :=
    ((Module.finBasis ℝ V).reindex (Fintype.equivOfCardEq (by simp [hfact.out]))).orientation
  have hne : o₀.areaForm (t.points 1 -ᵥ t.points 0) (t.points 2 -ᵥ t.points 0) ≠ 0 :=
    (o₀.areaForm_ne_zero_iff_affineIndependent _ _ _).mpr haff
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine ⟨-o₀, (t.toPolygon_isStrictlyPosConvex_iff (-o₀)).mpr ?_⟩
    rw [Polygon.signedArea_three, o₀.areaForm_neg_orientation]
    change 0 < 2⁻¹ * -((o₀.areaForm (t.points 1 -ᵥ t.points 0)) (t.points 2 -ᵥ t.points 0))
    linarith
  · exact ⟨o₀, (t.toPolygon_isStrictlyPosConvex_iff o₀).mpr
      (by rw [Polygon.signedArea_three]; exact mul_pos (by positivity) hpos)⟩

/-- Embedded convex hull of `axialShiftedPolygon` equals the shifted axial triangle. -/
theorem axialShiftedPolygon_hull_eq (a b c : ℤ) :
    Subtype.val '' (axialShiftedPolygon a b c).hull ℝ =
      axialShiftIsometry a '' axialTriangle a b c := by
  let V := ZLattice.planeSubmodule (b * c) (-(a * c)) (-(a * b))
  change ⇑V.subtype.toAffineMap '' (axialShiftedPolygon a b c).hull ℝ =
    ⇑(axialShiftIsometry a).toAffineMap '' axialTriangle a b c
  rw [Polygon.hull_def, Polygon.vertexSet_def, V.subtype.toAffineMap.image_convexHull,
    axialTriangle_def, (axialShiftIsometry a).toAffineMap.image_convexHull,
    ← Set.range_comp, ← Set.range_comp]
  congr 1; exact congrArg Set.range (funext (axialShiftedPolygon_vertices_map a b c))

/-- Embedded `frontier` of `(axialShiftedPolygon a b c).hull ℝ` equals the shifted boundary. -/
theorem axialShiftedPolygon_frontier_hull_eq {a b c : ℤ} (hb : b ≠ 0) (hc : c ≠ 0) :
    let V := ZLattice.planeSubmodule (b * c) (-(a * c)) (-(a * b))
    have : Fact (Module.finrank ℝ V = 2) :=
      ZLattice.fact_finrank_planeSubmodule (Or.inl (mul_ne_zero hb hc))
    ∀ {o : Orientation ℝ V (Fin 2)}, (axialShiftedPolygon a b c).IsStrictlyPosConvex o →
      Subtype.val '' frontier ((axialShiftedPolygon a b c).hull ℝ) =
        axialShiftIsometry a '' axialTriangleBoundary a b c := by
  intro V hfact o hconv
  rw [hconv.frontier_hull_eq_boundary]
  simp only [Polygon.boundary, Set.image_iUnion, Polygon.edgeSet, affineSegment_eq_segment]
  have hedge : ∀ i : Fin 3, Subtype.val '' segment ℝ (axialShiftedPolygon a b c i)
        (axialShiftedPolygon a b c (finRotate 3 i)) =
      axialShiftIsometry a '' segment ℝ (axialTriangleVertices a b c i)
        (axialTriangleVertices a b c (finRotate 3 i)) := fun i ↦ by
    change ⇑V.subtype.toAffineMap '' _ = ⇑(axialShiftIsometry a).toAffineMap '' _
    rw [image_segment ℝ V.subtype.toAffineMap, image_segment ℝ (axialShiftIsometry a).toAffineMap]
    change segment ℝ ((axialShiftedPolygon a b c i : V) : EuclideanSpace ℝ (Fin 3))
        ((axialShiftedPolygon a b c (finRotate 3 i) : V) : EuclideanSpace ℝ (Fin 3)) = _
    rw [axialShiftedPolygon_vertices_map, axialShiftedPolygon_vertices_map]; rfl
  have hbd_union : (⋃ i : Fin 3, Subtype.val '' segment ℝ (axialShiftedPolygon a b c i)
      (axialShiftedPolygon a b c (finRotate 3 i))) =
      Subtype.val '' segment ℝ (axialShiftedPolygon a b c 0)
        (axialShiftedPolygon a b c (finRotate 3 0)) ∪
      Subtype.val '' segment ℝ (axialShiftedPolygon a b c 1)
        (axialShiftedPolygon a b c (finRotate 3 1)) ∪
      Subtype.val '' segment ℝ (axialShiftedPolygon a b c 2)
        (axialShiftedPolygon a b c (finRotate 3 2)) := by
    ext x; simp only [Set.mem_iUnion, Set.mem_union]
    refine ⟨fun ⟨i, hx⟩ ↦ ?_,
      fun h ↦ by rcases h with (hx | hx) | hx; exacts [⟨0, hx⟩, ⟨1, hx⟩, ⟨2, hx⟩]⟩
    fin_cases i <;> [exact .inl (.inl hx); exact .inl (.inr hx); exact .inr hx]
  rw [hbd_union, hedge 0, hedge 1, hedge 2, ← Set.image_union, ← Set.image_union,
    axialTriangleBoundary_def]; rfl

/-- Embedded `interior` of `(axialShiftedPolygon a b c).hull ℝ` equals the shifted relative
interior. -/
theorem axialShiftedPolygon_interior_hull_eq {a b c : ℤ} (hb : b ≠ 0) (hc : c ≠ 0) :
    let V := ZLattice.planeSubmodule (b * c) (-(a * c)) (-(a * b))
    have : Fact (Module.finrank ℝ V = 2) :=
      ZLattice.fact_finrank_planeSubmodule (Or.inl (mul_ne_zero hb hc))
    ∀ {o : Orientation ℝ V (Fin 2)}, (axialShiftedPolygon a b c).IsStrictlyPosConvex o →
      Subtype.val '' interior ((axialShiftedPolygon a b c).hull ℝ) =
        axialShiftIsometry a '' axialTriangleRelInterior a b c := by
  intro V hfact o hconv
  have hclosed := (axialShiftedPolygon a b c).isCompact_hull.isClosed
  have hinj : Function.Injective (Subtype.val : V → EuclideanSpace ℝ (Fin 3)) := V.injective_subtype
  rw [show interior ((axialShiftedPolygon a b c).hull ℝ) = (axialShiftedPolygon a b c).hull ℝ
      \ frontier ((axialShiftedPolygon a b c).hull ℝ) by
      rw [hclosed.frontier_eq, sdiff_sdiff_eq_self interior_subset],
    Set.image_sdiff hinj, axialShiftedPolygon_hull_eq a b c,
    axialShiftedPolygon_frontier_hull_eq hb hc hconv,
    axialTriangleRelInterior_def, Set.image_sdiff (axialShiftIsometry a).injective]

/-! ### Section 3: Denumerant Bridge Equations -/

private lemma natTuple_image_axial_eq (P : (Fin 3 → ℕ) → Prop)
    (Q : EuclideanSpace ℝ (Fin 3) → Prop)
    (hPQ : ∀ x : Fin 3 → ℕ, (P x ↔ Q !₂[(x 0 : ℝ), (x 1 : ℝ), (x 2 : ℝ)]))
    (hQ : ∀ p : EuclideanSpace ℝ (Fin 3), Q p → 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2) :
    ((stdIntLattice 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩ {p | Q p}).ncard =
      {x : Fin 3 → ℕ | P x}.ncard := by
  let f : (Fin 3 → ℕ) → EuclideanSpace ℝ (Fin 3) := fun x ↦ !₂[(x 0 : ℝ), (x 1 : ℝ), (x 2 : ℝ)]
  have hf_inj : Function.Injective f := fun x y hxy ↦ funext fun i ↦ by
    have hi := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p i) hxy
    fin_cases i <;> exact Nat.cast_injective hi
  have himg : f '' {x : Fin 3 → ℕ | P x} = (stdIntLattice 3 : Set _) ∩ {p | Q p} := by
    ext p; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(mem_stdIntLattice_iff).mpr fun i ↦ ?_, (hPQ x).mp hx⟩
      fin_cases i
      · exact ⟨(x 0 : ℤ), by simp [f]⟩
      · exact ⟨(x 1 : ℤ), by simp [f]⟩
      · exact ⟨(x 2 : ℤ), by simp [f]⟩
    · rintro ⟨hp_int, hpQ⟩; obtain ⟨h0, h1, h2⟩ := hQ p hpQ
      rw [mem_stdIntLattice_iff] at hp_int
      obtain ⟨z0, hz0⟩ := hp_int 0; obtain ⟨z1, hz1⟩ := hp_int 1; obtain ⟨z2, hz2⟩ := hp_int 2
      have hne : ∀ (z : ℤ) (r : ℝ), 0 ≤ r → r = (z : ℝ) → (z.toNat : ℝ) = r := fun z r hr h ↦ by
        rw [h]; exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast (h ▸ hr : (0 : ℝ) ≤ z))
      let x : Fin 3 → ℕ := ![z0.toNat, z1.toNat, z2.toNat]
      have hfx : f x = p := by
        ext i; fin_cases i <;>
          simp [f, x, hne z0 (p 0) h0 hz0, hne z1 (p 1) h1 hz1, hne z2 (p 2) h2 hz2]
      exact ⟨x, (hPQ x).mpr (by simpa [f, hfx] using hpQ), hfx⟩
  rw [← himg, Set.ncard_image_of_injective _ hf_inj]

/-- Bridge identity: for `0 < a, b, c : ℕ`, the number of integral points on
`axialTriangle a b c` equals `Nat.denumerant ![b * c, a * c, a * b] (a * b * c)`. -/
theorem ncard_axialTriangle_inter_stdIntLattice_eq_denumerant {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ((stdIntLattice 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩ axialTriangle a b c).ncard =
      Nat.denumerant ![b * c, a * c, a * b] (a * b * c) := by
  have hcast : ((a * b * c : ℕ) : ℤ) = (a : ℤ) * b * c := by push_cast; rfl
  rw [← hcast, Nat.denumerant_fin_three_eq_ncard]
  refine natTuple_image_axial_eq
    (fun x ↦ (b * c) * x 0 + (a * c) * x 1 + (a * b) * x 2 = a * b * c)
    (fun p ↦ p ∈ axialTriangle a b c) (fun x ↦ ?_) (fun p hp ↦ ?_)
  · rw [mem_axialTriangle_iff_nonneg ha hb hc]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Nat.cast_nonneg, true_and]
    exact ⟨fun hx ↦ by
        have h1 := congrArg (Nat.cast (R := ℝ)) hx; simp only [Nat.cast_add] at h1
        rw [Nat.cast_mul (b * c), Nat.cast_mul (a * c), Nat.cast_mul (a * b)] at h1; exact h1,
      fun hx ↦ Nat.cast_injective (R := ℝ) (by push_cast at hx ⊢; exact hx)⟩
  · obtain ⟨h0, h1, h2, _⟩ := (mem_axialTriangle_iff_nonneg ha hb hc).mp hp; exact ⟨h0, h1, h2⟩

/-- Relative-interior bridge identity: for `0 < a, b, c : ℕ`, the number of integral points in
`axialTriangleRelInterior a b c` equals
`Nat.denumerant ![b * c, a * c, a * b] ((a * b * c : ℤ) - b * c - a * c - a * b)`. -/
theorem ncard_axialTriangleRelInterior_inter_stdIntLattice_eq_denumerant {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ((stdIntLattice 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩ axialTriangleRelInterior a b c).ncard =
      Nat.denumerant ![b * c, a * c, a * b] ((a * b * c : ℤ) - b * c - a * c - a * b) := by
  have hcast : ((a * b * c : ℕ) : ℤ) - ↑(b * c) - ↑(a * c) - ↑(a * b) =
      (a : ℤ) * b * c - b * c - a * c - a * b := by push_cast; rfl
  rw [← hcast, ← Nat.denumerant_pos_fin_three_eq]
  refine natTuple_image_axial_eq
    (fun x ↦ (∀ i, 1 ≤ x i) ∧ (b * c) * x 0 + (a * c) * x 1 + (a * b) * x 2 = a * b * c)
    (fun p ↦ p ∈ axialTriangleRelInterior a b c) (fun x ↦ ?_) (fun p hp ↦ ?_)
  · rw [mem_axialTriangleRelInterior_iff_pos ha hb hc, mem_axialTriangle_iff_nonneg ha hb hc]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_nonneg,
      true_and, Nat.cast_pos]
    exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨by
        have h1 := congrArg (Nat.cast (R := ℝ)) hx2; simp only [Nat.cast_add] at h1
        rw [Nat.cast_mul (b * c), Nat.cast_mul (a * c), Nat.cast_mul (a * b)] at h1; exact h1,
        hx1 0, hx1 1, hx1 2⟩,
      fun ⟨hx2, h0, h1, h2⟩ ↦ ⟨fun i ↦ by fin_cases i <;> assumption,
        Nat.cast_injective (R := ℝ) (by push_cast at hx2 ⊢; exact hx2)⟩⟩
  · obtain ⟨_, h0, h1, h2⟩ := (mem_axialTriangleRelInterior_iff_pos ha hb hc).mp hp
    exact ⟨h0.le, h1.le, h2.le⟩

end Papers.arxiv_2610_20899

end
