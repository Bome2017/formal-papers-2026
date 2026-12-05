module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Sakunkoo, Annabella Sakunkoo, Dana
   Paquin, "Collinear Interior Lattice Points in Triangles Satisfying $B(T)\in\{4,5\}$",
   arXiv:2608.00889, https://arxiv.org/abs/2608.00889. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.LatticeTriangle

/-!
# Foundations, Pick's Theorem, and Canonical Form for $B(T) = 4$ Lattice Triangles

Foundational definitions, Pick's theorem for affine lattice triangles, small-case classifications,
canonical unimodular reductions, open-segment lattice-point counts, and boundary validity criteria
for the classification of $B4$- and $B5$-collinear integers:

1. **Core predicates and canonical triangles**: `Papers.arxiv_2608_00889.IsLatticeTriangle`,
   `Papers.arxiv_2608_00889.boundaryLatticeCount`, `Papers.arxiv_2608_00889.interiorLatticeCount`,
   `Papers.arxiv_2608_00889.AreInteriorLatticePointsCollinear`,
   `Papers.arxiv_2608_00889.IsBnCollinear`, `Papers.arxiv_2608_00889.canonicalLatticeTriangle`,
   and `Papers.arxiv_2608_00889.IsValidB4`.
2. **Pick's theorem and small interior counts**:
   `Papers.arxiv_2608_00889.pick_theorem_latticeTriangle` for arbitrarily oriented affine lattice
   triangles, existence of triangles with $4$ boundary and $k$ interior lattice points
   (`Papers.arxiv_2608_00889.exists_b4_triangle_with_interior`), collinearity for $k \in \{1, 2\}$
   (`Papers.arxiv_2608_00889.isBnCollinear_four_one`,
   `Papers.arxiv_2608_00889.isBnCollinear_four_two`), and the non-collinear witnesses at
   $(0, 0), (1, 0), (3, 8)$ and $(0, 0), (1, 0), (3, 10)$ showing $3, 4$ are not $B4$-collinear
   (`Papers.arxiv_2608_00889.not_isBnCollinear_four_three`,
   `Papers.arxiv_2608_00889.not_isBnCollinear_four_four`).
3. **Canonical reduction and valid parameters**: canonical reduction for $B \le 5$ and $B = 4$
   (`Papers.arxiv_2608_00889.exists_canonical_of_boundaryLatticeCount_le_five`,
   `Papers.arxiv_2608_00889.exists_canonical_of_boundaryLatticeCount_eq_four`), the literal
   counterexample and corrected canonical characterization of $B4$-collinearity
   (`Papers.arxiv_2608_00889.canonical_theorem_literal_counterexample`,
   `Papers.arxiv_2608_00889.isBnCollinear_four_iff_forall_canonical`,
   `Papers.arxiv_2608_00889.isBnCollinear_four_iff_forall_isValidB4`), the open-segment count
   `Papers.arxiv_2608_00889.ncard_latticePoints_openSegment_eq_gcd_sub_one`, and the equivalence
   `Papers.arxiv_2608_00889.isValidB4_iff_boundaryLatticeCount_eq_four`.

## Main declarations

* `Papers.arxiv_2608_00889.IsLatticeTriangle`, `Papers.arxiv_2608_00889.boundaryLatticeCount`,
  `Papers.arxiv_2608_00889.interiorLatticeCount`,
  `Papers.arxiv_2608_00889.AreInteriorLatticePointsCollinear`,
  `Papers.arxiv_2608_00889.IsBnCollinear`, `Papers.arxiv_2608_00889.canonicalLatticeTriangle`,
  `Papers.arxiv_2608_00889.boundaryLatticeCount_canonicalLatticeTriangle`,
  `Papers.arxiv_2608_00889.mem_interior_canonicalLatticeTriangle_iff`,
  `Papers.arxiv_2608_00889.pick_canonicalLatticeTriangle`, `Papers.arxiv_2608_00889.IsValidB4`.
* `Papers.arxiv_2608_00889.pick_theorem_latticeTriangle`,
  `Papers.arxiv_2608_00889.exists_b4_triangle_with_interior`,
  `Papers.arxiv_2608_00889.areInteriorLatticePointsCollinear_of_interiorLatticeCount_le_two`,
  `Papers.arxiv_2608_00889.isBnCollinear_four_one`,
  `Papers.arxiv_2608_00889.isBnCollinear_four_two`,
  `Papers.arxiv_2608_00889.not_areInteriorLatticePointsCollinear_of_intDet2_ne_zero`,
  `Papers.arxiv_2608_00889.not_areInteriorLatticePointsCollinear_witness_three`,
  `Papers.arxiv_2608_00889.not_isBnCollinear_four_three`,
  `Papers.arxiv_2608_00889.not_areInteriorLatticePointsCollinear_witness_four`,
  `Papers.arxiv_2608_00889.not_isBnCollinear_four_four`.
* `Papers.arxiv_2608_00889.exists_canonical_of_boundaryLatticeCount_le_five`,
  `Papers.arxiv_2608_00889.exists_canonical_of_boundaryLatticeCount_eq_four`,
  `Papers.arxiv_2608_00889.canonical_theorem_literal_counterexample`,
  `Papers.arxiv_2608_00889.isBnCollinear_four_iff_forall_canonical`,
  `Papers.arxiv_2608_00889.canonical_b4_height_eq`,
  `Papers.arxiv_2608_00889.isBnCollinear_four_iff_forall_isValidB4`,
  `Papers.arxiv_2608_00889.ncard_latticePoints_openSegment_eq_gcd_sub_one`,
  `Papers.arxiv_2608_00889.isValidB4_iff_boundaryLatticeCount_eq_four`,
  `Papers.arxiv_2608_00889.interiorLatticeCount_canonical_b4_of_isValidB4`.

## Source correspondence

* `main.tex` (Sections 1–2):
  - Section 1 (definitions and Pick's theorem): `Papers.arxiv_2608_00889.IsLatticeTriangle`,
    `Papers.arxiv_2608_00889.boundaryLatticeCount`,
    `Papers.arxiv_2608_00889.interiorLatticeCount`,
    `Papers.arxiv_2608_00889.AreInteriorLatticePointsCollinear`,
    `Papers.arxiv_2608_00889.IsBnCollinear`,
    `Papers.arxiv_2608_00889.pick_theorem_latticeTriangle`,
    `Papers.arxiv_2608_00889.exists_b4_triangle_with_interior`,
    `Papers.arxiv_2608_00889.areInteriorLatticePointsCollinear_of_interiorLatticeCount_le_two`,
    `Papers.arxiv_2608_00889.isBnCollinear_four_one`,
    `Papers.arxiv_2608_00889.isBnCollinear_four_two`.
  - Figure 1 (non-collinear witnesses for `k = 3, 4`):
    `Papers.arxiv_2608_00889.not_areInteriorLatticePointsCollinear_witness_three`,
    `Papers.arxiv_2608_00889.not_isBnCollinear_four_three`,
    `Papers.arxiv_2608_00889.not_areInteriorLatticePointsCollinear_witness_four`,
    `Papers.arxiv_2608_00889.not_isBnCollinear_four_four`.
  - Section 2 (Lemma 3, canonical form): `Papers.arxiv_2608_00889.canonicalLatticeTriangle`,
    `Papers.arxiv_2608_00889.exists_canonical_of_boundaryLatticeCount_le_five`,
    `Papers.arxiv_2608_00889.exists_canonical_of_boundaryLatticeCount_eq_four`.
  - Section 2, Theorem 4: `Papers.arxiv_2608_00889.canonical_theorem_literal_counterexample`,
    `Papers.arxiv_2608_00889.isBnCollinear_four_iff_forall_canonical`,
    `Papers.arxiv_2608_00889.canonical_b4_height_eq`,
    `Papers.arxiv_2608_00889.isBnCollinear_four_iff_forall_isValidB4`.
  - Section 2, Theorem 5: `Papers.arxiv_2608_00889.ncard_latticePoints_openSegment_eq_gcd_sub_one`.
  - Section 2, Theorem 6 (valid parameter definition and boundary equivalence):
    `Papers.arxiv_2608_00889.IsValidB4`,
    `Papers.arxiv_2608_00889.isValidB4_iff_boundaryLatticeCount_eq_four`,
    `Papers.arxiv_2608_00889.interiorLatticeCount_canonical_b4_of_isValidB4`.
-/

@[expose] public section

open Set EuclideanGeometry AlgebraicGeometry MeasureTheory Polygon
open scoped EuclideanGeometry

namespace Papers.arxiv_2608_00889

/-! ### Section 1: Core Definitions, Canonical Triangles, and Validity -/

section Definitions

/-- A triangle `T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))` is a **lattice triangle** if
all three of its vertices belong to the integer lattice `AlgebraicGeometry.intToEuclidean 2`. -/
def IsLatticeTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  T.toPolygon.IsLatticePolygon

/-- Definitional unfolding of `Papers.arxiv_2608_00889.IsLatticeTriangle`. -/
theorem isLatticeTriangle_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsLatticeTriangle T = T.toPolygon.IsLatticePolygon := rfl

/-- Characterization of `Papers.arxiv_2608_00889.IsLatticeTriangle` via
`Polygon.IsLatticePolygon`. -/
@[simp, grind =]
theorem isLatticeTriangle_iff {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} :
    IsLatticeTriangle T ↔ T.toPolygon.IsLatticePolygon := Iff.rfl

/-- Every `Polygon.mkLatticeTriangle a b c hdet` is a lattice triangle. -/
theorem isLatticeTriangle_mkLatticeTriangle (a b c : Fin 2 → ℤ)
    (hdet : intDet2 (b - a) (c - a) ≠ 0) :
    IsLatticeTriangle (mkLatticeTriangle a b c hdet) :=
  mkLatticeTriangle_isLatticePolygon a b c hdet

/-- The number `B(T)` of integer lattice points on the boundary `frontier T.closedInterior` of a
planar triangle `T`. -/
noncomputable def boundaryLatticeCount
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  (latticePoints (frontier T.closedInterior)).ncard

/-- Definitional unfolding of `Papers.arxiv_2608_00889.boundaryLatticeCount`. -/
theorem boundaryLatticeCount_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    boundaryLatticeCount T = (latticePoints (frontier T.closedInterior)).ncard := rfl

@[simp, grind =]
theorem boundaryLatticeCount_mkLatticeTriangle (a b c : Fin 2 → ℤ)
    (hdet : intDet2 (b - a) (c - a) ≠ 0) :
    boundaryLatticeCount (mkLatticeTriangle a b c hdet) =
      (latticePoints (frontier (latticeTriangle a b c))).ncard := by
  rw [boundaryLatticeCount_def, mkLatticeTriangle_closedInterior]

/-- The number `I(T)` of integer lattice points in the strict interior
`interior T.closedInterior` of a planar triangle `T`. -/
noncomputable def interiorLatticeCount
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  (latticePoints (interior T.closedInterior)).ncard

/-- Definitional unfolding of `Papers.arxiv_2608_00889.interiorLatticeCount`. -/
theorem interiorLatticeCount_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    interiorLatticeCount T = (latticePoints (interior T.closedInterior)).ncard := rfl

@[simp, grind =]
theorem interiorLatticeCount_mkLatticeTriangle (a b c : Fin 2 → ℤ)
    (hdet : intDet2 (b - a) (c - a) ≠ 0) :
    interiorLatticeCount (mkLatticeTriangle a b c hdet) =
      (latticePoints (interior (latticeTriangle a b c))).ncard := by
  rw [interiorLatticeCount_def, mkLatticeTriangle_closedInterior]

/-- Predicate asserting that all interior lattice points of a planar triangle `T` are collinear in
`EuclideanSpace ℝ (Fin 2)`. -/
def AreInteriorLatticePointsCollinear
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  Collinear ℝ (AlgebraicGeometry.intToEuclidean 2 '' latticePoints (interior T.closedInterior))

/-- Definitional unfolding of `Papers.arxiv_2608_00889.AreInteriorLatticePointsCollinear`. -/
theorem areInteriorLatticePointsCollinear_def
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    AreInteriorLatticePointsCollinear T =
      Collinear ℝ
        (AlgebraicGeometry.intToEuclidean 2 '' latticePoints (interior T.closedInterior)) := rfl

/-- Characterization of `Papers.arxiv_2608_00889.AreInteriorLatticePointsCollinear`. -/
@[grind =]
theorem areInteriorLatticePointsCollinear_iff
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} :
    AreInteriorLatticePointsCollinear T ↔
      Collinear ℝ
        (AlgebraicGeometry.intToEuclidean 2 '' latticePoints (interior T.closedInterior)) := Iff.rfl

@[simp, grind =]
theorem areInteriorLatticePointsCollinear_mkLatticeTriangle (a b c : Fin 2 → ℤ)
    (hdet : intDet2 (b - a) (c - a) ≠ 0) :
    AreInteriorLatticePointsCollinear (mkLatticeTriangle a b c hdet) ↔
      Collinear ℝ (AlgebraicGeometry.intToEuclidean 2 ''
        latticePoints (interior (latticeTriangle a b c))) := by
  rw [areInteriorLatticePointsCollinear_def, mkLatticeTriangle_closedInterior]

/-- A positive integer `k` is **`Bn`-collinear** (`IsBnCollinear n k`) if at least one lattice
triangle with `n` boundary lattice points and `k` interior lattice points exists, and every such
lattice triangle has collinear interior lattice points. -/
def IsBnCollinear (n k : ℕ) : Prop :=
  0 < k ∧
    (∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      IsLatticeTriangle T ∧ boundaryLatticeCount T = n ∧ interiorLatticeCount T = k) ∧
    (∀ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      IsLatticeTriangle T → boundaryLatticeCount T = n → interiorLatticeCount T = k →
        AreInteriorLatticePointsCollinear T)

/-- Definitional unfolding of `Papers.arxiv_2608_00889.IsBnCollinear`. -/
theorem isBnCollinear_def (n k : ℕ) :
    IsBnCollinear n k =
      (0 < k ∧
        (∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
          IsLatticeTriangle T ∧ boundaryLatticeCount T = n ∧ interiorLatticeCount T = k) ∧
        (∀ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
          IsLatticeTriangle T → boundaryLatticeCount T = n → interiorLatticeCount T = k →
            AreInteriorLatticePointsCollinear T)) := rfl

/-- Characterization of `Papers.arxiv_2608_00889.IsBnCollinear`. -/
@[grind =]
theorem isBnCollinear_iff {n k : ℕ} :
    IsBnCollinear n k ↔
      0 < k ∧
        (∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
          IsLatticeTriangle T ∧ boundaryLatticeCount T = n ∧ interiorLatticeCount T = k) ∧
        (∀ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
          IsLatticeTriangle T → boundaryLatticeCount T = n → interiorLatticeCount T = k →
            AreInteriorLatticePointsCollinear T) := Iff.rfl

private lemma intDet2_canonical (a b : ℤ) :
    intDet2 ((![1, 0] : Fin 2 → ℤ) - ![0, 0]) (![a, b] - ![0, 0]) = b := by
  simp [intDet2_def]

/-- The **canonical lattice triangle** `(0, 0)`, `(1, 0)`, `(a, b)` for `0 < b`. -/
noncomputable def canonicalLatticeTriangle (a b : ℤ) (hb : 0 < b) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  mkLatticeTriangle ![0, 0] ![1, 0] ![a, b] (by simp [intDet2_def]; omega)

/-- Definitional unfolding of `Papers.arxiv_2608_00889.canonicalLatticeTriangle`. -/
theorem canonicalLatticeTriangle_def (a b : ℤ) (hb : 0 < b) :
    canonicalLatticeTriangle a b hb =
      mkLatticeTriangle ![0, 0] ![1, 0] ![a, b] (by simp [intDet2_def]; omega) := rfl

/-- Every `Papers.arxiv_2608_00889.canonicalLatticeTriangle a b hb` is a lattice triangle. -/
theorem isLatticeTriangle_canonicalLatticeTriangle (a b : ℤ) (hb : 0 < b) :
    IsLatticeTriangle (canonicalLatticeTriangle a b hb) :=
  isLatticeTriangle_mkLatticeTriangle _ _ _ _

/-- The closed interior of `Papers.arxiv_2608_00889.canonicalLatticeTriangle a b hb` equals
`latticeTriangle ![0, 0] ![1, 0] ![a, b]`. -/
@[simp, grind =]
theorem closedInterior_canonicalLatticeTriangle (a b : ℤ) (hb : 0 < b) :
    (canonicalLatticeTriangle a b hb).closedInterior = latticeTriangle ![0, 0] ![1, 0] ![a, b] := by
  rw [canonicalLatticeTriangle_def, mkLatticeTriangle_closedInterior]

/-- Boundary lattice-point count of `Papers.arxiv_2608_00889.canonicalLatticeTriangle a b hb`. -/
theorem boundaryLatticeCount_canonicalLatticeTriangle (a b : ℤ) (hb : 0 < b) :
    boundaryLatticeCount (canonicalLatticeTriangle a b hb) =
      1 + Int.gcd a b + Int.gcd (a - 1) b := by
  have hdet : intDet2 ((![1, 0] : Fin 2 → ℤ) - ![0, 0]) (![a, b] - ![0, 0]) ≠ 0 := by
    rw [intDet2_canonical]; exact hb.ne'
  rw [canonicalLatticeTriangle_def, boundaryLatticeCount_mkLatticeTriangle,
    ncard_latticePoints_frontier_latticeTriangle_eq_gcd hdet]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, zero_sub,
    Int.neg_gcd, Int.gcd_neg]
  have h1 : Int.gcd (1 : ℤ) 0 = 1 := by decide
  rw [h1]
  omega

/-- Coordinate membership criterion for integer points in the strict interior of
`Papers.arxiv_2608_00889.canonicalLatticeTriangle a b hb`. -/
theorem mem_interior_canonicalLatticeTriangle_iff (a b : ℤ) (hb : 0 < b) (x y : ℤ) :
    ![x, y] ∈ latticePoints (interior (canonicalLatticeTriangle a b hb).closedInterior) ↔
      0 < y ∧ a * y < b * x ∧ b * x < b + (a - 1) * y := by
  have hdet : intDet2 ((![1, 0] : Fin 2 → ℤ) - ![0, 0]) (![a, b] - ![0, 0]) ≠ 0 := by
    rw [intDet2_canonical]; exact hb.ne'
  have hb_r : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [closedInterior_canonicalLatticeTriangle, mem_latticePoints,
    mem_interior_latticeTriangle_iff hdet]
  refine ⟨fun ⟨α, β, hα, hβ, hαβ, hxy⟩ ↦ ?_, fun ⟨hy, h1, h2⟩ ↦ ?_⟩
  · have hx_r : (x : ℝ) = α + β * (a : ℝ) := by
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hxy
      simpa using h0
    have hy_r : (y : ℝ) = β * (b : ℝ) := by
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hxy
      simpa using h1
    refine ⟨?_, ?_, ?_⟩
    · exact_mod_cast (show (0 : ℝ) < (y : ℝ) by rw [hy_r]; exact mul_pos hβ hb_r)
    · exact_mod_cast (show ((a * y : ℤ) : ℝ) < ((b * x : ℤ) : ℝ) by
        push_cast; rw [hx_r, hy_r]; nlinarith)
    · exact_mod_cast (show ((b * x : ℤ) : ℝ) < ((b + (a - 1) * y : ℤ) : ℝ) by
        push_cast; rw [hx_r, hy_r]; nlinarith)
  · refine ⟨((b * x - a * y : ℤ) : ℝ) / (b : ℝ), (y : ℝ) / (b : ℝ),
      div_pos (by exact_mod_cast (show 0 < b * x - a * y by omega)) hb_r,
      div_pos (Int.cast_pos.mpr hy) hb_r, ?_, ?_⟩
    · rw [← add_div, div_lt_one hb_r]
      exact_mod_cast (show b * x - a * y + y < b by linarith)
    · ext i; fin_cases i
      · simp only [Fin.zero_eta, intToEuclidean_apply, Matrix.cons_val_zero, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Int.cast_zero, sub_zero, zero_add,
          Int.cast_sub, Int.cast_mul]
        field_simp [hb_r.ne']
        ring
      · simp only [Fin.mk_one, intToEuclidean_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Int.cast_zero, sub_zero,
          mul_zero, zero_add]
        field_simp [hb_r.ne']

/-- Coordinate-vector form of `Papers.arxiv_2608_00889.mem_interior_canonicalLatticeTriangle_iff`
for arbitrary `z : Fin 2 → ℤ`. -/
theorem mem_interior_canonicalLatticeTriangle_vec_iff (a b : ℤ) (hb : 0 < b) (z : Fin 2 → ℤ) :
    z ∈ latticePoints (interior (canonicalLatticeTriangle a b hb).closedInterior) ↔
      0 < z 1 ∧ a * z 1 < b * z 0 ∧ b * z 0 < b + (a - 1) * z 1 := by
  have hz : z = ![z 0, z 1] := by
    ext i; fin_cases i <;> rfl
  conv_lhs => rw [hz]
  exact mem_interior_canonicalLatticeTriangle_iff a b hb (z 0) (z 1)

/-- Pick's theorem specialized to `Papers.arxiv_2608_00889.canonicalLatticeTriangle a b hb`. -/
theorem pick_canonicalLatticeTriangle (a b : ℤ) (hb : 0 < b) :
    (b : ℤ) =
      2 * (interiorLatticeCount (canonicalLatticeTriangle a b hb) : ℤ) +
        (boundaryLatticeCount (canonicalLatticeTriangle a b hb) : ℤ) - 2 := by
  have hdet : intDet2 ((![1, 0] : Fin 2 → ℤ) - ![0, 0]) (![a, b] - ![0, 0]) ≠ 0 := by
    rw [intDet2_canonical]; exact hb.ne'
  have hpick := pick_latticeTriangle_interior ![0, 0] ![1, 0] ![a, b] hdet
  rw [intDet2_canonical, Int.natCast_natAbs, abs_of_pos hb] at hpick
  rw [canonicalLatticeTriangle_def, interiorLatticeCount_mkLatticeTriangle,
    boundaryLatticeCount_mkLatticeTriangle]
  exact hpick

/-- A horizontal offset `a : ℤ` is **valid for `B(T) = 4`** with `k` interior lattice points
when `{Int.gcd a (2 * k + 2), Int.gcd (a - 1) (2 * k + 2)} = {1, 2}`. -/
def IsValidB4 (a : ℤ) (k : ℕ) : Prop :=
  (Int.gcd a (2 * (k : ℤ) + 2) = 1 ∧ Int.gcd (a - 1) (2 * (k : ℤ) + 2) = 2) ∨
    (Int.gcd a (2 * (k : ℤ) + 2) = 2 ∧ Int.gcd (a - 1) (2 * (k : ℤ) + 2) = 1)

/-- Definitional unfolding of `Papers.arxiv_2608_00889.IsValidB4`. -/
theorem isValidB4_def (a : ℤ) (k : ℕ) :
    IsValidB4 a k =
      ((Int.gcd a (2 * (k : ℤ) + 2) = 1 ∧ Int.gcd (a - 1) (2 * (k : ℤ) + 2) = 2) ∨
        (Int.gcd a (2 * (k : ℤ) + 2) = 2 ∧ Int.gcd (a - 1) (2 * (k : ℤ) + 2) = 1)) := rfl

/-- Characterization of `Papers.arxiv_2608_00889.IsValidB4`. -/
@[grind =]
theorem isValidB4_iff {a : ℤ} {k : ℕ} :
    IsValidB4 a k ↔
      (Int.gcd a (2 * (k : ℤ) + 2) = 1 ∧ Int.gcd (a - 1) (2 * (k : ℤ) + 2) = 2) ∨
        (Int.gcd a (2 * (k : ℤ) + 2) = 2 ∧ Int.gcd (a - 1) (2 * (k : ℤ) + 2) = 1) := Iff.rfl

end Definitions

/-! ### Section 2: Pick's Theorem and Small-Case Classification -/

section PickAndSmallCases

/-- **Pick's theorem for affine lattice triangles**: for any lattice triangle `T` (of either
orientation), `volume.real T.closedInterior = I(T) + B(T) / 2 - 1`. -/
theorem pick_theorem_latticeTriangle {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hT : IsLatticeTriangle T) :
    volume.real T.closedInterior =
      (interiorLatticeCount T : ℝ) + (boundaryLatticeCount T : ℝ) / 2 - 1 := by
  rw [isLatticeTriangle_iff] at hT
  rw [interiorLatticeCount_def, boundaryLatticeCount_def]
  rcases lt_or_gt_of_ne (T.signedArea_toPolygon_ne_zero stdPlaneOrientation) with hneg | hpos
  · let T' : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := T.reindex (Equiv.neg (Fin 3))
    have hpoly : T'.toPolygon = T.toPolygon.reverse :=
      Polygon.ext fun i ↦ (T.toPolygon.reverse_apply i).symm
    have hpos' : 0 < T'.toPolygon.signedArea stdPlaneOrientation := by
      rw [hpoly, signedArea_reverse]; linarith
    have hconv : T'.toPolygon.IsStrictlyPosConvex stdPlaneOrientation :=
      (Affine.Triangle.toPolygon_isStrictlyPosConvex_iff stdPlaneOrientation T').mpr hpos'
    have hlat' : T'.toPolygon.IsLatticePolygon := by
      rw [isLatticePolygon_iff] at hT ⊢
      intro i
      exact hT (-i)
    have hpick := hconv.pick_theorem_interior hlat'
    rwa [hpoly, hull_reverse, Affine.Triangle.toPolygon_hull_eq_closedInterior] at hpick
  · have hconv : T.toPolygon.IsStrictlyPosConvex stdPlaneOrientation :=
      (Affine.Triangle.toPolygon_isStrictlyPosConvex_iff stdPlaneOrientation T).mpr hpos
    have hpick := hconv.pick_theorem_interior hT
    rwa [Affine.Triangle.toPolygon_hull_eq_closedInterior] at hpick

/-- For every `k : ℕ`, the lattice triangle `(0, 0), (2, 0), (1, k + 1)` has `4` boundary
lattice points and `k` interior lattice points. -/
theorem exists_b4_triangle_with_interior (k : ℕ) :
    ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      IsLatticeTriangle T ∧ boundaryLatticeCount T = 4 ∧ interiorLatticeCount T = k := by
  have hdet : intDet2 ((![2, 0] : Fin 2 → ℤ) - ![0, 0]) (![1, (k : ℤ) + 1] - ![0, 0]) ≠ 0 := by
    simp [intDet2_def]; omega
  let T := mkLatticeTriangle ![0, 0] ![2, 0] ![1, (k : ℤ) + 1] hdet
  have hB : boundaryLatticeCount T = 4 := by
    rw [boundaryLatticeCount_mkLatticeTriangle,
      ncard_latticePoints_frontier_latticeTriangle_eq_gcd hdet]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, zero_sub,
      Int.neg_gcd, Int.gcd_neg]
    have hg1 : Int.gcd (2 : ℤ) 0 = 2 := by decide
    have hg2 : Int.gcd (1 : ℤ) ((k : ℤ) + 1) = 1 := Int.gcd_one_left _
    rw [show (1 - 2 : ℤ) = -1 by decide, Int.neg_gcd, hg1, hg2]
  have hI : interiorLatticeCount T = k := by
    have hpick := pick_latticeTriangle_interior_nat ![0, 0] ![2, 0] ![1, (k : ℤ) + 1] hdet
    have hnat : (intDet2 ((![2, 0] : Fin 2 → ℤ) - ![0, 0])
        (![1, (k : ℤ) + 1] - ![0, 0])).natAbs = 2 * k + 2 := by
      have hdet_eq : intDet2 ((![2, 0] : Fin 2 → ℤ) - ![0, 0])
          (![1, (k : ℤ) + 1] - ![0, 0]) = ((2 * k + 2 : ℕ) : ℤ) := by
        simp only [intDet2_def, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast; ring
      rw [hdet_eq, Int.natAbs_natCast]
    rw [hnat, ← boundaryLatticeCount_mkLatticeTriangle _ _ _ hdet,
      ← interiorLatticeCount_mkLatticeTriangle _ _ _ hdet] at hpick
    change _ = 2 * interiorLatticeCount T + boundaryLatticeCount T at hpick
    omega
  exact ⟨T, isLatticeTriangle_mkLatticeTriangle _ _ _ hdet, hB, hI⟩

/-- Any planar triangle with at most `2` interior lattice points has collinear interior lattice
points. -/
theorem areInteriorLatticePointsCollinear_of_interiorLatticeCount_le_two
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hle : interiorLatticeCount T ≤ 2) :
    AreInteriorLatticePointsCollinear T := by
  rw [interiorLatticeCount_def] at hle
  rw [areInteriorLatticePointsCollinear_iff]
  have hbdd : Bornology.IsBounded (interior T.closedInterior) := by
    rw [← Affine.Triangle.toPolygon_hull_eq_closedInterior]
    exact T.toPolygon.isBounded_hull.subset interior_subset
  have hfin : (latticePoints (interior T.closedInterior)).Finite :=
    finite_latticePoints_of_isBounded hbdd
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    AlgebraicGeometry.intToEuclidean 2 '' latticePoints (interior T.closedInterior)
  have hS_fin : S.Finite := hfin.image _
  have hcard : S.ncard ≤ 2 := by
    rw [Set.ncard_image_of_injective _ (intToEuclidean_injective 2)]
    exact hle
  have hcases : S.ncard = 0 ∨ S.ncard = 1 ∨ S.ncard = 2 := by omega
  change Collinear ℝ S
  rcases hcases with h0 | h1 | h2
  · rw [Set.ncard_eq_zero hS_fin] at h0
    rw [h0]
    exact collinear_empty ℝ _
  · obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp h1
    rw [hp]
    exact collinear_singleton ℝ p
  · obtain ⟨p, q, _, hpq⟩ := Set.ncard_eq_two.mp h2
    rw [hpq]
    exact collinear_pair ℝ p q

/-- `1` is `B4`-collinear. -/
theorem isBnCollinear_four_one : IsBnCollinear 4 1 :=
  ⟨by omega, exists_b4_triangle_with_interior 1, fun _ _ _ hI ↦
    areInteriorLatticePointsCollinear_of_interiorLatticeCount_le_two (by omega)⟩

/-- `2` is `B4`-collinear. -/
theorem isBnCollinear_four_two : IsBnCollinear 4 2 :=
  ⟨by omega, exists_b4_triangle_with_interior 2, fun _ _ _ hI ↦
    areInteriorLatticePointsCollinear_of_interiorLatticeCount_le_two (by omega)⟩

/-- If three interior lattice points `p`, `q`, `r` of `T` satisfy `intDet2 (q - p) (r - p) ≠ 0`,
then the interior lattice points of `T` are not collinear. -/
theorem not_areInteriorLatticePointsCollinear_of_intDet2_ne_zero
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {p q r : Fin 2 → ℤ}
    (hp : p ∈ latticePoints (interior T.closedInterior))
    (hq : q ∈ latticePoints (interior T.closedInterior))
    (hr : r ∈ latticePoints (interior T.closedInterior))
    (hdet : intDet2 (q - p) (r - p) ≠ 0) :
    ¬ AreInteriorLatticePointsCollinear T := by
  intro hcol
  rw [areInteriorLatticePointsCollinear_iff, collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p₀, v, hv⟩ := hcol
  obtain ⟨rp, hrp⟩ := hv _ ⟨p, hp, rfl⟩
  obtain ⟨rq, hrq⟩ := hv _ ⟨q, hq, rfl⟩
  obtain ⟨rr, hrr⟩ := hv _ ⟨r, hr, rfl⟩
  have hqp : intToEuclidean 2 (q - p) = (rq - rp) • v := by
    rw [map_sub, hrq, hrp, vadd_eq_add, vadd_eq_add]
    module
  have hrp' : intToEuclidean 2 (r - p) = (rr - rp) • v := by
    rw [map_sub, hrr, hrp, vadd_eq_add, vadd_eq_add]
    module
  have h0 : (intDet2 (q - p) (r - p) : ℝ) = 0 := by
    rw [intDet2_cast_eq_stdPlaneOrientation_areaForm, hqp, hrp', map_smul, map_smul,
      LinearMap.smul_apply, stdPlaneOrientation.areaForm_apply_self, smul_zero, smul_zero]
  exact hdet (Int.cast_injective (α := ℝ) (by simpa using h0))

/-- Boundary lattice-point count of the non-collinear `I = 3` witness `(0, 0), (1, 0), (3, 8)`. -/
theorem boundaryLatticeCount_witness_three :
    boundaryLatticeCount (canonicalLatticeTriangle 3 8 (by omega)) = 4 := by
  rw [boundaryLatticeCount_canonicalLatticeTriangle]
  decide

/-- Interior lattice-point count of the non-collinear `I = 3` witness `(0, 0), (1, 0), (3, 8)`. -/
theorem interiorLatticeCount_witness_three :
    interiorLatticeCount (canonicalLatticeTriangle 3 8 (by omega)) = 3 := by
  have hpick := pick_canonicalLatticeTriangle 3 8 (by omega)
  rw [boundaryLatticeCount_witness_three] at hpick
  omega

/-- The interior lattice points of `(0, 0), (1, 0), (3, 8)` are not collinear (witnessed by
`(1, 1)`, `(1, 2)`, and `(2, 5)`). -/
theorem not_areInteriorLatticePointsCollinear_witness_three :
    ¬ AreInteriorLatticePointsCollinear (canonicalLatticeTriangle 3 8 (by omega)) :=
  not_areInteriorLatticePointsCollinear_of_intDet2_ne_zero
    ((mem_interior_canonicalLatticeTriangle_iff 3 8 (by omega) 1 1).mpr (by omega))
    ((mem_interior_canonicalLatticeTriangle_iff 3 8 (by omega) 1 2).mpr (by omega))
    ((mem_interior_canonicalLatticeTriangle_iff 3 8 (by omega) 2 5).mpr (by omega))
    (by simp [intDet2_def])

/-- `3` is not `B4`-collinear. -/
theorem not_isBnCollinear_four_three : ¬ IsBnCollinear 4 3 := fun h ↦
  not_areInteriorLatticePointsCollinear_witness_three
    (h.2.2 _ (isLatticeTriangle_canonicalLatticeTriangle 3 8 (by omega))
      boundaryLatticeCount_witness_three interiorLatticeCount_witness_three)

/-- Boundary lattice-point count of the non-collinear `I = 4` witness `(0, 0), (1, 0), (3, 10)`. -/
theorem boundaryLatticeCount_witness_four :
    boundaryLatticeCount (canonicalLatticeTriangle 3 10 (by omega)) = 4 := by
  rw [boundaryLatticeCount_canonicalLatticeTriangle]
  decide

/-- Interior lattice-point count of the non-collinear `I = 4` witness `(0, 0), (1, 0), (3, 10)`. -/
theorem interiorLatticeCount_witness_four :
    interiorLatticeCount (canonicalLatticeTriangle 3 10 (by omega)) = 4 := by
  have hpick := pick_canonicalLatticeTriangle 3 10 (by omega)
  rw [boundaryLatticeCount_witness_four] at hpick
  omega

/-- The interior lattice points of `(0, 0), (1, 0), (3, 10)` are not collinear (witnessed by
`(1, 1)`, `(1, 2)`, and `(2, 6)`). -/
theorem not_areInteriorLatticePointsCollinear_witness_four :
    ¬ AreInteriorLatticePointsCollinear (canonicalLatticeTriangle 3 10 (by omega)) :=
  not_areInteriorLatticePointsCollinear_of_intDet2_ne_zero
    ((mem_interior_canonicalLatticeTriangle_iff 3 10 (by omega) 1 1).mpr (by omega))
    ((mem_interior_canonicalLatticeTriangle_iff 3 10 (by omega) 1 2).mpr (by omega))
    ((mem_interior_canonicalLatticeTriangle_iff 3 10 (by omega) 2 6).mpr (by omega))
    (by simp [intDet2_def])

/-- `4` is not `B4`-collinear. -/
theorem not_isBnCollinear_four_four : ¬ IsBnCollinear 4 4 := fun h ↦
  not_areInteriorLatticePointsCollinear_witness_four
    (h.2.2 _ (isLatticeTriangle_canonicalLatticeTriangle 3 10 (by omega))
      boundaryLatticeCount_witness_four interiorLatticeCount_witness_four)

end PickAndSmallCases

/-! ### Section 3: Canonical Reduction, Segment Count, and Valid Parameters -/

section CanonicalForm

/-- Any lattice triangle `T` with at most `5` boundary lattice points is unimodularly equivalent
to a canonical triangle `Papers.arxiv_2608_00889.canonicalLatticeTriangle a b hb`, preserving `B`,
`I`, and interior lattice-point collinearity. -/
theorem exists_canonical_of_boundaryLatticeCount_le_five
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hT : IsLatticeTriangle T) (hle : boundaryLatticeCount T ≤ 5) :
    ∃ a b : ℤ, ∃ hb : 0 < b,
      boundaryLatticeCount (canonicalLatticeTriangle a b hb) = boundaryLatticeCount T ∧
      interiorLatticeCount (canonicalLatticeTriangle a b hb) = interiorLatticeCount T ∧
      (AreInteriorLatticePointsCollinear T ↔
        AreInteriorLatticePointsCollinear (canonicalLatticeTriangle a b hb)) := by
  obtain ⟨u, v, w, hdet, rfl⟩ := exists_vertices_of_isLatticePolygon T (isLatticeTriangle_iff.mp hT)
  rw [boundaryLatticeCount_mkLatticeTriangle] at hle
  obtain ⟨_, a, b, hb, _, _, hB, hI, hcol⟩ :=
    exists_canonical_latticeTriangle_of_frontier_ncard_le_five hdet hle
  refine ⟨a, b, hb, ?_, ?_, ?_⟩
  · rw [canonicalLatticeTriangle_def, boundaryLatticeCount_mkLatticeTriangle, hB,
      boundaryLatticeCount_mkLatticeTriangle]
  · rw [canonicalLatticeTriangle_def, interiorLatticeCount_mkLatticeTriangle, hI,
      interiorLatticeCount_mkLatticeTriangle]
  · rw [areInteriorLatticePointsCollinear_mkLatticeTriangle, canonicalLatticeTriangle_def,
      areInteriorLatticePointsCollinear_mkLatticeTriangle]
    exact hcol.symm

/-- Any lattice triangle `T` with `4` boundary lattice points has collinear interior lattice points
if and only if a corresponding canonical triangle
`Papers.arxiv_2608_00889.canonicalLatticeTriangle a b hb` with `B = 4` and
`I = interiorLatticeCount T` has collinear interior lattice points. -/
theorem exists_canonical_of_boundaryLatticeCount_eq_four
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hT : IsLatticeTriangle T) (hB : boundaryLatticeCount T = 4) :
    ∃ a b : ℤ, ∃ hb : 0 < b,
      boundaryLatticeCount (canonicalLatticeTriangle a b hb) = 4 ∧
      interiorLatticeCount (canonicalLatticeTriangle a b hb) = interiorLatticeCount T ∧
      (AreInteriorLatticePointsCollinear T ↔
        AreInteriorLatticePointsCollinear (canonicalLatticeTriangle a b hb)) := by
  obtain ⟨a, b, hb, hBc, hIc, hcol⟩ :=
    exists_canonical_of_boundaryLatticeCount_le_five hT (by omega)
  exact ⟨a, b, hb, hBc.trans hB, hIc, hcol⟩

/-- Counterexample to the literal wording in the source paper where the hypothesis asks for both
`k` and `4` interior lattice points: at `k = 3`, the condition holds vacuously for all canonical
lattice triangles, while `3` is not `B4`-collinear. -/
theorem canonical_theorem_literal_counterexample :
    (∀ (a b : ℤ) (hb : 0 < b),
      interiorLatticeCount (canonicalLatticeTriangle a b hb) = 3 →
        interiorLatticeCount (canonicalLatticeTriangle a b hb) = 4 →
          AreInteriorLatticePointsCollinear (canonicalLatticeTriangle a b hb)) ∧
      ¬ IsBnCollinear 4 3 :=
  ⟨fun _ _ _ h3 h4 ↦ by omega, not_isBnCollinear_four_three⟩

/-- Repaired canonical characterization of `B4`-collinearity: for `0 < k`, `k` is `B4`-collinear
if and only if every canonical lattice triangle with `4` boundary and `k` interior lattice points
has collinear interior lattice points. -/
theorem isBnCollinear_four_iff_forall_canonical {k : ℕ} (hk : 0 < k) :
    IsBnCollinear 4 k ↔
      ∀ (a b : ℤ) (hb : 0 < b),
        boundaryLatticeCount (canonicalLatticeTriangle a b hb) = 4 →
          interiorLatticeCount (canonicalLatticeTriangle a b hb) = k →
            AreInteriorLatticePointsCollinear (canonicalLatticeTriangle a b hb) := by
  refine ⟨fun h a b hb hB hI ↦
    h.2.2 _ (isLatticeTriangle_canonicalLatticeTriangle a b hb) hB hI, fun hcanon ↦ ?_⟩
  refine ⟨hk, exists_b4_triangle_with_interior k, fun T hT hB hI ↦ ?_⟩
  obtain ⟨a, b, hb, hBc, hIc, hcol⟩ := exists_canonical_of_boundaryLatticeCount_eq_four hT hB
  exact hcol.mpr (hcanon a b hb hBc (hIc.trans hI))

/-- For a canonical lattice triangle with `4` boundary and `k` interior lattice points, the
height `b` satisfies `b = 2 * k + 2`. -/
theorem canonical_b4_height_eq {a b : ℤ} {hb : 0 < b} {k : ℕ}
    (hB : boundaryLatticeCount (canonicalLatticeTriangle a b hb) = 4)
    (hI : interiorLatticeCount (canonicalLatticeTriangle a b hb) = k) :
    b = 2 * (k : ℤ) + 2 := by
  have hpick := pick_canonicalLatticeTriangle a b hb
  rw [hB, hI] at hpick
  omega

/-- Number of lattice points on the open line segment between distinct lattice points `p ≠ q`,
namely `Int.gcd (p 0 - q 0) (p 1 - q 1) - 1`. -/
theorem ncard_latticePoints_openSegment_eq_gcd_sub_one (p q : Fin 2 → ℤ) (hpq : p ≠ q) :
    (latticePoints (openSegment ℝ (AlgebraicGeometry.intToEuclidean 2 p)
      (AlgebraicGeometry.intToEuclidean 2 q))).ncard =
        Int.gcd (p 0 - q 0) (p 1 - q 1) - 1 := by
  rw [ncard_latticePoints_openSegment p q hpq,
    show q 0 - p 0 = -(p 0 - q 0) by ring, show q 1 - p 1 = -(p 1 - q 1) by ring,
    Int.neg_gcd, Int.gcd_neg]

/-- `Papers.arxiv_2608_00889.IsValidB4 a k` holds if and only if the canonical lattice triangle
with vertices `(0, 0)`, `(1, 0)`, and `(a, 2 * k + 2)` has exactly `4` boundary lattice points. -/
theorem isValidB4_iff_boundaryLatticeCount_eq_four (a : ℤ) (k : ℕ) :
    IsValidB4 a k ↔
      boundaryLatticeCount (canonicalLatticeTriangle a (2 * (k : ℤ) + 2) (by omega)) = 4 := by
  rw [isValidB4_iff, boundaryLatticeCount_canonicalLatticeTriangle]
  have hb_ne : (2 * (k : ℤ) + 2) ≠ 0 := by omega
  have hg1 : 0 < Int.gcd a (2 * (k : ℤ) + 2) :=
    Nat.pos_of_ne_zero fun h ↦ hb_ne (Int.gcd_eq_zero_iff.mp h).2
  have hg2 : 0 < Int.gcd (a - 1) (2 * (k : ℤ) + 2) :=
    Nat.pos_of_ne_zero fun h ↦ hb_ne (Int.gcd_eq_zero_iff.mp h).2
  omega

/-- Any valid parameter `a` for `B(T) = 4` yields a canonical triangle `(0, 0), (1, 0), (a, 2k+2)`
with exactly `k` interior lattice points. -/
theorem interiorLatticeCount_canonical_b4_of_isValidB4 {a : ℤ} {k : ℕ} (h : IsValidB4 a k) :
    interiorLatticeCount (canonicalLatticeTriangle a (2 * (k : ℤ) + 2) (by omega)) = k := by
  have hB : boundaryLatticeCount (canonicalLatticeTriangle a (2 * (k : ℤ) + 2) (by omega)) = 4 :=
    (isValidB4_iff_boundaryLatticeCount_eq_four a k).mp h
  have hpick := pick_canonicalLatticeTriangle a (2 * (k : ℤ) + 2) (by omega)
  rw [hB] at hpick
  omega

/-- Valid-parameter characterization of `B4`-collinearity: for `0 < k`, `k` is `B4`-collinear
if and only if for every `a : ℤ` satisfying `Papers.arxiv_2608_00889.IsValidB4 a k`, the canonical
triangle `(0, 0), (1, 0), (a, 2 * k + 2)` has collinear interior lattice points. -/
theorem isBnCollinear_four_iff_forall_isValidB4 {k : ℕ} (hk : 0 < k) :
    IsBnCollinear 4 k ↔
      ∀ a : ℤ, IsValidB4 a k →
        AreInteriorLatticePointsCollinear
          (canonicalLatticeTriangle a (2 * (k : ℤ) + 2) (by omega)) := by
  rw [isBnCollinear_four_iff_forall_canonical hk]
  refine ⟨fun h a ha ↦ h a (2 * (k : ℤ) + 2) (by omega)
    ((isValidB4_iff_boundaryLatticeCount_eq_four a k).mp ha)
    (interiorLatticeCount_canonical_b4_of_isValidB4 ha), fun h a b hb hB hI ↦ ?_⟩
  have hb_eq : b = 2 * (k : ℤ) + 2 := canonical_b4_height_eq hB hI
  subst hb_eq
  exact h a ((isValidB4_iff_boundaryLatticeCount_eq_four a k).mpr hB)

end CanonicalForm

end Papers.arxiv_2608_00889
