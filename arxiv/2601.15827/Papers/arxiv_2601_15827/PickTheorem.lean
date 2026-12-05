module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuntal Banerjee, Anubrato Bhattacharyya,
   Krishnendu Gongopadhyay, Subhamoy Mondal, "Reversibility and symmetry of affine toral
   automorphisms", arXiv:2601.15827 (v2), https://arxiv.org/abs/2601.15827. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.SimplePick

/-!
# Pick's Theorem Recall for Simple Lattice Polygons

This module formalizes Section 2's Pick's theorem recall in *Reversibility and symmetry of affine
toral automorphisms* (`arXiv:2601.15827v2`) on top of `PaperLib.Geometry.Polygon.SimplePick`:

- **Pick's theorem** (`picks_theorem`, `picks_theorem_interior`): for any nonempty simple lattice
  polygon `poly`, `volume.real poly.enclosedRegion` equals `N - B / 2 - 1 = I + B / 2 - 1`, where
  `N`, `I`, `B` count lattice points in `poly.enclosedRegion`, `poly.openEnclosedRegion`, and
  `poly.boundary ℝ`.

## Main declarations

* `Papers.arxiv_2601_15827.picks_theorem`,
  `Papers.arxiv_2601_15827.picks_theorem_interior`

## Source correspondence

* `main.tex` (Section 2):
  - Pick's Theorem (unnumbered theorem in Section 2, for nonempty simple lattice polygons):
    `picks_theorem`, `picks_theorem_interior`.
-/

public section

open MeasureTheory

namespace Papers.arxiv_2601_15827

/-! ### Pick's Theorem (Section 2 Recall) -/

/-- **Pick's Theorem** (Section 2, total-minus-boundary form): for any nonempty simple lattice
polygon `poly : Polygon (EuclideanSpace ℝ (Fin 2)) n`,
`volume.real poly.enclosedRegion = N - B / 2 - 1`, where `N` is the number of lattice points in
`poly.enclosedRegion` and `B` is the number of lattice points in `poly.boundary ℝ`. -/
theorem picks_theorem {n : ℕ} [NeZero n] {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (h : poly.IsSimple ℝ) (hlat : poly.IsLatticePolygon) :
    volume.real poly.enclosedRegion =
      ((Polygon.latticePoints poly.enclosedRegion).ncard : ℝ) -
        ((Polygon.latticePoints (poly.boundary ℝ)).ncard : ℝ) / 2 - 1 :=
  h.pick_theorem_enclosedRegion_total hlat

/-- **Pick's Theorem** (Section 2, interior-plus-boundary form): for any nonempty simple lattice
polygon `poly : Polygon (EuclideanSpace ℝ (Fin 2)) n`,
`volume.real poly.enclosedRegion = I + B / 2 - 1`, where `I` is the number of lattice points in
`poly.openEnclosedRegion` and `B` is the number of lattice points in `poly.boundary ℝ`. -/
theorem picks_theorem_interior {n : ℕ} [NeZero n] {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (h : poly.IsSimple ℝ) (hlat : poly.IsLatticePolygon) :
    volume.real poly.enclosedRegion =
      ((Polygon.latticePoints poly.openEnclosedRegion).ncard : ℝ) +
        ((Polygon.latticePoints (poly.boundary ℝ)).ncard : ℝ) / 2 - 1 :=
  h.pick_theorem_enclosedRegion hlat

end Papers.arxiv_2601_15827
