module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan McRobie, "A Complete Graphic Statics
   for Rigid-Jointed 3D Frames. Part 2: Homology of loops", arXiv:2603.12093,
   https://arxiv.org/abs/2603.12093v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12093.OctahedralTensegrity

import Mathlib.Tactic.FinCases

/-!
# Octahedral Three-Prism Ghost Bow-Tie Quads, 5-Faced Pyramid Closure, and 3D Impossibility

This module continues `Papers.arxiv_2603_12093.OctahedralTensegrity` and proves under standard
Lean axioms the dual-face equilibrium and purely 3D (`h = 0`) obstruction results for the
octahedral three-prism tensegrity of Allan McRobie, *A Complete Graphic Statics for Rigid-Jointed
3D Frames. Part 2: Homology of loops* (`arXiv:2603.12093`, §3.2.1):

1. **All six ghost zero-area bow-tie quads (`A0..F0`)**: `prismZeroQuadNodes` and `prismZeroQuad`
   for every joint `v : PrismNode` (three green upper quads `A0, B0, C0` and three orange lower
   quads `D0, E0, F0` in `PrismDecomposition`), pairwise distinct vertices
   (`prismZeroQuad_vertices_injective`), zero fourth stress coordinate
   (`prismZeroQuad_stressCoord_eq_zero`), Legendre orthogonality to the central Zero Bar `Ov`
   (`prismZeroQuad_dot_pos`), collinearity of diagonals (`-√3` on `A, B, C` and `+√3` on
   `D, E, F` in `prismZeroQuad_diagonals_collinear`), and vanishing 4D bivector area
   (`prismZeroQuad_bivectorArea_eq_zero`).
2. **5-faced pyramid closure at every joint `v ∈ {A, B, C, D, E, F}`**: pyramiding the four edges
   of `prismZeroQuad φ_ext v` to the origin dual node `ext` produces the four bar dual triangles
   incident to `v` (`prismPyramidBars`), proving in `prism_pyramid_bivector_sum_eq_zero` that
   their signed bivector sum equals `polygonBivectorArea (prismZeroQuad φ_ext v)`, vanishes
   identically, and sums to `0` when reversing incoming faces and the bow-tie base (plus
   `prism_pyramid_bivector_sum_allBars_eq_zero`, `prism_pyramid_bivector_sum_explicit`, and the
   node-`A` specialization `prism_nodeA_pyramid_bivector_sum_eq_zero`).
3. **Purely 3D (`h = 0`) impossibility**: every structural bar of `prismPos` misses the origin
   (`prismPos_zero_notMem_bar_affineSpan`), so no family of purely 3D dual polygons (`stressCoord =
   0`) can realize a nonzero axial self-stress with zero internal bending/torsional moments
   (`prism_no_3D_dual_polygons_for_axialSelfStress`).

## Main declarations

* `Papers.arxiv_2603_12093.prismZeroQuadNodes`, `Papers.arxiv_2603_12093.prismZeroQuad`,
  `Papers.arxiv_2603_12093.prismZeroQuad_vertices_injective`,
  `Papers.arxiv_2603_12093.prismZeroQuad_stressCoord_eq_zero`,
  `Papers.arxiv_2603_12093.prismZeroQuad_dot_pos`,
  `Papers.arxiv_2603_12093.prismZeroQuad_diagonals_collinear`,
  `Papers.arxiv_2603_12093.prismZeroQuad_bivectorArea_eq_zero`
* `Papers.arxiv_2603_12093.prismPyramidBars`,
  `Papers.arxiv_2603_12093.prism_pyramid_bivector_sum_eq_zero`,
  `Papers.arxiv_2603_12093.prism_pyramid_bivector_sum_allBars_eq_zero`,
  `Papers.arxiv_2603_12093.prism_pyramid_bivector_sum_explicit`
* `Papers.arxiv_2603_12093.prismZeroQuadA0Nodes`,
  `Papers.arxiv_2603_12093.prismZeroQuadA0`,
  `Papers.arxiv_2603_12093.prismZeroQuadA0_bivectorArea_eq_zero`,
  `Papers.arxiv_2603_12093.prism_nodeA_pyramid_bivector_sum_eq_zero`
* `Papers.arxiv_2603_12093.prismPos_zero_notMem_bar_affineSpan`,
  `Papers.arxiv_2603_12093.prism_no_3D_dual_polygons_for_axialSelfStress`

## Source correspondence

Source file: `main.tex` (§3.2.1, lines 266–334, Figs. 8–9):

* Six zero-area bow-tie quads dual to the Zero Bars `OA..OF` (lines 273, 317, 332, Figs. 8, 9d):
  `prismZeroQuadNodes`, `prismZeroQuad`, `prismZeroQuad_dot_pos`,
  `prismZeroQuad_diagonals_collinear`, `prismZeroQuad_bivectorArea_eq_zero`.
* 5-faced equilibrium pyramid closure at every joint `A..F` (lines 289, 317, Fig. 9d):
  `prismPyramidBars`, `prism_pyramid_bivector_sum_eq_zero`,
  `prism_pyramid_bivector_sum_allBars_eq_zero`, `prism_pyramid_bivector_sum_explicit`,
  `prism_nodeA_pyramid_bivector_sum_eq_zero`.
* Impossibility of purely 3D (`h = 0`) dual polygons for the axial-only solution because no bar
  passes through the origin (lines 320–321): `prismPos_zero_notMem_bar_affineSpan`,
  `prism_no_3D_dual_polygons_for_axialSelfStress`.

## Formalization Notes

None.
-/

public section

open Matrix Module
open scoped Affine Graph

namespace Papers.arxiv_2603_12093

/-! ### 1. Ghost Zero-Area Bow-Tie Quads `A0..F0` and 5-Faced Pyramid Closure -/

section ZeroQuadsAndPyramids

/-- Ordered 4-tuple of interior tetrahedron dual nodes forming the ghost zero-area bow-tie quad
dual to the Zero Bar `Ov` at each structural joint `v : PrismNode` (three green upper quads
`A0, B0, C0` and three orange lower quads `D0, E0, F0`). -/
@[expose] def prismZeroQuadNodes : PrismNode → Fin 4 → PrismDualNode
  | .A => ![.top, .abe, .ade, .cad]
  | .B => ![.top, .bcf, .bef, .abe]
  | .C => ![.top, .cad, .cfd, .bcf]
  | .D => ![.ade, .bot, .cfd, .cad]
  | .E => ![.bef, .bot, .ade, .abe]
  | .F => ![.cfd, .bot, .bef, .bcf]

/-- The 4D ghost bow-tie quad associated with structural joint `v : PrismNode` at exterior
origin-node intercept `φ_ext` (all four vertices are interior dual nodes with `φ = 0`). -/
@[expose] noncomputable def prismZeroQuad (φ_ext : ℝ) (v : PrismNode) : Polygon (Fin 4 → ℝ) 4 :=
  ⟨fun i ↦ prismDualLift4D φ_ext (prismZeroQuadNodes v i)⟩

@[simp, grind =]
theorem prismZeroQuad_apply (φ_ext : ℝ) (v : PrismNode) (i : Fin 4) :
    prismZeroQuad φ_ext v i = prismDualLift4D φ_ext (prismZeroQuadNodes v i) := rfl

private theorem prismZeroQuadNodes_ne_ext (v : PrismNode) (i : Fin 4) :
    prismZeroQuadNodes v i ≠ .ext := by
  cases v <;> fin_cases i <;> decide

private theorem prismZeroQuadNodes_mem_cell (v : PrismNode) (i : Fin 4) :
    IsPrismCellVertex (prismZeroQuadNodes v i) v := by
  cases v <;> fin_cases i <;>
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)

private theorem prismZeroQuadNodes_injective (v : PrismNode) :
    Function.Injective (prismZeroQuadNodes v) := by
  intro i j hij
  cases v <;> fin_cases i <;> fin_cases j <;> simp_all [prismZeroQuadNodes]

/-- Since every vertex of `prismZeroQuad φ_ext v` is an interior dual node (`≠ ext`), the quad
itself is independent of the exterior origin-node intercept `φ_ext`. -/
theorem prismZeroQuad_eq_of_real (φ₁ φ₂ : ℝ) (v : PrismNode) :
    prismZeroQuad φ₁ v = prismZeroQuad φ₂ v := by
  refine congrArg Polygon.mk (funext fun i ↦ ?_)
  simp [prismDualLift4D_def, prismDualPhi_of_ne_ext _ (prismZeroQuadNodes_ne_ext v i)]

/-- All 4 vertices of `prismZeroQuad φ_ext v` are pairwise distinct for every joint `v`. -/
theorem prismZeroQuad_vertices_injective (φ_ext : ℝ) (v : PrismNode) :
    Function.Injective (prismZeroQuad φ_ext v).vertices := by
  intro i j hij
  have hgrad : prismDualGrad (prismZeroQuadNodes v i) =
      prismDualGrad (prismZeroQuadNodes v j) := by
    simpa [prismZeroQuad] using congrArg proj3D hij
  exact prismZeroQuadNodes_injective v (prismDualGrad_injective hgrad)

/-- Every vertex of `prismZeroQuad φ_ext v` has zero fourth stress coordinate (`φ = 0`). -/
theorem prismZeroQuad_stressCoord_eq_zero (φ_ext : ℝ) (v : PrismNode) (i : Fin 4) :
    stressCoord (prismZeroQuad φ_ext v i) = 0 := by
  simp [prismZeroQuad_apply, prismDualPhi_of_ne_ext φ_ext (prismZeroQuadNodes_ne_ext v i)]

/-- All 4 vertices of `prismZeroQuad φ_ext v` lie in the plane `g ⬝ᵥ prismPos v = 1 / 4` normal
to the central Zero Bar `Ov`, so every edge of `prismZeroQuad φ_ext v` is orthogonal to
`prismPos v`. -/
theorem prismZeroQuad_dot_pos (φ_ext : ℝ) (v : PrismNode) (i : Fin 4) :
    proj3D (prismZeroQuad φ_ext v i) ⬝ᵥ prismPos ⟨v, Set.mem_univ _⟩ = 1 / 4 ∧
      ∀ j : Fin 4,
        (proj3D (prismZeroQuad φ_ext v i) - proj3D (prismZeroQuad φ_ext v j)) ⬝ᵥ
          prismPos ⟨v, Set.mem_univ _⟩ = 0 := by
  have hdot : ∀ k : Fin 4,
      proj3D (prismZeroQuad φ_ext v k) ⬝ᵥ prismPos ⟨v, Set.mem_univ _⟩ = 1 / 4 := by
    intro k
    have hleg := prismDual_interior_legendre_face φ_ext
      (prismZeroQuadNodes_ne_ext v k) (prismZeroQuadNodes_mem_cell v k)
    simpa [prismZeroQuad_apply, prismDualPhi_of_ne_ext φ_ext (prismZeroQuadNodes_ne_ext v k)]
      using hleg
  exact ⟨hdot i, fun j ↦ by rw [sub_dotProduct, hdot i, hdot j, sub_self]⟩

/-- Collinearity of the two diagonals of every ghost bow-tie quad `prismZeroQuad φ_ext v`:
on the upper joints `A, B, C`, diagonal `(3, 1)` equals `(-√3)` times diagonal `(2, 0)`;
on the lower joints `D, E, F`, diagonal `(2, 0)` equals `(+√3)` times diagonal `(3, 1)`. -/
theorem prismZeroQuad_diagonals_collinear (φ_ext : ℝ) (v : PrismNode) :
    (v = .A ∨ v = .B ∨ v = .C →
      prismZeroQuad φ_ext v 3 - prismZeroQuad φ_ext v 1 =
        (-Real.sqrt 3) • (prismZeroQuad φ_ext v 2 - prismZeroQuad φ_ext v 0)) ∧
    (v = .D ∨ v = .E ∨ v = .F →
      prismZeroQuad φ_ext v 2 - prismZeroQuad φ_ext v 0 =
        Real.sqrt 3 • (prismZeroQuad φ_ext v 3 - prismZeroQuad φ_ext v 1)) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have eq_of_proj3D_stressCoord : ∀ {x y : Fin 4 → ℝ},
      proj3D x = proj3D y → stressCoord x = stressCoord y → x = y := by
    intro x y hp hs
    rw [← embed3D_proj3D_stressCoord x, ← embed3D_proj3D_stressCoord y, hp, hs]
  have hfin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  constructor
  · refine fun h ↦ eq_of_proj3D_stressCoord ?_ ?_
    · ext k
      simp only [proj3D_sub, proj3D_smul, prismZeroQuad_apply, proj3D_prismDualLift4D,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rcases h with rfl | rfl | rfl <;> rcases hfin3 k with rfl | rfl | rfl <;>
        · simp only [prismZeroQuadNodes, prismDualGrad_top,
            prismDualGrad_abe, prismDualGrad_bcf, prismDualGrad_cad, prismDualGrad_ade,
            prismDualGrad_bef, prismDualGrad_cfd,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
          nlinarith [hsq]
    · simp only [stressCoord_sub, stressCoord_smul, prismZeroQuad_stressCoord_eq_zero,
        sub_self, mul_zero]
  · refine fun h ↦ eq_of_proj3D_stressCoord ?_ ?_
    · ext k
      simp only [proj3D_sub, proj3D_smul, prismZeroQuad_apply, proj3D_prismDualLift4D,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rcases h with rfl | rfl | rfl <;> rcases hfin3 k with rfl | rfl | rfl <;>
        · simp only [prismZeroQuadNodes, prismDualGrad_bot,
            prismDualGrad_abe, prismDualGrad_bcf, prismDualGrad_cad, prismDualGrad_ade,
            prismDualGrad_bef, prismDualGrad_cfd,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
          nlinarith [hsq]
    · simp only [stressCoord_sub, stressCoord_smul, prismZeroQuad_stressCoord_eq_zero,
        sub_self, mul_zero]

/-- **Zero bivector area of all six ghost bow-tie quads `A0..F0`**: their diagonals are collinear
with ratio `-√3` on `A, B, C` and `+√3` on `D, E, F`, so `polygonBivectorArea` vanishes
identically for every joint `v : PrismNode`. -/
theorem prismZeroQuad_bivectorArea_eq_zero (φ_ext : ℝ) (v : PrismNode) :
    polygonBivectorArea (prismZeroQuad φ_ext v) = 0 := by
  rw [polygonBivectorArea_four]
  cases v with
  | A | B | C =>
    rw [(prismZeroQuad_diagonals_collinear φ_ext _).1 (by simp)]
    rw [LinearMap.map_smul, bivectorWedge_self, smul_zero, smul_zero]
  | D | E | F =>
    rw [(prismZeroQuad_diagonals_collinear φ_ext _).2 (by simp)]
    rw [LinearMap.map_smul, LinearMap.smul_apply, bivectorWedge_self, smul_zero, smul_zero]

/-- Ordered 4-tuple of structural bars incident to each joint `v : PrismNode`, matching the four
edges `(i, finRotate 4 i)` of `prismZeroQuadNodes v`:
* `A`: `(ab, ae, ad, ca)` (`+ab + ae + ad - ca`)
* `B`: `(bc, bf, be, ab)` (`+bc + bf + be - ab`)
* `C`: `(ca, cd, cf, bc)` (`+ca + cd + cf - bc`)
* `D`: `(de, fd, cd, ad)` (`+de - fd - cd - ad`)
* `E`: `(ef, de, ae, be)` (`+ef - de - ae - be`)
* `F`: `(fd, ef, bf, cf)` (`+fd - ef - bf - cf`). -/
@[expose] def prismPyramidBars : PrismNode → Fin 4 → PrismBar
  | .A => ![.ab, .ae, .ad, .ca]
  | .B => ![.bc, .bf, .be, .ab]
  | .C => ![.ca, .cd, .cf, .bc]
  | .D => ![.de, .fd, .cd, .ad]
  | .E => ![.ef, .de, .ae, .be]
  | .F => ![.fd, .ef, .bf, .cf]

/-- At every joint `v`, the four bars `prismPyramidBars v` are pairwise distinct. -/
theorem prismPyramidBars_injective (v : PrismNode) : Function.Injective (prismPyramidBars v) := by
  intro i j hij
  cases v <;> fin_cases i <;> fin_cases j <;> simp_all [prismPyramidBars]

/-- `prismPyramidBars v` enumerates precisely the four structural bars incident to joint `v`. -/
theorem prismPyramidBars_mem_iff (v : PrismNode) (bar : PrismBar) :
    (∃ i : Fin 4, prismPyramidBars v i = bar) ↔ prismTail bar = v ∨ prismHead bar = v := by
  cases v <;> cases bar <;> decide

private theorem prismZeroQuadNodes_edge_eq (v : PrismNode) (i : Fin 4) :
    if prismTail (prismPyramidBars v i) = v then
      prismZeroQuadNodes v i = prismBarDualNodes (prismPyramidBars v i) 1 ∧
        prismZeroQuadNodes v (finRotate 4 i) = prismBarDualNodes (prismPyramidBars v i) 2
    else
      prismZeroQuadNodes v i = prismBarDualNodes (prismPyramidBars v i) 2 ∧
        prismZeroQuadNodes v (finRotate 4 i) = prismBarDualNodes (prismPyramidBars v i) 1 := by
  cases v <;> fin_cases i <;> decide

private theorem prismZeroQuad_edge_bivector (φ_ext : ℝ) (v : PrismNode) (i : Fin 4) :
    (1 / 2 : ℝ) • bivectorWedge
        (prismZeroQuad φ_ext v i - prismDualLift4D φ_ext .ext)
        (prismZeroQuad φ_ext v (finRotate 4 i) - prismDualLift4D φ_ext .ext) =
      (if prismTail (prismPyramidBars v i) = v then (1 : ℝ) else -1) •
        polygonBivectorArea (prismBarDualTriangle φ_ext (prismPyramidBars v i)) := by
  have h0 : prismBarDualNodes (prismPyramidBars v i) 0 = .ext := by
    cases prismPyramidBars v i <;> rfl
  rw [polygonBivectorArea_three]
  simp only [prismBarDualTriangle_apply, h0]
  have hedge := prismZeroQuadNodes_edge_eq v i
  by_cases htail : prismTail (prismPyramidBars v i) = v
  · simp only [htail, ↓reduceIte, one_smul] at hedge ⊢
    rw [prismZeroQuad_apply, prismZeroQuad_apply, hedge.1, hedge.2]
  · simp only [htail, ↓reduceIte] at hedge ⊢
    rw [prismZeroQuad_apply, prismZeroQuad_apply, hedge.1, hedge.2, bivectorWedge_swap, smul_neg]
    module

/-- **5-faced pyramid closure at every joint `v ∈ {A, B, C, D, E, F}`**: pyramiding the 4 edges
of `prismZeroQuad φ_ext v` to the origin dual node `ext` yields the 4 bar dual triangles incident to
joint `v` (outgoing bars positively oriented, incoming bars reversed). Their signed bivector sum
equals `polygonBivectorArea (prismZeroQuad φ_ext v)`, vanishes identically, and sums to `0` with
the reversed bow-tie base `(prismZeroQuad φ_ext v).reverse`. -/
theorem prism_pyramid_bivector_sum_eq_zero (φ_ext : ℝ) (v : PrismNode) :
    (∑ i : Fin 4,
        let bar := prismPyramidBars v i
        (if prismTail bar = v then (1 : ℝ) else -1) •
          polygonBivectorArea (prismBarDualTriangle φ_ext bar)) =
      polygonBivectorArea (prismZeroQuad φ_ext v) ∧
    (∑ i : Fin 4,
        let bar := prismPyramidBars v i
        (if prismTail bar = v then (1 : ℝ) else -1) •
          polygonBivectorArea (prismBarDualTriangle φ_ext bar)) = 0 ∧
    (∑ i : Fin 4,
        let bar := prismPyramidBars v i
        polygonBivectorArea
          (if prismTail bar = v then prismBarDualTriangle φ_ext bar
           else (prismBarDualTriangle φ_ext bar).reverse)) +
      polygonBivectorArea (prismZeroQuad φ_ext v).reverse = 0 := by
  have h1 :
      (∑ i : Fin 4,
          let bar := prismPyramidBars v i
          (if prismTail bar = v then (1 : ℝ) else -1) •
            polygonBivectorArea (prismBarDualTriangle φ_ext bar)) =
        polygonBivectorArea (prismZeroQuad φ_ext v) := by
    rw [polygonBivectorArea_eq_shoelaceAt (prismDualLift4D φ_ext .ext), Polygon.shoelaceAt_def,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ (prismZeroQuad_edge_bivector φ_ext v i).symm
  have h2 :
      (∑ i : Fin 4,
          let bar := prismPyramidBars v i
          (if prismTail bar = v then (1 : ℝ) else -1) •
            polygonBivectorArea (prismBarDualTriangle φ_ext bar)) = 0 :=
    h1.trans (prismZeroQuad_bivectorArea_eq_zero φ_ext v)
  refine ⟨h1, h2, ?_⟩
  have hrev :
      (∑ i : Fin 4,
          let bar := prismPyramidBars v i
          polygonBivectorArea
            (if prismTail bar = v then prismBarDualTriangle φ_ext bar
             else (prismBarDualTriangle φ_ext bar).reverse)) =
        ∑ i : Fin 4,
          let bar := prismPyramidBars v i
          (if prismTail bar = v then (1 : ℝ) else -1) •
            polygonBivectorArea (prismBarDualTriangle φ_ext bar) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only
    split_ifs
    · module
    · rw [polygonBivectorArea_reverse]; module
  rw [hrev, h2, polygonBivectorArea_reverse, prismZeroQuad_bivectorArea_eq_zero, neg_zero, add_zero]

/-- Equivalent 5-faced pyramid bivector equilibrium expressed as the incidence-weighted sum over
all 12 bars of `prismGraph` at every joint `v : PrismNode`. -/
theorem prism_pyramid_bivector_sum_allBars_eq_zero (φ_ext : ℝ) (v : PrismNode) :
    (∑ bar : PrismBar,
        ((if prismTail bar = v then (1 : ℝ) else 0) -
          (if prismHead bar = v then 1 else 0)) •
          polygonBivectorArea (prismBarDualTriangle φ_ext bar)) = 0 := by
  let S : Finset PrismBar := Finset.univ.image (prismPyramidBars v)
  have hsubset :
      (∑ bar : PrismBar,
          ((if prismTail bar = v then (1 : ℝ) else 0) -
            (if prismHead bar = v then 1 else 0)) •
            polygonBivectorArea (prismBarDualTriangle φ_ext bar)) =
        ∑ bar ∈ S,
          ((if prismTail bar = v then (1 : ℝ) else 0) -
            (if prismHead bar = v then 1 else 0)) •
            polygonBivectorArea (prismBarDualTriangle φ_ext bar) := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun bar _ hnot ↦ ?_).symm
    have hnot_inc : ¬ (prismTail bar = v ∨ prismHead bar = v) := by
      rw [← prismPyramidBars_mem_iff v bar]
      intro ⟨i, hi⟩
      exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
    push Not at hnot_inc
    simp [hnot_inc.1, hnot_inc.2]
  rw [hsubset, Finset.sum_image (fun i _ j _ hij ↦ prismPyramidBars_injective v hij)]
  have hterm :
      (∑ i : Fin 4,
          ((if prismTail (prismPyramidBars v i) = v then (1 : ℝ) else 0) -
            (if prismHead (prismPyramidBars v i) = v then 1 else 0)) •
            polygonBivectorArea (prismBarDualTriangle φ_ext (prismPyramidBars v i))) =
        ∑ i : Fin 4,
          let bar := prismPyramidBars v i
          (if prismTail bar = v then (1 : ℝ) else -1) •
            polygonBivectorArea (prismBarDualTriangle φ_ext bar) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinc := (prismPyramidBars_mem_iff v (prismPyramidBars v i)).mp ⟨i, rfl⟩
    have hne : prismTail (prismPyramidBars v i) ≠ prismHead (prismPyramidBars v i) := by
      cases prismPyramidBars v i <;> decide
    by_cases ht : prismTail (prismPyramidBars v i) = v
    · have hh : prismHead (prismPyramidBars v i) ≠ v := fun hh ↦ hne (ht.trans hh.symm)
      simp [ht, hh]
    · have hh : prismHead (prismPyramidBars v i) = v := hinc.resolve_left ht
      simp [ht, hh]
  rw [hterm]
  exact (prism_pyramid_bivector_sum_eq_zero φ_ext v).2.1

/-- Explicit per-joint expansion of 5-faced pyramid closure across all six joints
`A, B, C, D, E, F`. -/
theorem prism_pyramid_bivector_sum_explicit (φ_ext : ℝ) :
    let tri := prismBarDualTriangle φ_ext
    (polygonBivectorArea (tri .ab) + polygonBivectorArea (tri .ae) +
        polygonBivectorArea (tri .ad) - polygonBivectorArea (tri .ca) = 0) ∧
    (polygonBivectorArea (tri .bc) + polygonBivectorArea (tri .bf) +
        polygonBivectorArea (tri .be) - polygonBivectorArea (tri .ab) = 0) ∧
    (polygonBivectorArea (tri .ca) + polygonBivectorArea (tri .cd) +
        polygonBivectorArea (tri .cf) - polygonBivectorArea (tri .bc) = 0) ∧
    (polygonBivectorArea (tri .de) - polygonBivectorArea (tri .fd) -
        polygonBivectorArea (tri .cd) - polygonBivectorArea (tri .ad) = 0) ∧
    (polygonBivectorArea (tri .ef) - polygonBivectorArea (tri .de) -
        polygonBivectorArea (tri .ae) - polygonBivectorArea (tri .be) = 0) ∧
    (polygonBivectorArea (tri .fd) - polygonBivectorArea (tri .ef) -
        polygonBivectorArea (tri .bf) - polygonBivectorArea (tri .cf) = 0) := by
  intro tri
  have hnode : ∀ v : PrismNode,
      (∑ i : Fin 4,
          let bar := prismPyramidBars v i
          (if prismTail bar = v then (1 : ℝ) else -1) •
            polygonBivectorArea (prismBarDualTriangle φ_ext bar)) = 0 :=
    fun v ↦ (prism_pyramid_bivector_sum_eq_zero φ_ext v).2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hnode .A
    rw [Fin.sum_univ_four] at h
    change (if prismTail .ab = .A then (1 : ℝ) else -1) • polygonBivectorArea (tri .ab) +
      (if prismTail .ae = .A then (1 : ℝ) else -1) • polygonBivectorArea (tri .ae) +
      (if prismTail .ad = .A then (1 : ℝ) else -1) • polygonBivectorArea (tri .ad) +
      (if prismTail .ca = .A then (1 : ℝ) else -1) • polygonBivectorArea (tri .ca) = 0 at h
    simp only [show prismTail .ab = .A from rfl, show prismTail .ae = .A from rfl,
      show prismTail .ad = .A from rfl, show (prismTail .ca = .A) ↔ False from by decide,
      ↓reduceIte] at h
    rw [← h]; module
  · have h := hnode .B
    rw [Fin.sum_univ_four] at h
    change (if prismTail .bc = .B then (1 : ℝ) else -1) • polygonBivectorArea (tri .bc) +
      (if prismTail .bf = .B then (1 : ℝ) else -1) • polygonBivectorArea (tri .bf) +
      (if prismTail .be = .B then (1 : ℝ) else -1) • polygonBivectorArea (tri .be) +
      (if prismTail .ab = .B then (1 : ℝ) else -1) • polygonBivectorArea (tri .ab) = 0 at h
    simp only [show prismTail .bc = .B from rfl, show prismTail .bf = .B from rfl,
      show prismTail .be = .B from rfl, show (prismTail .ab = .B) ↔ False from by decide,
      ↓reduceIte] at h
    rw [← h]; module
  · have h := hnode .C
    rw [Fin.sum_univ_four] at h
    change (if prismTail .ca = .C then (1 : ℝ) else -1) • polygonBivectorArea (tri .ca) +
      (if prismTail .cd = .C then (1 : ℝ) else -1) • polygonBivectorArea (tri .cd) +
      (if prismTail .cf = .C then (1 : ℝ) else -1) • polygonBivectorArea (tri .cf) +
      (if prismTail .bc = .C then (1 : ℝ) else -1) • polygonBivectorArea (tri .bc) = 0 at h
    simp only [show prismTail .ca = .C from rfl, show prismTail .cd = .C from rfl,
      show prismTail .cf = .C from rfl, show (prismTail .bc = .C) ↔ False from by decide,
      ↓reduceIte] at h
    rw [← h]; module
  · have h := hnode .D
    rw [Fin.sum_univ_four] at h
    change (if prismTail .de = .D then (1 : ℝ) else -1) • polygonBivectorArea (tri .de) +
      (if prismTail .fd = .D then (1 : ℝ) else -1) • polygonBivectorArea (tri .fd) +
      (if prismTail .cd = .D then (1 : ℝ) else -1) • polygonBivectorArea (tri .cd) +
      (if prismTail .ad = .D then (1 : ℝ) else -1) • polygonBivectorArea (tri .ad) = 0 at h
    simp only [show prismTail .de = .D from rfl,
      show (prismTail .fd = .D) ↔ False from by decide,
      show (prismTail .cd = .D) ↔ False from by decide,
      show (prismTail .ad = .D) ↔ False from by decide, ↓reduceIte] at h
    rw [← h]; module
  · have h := hnode .E
    rw [Fin.sum_univ_four] at h
    change (if prismTail .ef = .E then (1 : ℝ) else -1) • polygonBivectorArea (tri .ef) +
      (if prismTail .de = .E then (1 : ℝ) else -1) • polygonBivectorArea (tri .de) +
      (if prismTail .ae = .E then (1 : ℝ) else -1) • polygonBivectorArea (tri .ae) +
      (if prismTail .be = .E then (1 : ℝ) else -1) • polygonBivectorArea (tri .be) = 0 at h
    simp only [show prismTail .ef = .E from rfl,
      show (prismTail .de = .E) ↔ False from by decide,
      show (prismTail .ae = .E) ↔ False from by decide,
      show (prismTail .be = .E) ↔ False from by decide, ↓reduceIte] at h
    rw [← h]; module
  · have h := hnode .F
    rw [Fin.sum_univ_four] at h
    change (if prismTail .fd = .F then (1 : ℝ) else -1) • polygonBivectorArea (tri .fd) +
      (if prismTail .ef = .F then (1 : ℝ) else -1) • polygonBivectorArea (tri .ef) +
      (if prismTail .bf = .F then (1 : ℝ) else -1) • polygonBivectorArea (tri .bf) +
      (if prismTail .cf = .F then (1 : ℝ) else -1) • polygonBivectorArea (tri .cf) = 0 at h
    simp only [show prismTail .fd = .F from rfl,
      show (prismTail .ef = .F) ↔ False from by decide,
      show (prismTail .bf = .F) ↔ False from by decide,
      show (prismTail .cf = .F) ↔ False from by decide, ↓reduceIte] at h
    rw [← h]; module

/-- Ordered 4-tuple `(top, abe, ade, cad)` of interior tetrahedron dual nodes forming the ghost
zero-area bow-tie quad `a0` dual to Zero Bar `OA`. -/
@[expose] def prismZeroQuadA0Nodes : Fin 4 → PrismDualNode :=
  prismZeroQuadNodes .A

/-- The 4D bow-tie quad `a0 = (top, abe, ade, cad)` lying in `φ = 0`. -/
@[expose] noncomputable def prismZeroQuadA0 : Polygon (Fin 4 → ℝ) 4 :=
  prismZeroQuad (-1 / 4) .A

@[simp, grind =]
theorem prismZeroQuadA0_apply (i : Fin 4) :
    prismZeroQuadA0 i = prismDualLift4D (-1 / 4) (prismZeroQuadA0Nodes i) := rfl

/-- All 4 vertices of `prismZeroQuadA0` are pairwise distinct. -/
theorem prismZeroQuadA0_vertices_injective : Function.Injective prismZeroQuadA0.vertices :=
  prismZeroQuad_vertices_injective (-1 / 4) .A

/-- Every vertex of `prismZeroQuadA0` has zero fourth stress coordinate (`φ = 0`). -/
theorem prismZeroQuadA0_stressCoord_eq_zero (i : Fin 4) :
    stressCoord (prismZeroQuadA0 i) = 0 :=
  prismZeroQuad_stressCoord_eq_zero (-1 / 4) .A i

/-- All 4 vertices of `prismZeroQuadA0` lie in the plane `g ⬝ᵥ prismPos A = 1 / 4` normal to the
central Zero Bar `OA`, so every edge of `prismZeroQuadA0` is orthogonal to `prismPos A`. -/
theorem prismZeroQuadA0_dot_posA (i : Fin 4) :
    proj3D (prismZeroQuadA0 i) ⬝ᵥ prismPos ⟨.A, Set.mem_univ _⟩ = 1 / 4 ∧
      ∀ j : Fin 4,
        (proj3D (prismZeroQuadA0 i) - proj3D (prismZeroQuadA0 j)) ⬝ᵥ
          prismPos ⟨.A, Set.mem_univ _⟩ = 0 :=
  prismZeroQuad_dot_pos (-1 / 4) .A i

/-- **Zero bivector area of the ghost bow-tie quad `a0`**: its two diagonals `ade - top = (0,1,0,0)`
and `cad - abe = (0,-√3,0,0)` are collinear along the `y`-axis, so `polygonBivectorArea` vanishes
identically. -/
theorem prismZeroQuadA0_bivectorArea_eq_zero :
    polygonBivectorArea prismZeroQuadA0 = 0 :=
  prismZeroQuad_bivectorArea_eq_zero (-1 / 4) .A

/-- **Node `A` 5-faced pyramid closure**: pyramiding the 4 edges of `prismZeroQuadA0` to the origin
dual node `ext` yields the 4 bar dual triangles incident to node `A` (`ab, ae, ad` outgoing, `ca`
incoming). Their oriented bivector areas equal `polygonBivectorArea prismZeroQuadA0` and hence sum
to `0` (`= -polygonBivectorArea prismZeroQuadA0.reverse`). -/
theorem prism_nodeA_pyramid_bivector_sum_eq_zero (φ_ext : ℝ) :
    polygonBivectorArea (prismBarDualTriangle φ_ext .ab) +
        polygonBivectorArea (prismBarDualTriangle φ_ext .ae) +
        polygonBivectorArea (prismBarDualTriangle φ_ext .ad) -
        polygonBivectorArea (prismBarDualTriangle φ_ext .ca) =
      polygonBivectorArea prismZeroQuadA0 ∧
    polygonBivectorArea (prismBarDualTriangle φ_ext .ab) +
        polygonBivectorArea (prismBarDualTriangle φ_ext .ae) +
        polygonBivectorArea (prismBarDualTriangle φ_ext .ad) -
        polygonBivectorArea (prismBarDualTriangle φ_ext .ca) = 0 ∧
    polygonBivectorArea (prismBarDualTriangle φ_ext .ab) +
        polygonBivectorArea (prismBarDualTriangle φ_ext .ae) +
        polygonBivectorArea (prismBarDualTriangle φ_ext .ad) +
        polygonBivectorArea (prismBarDualTriangle φ_ext .ca).reverse +
        polygonBivectorArea prismZeroQuadA0.reverse = 0 := by
  obtain ⟨h1, h2, h3⟩ := prism_pyramid_bivector_sum_eq_zero φ_ext .A
  rw [Fin.sum_univ_four] at h1 h2 h3
  simp only [Fin.isValue, prismPyramidBars, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h1 h2 h3
  change (if prismTail .ab = .A then (1 : ℝ) else -1) • _ +
    (if prismTail .ae = .A then (1 : ℝ) else -1) • _ +
    (if prismTail .ad = .A then (1 : ℝ) else -1) • _ +
    (if prismTail .ca = .A then (1 : ℝ) else -1) • _ = _ at h1 h2
  change polygonBivectorArea (if prismTail .ab = .A then _ else _) +
    polygonBivectorArea (if prismTail .ae = .A then _ else _) +
    polygonBivectorArea (if prismTail .ad = .A then _ else _) +
    polygonBivectorArea (if prismTail .ca = .A then _ else _) + _ = 0 at h3
  simp only [show prismTail .ab = .A from rfl, show prismTail .ae = .A from rfl,
    show prismTail .ad = .A from rfl, show (prismTail .ca = .A) ↔ False from by decide,
    ↓reduceIte] at h1 h2 h3
  have h1' :
      polygonBivectorArea (prismBarDualTriangle φ_ext .ab) +
          polygonBivectorArea (prismBarDualTriangle φ_ext .ae) +
          polygonBivectorArea (prismBarDualTriangle φ_ext .ad) -
          polygonBivectorArea (prismBarDualTriangle φ_ext .ca) =
        polygonBivectorArea prismZeroQuadA0 := by
    rw [prismZeroQuadA0, ← prismZeroQuad_eq_of_real φ_ext (-1 / 4) .A, ← h1]
    module
  have h2' :
      polygonBivectorArea (prismBarDualTriangle φ_ext .ab) +
          polygonBivectorArea (prismBarDualTriangle φ_ext .ae) +
          polygonBivectorArea (prismBarDualTriangle φ_ext .ad) -
          polygonBivectorArea (prismBarDualTriangle φ_ext .ca) = 0 := by
    rw [← h2]; module
  have h3' :
      polygonBivectorArea (prismBarDualTriangle φ_ext .ab) +
          polygonBivectorArea (prismBarDualTriangle φ_ext .ae) +
          polygonBivectorArea (prismBarDualTriangle φ_ext .ad) +
          polygonBivectorArea (prismBarDualTriangle φ_ext .ca).reverse +
          polygonBivectorArea prismZeroQuadA0.reverse = 0 := by
    rw [prismZeroQuadA0, ← prismZeroQuad_eq_of_real φ_ext (-1 / 4) .A]
    simpa [add_assoc] using h3
  exact ⟨h1', h2', h3'⟩

end ZeroQuadsAndPyramids

/-! ### 2. Purely 3D (`h = 0`) Impossibility for Axial-Only Dual Loops -/

section Impossibility3D

private theorem prismTail_eq_df (bar : PrismBar) :
    prismTail bar = match bar with
      | .ab => .A | .bc => .B | .ca => .C
      | .de => .D | .ef => .E | .fd => .F
      | .ad => .A | .be => .B | .cf => .C
      | .ae => .A | .bf => .B | .cd => .C := by
  cases bar <;> rfl

private theorem prismHead_eq_df (bar : PrismBar) :
    prismHead bar = match bar with
      | .ab => .B | .bc => .C | .ca => .A
      | .de => .E | .ef => .F | .fd => .D
      | .ad => .D | .be => .E | .cf => .F
      | .ae => .E | .bf => .F | .cd => .D := by
  cases bar <;> rfl

/-- Every structural bar of `prismPos` misses the origin `(0, 0, 0) ∈ ℝ³`. -/
theorem prismPos_zero_notMem_bar_affineSpan (e : prismGraph.edgeSet) :
    (0 : Fin 3 → ℝ) ∉
      affineSpan ℝ ({prismPos (prismOrientation.tail e),
        prismPos (prismOrientation.head e)} : Set (Fin 3 → ℝ)) := by
  rcases e with ⟨bar, _⟩
  intro h0
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h0
  rw [AffineMap.lineMap_apply_module'] at hr
  have hx := congrFun hr 0
  have hy := congrFun hr 1
  have hz := congrFun hr 2
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hspos : Real.sqrt 3 > 0 := Real.sqrt_pos.mpr (by norm_num)
  cases bar <;>
    simp only [prismOrientation_tail, prismOrientation_head, prismTail_eq_df, prismHead_eq_df,
      prismPos_A, prismPos_B, prismPos_C, prismPos_D, prismPos_E, prismPos_F,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply] at hx hy hz
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · nlinarith [hspos]
  · linarith
  · linarith
  · linarith
  · nlinarith [hsq]

/-- **Purely 3D (`h = 0`) impossibility on `prismPos`**: for any nonzero purely axial self-stress
`ω : AxialSelfStress prismPos prismOrientation` (`ω ≠ 0`) and any family of purely 3D polygons
(`stressCoord = 0`) whose 3D force projections match the axial bar forces of `ω`, every bar carries
a strictly nonzero internal bending/torsional moment (`polygonInternalMomentAt ≠ 0`). -/
theorem prism_no_3D_dual_polygons_for_axialSelfStress {n : ℕ}
    {ω : AxialSelfStress prismPos prismOrientation} (hω : ω ≠ 0)
    (poly : prismGraph.edgeSet → Polygon (Fin 4 → ℝ) n)
    (h3D : ∀ (e : prismGraph.edgeSet) (i : Fin n), stressCoord (poly e i) = 0)
    (hF : ∀ e : prismGraph.edgeSet,
      polygonForce (poly e) =
        ω.1 e • (prismPos (prismOrientation.head e) - prismPos (prismOrientation.tail e))) :
    ∀ e : prismGraph.edgeSet,
      polygonInternalMomentAt (poly e) (prismPos (prismOrientation.tail e)) ≠ 0 := by
  have hall_ne : ∀ e : prismGraph.edgeSet, ω.1 e ≠ 0 :=
    (finrank_axialSelfStress_eq_one_of_ne_zero prismGraph_connected prism_isFourValent hω).2
  intro e
  exact polygonInternalMomentAt_ne_zero_of_stressCoord_eq_zero
    (prismPos_head_ne_tail e).symm
    (prismPos_zero_notMem_bar_affineSpan e)
    (h3D e)
    (hF e)
    (hall_ne e)

end Impossibility3D

end Papers.arxiv_2603_12093
