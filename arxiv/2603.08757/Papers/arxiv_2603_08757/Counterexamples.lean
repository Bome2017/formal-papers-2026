module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna B. Romanowska, Jonathan D. H. Smith,
   Anna Zamojska-Dzienio, "On the intrinsic geometry of polyhedra: Convex polygon coordinates",
   arXiv:2603.08757, https://arxiv.org/abs/2603.08757v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08757.HexagonTables

import Mathlib.Tactic.NormNum

/-!
# Statement Discrepancy Counterexamples and Intended-Domain Non-Vacuity

Compiling counterexamples on genuine strictly positively convex polygons for the two minor
statement discrepancies documented in `README.md#formalization-notes`, together with joint
intended-domain non-vacuity checks witnessing all headline theorems simultaneously on the worked
quadrilateral and hexagon of Romanowska, Smith, and Zamojska-Dzienio (`arXiv:2603.08757v1`).

## Main declarations

* `Papers.arxiv_2603_08757.quadOriginCounterexampleKernel`,
  `Papers.arxiv_2603_08757.quadOriginCounterexample_linear_precision`,
  `Papers.arxiv_2603_08757.quadOriginCounterexample_not_partitionOfUnity`:
  compiling counterexample on `quadPoly` (which contains the origin `(0, 0)` as vertex `0`)
  showing that ambient vector linear precision $\sum_{v \in V} p(a, v) v = a$ with weights in
  $[0, 1]$ does not imply partition of unity $\sum_{v \in V} p(a, v) = 1$ without the intrinsic
  barycentric combination reading or an affine hyperplane lift.
* `Papers.arxiv_2603_08757.quadEmptyOdotCounterexample`:
  compiling counterexample on `quadPoly` and `quadDecompDiag02` showing that the invariance
  identity for `regionOdot` when `a` lies in every region of `insert τ S` requires `S.Nonempty`
  (failing at `S = ∅`, where the LHS equals `1` and the RHS equals `0`).
* `Papers.arxiv_2603_08757.intendedDomain_nonvacuity_quad`,
  `Papers.arxiv_2603_08757.intendedDomain_nonvacuity_hex`:
  joint intended-domain witnesses showing all headline coordinate-system, chordal, cartographic,
  parsing-tree, dual-graph, and binary-code hypotheses are simultaneously satisfied on `quadPoly`
  and `hexPoly`, with strictly distinct chordal and cartographic coordinate systems.

## Source correspondence

* `arXiv:2603.08757v1` (`BACPCem_4.tex`):
  - `\label{L:BPimpPO1}`, `\label{R:PolCoSys}`(a): `quadOriginCounterexampleKernel`,
    `quadOriginCounterexample_linear_precision`, `quadOriginCounterexample_not_partitionOfUnity`.
  - `\label{L:RcStOdot}`(c): `quadEmptyOdotCounterexample`.
  - `\label{T:PolCoSys}`, `\label{SSS:MoSamCom}`:
    `intendedDomain_nonvacuity_quad`, `intendedDomain_nonvacuity_hex`.

## Formalization Notes

* Provides compiling counterexamples for the two statement discrepancies recorded in
  `README.md#formalization-notes` (`\label{L:BPimpPO1}` under ambient vector-space sums with
  `0 ∈ Π`, and `\label{L:RcStOdot}`(c) at `S = ∅`).
-/

public section

namespace Papers.arxiv_2603_08757

open EuclideanGeometry Finset
open scoped EuclideanGeometry

/-! ### Counterexample for Ambient-Vector Linear Precision at the Origin -/

/-- Kernel function on `quadPoly.hull ℝ` agreeing with the chordal coordinates of
`quadDecompDiag02` away from vertex `0 = (0, 0)` and taking value `0` on all vertices at `(0, 0)`.
Because `quadPoly 0 = 0`, it satisfies ambient vector linear precision everywhere while failing
partition of unity at `quadPoly 0`. -/
noncomputable def quadOriginCounterexampleKernel : KernelFun (quadPoly.hull ℝ) (Fin 4) := by
  classical
  exact fun x ↦
    if x.1.1 = quadPoly 0 then 0
    else chordalCoord quadPoly isStrictlyPosConvex_quadPoly quadDecompDiag02 x.2 x.1

/-- Definitional unfolding of `quadOriginCounterexampleKernel`. -/
theorem quadOriginCounterexampleKernel_def :
    quadOriginCounterexampleKernel = fun x ↦
      by
        classical
        exact if x.1.1 = quadPoly 0 then 0
          else chordalCoord quadPoly isStrictlyPosConvex_quadPoly quadDecompDiag02 x.2 x.1 := by
  rfl

/-- `quadOriginCounterexampleKernel` satisfies ambient vector linear precision
$\sum_{i} p(a, i) \mathbf{v}_i = a$ at every point `a` of `quadPoly.hull ℝ`. -/
theorem quadOriginCounterexample_linear_precision (a : quadPoly.hull ℝ) :
    ∑ i : Fin 4, (quadOriginCounterexampleKernel (a, i) : ℝ) • quadPoly i = a.1 := by
  classical
  rw [quadOriginCounterexampleKernel_def]
  by_cases ha : a.1 = quadPoly 0
  · simp only [ha, ↓reduceIte, Set.Icc.coe_zero, zero_smul, Finset.sum_const_zero]
    rw [quadPoly_zero]; ext i; fin_cases i <;> rfl
  · simp only [ha, ↓reduceIte]
    exact chordalCoord_linear_precision quadPoly isStrictlyPosConvex_quadPoly quadDecompDiag02 a

/-- `quadOriginCounterexampleKernel` fails partition of unity at vertex `0 = (0, 0)`, since all
four weights vanish there. -/
theorem quadOriginCounterexample_not_partitionOfUnity :
    ¬ IsPartitionOfUnity quadOriginCounterexampleKernel := by
  classical
  intro hpu
  have h0 := isPartitionOfUnity_iff.mp hpu ⟨quadPoly 0, quadPoly.apply_mem_hull ℝ 0⟩
  rw [quadOriginCounterexampleKernel_def] at h0
  simp at h0

/-! ### Counterexample for Empty-Subset Case of Recursive Region Product -/

/-- On `quadPoly` and `quadDecompDiag02`, for `S = ∅`, `τ = (0, 1, 2) ∈ quadDecompDiag02.regions`,
and `a = quadPoly 0`, the condition `∀ ρ ∈ insert τ S, a ∈ ρ.1.subHull quadPoly` holds, yet
`regionOdot` at `insert τ S` equals `1` whereas `regionOdot` at `S` equals `0`. This witnesses the
necessity of `S.Nonempty` in `regionOdot_insert_eq_of_forall_mem`. -/
theorem quadEmptyOdotCounterexample :
    ∃ (τ : ↥quadDecompDiag02.regions) (a : quadPoly.hull ℝ),
      (∀ ρ ∈ insert τ (∅ : Finset ↥quadDecompDiag02.regions), a ∈ ρ.1.subHull quadPoly) ∧
      regionOdot quadPoly isStrictlyPosConvex_quadPoly quadDecompDiag02 0
          (insert τ (∅ : Finset ↥quadDecompDiag02.regions)) a ≠
        regionOdot quadPoly isStrictlyPosConvex_quadPoly quadDecompDiag02 0 ∅ a := by
  let τ0 : OrientedRegion 4 := OrientedRegion.mk' 0 1 2 (by decide) (by decide)
  have hτ0 : τ0 ∈ quadDecompDiag02.regions := by
    rw [regions_quadDecompDiag02]; exact mem_insert_self _ _
  let τ : ↥quadDecompDiag02.regions := ⟨τ0, hτ0⟩
  let a : quadPoly.hull ℝ := ⟨quadPoly 0, quadPoly.apply_mem_hull ℝ 0⟩
  refine ⟨τ, a, ?_, ?_⟩
  · intro ρ hρ
    simp only [mem_insert, notMem_empty, or_false] at hρ
    subst hρ
    exact (τ0.mem_subHull_iff quadPoly).mpr
      ((vertex_mem_region_hull_iff isStrictlyPosConvex_quadPoly τ0 0).mpr (by simp [τ0]))
  · have hv : (0 : Fin 4) ∈ τ.1.vertFinset := by simp [τ, τ0]
    have h1 := regionOdot_singleton_vertex_eq_one quadPoly isStrictlyPosConvex_quadPoly
      quadDecompDiag02 0 hv
    have h0 := congrFun (regionOdot_empty quadPoly isStrictlyPosConvex_quadPoly
      quadDecompDiag02 0) a
    change regionOdot quadPoly isStrictlyPosConvex_quadPoly quadDecompDiag02 0 {τ} a ≠
      regionOdot quadPoly isStrictlyPosConvex_quadPoly quadDecompDiag02 0 ∅ a
    rw [h1, h0]
    exact one_ne_zero

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

/-- Joint intended-domain witness on the concrete strictly positively convex quadrilateral
`quadPoly`: `chordalCoord` and `cartographicCoord` both belong to `coordSystemSubalgebra`, are
strictly distinct coordinate systems, and `quadPoly.hull ℝ` decomposes into `2` oriented regions
with injective binary chord codes and `Fintype.card (ChordalDecomposition 4) = catalan 2`. -/
theorem intendedDomain_nonvacuity_quad :
    quadPoly.IsStrictlyPosConvex stdPlaneOrientation ∧
    (@IsCoordSystem (quadPoly.hull ℝ) (Fin 4) _
      (Convex.toBarycentricAlgebra (quadPoly.convex_hull ℝ))
      (fun v ↦ ⟨quadPoly v, quadPoly.apply_mem_hull ℝ v⟩)
      (chordalCoord quadPoly isStrictlyPosConvex_quadPoly quadDecompDiag02)) ∧
    (@IsCoordSystem (quadPoly.hull ℝ) (Fin 4) _
      (Convex.toBarycentricAlgebra (quadPoly.convex_hull ℝ))
      (fun v ↦ ⟨quadPoly v, quadPoly.apply_mem_hull ℝ v⟩)
      (cartographicCoord quadPoly isStrictlyPosConvex_quadPoly quadDecompDiag02)) ∧
    chordalCoord quadPoly isStrictlyPosConvex_quadPoly quadDecompDiag02 ≠
      cartographicCoord quadPoly isStrictlyPosConvex_quadPoly quadDecompDiag02 ∧
    quadDecompDiag02.regions.card = 2 ∧
    Fintype.card (ChordalDecomposition 4) = catalan 2 ∧
    Function.Injective (regionChordCode quadPoly quadDecompDiag02) := by
  refine ⟨isStrictlyPosConvex_quadPoly,
    chordalCoord_isCoordSystem quadPoly isStrictlyPosConvex_quadPoly quadDecompDiag02,
    cartographicCoord_isCoordSystem quadPoly isStrictlyPosConvex_quadPoly quadDecompDiag02,
    ?_,
    quadDecompDiag02.card_regions (by omega),
    card_chordalDecomposition (by omega),
    regionChordCode_injective isStrictlyPosConvex_quadPoly quadDecompDiag02⟩
  intro heq
  have hval := congrArg (fun f ↦ (f 0 quadPointA : ℝ)) heq
  rw [coe_chordalCoord_quadPointA_diag02, coe_cartographicCoord_quadPointA] at hval
  norm_num at hval

/-- Joint intended-domain witness on the concrete strictly positively convex hexagon `hexPoly`:
`chordalCoord` and `cartographicCoord` for `hexDecompCentral` are strictly distinct coordinate
systems in `coordSystemSubalgebra`, `hexDecompCentral.regions` has cardinality `4`,
`Fintype.card (ChordalDecomposition 6) = catalan 4`, and `regionChordCode` is injective. -/
theorem intendedDomain_nonvacuity_hex :
    hexPoly.IsStrictlyPosConvex stdPlaneOrientation ∧
    (@IsCoordSystem (hexPoly.hull ℝ) (Fin 6) _
      (Convex.toBarycentricAlgebra (hexPoly.convex_hull ℝ))
      (fun v ↦ ⟨hexPoly v, hexPoly.apply_mem_hull ℝ v⟩)
      (chordalCoord hexPoly isStrictlyPosConvex_hexPoly hexDecompCentral)) ∧
    (@IsCoordSystem (hexPoly.hull ℝ) (Fin 6) _
      (Convex.toBarycentricAlgebra (hexPoly.convex_hull ℝ))
      (fun v ↦ ⟨hexPoly v, hexPoly.apply_mem_hull ℝ v⟩)
      (cartographicCoord hexPoly isStrictlyPosConvex_hexPoly hexDecompCentral)) ∧
    chordalCoord hexPoly isStrictlyPosConvex_hexPoly hexDecompCentral ≠
      cartographicCoord hexPoly isStrictlyPosConvex_hexPoly hexDecompCentral ∧
    hexDecompCentral.regions.card = 4 ∧
    Fintype.card (ChordalDecomposition 6) = catalan 4 ∧
    Function.Injective (regionChordCode hexPoly hexDecompCentral) := by
  refine ⟨isStrictlyPosConvex_hexPoly,
    chordalCoord_isCoordSystem hexPoly isStrictlyPosConvex_hexPoly hexDecompCentral,
    cartographicCoord_isCoordSystem hexPoly isStrictlyPosConvex_hexPoly hexDecompCentral,
    ?_,
    hexDecompCentral.card_regions (by omega),
    card_chordalDecomposition (by omega),
    regionChordCode_injective isStrictlyPosConvex_hexPoly hexDecompCentral⟩
  intro heq
  have hval := congrArg (fun f ↦ (f 0 hexPointC : ℝ)) heq
  rw [coe_chordalCoord_hexPointC_central, coe_cartographicCoord_hexPointC_central] at hval
  norm_num at hval

end Papers.arxiv_2603_08757

end
