module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Saugata Basu, Hamidreza Amini Khorasgani,
Hemanta K. Maji, and Hai H. Nguyen, "Solving polynomial inequalities over spaces of convex sets and
applications", arXiv:2608.07794 (v1), https://arxiv.org/abs/2608.07794v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_07794.GaussianElimination
public import Papers.arxiv_2608_07794.GoodClosure
public import Papers.arxiv_2608_07794.WitnessTrees

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Good Closure Main Theorems, Semialgebraic Fiber Reconstruction, and Benchmarks

Good-closure and hemihedral solutions of set inequality systems, the semialgebraic
fiber-interpolation engine for reconstructing lamination hulls from finitely fine base grids, and
the hyperbolic-paraboloid non-semilinearity and $2 \times 2$ upper-triangular matrix benchmarks.

## Main declarations

- `Convex.smallestSol_mem_of_hasGoodClosure`, `Convex.smallestSol_fin_mem_of_hasGoodClosure`,
  `Convex.EffectiveGoodClosure.solveSystemDesc`,
  `Convex.EffectiveGoodClosure.realize_solveSystemDesc`: closure of smallest solutions under
  `HasGoodClosure` and constructive description solver (`thm:hemihedra`).
- `Convex.isHemihedron_smallestSol_of_hemihedraUnionFamily`, `Convex.solveSystemHemihedraDesc`,
  `Convex.realizeSet_solveSystemHemihedraDesc`, `Convex.isSemilinear_smallestSol_of_singletons`,
  `Convex.isSemialgebraicSet_smallestSol_of_singletons`: hemihedral and semi-linear solvability
  for finite unions of hemihedra and coordinate-free singleton assignments (`cor:hemihedra`).
- `Lamination.isSemialgebraicSet_griddedLocus_of_fibers`,
  `Lamination.isSemialgebraicSet_hull_inter_nonGridCoords_of_fibers`,
  `Lamination.isSemialgebraicSet_hull_of_fibers`, `Lamination.exists_isQF_hull_of_fibers`:
  semialgebraic reconstruction of `Lamination.hull` from base fibers over a sufficiently fine
  grid (`subsec:interpolation`).
- `Lamination.hyperbolicSeed`, `Lamination.hyperbolicDecomp`, `Lamination.iter_two_hyperbolicSeed`,
  `Lamination.hull_hyperbolicSeed`, `Lamination.not_isSemilinear_hull_hyperbolicSeed`:
  hyperbolic-paraboloid non-semilinear lamination hull witness (`rem:obs2`).
- `Lamination.upperTriangularMat2`, `Lamination.upperTriangularDecomp`,
  `Lamination.finrank_upperTriangularDecomp_W`, `Lamination.sub_mem_admissibleDirs_iff_det_eq_zero`:
  rank-one directions of $2 \times 2$ upper-triangular matrices.

## Source correspondence

- `arxiv-intro.tex` (`arXiv:2608.07794v1`):
  - `\label{thm:hemihedra}` (lines 484–498): `Convex.smallestSol_mem_of_hasGoodClosure`,
    `Convex.smallestSol_fin_mem_of_hasGoodClosure`,
    `Convex.EffectiveGoodClosure.solveSystemDesc`,
    `Convex.EffectiveGoodClosure.realize_solveSystemDesc`.
  - `\label{cor:hemihedra}` (lines 503–513):
    `Convex.isHemihedron_smallestSol_of_hemihedraUnionFamily`, `Convex.solveSystemHemihedraDesc`,
    `Convex.realizeSet_solveSystemHemihedraDesc`, `Convex.isSemilinear_smallestSol_of_singletons`,
    `Convex.isSemialgebraicSet_smallestSol_of_singletons`.
  - Lines 649–665 ($2 \times 2$ upper-triangular matrices): `Lamination.upperTriangularMat2`,
    `Lamination.upperTriangularDecomp`, `Lamination.finrank_upperTriangularDecomp_W`,
    `Lamination.sub_mem_admissibleDirs_iff_det_eq_zero`.
  - `\label{rem:obs2}` (lines 703–721): `Lamination.hyperbolicSeed`,
    `Lamination.hyperbolicDecomp`, `Lamination.iter_two_hyperbolicSeed`,
    `Lamination.hull_hyperbolicSeed`, `Lamination.not_isSemilinear_hull_hyperbolicSeed`.
- `arxiv-laminar.tex` (`arXiv:2608.07794v1`):
  - `\label{subsec:interpolation}` (`\label{prop:struc}`, lines 999–1099):
    `Lamination.isSemialgebraicSet_griddedLocus_of_fibers`,
    `Lamination.isSemialgebraicSet_hull_inter_nonGridCoords_of_fibers`,
    `Lamination.isSemialgebraicSet_hull_of_fibers`, `Lamination.exists_isQF_hull_of_fibers`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07794
open Set Finset _root_.Convex
open scoped Pointwise

/-! ### 1. Good-Closure and Hemihedral Solutions of Set Inequality Systems -/

namespace Convex

section MainTheoremOne

variable {V Ω_v Ω_p : Type*} [AddCommGroup V] [Module ℝ V] [Fintype Ω_v] [Fintype Ω_p]

/-- If `ℬ` has the good closure property and `P p ∈ ℬ` for every parameter `p : Ω_p`, then every
coordinate `(smallestSol I P v : Set V)` lies in `ℬ`. -/
theorem smallestSol_mem_of_hasGoodClosure {ℬ : Set (Set V)} (hℬ : HasGoodClosure ℬ)
    (I : IneqSystem Ω_v Ω_p) {P : Ω_p → Set V} (hP : ∀ p, P p ∈ ℬ) (v : Ω_v) :
    ((smallestSol I P v : ConvexSubset V) : Set V) ∈ ℬ := by
  rw [smallestSol_eq_convexHull_evalPoly_gaussianElimSystem I P v]
  exact hℬ.convexHull_evalPoly_empty_mem hP (gaussianElimSystem I v)

/-- Finite-index specialization of `Convex.smallestSol_mem_of_hasGoodClosure` to `Fin n`. -/
theorem smallestSol_fin_mem_of_hasGoodClosure {n : ℕ} {ℬ : Set (Set V)} (hℬ : HasGoodClosure ℬ)
    (I : IneqSystem (Fin n) Ω_p) {P : Ω_p → Set V} (hP : ∀ p, P p ∈ ℬ) (j : Fin n) :
    ((smallestSol I P j : ConvexSubset V) : Set V) ∈ ℬ :=
  smallestSol_mem_of_hasGoodClosure hℬ I hP j

/-- Constructive solver computing a `Desc`-description of each coordinate of `smallestSol`
for any `EffectiveGoodClosure` algebra. -/
noncomputable def EffectiveGoodClosure.solveSystemDesc {ℬ : Set (Set V)} {Desc : Type*}
    {realize : Desc → Set V} (E : EffectiveGoodClosure ℬ Desc realize)
    (I : IneqSystem Ω_v Ω_p) (Pdesc : Ω_p → Desc) : Ω_v → Desc :=
  fun v ↦ E.convEvalPolyDesc (gaussianElimSystem I v) Pdesc

/-- Soundness of `EffectiveGoodClosure.solveSystemDesc`: each output description realizes to
`((smallestSol I (realize ∘ Pdesc) v : ConvexSubset V) : Set V)`. -/
theorem EffectiveGoodClosure.realize_solveSystemDesc {ℬ : Set (Set V)} {Desc : Type*}
    {realize : Desc → Set V} (E : EffectiveGoodClosure ℬ Desc realize)
    (I : IneqSystem Ω_v Ω_p) (Pdesc : Ω_p → Desc) (v : Ω_v) :
    realize (E.solveSystemDesc I Pdesc v) =
      ((smallestSol I (realize ∘ Pdesc) v : ConvexSubset V) : Set V) := by
  rw [EffectiveGoodClosure.solveSystemDesc, E.realize_convEvalPolyDesc,
    smallestSol_eq_convexHull_evalPoly_gaussianElimSystem]

/-- Output quantifier-free ordered-ring formulas (`rem:BSS`) produced by
`EffectiveGoodClosure.solveSystemDesc` for each coordinate of `smallestSol`. -/
noncomputable def EffectiveGoodClosure.solveSystemQFFormula {ℬ : Set (Set V)} {Desc : Type*}
    {realize : Desc → Set V} (E : EffectiveGoodClosure ℬ Desc realize)
    (I : IneqSystem Ω_v Ω_p) (Pdesc : Ω_p → Desc) : Ω_v → RealQFFormula E.dim :=
  fun v ↦ E.toQFFormula (E.solveSystemDesc I Pdesc v)

/-- Soundness of `EffectiveGoodClosure.solveSystemQFFormula`: under `E.coord`, each output
quantifier-free ordered-ring formula defines the corresponding coordinate of `smallestSol`. -/
theorem EffectiveGoodClosure.realizeSet_solveSystemQFFormula {ℬ : Set (Set V)} {Desc : Type*}
    {realize : Desc → Set V} (E : EffectiveGoodClosure ℬ Desc realize)
    (I : IneqSystem Ω_v Ω_p) (Pdesc : Ω_p → Desc) (v : Ω_v) :
    (E.solveSystemQFFormula I Pdesc v).realizeSet =
      E.coord '' ((smallestSol I (realize ∘ Pdesc) v : ConvexSubset V) : Set V) := by
  rw [EffectiveGoodClosure.solveSystemQFFormula, E.realizeSet_toQFFormula,
    E.realize_solveSystemDesc]

end MainTheoremOne

section CorollaryOne

/-- In a finite-dimensional real normed space, if every parameter `P p` is a finite union of
hemihedra (`P p ∈ hemihedraUnionFamily V`), then every coordinate `(smallestSol I P v : Set V)` is a
hemihedron. -/
theorem isHemihedron_smallestSol_of_hemihedraUnionFamily {V Ω_v Ω_p : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Fintype Ω_v] [Fintype Ω_p] (I : IneqSystem Ω_v Ω_p) {P : Ω_p → Set V}
    (hP : ∀ p, P p ∈ hemihedraUnionFamily V) (v : Ω_v) :
    IsHemihedron ((smallestSol I P v : ConvexSubset V) : Set V) := by
  have hmem := smallestSol_mem_of_hasGoodClosure
    (hasGoodClosure_hemihedraUnionFamily (V := V)) I hP v
  obtain ⟨hb, hsemi⟩ := mem_hemihedraUnionFamily_iff.mp hmem
  exact isHemihedron_iff_isBounded_convex_isSemilinear.mpr
    ⟨hb, (smallestSol I P v).convex, hsemi⟩

/-- Constructive quantifier-free semi-linear description solver for `hemihedraUnionFamily` on
`Fin d → ℝ`. -/
noncomputable def solveSystemHemihedraDesc (d : ℕ) {Ω_v Ω_p : Type*} [Fintype Ω_v] [Fintype Ω_p]
    (I : IneqSystem Ω_v Ω_p) (Pdesc : Ω_p → BoundedQFAffineFormula d) :
    Ω_v → BoundedQFAffineFormula d :=
  (effectiveGoodClosureHemihedra d).solveSystemDesc I Pdesc

/-- Soundness of `Convex.solveSystemHemihedraDesc`: each produced bounded quantifier-free affine
formula defines the corresponding coordinate of `smallestSol` and is a hemihedron. -/
theorem realizeSet_solveSystemHemihedraDesc (d : ℕ) {Ω_v Ω_p : Type*} [Fintype Ω_v] [Fintype Ω_p]
    (I : IneqSystem Ω_v Ω_p) (Pdesc : Ω_p → BoundedQFAffineFormula d) (v : Ω_v) :
    (solveSystemHemihedraDesc d I Pdesc v).1.realizeSet =
      ((smallestSol I (fun p ↦ (Pdesc p).1.realizeSet) v : ConvexSubset (Fin d → ℝ)) :
        Set (Fin d → ℝ)) ∧
      IsHemihedron (solveSystemHemihedraDesc d I Pdesc v).1.realizeSet := by
  have heq : (solveSystemHemihedraDesc d I Pdesc v).1.realizeSet =
      ((smallestSol I (fun p ↦ (Pdesc p).1.realizeSet) v : ConvexSubset (Fin d → ℝ)) :
        Set (Fin d → ℝ)) :=
    (effectiveGoodClosureHemihedra d).realize_solveSystemDesc I Pdesc v
  refine ⟨heq, ?_⟩; rw [heq]
  exact isHemihedron_smallestSol_of_hemihedraUnionFamily I
    (fun p ↦ (effectiveGoodClosureHemihedra d).realize_mem (Pdesc p)) v

section LinearTransport

private lemma image_sum_smul {V W ι : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (e : V ≃ₗ[ℝ] W) (s : Finset ι) (c : ι → ℝ)
    (A : ι → Set V) : e '' (∑ i ∈ s, c i • A i) = ∑ i ∈ s, c i • (e '' A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext y; simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    ext y; simp only [Set.mem_image, Set.mem_add, Set.mem_smul_set]; constructor
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, z, hz, rfl⟩, rfl⟩
      exact ⟨c i • e a, ⟨e a, ⟨a, ha, rfl⟩, rfl⟩, e z, ⟨z, hz, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨c i • a + z, ⟨c i • a, ⟨a, ha, rfl⟩, z, hz, rfl⟩, by simp⟩

private lemma evalCL_image_linearEquiv {V W Ω_v Ω_p : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [Fintype Ω_v] [Fintype Ω_p] (e : V ≃ₗ[ℝ] W)
    (E : FormalCL Ω_v Ω_p) (X : Ω_v → Set V) (P : Ω_p → Set V) :
    e '' evalCL E X P = evalCL E (fun v ↦ e '' X v) (fun p ↦ e '' P p) := by
  classical rw [evalCL_def, evalCL_def]
  have hadd : ∀ S T : Set V, e '' (S + T) = e '' S + e '' T := fun S T ↦ by
    ext y; simp only [Set.mem_image, Set.mem_add]; constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩; exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by simp⟩
  rw [hadd, image_sum_smul, image_sum_smul]

private lemma finsetPosGeomJoin_image_linearEquiv {V W ι : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (e : V ≃ₗ[ℝ] W) (s : Finset ι) (A : ι → Set V) :
    e '' finsetPosGeomJoin s A = finsetPosGeomJoin s (fun i ↦ e '' A i) := by
  ext y; simp only [Set.mem_image, mem_finsetPosGeomJoin_iff]; constructor
  · rintro ⟨_, ⟨hs, w, hw0, hw1, a, ha, rfl⟩, rfl⟩
    exact ⟨hs, w, hw0, hw1, fun i ↦ e (a i), fun i hi ↦ ⟨a i, ha i hi, rfl⟩, by simp⟩
  · rintro ⟨hs, w, hw0, hw1, b, hb, rfl⟩
    choose a ha hab using fun i : s ↦ hb i.1 i.2; classical
    refine ⟨∑ i ∈ s, w i • (if hi : i ∈ s then a ⟨i, hi⟩ else 0),
      ⟨hs, w, hw0, hw1, fun i ↦ if hi : i ∈ s then a ⟨i, hi⟩ else 0,
        fun i hi ↦ by simpa [hi] using ha ⟨i, hi⟩, rfl⟩, ?_⟩
    rw [map_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [map_smul, show (if hi : i ∈ s then a ⟨i, hi⟩ else 0) = a ⟨i, hi⟩ from by simp [hi],
      hab ⟨i, hi⟩]

private lemma evalPoly_image_linearEquiv {V W Ω_v Ω_p : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [Fintype Ω_v] [Fintype Ω_p] (e : V ≃ₗ[ℝ] W)
    (φ : SetPoly Ω_v Ω_p) (X : Ω_v → Set V) (P : Ω_p → Set V) :
    e '' evalPoly φ X P = evalPoly φ (fun v ↦ e '' X v) (fun p ↦ e '' P p) := by
  rw [evalPoly_def, evalPoly_def, Set.image_iUnion₂]
  refine iUnion₂_congr fun M _ ↦ ?_
  rw [evalMonomial_def, evalMonomial_def, finsetPosGeomJoin_image_linearEquiv]
  exact finsetPosGeomJoin_congr fun E _ ↦ evalCL_image_linearEquiv e E X P

private lemma smallestSol_image_linearEquiv {V W Ω_v Ω_p : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [Fintype Ω_v] [Fintype Ω_p] (e : V ≃ₗ[ℝ] W)
    (I : IneqSystem Ω_v Ω_p) (P : Ω_p → Set V) (v : Ω_v) :
    e '' ((smallestSol I P v : ConvexSubset V) : Set V) =
      ((smallestSol I (fun p ↦ e '' P p) v : ConvexSubset W) : Set W) := by
  rw [smallestSol_eq_convexHull_evalPoly_gaussianElimSystem I P v,
    smallestSol_eq_convexHull_evalPoly_gaussianElimSystem I (fun p ↦ e '' P p) v,
    show e '' convexHull ℝ (evalPoly (gaussianElimSystem I v) Empty.elim P) =
      convexHull ℝ (e '' evalPoly (gaussianElimSystem I v) Empty.elim P) from
      e.toLinearMap.image_convexHull _,
    evalPoly_image_linearEquiv]
  congr 2; ext x; exact x.elim

/-- Coordinate-free algebraic bridge (`cor:hemihedra`): over any finite-dimensional real vector
space `V` (no norm required), if every `P p` is a singleton `{x_p}`, then every coordinate
`(smallestSol I P v : Set V)` is semilinear. -/
theorem isSemilinear_smallestSol_of_singletons {V Ω_v Ω_p : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype Ω_v] [Fintype Ω_p] (I : IneqSystem Ω_v Ω_p)
    {P : Ω_p → Set V} (hP : ∀ p, ∃ x : V, P p = {x}) (v : Ω_v) :
    IsSemilinear ((smallestSol I P v : ConvexSubset V) : Set V) := by
  let e : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    (Module.finBasis ℝ V).equivFun.trans
      (EuclideanSpace.equiv (Fin (Module.finrank ℝ V)) ℝ).symm.toLinearEquiv
  have hP' : ∀ p, e '' P p ∈ hemihedraUnionFamily (EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) :=
    fun p ↦ by
      obtain ⟨x, hx⟩ := hP p; rw [hx, Set.image_singleton]
      exact singleton_mem_hemihedraUnionFamily (e x)
  have hhemi : IsHemihedron ((smallestSol I (fun p ↦ e '' P p) v :
      ConvexSubset (EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))) :
      Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))) :=
    isHemihedron_smallestSol_of_hemihedraUnionFamily I hP' v
  rw [← smallestSol_image_linearEquiv e I P v] at hhemi
  exact (isSemilinear_image_linearEquiv_iff e).mp hhemi.isSemilinear

/-- Coordinate-free semialgebraicity corollary of `Convex.isSemilinear_smallestSol_of_singletons`:
for any singleton assignment in a finite-dimensional real vector space, every coordinate of
`smallestSol I P` is semialgebraic. -/
theorem isSemialgebraicSet_smallestSol_of_singletons {V Ω_v Ω_p : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] [Fintype Ω_v] [Fintype Ω_p]
    (I : IneqSystem Ω_v Ω_p) {P : Ω_p → Set V} (hP : ∀ p, ∃ x : V, P p = {x}) (v : Ω_v) :
    IsSemialgebraicSet ((smallestSol I P v : ConvexSubset V) : Set V) :=
  (isSemilinear_smallestSol_of_singletons I hP v).isSemialgebraicSet

end LinearTransport

end CorollaryOne

end Convex

/-! ### 2. Semialgebraic Fiber-Interpolation Engine -/

namespace Lamination

section FiberReconstruction

private lemma projW_coords_semialgebraic {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {k : ℕ} (D : Decomp V k) (G : Fin k → Set V)
    (hfin : ∀ i, (G i).Finite) (ℐ : Finset (Fin k)) :
    Convex.IsSemialgebraicSet {v : V | D.nonGridCoords G v = ℐ} := by
  classical
  have hpred (i : Fin k) : Convex.IsSemialgebraicSet {v : V | D.projW i v ∈ G i} := by
    rw [show {v : V | D.projW i v ∈ G i} = D.projW i ⁻¹' ⋃ x ∈ G i, ({x} : Set V) by ext; simp]
    exact (Convex.IsSemialgebraicSet.biUnion (hfin i)
      fun x _ ↦ Convex.isSemialgebraicSet_singleton x).preimage_linearMap (D.projW i)
  rw [show {v : V | D.nonGridCoords G v = ℐ} = (⋂ i ∈ ℐ, {v : V | D.projW i v ∉ G i}) ∩
      (⋂ i ∈ (Finset.univ \ ℐ), {v : V | D.projW i v ∈ G i}) by
    ext v; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Finset.ext_iff, Decomp.mem_nonGridCoords_iff]
    exact ⟨fun h ↦ ⟨fun i hi ↦ (h i).mpr hi, fun i hi ↦ by_contra fun hnot ↦ hi ((h i).mp hnot)⟩,
      fun ⟨h1, h2⟩ i ↦ ⟨fun hnot ↦ by_contra fun hi ↦ hnot (h2 i hi), fun hi ↦ h1 i hi⟩⟩]
  exact (Convex.IsSemialgebraicSet.biInter ℐ.finite_toSet fun i _ ↦ (hpred i).compl).inter
    (Convex.IsSemialgebraicSet.biInter (Finset.univ \ ℐ).finite_toSet fun i _ ↦ hpred i)

private lemma griddedWitnessTree_cons_forward {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {k : ℕ} (D : Decomp V k) (G : Fin k → Set V) (S : Set V)
    {i : Fin k} {rest : List (Fin k)} (hnd : (i :: rest).Nodup) {v : V} {T : WitnessTree V k}
    (hT : D.IsGriddedWitnessTreeFor G (i :: rest) S T v) :
    D.nonGridCoords G v = (i :: rest).toFinset ∧
      ∃ (w : Fin (Module.finrank ℝ D.U + Module.finrank ℝ (D.W i) + 1) → ℝ)
        (pts : Fin (Module.finrank ℝ D.U + Module.finrank ℝ (D.W i) + 1) → V),
        (∀ r, 0 ≤ w r) ∧ ∑ r, w r = 1 ∧ ∑ r, w r • pts r = v ∧
          (∀ r, D.nonGridCoords G (pts r) = rest.toFinset ∧
            ∃ Tr, D.IsGriddedWitnessTreeFor G rest S Tr (pts r)) ∧
          (∀ r, ∀ q ≠ i, D.projW q (pts r) = D.projW q v) := by
  classical
  rcases hT with ⟨⟨rfl, hWit⟩, -, hcoords, hGrid⟩
  cases T with
  | leaf _ => simp at hGrid
  | node v₀ dir children =>
    rw [D.isGridded_cons_node_iff] at hGrid; rcases hGrid with ⟨_, rfl, hGrid_ch⟩
    rw [D.isWitnessTree_node_iff] at hWit
    rcases hWit with ⟨hne_ch, hwpos, hwsum1, hv_eq, hproj, hWit_ch⟩
    simp only [WitnessTree.val_node] at hcoords hv_eq hproj ⊢
    refine ⟨hcoords.symm, ?_⟩
    have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hi_nmem : dir ∉ rest := (List.nodup_cons.mp hnd).1
    have hch_mem (p : ℝ × WitnessTree V k) (hp : p ∈ children) :
        D.nonGridCoords G p.2.val = rest.toFinset ∧
          ∃ Tr, D.IsGriddedWitnessTreeFor G rest S Tr p.2.val := by
      have hp_grid := hGrid_ch p hp
      have hp_all : D.AllInGrid G rest p.2.val := by
        cases hrest : rest with
        | nil => cases hp2 : p.2 with
          | leaf _ => simpa [hp2, hrest] using hp_grid
          | node _ _ _ => exact ((D.isGridded_nil_node_iff _ _ _ _).mp (hrest ▸ hp2 ▸ hp_grid)).1
        | cons j rest' => cases hp2 : p.2 with
          | leaf _ => exact False.elim ((D.isGridded_cons_leaf_iff _ _ _ _).mp
              (hrest ▸ hp2 ▸ hp_grid))
          | node _ _ _ =>
            exact ((D.isGridded_cons_node_iff _ _ _ _ _ _).mp (hrest ▸ hp2 ▸ hp_grid)).1
      have hp_nonGrid : D.nonGridCoords G p.2.val = rest.toFinset := by
        ext q; rw [Decomp.mem_nonGridCoords_iff, List.mem_toFinset]; constructor
        · intro hq; by_contra hq_nmem; exact hq (hp_all q hq_nmem)
        · intro hq; rw [hproj p hp q fun h ↦ hi_nmem (h ▸ hq)]
          exact (Decomp.mem_nonGridCoords_iff D).mp
            (by rw [← hcoords, List.mem_toFinset]; exact List.mem_cons_of_mem dir hq)
      exact ⟨hp_nonGrid, p.2, ⟨rfl, hWit_ch p hp⟩, hnd_rest, hp_nonGrid.symm, hp_grid⟩
    let cs : Fin children.length → V := fun r ↦ (children.get r).2.val
    let ls : Fin children.length → ℝ := fun r ↦ (children.get r).1
    have hcs_sum : ∑ r : Fin children.length, ls r • cs r = v₀ := by
      rw [← hv_eq, ← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp [ls, cs]
    have hls_sum : ∑ r : Fin children.length, ls r = 1 := by
      rw [← hwsum1, ← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp [ls]
    obtain ⟨κ, _, q, μ, hq_sub, hq_aff, hμ_pos, hμ_sum, hqv₀⟩ :=
      eq_pos_convex_span_of_mem_convexHull (mem_convexHull_of_exists_fintype ls cs
        (fun r ↦ (hwpos _ (List.get_mem _ _)).le) hls_sum (fun r ↦ mem_range_self r) hcs_sum)
    choose idx hidx using fun a : κ ↦ hq_sub (mem_range_self a)
    have hspan_le : vectorSpan ℝ (Set.range q) ≤ (D.U ⊔ D.W dir : Submodule ℝ V) := by
      have hne_κ : Nonempty κ := by
        by_contra! hemp; have h0 : ∑ a : κ, μ a = 0 := by simp
        linarith
      obtain ⟨a₀⟩ := hne_κ
      rw [vectorSpan_range_eq_span_range_vsub_right_ne ℝ q a₀, Submodule.span_le]
      rintro _ ⟨a, rfl⟩; change q a.1 - q a₀ ∈ (D.U ⊔ D.W dir : Submodule ℝ V)
      rw [D.sub_mem_U_sup_W_iff dir]; intro j hj; rw [← hidx a.1, ← hidx a₀]
      exact (hproj _ (List.get_mem children (idx a.1)) j hj).trans
        (hproj _ (List.get_mem children (idx a₀)) j hj).symm
    have hfin_le :
        Fintype.card κ ≤ Module.finrank ℝ D.U + Module.finrank ℝ (D.W dir) + 1 := by
      have h1 := hq_aff.card_le_finrank_succ; have h2 := Submodule.finrank_mono hspan_le
      have h3 := Submodule.finrank_add_le_finrank_add_finrank D.U (D.W dir); omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card κ ≤
      Fintype.card (Fin (Module.finrank ℝ D.U + Module.finrank ℝ (D.W dir) + 1)) by
        simpa using hfin_le)
    have hne_ch0 : 0 < children.length := List.length_pos_of_ne_nil hne_ch
    let w : Fin (Module.finrank ℝ D.U + Module.finrank ℝ (D.W dir) + 1) → ℝ :=
      Function.extend e μ (fun _ ↦ 0)
    let pts : Fin (Module.finrank ℝ D.U + Module.finrank ℝ (D.W dir) + 1) → V :=
      Function.extend e q (fun _ ↦ cs ⟨0, hne_ch0⟩)
    refine ⟨w, pts, fun r ↦ ?_, ?_, ?_, fun r ↦ ?_, fun r q' hq' ↦ ?_⟩
    · by_cases hr : ∃ a, e a = r
      · obtain ⟨a, rfl⟩ := hr; simpa [w, e.injective.extend_apply] using (hμ_pos a).le
      · simp [w, Function.extend_apply' _ _ _ hr]
    · rw [← hμ_sum]; exact (Fintype.sum_of_injective e e.injective μ w
        (fun r hr ↦ by simp [w, Function.extend_apply' _ _ _ hr])
        (fun a ↦ by simp [w, e.injective.extend_apply])).symm
    · rw [← hqv₀]; exact (Fintype.sum_of_injective e e.injective (fun a ↦ μ a • q a)
        (fun r ↦ w r • pts r) (fun r hr ↦ by simp [w, Function.extend_apply' _ _ _ hr])
        (fun a ↦ by simp [w, pts, e.injective.extend_apply])).symm
    · by_cases hr : ∃ a, e a = r
      · obtain ⟨a, rfl⟩ := hr; simpa [pts, e.injective.extend_apply, ← hidx a, cs] using
          hch_mem (children.get (idx a)) (List.get_mem _ _)
      · simpa [pts, Function.extend_apply' _ _ _ hr, cs] using
          hch_mem (children.get ⟨0, hne_ch0⟩) (List.get_mem _ _)
    · by_cases hr : ∃ a, e a = r
      · obtain ⟨a, rfl⟩ := hr; simpa [pts, e.injective.extend_apply, ← hidx a, cs] using
          hproj (children.get (idx a)) (List.get_mem _ _) q' hq'
      · simpa [pts, Function.extend_apply' _ _ _ hr, cs] using
          hproj (children.get ⟨0, hne_ch0⟩) (List.get_mem _ _) q' hq'

private lemma griddedWitnessTree_cons_backward {V : Type*} [AddCommGroup V] [Module ℝ V]
    {k : ℕ} (D : Decomp V k) (G : Fin k → Set V) (S : Set V)
    {i : Fin k} {rest : List (Fin k)} (hnd : (i :: rest).Nodup) {v : V}
    (hv_coords : D.nonGridCoords G v = (i :: rest).toFinset)
    {N : ℕ} (w : Fin N → ℝ) (pts : Fin N → V)
    (hw0 : ∀ r, 0 ≤ w r) (hw1 : ∑ r, w r = 1) (hv_eq : ∑ r, w r • pts r = v)
    (hpts : ∀ r, D.nonGridCoords G (pts r) = rest.toFinset ∧
      ∃ Tr, D.IsGriddedWitnessTreeFor G rest S Tr (pts r))
    (hproj : ∀ r, ∀ q ≠ i, D.projW q (pts r) = D.projW q v) :
    ∃ T : WitnessTree V k, D.IsGriddedWitnessTreeFor G (i :: rest) S T v := by
  classical
  choose Tr hTr using fun r ↦ (hpts r).2
  let posFin : Finset (Fin N) := Finset.univ.filter fun r ↦ 0 < w r
  have hpos_ne : posFin.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have hw_zero : ∀ r : Fin N, w r = 0 := fun r ↦ le_antisymm
      (not_lt.mp (by simpa [posFin] using (h ▸ Finset.notMem_empty r : r ∉ posFin))) (hw0 r)
    simp [hw_zero] at hw1
  let children : List (ℝ × WitnessTree V k) := posFin.toList.map fun r ↦ (w r, Tr r)
  have hchildren_ne : children ≠ [] := by simp [children, hpos_ne.ne_empty]
  have hsum_pos : (posFin.toList.map w).sum = ∑ r ∈ posFin, w r := by
    calc (posFin.toList.map w).sum = (Multiset.map w (posFin.toList : Multiset (Fin N))).sum := by
          simp
      _ = ∑ r ∈ posFin, w r := by rw [Finset.coe_toList]; rfl
  have hsum_pts : (posFin.toList.map fun r ↦ w r • pts r).sum = ∑ r ∈ posFin, w r • pts r := by
    calc (posFin.toList.map fun r ↦ w r • pts r).sum =
        (Multiset.map (fun r ↦ w r • pts r) (posFin.toList : Multiset (Fin N))).sum := by simp
      _ = ∑ r ∈ posFin, w r • pts r := by rw [Finset.coe_toList]; rfl
  refine ⟨.node v i children, ⟨rfl, ?_⟩, hnd, hv_coords.symm, ?_⟩
  · rw [D.isWitnessTree_node_iff]; refine ⟨hchildren_ne, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; simp only [children, List.mem_map, Finset.mem_toList] at hp
      obtain ⟨r, hr, rfl⟩ := hp; exact (Finset.mem_filter.mp hr).2
    · rw [show children.map Prod.fst = posFin.toList.map w by
          simp [children, List.map_map, Function.comp_def], hsum_pos, ← hw1]
      exact Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦
        le_antisymm (not_lt.mp (by simpa [posFin] using hr)) (hw0 r)
    · rw [show children.map (fun p ↦ p.1 • p.2.val) = posFin.toList.map fun r ↦ w r • pts r by
          simp only [children, List.map_map]
          refine List.map_congr_left fun r _ ↦ ?_
          dsimp only [Function.comp_apply]; rw [(hTr r).1.1],
        hsum_pts, ← hv_eq]
      exact Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ by
        simp [le_antisymm (not_lt.mp (by simpa [posFin] using hr)) (hw0 r)]
    · intro p hp q hqi; simp only [children, List.mem_map] at hp
      obtain ⟨r, _, rfl⟩ := hp; rw [(hTr r).1.1]; exact hproj r q hqi
    · intro p hp; simp only [children, List.mem_map] at hp
      obtain ⟨r, _, rfl⟩ := hp; exact (hTr r).1.2
  · rw [D.isGridded_cons_node_iff]; refine ⟨fun j hj ↦ ?_, rfl, ?_⟩
    · by_contra hnot
      exact hj (List.mem_toFinset.mp (hv_coords ▸ (Decomp.mem_nonGridCoords_iff D).mpr hnot))
    · intro p hp; simp only [children, List.mem_map] at hp
      obtain ⟨r, _, rfl⟩ := hp; exact (hTr r).2.2.2

private lemma isSemialgebraicSet_zero_step_locus {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {k : ℕ} (D : Decomp V k) (S : Set V) (G : Fin k → Set V)
    (hfine : D.IsSufficientlyFineGrid G S)
    (hbase : ∀ w ∈ D.gridSet G, Convex.IsSemialgebraicSet (D.fiberAt (hull D.admissibleDirs S) w)) :
    Convex.IsSemialgebraicSet {v : V | D.nonGridCoords G v = ∅ ∧
      ∃ T, D.IsGriddedWitnessTreeFor G [] S T v} := by
  have heq : {v : V | D.nonGridCoords G v = ∅ ∧
      ∃ T, D.IsGriddedWitnessTreeFor G [] S T v} =
      ⋃ w ∈ D.gridSet G, D.fiberAt (hull D.admissibleDirs S) w := by
    ext v; simp only [mem_ofPred_eq, mem_iUnion, Decomp.mem_fiberAt_iff]; constructor
    · rintro ⟨hv_empty, T, ⟨rfl, hWit⟩, -, -, hGrid⟩
      have hv_all : ∀ i, D.projW i T.val ∈ G i := fun i ↦ by
        by_contra hnot
        exact Finset.notMem_empty i (hv_empty ▸ (Decomp.mem_nonGridCoords_iff D).mpr hnot)
      exact ⟨D.projTotal T.val, ⟨D.projTotal_mem_W T.val, fun i ↦ by simpa using hv_all i⟩,
        rfl, mem_hull_iff_exists_witnessTree.mpr ⟨T, rfl, hWit⟩⟩
    · rintro ⟨w, hw, rfl, hv_hull⟩
      obtain ⟨order, T, hT⟩ := hfine.2.2 v hv_hull
      have hv_empty : D.nonGridCoords G v = ∅ := by
        ext i; simp only [Decomp.mem_nonGridCoords_iff, Finset.notMem_empty, iff_false, not_not]
        simpa using (D.mem_gridSet_iff.mp hw).2 i
      have hord_nil : order = [] := List.eq_nil_iff_forall_not_mem.mpr fun i hi ↦
        Finset.notMem_empty i ((hT.2.2.1.trans hv_empty) ▸ List.mem_toFinset.mpr hi)
      subst hord_nil; exact ⟨hv_empty, T, hT⟩
  rw [heq]; exact Convex.IsSemialgebraicSet.biUnion (D.finite_gridSet fun i ↦ (hfine.1 i).1) hbase

private lemma isSemialgebraic_sum_smul_locus {d N : ℕ}
    {Z : Set (Fin d → ℝ)} (hZ : TauCeti.IsSemialgebraic Z)
    {M : ℕ} (L : Fin M → (Fin d → ℝ) →ₗ[ℝ] ℝ) :
    TauCeti.IsSemialgebraic {x : Fin d → ℝ | ∃ (w : Fin N → ℝ) (pts : Fin N → (Fin d → ℝ)),
      (∀ r, 0 ≤ w r) ∧ ∑ r, w r = 1 ∧ (∑ r, w r • pts r = x) ∧
        (∀ r, pts r ∈ Z) ∧ (∀ r, ∀ m : Fin M, L m (pts r) = L m x)} := by
  let σ := Fin N ⊕ (Fin N × Fin d)
  let base : Set (σ ⊕ Fin d → ℝ) :=
    (⋂ r : Fin N, {z : σ ⊕ Fin d → ℝ | 0 ≤ z (Sum.inl (Sum.inl r))}) ∩
    {z : σ ⊕ Fin d → ℝ | (∑ r : Fin N, z (Sum.inl (Sum.inl r))) = 1} ∩
    (⋂ j : Fin d, {z : σ ⊕ Fin d → ℝ |
      (∑ r : Fin N, z (Sum.inl (Sum.inl r)) * z (Sum.inl (Sum.inr (r, j)))) = z (Sum.inr j)}) ∩
    (⋂ r : Fin N, (fun z : σ ⊕ Fin d → ℝ ↦ fun j ↦ z (Sum.inl (Sum.inr (r, j)))) ⁻¹' Z) ∩
    (⋂ r : Fin N, ⋂ m : Fin M, {z : σ ⊕ Fin d → ℝ |
      ∑ j : Fin d, L m (Pi.single j 1) * z (Sum.inl (Sum.inr (r, j))) =
        ∑ j : Fin d, L m (Pi.single j 1) * z (Sum.inr j)})
  have hbase_sa : TauCeti.IsSemialgebraic base := by
    refine (((((TauCeti.IsSemialgebraic.iInter fun r ↦ ?_).inter ?_).inter
      (TauCeti.IsSemialgebraic.iInter fun j ↦ ?_)).inter
      (TauCeti.IsSemialgebraic.iInter fun r ↦ ?_)).inter
      (TauCeti.IsSemialgebraic.iInter fun r ↦ TauCeti.IsSemialgebraic.iInter fun m ↦ ?_))
    · simpa using TauCeti.isSemialgebraic_eval_nonneg
        (MvPolynomial.X (Sum.inl (Sum.inl r) : σ ⊕ Fin d))
    · convert TauCeti.isSemialgebraic_eval_eq
        (∑ r : Fin N, MvPolynomial.X (Sum.inl (Sum.inl r) : σ ⊕ Fin d))
        (1 : MvPolynomial (σ ⊕ Fin d) ℝ) using 2; simp
    · convert TauCeti.isSemialgebraic_eval_eq
        (∑ r : Fin N, MvPolynomial.X (Sum.inl (Sum.inl r) : σ ⊕ Fin d) *
          MvPolynomial.X (Sum.inl (Sum.inr (r, j)) : σ ⊕ Fin d))
        (MvPolynomial.X (Sum.inr j : σ ⊕ Fin d)) using 2; simp
    · exact hZ.preimage_comp fun j ↦ Sum.inl (Sum.inr (r, j))
    · convert TauCeti.isSemialgebraic_eval_eq
        (∑ j : Fin d, MvPolynomial.C (L m (Pi.single j 1)) *
          MvPolynomial.X (Sum.inl (Sum.inr (r, j)) : σ ⊕ Fin d))
        (∑ j : Fin d, MvPolynomial.C (L m (Pi.single j 1)) *
          MvPolynomial.X (Sum.inr j : σ ⊕ Fin d)) using 2; simp
  have hL_eval (m : Fin M) (y : Fin d → ℝ) :
      L m y = ∑ j : Fin d, L m (Pi.single j 1) * y j := by
    have hy : y = ∑ j : Fin d, y j • Pi.single j (1 : ℝ) := by ext j; simp [Pi.single_apply]
    conv_lhs => rw [hy, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_smul, smul_eq_mul, mul_comm]
  have himg : ((fun z : σ ⊕ Fin d → ℝ ↦ z ∘ Sum.inr) '' base) =
      {x : Fin d → ℝ | ∃ (w : Fin N → ℝ) (pts : Fin N → (Fin d → ℝ)),
        (∀ r, 0 ≤ w r) ∧ ∑ r, w r = 1 ∧ (∑ r, w r • pts r = x) ∧
          (∀ r, pts r ∈ Z) ∧ (∀ r, ∀ m : Fin M, L m (pts r) = L m x)} := by
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
    · rintro ⟨z, hz, rfl⟩
      simp only [base, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_preimage] at hz
      rcases hz with ⟨⟨⟨⟨hw0, hw1⟩, hsum⟩, hptsZ⟩, hL⟩
      refine ⟨fun r ↦ z (Sum.inl (Sum.inl r)), fun r j ↦ z (Sum.inl (Sum.inr (r, j))),
        hw0, hw1, ?_, hptsZ, fun r m ↦ ?_⟩
      · ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; exact hsum j
      · rw [hL_eval m, hL_eval m]; exact hL r m
    · rintro ⟨w, pts, hw0, hw1, hsum, hptsZ, hL⟩
      refine ⟨Sum.elim (Sum.elim w (fun p : Fin N × Fin d ↦ pts p.1 p.2)) x, ?_, rfl⟩
      simp only [base, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        Set.mem_preimage, Sum.elim_inl, Sum.elim_inr]
      refine ⟨⟨⟨⟨hw0, hw1⟩, fun j ↦ ?_⟩, hptsZ⟩, fun r m ↦ ?_⟩
      · have hj := congrFun hsum j; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
      · rw [← hL_eval m, ← hL_eval m]; exact hL r m
  rw [← himg]; exact hbase_sa.image_comp_inr

/-- For every grid-ordered coordinate list `order` (`order.Nodup`, `order.toFinset = ℐ`), if all
base fibers over `D.gridSet G` are semialgebraic, then the gridded witness-tree locus
`Z_{ℐ, order} = {v | D.nonGridCoords G v = ℐ ∧ ∃ T, D.IsGriddedWitnessTreeFor G order S T v}`
is semialgebraic. -/
theorem isSemialgebraicSet_griddedLocus_of_fibers {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {k : ℕ} (D : Decomp V k) (S : Set V) (G : Fin k → Set V)
    (hfine : D.IsSufficientlyFineGrid G S)
    (hbase : ∀ w ∈ D.gridSet G, Convex.IsSemialgebraicSet (D.fiberAt (hull D.admissibleDirs S) w)) :
    ∀ (order : List (Fin k)), order.Nodup →
      Convex.IsSemialgebraicSet {v : V | D.nonGridCoords G v = order.toFinset ∧
        ∃ T, D.IsGriddedWitnessTreeFor G order S T v} := by
  intro order hnd
  induction order with
  | nil => simpa using isSemialgebraicSet_zero_step_locus D S G hfine hbase
  | cons i rest ih =>
    have ih_rest := ih (List.nodup_cons.mp hnd).2
    let N : ℕ := Module.finrank ℝ D.U + Module.finrank ℝ (D.W i) + 1
    let Zrest : Set V := {v : V | D.nonGridCoords G v = rest.toFinset ∧
      ∃ T, D.IsGriddedWitnessTreeFor G rest S T v}
    let e : V ≃ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := (Module.finBasis ℝ V).equivFun
    let d := Module.finrank ℝ V
    let otherCoords : List (Fin k) := (List.finRange k).filter (· ≠ i)
    let eqFin : Fin (otherCoords.length * d) ≃ Fin otherCoords.length × Fin d :=
      finProdFinEquiv.symm
    let Lflat : Fin (otherCoords.length * d) → (Fin d → ℝ) →ₗ[ℝ] ℝ := fun m ↦
      (LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (eqFin m).2).comp
        (e.toLinearMap.comp ((D.projW (otherCoords.get (eqFin m).1)).comp e.symm.toLinearMap))
    have hZ_sa : TauCeti.IsSemialgebraic (e '' Zrest) :=
      (Convex.isSemialgebraicSet_fin_iff.mp (ih_rest.image_linearMap e.toLinearMap))
    have hcomb_sa := isSemialgebraic_sum_smul_locus (N := N) hZ_sa Lflat
    have hcomb_V : Convex.IsSemialgebraicSet
        {v : V | ∃ (w : Fin N → ℝ) (pts : Fin N → V),
          (∀ r, 0 ≤ w r) ∧ ∑ r, w r = 1 ∧ ∑ r, w r • pts r = v ∧
            (∀ r, pts r ∈ Zrest) ∧ (∀ r, ∀ q ≠ i, D.projW q (pts r) = D.projW q v)} := by
      rw [Convex.isSemialgebraicSet_iff_exists_linearEquiv]
      refine ⟨d, e, ?_⟩; convert hcomb_sa using 1; ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
      · rintro ⟨v, ⟨w, pts, hw0, hw1, hsum, hpts, hproj⟩, rfl⟩
        refine ⟨w, fun r ↦ e (pts r), hw0, hw1, ?_, fun r ↦ mem_image_of_mem e (hpts r),
          fun r m ↦ ?_⟩
        · rw [← hsum, map_sum]
          exact Finset.sum_congr rfl fun r _ ↦ (map_smul e (w r) (pts r)).symm
        · dsimp only [Lflat]
          have hne : otherCoords.get (eqFin m).1 ≠ i := by
            have hm := List.mem_filter.mp (List.get_mem otherCoords (eqFin m).1)
            exact of_decide_eq_true hm.2
          have hp := hproj r (otherCoords.get (eqFin m).1) hne
          change e (D.projW (otherCoords.get (eqFin m).1) (e.symm (e (pts r)))) (eqFin m).2 =
            e (D.projW (otherCoords.get (eqFin m).1) (e.symm (e v))) (eqFin m).2
          rw [e.symm_apply_apply, e.symm_apply_apply]; exact congrFun (congrArg e hp) (eqFin m).2
      · rintro ⟨w, pts, hw0, hw1, hsum, hpts, hL⟩
        refine ⟨e.symm x, ⟨w, fun r ↦ e.symm (pts r), hw0, hw1, ?_, fun r ↦ ?_,
          fun r q hqi ↦ ?_⟩, e.apply_symm_apply x⟩
        · rw [← hsum, map_sum]
          exact Finset.sum_congr rfl fun r _ ↦ (map_smul e.symm (w r) (pts r)).symm
        · obtain ⟨u, hu, hu_eq⟩ := hpts r; simpa [← hu_eq] using hu
        · obtain ⟨a, ha⟩ := List.mem_iff_get.mp
            (List.mem_filter.mpr ⟨List.mem_finRange q, decide_eq_true hqi⟩ : q ∈ otherCoords)
          apply e.injective; ext j
          have hm := hL r (eqFin.symm (a, j))
          dsimp only [Lflat] at hm; rw [eqFin.apply_symm_apply] at hm
          change e (D.projW (otherCoords.get a) (e.symm (pts r))) j =
            e (D.projW (otherCoords.get a) (e.symm x)) j at hm
          rwa [ha] at hm
    rw [show {v : V | D.nonGridCoords G v = (i :: rest).toFinset ∧
        ∃ T, D.IsGriddedWitnessTreeFor G (i :: rest) S T v} =
        {v : V | D.nonGridCoords G v = (i :: rest).toFinset} ∩
          {v : V | ∃ (w : Fin N → ℝ) (pts : Fin N → V), (∀ r, 0 ≤ w r) ∧ ∑ r, w r = 1 ∧
            ∑ r, w r • pts r = v ∧ (∀ r, pts r ∈ Zrest) ∧
            (∀ r, ∀ q ≠ i, D.projW q (pts r) = D.projW q v)} by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]; constructor
      · rintro ⟨-, T, hT⟩; exact griddedWitnessTree_cons_forward D G S hnd hT
      · rintro ⟨hc, w, pts, hw0, hw1, hv_eq, hpts, hproj⟩
        exact ⟨hc, griddedWitnessTree_cons_backward D G S hnd hc w pts hw0 hw1 hv_eq hpts hproj⟩]
    exact (projW_coords_semialgebraic D G (fun q ↦ (hfine.1 q).1) _).inter hcomb_V

/-- For every non-grid coordinate subset `ℐ : Finset (Fin k)`,
`{v ∈ hull D.admissibleDirs S | D.nonGridCoords G v = ℐ}` is semialgebraic whenever all base
fibers over `D.gridSet G` are semialgebraic. -/
theorem isSemialgebraicSet_hull_inter_nonGridCoords_of_fibers {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] {k : ℕ} (D : Decomp V k) (S : Set V) (G : Fin k → Set V)
    (hfine : D.IsSufficientlyFineGrid G S)
    (hbase : ∀ w ∈ D.gridSet G, Convex.IsSemialgebraicSet (D.fiberAt (hull D.admissibleDirs S) w))
    (ℐ : Finset (Fin k)) :
    Convex.IsSemialgebraicSet {v ∈ hull D.admissibleDirs S | D.nonGridCoords G v = ℐ} := by
  classical
  let orders : Set (Fin ℐ.card → Fin k) :=
    {σ | Function.Injective σ ∧ (List.ofFn σ).toFinset = ℐ}
  rw [show {v ∈ hull D.admissibleDirs S | D.nonGridCoords G v = ℐ} =
      ⋃ σ ∈ orders, {v : V | D.nonGridCoords G v = (List.ofFn σ).toFinset ∧
        ∃ T, D.IsGriddedWitnessTreeFor G (List.ofFn σ) S T v} by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, orders]; constructor
    · rintro ⟨hv_hull, hv_coords⟩
      obtain ⟨order, T, hT⟩ := hfine.2.2 v hv_hull
      have hlen : order.length = ℐ.card := by
        rw [← List.toFinset_card_of_nodup hT.2.1, hT.2.2.1, hv_coords]
      let σ : Fin ℐ.card → Fin k := fun j ↦ order.get (Fin.cast hlen.symm j)
      have hofFn : List.ofFn σ = order := by
        apply List.ext_getElem
        · simp [hlen]
        · intro m hm1 hm2; simp [σ]
      have hinj : Function.Injective σ := fun a b hab ↦
        Fin.ext (by simpa using congrArg Fin.val (List.nodup_iff_injective_get.mp hT.2.1 hab))
      refine ⟨σ, ⟨hinj, hofFn ▸ hT.2.2.1.trans hv_coords⟩, ?_, T, hofFn ▸ hT⟩; rw [hofFn, hT.2.2.1]
    · rintro ⟨σ, ⟨-, hσ_eq⟩, hv_coords, T, hT⟩
      exact ⟨mem_hull_iff_exists_witnessTree.mpr ⟨T, hT.1⟩, hv_coords.trans hσ_eq⟩]
  exact Convex.IsSemialgebraicSet.biUnion (Set.toFinite orders) fun σ hσ ↦
    isSemialgebraicSet_griddedLocus_of_fibers D S G hfine hbase (List.ofFn σ)
      (List.nodup_ofFn.mpr hσ.1)

/-- Over a finite-dimensional real vector space, if `G` is a sufficiently fine grid for `S` and
every base fiber `D.fiberAt (hull D.admissibleDirs S) w` (`w ∈ D.gridSet G`) is semialgebraic, then
`hull D.admissibleDirs S` is semialgebraic. -/
theorem isSemialgebraicSet_hull_of_fibers {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {k : ℕ} (D : Decomp V k) (S : Set V) (G : Fin k → Set V)
    (hfine : D.IsSufficientlyFineGrid G S)
    (hbase : ∀ w ∈ D.gridSet G, Convex.IsSemialgebraicSet (D.fiberAt (hull D.admissibleDirs S) w)) :
    Convex.IsSemialgebraicSet (hull D.admissibleDirs S) := by
  have heq : hull D.admissibleDirs S =
      ⋃ ℐ : Finset (Fin k), {v ∈ hull D.admissibleDirs S | D.nonGridCoords G v = ℐ} := by
    ext v; simp
  rw [heq]; exact Convex.IsSemialgebraicSet.iUnion fun ℐ ↦
    isSemialgebraicSet_hull_inter_nonGridCoords_of_fibers D S G hfine hbase ℐ

/-- Quantifier-free ordered-ring formula version of `Lamination.isSemialgebraicSet_hull_of_fibers`
on `Fin d → ℝ`. -/
theorem exists_isQF_hull_of_fibers {d k : ℕ} (D : Decomp (Fin d → ℝ) k) (S : Set (Fin d → ℝ))
    (G : Fin k → Set (Fin d → ℝ)) (hfine : D.IsSufficientlyFineGrid G S)
    (hbase : ∀ w ∈ D.gridSet G,
      Convex.IsSemialgebraicSet (D.fiberAt (hull D.admissibleDirs S) w)) :
    let := Convex.instCompatibleRingReal
    let := Convex.instOrderStructureReal
    ∃ ψ : (FirstOrder.Language.ring.sum FirstOrder.Language.order).Formula (ℝ ⊕ Fin d),
      ψ.IsQF ∧ hull D.admissibleDirs S = {x | ψ.Realize (Sum.elim id x)} := by
  let := Convex.instCompatibleRingReal; let := Convex.instOrderStructureReal
  exact TauCeti.isSemialgebraic_iff_exists_isQF.mp
    (Convex.isSemialgebraicSet_fin_iff.mp (isSemialgebraicSet_hull_of_fibers D S G hfine hbase))

end FiberReconstruction

/-! ### 3. Hyperbolic-Paraboloid and $2 \times 2$ Upper-Triangular Matrix Benchmarks -/

section Benchmarks

/-- The four-point hyperbolic-paraboloid seed in `ℝ³` (`rem:obs2`):
`{(0, 0, 0), (0, 1, 0), (1, 0, 0), (1, 1, 1)}`. -/
def hyperbolicSeed : Set (Fin 3 → ℝ) :=
  {![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 1, 1]}

private def hyperbolicW : Fin 2 → Submodule ℝ (Fin 3 → ℝ)
  | 0 => Submodule.span ℝ {![1, 0, 0]}
  | 1 => Submodule.span ℝ {![0, 1, 0]}

/-- The direct-sum lamination decomposition on `ℝ³` with `U = span {e₂}` (`Fin.last 2`) and
`W 0 = span {e₀}`, `W 1 = span {e₁}` (`rem:obs2`). -/
def hyperbolicDecomp : Decomp (Fin 3 → ℝ) 2 where
  U := Submodule.span ℝ {![0, 0, 1]}
  W := hyperbolicW
  isCompl_U_iSup := by
    have hU : ∀ v : Fin 3 → ℝ, v ∈ Submodule.span ℝ ({![0, 0, 1]} : Set (Fin 3 → ℝ)) ↔
        v 0 = 0 ∧ v 1 = 0 := fun v ↦ by
      rw [Submodule.mem_span_singleton]
      exact ⟨by rintro ⟨c, rfl⟩; simp,
        fun ⟨h0, h1⟩ ↦ ⟨v 2, by ext i; fin_cases i <;> simp [h0, h1]⟩⟩
    have hW : ∀ v : Fin 3 → ℝ, v ∈ (⨆ i : Fin 2, hyperbolicW i) ↔ v 2 = 0 := fun v ↦ ⟨fun hv ↦
      (iSup_le fun i ↦ by fin_cases i <;> simp [hyperbolicW, Submodule.span_singleton_le_iff_mem] :
        (⨆ i : Fin 2, hyperbolicW i) ≤
          LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 2)) hv,
      fun hv2 ↦ by
        rw [show v = v 0 • ![1, 0, 0] + v 1 • ![0, 1, 0] by ext i; fin_cases i <;> simp [hv2]]
        exact Submodule.add_mem _
          (Submodule.mem_iSup_of_mem 0 (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
          (Submodule.mem_iSup_of_mem 1 (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))⟩
    refine IsCompl.of_eq ?_ ?_
    · rw [eq_bot_iff]; rintro v ⟨hvU, hvW⟩; rw [Submodule.mem_bot]
      obtain ⟨h0, h1⟩ := (hU v).mp hvU; have h2 := (hW v).mp hvW
      ext i; fin_cases i <;> simp [h0, h1, h2]
    · rw [eq_top_iff]; intro v _
      rw [show v = ![0, 0, v 2] + ![v 0, v 1, 0] by ext i; fin_cases i <;> simp]
      exact Submodule.add_mem_sup ((hU _).mpr ⟨rfl, rfl⟩) ((hW _).mpr rfl)
  indep_W := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]; intro s v hv hsum i hi; fin_cases i
    · have h0 : ∀ j ∈ s, j ≠ 0 → v j 0 = 0 := fun j hj hne ↦ by
        have hj1 : j = 1 := by omega
        subst hj1; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hv 1 hj); simp [← hc]
      have hsum0 := congrFun hsum 0; simp only [Finset.sum_apply, Pi.zero_apply] at hsum0
      rw [Finset.sum_eq_single 0 h0 (fun hni ↦ (hni hi).elim)] at hsum0
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hv 0 hi)
      have hc0 : c = 0 := by simpa [← hc] using hsum0
      change v 0 = 0; rw [← hc, hc0, zero_smul]
    · have h1 : ∀ l ∈ s, l ≠ 1 → v l 1 = 0 := fun l hl hne ↦ by
        have hl0 : l = 0 := by omega
        subst hl0; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hv 0 hl); simp [← hc]
      have hsum1 := congrFun hsum 1; simp only [Finset.sum_apply, Pi.zero_apply] at hsum1
      rw [Finset.sum_eq_single 1 h1 (fun hni ↦ (hni hi).elim)] at hsum1
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hv 1 hi)
      have hc0 : c = 0 := by
        have hvc : v 1 1 = c := by have := congrFun hc 1; simpa using this.symm
        linarith [hvc, hsum1]
      change v 1 = 0; rw [← hc, hc0, zero_smul]

private lemma hyperbolicSurface_step_subset :
    step hyperbolicDecomp.admissibleDirs
      {v : Fin 3 → ℝ | v 2 = v 0 * v 1 ∧ 0 ≤ v 0 ∧ v 0 ≤ 1 ∧ 0 ≤ v 1 ∧ v 1 ≤ 1} ⊆
      {v : Fin 3 → ℝ | v 2 = v 0 * v 1 ∧ 0 ≤ v 0 ∧ v 0 ≤ 1 ∧ 0 ≤ v 1 ∧ v 1 ≤ 1} := by
  rintro z ⟨x, ⟨hx2, hx00, hx01, hx10, hx11⟩, y, ⟨hy2, hy00, hy01, hy10, hy11⟩, hxy, α, hα0,
    hα1, rfl⟩
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  rw [Decomp.mem_admissibleDirs_iff] at hxy; rcases hxy with ⟨i, hi⟩
  rcases Submodule.mem_sup.mp hi with ⟨u, hu, w, hw, huw⟩
  change u ∈ Submodule.span ℝ ({![0, 0, 1]} : Set (Fin 3 → ℝ)) at hu
  rcases Submodule.mem_span_singleton.mp hu with ⟨cu, rfl⟩
  fin_cases i
  · change w ∈ hyperbolicW 0 at hw; rw [hyperbolicW, Submodule.mem_span_singleton] at hw
    rcases hw with ⟨cw, rfl⟩
    have hy1 : x 1 = y 1 := by
      have h1 := congrFun huw 1; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, add_zero] at h1; linarith
    rw [hx2, hy2, ← hy1]; ring
  · change w ∈ hyperbolicW 1 at hw; rw [hyperbolicW, Submodule.mem_span_singleton] at hw
    rcases hw with ⟨cw, rfl⟩
    have hy0 : x 0 = y 0 := by
      have h0 := congrFun huw 0; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
        Matrix.cons_val_zero, mul_zero, add_zero] at h0; linarith
    rw [hx2, hy2, ← hy0]; ring

/-- The second lamination iterate `iter hyperbolicDecomp.admissibleDirs 2 hyperbolicSeed` coincides
with the hyperbolic paraboloid patch `{(x, y, z) | z = x * y ∧ 0 ≤ x ≤ 1 ∧ 0 ≤ y ≤ 1}`. -/
theorem iter_two_hyperbolicSeed :
    iter hyperbolicDecomp.admissibleDirs 2 hyperbolicSeed =
      {v : Fin 3 → ℝ | v 2 = v 0 * v 1 ∧ 0 ≤ v 0 ∧ v 0 ≤ 1 ∧ 0 ≤ v 1 ∧ v 1 ≤ 1} := by
  have hseed_sub : hyperbolicSeed ⊆
      {v : Fin 3 → ℝ | v 2 = v 0 * v 1 ∧ 0 ≤ v 0 ∧ v 0 ≤ 1 ∧ 0 ≤ v 1 ∧ v 1 ≤ 1} := fun v hv ↦ by
    simp only [hyperbolicSeed, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> norm_num
  have hiter_sub : ∀ t : ℕ, iter hyperbolicDecomp.admissibleDirs t hyperbolicSeed ⊆
      {v : Fin 3 → ℝ | v 2 = v 0 * v 1 ∧ 0 ≤ v 0 ∧ v 0 ≤ 1 ∧ 0 ≤ v 1 ∧ v 1 ≤ 1} := fun t ↦ by
    induction t with
    | zero => exact hseed_sub
    | succ t ih => exact (step_mono ih).trans hyperbolicSurface_step_subset
  refine Subset.antisymm (hiter_sub 2) ?_
  intro v ⟨hv2, hx0, hx1, hy0, hy1⟩
  have h0_mem := hyperbolicDecomp.zero_mem_admissibleDirs (by norm_num)
  have hmono1 := iter_le_succ_of_zero_mem h0_mem 1 hyperbolicSeed
  have hmono0 := (iter_le_succ_of_zero_mem h0_mem 0 hyperbolicSeed).trans hmono1
  have hadm0 : ∀ a b : ℝ, (![1, a, b] - ![0, a, 0] : Fin 3 → ℝ) ∈
      hyperbolicDecomp.admissibleDirs := fun a b ↦ by
    rw [Decomp.mem_admissibleDirs_iff]; refine ⟨0, ?_⟩
    change (![1, a, b] - ![0, a, 0] : Fin 3 → ℝ) ∈ Submodule.span ℝ ({![0, 0, 1]} : Set _) ⊔
      hyperbolicW 0
    rw [show (![1, a, b] - ![0, a, 0] : Fin 3 → ℝ) = b • ![0, 0, 1] + (1 : ℝ) • ![1, 0, 0] by
      ext i; fin_cases i <;> simp]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  have hadm1 : ∀ a b c : ℝ, (![a, 1, b] - ![a, 0, c] : Fin 3 → ℝ) ∈
      hyperbolicDecomp.admissibleDirs := fun a b c ↦ by
    rw [Decomp.mem_admissibleDirs_iff]; refine ⟨1, ?_⟩
    change (![a, 1, b] - ![a, 0, c] : Fin 3 → ℝ) ∈ Submodule.span ℝ ({![0, 0, 1]} : Set _) ⊔
      hyperbolicW 1
    rw [show (![a, 1, b] - ![a, 0, c] : Fin 3 → ℝ) = (b - c) • ![0, 0, 1] + (1 : ℝ) • ![0, 1, 0]
      by ext i; fin_cases i <;> simp]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  rw [show v = ![v 0, v 1, v 0 * v 1] by ext i; fin_cases i <;> simp [hv2]]
  rcases hx0.eq_or_lt with hx0' | hx0'
  · rw [← hx0']; simp only [zero_mul]; rcases hy0.eq_or_lt with hy0' | hy0'
    · rw [← hy0']; exact hmono0 (by simp [hyperbolicSeed])
    · rcases hy1.eq_or_lt with hy1' | hy1'
      · rw [hy1']; exact hmono0 (by simp [hyperbolicSeed])
      · exact hmono1 ⟨![0, 1, 0], by simp [hyperbolicSeed], ![0, 0, 0], by simp [hyperbolicSeed],
          hadm1 0 0 0, v 1, hy0', hy1', by ext i; fin_cases i <;> simp⟩
  · rcases hx1.eq_or_lt with hx1' | hx1'
    · rw [hx1']; simp only [one_mul]; rcases hy0.eq_or_lt with hy0' | hy0'
      · rw [← hy0']; exact hmono0 (by simp [hyperbolicSeed])
      · rcases hy1.eq_or_lt with hy1' | hy1'
        · rw [hy1']; exact hmono0 (by simp [hyperbolicSeed])
        · exact hmono1 ⟨![1, 1, 1], by simp [hyperbolicSeed], ![1, 0, 0], by simp [hyperbolicSeed],
            hadm1 1 1 0, v 1, hy0', hy1', by ext i; fin_cases i <;> simp⟩
    · have hp1 : (![v 0, 0, 0] : Fin 3 → ℝ) ∈
          iter hyperbolicDecomp.admissibleDirs 1 hyperbolicSeed :=
        ⟨![1, 0, 0], by simp [hyperbolicSeed], ![0, 0, 0], by simp [hyperbolicSeed], hadm0 0 0,
          v 0, hx0', hx1', by ext i; fin_cases i <;> simp⟩
      have hp2 : (![v 0, 1, v 0] : Fin 3 → ℝ) ∈
          iter hyperbolicDecomp.admissibleDirs 1 hyperbolicSeed :=
        ⟨![1, 1, 1], by simp [hyperbolicSeed], ![0, 1, 0], by simp [hyperbolicSeed], hadm0 1 1,
          v 0, hx0', hx1', by ext i; fin_cases i <;> simp [add_sub_cancel]⟩
      rcases hy0.eq_or_lt with hy0' | hy0'
      · rw [← hy0']; simp only [mul_zero]; exact hmono1 hp1
      · rcases hy1.eq_or_lt with hy1' | hy1'
        · rw [hy1']; simp only [mul_one]; exact hmono1 hp2
        · refine ⟨![v 0, 1, v 0], hp2, ![v 0, 0, 0], hp1, hadm1 (v 0) (v 0) 0, v 1, hy0', hy1', ?_⟩
          ext i; fin_cases i <;> simp [mul_comm, add_sub_cancel, mul_sub]

/-- The full lamination hull `hull hyperbolicDecomp.admissibleDirs hyperbolicSeed` stabilizes at
step 2 and equals `{(x, y, z) | z = x * y ∧ 0 ≤ x ≤ 1 ∧ 0 ≤ y ≤ 1}`. -/
theorem hull_hyperbolicSeed :
    hull hyperbolicDecomp.admissibleDirs hyperbolicSeed =
      {v : Fin 3 → ℝ | v 2 = v 0 * v 1 ∧ 0 ≤ v 0 ∧ v 0 ≤ 1 ∧ 0 ≤ v 1 ∧ v 1 ≤ 1} := by
  refine Subset.antisymm ?_ (iter_two_hyperbolicSeed ▸
    iter_subset_hull hyperbolicDecomp.admissibleDirs 2 hyperbolicSeed)
  rw [hull_def]; refine iUnion_subset fun t ↦ ?_
  induction t with
  | zero =>
    intro v hv; simp only [iter_zero] at hv; rw [← iter_two_hyperbolicSeed]
    have h0_mem := hyperbolicDecomp.zero_mem_admissibleDirs (by norm_num)
    exact (iter_le_succ_of_zero_mem h0_mem 0 _ |>.trans (iter_le_succ_of_zero_mem h0_mem 1 _)) hv
  | succ t ih => exact (step_mono ih).trans hyperbolicSurface_step_subset

/-- The lamination hull `hull hyperbolicDecomp.admissibleDirs hyperbolicSeed` of the 4-point seed
`hyperbolicSeed` is not semilinear. -/
theorem not_isSemilinear_hull_hyperbolicSeed :
    ¬ Convex.IsSemilinear (hull hyperbolicDecomp.admissibleDirs hyperbolicSeed) := by
  intro hsemi
  let f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun p ↦ ![p 0, p 0, p 1]
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r p ↦ by ext i; fin_cases i <;> simp }
  have hpre : f ⁻¹' hull hyperbolicDecomp.admissibleDirs hyperbolicSeed =
      {p : Fin 2 → ℝ | p 1 = (p 0) ^ 2 ∧ 0 ≤ p 0 ∧ p 0 ≤ 1} := by
    ext p; rw [Set.mem_preimage, hull_hyperbolicSeed]
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Set.mem_ofPred_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨h2, h0, h1, _⟩ ↦ ⟨by linarith [sq (p 0)], h0, h1⟩,
      fun ⟨h2, h0, h1⟩ ↦ ⟨by linarith [sq (p 0)], h0, h1, h0, h1⟩⟩
  exact Convex.not_isSemilinear_parabolaArc (hpre ▸ hsemi.preimage_linearMap f)

/-- Submodule of $2 \times 2$ upper-triangular real matrices. -/
def upperTriangularMat2 : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) where
  carrier := {A | A 1 0 = 0}
  zero_mem' := rfl
  add_mem' ha hb := by simp only [Set.mem_ofPred_eq, Matrix.add_apply] at ha hb ⊢; linarith
  smul_mem' c _ ha := by
    simp only [Set.mem_ofPred_eq, Matrix.smul_apply, smul_eq_mul] at ha ⊢; simp [ha]

@[simp, grind =]
theorem mem_upperTriangularMat2_iff {A : Matrix (Fin 2) (Fin 2) ℝ} :
    A ∈ upperTriangularMat2 ↔ A 1 0 = 0 := Iff.rfl

private def upperTriangularProj (i j : Fin 2) :
    ↥upperTriangularMat2 →ₗ[ℝ] ℝ where
  toFun A := A.1 i j; map_add' _ _ := rfl; map_smul' _ _ := rfl

private def utBasis01 : ↥upperTriangularMat2 := ⟨Matrix.of ![![0, 1], ![0, 0]], rfl⟩
private def utBasis00 : ↥upperTriangularMat2 := ⟨Matrix.of ![![1, 0], ![0, 0]], rfl⟩
private def utBasis11 : ↥upperTriangularMat2 := ⟨Matrix.of ![![0, 0], ![0, 1]], rfl⟩

private def utW : Fin 2 → Submodule ℝ ↥upperTriangularMat2
  | 0 => Submodule.span ℝ {utBasis00}
  | 1 => Submodule.span ℝ {utBasis11}

/-- The canonical decomposition $V = U \oplus W_0 \oplus W_1$ on the space `↥upperTriangularMat2`
of $2 \times 2$ upper-triangular matrices, with $U = \mathrm{span}\{E_{01}\}$,
$W_0 = \mathrm{span}\{E_{00}\}$, and $W_1 = \mathrm{span}\{E_{11}\}$. -/
noncomputable def upperTriangularDecomp : Decomp ↥upperTriangularMat2 2 where
  U := Submodule.span ℝ {utBasis01}
  W := utW
  isCompl_U_iSup := by
    have hU : ∀ A : ↥upperTriangularMat2,
        A ∈ Submodule.span ℝ ({utBasis01} : Set ↥upperTriangularMat2) ↔
          A.1 0 0 = 0 ∧ A.1 1 1 = 0 := fun A ↦ by
      rw [Submodule.mem_span_singleton]
      exact ⟨by rintro ⟨c, rfl⟩; simp [utBasis01], fun ⟨h00, h11⟩ ↦ ⟨A.1 0 1, by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [utBasis01, h00, h11, show A.1 1 0 = 0 from A.2]⟩⟩
    have hW : ∀ A : ↥upperTriangularMat2, A ∈ (⨆ i : Fin 2, utW i) ↔ A.1 0 1 = 0 := fun A ↦ by
      constructor
      · intro hA
        have hle : (⨆ i : Fin 2, utW i) ≤ LinearMap.ker (upperTriangularProj 0 1) := by
          refine iSup_le fun i ↦ ?_; fin_cases i
          · change Submodule.span ℝ ({utBasis00} : Set _) ≤ _
            rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]; rfl
          · change Submodule.span ℝ ({utBasis11} : Set _) ≤ _
            rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]; rfl
        exact hle hA
      · intro h01
        rw [show A = A.1 0 0 • utBasis00 + A.1 1 1 • utBasis11 by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [utBasis00, utBasis11, h01, show A.1 1 0 = 0 from A.2]]
        exact Submodule.add_mem _
          (Submodule.mem_iSup_of_mem 0 (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
          (Submodule.mem_iSup_of_mem 1 (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
    refine IsCompl.of_eq ?_ ?_
    · rw [eq_bot_iff]; rintro A ⟨hAU, hAW⟩; rw [Submodule.mem_bot]
      obtain ⟨h00, h11⟩ := (hU A).mp hAU; have h01 := (hW A).mp hAW
      ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h11, show A.1 1 0 = 0 from A.2]
    · rw [eq_top_iff]; intro A _
      let AU : ↥upperTriangularMat2 := ⟨Matrix.of ![![0, A.1 0 1], ![0, 0]], rfl⟩
      let AW : ↥upperTriangularMat2 := ⟨Matrix.of ![![A.1 0 0, 0], ![0, A.1 1 1]], rfl⟩
      rw [show A = AU + AW by
        ext i j; fin_cases i <;> fin_cases j <;> simp [AU, AW, show A.1 1 0 = 0 from A.2]]
      exact Submodule.add_mem_sup ((hU AU).mpr ⟨rfl, rfl⟩) ((hW AW).mpr rfl)
  indep_W := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]; intro s v hv hsum i hi; fin_cases i
    · have h0 : ∀ j ∈ s, j ≠ 0 → (v j).1 0 0 = 0 := fun j hj hne ↦ by
        have hj1 : j = 1 := by omega
        subst hj1; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hv 1 hj)
        simp [← hc, utBasis11]
      have h00 := congrArg (fun M : ↥upperTriangularMat2 ↦ M.1 0 0) hsum
      rw [show (∑ j ∈ s, v j).1 0 0 = ∑ j ∈ s, (v j).1 0 0 from by
          rw [Submodule.coe_sum, Matrix.sum_apply],
        Finset.sum_eq_single 0 h0 (fun hni ↦ (hni hi).elim)] at h00
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hv 0 hi)
      have hc0 : c = 0 := by simpa [← hc, utBasis00] using h00
      change v 0 = 0; rw [← hc, hc0, zero_smul]
    · have h1 : ∀ l ∈ s, l ≠ 1 → (v l).1 1 1 = 0 := fun l hl hne ↦ by
        have hl0 : l = 0 := by omega
        subst hl0; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hv 0 hl)
        simp [← hc, utBasis00]
      have h11 := congrArg (fun M : ↥upperTriangularMat2 ↦ M.1 1 1) hsum
      rw [show (∑ l ∈ s, v l).1 1 1 = ∑ l ∈ s, (v l).1 1 1 from by
          rw [Submodule.coe_sum, Matrix.sum_apply],
        Finset.sum_eq_single 1 h1 (fun hni ↦ (hni hi).elim)] at h11
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hv 1 hi)
      have hc0 : c = 0 := by
        have hvc : (v 1).1 1 1 = c := by
          have := congrArg (fun M : ↥upperTriangularMat2 ↦ M.1 1 1) hc
          simpa [utBasis11] using this.symm
        have hzero : (0 : ↥upperTriangularMat2).1 1 1 = 0 := rfl
        linarith [hvc, h11, hzero]
      change v 1 = 0; rw [← hc, hc0, zero_smul]

/-- Each coordinate subspace `upperTriangularDecomp.W i` is one-dimensional (`dim W_i = 1`). -/
theorem finrank_upperTriangularDecomp_W (i : Fin 2) :
    Module.finrank ℝ (upperTriangularDecomp.W i) = 1 := by
  fin_cases i
  · exact finrank_span_singleton fun h ↦ by
      have h0 := congrArg (fun M : ↥upperTriangularMat2 ↦ M.1 0 0) h; simp [utBasis00] at h0
  · exact finrank_span_singleton fun h ↦ by
      have h1 := congrArg (fun M : ↥upperTriangularMat2 ↦ M.1 1 1) h; simp [utBasis11] at h1

/-- Two $2 \times 2$ upper-triangular matrices differ along `upperTriangularDecomp.admissibleDirs`
if and only if their difference has determinant zero (`det (A - B) = 0`). -/
theorem sub_mem_admissibleDirs_iff_det_eq_zero (A B : ↥upperTriangularMat2) :
    A - B ∈ upperTriangularDecomp.admissibleDirs ↔
      Matrix.det ((A : Matrix (Fin 2) (Fin 2) ℝ) - (B : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
  have h10 : ((A : Matrix (Fin 2) (Fin 2) ℝ) - (B : Matrix (Fin 2) (Fin 2) ℝ)) 1 0 = 0 := by
    simp [show A.1 1 0 = 0 from A.2, show B.1 1 0 = 0 from B.2]
  rw [Matrix.det_fin_two, h10, mul_zero, sub_zero, mul_eq_zero, Decomp.mem_admissibleDirs_iff]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp hi
    change u ∈ Submodule.span ℝ ({utBasis01} : Set ↥upperTriangularMat2) at hu
    obtain ⟨cu, rfl⟩ := Submodule.mem_span_singleton.mp hu; fin_cases i
    · change w ∈ utW 0 at hw; rw [utW, Submodule.mem_span_singleton] at hw
      obtain ⟨cw, rfl⟩ := hw; right
      have h11 := congrArg (fun M : ↥upperTriangularMat2 ↦ M.1 1 1) huw
      simpa [utBasis01, utBasis00] using h11.symm
    · change w ∈ utW 1 at hw; rw [utW, Submodule.mem_span_singleton] at hw
      obtain ⟨cw, rfl⟩ := hw; left
      have h00 := congrArg (fun M : ↥upperTriangularMat2 ↦ M.1 0 0) huw
      simpa [utBasis01, utBasis11] using h00.symm
  · rintro (h00 | h11)
    · refine ⟨1, ?_⟩
      change A - B ∈ Submodule.span ℝ ({utBasis01} : Set ↥upperTriangularMat2) ⊔ utW 1
      rw [show A - B = (A - B).1 0 1 • utBasis01 + (A - B).1 1 1 • utBasis11 by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [utBasis01, utBasis11, h00, show (A - B).1 1 0 = 0 from (A - B).2]]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
        (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    · refine ⟨0, ?_⟩
      change A - B ∈ Submodule.span ℝ ({utBasis01} : Set ↥upperTriangularMat2) ⊔ utW 0
      rw [show A - B = (A - B).1 0 1 • utBasis01 + (A - B).1 0 0 • utBasis00 by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [utBasis01, utBasis00, h11, show (A - B).1 1 0 = 0 from (A - B).2]]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
        (Submodule.smul_mem _ _ (Submodule.subset_span rfl))

end Benchmarks

end Lamination
end Papers.arxiv_2608_07794
