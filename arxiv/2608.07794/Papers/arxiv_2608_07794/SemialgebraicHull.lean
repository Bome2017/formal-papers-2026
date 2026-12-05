module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Saugata Basu, Hamidreza Amini Khorasgani,
Hemanta K. Maji, and Hai H. Nguyen, "Solving polynomial inequalities over spaces of convex sets and
applications", arXiv:2608.07794 (v1), https://arxiv.org/abs/2608.07794v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2608_07794.FiberReconstruction
public import Papers.arxiv_2608_07794.GridReduction

/-!
# Unconditional Semialgebraic Hull Reconstruction, Constructive Formulas, and Figure Benchmarks

Bridges the grid-fiber inequality system reduction (`GridReduction`) with the good-closure solver
and fiber-interpolation engine (`FiberReconstruction`) to establish unconditional regularity of
base grid fibers, binder-faithful semialgebraicity and syntactic quantifier-free formula
algorithms for lamination hulls over sufficiently fine grids, and concrete planar hemihedron
benchmarks.

## Main declarations

- `Lamination.Decomp.hull_eq_self_of_isEmpty`,
  `Lamination.Decomp.isHemihedron_fiberAt_hull_of_isSufficientlyFineGrid`,
  `Lamination.Decomp.isSemilinear_fiberAt_hull_of_isSufficientlyFineGrid`,
  `Lamination.Decomp.isSemialgebraicSet_fiberAt_hull_of_isSufficientlyFineGrid`,
  `Lamination.Decomp.isSemilinear_fiberGrid_hull_of_isSufficientlyFineGrid`,
  `Lamination.Decomp.isSemialgebraicSet_fiberGrid_hull_of_isSufficientlyFineGrid`: unconditional
  hemihedral, semilinear, and semialgebraic regularity of lamination hull grid fibers.
- `Lamination.Decomp.isSemialgebraicSet_hull_inter_nonGridCoords`,
  `Lamination.Decomp.hull_eq_iUnion_nonGridCoords`,
  `Lamination.Decomp.isSemialgebraicSet_hull_of_isSufficientlyFineGrid`,
  `Lamination.Decomp.reconstructOrderQFFormula`, `Lamination.Decomp.reconstructHullQFFormula`,
  `Lamination.Decomp.realizeSet_reconstructHullQFFormula`: semialgebraicity of non-grid strata and
  syntactic formula reconstruction from base grid-fiber descriptions (`prop:struc`).
- `Lamination.Decomp.isSemialgebraicSet_hull_of_exists_isSufficientlyFineGrid`,
  `Lamination.Decomp.laminarHullOfFineGridQFFormula`,
  `Lamination.Decomp.realizeSet_laminarHullOfFineGridQFFormula`: semialgebraicity and end-to-end
  quantifier-free formula construction for fine-gridded seed sets (`prop:laminar`).
- `Convex.figHemihedraExampleA`, `Convex.isHemihedron_figHemihedraExampleA`,
  `Convex.figOurSolParams`, `Convex.isHemihedron_smallestSol_figOurSolParams_zero`,
  `Convex.isHemihedron_smallestSol_figOurSolParams_one`, `Convex.convex_figOurSolThreePieceUnion`,
  `Convex.smallestSol_figOurSolParams_zero_eq_threePieceUnion`,
  `Convex.convex_figOurSolThreePieceUnion_one`,
  `Convex.smallestSol_figOurSolParams_one_eq_threePieceUnion`: planar hemihedron and smallest
  solution benchmarks (`fig:hemihedra-eg`, `fig:our-sol`).

## Source correspondence

- `arxiv-laminar.tex` (`arXiv:2608.07794v1`):
  - `\label{prop:struc}` (lines 999–1099):
    `Lamination.Decomp.isHemihedron_fiberAt_hull_of_isSufficientlyFineGrid`,
    `Lamination.Decomp.isSemilinear_fiberAt_hull_of_isSufficientlyFineGrid`,
    `Lamination.Decomp.isSemialgebraicSet_fiberAt_hull_of_isSufficientlyFineGrid`,
    `Lamination.Decomp.isSemilinear_fiberGrid_hull_of_isSufficientlyFineGrid`,
    `Lamination.Decomp.isSemialgebraicSet_fiberGrid_hull_of_isSufficientlyFineGrid`,
    `Lamination.Decomp.isSemialgebraicSet_hull_inter_nonGridCoords`,
    `Lamination.Decomp.hull_eq_iUnion_nonGridCoords`,
    `Lamination.Decomp.isSemialgebraicSet_hull_of_isSufficientlyFineGrid`,
    `Lamination.Decomp.reconstructOrderQFFormula`, `Lamination.Decomp.reconstructHullQFFormula`,
    `Lamination.Decomp.realizeSet_reconstructHullQFFormula`.
  - `\label{prop:laminar}` (lines 1101–1118):
    `Lamination.Decomp.isSemialgebraicSet_hull_of_exists_isSufficientlyFineGrid`,
    `Lamination.Decomp.laminarHullOfFineGridQFFormula`,
    `Lamination.Decomp.realizeSet_laminarHullOfFineGridQFFormula`.
- `arxiv-fig-hemihedra-eg.tex` (`arXiv:2608.07794v1`):
  - `\label{fig:hemihedra-eg}` (lines 13–38): `Convex.figHemihedraExampleA`,
    `Convex.isHemihedron_figHemihedraExampleA`.
- `arxiv-fig-our-sol.tex` and
  `arxiv-system-algebra.tex` (`arXiv:2608.07794v1`):
  - `\label{fig:our-sol}` (`arxiv-system-algebra.tex` lines 544–554): `Convex.figOurSolParams`,
    `Convex.isHemihedron_smallestSol_figOurSolParams_zero`,
    `Convex.isHemihedron_smallestSol_figOurSolParams_one`,
    `Convex.convex_figOurSolThreePieceUnion`,
    `Convex.smallestSol_figOurSolParams_zero_eq_threePieceUnion`,
    `Convex.convex_figOurSolThreePieceUnion_one`,
    `Convex.smallestSol_figOurSolParams_one_eq_threePieceUnion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07794
open Set _root_.Convex
open scoped Pointwise

/-! ### 1. Unconditional Regularity of Grid Fibers -/

namespace Lamination
open Convex
section UnconditionalFibers

private lemma iter_empty_succ {V : Type*} [AddCommGroup V] [Module ℝ V] (t : ℕ) (S : Set V) :
    iter (∅ : Set V) (t + 1) S = ∅ := by rw [iter_succ]; ext z; simp

/-- When `Fin k` is empty (in particular for `k = 0`), the admissible direction set of `D` is
empty and `hull D.admissibleDirs S` equals `S`. -/
theorem Decomp.hull_eq_self_of_isEmpty {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    [IsEmpty (Fin k)] (D : Decomp V k) (S : Set V) : hull D.admissibleDirs S = S := by
  have hadm : D.admissibleDirs = ∅ := by ext x; simp
  rw [hadm]; refine Subset.antisymm (hull_def ∅ S ▸ iUnion_subset fun t ↦ ?_) (subset_hull ∅ S)
  cases t with | zero => simp | succ t => rw [iter_empty_succ]; exact empty_subset S

private lemma fiberGrid_eq_biUnion_fiberAt {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    (D : Decomp V k) (T A : Set V) : D.fiberGrid T A = ⋃ w ∈ A, D.fiberAt T w := by
  ext v; simp only [D.mem_fiberGrid_iff, mem_iUnion, D.mem_fiberAt_iff]
  exact ⟨fun ⟨hvT, hproj⟩ ↦ ⟨D.projTotal v, hproj, rfl, hvT⟩,
    fun ⟨w, hwA, hvw, hvT⟩ ↦ ⟨hvT, hvw ▸ hwA⟩⟩
private lemma isSemilinear_of_finite {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {F : Set V} (hF : F.Finite) : Convex.IsSemilinear F := by
  rw [show F = ⋃ x ∈ F, ({x} : Set V) by ext; simp]
  exact Convex.IsSemilinear.biUnion hF fun x _ ↦ Convex.isSemilinear_singleton x

/-- Over a finite-dimensional real normed space, for `0 < k`, a finite seed set `S`, and any
sufficiently fine grid `G` for `S`, every base fiber `D.fiberAt (hull D.admissibleDirs S) w` over
`w ∈ D.gridSet G` is a hemihedron. -/
theorem Decomp.isHemihedron_fiberAt_hull_of_isSufficientlyFineGrid {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ}
    (D : Decomp V k) (hk : 0 < k) {S : Set V} (hS : S.Finite) {G : Fin k → Set V}
    (hfine : D.IsSufficientlyFineGrid G S) {w : V} (hw : w ∈ D.gridSet G) :
    Convex.IsHemihedron (D.fiberAt (hull D.admissibleDirs S) w) := by
  let wGF : ↥(D.finite_gridSet (fun i ↦ (hfine.1 i).1)).toFinset :=
    ⟨w, (Set.Finite.mem_toFinset _).mpr hw⟩
  rw [show D.fiberAt (hull D.admissibleDirs S) w = D.fiberAt (hull D.admissibleDirs S) (wGF : V)
    from rfl, D.fiberAt_hull_eq_smallestSol_of_isSufficientlyFineGrid hk hS hfine wGF]
  exact Convex.isHemihedron_smallestSol_of_hemihedraUnionFamily _
    (fun p ↦ by rw [seedParamAssign_apply]; exact Convex.singleton_mem_hemihedraUnionFamily p.1) wGF

section FiniteDimModule
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {k : ℕ}

/-- Over any finite-dimensional real vector space, for `0 < k`, a finite seed set `S`, and any
sufficiently fine grid `G` for `S`, every base fiber `D.fiberAt (hull D.admissibleDirs S) w` over
`w ∈ D.gridSet G` is semilinear. -/
theorem Decomp.isSemilinear_fiberAt_hull_of_isSufficientlyFineGrid
    (D : Decomp V k) (hk : 0 < k) {S : Set V} (hS : S.Finite) {G : Fin k → Set V}
    (hfine : D.IsSufficientlyFineGrid G S) {w : V} (hw : w ∈ D.gridSet G) :
    Convex.IsSemilinear (D.fiberAt (hull D.admissibleDirs S) w) := by
  let wGF : ↥(D.finite_gridSet (fun i ↦ (hfine.1 i).1)).toFinset :=
    ⟨w, (Set.Finite.mem_toFinset _).mpr hw⟩
  rw [show D.fiberAt (hull D.admissibleDirs S) w = D.fiberAt (hull D.admissibleDirs S) (wGF : V)
    from rfl, D.fiberAt_hull_eq_smallestSol_of_isSufficientlyFineGrid hk hS hfine wGF]
  exact Convex.isSemilinear_smallestSol_of_singletons _
    (fun p ↦ ⟨p.1, seedParamAssign_apply _ p⟩) wGF

/-- Over any finite-dimensional real vector space, for `0 < k`, a finite seed set `S`, and any
sufficiently fine grid `G` for `S`, every base fiber `D.fiberAt (hull D.admissibleDirs S) w` over
`w ∈ D.gridSet G` is semialgebraic. -/
theorem Decomp.isSemialgebraicSet_fiberAt_hull_of_isSufficientlyFineGrid
    (D : Decomp V k) (hk : 0 < k) {S : Set V} (hS : S.Finite) {G : Fin k → Set V}
    (hfine : D.IsSufficientlyFineGrid G S) {w : V} (hw : w ∈ D.gridSet G) :
    Convex.IsSemialgebraicSet (D.fiberAt (hull D.admissibleDirs S) w) :=
  (D.isSemilinear_fiberAt_hull_of_isSufficientlyFineGrid hk hS hfine hw).isSemialgebraicSet

/-- Over any finite-dimensional real vector space and for every `k : ℕ`, if `S` is finite and `G`
is a sufficiently fine grid for `S`, then the grid-fiber union
`D.fiberGrid (hull D.admissibleDirs S) (D.gridSet G)` is semilinear. -/
theorem Decomp.isSemilinear_fiberGrid_hull_of_isSufficientlyFineGrid
    (D : Decomp V k) {S : Set V} (hS : S.Finite) {G : Fin k → Set V}
    (hfine : D.IsSufficientlyFineGrid G S) :
    Convex.IsSemilinear (D.fiberGrid (hull D.admissibleDirs S) (D.gridSet G)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [D.hull_eq_self_of_isEmpty S]
    exact isSemilinear_of_finite (hS.subset fun _ hv ↦ (D.mem_fiberGrid_iff.mp hv).1)
  · rw [fiberGrid_eq_biUnion_fiberAt]
    exact Convex.IsSemilinear.biUnion (D.finite_gridSet fun i ↦ (hfine.1 i).1) fun w hw ↦
      D.isSemilinear_fiberAt_hull_of_isSufficientlyFineGrid hk hS hfine hw

/-- Over any finite-dimensional real vector space and for every `k : ℕ`, if `S` is finite and `G`
is a sufficiently fine grid for `S`, then the grid-fiber union
`D.fiberGrid (hull D.admissibleDirs S) (D.gridSet G)` is semialgebraic. -/
theorem Decomp.isSemialgebraicSet_fiberGrid_hull_of_isSufficientlyFineGrid
    (D : Decomp V k) {S : Set V} (hS : S.Finite) {G : Fin k → Set V}
    (hfine : D.IsSufficientlyFineGrid G S) :
    Convex.IsSemialgebraicSet (D.fiberGrid (hull D.admissibleDirs S) (D.gridSet G)) :=
  (D.isSemilinear_fiberGrid_hull_of_isSufficientlyFineGrid hS hfine).isSemialgebraicSet

end FiniteDimModule
end UnconditionalFibers

/-! ### 3. Unconditional Hull Semialgebraicity and Constructive Reconstruction -/

section HullReconstruction

/-- For any finite subset `S` of a finite-dimensional real vector space, any sufficiently fine grid
`G` for `S`, and any subset `ℐ : Finset (Fin k)`, the non-grid coordinate stratum
`{v ∈ hull D.admissibleDirs S | D.nonGridCoords G v = ℐ}` is semialgebraic. -/
theorem Decomp.isSemialgebraicSet_hull_inter_nonGridCoords {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] {k : ℕ} (D : Decomp V k) {S : Set V} (hS : S.Finite)
    {G : Fin k → Set V} (hfine : D.IsSufficientlyFineGrid G S) (ℐ : Finset (Fin k)) :
    Convex.IsSemialgebraicSet {v ∈ hull D.admissibleDirs S | D.nonGridCoords G v = ℐ} := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [D.hull_eq_self_of_isEmpty S]
    exact (isSemilinear_of_finite (hS.subset (Set.sep_subset S _))).isSemialgebraicSet
  · exact isSemialgebraicSet_hull_inter_nonGridCoords_of_fibers D S G hfine
      (fun w hw ↦ D.isSemialgebraicSet_fiberAt_hull_of_isSufficientlyFineGrid hk hS hfine hw) ℐ

/-- Partition of `hull D.admissibleDirs S` across all subsets `ℐ : Finset (Fin k)` of non-grid
coordinates relative to `G`. -/
theorem Decomp.hull_eq_iUnion_nonGridCoords {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    (D : Decomp V k) (S : Set V) (G : Fin k → Set V) :
    hull D.admissibleDirs S =
      ⋃ ℐ : Finset (Fin k), {v ∈ hull D.admissibleDirs S | D.nonGridCoords G v = ℐ} := by
  ext v; simp

/-- Over any finite-dimensional real vector space and for every `k : ℕ`, if `S` is finite and `G`
is a sufficiently fine grid for `S`, then `hull D.admissibleDirs S` is semialgebraic. -/
theorem Decomp.isSemialgebraicSet_hull_of_isSufficientlyFineGrid {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] {k : ℕ} (D : Decomp V k) {S : Set V} (hS : S.Finite)
    {G : Fin k → Set V} (hfine : D.IsSufficientlyFineGrid G S) :
    Convex.IsSemialgebraicSet (hull D.admissibleDirs S) := by
  rw [D.hull_eq_iUnion_nonGridCoords S G]
  exact Convex.IsSemialgebraicSet.iUnion fun ℐ ↦
    D.isSemialgebraicSet_hull_inter_nonGridCoords hS hfine ℐ

private noncomputable def projWMemGridQFFormula {d k : ℕ} (D : Decomp (Fin d → ℝ) k)
    (G : Fin k → Finset (Fin d → ℝ)) (i : Fin k) : RealQFFormula d :=
  RealQFFormula.biUnion (G i) fun x₀ ↦
    ((QFAffineFormula.singleton x₀).preimageAffine (D.projW i).toAffineMap).toRealQFFormula

private lemma realizeSet_projWMemGridQFFormula {d k : ℕ} (D : Decomp (Fin d → ℝ) k)
    (G : Fin k → Finset (Fin d → ℝ)) (i : Fin k) :
    (projWMemGridQFFormula D G i).realizeSet =
      {v : Fin d → ℝ | D.projW i v ∈ (G i : Set (Fin d → ℝ))} := by
  ext v; simp [projWMemGridQFFormula]

private noncomputable def nonGridCoordsEqQFFormula {d k : ℕ} (D : Decomp (Fin d → ℝ) k)
    (G : Fin k → Finset (Fin d → ℝ)) (ℐ : Finset (Fin k)) : RealQFFormula d := by
  classical
  exact (RealQFFormula.biInter ℐ fun i ↦ (projWMemGridQFFormula D G i).not).and
    (RealQFFormula.biInter (Finset.univ \ ℐ) fun i ↦ projWMemGridQFFormula D G i)

private lemma realizeSet_nonGridCoordsEqQFFormula {d k : ℕ} (D : Decomp (Fin d → ℝ) k)
    (G : Fin k → Finset (Fin d → ℝ)) (ℐ : Finset (Fin k)) :
    (nonGridCoordsEqQFFormula D G ℐ).realizeSet =
      {v : Fin d → ℝ | D.nonGridCoords (fun i ↦ (G i : Set (Fin d → ℝ))) v = ℐ} := by
  classical
  ext v
  simp only [nonGridCoordsEqQFFormula, RealQFFormula.realizeSet_and,
    RealQFFormula.realizeSet_biInter, RealQFFormula.realizeSet_not,
    realizeSet_projWMemGridQFFormula, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq,
    Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.ext_iff, Decomp.mem_nonGridCoords_iff]
  exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨fun hnot ↦ by_contra fun hi ↦ hnot (h2 i hi), fun hi ↦ h1 i hi⟩,
    fun h ↦ ⟨fun i hi ↦ (h i).mpr hi, fun i hi ↦ by_contra fun hnot ↦ hi ((h i).mp hnot)⟩⟩

private def stepCombLocus {d k : ℕ} (D : Decomp (Fin d → ℝ) k) (i : Fin k) (N : ℕ)
    (Z : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {v : Fin d → ℝ | ∃ (w : Fin N → ℝ) (pts : Fin N → (Fin d → ℝ)),
    (∀ r, 0 ≤ w r) ∧ ∑ r, w r = 1 ∧ ∑ r, w r • pts r = v ∧
      (∀ r, pts r ∈ Z) ∧ (∀ r, ∀ q ≠ i, D.projW q (pts r) = D.projW q v)}

private noncomputable def stepCombLocusQFFormula {d k : ℕ} (D : Decomp (Fin d → ℝ) k) (i : Fin k)
    (N : ℕ) (prev : RealQFFormula d) : RealQFFormula d :=
  let σ := Fin N ⊕ (Fin N × Fin d)
  let wVar (r : Fin N) : RealQFFormula.Term ((ℝ ⊕ Fin d) ⊕ σ) := .var (Sum.inr (Sum.inl r))
  let ptVar (r : Fin N) (j : Fin d) : RealQFFormula.Term ((ℝ ⊕ Fin d) ⊕ σ) :=
    .var (Sum.inr (Sum.inr (r, j)))
  let vVar (j : Fin d) : RealQFFormula.Term ((ℝ ⊕ Fin d) ⊕ σ) := .var (Sum.inl (Sum.inr j))
  let projTerm (q : Fin k) (m : Fin d)
      (vec : Fin d → RealQFFormula.Term ((ℝ ⊕ Fin d) ⊕ σ)) :
      RealQFFormula.Term ((ℝ ⊕ Fin d) ⊕ σ) :=
    RealQFFormula.finSumTerm fun j : Fin d ↦
      RealQFFormula.mulTerm (.var (Sum.inl (Sum.inl (D.projW q (Pi.single j 1) m)))) (vec j)
  RealQFFormula.elimExistsFinite σ
    ((FirstOrder.Language.Formula.iInf fun r : Fin N ↦
        RealQFFormula.leFormula RealQFFormula.zeroTerm (wVar r)) ⊓
      FirstOrder.Language.Term.equal (RealQFFormula.finSumTerm wVar) RealQFFormula.oneTerm ⊓
      (FirstOrder.Language.Formula.iInf fun j : Fin d ↦
        FirstOrder.Language.Term.equal
          (RealQFFormula.finSumTerm fun r : Fin N ↦ RealQFFormula.mulTerm (wVar r) (ptVar r j))
          (vVar j)) ⊓
      (FirstOrder.Language.Formula.iInf fun r : Fin N ↦
        RealQFFormula.pullWitness prev (fun j ↦ Sum.inr (Sum.inr (r, j)))) ⊓
      (FirstOrder.Language.Formula.iInf fun r : Fin N ↦
        FirstOrder.Language.Formula.iInf fun q : {q : Fin k // q ≠ i} ↦
          FirstOrder.Language.Formula.iInf fun m : Fin d ↦
            FirstOrder.Language.Term.equal (projTerm q.1 m (ptVar r)) (projTerm q.1 m vVar)))

private lemma realizeSet_stepCombLocusQFFormula {d k : ℕ} (D : Decomp (Fin d → ℝ) k) (i : Fin k)
    (N : ℕ) (prev : RealQFFormula d) :
    (stepCombLocusQFFormula D i N prev).realizeSet = stepCombLocus D i N prev.realizeSet := by
  have hproj_eval (q : Fin k) (m : Fin d) (y : Fin d → ℝ) :
      D.projW q y m = ∑ j : Fin d, D.projW q (Pi.single j 1) m * y j := by
    have hy : y = ∑ j : Fin d, y j • Pi.single j (1 : ℝ) := by ext j; simp [Pi.single_apply]
    conv_lhs => rw [hy, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  ext v
  simp only [stepCombLocusQFFormula, RealQFFormula.mem_realizeSet_elimExistsFinite_iff,
    FirstOrder.Language.Formula.realize_inf, FirstOrder.Language.Formula.realize_iInf,
    RealQFFormula.realize_leFormula, RealQFFormula.realize_zeroTerm,
    FirstOrder.Language.Formula.realize_equal, RealQFFormula.realize_finSumTerm,
    RealQFFormula.realize_oneTerm, RealQFFormula.realize_mulTerm,
    RealQFFormula.realize_pullWitness, FirstOrder.Language.Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, id_eq, stepCombLocus, mem_ofPred_eq]
  constructor
  · rintro ⟨z, ⟨⟨⟨⟨hw0, hw1⟩, hsum⟩, hpts⟩, hproj⟩⟩
    refine ⟨fun r ↦ z (Sum.inl r), fun r j ↦ z (Sum.inr (r, j)), hw0, hw1,
      funext fun j ↦ by simpa [Finset.sum_apply] using hsum j, hpts, fun r q hqi ↦ ?_⟩
    ext m; rw [hproj_eval q m, hproj_eval q m]; exact hproj r ⟨q, hqi⟩ m
  · rintro ⟨w, pts, hw0, hw1, hsum, hpts, hproj⟩
    refine ⟨Sum.elim w (fun p : Fin N × Fin d ↦ pts p.1 p.2),
      ⟨⟨⟨⟨hw0, hw1⟩, fun j ↦ by simpa [Finset.sum_apply] using congrFun hsum j⟩, hpts⟩,
        fun r q m ↦ ?_⟩⟩
    rw [← hproj_eval q.1 m, ← hproj_eval q.1 m]; exact congrFun (hproj r q.1 q.2) m

/-- Recursive syntactic quantifier-free formula constructor producing a `RealQFFormula d` for the
`order`-ordered non-grid stratum starting from a quantifier-free description `φBase` of the
grid-fiber union (`prop:struc`): purely Boolean conjunction at `[]`, and syntactic first-order
existential quantifier elimination (`RealQFFormula.elimExistsFinite`) at `i :: rest`. -/
noncomputable def Decomp.reconstructOrderQFFormula {d k : ℕ} (D : Decomp (Fin d → ℝ) k)
    (G : Fin k → Finset (Fin d → ℝ)) (φBase : RealQFFormula d) : List (Fin k) → RealQFFormula d
  | [] => (nonGridCoordsEqQFFormula D G ∅).and φBase
  | i :: rest =>
    let prev := D.reconstructOrderQFFormula G φBase rest
    let N := Module.finrank ℝ D.U + Module.finrank ℝ (D.W i) + 1
    (nonGridCoordsEqQFFormula D G (i :: rest).toFinset).and (stepCombLocusQFFormula D i N prev)

/-- Constructive quantifier-free formula reconstructing `hull D.admissibleDirs S` on `Fin d → ℝ`
from `(D, G, φBase)` alone by disjoining `reconstructOrderQFFormula` over all subsets
`ℐ : Finset (Fin k)` and all injective orderings `σ : Fin ℐ.card → Fin k` of `ℐ`. -/
noncomputable def Decomp.reconstructHullQFFormula {d k : ℕ} (D : Decomp (Fin d → ℝ) k)
    (G : Fin k → Finset (Fin d → ℝ)) (φBase : RealQFFormula d) : RealQFFormula d := by
  classical
  exact RealQFFormula.biUnion Finset.univ fun ℐ : Finset (Fin k) ↦
    RealQFFormula.biUnion
      (Finset.univ.filter fun σ : Fin ℐ.card → Fin k ↦
        Function.Injective σ ∧ (List.ofFn σ).toFinset = ℐ)
      fun σ ↦ D.reconstructOrderQFFormula G φBase (List.ofFn σ)
theorem Decomp.reconstructHullQFFormula_def {d k : ℕ} (D : Decomp (Fin d → ℝ) k)
    (G : Fin k → Finset (Fin d → ℝ)) (φBase : RealQFFormula d) :
    D.reconstructHullQFFormula G φBase = by
      classical
      exact RealQFFormula.biUnion Finset.univ fun ℐ : Finset (Fin k) ↦
        RealQFFormula.biUnion
          (Finset.univ.filter fun σ : Fin ℐ.card → Fin k ↦
            Function.Injective σ ∧ (List.ofFn σ).toFinset = ℐ)
          fun σ ↦ D.reconstructOrderQFFormula G φBase (List.ofFn σ) := by rfl

private lemma allInGrid_of_isGridded {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    (D : Decomp V k) (G : Fin k → Set V) (rem : List (Fin k)) (T : WitnessTree V k)
    (h : D.IsGridded G rem T) : D.AllInGrid G rem T.val := by cases rem <;> cases T <;> simp_all

private lemma stepCombLocus_gridded_iff {d k : ℕ} (D : Decomp (Fin d → ℝ) k)
    (G : Fin k → Set (Fin d → ℝ)) (S : Set (Fin d → ℝ)) {i : Fin k} {rest : List (Fin k)}
    (hnd : (i :: rest).Nodup) (v : Fin d → ℝ) :
    (D.nonGridCoords G v = (i :: rest).toFinset ∧
        ∃ T, D.IsGriddedWitnessTreeFor G (i :: rest) S T v) ↔
      D.nonGridCoords G v = (i :: rest).toFinset ∧
        v ∈ stepCombLocus D i (Module.finrank ℝ D.U + Module.finrank ℝ (D.W i) + 1)
          {u | D.nonGridCoords G u = rest.toFinset ∧
            ∃ Tr, D.IsGriddedWitnessTreeFor G rest S Tr u} := by
  classical
  constructor
  · rintro ⟨-, T, ⟨rfl, hWit⟩, -, hcoords, hGrid⟩
    cases T with
    | leaf _ => simp at hGrid
    | node v₀ dir children =>
      rw [D.isGridded_cons_node_iff] at hGrid; rcases hGrid with ⟨_, rfl, hGrid_ch⟩
      rw [D.isWitnessTree_node_iff] at hWit
      rcases hWit with ⟨hne_ch, hwpos, hwsum1, hv_eq, hproj, hWit_ch⟩
      simp only [WitnessTree.val_node] at hcoords hv_eq hproj ⊢
      refine ⟨hcoords.symm, ?_⟩
      have hnd_rest := (List.nodup_cons.mp hnd).2; have hi_nmem := (List.nodup_cons.mp hnd).1
      have hch_mem (p : ℝ × WitnessTree (Fin d → ℝ) k) (hp : p ∈ children) :
          D.nonGridCoords G p.2.val = rest.toFinset ∧
            ∃ Tr, D.IsGriddedWitnessTreeFor G rest S Tr p.2.val := by
        have hp_grid := hGrid_ch p hp; have hp_all := allInGrid_of_isGridded D G rest p.2 hp_grid
        have hp_nonGrid : D.nonGridCoords G p.2.val = rest.toFinset := by
          ext q; rw [Decomp.mem_nonGridCoords_iff, List.mem_toFinset]; constructor
          · intro hq; by_contra hq_nmem; exact hq (hp_all q hq_nmem)
          · intro hq; rw [hproj p hp q fun h ↦ hi_nmem (h ▸ hq)]
            exact (Decomp.mem_nonGridCoords_iff D).mp
              (by rw [← hcoords, List.mem_toFinset]; exact List.mem_cons_of_mem dir hq)
        exact ⟨hp_nonGrid, p.2, ⟨rfl, hWit_ch p hp⟩, hnd_rest, hp_nonGrid.symm, hp_grid⟩
      let cs : Fin children.length → (Fin d → ℝ) := fun r ↦ (children.get r).2.val
      let ls : Fin children.length → ℝ := fun r ↦ (children.get r).1
      have hcs_sum : ∑ r : Fin children.length, ls r • cs r = v₀ := by
        rw [← hv_eq, ← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp [ls, cs]
      have hls_sum : ∑ r : Fin children.length, ls r = 1 := by
        rw [← hwsum1, ← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp [ls]
      obtain ⟨κ, _, q, μ, hq_sub, hq_aff, hμ_pos, hμ_sum, hqv₀⟩ :=
        eq_pos_convex_span_of_mem_convexHull (mem_convexHull_of_exists_fintype ls cs
          (fun r ↦ (hwpos _ (List.get_mem _ _)).le) hls_sum (fun r ↦ mem_range_self r) hcs_sum)
      choose idx hidx using fun a : κ ↦ hq_sub (mem_range_self a)
      have hspan_le : vectorSpan ℝ (Set.range q) ≤ (D.U ⊔ D.W dir : Submodule ℝ (Fin d → ℝ)) := by
        have hne_κ : Nonempty κ := by by_contra! hemp; have h0 : ∑ a : κ, μ a = 0 := by simp
                                      linarith
        obtain ⟨a₀⟩ := hne_κ
        rw [vectorSpan_range_eq_span_range_vsub_right_ne ℝ q a₀, Submodule.span_le]
        rintro _ ⟨a, rfl⟩; change q a.1 - q a₀ ∈ (D.U ⊔ D.W dir : Submodule ℝ (Fin d → ℝ))
        rw [D.sub_mem_U_sup_W_iff dir]; intro j hj; rw [← hidx a.1, ← hidx a₀]
        exact (hproj _ (List.get_mem children (idx a.1)) j hj).trans
          (hproj _ (List.get_mem children (idx a₀)) j hj).symm
      have hfin_le : Fintype.card κ ≤ Module.finrank ℝ D.U + Module.finrank ℝ (D.W dir) + 1 := by
        have h1 := hq_aff.card_le_finrank_succ; have h2 := Submodule.finrank_mono hspan_le
        have h3 := Submodule.finrank_add_le_finrank_add_finrank D.U (D.W dir); omega
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card κ ≤
        Fintype.card (Fin (Module.finrank ℝ D.U + Module.finrank ℝ (D.W dir) + 1)) by
          simpa using hfin_le)
      have hne_ch0 : 0 < children.length := List.length_pos_of_ne_nil hne_ch
      let w := Function.extend e μ (fun _ ↦ (0 : ℝ))
      let pts := Function.extend e q (fun _ ↦ cs ⟨0, hne_ch0⟩)
      have hpts_prop {P : (Fin d → ℝ) → Prop} (hP : ∀ r : Fin children.length, P (cs r))
          (r : Fin (Module.finrank ℝ D.U + Module.finrank ℝ (D.W dir) + 1)) : P (pts r) := by
        by_cases hr : ∃ a, e a = r
        · obtain ⟨a, rfl⟩ := hr; simpa [pts, e.injective.extend_apply, ← hidx a] using hP (idx a)
        · simpa [pts, Function.extend_apply' _ _ _ hr] using hP ⟨0, hne_ch0⟩
      refine ⟨w, pts, fun r ↦ ?_, ?_, ?_, hpts_prop fun r ↦ hch_mem _ (List.get_mem _ _),
        fun r q' hq' ↦ hpts_prop (P := fun x ↦ D.projW q' x = D.projW q' v₀)
          (fun s ↦ hproj _ (List.get_mem _ s) q' hq') r⟩
      · by_cases hr : ∃ a, e a = r
        · obtain ⟨a, rfl⟩ := hr; simpa [w, e.injective.extend_apply] using (hμ_pos a).le
        · simp [w, Function.extend_apply' _ _ _ hr]
      · rw [← hμ_sum]; exact (Fintype.sum_of_injective e e.injective μ w
          (fun r hr ↦ by simp [w, Function.extend_apply' _ _ _ hr])
          (fun a ↦ by simp [w, e.injective.extend_apply])).symm
      · rw [← hqv₀]; exact (Fintype.sum_of_injective e e.injective (fun a ↦ μ a • q a)
          (fun r ↦ w r • pts r) (fun r hr ↦ by simp [w, Function.extend_apply' _ _ _ hr])
          (fun a ↦ by simp [w, pts, e.injective.extend_apply])).symm
  · rintro ⟨hv_coords, w, pts, hw0, hw1, hv_eq, hpts, hproj⟩
    refine ⟨hv_coords, ?_⟩
    let M := Module.finrank ℝ D.U + Module.finrank ℝ (D.W i) + 1
    choose Tr hTr using fun r : Fin M ↦ (hpts r).2
    let posFin : Finset (Fin M) := Finset.univ.filter fun r ↦ 0 < w r
    have hpos_ne : posFin.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      have hw_zero : ∀ r : Fin M, w r = 0 := fun r ↦ le_antisymm
        (not_lt.mp (by simpa [posFin] using (h ▸ Finset.notMem_empty r : r ∉ posFin))) (hw0 r)
      simp [hw_zero] at hw1
    let children : List (ℝ × WitnessTree (Fin d → ℝ) k) := posFin.toList.map fun r ↦ (w r, Tr r)
    have htoList_sum {α : Type} [AddCommMonoid α] (f : Fin M → α) :
        (posFin.toList.map f).sum = ∑ r ∈ posFin, f r := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    refine ⟨.node v i children, ⟨rfl, ?_⟩, hnd, hv_coords.symm, ?_⟩
    · rw [D.isWitnessTree_node_iff]
      refine ⟨by simp [children, hpos_ne.ne_empty], ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
        exact (Finset.mem_filter.mp (Finset.mem_toList.mp hr)).2
      · rw [show children.map Prod.fst = posFin.toList.map w by
            simp [children, List.map_map, Function.comp_def], htoList_sum, ← hw1]
        exact Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦
          le_antisymm (not_lt.mp (by simpa [posFin] using hr)) (hw0 r)
      · rw [show children.map (fun p ↦ p.1 • p.2.val) = posFin.toList.map fun r ↦ w r • pts r by
            simp only [children, List.map_map]
            exact List.map_congr_left fun r _ ↦ by dsimp; rw [(hTr r).1.1], htoList_sum, ← hv_eq]
        exact Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ by
          simp [le_antisymm (not_lt.mp (by simpa [posFin] using hr)) (hw0 r)]
      · intro p hp q hqi; obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
        rw [(hTr r).1.1]; exact hproj r q hqi
      · intro p hp; obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp; exact (hTr r).1.2
    · rw [D.isGridded_cons_node_iff]; refine ⟨fun j hj ↦ ?_, rfl, ?_⟩
      · by_contra hnot
        exact hj (List.mem_toFinset.mp (hv_coords ▸ (Decomp.mem_nonGridCoords_iff D).mpr hnot))
      · intro p hp; obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp; exact (hTr r).2.2.2

private lemma realizeSet_reconstructOrderQFFormula {d k : ℕ} (D : Decomp (Fin d → ℝ) k)
    (G : Fin k → Finset (Fin d → ℝ)) (φBase : RealQFFormula d) {S : Set (Fin d → ℝ)}
    (hfine : D.IsSufficientlyFineGrid (fun i ↦ (G i : Set (Fin d → ℝ))) S)
    (hBase : φBase.realizeSet =
      D.fiberGrid (hull D.admissibleDirs S) (D.gridSet (fun i ↦ (G i : Set (Fin d → ℝ)))))
    {order : List (Fin k)} (hnd : order.Nodup) :
    (D.reconstructOrderQFFormula G φBase order).realizeSet =
      {v : Fin d → ℝ |
        D.nonGridCoords (fun i ↦ (G i : Set (Fin d → ℝ))) v = order.toFinset ∧
          ∃ T, D.IsGriddedWitnessTreeFor (fun i ↦ (G i : Set (Fin d → ℝ))) order S T v} := by
  set Gs : Fin k → Set (Fin d → ℝ) := fun i ↦ (G i : Set (Fin d → ℝ))
  induction order with
  | nil =>
    simp only [Decomp.reconstructOrderQFFormula, RealQFFormula.realizeSet_and,
      realizeSet_nonGridCoordsEqQFFormula, hBase, List.toFinset_nil]
    ext v; simp only [mem_inter_iff, mem_ofPred_eq, D.mem_fiberGrid_iff]; constructor
    · rintro ⟨hv_empty, hv_hull, -⟩
      obtain ⟨ord, T, hT⟩ := ((D.isSufficientlyFineGrid_iff Gs S).mp hfine).2.2 v hv_hull
      have hord_nil : ord = [] := List.eq_nil_iff_forall_not_mem.mpr fun j hj ↦
        Finset.notMem_empty j ((hT.2.2.1.trans hv_empty) ▸ List.mem_toFinset.mpr hj)
      subst hord_nil; exact ⟨hv_empty, T, hT⟩
    · rintro ⟨hv_empty, T, hT⟩
      refine ⟨hv_empty, mem_hull_iff_exists_witnessTree.mpr ⟨T, hT.1⟩,
        D.mem_gridSet_iff.mpr ⟨D.projTotal_mem_W v, fun i ↦ ?_⟩⟩
      rw [D.projW_projTotal]; by_contra hnot
      exact Finset.notMem_empty i (hv_empty ▸ (D.mem_nonGridCoords_iff).mpr hnot)
  | cons i rest ih =>
    simp only [Decomp.reconstructOrderQFFormula, RealQFFormula.realizeSet_and,
      realizeSet_nonGridCoordsEqQFFormula, realizeSet_stepCombLocusQFFormula,
      ih (List.nodup_cons.mp hnd).2]
    ext v; exact (stepCombLocus_gridded_iff D Gs S hnd v).symm

/-- Soundness of `Decomp.reconstructHullQFFormula`: for any set `S : Set (Fin d → ℝ)` such that `G`
is a sufficiently fine grid for `S` and `φBase` defines the grid-fiber union
`D.fiberGrid (hull D.admissibleDirs S) (D.gridSet (fun i ↦ (G i : Set _)))`, the output formula
`(D.reconstructHullQFFormula G φBase)` defines `hull D.admissibleDirs S`. -/
theorem Decomp.realizeSet_reconstructHullQFFormula {d k : ℕ} (D : Decomp (Fin d → ℝ) k)
    (G : Fin k → Finset (Fin d → ℝ)) (φBase : RealQFFormula d) {S : Set (Fin d → ℝ)}
    (hfine : D.IsSufficientlyFineGrid (fun i ↦ (G i : Set (Fin d → ℝ))) S)
    (hBase : φBase.realizeSet =
      D.fiberGrid (hull D.admissibleDirs S) (D.gridSet (fun i ↦ (G i : Set (Fin d → ℝ))))) :
    (D.reconstructHullQFFormula G φBase).realizeSet = hull D.admissibleDirs S := by
  classical
  set Gs : Fin k → Set (Fin d → ℝ) := fun i ↦ (G i : Set (Fin d → ℝ))
  rw [D.reconstructHullQFFormula_def]
  simp only [RealQFFormula.realizeSet_biUnion, Finset.mem_univ, iUnion_true, Finset.mem_filter,
    true_and]
  ext v; simp only [mem_iUnion]; constructor
  · rintro ⟨ℐ, σ, ⟨hinj, -⟩, hv⟩
    rw [realizeSet_reconstructOrderQFFormula D G φBase hfine hBase (List.nodup_ofFn.mpr hinj)] at hv
    exact mem_hull_iff_exists_witnessTree.mpr ⟨hv.2.choose, hv.2.choose_spec.1⟩
  · intro hv_hull
    obtain ⟨order, T, hT⟩ := ((D.isSufficientlyFineGrid_iff Gs S).mp hfine).2.2 v hv_hull
    let ℐ : Finset (Fin k) := D.nonGridCoords Gs v
    have hlen : order.length = ℐ.card := by
      rw [← List.toFinset_card_of_nodup hT.2.1, hT.2.2.1]
    let σ : Fin ℐ.card → Fin k := fun j ↦ order.get (Fin.cast hlen.symm j)
    have hofFn : List.ofFn σ = order := List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp [σ]
    have hinj : Function.Injective σ := fun a b hab ↦
      Fin.ext (by simpa using congrArg Fin.val (List.nodup_iff_injective_get.mp hT.2.1 hab))
    refine ⟨ℐ, σ, ⟨hinj, by rw [hofFn, hT.2.2.1]⟩, ?_⟩
    rw [realizeSet_reconstructOrderQFFormula D G φBase hfine hBase (List.nodup_ofFn.mpr hinj),
      hofFn]
    exact ⟨hT.2.2.1.symm, T, hT⟩

end HullReconstruction

/-! ### 4. Semialgebraicity and Constructive Formula Solver for Fine-Gridded Seeds -/

section LaminarSolver

/-- Over any finite-dimensional real vector space, if `S` is finite and admits a sufficiently fine
grid, then `hull D.admissibleDirs S` is semialgebraic. -/
theorem Decomp.isSemialgebraicSet_hull_of_exists_isSufficientlyFineGrid {V : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {k : ℕ} (D : Decomp V k)
    {S : Set V} (hS : S.Finite) (hG : ∃ G, D.IsSufficientlyFineGrid G S) :
    Convex.IsSemialgebraicSet (hull D.admissibleDirs S) :=
  let ⟨_, hfine⟩ := hG; D.isSemialgebraicSet_hull_of_isSufficientlyFineGrid hS hfine

/-- End-to-end constructive algorithm taking a direct-sum decomposition `D` on `Fin d → ℝ`, a
finite seed set `S`, and finite coordinate slices `G`, solving the grid-fiber inequality system via
`Convex.solveSystemHemihedraDesc` and reconstructing a quantifier-free ordered-ring formula via
`Decomp.reconstructHullQFFormula`. -/
noncomputable def Decomp.laminarHullOfFineGridQFFormula {d k : ℕ} (D : Decomp (Fin d → ℝ) k)
    (S : Finset (Fin d → ℝ)) (G : Fin k → Finset (Fin d → ℝ)) : RealQFFormula d :=
  if k = 0 then
    RealQFFormula.biUnion S fun x₀ ↦ (Convex.QFAffineFormula.singleton x₀).toRealQFFormula
  else
    let GF : Finset (Fin d → ℝ) := (D.finite_gridSet (fun i ↦ (G i).finite_toSet)).toFinset
    let Pdesc : ↥S → Convex.BoundedQFAffineFormula d :=
      fun s ↦ ⟨Convex.QFAffineFormula.singleton s.1, by simp⟩
    let sol := Convex.solveSystemHemihedraDesc d (D.gridFiberSystem GF S) Pdesc
    let φBase : RealQFFormula d :=
      RealQFFormula.biUnion GF.attach fun w ↦ (sol w).1.toRealQFFormula
    D.reconstructHullQFFormula G φBase
theorem Decomp.laminarHullOfFineGridQFFormula_def {d k : ℕ} (D : Decomp (Fin d → ℝ) k)
    (S : Finset (Fin d → ℝ)) (G : Fin k → Finset (Fin d → ℝ)) :
    D.laminarHullOfFineGridQFFormula S G =
      if k = 0 then
        RealQFFormula.biUnion S fun x₀ ↦ (Convex.QFAffineFormula.singleton x₀).toRealQFFormula
      else
        let GF : Finset (Fin d → ℝ) := (D.finite_gridSet (fun i ↦ (G i).finite_toSet)).toFinset
        let Pdesc : ↥S → Convex.BoundedQFAffineFormula d :=
          fun s ↦ ⟨Convex.QFAffineFormula.singleton s.1, by simp⟩
        let sol := Convex.solveSystemHemihedraDesc d (D.gridFiberSystem GF S) Pdesc
        let φBase : RealQFFormula d :=
          RealQFFormula.biUnion GF.attach fun w ↦ (sol w).1.toRealQFFormula
        D.reconstructHullQFFormula G φBase := by rfl

/-- Soundness of `Decomp.laminarHullOfFineGridQFFormula`: whenever `G` is a sufficiently fine grid
for `S`, `(D.laminarHullOfFineGridQFFormula S G).realizeSet = hull D.admissibleDirs (S : Set _)`. -/
theorem Decomp.realizeSet_laminarHullOfFineGridQFFormula {d k : ℕ} (D : Decomp (Fin d → ℝ) k)
    (S : Finset (Fin d → ℝ)) (G : Fin k → Finset (Fin d → ℝ))
    (hfine : D.IsSufficientlyFineGrid (fun i ↦ (G i : Set (Fin d → ℝ))) (S : Set (Fin d → ℝ))) :
    (D.laminarHullOfFineGridQFFormula S G).realizeSet =
      hull D.admissibleDirs (S : Set (Fin d → ℝ)) := by
  rw [D.laminarHullOfFineGridQFFormula_def]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · ext x; simp [D.hull_eq_self_of_isEmpty (S : Set (Fin d → ℝ))]
  · simp only [hk.ne', ↓reduceIte]
    let GF : Finset (Fin d → ℝ) := (D.finite_gridSet (fun i ↦ (G i).finite_toSet)).toFinset
    let Pdesc : ↥S → Convex.BoundedQFAffineFormula d :=
      fun s ↦ ⟨Convex.QFAffineFormula.singleton s.1, by simp⟩
    let sol := Convex.solveSystemHemihedraDesc d (D.gridFiberSystem GF S) Pdesc
    let φBase : RealQFFormula d :=
      RealQFFormula.biUnion GF.attach fun w ↦ (sol w).1.toRealQFFormula
    refine D.realizeSet_reconstructHullQFFormula G φBase hfine ?_
    rw [fiberGrid_eq_biUnion_fiberAt]
    simp only [φBase, RealQFFormula.realizeSet_biUnion, Finset.mem_attach, iUnion_true,
      Convex.QFAffineFormula.realizeSet_toRealQFFormula]
    have hP_eq : (fun p : ↥S ↦ (Pdesc p).1.realizeSet) = seedParamAssign S := by ext; simp [Pdesc]
    have hsol_eq (w : ↥GF) : (sol w).1.realizeSet =
        D.fiberAt (hull D.admissibleDirs (S : Set (Fin d → ℝ))) (w : Fin d → ℝ) := by
      rw [(Convex.realizeSet_solveSystemHemihedraDesc d (D.gridFiberSystem GF S) Pdesc w).1, hP_eq,
        ← D.fiberAt_hull_eq_smallestSol_gridFiberSystem hk hfine (Set.Finite.coe_toFinset _) rfl w]
    simp_rw [hsol_eq]; ext v; simp only [mem_iUnion, Subtype.exists]
    exact exists_congr fun w ↦
      ⟨fun ⟨hw, hv⟩ ↦ ⟨(Set.Finite.mem_toFinset _).mp hw, hv⟩,
       fun ⟨hw, hv⟩ ↦ ⟨(Set.Finite.mem_toFinset _).mpr hw, hv⟩⟩

end LaminarSolver
end Lamination

/-! ### 5. Concrete Planar Hemihedron Benchmarks -/

namespace Convex
section FigureBenchmarks

private lemma vec2_ne {a b c d : ℝ} (h : a ≠ c ∨ b ≠ d) :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[c, d] := fun heq ↦
  h.elim (fun h0 ↦ h0 (by simpa using congrFun (congrArg WithLp.ofLp heq) 0))
    (fun h1 ↦ h1 (by simpa using congrFun (congrArg WithLp.ofLp heq) 1))
private lemma intrinsicInterior_convexHull_triple {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    intrinsicInterior ℝ (convexHull ℝ ({a, b, c} : Set V)) =
      posGeomJoin (openSegment ℝ a b) {c} := by
  classical
  let s : Finset V := {a, b, c}
  rw [show ({a, b, c} : Set V) = (s : Set V) by simp [s],
    ← finsetPosGeomJoin_singleton_eq_intrinsicInterior_convexHull (by simp [s]),
    show s = insert a {b, c} from rfl,
    finsetPosGeomJoin_insert_of_notMem (by simp) (by simp [hab, hac]),
    finsetPosGeomJoin_pair hbc, posGeomJoin_assoc, posGeomJoin_singleton_singleton]

/-- Planar subset in `EuclideanSpace ℝ (Fin 2)` formed by the union of the relative interior of the
triangle with vertices `(0, 0), (-1, 2), (1, 2)`, the relative interior of the top segment
joining `(-1/2, 2)` and `(1/2, 2)`, and the two points `(0, 0)` and `(-1/2, 2)`. -/
noncomputable def figHemihedraExampleA : Set (EuclideanSpace ℝ (Fin 2)) :=
  intrinsicInterior ℝ (convexHull ℝ {!₂[(0 : ℝ), 0], !₂[-1, 2], !₂[1, 2]}) ∪
    intrinsicInterior ℝ (convexHull ℝ {!₂[(-1 / 2 : ℝ), 2], !₂[1 / 2, 2]}) ∪
    {!₂[0, 0]} ∪ {!₂[(-1 / 2 : ℝ), 2]}
theorem figHemihedraExampleA_def : figHemihedraExampleA =
    intrinsicInterior ℝ (convexHull ℝ {!₂[(0 : ℝ), 0], !₂[-1, 2], !₂[1, 2]}) ∪
      intrinsicInterior ℝ (convexHull ℝ {!₂[(-1 / 2 : ℝ), 2], !₂[1 / 2, 2]}) ∪
      {!₂[0, 0]} ∪ {!₂[(-1 / 2 : ℝ), 2]} := by rfl

private lemma mem_relint_figTriangle_iff (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ intrinsicInterior ℝ (convexHull ℝ {!₂[(0 : ℝ), 0], !₂[-1, 2], !₂[1, 2]}) ↔
      2 * v 0 < v 1 ∧ -2 * v 0 < v 1 ∧ v 1 < 2 := by
  rw [intrinsicInterior_convexHull_triple (vec2_ne (Or.inr (by norm_num)))
    (vec2_ne (Or.inr (by norm_num))) (vec2_ne (Or.inl (by norm_num))), mem_posGeomJoin_iff]
  simp only [openSegment, mem_ofPred_eq, mem_singleton_iff, exists_eq_left]; constructor
  · rintro ⟨t, ht0, ht1, _, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
    have hv0 : (t • (a • !₂[(0 : ℝ), 0] + b • !₂[-1, 2]) + (1 - t) • !₂[1, 2] :
        EuclideanSpace ℝ (Fin 2)) 0 = -t * b + (1 - t) := by simp
    have hv1 : (t • (a • !₂[(0 : ℝ), 0] + b • !₂[-1, 2]) + (1 - t) • !₂[1, 2] :
        EuclideanSpace ℝ (Fin 2)) 1 = 2 * t * b + 2 * (1 - t) := by simp; ring
    rw [hv0, hv1]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨hlt1, hlt2, hlt3⟩
    set t : ℝ := 1 - (v 1 / 4 + v 0 / 2)
    have ht0 : 0 < t := by dsimp [t]; linarith
    refine ⟨t, ht0, by dsimp [t]; linarith,
      ((1 - v 1 / 2) / t) • !₂[0, 0] + ((v 1 / 4 - v 0 / 2) / t) • !₂[-1, 2],
      ⟨(1 - v 1 / 2) / t, (v 1 / 4 - v 0 / 2) / t, div_pos (by linarith) ht0,
        div_pos (by linarith) ht0,
        by rw [← add_div, show 1 - v 1 / 2 + (v 1 / 4 - v 0 / 2) = t by dsimp [t]; ring,
          div_self ht0.ne'], rfl⟩, ?_⟩
    ext j; fin_cases j <;> simp [smul_add, smul_smul, mul_div_cancel₀ _ ht0.ne', t] <;> ring

private lemma mem_relint_figTopSeg_iff (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ intrinsicInterior ℝ (convexHull ℝ {!₂[(-1 / 2 : ℝ), 2], !₂[1 / 2, 2]}) ↔
      v 1 = 2 ∧ -1 / 2 < v 0 ∧ v 0 < 1 / 2 := by
  classical
  let s : Finset (EuclideanSpace ℝ (Fin 2)) := {!₂[-1 / 2, 2], !₂[1 / 2, 2]}
  rw [show ({!₂[(-1 / 2 : ℝ), 2], !₂[1 / 2, 2]} : Set _) = (s : Set _) by simp [s],
    ← finsetPosGeomJoin_singleton_eq_intrinsicInterior_convexHull (by simp [s]),
    finsetPosGeomJoin_pair (vec2_ne (Or.inl (by norm_num))), posGeomJoin_singleton_singleton,
    openSegment]
  simp only [mem_ofPred_eq]; constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    have hv0 : (a • !₂[(-1 / 2 : ℝ), 2] + b • !₂[1 / 2, 2] : EuclideanSpace ℝ (Fin 2)) 0 =
        -a / 2 + b / 2 := by simp; ring
    have hv1 : (a • !₂[(-1 / 2 : ℝ), 2] + b • !₂[1 / 2, 2] : EuclideanSpace ℝ (Fin 2)) 1 =
        2 * (a + b) := by simp; ring
    rw [hv0, hv1, hab]; exact ⟨by ring, by linarith, by linarith⟩
  · rintro ⟨hv1, hgt, hlt⟩
    refine ⟨1 / 2 - v 0, 1 / 2 + v 0, by linarith, by linarith, by ring, ?_⟩
    ext j; fin_cases j <;> simp [hv1] <;> ring

/-- The four-piece planar union `figHemihedraExampleA` is a hemihedron. -/
theorem isHemihedron_figHemihedraExampleA : IsHemihedron figHemihedraExampleA := by
  classical
  have hchar (v : EuclideanSpace ℝ (Fin 2)) :
      v ∈ figHemihedraExampleA ↔
        (2 * v 0 < v 1 ∧ -2 * v 0 < v 1 ∧ v 1 < 2) ∨
        (v 1 = 2 ∧ -1 / 2 ≤ v 0 ∧ v 0 < 1 / 2) ∨ (v 0 = 0 ∧ v 1 = 0) := by
    have hp1 (u : EuclideanSpace ℝ (Fin 2)) : u = !₂[(0 : ℝ), 0] ↔ u 0 = 0 ∧ u 1 = 0 :=
      ⟨fun h ↦ by simp [h], fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> simpa⟩
    have hp4 (u : EuclideanSpace ℝ (Fin 2)) : u = !₂[(-1 / 2 : ℝ), 2] ↔ u 0 = -1 / 2 ∧ u 1 = 2 :=
      ⟨fun h ↦ by simp [h], fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> simpa⟩
    simp only [figHemihedraExampleA, Set.mem_union, mem_singleton_iff, mem_relint_figTriangle_iff,
      mem_relint_figTopSeg_iff, hp1, hp4]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with (((hT | ⟨hy, hgt, hlt⟩) | h0) | ⟨hx, hy⟩)
      exacts [Or.inl hT, Or.inr (Or.inl ⟨hy, hgt.le, hlt⟩), Or.inr (Or.inr h0),
        Or.inr (Or.inl ⟨hy, hx.ge, by linarith⟩)]
    · rcases h with (hT | ⟨hy, hge, hlt⟩ | h0)
      · exact Or.inl (Or.inl (Or.inl hT))
      · exact (eq_or_lt_of_le hge).elim (fun hxeq ↦ Or.inr ⟨hxeq.symm, hy⟩)
          fun hgt ↦ Or.inl (Or.inl (Or.inr ⟨hy, hgt, hlt⟩))
      · exact Or.inl (Or.inr h0)
  have hconv : Convex ℝ figHemihedraExampleA := by
    intro u hu v hv a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | hapos
    · simpa [show b = 1 by linarith] using hv
    · rcases eq_or_lt_of_le hb with rfl | hbpos
      · simpa [show a = 1 by linarith] using hu
      · rw [hchar] at hu hv ⊢
        have hubnd : 2 * u 0 ≤ u 1 ∧ -2 * u 0 ≤ u 1 ∧ u 1 ≤ 2 := by
          rcases hu with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ <;>
            exact ⟨by linarith, by linarith, by linarith⟩
        have hvbnd : 2 * v 0 ≤ v 1 ∧ -2 * v 0 ≤ v 1 ∧ v 1 ≤ 2 := by
          rcases hv with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ <;>
            exact ⟨by linarith, by linarith, by linarith⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rcases hu with ⟨hu1, hu2, hu3⟩ | ⟨hu1, hu2, hu3⟩ | ⟨hu0, hu1⟩
        · exact Or.inl ⟨by nlinarith, by nlinarith, by nlinarith⟩
        · rcases hv with ⟨hv1, hv2, hv3⟩ | ⟨hv1, hv2, hv3⟩ | ⟨hv0, hv1⟩
          exacts [Or.inl ⟨by nlinarith, by nlinarith, by nlinarith⟩,
            Or.inr (Or.inl ⟨by nlinarith, by nlinarith, by nlinarith⟩),
            Or.inl ⟨by nlinarith, by nlinarith, by nlinarith⟩]
        · rcases hv with ⟨hv1, hv2, hv3⟩ | ⟨hv1, hv2, hv3⟩ | ⟨hv0, hv1⟩
          exacts [Or.inl ⟨by nlinarith, by nlinarith, by nlinarith⟩,
            Or.inl ⟨by nlinarith, by nlinarith, by nlinarith⟩,
            Or.inr (Or.inr ⟨by nlinarith, by nlinarith⟩)]
  let q₁ : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ {!₂[(0 : ℝ), 0], !₂[-1, 2], !₂[1, 2]}
  let q₂ : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ {!₂[(-1 / 2 : ℝ), 2], !₂[1 / 2, 2]}
  refine isHemihedron_iff.mpr ⟨hconv, {q₁, q₂, {!₂[0, 0]}, {!₂[(-1 / 2 : ℝ), 2]}}, fun q hq ↦ ?_,
    by ext x; simp [figHemihedraExampleA, q₁, q₂]⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl
  exacts [isPolytope_iff.mpr ⟨{!₂[(0 : ℝ), 0], !₂[-1, 2], !₂[1, 2]}, by simp [q₁]⟩,
    isPolytope_iff.mpr ⟨{!₂[(-1 / 2 : ℝ), 2], !₂[1 / 2, 2]}, by simp [q₂]⟩,
    isPolytope_singleton _, isPolytope_singleton _]

/-- Four-parameter singleton assignment `P₀ = {(0, 2)}`, `P₁ = {(6, 2)}`, `P₂ = {(6, 0)}`,
`P₃ = {(0, 0)}` in `EuclideanSpace ℝ (Fin 2)` for `runningExampleSystem`. -/
noncomputable def figOurSolParams : Fin 4 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => {!₂[0, 2]} | 1 => {!₂[6, 2]} | 2 => {!₂[6, 0]} | 3 => {!₂[0, 0]}
@[simp] theorem figOurSolParams_zero : figOurSolParams 0 = {!₂[0, 2]} := by rfl
@[simp] theorem figOurSolParams_one : figOurSolParams 1 = {!₂[6, 2]} := by rfl
@[simp] theorem figOurSolParams_two : figOurSolParams 2 = {!₂[6, 0]} := by rfl
@[simp] theorem figOurSolParams_three : figOurSolParams 3 = {!₂[0, 0]} := by rfl
private lemma figOurSolParams_mem_hemihedraUnionFamily (p : Fin 4) :
    figOurSolParams p ∈ hemihedraUnionFamily (EuclideanSpace ℝ (Fin 2)) := by
  fin_cases p <;> simp [singleton_mem_hemihedraUnionFamily]

/-- First coordinate `(smallestSol runningExampleSystem figOurSolParams 0 : Set _)` is a
hemihedron. -/
theorem isHemihedron_smallestSol_figOurSolParams_zero :
    IsHemihedron ((smallestSol runningExampleSystem figOurSolParams 0 :
      ConvexSubset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) :=
  isHemihedron_smallestSol_of_hemihedraUnionFamily runningExampleSystem
    figOurSolParams_mem_hemihedraUnionFamily 0

/-- Second coordinate `(smallestSol runningExampleSystem figOurSolParams 1 : Set _)` is a
hemihedron. -/
theorem isHemihedron_smallestSol_figOurSolParams_one :
    IsHemihedron ((smallestSol runningExampleSystem figOurSolParams 1 :
      ConvexSubset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) :=
  isHemihedron_smallestSol_of_hemihedraUnionFamily runningExampleSystem
    figOurSolParams_mem_hemihedraUnionFamily 1

private lemma vertex_edge_relint_eq_linear_image {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a} : Set V) ∪ openSegment ℝ a b ∪ intrinsicInterior ℝ (convexHull ℝ {a, b, c}) =
      ((LinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight a +
          ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight b +
          ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight c) ''
        {w : ℝ × ℝ × ℝ | w.1 + w.2.1 + w.2.2 = 1 ∧
          ((w.1 = 1 ∧ w.2.1 = 0 ∧ w.2.2 = 0) ∨ (0 < w.1 ∧ 0 < w.2.1 ∧ 0 ≤ w.2.2))} := by
  rw [intrinsicInterior_convexHull_triple hab hac hbc]
  ext z; simp only [Set.mem_union, mem_singleton_iff, mem_posGeomJoin_iff, exists_eq_left,
    Set.mem_image, mem_ofPred_eq, LinearMap.add_apply, LinearMap.smulRight_apply,
    LinearMap.fst_apply, LinearMap.comp_apply, LinearMap.snd_apply, Prod.exists]
  constructor
  · rintro ((rfl | ⟨u, v, hu, hv, huv, rfl⟩) | ⟨t, ht0, ht1, _, ⟨u₁, u₂, hu₁, hu₂, huv, rfl⟩, rfl⟩)
    · exact ⟨1, 0, 0, ⟨by norm_num, Or.inl ⟨rfl, rfl, rfl⟩⟩, by simp⟩
    · exact ⟨u, v, 0, ⟨by linarith, Or.inr ⟨hu, hv, le_rfl⟩⟩, by simp⟩
    · refine ⟨t * u₁, t * u₂, 1 - t,
        ⟨by nlinarith, Or.inr ⟨mul_pos ht0 hu₁, mul_pos ht0 hu₂, (sub_pos.mpr ht1).le⟩⟩, ?_⟩
      rw [smul_add, mul_smul, mul_smul]
  · rintro ⟨w₁, w₂, w₃, ⟨hsum, ⟨rfl, rfl, rfl⟩ | ⟨hw₁, hw₂, hw₃⟩⟩, rfl⟩
    · exact Or.inl (Or.inl (by simp))
    · rcases eq_or_lt_of_le hw₃ with rfl | hw₃pos
      · exact Or.inl (Or.inr ⟨w₁, w₂, hw₁, hw₂, by linarith, by simp⟩)
      · have ht0 : 0 < w₁ + w₂ := by linarith
        refine Or.inr ⟨w₁ + w₂, ht0, by linarith, (w₁ / (w₁ + w₂)) • a + (w₂ / (w₁ + w₂)) • b,
          ⟨w₁ / (w₁ + w₂), w₂ / (w₁ + w₂), div_pos hw₁ ht0, div_pos hw₂ ht0,
            by rw [← add_div, div_self ht0.ne'], rfl⟩, ?_⟩
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ ht0.ne',
          mul_div_cancel₀ _ ht0.ne', show 1 - (w₁ + w₂) = w₃ by linarith]

private lemma convex_vertex_edge_relint {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Convex ℝ
      (({a} : Set V) ∪ openSegment ℝ a b ∪ intrinsicInterior ℝ (convexHull ℝ {a, b, c})) := by
  rw [vertex_edge_relint_eq_linear_image hab hac hbc]
  refine _root_.Convex.linear_image ?_ _
  rintro ⟨u₁, u₂, u₃⟩ hu ⟨v₁, v₂, v₃⟩ hv s t hs ht hstsum
  rcases eq_or_lt_of_le hs with rfl | hspos
  · simpa [show t = 1 by linarith] using hv
  · rcases eq_or_lt_of_le ht with rfl | htpos
    · simpa [show s = 1 by linarith] using hu
    · simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hu hv ⊢
      rcases hu with ⟨husum, ⟨hu1, hu2, hu3⟩ | ⟨hu1, hu2, hu3⟩⟩ <;>
        rcases hv with ⟨hvsum, ⟨hv1, hv2, hv3⟩ | ⟨hv1, hv2, hv3⟩⟩
      exacts [⟨by nlinarith, Or.inl ⟨by nlinarith, by nlinarith, by nlinarith⟩⟩,
        ⟨by nlinarith, Or.inr ⟨by nlinarith, by nlinarith, by nlinarith⟩⟩,
        ⟨by nlinarith, Or.inr ⟨by nlinarith, by nlinarith, by nlinarith⟩⟩,
        ⟨by nlinarith, Or.inr ⟨by nlinarith, by nlinarith, by nlinarith⟩⟩]

/-- The un-hulled three-piece union `{p₁} ∪ openSegment ℝ p₁ p₂₃ ∪
intrinsicInterior ℝ (convexHull ℝ {p₁, p₂₃, p₃₃₄})` with `p₁ = (0, 2)`, `p₂₃ = (6, 1)`, and
`p₃₃₄ = (4, 0)` in `EuclideanSpace ℝ (Fin 2)` is already convex. -/
theorem convex_figOurSolThreePieceUnion :
    Convex ℝ (({!₂[(0 : ℝ), 2]} : Set (EuclideanSpace ℝ (Fin 2))) ∪
      openSegment ℝ !₂[0, 2] !₂[6, 1] ∪
      intrinsicInterior ℝ (convexHull ℝ {!₂[0, 2], !₂[6, 1], !₂[4, 0]})) :=
  convex_vertex_edge_relint (vec2_ne (Or.inl (by norm_num)))
    (vec2_ne (Or.inl (by norm_num))) (vec2_ne (Or.inl (by norm_num)))

/-- For `figOurSolParams`, `(smallestSol runningExampleSystem figOurSolParams 0 : Set _)` equals
the un-hulled three-piece union `{p₁} ∪ openSegment ℝ p₁ p₂₃ ∪
intrinsicInterior ℝ (convexHull ℝ {p₁, p₂₃, p₃₃₄})`. -/
theorem smallestSol_figOurSolParams_zero_eq_threePieceUnion :
    ((smallestSol runningExampleSystem figOurSolParams 0 :
      ConvexSubset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) =
      ({!₂[(0 : ℝ), 2]} : Set (EuclideanSpace ℝ (Fin 2))) ∪ openSegment ℝ !₂[0, 2] !₂[6, 1] ∪
        intrinsicInterior ℝ (convexHull ℝ {!₂[0, 2], !₂[6, 1], !₂[4, 0]}) := by
  rw [smallestSol_runningExampleSystem_zero]
  have hmid₁ : (1 / 2 : ℝ) • ({!₂[(6 : ℝ), 2]} : Set (EuclideanSpace ℝ (Fin 2))) +
      (1 / 2 : ℝ) • ({!₂[6, 0]} : Set (EuclideanSpace ℝ (Fin 2))) = {!₂[6, 1]} := by
    rw [smul_set_singleton, smul_set_singleton, Set.singleton_add_singleton]
    congr 1; ext j; fin_cases j <;> simp; norm_num
  have hmid₂ : (2 / 3 : ℝ) • ({!₂[(6 : ℝ), 0]} : Set (EuclideanSpace ℝ (Fin 2))) +
      (1 / 3 : ℝ) • ({!₂[0, 0]} : Set (EuclideanSpace ℝ (Fin 2))) = {!₂[4, 0]} := by
    rw [smul_set_singleton, smul_set_singleton, Set.singleton_add_singleton]
    congr 1; ext j; fin_cases j <;> simp; norm_num
  simp only [figOurSolParams_zero, figOurSolParams_one, figOurSolParams_two, figOurSolParams_three,
    hmid₁, hmid₂, posGeomJoin_singleton_singleton]
  rw [← intrinsicInterior_convexHull_triple (vec2_ne (Or.inl (by norm_num)))
    (vec2_ne (Or.inl (by norm_num))) (vec2_ne (Or.inl (by norm_num)))]
  exact convex_figOurSolThreePieceUnion.convexHull_eq

/-- The symmetric un-hulled three-piece union `{p₂} ∪ openSegment ℝ p₂ p₁₄ ∪
intrinsicInterior ℝ (convexHull ℝ {p₂, p₁₄, p₃₄₄})` with `p₂ = (6, 2)`, `p₁₄ = (0, 1)`, and
`p₃₄₄ = (2, 0)` in `EuclideanSpace ℝ (Fin 2)` is already convex. -/
theorem convex_figOurSolThreePieceUnion_one :
    Convex ℝ (({!₂[(6 : ℝ), 2]} : Set (EuclideanSpace ℝ (Fin 2))) ∪
      openSegment ℝ !₂[6, 2] !₂[0, 1] ∪
      intrinsicInterior ℝ (convexHull ℝ {!₂[6, 2], !₂[0, 1], !₂[2, 0]})) :=
  convex_vertex_edge_relint (vec2_ne (Or.inl (by norm_num)))
    (vec2_ne (Or.inl (by norm_num))) (vec2_ne (Or.inl (by norm_num)))

/-- For `figOurSolParams`, `(smallestSol runningExampleSystem figOurSolParams 1 : Set _)` equals
the un-hulled three-piece union `{p₂} ∪ openSegment ℝ p₂ p₁₄ ∪
intrinsicInterior ℝ (convexHull ℝ {p₂, p₁₄, p₃₄₄})`. -/
theorem smallestSol_figOurSolParams_one_eq_threePieceUnion :
    ((smallestSol runningExampleSystem figOurSolParams 1 :
      ConvexSubset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) =
      ({!₂[(6 : ℝ), 2]} : Set (EuclideanSpace ℝ (Fin 2))) ∪ openSegment ℝ !₂[6, 2] !₂[0, 1] ∪
        intrinsicInterior ℝ (convexHull ℝ {!₂[6, 2], !₂[0, 1], !₂[2, 0]}) := by
  rw [smallestSol_runningExampleSystem_one]
  have hmid₁ : (1 / 2 : ℝ) • ({!₂[(0 : ℝ), 2]} : Set (EuclideanSpace ℝ (Fin 2))) +
      (1 / 2 : ℝ) • ({!₂[0, 0]} : Set (EuclideanSpace ℝ (Fin 2))) = {!₂[0, 1]} := by
    rw [smul_set_singleton, smul_set_singleton, Set.singleton_add_singleton]
    congr 1; ext j; fin_cases j <;> simp
  have hmid₂ : (2 / 3 : ℝ) • ({!₂[(0 : ℝ), 0]} : Set (EuclideanSpace ℝ (Fin 2))) +
      (1 / 3 : ℝ) • ({!₂[6, 0]} : Set (EuclideanSpace ℝ (Fin 2))) = {!₂[2, 0]} := by
    rw [smul_set_singleton, smul_set_singleton, Set.singleton_add_singleton]
    congr 1; ext j; fin_cases j <;> simp; norm_num
  simp only [figOurSolParams_zero, figOurSolParams_one, figOurSolParams_two, figOurSolParams_three,
    hmid₁, hmid₂, posGeomJoin_singleton_singleton]
  rw [← intrinsicInterior_convexHull_triple (vec2_ne (Or.inl (by norm_num)))
    (vec2_ne (Or.inl (by norm_num))) (vec2_ne (Or.inl (by norm_num)))]
  exact convex_figOurSolThreePieceUnion_one.convexHull_eq

end FigureBenchmarks
end Convex
end Papers.arxiv_2608_07794
