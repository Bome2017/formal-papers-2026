module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jielin Yang, "A High-Order
   Geometric-Compatible DGSEM with Subcell Limiting for the GPR System", arXiv:2610.34755,
   https://arxiv.org/abs/2610.34755. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34755.DGSubcell

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Global Conforming Finite-Volume and Cartesian DG Meshes & Semidiscrete Mass Balance

This module formalizes global conforming finite-volume (`FVGlobalMesh`) and affine Cartesian
discontinuous Galerkin (`CartesianDGMesh`) meshes, conforming inter-element face trace coupling,
global and periodic semidiscrete mass conservation, concrete `2 × 2` periodic and open-boundary
meshes, and multi-cell / multi-element joint non-vacuity theorems in Lean under standard Lean
axioms:
* `FVGlobalMesh`, `fvGlobalMass`, `fvBoundaryMassFlux`, `CartesianDGMesh`, `IsConformingDGTrace`,
  `conformingMeshTraces`, `isConformingDGTrace_conformingMeshTraces`, `dgGlobalMass`, and
  `dgBoundaryMassFlux`;
* interior twin-face cancellation `sum_elementOutwardMassFlux_eq_dgBoundaryMassFlux`,
  elementwise-to-global mass balance `dgGlobalMass_hasDerivAt_of_element_balance`, and global
  semidiscrete mass conservation `thm_global_semidiscrete_mass` across first-order `GC-FV`,
  high-order `GC-DG`, and low-order subcell `GC-FV`;
* concrete `4`-element / `4`-cell (`Fin 2 × Fin 2`) unit-square meshes in both periodic
  (`periodicCartesianDGMesh2x2`, `periodicFVGlobalMesh2x2`) and open-boundary
  (`openCartesianDGMesh2x2`, `openFVGlobalMesh2x2`) configurations, with interior-face membership
  guarantees on every element;
* multi-cell and multi-element joint non-vacuity theorems (`fv_global_mesh_2x2_joint_nonvacuity`,
  `dg_global_mesh_2x2_joint_nonvacuity`) instantiating all three clauses of
  `thm_global_semidiscrete_mass` on genuinely non-constant, non-hydrostatic admissible GPR states.

## Main declarations

* `Papers.arxiv_2610_34755.FVGlobalMesh`, `Papers.arxiv_2610_34755.CartesianDGMesh`,
  `Papers.arxiv_2610_34755.IsConformingDGTrace`, `Papers.arxiv_2610_34755.conformingMeshTraces`,
  `Papers.arxiv_2610_34755.isConformingDGTrace_conformingMeshTraces`,
  `Papers.arxiv_2610_34755.thm_global_semidiscrete_mass`.
* `Papers.arxiv_2610_34755.periodicCartesianDGMesh2x2`,
  `Papers.arxiv_2610_34755.openCartesianDGMesh2x2`,
  `Papers.arxiv_2610_34755.periodicFVGlobalMesh2x2`,
  `Papers.arxiv_2610_34755.openFVGlobalMesh2x2`.
* `Papers.arxiv_2610_34755.fv_global_mesh_2x2_joint_nonvacuity`,
  `Papers.arxiv_2610_34755.dg_global_mesh_2x2_joint_nonvacuity`.

## Source correspondence

* Section 4.5 of `arXiv:2610.34755` (`\label{sec:global-mass}`,
  Theorem 4.4 `\label{thm:global-semidiscrete-mass}`,
  `\eqref{eq:global-FV-mass}`–`\eqref{eq:global-periodic-mass}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_34755

open Matrix NumericalAnalysis.DiscontinuousGalerkin NumericalAnalysis.SummationByParts

local notation "NodalField" => fun N ↦ Fin (N + 1) → Fin (N + 1) → ReducedGPRState
local notation "SubLFX" => fun N ↦ Fin N → Fin (N + 1) → ℝ
local notation "SubLFY" => fun N ↦ Fin (N + 1) → Fin N → ℝ
local notation "Mat3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Vec3" => Fin 3 → ℝ

/-! ### 1. Global Conforming Meshes, Conforming Trace Builder, and Mass Conservation -/

section GlobalSemidiscreteMass

private theorem sum_involution_neg_eq_zero {α : Type*} (s : Finset α)
    (flip : α → α) (g : α → ℝ) (hmem : ∀ x ∈ s, flip x ∈ s)
    (hinv : ∀ x ∈ s, flip (flip x) = x) (hodd : ∀ x ∈ s, g (flip x) = -g x) :
    (∑ x ∈ s, g x) = 0 := by
  have hbij : (∑ x ∈ s, g (flip x)) = ∑ x ∈ s, g x := Finset.sum_nbij flip hmem
    (fun x hx y hy hxy ↦ by have hx' := congrArg flip hxy; rwa [hinv x hx, hinv y hy] at hx')
    (fun y hy ↦ ⟨flip y, hmem y hy, hinv y hy⟩) (fun _ _ ↦ rfl)
  have hneg : (∑ x ∈ s, g (flip x)) = -∑ x ∈ s, g x := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl hodd
  linarith

/-- Conforming finite-volume global mesh on cell index type `κ` and directed half-face type `ι`. -/
structure FVGlobalMesh (κ ι : Type*) [DecidableEq κ] [DecidableEq ι] where
  /-- Active mesh cells. -/
  cells : Finset κ
  /-- Cell volumes `|K|`. -/
  vol : κ → ℝ
  /-- Directed half-faces belonging to cell `K`. -/
  faces : κ → Finset ι
  /-- Owning cell of directed half-face `f`. -/
  owner : ι → κ
  /-- Measure `|f|` of directed half-face `f`. -/
  area : ι → ℝ
  /-- Outward unit normal `n_f` on directed half-face `f`. -/
  normal : ι → Vec3
  /-- Lax–Friedrichs half-wave-speed `\ell_f` on `f`. -/
  lf : ι → ℝ
  /-- Interior directed half-faces. -/
  intFaces : Finset ι
  /-- Physical-boundary directed half-faces. -/
  bdryFaces : Finset ι
  /-- Twin-half-face involution on interior faces. -/
  flip : ι → ι
  /-- Nonvanishing cell volume on every active cell. -/
  vol_ne_zero : ∀ K ∈ cells, vol K ≠ 0
  /-- Closed polyhedral boundary geometry `\sum_{f \in F(K)} |f| n_f = 0` on every active cell. -/
  closed_cell : ∀ K ∈ cells, IsClosedCellGeometry (faces K) area normal
  /-- Pairwise disjointness of directed half-face sets across distinct active cells. -/
  faces_disjoint : ∀ K₁ ∈ cells, ∀ K₂ ∈ cells, K₁ ≠ K₂ → Disjoint (faces K₁) (faces K₂)
  /-- Consistency between `owner` and cell half-face membership. -/
  owner_faces : ∀ K ∈ cells, ∀ f ∈ faces K, owner f = K
  /-- Disjointness of interior and physical-boundary half-face sets. -/
  disjoint_int_bdry : Disjoint intFaces bdryFaces
  /-- Partition of all active cell half-faces into `intFaces ∪ bdryFaces`. -/
  biUnion_faces : cells.biUnion faces = intFaces ∪ bdryFaces
  /-- Closure of `intFaces` under the twin involution `flip`. -/
  flip_mem : ∀ f ∈ intFaces, flip f ∈ intFaces
  /-- Involutivity of `flip` on `intFaces`. -/
  flip_involutive : ∀ f ∈ intFaces, flip (flip f) = f
  /-- Equality of face measures across interior twin half-faces. -/
  flip_area : ∀ f ∈ intFaces, area (flip f) = area f
  /-- Symmetry of Lax–Friedrichs half-wave-speed across interior twin half-faces. -/
  flip_lf : ∀ f ∈ intFaces, lf (flip f) = lf f
  /-- Opposite outward unit normals across interior twin half-faces. -/
  flip_normal : ∀ f ∈ intFaces, normal (flip f) = -normal f

/-- Neighbor state seen across directed half-face `f` in an `FVGlobalMesh`. -/
def FVGlobalMesh.extState {κ ι : Type*} [DecidableEq κ] [DecidableEq ι] (M : FVGlobalMesh κ ι)
    (U : κ → ReducedGPRState) (uBdry : ι → ReducedGPRState) (f : ι) : ReducedGPRState :=
  if f ∈ M.intFaces then U (M.owner (M.flip f)) else uBdry f

/-- Definitional equation for `FVGlobalMesh.extState`. -/
theorem FVGlobalMesh.extState_def {κ ι : Type*} [DecidableEq κ] [DecidableEq ι]
    (M : FVGlobalMesh κ ι) (U : κ → ReducedGPRState) (uBdry : ι → ReducedGPRState) (f : ι) :
    M.extState U uBdry f = if f ∈ M.intFaces then U (M.owner (M.flip f)) else uBdry f := rfl

/-- Global discrete finite-volume mass `\mathcal{M}_h^{\mathrm{FV}} = \sum_K |K| \rho_K`. -/
def fvGlobalMass {κ ι : Type*} [DecidableEq κ] [DecidableEq ι] (ρ₀ : ℝ) (M : FVGlobalMesh κ ι)
    (U : κ → ReducedGPRState) : ℝ := ∑ K ∈ M.cells, M.vol K * recoveredDensity ρ₀ (U K)

/-- Definitional equation for `fvGlobalMass`. -/
theorem fvGlobalMass_def {κ ι : Type*} [DecidableEq κ] [DecidableEq ι] (ρ₀ : ℝ)
    (M : FVGlobalMesh κ ι) (U : κ → ReducedGPRState) :
    fvGlobalMass ρ₀ M U = ∑ K ∈ M.cells, M.vol K * recoveredDensity ρ₀ (U K) := rfl

/-- Global outward finite-volume boundary mass flux `\mathcal{F}_{\partial\Omega}^{\mathrm{FV}}`. -/
noncomputable def fvBoundaryMassFlux {κ ι : Type*} [DecidableEq κ] [DecidableEq ι] (ρ₀ : ℝ)
    (M : FVGlobalMesh κ ι) (U : κ → ReducedGPRState) (uBdry : ι → ReducedGPRState) : ℝ :=
  ∑ f ∈ M.bdryFaces, M.area f *
    gcfvDensityFlux ρ₀ (M.lf f) (U (M.owner f)) (M.extState U uBdry f) (M.normal f)

/-- Definitional equation for `fvBoundaryMassFlux`. -/
theorem fvBoundaryMassFlux_def {κ ι : Type*} [DecidableEq κ] [DecidableEq ι] (ρ₀ : ℝ)
    (M : FVGlobalMesh κ ι) (U : κ → ReducedGPRState) (uBdry : ι → ReducedGPRState) :
    fvBoundaryMassFlux ρ₀ M U uBdry = ∑ f ∈ M.bdryFaces, M.area f *
      gcfvDensityFlux ρ₀ (M.lf f) (U (M.owner f)) (M.extState U uBdry f) (M.normal f) := rfl

/-- Conforming affine Cartesian `DG` mesh on element index type `κ`. -/
structure CartesianDGMesh (κ : Type*) [DecidableEq κ] where
  /-- Active Cartesian elements. -/
  elems : Finset κ
  /-- Element geometry map `K ↦ CartesianElement2D`. -/
  elem : κ → CartesianElement2D
  /-- Interior element-face pairs `(K, s)`. -/
  intFaces : Finset (κ × RectFace2D)
  /-- Physical-boundary element-face pairs `(K, s)`. -/
  bdryFaces : Finset (κ × RectFace2D)
  /-- Twin-face involution on interior element faces. -/
  flip : κ × RectFace2D → κ × RectFace2D
  /-- Nonvanishing width `h_{K,x} ≠ 0` on every active element. -/
  hx_ne_zero : ∀ K ∈ elems, (elem K).hx ≠ 0
  /-- Nonvanishing height `h_{K,y} ≠ 0` on every active element. -/
  hy_ne_zero : ∀ K ∈ elems, (elem K).hy ≠ 0
  /-- Disjointness of interior and physical-boundary element-face sets. -/
  disjoint_int_bdry : Disjoint intFaces bdryFaces
  /-- Partition of all active element faces `elems ×ˢ univ` into `intFaces ∪ bdryFaces`. -/
  faces_partition : elems ×ˢ (Finset.univ : Finset RectFace2D) = intFaces ∪ bdryFaces
  /-- Closure of `intFaces` under `flip`. -/
  flip_mem : ∀ f ∈ intFaces, flip f ∈ intFaces
  /-- Involutivity of `flip` on `intFaces`. -/
  flip_involutive : ∀ f ∈ intFaces, flip (flip f) = f
  /-- Matching face Jacobians across interior twin element faces. -/
  flip_faceJac : ∀ f ∈ intFaces, (elem (flip f).1).faceJac (flip f).2 = (elem f.1).faceJac f.2
  /-- Opposite outward unit normals across interior twin element faces. -/
  flip_normal : ∀ f ∈ intFaces, (flip f).2.outwardNormal = -f.2.outwardNormal

/-- Conforming inter-element trace coupling predicate on `CartesianDGMesh`. -/
def IsConformingDGTrace {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ) (N : ℕ)
    (tr : κ → ElementFaceTraces N) (U : κ → NodalField N) : Prop :=
  ∀ f ∈ M.intFaces, ∀ q : Fin (N + 1),
    (tr f.1).extState f.2 q = nodalFaceTrace (U (M.flip f).1) (M.flip f).2 q ∧
    (tr (M.flip f).1).faceLF (M.flip f).2 q = (tr f.1).faceLF f.2 q

/-- Definitional characterization of `IsConformingDGTrace`. -/
theorem isConformingDGTrace_iff {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ) (N : ℕ)
    (tr : κ → ElementFaceTraces N) (U : κ → NodalField N) :
    IsConformingDGTrace M N tr U ↔ ∀ f ∈ M.intFaces, ∀ q : Fin (N + 1),
      (tr f.1).extState f.2 q = nodalFaceTrace (U (M.flip f).1) (M.flip f).2 q ∧
      (tr (M.flip f).1).faceLF (M.flip f).2 q = (tr f.1).faceLF f.2 q := Iff.rfl

/-- Canonical conforming trace builder on a `CartesianDGMesh`: sets interior external face traces
from the twin neighbor's `nodalFaceTrace` via `M.flip`, sets physical-boundary external traces from
`uBdry`, and sets all face Lax–Friedrichs half-wave speeds to `lfConst`. -/
def conformingMeshTraces {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ) (N : ℕ)
    (lfConst : ℝ) (U : κ → NodalField N)
    (uBdry : κ × RectFace2D → Fin (N + 1) → ReducedGPRState) (K : κ) : ElementFaceTraces N where
  uLeft q :=
    if (K, .left) ∈ M.intFaces then
      nodalFaceTrace (U (M.flip (K, .left)).1) (M.flip (K, .left)).2 q
    else uBdry (K, .left) q
  uRight q :=
    if (K, .right) ∈ M.intFaces then
      nodalFaceTrace (U (M.flip (K, .right)).1) (M.flip (K, .right)).2 q
    else uBdry (K, .right) q
  uBottom q :=
    if (K, .bottom) ∈ M.intFaces then
      nodalFaceTrace (U (M.flip (K, .bottom)).1) (M.flip (K, .bottom)).2 q
    else uBdry (K, .bottom) q
  uTop q :=
    if (K, .top) ∈ M.intFaces then
      nodalFaceTrace (U (M.flip (K, .top)).1) (M.flip (K, .top)).2 q
    else uBdry (K, .top) q
  lfLeft _ := lfConst
  lfRight _ := lfConst
  lfBottom _ := lfConst
  lfTop _ := lfConst

/-- Definitional equation for `conformingMeshTraces`. -/
theorem conformingMeshTraces_def {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ) (N : ℕ)
    (lfConst : ℝ) (U : κ → NodalField N)
    (uBdry : κ × RectFace2D → Fin (N + 1) → ReducedGPRState) (K : κ) :
    conformingMeshTraces M N lfConst U uBdry K =
      { uLeft := fun q ↦
          if (K, .left) ∈ M.intFaces then
            nodalFaceTrace (U (M.flip (K, .left)).1) (M.flip (K, .left)).2 q
          else uBdry (K, .left) q
        uRight := fun q ↦
          if (K, .right) ∈ M.intFaces then
            nodalFaceTrace (U (M.flip (K, .right)).1) (M.flip (K, .right)).2 q
          else uBdry (K, .right) q
        uBottom := fun q ↦
          if (K, .bottom) ∈ M.intFaces then
            nodalFaceTrace (U (M.flip (K, .bottom)).1) (M.flip (K, .bottom)).2 q
          else uBdry (K, .bottom) q
        uTop := fun q ↦
          if (K, .top) ∈ M.intFaces then
            nodalFaceTrace (U (M.flip (K, .top)).1) (M.flip (K, .top)).2 q
          else uBdry (K, .top) q
        lfLeft := fun _ ↦ lfConst
        lfRight := fun _ ↦ lfConst
        lfBottom := fun _ ↦ lfConst
        lfTop := fun _ ↦ lfConst } := rfl

@[simp]
theorem conformingMeshTraces_extState {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ) (N : ℕ)
    (lfConst : ℝ) (U : κ → NodalField N)
    (uBdry : κ × RectFace2D → Fin (N + 1) → ReducedGPRState) (K : κ) (s : RectFace2D)
    (q : Fin (N + 1)) :
    (conformingMeshTraces M N lfConst U uBdry K).extState s q =
      if (K, s) ∈ M.intFaces then
        nodalFaceTrace (U (M.flip (K, s)).1) (M.flip (K, s)).2 q
      else uBdry (K, s) q := by
  cases s <;> rfl

@[simp]
theorem conformingMeshTraces_faceLF {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ) (N : ℕ)
    (lfConst : ℝ) (U : κ → NodalField N)
    (uBdry : κ × RectFace2D → Fin (N + 1) → ReducedGPRState) (K : κ) (s : RectFace2D)
    (q : Fin (N + 1)) :
    (conformingMeshTraces M N lfConst U uBdry K).faceLF s q = lfConst := by
  cases s <;> rfl

/-- Every trace family constructed by `conformingMeshTraces` satisfies `IsConformingDGTrace`. -/
theorem isConformingDGTrace_conformingMeshTraces {κ : Type*} [DecidableEq κ]
    (M : CartesianDGMesh κ) (N : ℕ) (lfConst : ℝ) (U : κ → NodalField N)
    (uBdry : κ × RectFace2D → Fin (N + 1) → ReducedGPRState) :
    IsConformingDGTrace M N (conformingMeshTraces M N lfConst U uBdry) U := by
  intro f hf q
  rcases f with ⟨K, s⟩
  simp [conformingMeshTraces_extState, conformingMeshTraces_faceLF, hf]

/-- Global LGL quadrature mass
`\mathcal{M}_h^{\mathrm{DG}} = \sum_K \sum_{i,j} m_{ij}^K \rho_{ij}^K`. -/
noncomputable def dgGlobalMass {κ : Type*} [DecidableEq κ] (ρ₀ : ℝ) (M : CartesianDGMesh κ)
    (N : ℕ) (U : κ → NodalField N) : ℝ :=
  ∑ K ∈ M.elems, ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
    (M.elem K).subcellMass N i j * recoveredDensity ρ₀ (U K i j)

/-- Definitional equation for `dgGlobalMass`. -/
theorem dgGlobalMass_def {κ : Type*} [DecidableEq κ] (ρ₀ : ℝ) (M : CartesianDGMesh κ) (N : ℕ)
    (U : κ → NodalField N) :
    dgGlobalMass ρ₀ M N U = ∑ K ∈ M.elems, ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      (M.elem K).subcellMass N i j * recoveredDensity ρ₀ (U K i j) := rfl

/-- Global outward `DG` boundary mass flux `\mathcal{F}_{\partial\Omega}^{\mathrm{DG}}`. -/
noncomputable def dgBoundaryMassFlux {κ : Type*} [DecidableEq κ] (ρ₀ : ℝ) (M : CartesianDGMesh κ)
    (N : ℕ) (tr : κ → ElementFaceTraces N) (U : κ → NodalField N) : ℝ :=
  ∑ f ∈ M.bdryFaces, ∑ q : Fin (N + 1), (M.elem f.1).faceJac f.2 * gllRefWeights N q *
    gcfvDensityFlux ρ₀ ((tr f.1).faceLF f.2 q) (nodalFaceTrace (U f.1) f.2 q)
      ((tr f.1).extState f.2 q) f.2.outwardNormal

/-- Definitional equation for `dgBoundaryMassFlux`. -/
theorem dgBoundaryMassFlux_def {κ : Type*} [DecidableEq κ] (ρ₀ : ℝ) (M : CartesianDGMesh κ)
    (N : ℕ) (tr : κ → ElementFaceTraces N) (U : κ → NodalField N) :
    dgBoundaryMassFlux ρ₀ M N tr U =
      ∑ f ∈ M.bdryFaces, ∑ q : Fin (N + 1), (M.elem f.1).faceJac f.2 * gllRefWeights N q *
        gcfvDensityFlux ρ₀ ((tr f.1).faceLF f.2 q) (nodalFaceTrace (U f.1) f.2 q)
          ((tr f.1).extState f.2 q) f.2.outwardNormal := rfl

/-- Summing `elementOutwardMassFlux` over a `CartesianDGMesh` cancels conforming interior faces. -/
theorem sum_elementOutwardMassFlux_eq_dgBoundaryMassFlux {κ : Type*} [DecidableEq κ] (ρ₀ : ℝ)
    (M : CartesianDGMesh κ) (N : ℕ) (tr : κ → ElementFaceTraces N) (U : κ → NodalField N)
    (hconf : IsConformingDGTrace M N tr U) :
    (∑ K ∈ M.elems, elementOutwardMassFlux ρ₀ (M.elem K) N (tr K) (U K)) =
      dgBoundaryMassFlux ρ₀ M N tr U := by
  let g : κ × RectFace2D → ℝ := fun f ↦
    ∑ q : Fin (N + 1), (M.elem f.1).faceJac f.2 * gllRefWeights N q *
      gcfvDensityFlux ρ₀ ((tr f.1).faceLF f.2 q) (nodalFaceTrace (U f.1) f.2 q)
        ((tr f.1).extState f.2 q) f.2.outwardNormal
  have helem : (∑ K ∈ M.elems, elementOutwardMassFlux ρ₀ (M.elem K) N (tr K) (U K)) =
      ∑ f ∈ M.elems ×ˢ (Finset.univ : Finset RectFace2D), g f := by
    rw [Finset.sum_product]; refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [elementOutwardMassFlux_def]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp [g]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hint_zero : (∑ f ∈ M.intFaces, g f) = 0 := by
    refine sum_involution_neg_eq_zero M.intFaces M.flip g M.flip_mem M.flip_involutive ?_
    intro f hf; dsimp [g]; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hc1 := hconf f hf q; have hc2 := hconf (M.flip f) (M.flip_mem f hf) q
    rw [M.flip_involutive f hf] at hc2
    rw [M.flip_faceJac f hf, M.flip_normal f hf, hc1.2, hc2.1, hc1.1,
      gcfvDensityFlux_neg_normal_eq]; ring
  rw [helem, M.faces_partition, Finset.sum_union M.disjoint_int_bdry, hint_zero, zero_add,
    dgBoundaryMassFlux_def]

/-- Reusable global `CartesianDGMesh` mass-balance wrapper for elementwise mass-conservative
schemes. -/
theorem dgGlobalMass_hasDerivAt_of_element_balance {κ : Type*} [DecidableEq κ] (ρ₀ : ℝ)
    (M : CartesianDGMesh κ) (N : ℕ) (tr : ℝ → κ → ElementFaceTraces N)
    (U : ℝ → κ → NodalField N) {t : ℝ} (Dρ : κ → Fin (N + 1) → Fin (N + 1) → ℝ)
    (hconf : IsConformingDGTrace M N (tr t) (U t))
    (hderiv : ∀ K ∈ M.elems, ∀ i j : Fin (N + 1),
      HasDerivAt (fun τ ↦ recoveredDensity ρ₀ (U τ K i j)) (Dρ K i j) t)
    (helem_bal : ∀ K ∈ M.elems,
      (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), (M.elem K).subcellMass N i j * Dρ K i j) =
        -elementOutwardMassFlux ρ₀ (M.elem K) N (tr t K) (U t K)) :
    HasDerivAt (fun τ ↦ dgGlobalMass ρ₀ M N (U τ)) (-dgBoundaryMassFlux ρ₀ M N (tr t) (U t)) t ∧
    deriv (fun τ ↦ dgGlobalMass ρ₀ M N (U τ)) t + dgBoundaryMassFlux ρ₀ M N (tr t) (U t) = 0 ∧
    (M.bdryFaces = ∅ → deriv (fun τ ↦ dgGlobalMass ρ₀ M N (U τ)) t = 0) := by
  have hd : HasDerivAt (fun τ ↦ dgGlobalMass ρ₀ M N (U τ))
      (∑ K ∈ M.elems, ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (M.elem K).subcellMass N i j * Dρ K i j) t := by
    unfold dgGlobalMass; exact HasDerivAt.fun_sum fun K hK ↦ HasDerivAt.fun_sum fun i _ ↦
      HasDerivAt.fun_sum fun j _ ↦ (hderiv K hK i j).const_mul _
  rw [Finset.sum_congr rfl fun K hK ↦ helem_bal K hK, Finset.sum_neg_distrib,
    sum_elementOutwardMassFlux_eq_dgBoundaryMassFlux ρ₀ M N (tr t) (U t) hconf] at hd
  exact ⟨hd, by linarith [hd.deriv], fun hper ↦ by
    rw [hd.deriv, show dgBoundaryMassFlux ρ₀ M N (tr t) (U t) = 0 by
      simp [dgBoundaryMassFlux_def, hper], neg_zero]⟩

/-- **Global semidiscrete mass balance**: under an isochoric distortion source `w : S_A = 0`, global
discrete mass evolves solely through physical boundary mass fluxes (and is invariant on periodic
meshes with `bdryFaces = ∅`) for:
1. first-order `GC-FV` on any `FVGlobalMesh`;
2. high-order `GC-DG` (`1 ≤ N`) on any `CartesianDGMesh` with conforming interior face traces;
3. low-order subcell `GC-FV` (`1 ≤ N`) on any `CartesianDGMesh` with conforming interior face
   traces. -/
theorem thm_global_semidiscrete_mass {C : GPRClosure} (hiso : IsIsochoricSource C.sourceA) :
    (∀ {κ ι : Type*} [DecidableEq κ] [DecidableEq ι] (M : FVGlobalMesh κ ι)
        (U : ℝ → κ → ReducedGPRState) (uBdry : ℝ → ι → ReducedGPRState) {t : ℝ},
      (∀ K ∈ M.cells, C.IsAdmissible (U t K)) →
      (∀ K ∈ M.cells, ∀ r s : Fin 3, DifferentiableAt ℝ (fun τ ↦ (U τ K).A r s) t) →
      (∀ K ∈ M.cells,
        let R := gcfvCellRHS (M.faces K) (M.vol K) M.area M.normal M.lf
          (M.extState (U t) (uBdry t)) C (U t K)
        deriv (fun τ ↦ (U τ K).Y.m) t = R.Y.m ∧
        deriv (fun τ ↦ (U τ K).Y.totalEnergy) t = R.Y.totalEnergy ∧
        (∀ r s : Fin 3, deriv (fun τ ↦ (U τ K).A r s) t = R.A r s)) →
      deriv (fun τ ↦ fvGlobalMass C.ρ₀ M (U τ)) t + fvBoundaryMassFlux C.ρ₀ M (U t) (uBdry t) = 0 ∧
        (M.bdryFaces = ∅ → deriv (fun τ ↦ fvGlobalMass C.ρ₀ M (U τ)) t = 0)) ∧
    (∀ {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ) {N : ℕ}, 1 ≤ N →
      ∀ (tr : ℝ → κ → ElementFaceTraces N) (U : ℝ → κ → NodalField N) {t : ℝ},
        IsConformingDGTrace M N (tr t) (U t) →
        (∀ K ∈ M.elems, ∀ i j : Fin (N + 1), (U t K i j).A.det ≠ 0) →
        (∀ K ∈ M.elems, ∀ i j : Fin (N + 1), ∀ r s : Fin 3,
          HasDerivAt (fun τ ↦ (U τ K i j).A r s)
            ((gcdgRHS C (M.elem K) N (tr t K) (U t K) i j).A r s) t) →
        deriv (fun τ ↦ dgGlobalMass C.ρ₀ M N (U τ)) t +
            dgBoundaryMassFlux C.ρ₀ M N (tr t) (U t) = 0 ∧
          (M.bdryFaces = ∅ → deriv (fun τ ↦ dgGlobalMass C.ρ₀ M N (U τ)) t = 0)) ∧
    (∀ {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ) {N : ℕ}, 1 ≤ N →
      ∀ (tr : ℝ → κ → ElementFaceTraces N) (lfSubX : ℝ → κ → SubLFX N)
          (lfSubY : ℝ → κ → SubLFY N) (U : ℝ → κ → NodalField N) {t : ℝ},
        IsConformingDGTrace M N (tr t) (U t) →
        (∀ K ∈ M.elems, ∀ i j : Fin (N + 1), (U t K i j).A.det ≠ 0) →
        (∀ K ∈ M.elems, ∀ i j : Fin (N + 1), ∀ r s : Fin 3,
          HasDerivAt (fun τ ↦ (U τ K i j).A r s)
            ((gcfvLowSubcellRHS C (M.elem K) N (tr t K) (lfSubX t K) (lfSubY t K)
              (U t K) i j).A r s) t) →
        deriv (fun τ ↦ dgGlobalMass C.ρ₀ M N (U τ)) t +
            dgBoundaryMassFlux C.ρ₀ M N (tr t) (U t) = 0 ∧
          (M.bdryFaces = ∅ → deriv (fun τ ↦ dgGlobalMass C.ρ₀ M N (U τ)) t = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro κ ι _ _ M U uBdry t hadm hdiff hode
    let gf : ι → ℝ := fun f ↦ M.area f *
      gcfvDensityFlux C.ρ₀ (M.lf f) (U t (M.owner f)) (M.extState (U t) (uBdry t) f) (M.normal f)
    have hcell : ∀ K ∈ M.cells, HasDerivAt
        (fun τ ↦ M.vol K * recoveredDensity C.ρ₀ (U τ K)) (-∑ f ∈ M.faces K, gf f) t := by
      intro K hK
      have hfv := (thm_GC_FV (M.faces K) (M.vol K) M.area M.normal (M.closed_cell K hK) M.lf
        (fun f τ ↦ M.extState (U τ) (uBdry τ) f) C hiso (fun τ ↦ U τ K)
        (hadm K hK) (hdiff K hK) (hode K hK)).1
      have hd_vol : HasDerivAt (fun τ ↦ M.vol K * recoveredDensity C.ρ₀ (U τ K))
          (M.vol K * deriv (fun τ ↦ recoveredDensity C.ρ₀ (U τ K)) t) t :=
        (((hasDerivAt_det fun r s ↦
          (hdiff K hK r s).hasDerivAt).const_mul C.ρ₀).differentiableAt).hasDerivAt.const_mul _
      have hmul := congrArg (fun x ↦ M.vol K * x) hfv
      rw [mul_zero, mul_add, ← mul_assoc, mul_inv_cancel₀ (M.vol_ne_zero K hK), one_mul] at hmul
      have hfg : (∑ f ∈ M.faces K, gf f) = ∑ f ∈ M.faces K, M.area f *
          gcfvDensityFlux C.ρ₀ (M.lf f) (U t K) (M.extState (U t) (uBdry t) f) (M.normal f) :=
        Finset.sum_congr rfl fun f hf ↦ by dsimp [gf]; rw [M.owner_faces K hK f hf]
      rwa [show M.vol K * deriv (fun τ ↦ recoveredDensity C.ρ₀ (U τ K)) t = -∑ f ∈ M.faces K, gf f
        by linarith] at hd_vol
    have hglob : HasDerivAt (fun τ ↦ fvGlobalMass C.ρ₀ M (U τ))
        (∑ K ∈ M.cells, -∑ f ∈ M.faces K, gf f) t := by
      unfold fvGlobalMass; exact HasDerivAt.fun_sum hcell
    have hint0 : (∑ f ∈ M.intFaces, gf f) = 0 := by
      refine sum_involution_neg_eq_zero M.intFaces M.flip gf M.flip_mem M.flip_involutive ?_
      intro f hf; have hf' := M.flip_mem f hf; dsimp [gf]
      simp only [FVGlobalMesh.extState_def, hf, hf', ↓reduceIte]
      rw [M.flip_involutive f hf, M.flip_area f hf, M.flip_lf f hf, M.flip_normal f hf,
        gcfvDensityFlux_neg_normal_eq]; ring
    rw [Finset.sum_neg_distrib,
      ← Finset.sum_biUnion (fun K₁ hK₁ K₂ hK₂ hne ↦ M.faces_disjoint K₁ hK₁ K₂ hK₂ hne),
      M.biUnion_faces, Finset.sum_union M.disjoint_int_bdry, hint0, zero_add,
      show (∑ f ∈ M.bdryFaces, gf f) = fvBoundaryMassFlux C.ρ₀ M (U t) (uBdry t) from rfl] at hglob
    exact ⟨by linarith [hglob.deriv], fun hper ↦ by
      rw [hglob.deriv, show fvBoundaryMassFlux C.ρ₀ M (U t) (uBdry t) = 0 by
        simp [fvBoundaryMassFlux_def, hper], neg_zero]⟩
  · intro κ _ M N hN tr U t hconf hdet hA_deriv
    exact (fun h ↦ ⟨h.2.1, h.2.2⟩) (dgGlobalMass_hasDerivAt_of_element_balance C.ρ₀ M N tr U
      (fun K i j ↦ gcdgDensitySpatialOp C.ρ₀ (M.elem K) N (tr t K) (U t K) i j) hconf
      (fun K hK i j ↦ (thm_GC_DG_compatibility hiso (M.elem K) N (fun τ ↦ tr τ K)
        (fun τ ↦ U τ K) i j (hdet K hK i j) (hA_deriv K hK i j)).1)
      (fun K hK ↦ by
        simp_rw [gcdgDensitySpatialOp_eq_subcell C.ρ₀ (M.elem K) hN (tr t K) (U t K)]
        exact subcellDensityResidual_element_mass_balance C.ρ₀ (M.hx_ne_zero K hK)
          (M.hy_ne_zero K hK) hN (tr t K) (U t K) (consSubcellFluxRhoX C.ρ₀ N (tr t K) (U t K))
          (consSubcellFluxRhoY C.ρ₀ N (tr t K) (U t K))
          (fun _ ↦ by simp [consSubcellFluxRhoX_def]) (fun _ ↦ by simp [consSubcellFluxRhoX_def])
          (fun _ ↦ by simp [consSubcellFluxRhoY_def]) (fun _ ↦ by simp [consSubcellFluxRhoY_def])))
  · intro κ _ M N hN tr lfSubX lfSubY U t hconf hdet hA_deriv
    exact (fun h ↦ ⟨h.2.1, h.2.2⟩) (dgGlobalMass_hasDerivAt_of_element_balance C.ρ₀ M N tr U
      (fun K i j ↦ gcfvLowDensityResidual C.ρ₀ (M.elem K) N (tr t K) (lfSubX t K)
        (lfSubY t K) (U t K) i j) hconf
      (fun K hK i j ↦ (gcfvLowSubcell_density hiso (M.elem K) (fun τ ↦ tr τ K)
        (fun τ ↦ lfSubX τ K) (fun τ ↦ lfSubY τ K) (fun τ ↦ U τ K) i j
        (hdet K hK i j) (hA_deriv K hK i j)).1)
      (fun K hK ↦ by
        simp_rw [gcfvLowDensityResidual_def]
        exact subcellDensityResidual_element_mass_balance C.ρ₀ (M.hx_ne_zero K hK)
          (M.hy_ne_zero K hK) hN (tr t K) (U t K)
          (lowSubcellFluxRhoX C.ρ₀ N (tr t K) (lfSubX t K) (U t K))
          (lowSubcellFluxRhoY C.ρ₀ N (tr t K) (lfSubY t K) (U t K))
          (fun j ↦ (low_high_boundary_flux_eq C N (tr t K) (lfSubX t K) (lfSubY t K)
            (U t K) 0 j).2.2.2.2.1.1)
          (fun j ↦ (low_high_boundary_flux_eq C N (tr t K) (lfSubX t K) (lfSubY t K)
            (U t K) 0 j).2.2.2.2.2.1.1)
          (fun i ↦ (low_high_boundary_flux_eq C N (tr t K) (lfSubX t K) (lfSubY t K)
            (U t K) i 0).2.2.2.2.2.2.1.1)
          (fun i ↦ (low_high_boundary_flux_eq C N (tr t K) (lfSubX t K) (lfSubY t K)
            (U t K) i 0).2.2.2.2.2.2.2.1)))

end GlobalSemidiscreteMass

/-! ### 2. Concrete `2 × 2` Periodic and Open-Boundary `FV` & `DG` Meshes -/

section ConcreteMeshes2x2

/-- Unit-square element geometry on `[0, 2] × [0, 2]` indexed by `K = (ix, iy) : Fin 2 × Fin 2`,
with element `[ix, ix + 1] × [iy, iy + 1]` centered at `(ix + 1/2, iy + 1/2)`. -/
noncomputable def unitSquareElem2x2 (K : Fin 2 × Fin 2) : CartesianElement2D :=
  ⟨(K.1 : ℝ) + 1 / 2, (K.2 : ℝ) + 1 / 2, 1, 1⟩

/-- Definitional equation for `unitSquareElem2x2`. -/
theorem unitSquareElem2x2_def (K : Fin 2 × Fin 2) :
    unitSquareElem2x2 K = ⟨(K.1 : ℝ) + 1 / 2, (K.2 : ℝ) + 1 / 2, 1, 1⟩ := rfl

@[simp] theorem unitSquareElem2x2_hx (K : Fin 2 × Fin 2) : (unitSquareElem2x2 K).hx = 1 := rfl
@[simp] theorem unitSquareElem2x2_hy (K : Fin 2 × Fin 2) : (unitSquareElem2x2 K).hy = 1 := rfl

@[simp]
theorem unitSquareElem2x2_faceJac (K : Fin 2 × Fin 2) (s : RectFace2D) :
    (unitSquareElem2x2 K).faceJac s = 1 / 2 := by
  cases s <;> rfl

/-- Twin-face involution on `(Fin 2 × Fin 2) × RectFace2D` pairing opposing vertical and horizontal
interfaces across `Fin 2 × Fin 2`. -/
def flip2x2 : (Fin 2 × Fin 2) × RectFace2D → (Fin 2 × Fin 2) × RectFace2D
  | ((ix, iy), .left) => ((ix + 1, iy), .right)
  | ((ix, iy), .right) => ((ix + 1, iy), .left)
  | ((ix, iy), .bottom) => ((ix, iy + 1), .top)
  | ((ix, iy), .top) => ((ix, iy + 1), .bottom)

/-- Definitional equation for `flip2x2`. -/
theorem flip2x2_def (f : (Fin 2 × Fin 2) × RectFace2D) :
    flip2x2 f =
      match f with
      | ((ix, iy), .left) => ((ix + 1, iy), .right)
      | ((ix, iy), .right) => ((ix + 1, iy), .left)
      | ((ix, iy), .bottom) => ((ix, iy + 1), .top)
      | ((ix, iy), .top) => ((ix, iy + 1), .bottom) := by
  rcases f with ⟨⟨ix, iy⟩, s⟩; cases s <;> rfl

/-- Exact involutivity `flip2x2 (flip2x2 f) = f` on all `16` element-face pairs. -/
@[simp]
theorem flip2x2_involutive (f : (Fin 2 × Fin 2) × RectFace2D) : flip2x2 (flip2x2 f) = f := by
  rcases f with ⟨⟨ix, iy⟩, s⟩; fin_cases ix <;> fin_cases iy <;> cases s <;> rfl

/-- Opposite outward unit normals `(flip2x2 f).2.outwardNormal = -f.2.outwardNormal`. -/
theorem flip2x2_outwardNormal (f : (Fin 2 × Fin 2) × RectFace2D) :
    (flip2x2 f).2.outwardNormal = -f.2.outwardNormal := by
  rcases f with ⟨⟨ix, iy⟩, s⟩
  cases s <;> simp [flip2x2, RectFace2D.outwardNormal_def]

/-- Boolean selector for the `8` interior half-faces of `[0, 2] × [0, 2]` (along `x = 1` and
`y = 1`). -/
def isOpenIntFace2x2 (f : (Fin 2 × Fin 2) × RectFace2D) : Bool :=
  match f.2 with
  | .left => f.1.1 == 1
  | .right => f.1.1 == 0
  | .bottom => f.1.2 == 1
  | .top => f.1.2 == 0

/-- Definitional equation for `isOpenIntFace2x2`. -/
theorem isOpenIntFace2x2_def (f : (Fin 2 × Fin 2) × RectFace2D) :
    isOpenIntFace2x2 f =
      match f.2 with
      | .left => f.1.1 == 1
      | .right => f.1.1 == 0
      | .bottom => f.1.2 == 1
      | .top => f.1.2 == 0 := rfl

private theorem isOpenIntFace2x2_flip (f : (Fin 2 × Fin 2) × RectFace2D) :
    isOpenIntFace2x2 (flip2x2 f) = isOpenIntFace2x2 f := by
  revert f; decide

/-- Concrete `2 × 2` (`4`-element) periodic `CartesianDGMesh` on the torus `[0, 2]^2 / (2ℤ)^2`
(`intFaces = Finset.univ`, `bdryFaces = ∅`). -/
noncomputable def periodicCartesianDGMesh2x2 : CartesianDGMesh (Fin 2 × Fin 2) where
  elems := Finset.univ
  elem := unitSquareElem2x2
  intFaces := Finset.univ
  bdryFaces := ∅
  flip := flip2x2
  hx_ne_zero _ _ := one_ne_zero
  hy_ne_zero _ _ := one_ne_zero
  disjoint_int_bdry := Finset.disjoint_empty_right _
  faces_partition := by ext f; simp
  flip_mem _ _ := Finset.mem_univ _
  flip_involutive f _ := flip2x2_involutive f
  flip_faceJac f _ := by simp
  flip_normal f _ := flip2x2_outwardNormal f

/-- Definitional equation for `periodicCartesianDGMesh2x2`. -/
theorem periodicCartesianDGMesh2x2_def :
    periodicCartesianDGMesh2x2 =
      { elems := Finset.univ
        elem := unitSquareElem2x2
        intFaces := Finset.univ
        bdryFaces := ∅
        flip := flip2x2
        hx_ne_zero := fun _ _ ↦ one_ne_zero
        hy_ne_zero := fun _ _ ↦ one_ne_zero
        disjoint_int_bdry := Finset.disjoint_empty_right _
        faces_partition := periodicCartesianDGMesh2x2.faces_partition
        flip_mem := fun _ _ ↦ Finset.mem_univ _
        flip_involutive := fun f _ ↦ flip2x2_involutive f
        flip_faceJac := periodicCartesianDGMesh2x2.flip_faceJac
        flip_normal := fun f _ ↦ flip2x2_outwardNormal f } := rfl

@[simp] theorem periodicCartesianDGMesh2x2_elems :
    periodicCartesianDGMesh2x2.elems = Finset.univ := rfl
@[simp] theorem periodicCartesianDGMesh2x2_elem :
    periodicCartesianDGMesh2x2.elem = unitSquareElem2x2 := rfl
@[simp] theorem periodicCartesianDGMesh2x2_intFaces :
    periodicCartesianDGMesh2x2.intFaces = Finset.univ := rfl
@[simp] theorem periodicCartesianDGMesh2x2_bdryFaces :
    periodicCartesianDGMesh2x2.bdryFaces = ∅ := rfl
@[simp] theorem periodicCartesianDGMesh2x2_flip :
    periodicCartesianDGMesh2x2.flip = flip2x2 := rfl

/-- Element count `elems.card = 4` of `periodicCartesianDGMesh2x2`. -/
theorem periodicCartesianDGMesh2x2_elems_card : periodicCartesianDGMesh2x2.elems.card = 4 := by
  decide

/-- Interior half-face count `intFaces.card = 16` of `periodicCartesianDGMesh2x2`. -/
theorem periodicCartesianDGMesh2x2_intFaces_card :
    periodicCartesianDGMesh2x2.intFaces.card = 16 := by
  decide

/-- Concrete `2 × 2` (`4`-element) open-boundary `CartesianDGMesh` on `[0, 2] × [0, 2]`, with `8`
interior half-faces and `8` physical-boundary half-faces. -/
noncomputable def openCartesianDGMesh2x2 : CartesianDGMesh (Fin 2 × Fin 2) where
  elems := Finset.univ
  elem := unitSquareElem2x2
  intFaces := Finset.univ.filter fun f ↦ isOpenIntFace2x2 f = true
  bdryFaces := Finset.univ.filter fun f ↦ isOpenIntFace2x2 f = false
  flip := flip2x2
  hx_ne_zero _ _ := one_ne_zero
  hy_ne_zero _ _ := one_ne_zero
  disjoint_int_bdry := Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ by
    simp only [Finset.mem_filter] at hf₁ hf₂; rw [hf₁.2] at hf₂; exact Bool.noConfusion hf₂.2
  faces_partition := by
    ext f
    simp only [Finset.mem_product, Finset.mem_univ, and_self, Finset.mem_union, Finset.mem_filter,
      true_and, true_iff]
    cases isOpenIntFace2x2 f <;> simp
  flip_mem f hf := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    rwa [isOpenIntFace2x2_flip]
  flip_involutive f _ := flip2x2_involutive f
  flip_faceJac f _ := by simp
  flip_normal f _ := flip2x2_outwardNormal f

/-- Definitional equation for `openCartesianDGMesh2x2`. -/
theorem openCartesianDGMesh2x2_def :
    openCartesianDGMesh2x2 =
      { elems := Finset.univ
        elem := unitSquareElem2x2
        intFaces := Finset.univ.filter fun f ↦ isOpenIntFace2x2 f = true
        bdryFaces := Finset.univ.filter fun f ↦ isOpenIntFace2x2 f = false
        flip := flip2x2
        hx_ne_zero := fun _ _ ↦ one_ne_zero
        hy_ne_zero := fun _ _ ↦ one_ne_zero
        disjoint_int_bdry := openCartesianDGMesh2x2.disjoint_int_bdry
        faces_partition := openCartesianDGMesh2x2.faces_partition
        flip_mem := openCartesianDGMesh2x2.flip_mem
        flip_involutive := fun f _ ↦ flip2x2_involutive f
        flip_faceJac := openCartesianDGMesh2x2.flip_faceJac
        flip_normal := fun f _ ↦ flip2x2_outwardNormal f } := rfl

@[simp] theorem openCartesianDGMesh2x2_elems : openCartesianDGMesh2x2.elems = Finset.univ := rfl
@[simp] theorem openCartesianDGMesh2x2_elem :
    openCartesianDGMesh2x2.elem = unitSquareElem2x2 := rfl
@[simp] theorem openCartesianDGMesh2x2_intFaces :
    openCartesianDGMesh2x2.intFaces = Finset.univ.filter fun f ↦ isOpenIntFace2x2 f = true := rfl
@[simp] theorem openCartesianDGMesh2x2_bdryFaces :
    openCartesianDGMesh2x2.bdryFaces = Finset.univ.filter fun f ↦ isOpenIntFace2x2 f = false := rfl
@[simp] theorem openCartesianDGMesh2x2_flip : openCartesianDGMesh2x2.flip = flip2x2 := rfl

/-- Element count `elems.card = 4` of `openCartesianDGMesh2x2`. -/
theorem openCartesianDGMesh2x2_elems_card : openCartesianDGMesh2x2.elems.card = 4 := by decide

/-- Interior half-face count `intFaces.card = 8` of `openCartesianDGMesh2x2`. -/
theorem openCartesianDGMesh2x2_intFaces_card : openCartesianDGMesh2x2.intFaces.card = 8 := by
  decide

/-- Boundary half-face count `bdryFaces.card = 8` of `openCartesianDGMesh2x2`. -/
theorem openCartesianDGMesh2x2_bdryFaces_card : openCartesianDGMesh2x2.bdryFaces.card = 8 := by
  decide

/-- Nonemptiness of interior half-faces on `openCartesianDGMesh2x2`. -/
theorem openCartesianDGMesh2x2_intFaces_nonempty : openCartesianDGMesh2x2.intFaces.Nonempty :=
  Finset.card_pos.mp (by rw [openCartesianDGMesh2x2_intFaces_card]; decide)

/-- Nonemptiness of physical-boundary half-faces on `openCartesianDGMesh2x2`. -/
theorem openCartesianDGMesh2x2_bdryFaces_nonempty : openCartesianDGMesh2x2.bdryFaces.Nonempty :=
  Finset.card_pos.mp (by rw [openCartesianDGMesh2x2_bdryFaces_card]; decide)

/-- Every element `K` of `openCartesianDGMesh2x2` has at least one horizontal-normal (`x`-normal)
interior face (`.left` or `.right`). -/
theorem openCartesianDGMesh2x2_horiz_intFace_mem (K : Fin 2 × Fin 2) :
    (K, .left) ∈ openCartesianDGMesh2x2.intFaces ∨
      (K, .right) ∈ openCartesianDGMesh2x2.intFaces := by
  change (K, RectFace2D.left) ∈ Finset.univ.filter (fun f ↦ isOpenIntFace2x2 f = true) ∨
    (K, RectFace2D.right) ∈ Finset.univ.filter (fun f ↦ isOpenIntFace2x2 f = true)
  revert K; decide

/-- Every element `K` of `openCartesianDGMesh2x2` has at least one vertical-normal (`y`-normal)
interior face (`.bottom` or `.top`). -/
theorem openCartesianDGMesh2x2_vert_intFace_mem (K : Fin 2 × Fin 2) :
    (K, .bottom) ∈ openCartesianDGMesh2x2.intFaces ∨
      (K, .top) ∈ openCartesianDGMesh2x2.intFaces := by
  change (K, RectFace2D.bottom) ∈ Finset.univ.filter (fun f ↦ isOpenIntFace2x2 f = true) ∨
    (K, RectFace2D.top) ∈ Finset.univ.filter (fun f ↦ isOpenIntFace2x2 f = true)
  revert K; decide

private theorem closed_cell_unitSquare2x2 (K : Fin 2 × Fin 2) :
    IsClosedCellGeometry (({K} : Finset (Fin 2 × Fin 2)) ×ˢ (Finset.univ : Finset RectFace2D))
      (fun _ ↦ 1) (fun f ↦ f.2.outwardNormal) := by
  rw [isClosedCellGeometry_iff]
  ext r
  simp [show (Finset.univ : Finset RectFace2D) = {.left, .right, .bottom, .top} from rfl,
    RectFace2D.outwardNormal_def]

/-- Concrete `2 × 2` (`4`-cell) periodic `FVGlobalMesh` on `[0, 2]^2 / (2ℤ)^2` (`bdryFaces = ∅`). -/
def periodicFVGlobalMesh2x2 (lf₀ : ℝ) :
    FVGlobalMesh (Fin 2 × Fin 2) ((Fin 2 × Fin 2) × RectFace2D) where
  cells := Finset.univ
  vol _ := 1
  faces K := ({K} : Finset (Fin 2 × Fin 2)) ×ˢ Finset.univ
  owner := Prod.fst
  area _ := 1
  normal f := f.2.outwardNormal
  lf _ := lf₀
  intFaces := Finset.univ
  bdryFaces := ∅
  flip := flip2x2
  vol_ne_zero _ _ := one_ne_zero
  closed_cell K _ := by exact closed_cell_unitSquare2x2 K
  faces_disjoint _ _ _ _ hne := Finset.disjoint_left.mpr fun _ hf₁ hf₂ ↦
    hne ((Finset.mem_singleton.mp (Finset.mem_product.mp hf₁).1).symm.trans
      (Finset.mem_singleton.mp (Finset.mem_product.mp hf₂).1))
  owner_faces _ _ _ hf := Finset.mem_singleton.mp (Finset.mem_product.mp hf).1
  disjoint_int_bdry := Finset.disjoint_empty_right _
  biUnion_faces := by ext f; simp
  flip_mem _ _ := Finset.mem_univ _
  flip_involutive f _ := flip2x2_involutive f
  flip_area _ _ := rfl
  flip_lf _ _ := rfl
  flip_normal f _ := flip2x2_outwardNormal f

/-- Definitional characterization of the data fields of `periodicFVGlobalMesh2x2`. -/
theorem periodicFVGlobalMesh2x2_def (lf₀ : ℝ) :
    (periodicFVGlobalMesh2x2 lf₀).cells = Finset.univ ∧
      (periodicFVGlobalMesh2x2 lf₀).intFaces = Finset.univ ∧
      (periodicFVGlobalMesh2x2 lf₀).bdryFaces = ∅ ∧
      (periodicFVGlobalMesh2x2 lf₀).flip = flip2x2 := ⟨rfl, rfl, rfl, rfl⟩

@[simp] theorem periodicFVGlobalMesh2x2_bdryFaces (lf₀ : ℝ) :
    (periodicFVGlobalMesh2x2 lf₀).bdryFaces = ∅ := rfl

/-- Cell and interior-face counts (`4` and `16`) of `periodicFVGlobalMesh2x2`. -/
theorem periodicFVGlobalMesh2x2_cards (lf₀ : ℝ) :
    (periodicFVGlobalMesh2x2 lf₀).cells.card = 4 ∧
      (periodicFVGlobalMesh2x2 lf₀).intFaces.card = 16 := by
  exact ⟨by rw [(periodicFVGlobalMesh2x2_def lf₀).1]; decide,
    by rw [(periodicFVGlobalMesh2x2_def lf₀).2.1]; decide⟩

/-- Concrete `2 × 2` (`4`-cell) open-boundary `FVGlobalMesh` on `[0, 2] × [0, 2]`, with `8`
interior half-faces and `8` physical-boundary half-faces. -/
def openFVGlobalMesh2x2 (lf₀ : ℝ) :
    FVGlobalMesh (Fin 2 × Fin 2) ((Fin 2 × Fin 2) × RectFace2D) where
  cells := Finset.univ
  vol _ := 1
  faces K := ({K} : Finset (Fin 2 × Fin 2)) ×ˢ Finset.univ
  owner := Prod.fst
  area _ := 1
  normal f := f.2.outwardNormal
  lf _ := lf₀
  intFaces := Finset.univ.filter fun f ↦ isOpenIntFace2x2 f = true
  bdryFaces := Finset.univ.filter fun f ↦ isOpenIntFace2x2 f = false
  flip := flip2x2
  vol_ne_zero _ _ := one_ne_zero
  closed_cell K _ := by exact closed_cell_unitSquare2x2 K
  faces_disjoint _ _ _ _ hne := Finset.disjoint_left.mpr fun _ hf₁ hf₂ ↦
    hne ((Finset.mem_singleton.mp (Finset.mem_product.mp hf₁).1).symm.trans
      (Finset.mem_singleton.mp (Finset.mem_product.mp hf₂).1))
  owner_faces _ _ _ hf := Finset.mem_singleton.mp (Finset.mem_product.mp hf).1
  disjoint_int_bdry := Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ by
    simp only [Finset.mem_filter] at hf₁ hf₂; rw [hf₁.2] at hf₂; exact Bool.noConfusion hf₂.2
  biUnion_faces := by
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_product, Finset.mem_singleton,
      and_true, true_and, exists_eq', Finset.mem_union, Finset.mem_filter, true_iff]
    cases isOpenIntFace2x2 f <;> simp
  flip_mem f hf := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    rwa [isOpenIntFace2x2_flip]
  flip_involutive f _ := flip2x2_involutive f
  flip_area _ _ := rfl
  flip_lf _ _ := rfl
  flip_normal f _ := flip2x2_outwardNormal f

/-- Definitional characterization of the data fields of `openFVGlobalMesh2x2`. -/
theorem openFVGlobalMesh2x2_def (lf₀ : ℝ) :
    (openFVGlobalMesh2x2 lf₀).cells = Finset.univ ∧
      (openFVGlobalMesh2x2 lf₀).intFaces =
        Finset.univ.filter (fun f ↦ isOpenIntFace2x2 f = true) ∧
      (openFVGlobalMesh2x2 lf₀).bdryFaces =
        Finset.univ.filter (fun f ↦ isOpenIntFace2x2 f = false) ∧
      (openFVGlobalMesh2x2 lf₀).flip = flip2x2 := ⟨rfl, rfl, rfl, rfl⟩

/-- Cell, interior-face, and boundary-face counts (`4`, `8`, `8`) and nonemptiness for
`openFVGlobalMesh2x2`. -/
theorem openFVGlobalMesh2x2_cards (lf₀ : ℝ) :
    (openFVGlobalMesh2x2 lf₀).cells.card = 4 ∧
      (openFVGlobalMesh2x2 lf₀).intFaces.card = 8 ∧
      (openFVGlobalMesh2x2 lf₀).bdryFaces.card = 8 ∧
      (openFVGlobalMesh2x2 lf₀).intFaces.Nonempty ∧
      (openFVGlobalMesh2x2 lf₀).bdryFaces.Nonempty := by
  have hc : (openFVGlobalMesh2x2 lf₀).cells.card = 4 := by
    rw [(openFVGlobalMesh2x2_def lf₀).1]; decide
  have hi : (openFVGlobalMesh2x2 lf₀).intFaces.card = 8 := by
    rw [(openFVGlobalMesh2x2_def lf₀).2.1]; decide
  have hb : (openFVGlobalMesh2x2 lf₀).bdryFaces.card = 8 := by
    rw [(openFVGlobalMesh2x2_def lf₀).2.2.1]; decide
  exact ⟨hc, hi, hb, Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega)⟩

end ConcreteMeshes2x2

/-! ### 3. Multi-Cell and Multi-Element Joint Non-Vacuity Instantiations -/

section GlobalMeshNonVacuity

private noncomputable def meshDemoGasEOS : StiffenedGasEOS :=
  { ρ₀ := 1, T₀ := 1, c_v := 1, γ := 7 / 5, p_inf := 0, c_s := 1, c_h := 1, τ₁ := 1, τ₂ := 1 }

private noncomputable def meshStateL : ReducedGPRState :=
  { Y := { m := 0, totalEnergy := 1 }, A := 1, J := 0 }

private noncomputable def meshStateR : ReducedGPRState :=
  { Y := { m := ![2, 0, 0], totalEnergy := 10 }, A := Matrix.diagonal ![2, 1, 1], J := 0 }

private theorem meshState_admissible_and_distinct :
    let C := stiffenedGasGPRClosure meshDemoGasEOS
    IsIsochoricSource C.sourceA ∧
    C.IsAdmissible meshStateL ∧
    C.IsAdmissible meshStateR ∧
    recoveredDensity C.ρ₀ meshStateL = 1 ∧
    recoveredDensity C.ρ₀ meshStateR = 2 ∧
    shearInvariant meshStateR.A = 6 ∧
    meshStateL ≠ meshStateR := by
  intro C
  have hadmL : C.IsAdmissible meshStateL := by
    have heq := (isAdmissible_stiffenedGas_equilibrium meshDemoGasEOS zero_lt_one zero_lt_one
      zero_lt_one).1
    convert heq using 1; dsimp [meshStateL, meshDemoGasEOS]; congr 2; norm_num
  have hdetR : meshStateR.A.det = 2 := by
    change (Matrix.diagonal (![2, 1, 1] : Vec3)).det = 2
    rw [Matrix.det_diagonal, Fin.prod_univ_three]; norm_num
  have hρL : recoveredDensity C.ρ₀ meshStateL = 1 := by
    dsimp [C, meshDemoGasEOS, meshStateL]; rw [Matrix.det_one, one_mul]
  have hρR : recoveredDensity C.ρ₀ meshStateR = 2 := by
    dsimp [C, meshDemoGasEOS]; rw [hdetR, one_mul]
  have hvR : recoveredVelocity 1 meshStateR = ![1, 0, 0] := by
    rw [recoveredVelocity_def, recoveredDensity_def, hdetR]
    ext r; fin_cases r <;> norm_num [meshStateR]
  have hpsiR : shearInvariant meshStateR.A = 6 := by
    rw [shearInvariant_def, distortionDev_def, distortionMetric_def, frobeniusNormSq_def,
      frobeniusInner_def]
    simp [meshStateR, Elasticity.deviatoric_apply, Matrix.trace, Fin.sum_univ_three]
    norm_num
  have hnhR : nonHydroSpecificEnergy ![1, 0, 0] 1 1 meshStateR.A meshStateR.J = 2 := by
    rw [nonHydroSpecificEnergy_def, hpsiR]
    simp [meshStateR, dotProduct, Fin.sum_univ_three]; norm_num
  have hTR : C.temperature meshStateR = 3 := by
    dsimp [C, meshDemoGasEOS]
    rw [hdetR, hvR, hnhR]
    dsimp [meshStateR]; norm_num
  have hadmR : C.IsAdmissible meshStateR := by
    rw [GPRClosure.isAdmissible_iff]
    exact ⟨zero_lt_one, by linarith [hdetR], by linarith [hTR]⟩
  have hne : meshStateL ≠ meshStateR := fun h ↦ by
    have hd := congrArg (recoveredDensity C.ρ₀) h
    rw [hρL, hρR] at hd; norm_num at hd
  exact ⟨isIsochoricSource_stiffenedGasGPRClosure meshDemoGasEOS, hadmL, hadmR, hρL, hρR, hpsiR,
    hne⟩

private theorem linear_traj_hasDerivAt_state (U₀ R : ReducedGPRState) :
    HasDerivAt (fun τ : ℝ ↦ (U₀ + τ • R).Y.m) R.Y.m 0 ∧
    HasDerivAt (fun τ : ℝ ↦ (U₀ + τ • R).Y.totalEnergy) R.Y.totalEnergy 0 ∧
    (∀ r s : Fin 3, HasDerivAt (fun τ : ℝ ↦ (U₀ + τ • R).A r s) (R.A r s) 0) := by
  refine ⟨?_, ?_, fun r s ↦ ?_⟩
  · simpa [ReducedGPRState.add_Y, ReducedGPRState.smul_Y, ConsBlock.add_m, ConsBlock.smul_m] using
      (((hasDerivAt_id (0 : ℝ)).smul_const R.Y.m).const_add U₀.Y.m).congr_deriv (one_smul ℝ R.Y.m)
  · simpa [ReducedGPRState.add_Y, ReducedGPRState.smul_Y, ConsBlock.add_totalEnergy,
      ConsBlock.smul_totalEnergy] using
      (((hasDerivAt_id (0 : ℝ)).mul_const R.Y.totalEnergy).const_add U₀.Y.totalEnergy).congr_deriv
        (one_mul R.Y.totalEnergy)
  · simpa [ReducedGPRState.add_A, ReducedGPRState.smul_A] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (R.A r s)).const_add (U₀.A r s)).congr_deriv
        (one_mul (R.A r s))

private theorem global_mesh_2x2_all_clauses_nonvacuity :
    (∃ (C : GPRClosure) (U_per U_open : ℝ → (Fin 2 × Fin 2) → ReducedGPRState)
        (uBdry : ((Fin 2 × Fin 2) × RectFace2D) → ReducedGPRState),
      IsIsochoricSource C.sourceA ∧
      (∀ K : Fin 2 × Fin 2, C.IsAdmissible (U_per 0 K) ∧ U_open 0 K = U_per 0 K) ∧
      recoveredDensity C.ρ₀ (U_per 0 (0, 0)) = 1 ∧
      recoveredDensity C.ρ₀ (U_per 0 (1, 0)) = 2 ∧
      U_per 0 (0, 0) ≠ U_per 0 (1, 0) ∧
      deriv (fun τ ↦ fvGlobalMass C.ρ₀ (periodicFVGlobalMesh2x2 2) (U_per τ)) 0 = 0 ∧
      deriv (fun τ ↦ fvGlobalMass C.ρ₀ (openFVGlobalMesh2x2 2) (U_open τ)) 0 +
        fvBoundaryMassFlux C.ρ₀ (openFVGlobalMesh2x2 2) (U_open 0) uBdry = 0) ∧
    (∃ (C : GPRClosure)
        (tr_hp tr_ho tr_lp tr_lo : ℝ → (Fin 2 × Fin 2) → ElementFaceTraces 2)
        (U_hp U_ho U_lp U_lo : ℝ → (Fin 2 × Fin 2) → NodalField 2),
      IsIsochoricSource C.sourceA ∧
      (∀ K : Fin 2 × Fin 2, ∀ i j : Fin 3, C.IsAdmissible (U_hp 0 K i j)) ∧
      U_hp 0 (0, 0) 0 0 ≠ U_hp 0 (1, 0) 0 0 ∧
      U_hp 0 (0, 0) 0 0 ≠ U_hp 0 (0, 0) 2 0 ∧
      IsConformingDGTrace periodicCartesianDGMesh2x2 2 (tr_hp 0) (U_hp 0) ∧
      IsConformingDGTrace openCartesianDGMesh2x2 2 (tr_ho 0) (U_ho 0) ∧
      IsConformingDGTrace periodicCartesianDGMesh2x2 2 (tr_lp 0) (U_lp 0) ∧
      IsConformingDGTrace openCartesianDGMesh2x2 2 (tr_lo 0) (U_lo 0) ∧
      deriv (fun τ ↦ dgGlobalMass C.ρ₀ periodicCartesianDGMesh2x2 2 (U_hp τ)) 0 = 0 ∧
      deriv (fun τ ↦ dgGlobalMass C.ρ₀ openCartesianDGMesh2x2 2 (U_ho τ)) 0 +
        dgBoundaryMassFlux C.ρ₀ openCartesianDGMesh2x2 2 (tr_ho 0) (U_ho 0) = 0 ∧
      deriv (fun τ ↦ dgGlobalMass C.ρ₀ periodicCartesianDGMesh2x2 2 (U_lp τ)) 0 = 0 ∧
      deriv (fun τ ↦ dgGlobalMass C.ρ₀ openCartesianDGMesh2x2 2 (U_lo τ)) 0 +
        dgBoundaryMassFlux C.ρ₀ openCartesianDGMesh2x2 2 (tr_lo 0) (U_lo 0) = 0) := by
  rcases meshState_admissible_and_distinct with ⟨hiso, hadmL, hadmR, hρL, hρR, _, hne⟩
  rcases thm_global_semidiscrete_mass hiso with ⟨hfv_mass, hdg_high_mass, hdg_low_mass⟩
  let C := stiffenedGasGPRClosure meshDemoGasEOS
  constructor
  · let U₀ : (Fin 2 × Fin 2) → ReducedGPRState := fun K ↦
      if K.1 = 0 then meshStateL else meshStateR
    let uBdry : ((Fin 2 × Fin 2) × RectFace2D) → ReducedGPRState := fun _ ↦ meshStateL
    let M_per := periodicFVGlobalMesh2x2 2
    let M_open := openFVGlobalMesh2x2 2
    let R_per : (Fin 2 × Fin 2) → ReducedGPRState := fun K ↦
      gcfvCellRHS (M_per.faces K) (M_per.vol K) M_per.area M_per.normal M_per.lf
        (M_per.extState U₀ uBdry) C (U₀ K)
    let R_open : (Fin 2 × Fin 2) → ReducedGPRState := fun K ↦
      gcfvCellRHS (M_open.faces K) (M_open.vol K) M_open.area M_open.normal M_open.lf
        (M_open.extState U₀ uBdry) C (U₀ K)
    let U_per : ℝ → (Fin 2 × Fin 2) → ReducedGPRState := fun τ K ↦ U₀ K + τ • R_per K
    let U_open : ℝ → (Fin 2 × Fin 2) → ReducedGPRState := fun τ K ↦ U₀ K + τ • R_open K
    have hU_per0 : U_per 0 = U₀ := by ext K <;> simp [U_per]
    have hU_open0 : U_open 0 = U₀ := by ext K <;> simp [U_open]
    have hadm0 : ∀ K : Fin 2 × Fin 2, C.IsAdmissible (U₀ K) := fun K ↦ by
      dsimp [U₀]; split_ifs <;> assumption
    have hper_bal := hfv_mass M_per U_per (fun _ ↦ uBdry) (t := 0)
      (fun K _ ↦ by rw [hU_per0]; exact hadm0 K)
      (fun K _ r s ↦ (linear_traj_hasDerivAt_state (U₀ K) (R_per K)).2.2 r s |>.differentiableAt)
      (fun K _ ↦ by
        rw [hU_per0]
        rcases linear_traj_hasDerivAt_state (U₀ K) (R_per K) with ⟨hm, hE, hA⟩
        exact ⟨hm.deriv, hE.deriv, fun r s ↦ (hA r s).deriv⟩)
    have hopen_bal := hfv_mass M_open U_open (fun _ ↦ uBdry) (t := 0)
      (fun K _ ↦ by rw [hU_open0]; exact hadm0 K)
      (fun K _ r s ↦ (linear_traj_hasDerivAt_state (U₀ K) (R_open K)).2.2 r s |>.differentiableAt)
      (fun K _ ↦ by
        rw [hU_open0]
        rcases linear_traj_hasDerivAt_state (U₀ K) (R_open K) with ⟨hm, hE, hA⟩
        exact ⟨hm.deriv, hE.deriv, fun r s ↦ (hA r s).deriv⟩)
    refine ⟨C, U_per, U_open, uBdry, hiso, fun K ↦ ?_, ?_, ?_, ?_,
      hper_bal.2 (periodicFVGlobalMesh2x2_bdryFaces 2), hopen_bal.1⟩
    · rw [hU_per0, hU_open0]; exact ⟨hadm0 K, rfl⟩
    · rw [hU_per0]; dsimp [U₀]; exact hρL
    · rw [hU_per0]; dsimp [U₀]; exact hρR
    · rw [hU_per0]; dsimp [U₀]; exact hne
  · let U₀ : (Fin 2 × Fin 2) → NodalField 2 := fun K i _ ↦
      if K.1 = 0 ∧ i = 0 then meshStateL else meshStateR
    let uBdry : (Fin 2 × Fin 2) × RectFace2D → Fin 3 → ReducedGPRState := fun _ _ ↦ meshStateL
    let lfX : (Fin 2 × Fin 2) → SubLFX 2 := fun _ _ _ ↦ 2
    let lfY : (Fin 2 × Fin 2) → SubLFY 2 := fun _ _ _ ↦ 2
    let M_per := periodicCartesianDGMesh2x2
    let M_open := openCartesianDGMesh2x2
    let tr0_per := conformingMeshTraces M_per 2 2 U₀ uBdry
    let tr0_open := conformingMeshTraces M_open 2 2 U₀ uBdry
    let U_hp : ℝ → (Fin 2 × Fin 2) → NodalField 2 := fun τ K i j ↦
      U₀ K i j + τ • gcdgRHS C (M_per.elem K) 2 (tr0_per K) (U₀ K) i j
    let U_ho : ℝ → (Fin 2 × Fin 2) → NodalField 2 := fun τ K i j ↦
      U₀ K i j + τ • gcdgRHS C (M_open.elem K) 2 (tr0_open K) (U₀ K) i j
    let U_lp : ℝ → (Fin 2 × Fin 2) → NodalField 2 := fun τ K i j ↦
      U₀ K i j + τ • gcfvLowSubcellRHS C (M_per.elem K) 2 (tr0_per K) (lfX K) (lfY K) (U₀ K) i j
    let U_lo : ℝ → (Fin 2 × Fin 2) → NodalField 2 := fun τ K i j ↦
      U₀ K i j + τ • gcfvLowSubcellRHS C (M_open.elem K) 2 (tr0_open K) (lfX K) (lfY K) (U₀ K) i j
    let tr_hp : ℝ → (Fin 2 × Fin 2) → ElementFaceTraces 2 :=
      fun τ ↦ conformingMeshTraces M_per 2 2 (U_hp τ) uBdry
    let tr_ho : ℝ → (Fin 2 × Fin 2) → ElementFaceTraces 2 :=
      fun τ ↦ conformingMeshTraces M_open 2 2 (U_ho τ) uBdry
    let tr_lp : ℝ → (Fin 2 × Fin 2) → ElementFaceTraces 2 :=
      fun τ ↦ conformingMeshTraces M_per 2 2 (U_lp τ) uBdry
    let tr_lo : ℝ → (Fin 2 × Fin 2) → ElementFaceTraces 2 :=
      fun τ ↦ conformingMeshTraces M_open 2 2 (U_lo τ) uBdry
    have hU_hp0 : U_hp 0 = U₀ := by ext K i j <;> simp [U_hp]
    have hU_ho0 : U_ho 0 = U₀ := by ext K i j <;> simp [U_ho]
    have hU_lp0 : U_lp 0 = U₀ := by ext K i j <;> simp [U_lp]
    have hU_lo0 : U_lo 0 = U₀ := by ext K i j <;> simp [U_lo]
    have hadm0 : ∀ K : Fin 2 × Fin 2, ∀ i j : Fin 3, C.IsAdmissible (U₀ K i j) := fun K i j ↦ by
      dsimp [U₀]; split_ifs <;> assumption
    have hdet0 : ∀ K : Fin 2 × Fin 2, ∀ i j : Fin 3, (U₀ K i j).A.det ≠ 0 :=
      fun K i j ↦ (hadm0 K i j).2.1.ne'
    have hN2 : (1 : ℕ) ≤ 2 := by decide
    have hbal_hp := hdg_high_mass M_per hN2 tr_hp U_hp (t := 0)
      (isConformingDGTrace_conformingMeshTraces M_per 2 2 (U_hp 0) uBdry)
      (fun K _ i j ↦ by rw [hU_hp0]; exact hdet0 K i j)
      (fun K _ i j r s ↦ by
        dsimp [tr_hp]; rw [hU_hp0]
        exact (linear_traj_hasDerivAt_state (U₀ K i j) _).2.2 r s)
    have hbal_ho := hdg_high_mass M_open hN2 tr_ho U_ho (t := 0)
      (isConformingDGTrace_conformingMeshTraces M_open 2 2 (U_ho 0) uBdry)
      (fun K _ i j ↦ by rw [hU_ho0]; exact hdet0 K i j)
      (fun K _ i j r s ↦ by
        dsimp [tr_ho]; rw [hU_ho0]
        exact (linear_traj_hasDerivAt_state (U₀ K i j) _).2.2 r s)
    have hbal_lp := hdg_low_mass M_per hN2 tr_lp
      (fun _ ↦ lfX) (fun _ ↦ lfY) U_lp (t := 0)
      (isConformingDGTrace_conformingMeshTraces M_per 2 2 (U_lp 0) uBdry)
      (fun K _ i j ↦ by rw [hU_lp0]; exact hdet0 K i j)
      (fun K _ i j r s ↦ by
        dsimp [tr_lp]; rw [hU_lp0]
        exact (linear_traj_hasDerivAt_state (U₀ K i j) _).2.2 r s)
    have hbal_lo := hdg_low_mass M_open hN2 tr_lo
      (fun _ ↦ lfX) (fun _ ↦ lfY) U_lo (t := 0)
      (isConformingDGTrace_conformingMeshTraces M_open 2 2 (U_lo 0) uBdry)
      (fun K _ i j ↦ by rw [hU_lo0]; exact hdet0 K i j)
      (fun K _ i j r s ↦ by
        dsimp [tr_lo]; rw [hU_lo0]
        exact (linear_traj_hasDerivAt_state (U₀ K i j) _).2.2 r s)
    refine ⟨C, tr_hp, tr_ho, tr_lp, tr_lo, U_hp, U_ho, U_lp, U_lo, hiso,
      fun K i j ↦ by rw [hU_hp0]; exact hadm0 K i j,
      by rw [hU_hp0]; dsimp [U₀]; exact hne,
      by rw [hU_hp0]; dsimp [U₀]; exact hne,
      isConformingDGTrace_conformingMeshTraces M_per 2 2 (U_hp 0) uBdry,
      isConformingDGTrace_conformingMeshTraces M_open 2 2 (U_ho 0) uBdry,
      isConformingDGTrace_conformingMeshTraces M_per 2 2 (U_lp 0) uBdry,
      isConformingDGTrace_conformingMeshTraces M_open 2 2 (U_lo 0) uBdry,
      hbal_hp.2 periodicCartesianDGMesh2x2_bdryFaces,
      hbal_ho.1,
      hbal_lp.2 periodicCartesianDGMesh2x2_bdryFaces,
      hbal_lo.1⟩

/-- **Multi-cell joint non-vacuity of the first-order `GC-FV` global mass balance**: instantiates
clause 1 of `thm_global_semidiscrete_mass` on both `periodicFVGlobalMesh2x2` (`4` cells, `16`
interior half-faces, `bdryFaces = ∅`) and `openFVGlobalMesh2x2` (`4` cells, `8` interior and `8`
boundary half-faces) with distinct, non-hydrostatic admissible states (`ρ_L = 1 ≠ 2 = ρ_R`,
`U₀(0, 0) ≠ U₀(1, 0)`). -/
theorem fv_global_mesh_2x2_joint_nonvacuity :
    ∃ (C : GPRClosure) (U_per U_open : ℝ → (Fin 2 × Fin 2) → ReducedGPRState)
      (uBdry : ((Fin 2 × Fin 2) × RectFace2D) → ReducedGPRState),
      IsIsochoricSource C.sourceA ∧
      (∀ K : Fin 2 × Fin 2, C.IsAdmissible (U_per 0 K) ∧ U_open 0 K = U_per 0 K) ∧
      recoveredDensity C.ρ₀ (U_per 0 (0, 0)) = 1 ∧
      recoveredDensity C.ρ₀ (U_per 0 (1, 0)) = 2 ∧
      U_per 0 (0, 0) ≠ U_per 0 (1, 0) ∧
      deriv (fun τ ↦ fvGlobalMass C.ρ₀ (periodicFVGlobalMesh2x2 2) (U_per τ)) 0 = 0 ∧
      deriv (fun τ ↦ fvGlobalMass C.ρ₀ (openFVGlobalMesh2x2 2) (U_open τ)) 0 +
        fvBoundaryMassFlux C.ρ₀ (openFVGlobalMesh2x2 2) (U_open 0) uBdry = 0 :=
  global_mesh_2x2_all_clauses_nonvacuity.1

/-- **Multi-element joint non-vacuity of high-order `GC-DG` and low-order subcell `GC-FV` global
mass balance**: instantiates both clause 2 (`gcdgRHS`) and clause 3 (`gcfvLowSubcellRHS`) of
`thm_global_semidiscrete_mass` at degree `N = 2` on both `periodicCartesianDGMesh2x2` and
`openCartesianDGMesh2x2` with conforming trace coupling and non-constant admissible nodal fields. -/
theorem dg_global_mesh_2x2_joint_nonvacuity :
    ∃ (C : GPRClosure)
      (tr_hp tr_ho tr_lp tr_lo : ℝ → (Fin 2 × Fin 2) → ElementFaceTraces 2)
      (U_hp U_ho U_lp U_lo : ℝ → (Fin 2 × Fin 2) → NodalField 2),
      IsIsochoricSource C.sourceA ∧
      (∀ K : Fin 2 × Fin 2, ∀ i j : Fin 3, C.IsAdmissible (U_hp 0 K i j)) ∧
      U_hp 0 (0, 0) 0 0 ≠ U_hp 0 (1, 0) 0 0 ∧
      U_hp 0 (0, 0) 0 0 ≠ U_hp 0 (0, 0) 2 0 ∧
      IsConformingDGTrace periodicCartesianDGMesh2x2 2 (tr_hp 0) (U_hp 0) ∧
      IsConformingDGTrace openCartesianDGMesh2x2 2 (tr_ho 0) (U_ho 0) ∧
      IsConformingDGTrace periodicCartesianDGMesh2x2 2 (tr_lp 0) (U_lp 0) ∧
      IsConformingDGTrace openCartesianDGMesh2x2 2 (tr_lo 0) (U_lo 0) ∧
      deriv (fun τ ↦ dgGlobalMass C.ρ₀ periodicCartesianDGMesh2x2 2 (U_hp τ)) 0 = 0 ∧
      deriv (fun τ ↦ dgGlobalMass C.ρ₀ openCartesianDGMesh2x2 2 (U_ho τ)) 0 +
        dgBoundaryMassFlux C.ρ₀ openCartesianDGMesh2x2 2 (tr_ho 0) (U_ho 0) = 0 ∧
      deriv (fun τ ↦ dgGlobalMass C.ρ₀ periodicCartesianDGMesh2x2 2 (U_lp τ)) 0 = 0 ∧
      deriv (fun τ ↦ dgGlobalMass C.ρ₀ openCartesianDGMesh2x2 2 (U_lo τ)) 0 +
        dgBoundaryMassFlux C.ρ₀ openCartesianDGMesh2x2 2 (tr_lo 0) (U_lo 0) = 0 :=
  global_mesh_2x2_all_clauses_nonvacuity.2

end GlobalMeshNonVacuity

end Papers.arxiv_2610_34755
