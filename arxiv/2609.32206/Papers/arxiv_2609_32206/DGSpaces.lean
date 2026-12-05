module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dauda Gambo, James A. Rossmanith,
   "Positivity-preserving semi-Lagrangian discontinuous Galerkin methods for multi-species
   Vlasov-Ampère models of plasma", arXiv:2609.32206 (v1), https://arxiv.org/abs/2609.32206.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.ModalBasis
public import PaperLib.NumericalAnalysis.FiniteElement.BrokenPolynomial

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-!
# Discontinuous Galerkin Spaces, Orthonormal Legendre Bases, and Moment Projections

Formalizes the discontinuous Galerkin (DG) phase-space and spatial discretizations, orthonormal
1D and 2D Legendre polynomial bases, and velocity-moment projections for the multi-species 1D1V
Vlasov–Ampère solver of Gambo and Rossmanith (`arXiv:2609.32206v1`).

## Main declarations

* **Species-dependent 2D Cartesian mesh and broken DG space**:
  `PhaseMesh1D1V`, `PhaseMesh1D1V.dx`, `PhaseMesh1D1V.dv`, `PhaseMesh1D1V.xCenter`,
  `PhaseMesh1D1V.vCenter`, `PhaseMesh1D1V.xCellInterval`, `PhaseMesh1D1V.vCellInterval`,
  `PhaseMesh1D1V.cellRect`, `PhaseMesh1D1V.refToCell`, `PhaseMesh1D1V.cellToRef`,
  `brokenDGSpace`, `dgOrder`, `dgBasisCard`, `dgBasisCard_eq_finrank`.
* **1D and 2D orthonormal Legendre bases**:
  `phi1D`, `phi1D_zero`, `phi1D_one`, `phi1D_two`, `phi1D_three`, `phi1D_orthonormal`,
  `MultiIdx2D`, `card_multiIdx2D`, `basisIdx3Equiv`, `phi2D`, `phi2D_orthonormal`,
  `phi2D_basisIdx3Equiv_0` through `phi2D_basisIdx3Equiv_9`, `phi1DPoly`, `phi2DMvPoly`,
  `span_phi2DMvPoly_eq_restrictTotalDegree`.
* **DG ansatz, moment projections, and witnesses**:
  `dgCellEval`, `dgFieldEval`, `dgMomentRho`, `dgMomentRhoU`, `dgMomentEnergy`,
  `momentSum0`, `momentSum1`, `momentSum2`, `dgMoments_deg3_eq`,
  `exists_brokenDGSpace_jump_witness`, `exists_dgMoments_deg3_witness`.

## Source correspondence

* `main.tex` (`arXiv:2609.32206v1`), Section 3.2:
  - Species-dependent phase-space mesh and broken space `\eqref{eqn:dg-fem-space}`:
    `PhaseMesh1D1V`, `brokenDGSpace`, `dgOrder`, `dgBasisCard`, `dgBasisCard_eq_finrank`.
  - Reference-element 1D and 2D orthonormal Legendre bases `\eqref{eqn:orthonormal}`–
    `\eqref{eqn:legendre_basis_1d}`: `phi1D`, `phi1D_orthonormal`, `MultiIdx2D`, `basisIdx3Equiv`,
    `phi2D`, `phi2D_orthonormal`, `phi2D_basisIdx3Equiv_0`–`9`, `phi1DPoly`, `phi2DMvPoly`,
    `span_phi2DMvPoly_eq_restrictTotalDegree`.
  - DG ansatz `\eqref{eqn:q_ansatz}`, `\eqref{eqn:Ef_ansatz}` and velocity-moment expansions
    `\eqref{eqn:dg-moments-expansion}`–`\eqref{eqn:dg-moments-expansion-integrals}` and their
    cubic (`M_deg = 3`) closed forms: `dgCellEval`, `dgFieldEval`, `dgMomentRho`, `dgMomentRhoU`,
    `dgMomentEnergy`, `momentSum0`–`2`, `dgMoments_deg3_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Polynomial
export PaperLib.Polynomial (legendre)
end Polynomial

open Finset MeasureTheory Polynomial
open scoped BigOperators

namespace Papers.arxiv_2609_32206

/-! ### 1. Species-Dependent 2D Cartesian Mesh and Broken DG Space -/

section PhaseMesh

/-- Species-dependent 1D1V Cartesian phase-space mesh with `S` plasma species sharing a spatial
domain `(xMin, xMax)` partitioned into `Nx` uniform cells and having species-dependent velocity
domains `(vMin s, vMax s)` each partitioned into `Nv` uniform cells. -/
structure PhaseMesh1D1V (S : ℕ) where
  /-- Left endpoint `x_{\min}` of the physical space domain. -/
  xMin : ℝ
  /-- Right endpoint `x_{\max}` of the physical space domain. -/
  xMax : ℝ
  /-- Species-dependent lower velocity endpoint `v^{(s)}_{\min}`. -/
  vMin : Fin S → ℝ
  /-- Species-dependent upper velocity endpoint `v^{(s)}_{\max}`. -/
  vMax : Fin S → ℝ
  /-- Number of spatial cells `N_x`. -/
  Nx : ℕ
  /-- Number of velocity cells `N_v`. -/
  Nv : ℕ
  hx : xMin < xMax
  hv : ∀ s : Fin S, vMin s < vMax s
  hNx : 0 < Nx
  hNv : 0 < Nv

namespace PhaseMesh1D1V

variable {S : ℕ} (M : PhaseMesh1D1V S)

/-- Uniform spatial cell width `Δx = (xMax - xMin) / Nx`. -/
noncomputable def dx : ℝ := (M.xMax - M.xMin) / M.Nx

/-- Definitional equation for `PhaseMesh1D1V.dx`. -/
theorem dx_def : M.dx = (M.xMax - M.xMin) / M.Nx := rfl

/-- Strict positivity of the spatial cell width `dx`. -/
theorem dx_pos : 0 < M.dx :=
  div_pos (sub_pos.mpr M.hx) (Nat.cast_pos.mpr M.hNx)

/-- Nonzeroness of the spatial cell width `dx`. -/
theorem dx_ne_zero : M.dx ≠ 0 := M.dx_pos.ne'

/-- Species-dependent uniform velocity cell width `Δv^{(s)} = (vMax s - vMin s) / Nv`. -/
noncomputable def dv (s : Fin S) : ℝ := (M.vMax s - M.vMin s) / M.Nv

/-- Definitional equation for `PhaseMesh1D1V.dv`. -/
theorem dv_def (s : Fin S) : M.dv s = (M.vMax s - M.vMin s) / M.Nv := rfl

/-- Strict positivity of the species velocity cell width `dv s`. -/
theorem dv_pos (s : Fin S) : 0 < M.dv s :=
  div_pos (sub_pos.mpr (M.hv s)) (Nat.cast_pos.mpr M.hNv)

/-- Nonzeroness of the species velocity cell width `dv s`. -/
theorem dv_ne_zero (s : Fin S) : M.dv s ≠ 0 := (M.dv_pos s).ne'

/-- Center coordinate `x_i = xMin + (i + 1/2) * dx` of the `i`-th spatial cell (0-based). -/
noncomputable def xCenter (i : Fin M.Nx) : ℝ := M.xMin + ((i : ℝ) + 1 / 2) * M.dx

/-- Definitional equation for `PhaseMesh1D1V.xCenter`. -/
theorem xCenter_def (i : Fin M.Nx) : M.xCenter i = M.xMin + ((i : ℝ) + 1 / 2) * M.dx := rfl

/-- Center coordinate `v_j^{(s)} = vMin s + (j + 1/2) * dv s` of the `j`-th velocity cell for
species `s` (0-based). -/
noncomputable def vCenter (s : Fin S) (j : Fin M.Nv) : ℝ :=
  M.vMin s + ((j : ℝ) + 1 / 2) * M.dv s

/-- Definitional equation for `PhaseMesh1D1V.vCenter`. -/
theorem vCenter_def (s : Fin S) (j : Fin M.Nv) :
    M.vCenter s j = M.vMin s + ((j : ℝ) + 1 / 2) * M.dv s := rfl

/-- Open 1D spatial cell interval `(x_i - dx / 2, x_i + dx / 2)`. -/
noncomputable def xCellInterval (i : Fin M.Nx) : Set ℝ :=
  Set.Ioo (M.xCenter i - M.dx / 2) (M.xCenter i + M.dx / 2)

/-- Definitional equation for `PhaseMesh1D1V.xCellInterval`. -/
theorem xCellInterval_def (i : Fin M.Nx) :
    M.xCellInterval i = Set.Ioo (M.xCenter i - M.dx / 2) (M.xCenter i + M.dx / 2) := rfl

/-- Membership characterization for `PhaseMesh1D1V.xCellInterval`. -/
@[simp, grind =]
theorem mem_xCellInterval_iff (i : Fin M.Nx) (x : ℝ) :
    x ∈ M.xCellInterval i ↔ M.xCenter i - M.dx / 2 < x ∧ x < M.xCenter i + M.dx / 2 :=
  Iff.rfl

/-- Open 1D velocity cell interval `(v_j^{(s)} - dv s / 2, v_j^{(s)} + dv s / 2)`. -/
noncomputable def vCellInterval (s : Fin S) (j : Fin M.Nv) : Set ℝ :=
  Set.Ioo (M.vCenter s j - M.dv s / 2) (M.vCenter s j + M.dv s / 2)

/-- Definitional equation for `PhaseMesh1D1V.vCellInterval`. -/
theorem vCellInterval_def (s : Fin S) (j : Fin M.Nv) :
    M.vCellInterval s j = Set.Ioo (M.vCenter s j - M.dv s / 2) (M.vCenter s j + M.dv s / 2) := rfl

/-- Membership characterization for `PhaseMesh1D1V.vCellInterval`. -/
@[simp, grind =]
theorem mem_vCellInterval_iff (s : Fin S) (j : Fin M.Nv) (v : ℝ) :
    v ∈ M.vCellInterval s j ↔ M.vCenter s j - M.dv s / 2 < v ∧ v < M.vCenter s j + M.dv s / 2 :=
  Iff.rfl

/-- Open 2D phase-space rectangle `T_{ij}^{(s)}` realized in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def cellRect (s : Fin S) (κ : Fin M.Nx × Fin M.Nv) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ M.xCellInterval κ.1 ∧ p 1 ∈ M.vCellInterval s κ.2}

/-- Definitional equation for `PhaseMesh1D1V.cellRect`. -/
theorem cellRect_def (s : Fin S) (κ : Fin M.Nx × Fin M.Nv) :
    M.cellRect s κ = {p | p 0 ∈ M.xCellInterval κ.1 ∧ p 1 ∈ M.vCellInterval s κ.2} := rfl

/-- Membership characterization for `PhaseMesh1D1V.cellRect`. -/
@[simp, grind =]
theorem mem_cellRect_iff (s : Fin S) (κ : Fin M.Nx × Fin M.Nv) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ M.cellRect s κ ↔ p 0 ∈ M.xCellInterval κ.1 ∧ p 1 ∈ M.vCellInterval s κ.2 :=
  Iff.rfl

/-- Each phase-space cell rectangle `M.cellRect s κ` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_cellRect (s : Fin S) (κ : Fin M.Nx × Fin M.Nv) : IsOpen (M.cellRect s κ) := by
  have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 :=
    (EuclideanSpace.proj 0).continuous
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 :=
    (EuclideanSpace.proj 1).continuous
  exact (isOpen_Ioo.preimage h0).inter (isOpen_Ioo.preimage h1)

/-- Each phase-space cell rectangle `M.cellRect s κ` is Borel measurable. -/
theorem measurableSet_cellRect (s : Fin S) (κ : Fin M.Nx × Fin M.Nv) :
    MeasurableSet (M.cellRect s κ) :=
  (M.isOpen_cellRect s κ).measurableSet

/-- Each phase-space cell rectangle `M.cellRect s κ` has nonempty interior. -/
theorem cellRect_nonempty_interior (s : Fin S) (κ : Fin M.Nx × Fin M.Nv) :
    (interior (M.cellRect s κ)).Nonempty := by
  rw [(M.isOpen_cellRect s κ).interior_eq]
  refine ⟨WithLp.toLp 2 ![M.xCenter κ.1, M.vCenter s κ.2], ?_⟩
  have hdx : 0 < M.dx / 2 := half_pos M.dx_pos
  have hdv : 0 < M.dv s / 2 := half_pos (M.dv_pos s)
  simp only [mem_cellRect_iff, mem_xCellInterval_iff, mem_vCellInterval_iff,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Distinct spatial cells are disjoint. -/
theorem pairwise_disjoint_xCellInterval : Pairwise (Function.onFun Disjoint M.xCellInterval) := by
  intro i₁ i₂ hne
  rw [Function.onFun, Set.disjoint_iff]
  rintro x ⟨hx₁, hx₂⟩
  rw [mem_xCellInterval_iff] at hx₁ hx₂
  have hdx : 0 < M.dx := M.dx_pos
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have hle : (i₁ : ℝ) + 1 ≤ (i₂ : ℝ) := by exact_mod_cast hlt
    have hdiff : M.xCenter i₁ + M.dx / 2 ≤ M.xCenter i₂ - M.dx / 2 := by
      simp only [xCenter_def]
      nlinarith
    linarith [hx₁.2, hx₂.1]
  · have hle : (i₂ : ℝ) + 1 ≤ (i₁ : ℝ) := by exact_mod_cast hlt
    have hdiff : M.xCenter i₂ + M.dx / 2 ≤ M.xCenter i₁ - M.dx / 2 := by
      simp only [xCenter_def]
      nlinarith
    linarith [hx₂.2, hx₁.1]

/-- Distinct velocity cells for species `s` are disjoint. -/
theorem pairwise_disjoint_vCellInterval (s : Fin S) :
    Pairwise (Function.onFun Disjoint (M.vCellInterval s)) := by
  intro j₁ j₂ hne
  rw [Function.onFun, Set.disjoint_iff]
  rintro v ⟨hv₁, hv₂⟩
  rw [mem_vCellInterval_iff] at hv₁ hv₂
  have hdv : 0 < M.dv s := M.dv_pos s
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have hle : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
    have hdiff : M.vCenter s j₁ + M.dv s / 2 ≤ M.vCenter s j₂ - M.dv s / 2 := by
      simp only [vCenter_def]
      nlinarith
    linarith [hv₁.2, hv₂.1]
  · have hle : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hlt
    have hdiff : M.vCenter s j₂ + M.dv s / 2 ≤ M.vCenter s j₁ - M.dv s / 2 := by
      simp only [vCenter_def]
      nlinarith
    linarith [hv₂.2, hv₁.1]

/-- Distinct phase-space cell rectangles for species `s` are pairwise disjoint. -/
theorem pairwise_disjoint_cellRect (s : Fin S) :
    Pairwise (Function.onFun Disjoint (M.cellRect s)) := by
  intro κ₁ κ₂ hne
  rw [Function.onFun, Set.disjoint_iff]
  rintro p ⟨hp₁, hp₂⟩
  rw [mem_cellRect_iff] at hp₁ hp₂
  by_cases hx : κ₁.1 = κ₂.1
  · have hy : κ₁.2 ≠ κ₂.2 := fun h ↦ hne (Prod.ext hx h)
    exact (M.pairwise_disjoint_vCellInterval s hy).le_bot ⟨hp₁.2, hp₂.2⟩
  · exact (M.pairwise_disjoint_xCellInterval hx).le_bot ⟨hp₁.1, hp₂.1⟩

/-- Distinct phase-space cell rectangles for species `s` are `AEDisjoint` for `volume`. -/
theorem pairwise_aedisjoint_cellRect (s : Fin S) :
    Pairwise (Function.onFun (AEDisjoint volume) (M.cellRect s)) :=
  fun _ _ hne ↦ (pairwise_disjoint_cellRect M s hne).aedisjoint

/-- Affine map from the reference square `(-1, 1)^2` to physical cell `(i, j)` of species `s`. -/
noncomputable def refToCell (s : Fin S) (i : Fin M.Nx) (j : Fin M.Nv) (ξ η : ℝ) : ℝ × ℝ :=
  (M.xCenter i + ξ * (M.dx / 2), M.vCenter s j + η * (M.dv s / 2))

/-- Definitional equation for `PhaseMesh1D1V.refToCell`. -/
@[simp, grind =]
theorem refToCell_apply (s : Fin S) (i : Fin M.Nx) (j : Fin M.Nv) (ξ η : ℝ) :
    M.refToCell s i j ξ η = (M.xCenter i + ξ * (M.dx / 2), M.vCenter s j + η * (M.dv s / 2)) :=
  rfl

/-- Inverse affine map from physical cell `(i, j)` of species `s` to the reference square. -/
noncomputable def cellToRef (s : Fin S) (i : Fin M.Nx) (j : Fin M.Nv) (x v : ℝ) : ℝ × ℝ :=
  ((x - M.xCenter i) / (M.dx / 2), (v - M.vCenter s j) / (M.dv s / 2))

/-- Definitional equation for `PhaseMesh1D1V.cellToRef`. -/
@[simp, grind =]
theorem cellToRef_apply (s : Fin S) (i : Fin M.Nx) (j : Fin M.Nv) (x v : ℝ) :
    M.cellToRef s i j x v = ((x - M.xCenter i) / (M.dx / 2), (v - M.vCenter s j) / (M.dv s / 2)) :=
  rfl

/-- `cellToRef` is a left inverse to `refToCell`. -/
theorem cellToRef_refToCell (s : Fin S) (i : Fin M.Nx) (j : Fin M.Nv) (ξ η : ℝ) :
    let p := M.refToCell s i j ξ η
    M.cellToRef s i j p.1 p.2 = (ξ, η) := by
  have hdx : M.dx / 2 ≠ 0 := (half_pos M.dx_pos).ne'
  have hdv : M.dv s / 2 ≠ 0 := (half_pos (M.dv_pos s)).ne'
  ext <;> simp [hdx, hdv]

/-- `refToCell` is a left inverse to `cellToRef`. -/
theorem refToCell_cellToRef (s : Fin S) (i : Fin M.Nx) (j : Fin M.Nv) (x v : ℝ) :
    let r := M.cellToRef s i j x v
    M.refToCell s i j r.1 r.2 = (x, v) := by
  have hdx : M.dx / 2 ≠ 0 := (half_pos M.dx_pos).ne'
  have hdv : M.dv s / 2 ≠ 0 := (half_pos (M.dv_pos s)).ne'
  ext <;> simp [div_mul_cancel₀ _ hdx, div_mul_cancel₀ _ hdv]

/-- `refToCell` maps `(-1, 1)^2` into `xCellInterval i ×ˢ vCellInterval s j`. -/
theorem refToCell_mem_iff (s : Fin S) (i : Fin M.Nx) (j : Fin M.Nv) (ξ η : ℝ) :
    (M.refToCell s i j ξ η).1 ∈ M.xCellInterval i ∧
        (M.refToCell s i j ξ η).2 ∈ M.vCellInterval s j ↔
      ξ ∈ Set.Ioo (-1 : ℝ) 1 ∧ η ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hdx : 0 < M.dx / 2 := half_pos M.dx_pos
  have hdv : 0 < M.dv s / 2 := half_pos (M.dv_pos s)
  simp only [refToCell_apply, mem_xCellInterval_iff, mem_vCellInterval_iff, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨hx1, hx2⟩, ⟨hv1, hv2⟩⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith
  · rintro ⟨⟨hξ1, hξ2⟩, ⟨hη1, hη2⟩⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

end PhaseMesh1D1V

/-- Broken degree-`≤ Mdeg` polynomial discontinuous Galerkin subspace on the species-`s` mesh
`M.cellRect s`, instantiated via `FiniteElement.brokenPolySubmodule` on `EuclideanSpace ℝ (Fin 2)`.
-/
noncomputable def brokenDGSpace {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) (Mdeg : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  FiniteElement.brokenPolySubmodule volume Mdeg (M.cellRect s)

/-- Definitional characterization of `brokenDGSpace`. -/
theorem brokenDGSpace_def {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) (Mdeg : ℕ) :
    brokenDGSpace M s Mdeg = FiniteElement.brokenPolySubmodule volume Mdeg (M.cellRect s) := rfl

/-- Membership characterization for `brokenDGSpace`. -/
@[simp, grind =]
theorem mem_brokenDGSpace_iff {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) (Mdeg : ℕ)
    (w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    w ∈ brokenDGSpace M s Mdeg ↔
      ∀ κ : Fin M.Nx × Fin M.Nv,
        ∃ q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) Mdeg,
          w =ᵐ[volume.restrict (M.cellRect s κ)] q :=
  Iff.rfl

/-- Formal order of accuracy `M_o = M_deg + 1` of the DG polynomial space of degree `Mdeg`. -/
def dgOrder (Mdeg : ℕ) : ℕ := Mdeg + 1

/-- Definitional equation for `dgOrder`. -/
@[simp, grind =]
theorem dgOrder_def (Mdeg : ℕ) : dgOrder Mdeg = Mdeg + 1 := rfl

/-- Number of 2D total-degree basis functions `M_basis = (Mdeg + 1) * (Mdeg + 2) / 2`. -/
def dgBasisCard (Mdeg : ℕ) : ℕ := (Mdeg + 1) * (Mdeg + 2) / 2

/-- Definitional equation for `dgBasisCard`. -/
@[simp, grind =]
theorem dgBasisCard_def (Mdeg : ℕ) : dgBasisCard Mdeg = (Mdeg + 1) * (Mdeg + 2) / 2 := rfl

/-- `dgBasisCard Mdeg` equals the dimension of `MvPolynomial.restrictTotalDegree (Fin 2) ℝ Mdeg`.
-/
theorem dgBasisCard_eq_finrank (Mdeg : ℕ) :
    dgBasisCard Mdeg = Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ Mdeg) :=
  (NumericalAnalysis.DiscontinuousGalerkin.finrank_restrictTotalDegree_fin2 Mdeg).symm

end PhaseMesh

/-! ### 2. 1D and 2D Orthonormal Legendre Bases on `[-1, 1]` and `[-1, 1]^2` -/

section LegendreBases

/-- 1D orthonormal Legendre basis function `φ_n^{1D}(ξ) = √(2n + 1) P_n(ξ)` on `[-1, 1]`
(0-based index `n : ℕ`), instantiated via `Polynomial.probLegendreFun (-1) 1 n`. -/
noncomputable def phi1D (n : ℕ) (ξ : ℝ) : ℝ :=
  Polynomial.probLegendreFun (-1) 1 n ξ

/-- Definitional equation for `phi1D`. -/
theorem phi1D_def (n : ℕ) (ξ : ℝ) : phi1D n ξ = Polynomial.probLegendreFun (-1) 1 n ξ := rfl

/-- Simplified evaluation formula `phi1D n ξ = √(2n + 1) * P_n(ξ)`. -/
theorem phi1D_eq_sqrt_mul_aeval (n : ℕ) (ξ : ℝ) :
    phi1D n ξ = Real.sqrt (2 * n + 1 : ℝ) * Polynomial.aeval ξ (Polynomial.legendre n) := by
  rw [phi1D_def, Polynomial.probLegendreFun_symm_eq 1 n ξ, div_one]

/-- Degree-0 1D orthonormal Legendre basis function `φ_0^{1D}(ξ) = 1`. -/
@[simp, grind =]
theorem phi1D_zero (ξ : ℝ) : phi1D 0 ξ = 1 := by
  rw [phi1D_def, Polynomial.probLegendreFun_zero]

/-- Degree-1 1D orthonormal Legendre basis function `φ_1^{1D}(ξ) = √3 * ξ`. -/
@[simp, grind =]
theorem phi1D_one (ξ : ℝ) : phi1D 1 ξ = Real.sqrt 3 * ξ := by
  rw [phi1D_eq_sqrt_mul_aeval, PaperLib.Polynomial.legendre_one, Polynomial.aeval_X]
  norm_num

/-- Degree-2 1D orthonormal Legendre basis function `φ_2^{1D}(ξ) = (√5 / 2) * (3 ξ^2 - 1)`. -/
@[simp, grind =]
theorem phi1D_two (ξ : ℝ) : phi1D 2 ξ = Real.sqrt 5 / 2 * (3 * ξ ^ 2 - 1) := by
  rw [phi1D_eq_sqrt_mul_aeval, PaperLib.Polynomial.legendre_two]
  simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_div₀,
    map_ofNat, map_one, Nat.cast_ofNat]
  norm_num; ring

/-- Degree-3 1D orthonormal Legendre basis function `φ_3^{1D}(ξ) = (√7 / 2) * (5 ξ^3 - 3 ξ)`. -/
@[simp, grind =]
theorem phi1D_three (ξ : ℝ) : phi1D 3 ξ = Real.sqrt 7 / 2 * (5 * ξ ^ 3 - 3 * ξ) := by
  rw [phi1D_eq_sqrt_mul_aeval, PaperLib.Polynomial.legendre_three]
  simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_div₀,
    map_ofNat, Nat.cast_ofNat]
  norm_num; ring

/-- Continuity of `phi1D n`. -/
theorem continuous_phi1D (n : ℕ) : Continuous (phi1D n) :=
  Polynomial.continuous_probLegendreFun (-1) 1 n

/-- Interval integrability of `phi1D m * phi1D k` on `[-1, 1]`. -/
theorem intervalIntegrable_phi1D_mul (m k : ℕ) :
    IntervalIntegrable (fun ξ ↦ phi1D m ξ * phi1D k ξ) volume (-1) 1 :=
  ((continuous_phi1D m).mul (continuous_phi1D k)).intervalIntegrable (-1) 1

/-- **1D $L^2([-1, 1])$ orthonormality** of `phi1D`:
`(1 / 2) * ∫ ξ in (-1)..1, phi1D m ξ * phi1D k ξ = if m = k then 1 else 0`. -/
theorem phi1D_orthonormal (m k : ℕ) :
    (1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, phi1D m ξ * phi1D k ξ = if m = k then 1 else 0 := by
  have h := Polynomial.integral_probLegendreFun_mul_uniformMeasure
    (by norm_num : (-1 : ℝ) < 1) m k
  rw [TauCeti.Probability.integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul] at h
  norm_num at h
  simpa only [phi1D_def] using h

/-- Bivariate polynomial multi-index set `{(p₁, p₂) ∈ ℕ² : p₁ + p₂ ≤ Mdeg}`. -/
def MultiIdx2D (Mdeg : ℕ) : Type := {p : ℕ × ℕ // p.1 + p.2 ≤ Mdeg}

instance (Mdeg : ℕ) : DecidableEq (MultiIdx2D Mdeg) :=
  inferInstanceAs (DecidableEq {p : ℕ × ℕ // p.1 + p.2 ≤ Mdeg})

instance (Mdeg : ℕ) : Nonempty (MultiIdx2D Mdeg) :=
  ⟨⟨(0, 0), Nat.zero_le Mdeg⟩⟩

instance (Mdeg : ℕ) : Fintype (MultiIdx2D Mdeg) :=
  Fintype.ofFinset (p := {p : ℕ × ℕ | p.1 + p.2 ≤ Mdeg})
    (Finset.filter (fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ Mdeg)
      (Finset.range (Mdeg + 1) ×ˢ Finset.range (Mdeg + 1)))
    (fun p ↦ by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Set.mem_ofPred_eq]; omega)

/-- Extensionality for `MultiIdx2D Mdeg`. -/
@[ext]
theorem MultiIdx2D.ext {Mdeg : ℕ} {p q : MultiIdx2D Mdeg} (h : p.1 = q.1) : p = q :=
  Subtype.ext h

private lemma sum_range_succ_eq_choose (Mdeg : ℕ) :
    ∑ a ∈ Finset.range (Mdeg + 1), (a + 1) = (Mdeg + 1) * (Mdeg + 2) / 2 := by
  induction Mdeg with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hmul : (k + 1) * (k + 2) + 2 * (k + 2) = (k + 2) * (k + 3) := by ring
    rw [← hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- Exact cardinality `Fintype.card (MultiIdx2D Mdeg) = dgBasisCard Mdeg`. -/
theorem card_multiIdx2D (Mdeg : ℕ) : Fintype.card (MultiIdx2D Mdeg) = dgBasisCard Mdeg := by
  let e : MultiIdx2D Mdeg ≃ Σ d : Fin (Mdeg + 1), Fin (d.1 + 1) :=
    { toFun := fun p ↦
        ⟨⟨p.1.1 + p.1.2, Nat.lt_succ_of_le p.2⟩,
          ⟨p.1.2, Nat.lt_succ_of_le (Nat.le_add_left _ _)⟩⟩
      invFun := fun dj ↦ ⟨(dj.1.1 - dj.2.1, dj.2.1), by
        have h1 : dj.2.1 ≤ dj.1.1 := Nat.lt_succ_iff.mp dj.2.2
        have h2 : dj.1.1 ≤ Mdeg := Nat.lt_succ_iff.mp dj.1.2
        omega⟩
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun ⟨⟨d, hd⟩, ⟨j, hj⟩⟩ ↦ by
        have hj' : j ≤ d := Nat.lt_succ_iff.mp hj
        have h1 : d - j + j = d := Nat.sub_add_cancel hj'
        exact Sigma.ext (Fin.ext h1) ((Fin.heq_ext_iff (by simp [h1])).mpr rfl) }
  rw [Fintype.card_congr e, Fintype.card_sigma, dgBasisCard_def]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun a ↦ a + 1) (Mdeg + 1)]
  exact sum_range_succ_eq_choose Mdeg

/-- Explicit bijection `Fin 10 ≃ MultiIdx2D 3` ordering the 10 cubic basis polynomials in the
exact monomial-degree ordering: `(0,0), (1,0), (0,1), (2,0), (1,1), (0,2), (3,0), (2,1), (1,2),
(0,3)`. -/
def basisIdx3Equiv : Fin 10 ≃ MultiIdx2D 3 where
  toFun
    | 0 => ⟨(0, 0), by decide⟩
    | 1 => ⟨(1, 0), by decide⟩
    | 2 => ⟨(0, 1), by decide⟩
    | 3 => ⟨(2, 0), by decide⟩
    | 4 => ⟨(1, 1), by decide⟩
    | 5 => ⟨(0, 2), by decide⟩
    | 6 => ⟨(3, 0), by decide⟩
    | 7 => ⟨(2, 1), by decide⟩
    | 8 => ⟨(1, 2), by decide⟩
    | 9 => ⟨(0, 3), by decide⟩
  invFun p :=
    match p.1 with
    | (0, 0) => 0
    | (1, 0) => 1
    | (0, 1) => 2
    | (2, 0) => 3
    | (1, 1) => 4
    | (0, 2) => 5
    | (3, 0) => 6
    | (2, 1) => 7
    | (1, 2) => 8
    | (0, 3) => 9
    | _ => 0
  left_inv i := by fin_cases i <;> rfl
  right_inv := by
    rintro ⟨⟨a, b⟩, hab⟩
    have ha : a ≤ 3 := by omega
    have hb : b ≤ 3 := by omega
    interval_cases a <;> interval_cases b <;> first | exact absurd hab (by decide) | rfl

@[simp] theorem basisIdx3Equiv_0 : (basisIdx3Equiv 0).1 = (0, 0) := rfl
@[simp] theorem basisIdx3Equiv_1 : (basisIdx3Equiv 1).1 = (1, 0) := rfl
@[simp] theorem basisIdx3Equiv_2 : (basisIdx3Equiv 2).1 = (0, 1) := rfl
@[simp] theorem basisIdx3Equiv_3 : (basisIdx3Equiv 3).1 = (2, 0) := rfl
@[simp] theorem basisIdx3Equiv_4 : (basisIdx3Equiv 4).1 = (1, 1) := rfl
@[simp] theorem basisIdx3Equiv_5 : (basisIdx3Equiv 5).1 = (0, 2) := rfl
@[simp] theorem basisIdx3Equiv_6 : (basisIdx3Equiv 6).1 = (3, 0) := rfl
@[simp] theorem basisIdx3Equiv_7 : (basisIdx3Equiv 7).1 = (2, 1) := rfl
@[simp] theorem basisIdx3Equiv_8 : (basisIdx3Equiv 8).1 = (1, 2) := rfl
@[simp] theorem basisIdx3Equiv_9 : (basisIdx3Equiv 9).1 = (0, 3) := rfl

/-- 2D tensor-product orthonormal Legendre basis function `φ_{(p₁, p₂)}(ξ, η) = φ_{p₁}^{1D}(ξ)
* φ_{p₂}^{1D}(η)` on `[-1, 1]^2`. -/
noncomputable def phi2D (p : ℕ × ℕ) (ξ η : ℝ) : ℝ := phi1D p.1 ξ * phi1D p.2 η

/-- Definitional equation for `phi2D`. -/
@[simp, grind =]
theorem phi2D_def (p : ℕ × ℕ) (ξ η : ℝ) : phi2D p ξ η = phi1D p.1 ξ * phi1D p.2 η := rfl

/-- Continuity of `phi2D p` on `ℝ × ℝ`. -/
theorem continuous_phi2D (p : ℕ × ℕ) : Continuous (fun z : ℝ × ℝ ↦ phi2D p z.1 z.2) :=
  ((continuous_phi1D p.1).comp continuous_fst).mul ((continuous_phi1D p.2).comp continuous_snd)

/-- **2D $L^2([-1, 1]^2)$ orthonormality** of `phi2D`:
`(1 / 4) * ∫ η in (-1)..1, ∫ ξ in (-1)..1, phi2D p ξ η * phi2D q ξ η = if p = q then 1 else 0`.
-/
theorem phi2D_orthonormal (p q : ℕ × ℕ) :
    (1 / 4 : ℝ) * ∫ η in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1, phi2D p ξ η * phi2D q ξ η =
      if p = q then 1 else 0 := by
  have hinner : ∀ η : ℝ,
      (∫ ξ in (-1 : ℝ)..1, phi2D p ξ η * phi2D q ξ η) =
        (phi1D p.2 η * phi1D q.2 η) * ∫ ξ in (-1 : ℝ)..1, phi1D p.1 ξ * phi1D q.1 ξ := by
    intro η
    have hfun : (fun ξ : ℝ ↦ phi2D p ξ η * phi2D q ξ η) =
        fun ξ ↦ (phi1D p.2 η * phi1D q.2 η) * (phi1D p.1 ξ * phi1D q.1 ξ) := by
      ext ξ; simp only [phi2D_def]; ring
    rw [hfun, intervalIntegral.integral_const_mul]
  simp_rw [hinner, intervalIntegral.integral_mul_const]
  have hfact : (1 / 4 : ℝ) * ((∫ η in (-1 : ℝ)..1, phi1D p.2 η * phi1D q.2 η) *
        ∫ ξ in (-1 : ℝ)..1, phi1D p.1 ξ * phi1D q.1 ξ) =
      ((1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, phi1D p.1 ξ * phi1D q.1 ξ) *
        ((1 / 2 : ℝ) * ∫ η in (-1 : ℝ)..1, phi1D p.2 η * phi1D q.2 η) := by ring
  rw [hfact, phi1D_orthonormal p.1 q.1, phi1D_orthonormal p.2 q.2]
  by_cases hpq : p = q
  · subst hpq; simp
  · by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext h1 h)
      simp [hpq, h1, h2]
    · simp [hpq, h1]

private lemma sqrt_five_mul_sqrt_three : Real.sqrt 5 * Real.sqrt 3 = Real.sqrt 15 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num

private lemma sqrt_three_mul_sqrt_five : Real.sqrt 3 * Real.sqrt 5 = Real.sqrt 15 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num

private lemma sqrt_three_mul_sqrt_three : Real.sqrt 3 * Real.sqrt 3 = 3 :=
  Real.mul_self_sqrt (by norm_num)

/-- Explicit formula for cubic basis element 0: `φ_{(0,0)}(ξ, η) = 1`. -/
theorem phi2D_basisIdx3Equiv_0 (ξ η : ℝ) :
    phi2D (basisIdx3Equiv 0).1 ξ η = 1 := by
  simp

/-- Explicit formula for cubic basis element 1: `φ_{(1,0)}(ξ, η) = √3 ξ`. -/
theorem phi2D_basisIdx3Equiv_1 (ξ η : ℝ) :
    phi2D (basisIdx3Equiv 1).1 ξ η = Real.sqrt 3 * ξ := by
  simp

/-- Explicit formula for cubic basis element 2: `φ_{(0,1)}(ξ, η) = √3 η`. -/
theorem phi2D_basisIdx3Equiv_2 (ξ η : ℝ) :
    phi2D (basisIdx3Equiv 2).1 ξ η = Real.sqrt 3 * η := by
  simp

/-- Explicit formula for cubic basis element 3: `φ_{(2,0)}(ξ, η) = (√5 / 2)(3 ξ² - 1)`. -/
theorem phi2D_basisIdx3Equiv_3 (ξ η : ℝ) :
    phi2D (basisIdx3Equiv 3).1 ξ η = Real.sqrt 5 / 2 * (3 * ξ ^ 2 - 1) := by
  simp

/-- Explicit formula for cubic basis element 4: `φ_{(1,1)}(ξ, η) = 3 ξ η`. -/
theorem phi2D_basisIdx3Equiv_4 (ξ η : ℝ) :
    phi2D (basisIdx3Equiv 4).1 ξ η = 3 * ξ * η := by
  simp only [basisIdx3Equiv_4, phi2D_def, phi1D_one]
  calc Real.sqrt 3 * ξ * (Real.sqrt 3 * η)
      = (Real.sqrt 3 * Real.sqrt 3) * ξ * η := by ring
    _ = 3 * ξ * η := by rw [sqrt_three_mul_sqrt_three]

/-- Explicit formula for cubic basis element 5: `φ_{(0,2)}(ξ, η) = (√5 / 2)(3 η² - 1)`. -/
theorem phi2D_basisIdx3Equiv_5 (ξ η : ℝ) :
    phi2D (basisIdx3Equiv 5).1 ξ η = Real.sqrt 5 / 2 * (3 * η ^ 2 - 1) := by
  simp

/-- Explicit formula for cubic basis element 6: `φ_{(3,0)}(ξ, η) = (√7 / 2)(5 ξ³ - 3 ξ)`. -/
theorem phi2D_basisIdx3Equiv_6 (ξ η : ℝ) :
    phi2D (basisIdx3Equiv 6).1 ξ η = Real.sqrt 7 / 2 * (5 * ξ ^ 3 - 3 * ξ) := by
  simp

/-- Explicit formula for cubic basis element 7: `φ_{(2,1)}(ξ, η) = (√15 / 2) η (3 ξ² - 1)`. -/
theorem phi2D_basisIdx3Equiv_7 (ξ η : ℝ) :
    phi2D (basisIdx3Equiv 7).1 ξ η = Real.sqrt 15 / 2 * η * (3 * ξ ^ 2 - 1) := by
  simp only [basisIdx3Equiv_7, phi2D_def, phi1D_two, phi1D_one]
  calc Real.sqrt 5 / 2 * (3 * ξ ^ 2 - 1) * (Real.sqrt 3 * η)
      = (Real.sqrt 5 * Real.sqrt 3) / 2 * η * (3 * ξ ^ 2 - 1) := by ring
    _ = Real.sqrt 15 / 2 * η * (3 * ξ ^ 2 - 1) := by rw [sqrt_five_mul_sqrt_three]

/-- Explicit formula for cubic basis element 8: `φ_{(1,2)}(ξ, η) = (√15 / 2) ξ (3 η² - 1)`. -/
theorem phi2D_basisIdx3Equiv_8 (ξ η : ℝ) :
    phi2D (basisIdx3Equiv 8).1 ξ η = Real.sqrt 15 / 2 * ξ * (3 * η ^ 2 - 1) := by
  simp only [basisIdx3Equiv_8, phi2D_def, phi1D_one, phi1D_two]
  calc Real.sqrt 3 * ξ * (Real.sqrt 5 / 2 * (3 * η ^ 2 - 1))
      = (Real.sqrt 3 * Real.sqrt 5) / 2 * ξ * (3 * η ^ 2 - 1) := by ring
    _ = Real.sqrt 15 / 2 * ξ * (3 * η ^ 2 - 1) := by rw [sqrt_three_mul_sqrt_five]

/-- Explicit formula for cubic basis element 9: `φ_{(0,3)}(ξ, η) = (√7 / 2)(5 η³ - 3 η)`. -/
theorem phi2D_basisIdx3Equiv_9 (ξ η : ℝ) :
    phi2D (basisIdx3Equiv 9).1 ξ η = Real.sqrt 7 / 2 * (5 * η ^ 3 - 3 * η) := by
  simp

/-- Formal univariate polynomial lift `√(2n + 1) * P_n ∈ ℝ[X]` of `phi1D n`. -/
noncomputable def phi1DPoly (n : ℕ) : ℝ[X] :=
  Polynomial.C (Real.sqrt (2 * n + 1 : ℝ)) * (Polynomial.legendre n).map (algebraMap ℚ ℝ)

/-- Definitional equation for `phi1DPoly`. -/
theorem phi1DPoly_def (n : ℕ) :
    phi1DPoly n =
      Polynomial.C (Real.sqrt (2 * n + 1 : ℝ)) * (Polynomial.legendre n).map (algebraMap ℚ ℝ) :=
  rfl

/-- Evaluating `phi1DPoly n` at `ξ` recovers `phi1D n ξ`. -/
@[simp, grind =]
theorem eval_phi1DPoly (n : ℕ) (ξ : ℝ) : (phi1DPoly n).eval ξ = phi1D n ξ := by
  rw [phi1DPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
    ← Polynomial.aeval_def, phi1D_eq_sqrt_mul_aeval]

/-- The natural degree of `phi1DPoly n` is `n`. -/
@[simp]
theorem natDegree_phi1DPoly (n : ℕ) : (phi1DPoly n).natDegree = n := by
  have hc : Real.sqrt (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  rw [phi1DPoly_def, Polynomial.natDegree_C_mul hc, PaperLib.Polynomial.natDegree_map_legendre]

/-- Formal bivariate polynomial lift of `phi2D p` in `MvPolynomial (Fin 2) ℝ`. -/
noncomputable def phi2DMvPoly (p : ℕ × ℕ) : MvPolynomial (Fin 2) ℝ :=
  (phi1DPoly p.1).eval₂ MvPolynomial.C (MvPolynomial.X 0) *
    (phi1DPoly p.2).eval₂ MvPolynomial.C (MvPolynomial.X 1)

/-- Definitional equation for `phi2DMvPoly`. -/
theorem phi2DMvPoly_def (p : ℕ × ℕ) :
    phi2DMvPoly p =
      (phi1DPoly p.1).eval₂ MvPolynomial.C (MvPolynomial.X 0) *
        (phi1DPoly p.2).eval₂ MvPolynomial.C (MvPolynomial.X 1) :=
  rfl

/-- Evaluating `phi2DMvPoly p` at `![ξ, η]` recovers `phi2D p ξ η`. -/
@[simp, grind =]
theorem eval_phi2DMvPoly (p : ℕ × ℕ) (ξ η : ℝ) :
    MvPolynomial.eval ![ξ, η] (phi2DMvPoly p) = phi2D p ξ η := by
  have hev : ∀ (i : Fin 2) (q : ℝ[X]) (x : ℝ),
      MvPolynomial.eval ![ξ, η] (q.eval₂ MvPolynomial.C (MvPolynomial.X i)) =
        q.eval (![ξ, η] i) := by
    intro i q _
    induction q using Polynomial.induction_on' with
    | add a b ha hb => simp [Polynomial.eval₂_add, map_add, ha, hb]
    | monomial k c => simp [Polynomial.eval₂_monomial]
  rw [phi2DMvPoly_def, map_mul, hev 0 (phi1DPoly p.1) ξ, hev 1 (phi1DPoly p.2) η]
  simp [phi2D_def]

private lemma totalDegree_eval₂_X_le (q : ℝ[X]) (i : Fin 2) :
    (q.eval₂ MvPolynomial.C (MvPolynomial.X i)).totalDegree ≤ q.natDegree := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ ?_
  have hk_le : k ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  rw [MvPolynomial.totalDegree_X, mul_one]
  exact hk_le

/-- Each `phi2DMvPoly p.1` for `p : MultiIdx2D Mdeg` belongs to
`MvPolynomial.restrictTotalDegree (Fin 2) ℝ Mdeg`. -/
theorem phi2DMvPoly_mem_restrictTotalDegree {Mdeg : ℕ} (p : MultiIdx2D Mdeg) :
    phi2DMvPoly p.1 ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ Mdeg := by
  rw [MvPolynomial.mem_restrictTotalDegree, phi2DMvPoly_def]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 := (totalDegree_eval₂_X_le (phi1DPoly p.1.1) 0).trans_eq
    (natDegree_phi1DPoly p.1.1)
  have h2 := (totalDegree_eval₂_X_le (phi1DPoly p.1.2) 1).trans_eq
    (natDegree_phi1DPoly p.1.2)
  exact (add_le_add h1 h2).trans p.2

/-- The lifted 2D Legendre polynomials `phi2DMvPoly p.1` (`p : MultiIdx2D Mdeg`) are linearly
independent over `ℝ`. -/
theorem linearIndependent_phi2DMvPoly (Mdeg : ℕ) :
    LinearIndependent ℝ (fun p : MultiIdx2D Mdeg ↦ phi2DMvPoly p.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc q
  have hpt : ∀ ξ η : ℝ, ∑ p : MultiIdx2D Mdeg, c p * phi2D p.1 ξ η = 0 := by
    intro ξ η
    have hev := congrArg (MvPolynomial.eval ![ξ, η]) hc
    simpa [map_sum, smul_eq_mul, eval_phi2DMvPoly] using hev
  have hint :
      (1 / 4 : ℝ) * ∫ η in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
          (∑ p : MultiIdx2D Mdeg, c p * phi2D p.1 ξ η) * phi2D q.1 ξ η = 0 := by
    simp_rw [hpt, zero_mul, intervalIntegral.integral_zero, mul_zero]
  have hlin : ∀ η : ℝ,
      (∫ ξ in (-1 : ℝ)..1, (∑ p : MultiIdx2D Mdeg, c p * phi2D p.1 ξ η) * phi2D q.1 ξ η) =
        ∑ p : MultiIdx2D Mdeg, c p * ∫ ξ in (-1 : ℝ)..1, phi2D p.1 ξ η * phi2D q.1 ξ η := by
    intro η
    simp_rw [Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp_rw [mul_assoc]
      exact intervalIntegral.integral_const_mul (c p) _
    · intro p _
      have hc1 : Continuous (fun ξ : ℝ ↦ phi2D p.1 ξ η) :=
        (continuous_phi2D p.1).comp (continuous_id.prodMk continuous_const)
      have hc2 : Continuous (fun ξ : ℝ ↦ phi2D q.1 ξ η) :=
        (continuous_phi2D q.1).comp (continuous_id.prodMk continuous_const)
      exact ((continuous_const.mul hc1).mul hc2).intervalIntegrable (-1) 1
  simp_rw [hlin] at hint
  rw [intervalIntegral.integral_finsetSum] at hint
  · have hmul : (1 / 4 : ℝ) * ∑ p : MultiIdx2D Mdeg,
        ∫ η in (-1 : ℝ)..1, c p * ∫ ξ in (-1 : ℝ)..1, phi2D p.1 ξ η * phi2D q.1 ξ η =
        ∑ p : MultiIdx2D Mdeg,
          c p * ((1 / 4 : ℝ) * ∫ η in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
            phi2D p.1 ξ η * phi2D q.1 ξ η) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
      ring
    rw [hmul] at hint
    simp_rw [phi2D_orthonormal] at hint
    have hsingle : (∑ p : MultiIdx2D Mdeg, c p * (if p.1 = q.1 then (1 : ℝ) else 0)) = c q := by
      rw [Finset.sum_eq_single q]
      · simp
      · intro p _ hpq
        have hne : p.1 ≠ q.1 := fun h ↦ hpq (MultiIdx2D.ext h)
        simp [hne]
      · intro hnq
        exact absurd (Finset.mem_univ q) hnq
    exact hsingle.symm.trans hint
  · intro p _
    refine Continuous.intervalIntegrable ?_ (-1) 1
    refine continuous_const.mul ?_
    have hrewrite : (fun η : ℝ ↦ ∫ ξ in (-1 : ℝ)..1, phi2D p.1 ξ η * phi2D q.1 ξ η) =
        fun η ↦ (phi1D p.1.2 η * phi1D q.1.2 η) *
          ∫ ξ in (-1 : ℝ)..1, phi1D p.1.1 ξ * phi1D q.1.1 ξ := by
      ext η
      have hfun : (fun ξ : ℝ ↦ phi2D p.1 ξ η * phi2D q.1 ξ η) =
          fun ξ ↦ (phi1D p.1.2 η * phi1D q.1.2 η) * (phi1D p.1.1 ξ * phi1D q.1.1 ξ) := by
        ext ξ; simp only [phi2D_def]; ring
      rw [hfun, intervalIntegral.integral_const_mul]
    rw [hrewrite]
    exact ((continuous_phi1D p.1.2).mul (continuous_phi1D q.1.2)).mul continuous_const

/-- **Basis-spanning theorem**: the 2D orthonormal Legendre polynomials `phi2DMvPoly p.1`
(`p : MultiIdx2D Mdeg`) span the bivariate total-degree space
`MvPolynomial.restrictTotalDegree (Fin 2) ℝ Mdeg`. -/
theorem span_phi2DMvPoly_eq_restrictTotalDegree (Mdeg : ℕ) :
    Submodule.span ℝ (Set.range fun p : MultiIdx2D Mdeg ↦ phi2DMvPoly p.1) =
      MvPolynomial.restrictTotalDegree (Fin 2) ℝ Mdeg := by
  let V := MvPolynomial.restrictTotalDegree (Fin 2) ℝ Mdeg
  let bSub : MultiIdx2D Mdeg → V := fun p ↦ ⟨phi2DMvPoly p.1, phi2DMvPoly_mem_restrictTotalDegree p⟩
  have hli : LinearIndependent ℝ bSub := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine Fintype.linearIndependent_iff.mp (linearIndependent_phi2DMvPoly Mdeg) c ?_
    have hv := congrArg Subtype.val hc
    simpa only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero] using hv
  have hcard : Fintype.card (MultiIdx2D Mdeg) = Module.finrank ℝ V := by
    rw [card_multiIdx2D, dgBasisCard_eq_finrank]
  have hspan_top : Submodule.span ℝ (Set.range bSub) = (⊤ : Submodule ℝ V) :=
    hli.span_eq_top_of_card_eq_finrank hcard
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact phi2DMvPoly_mem_restrictTotalDegree p
  · intro f hf
    have hmem : (⟨f, hf⟩ : V) ∈ Submodule.span ℝ (Set.range bSub) := hspan_top.symm ▸ trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
    have hval := congrArg Subtype.val hc
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hval
    rw [← hval]
    exact Submodule.sum_mem _ fun p _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

end LegendreBases

/-! ### 3. DG Ansatz, Moment Projections, and Exact Cubic Moment Identities -/

section DGMoments

/-- Local 2D DG expansion of the particle density function on a cell in reference coordinates:
`F(ξ, η) = ∑ p : MultiIdx2D Mdeg, Q p * phi2D p.1 ξ η`. -/
noncomputable def dgCellEval {Mdeg : ℕ} (Q : MultiIdx2D Mdeg → ℝ) (ξ η : ℝ) : ℝ :=
  ∑ p : MultiIdx2D Mdeg, Q p * phi2D p.1 ξ η

/-- Definitional equation for `dgCellEval`. -/
@[simp, grind =]
theorem dgCellEval_def {Mdeg : ℕ} (Q : MultiIdx2D Mdeg → ℝ) (ξ η : ℝ) :
    dgCellEval Q ξ η = ∑ p : MultiIdx2D Mdeg, Q p * phi2D p.1 ξ η := rfl

/-- Local 1D DG expansion of the electric field on a spatial cell in reference coordinates:
`E(ξ) = ∑ m : Fin (Mdeg + 1), E m * phi1D m.1 ξ`. -/
noncomputable def dgFieldEval {Mdeg : ℕ} (E : Fin (Mdeg + 1) → ℝ) (ξ : ℝ) : ℝ :=
  ∑ m : Fin (Mdeg + 1), E m * phi1D m.1 ξ

/-- Definitional equation for `dgFieldEval`. -/
@[simp, grind =]
theorem dgFieldEval_def {Mdeg : ℕ} (E : Fin (Mdeg + 1) → ℝ) (ξ : ℝ) :
    dgFieldEval E ξ = ∑ m : Fin (Mdeg + 1), E m * phi1D m.1 ξ := rfl

/-- Density (`v^0`) DG moment coefficient `ρ_{(i, s, ℓ)}` defined by the cellwise velocity
integral over `[-1, 1]^2`. -/
noncomputable def dgMomentRho {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Q : Fin M.Nv → MultiIdx2D Mdeg → ℝ) (ℓ : Fin (Mdeg + 1)) : ℝ :=
  (M.dv s / 4) * ∑ j : Fin M.Nv,
    ∫ η in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1, dgCellEval (Q j) ξ η * phi1D ℓ.1 ξ

/-- Definitional equation for `dgMomentRho`. -/
theorem dgMomentRho_def {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Q : Fin M.Nv → MultiIdx2D Mdeg → ℝ) (ℓ : Fin (Mdeg + 1)) :
    dgMomentRho M s Q ℓ = (M.dv s / 4) * ∑ j : Fin M.Nv,
      ∫ η in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1, dgCellEval (Q j) ξ η * phi1D ℓ.1 ξ := rfl

/-- Momentum (`v^1`) DG moment coefficient `(ρ u)_{(i, s, ℓ)}` defined by the cellwise velocity
integral over `[-1, 1]^2`. -/
noncomputable def dgMomentRhoU {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Q : Fin M.Nv → MultiIdx2D Mdeg → ℝ) (ℓ : Fin (Mdeg + 1)) : ℝ :=
  (M.dv s / 4) * ∑ j : Fin M.Nv,
    ∫ η in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
      (M.vCenter s j + η * (M.dv s / 2)) * dgCellEval (Q j) ξ η * phi1D ℓ.1 ξ

/-- Definitional equation for `dgMomentRhoU`. -/
theorem dgMomentRhoU_def {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Q : Fin M.Nv → MultiIdx2D Mdeg → ℝ) (ℓ : Fin (Mdeg + 1)) :
    dgMomentRhoU M s Q ℓ = (M.dv s / 4) * ∑ j : Fin M.Nv,
      ∫ η in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
        (M.vCenter s j + η * (M.dv s / 2)) * dgCellEval (Q j) ξ η * phi1D ℓ.1 ξ := rfl

/-- Kinetic energy (`v^2 / 2`) DG moment coefficient `E_{(i, s, ℓ)}` defined by the cellwise
velocity integral over `[-1, 1]^2`. -/
noncomputable def dgMomentEnergy {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Q : Fin M.Nv → MultiIdx2D Mdeg → ℝ) (ℓ : Fin (Mdeg + 1)) : ℝ :=
  (M.dv s / 4) * ∑ j : Fin M.Nv,
    ∫ η in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
      (1 / 2 * (M.vCenter s j + η * (M.dv s / 2)) ^ 2) * dgCellEval (Q j) ξ η * phi1D ℓ.1 ξ

/-- Definitional equation for `dgMomentEnergy`. -/
theorem dgMomentEnergy_def {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Q : Fin M.Nv → MultiIdx2D Mdeg → ℝ) (ℓ : Fin (Mdeg + 1)) :
    dgMomentEnergy M s Q ℓ = (M.dv s / 4) * ∑ j : Fin M.Nv,
      ∫ η in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
        (1 / 2 * (M.vCenter s j + η * (M.dv s / 2)) ^ 2) * dgCellEval (Q j) ξ η * phi1D ℓ.1 ξ :=
  rfl

/-- Zeroth-order velocity column sum `M^0_{(i, s, p)} = Δv^{(s)} ∑_j Q_{(i, j, s, p)}`. -/
noncomputable def momentSum0 {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Q : Fin M.Nv → MultiIdx2D Mdeg → ℝ) (p : MultiIdx2D Mdeg) : ℝ :=
  M.dv s * ∑ j : Fin M.Nv, Q j p

/-- Definitional equation for `momentSum0`. -/
@[simp, grind =]
theorem momentSum0_def {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Q : Fin M.Nv → MultiIdx2D Mdeg → ℝ) (p : MultiIdx2D Mdeg) :
    momentSum0 M s Q p = M.dv s * ∑ j : Fin M.Nv, Q j p := rfl

/-- First-order velocity column sum `M^1_{(i, s, p)} = Δv^{(s)} ∑_j v_j^{(s)} Q_{(i, j, s, p)}`.
-/
noncomputable def momentSum1 {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Q : Fin M.Nv → MultiIdx2D Mdeg → ℝ) (p : MultiIdx2D Mdeg) : ℝ :=
  M.dv s * ∑ j : Fin M.Nv, M.vCenter s j * Q j p

/-- Definitional equation for `momentSum1`. -/
@[simp, grind =]
theorem momentSum1_def {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Q : Fin M.Nv → MultiIdx2D Mdeg → ℝ) (p : MultiIdx2D Mdeg) :
    momentSum1 M s Q p = M.dv s * ∑ j : Fin M.Nv, M.vCenter s j * Q j p := rfl

/-- Second-order velocity column sum
`M^2_{(i, s, p)} = Δv^{(s)} ∑_j ((1/2) (v_j^{(s)})^2 + (1/24) (Δv^{(s)})^2) Q_{(i, j, s, p)}`. -/
noncomputable def momentSum2 {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Q : Fin M.Nv → MultiIdx2D Mdeg → ℝ) (p : MultiIdx2D Mdeg) : ℝ :=
  M.dv s * ∑ j : Fin M.Nv, (1 / 2 * (M.vCenter s j) ^ 2 + 1 / 24 * (M.dv s) ^ 2) * Q j p

/-- Definitional equation for `momentSum2`. -/
@[simp, grind =]
theorem momentSum2_def {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Q : Fin M.Nv → MultiIdx2D Mdeg → ℝ) (p : MultiIdx2D Mdeg) :
    momentSum2 M s Q p =
      M.dv s * ∑ j : Fin M.Nv, (1 / 2 * (M.vCenter s j) ^ 2 + 1 / 24 * (M.dv s) ^ 2) * Q j p :=
  rfl

private lemma integral_eta_cellEval_phi1D {Mdeg : ℕ} (w : ℝ → ℝ) (hw : Continuous w)
    (Q : MultiIdx2D Mdeg → ℝ) (ℓ : ℕ) :
    (1 / 4 : ℝ) * ∫ η in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
        w η * dgCellEval Q ξ η * phi1D ℓ ξ =
      ∑ p : MultiIdx2D Mdeg, Q p * (if p.1.1 = ℓ then 1 else 0) *
        ((1 / 2 : ℝ) * ∫ η in (-1 : ℝ)..1, w η * phi1D p.1.2 η) := by
  have hinner : ∀ η : ℝ,
      (∫ ξ in (-1 : ℝ)..1, w η * dgCellEval Q ξ η * phi1D ℓ ξ) =
        ∑ p : MultiIdx2D Mdeg, (Q p * w η * phi1D p.1.2 η) *
          ∫ ξ in (-1 : ℝ)..1, phi1D p.1.1 ξ * phi1D ℓ ξ := by
    intro η
    have hfun : (fun ξ : ℝ ↦ w η * dgCellEval Q ξ η * phi1D ℓ ξ) =
        fun ξ ↦ ∑ p : MultiIdx2D Mdeg,
          (Q p * w η * phi1D p.1.2 η) * (phi1D p.1.1 ξ * phi1D ℓ ξ) := by
      ext ξ
      simp only [dgCellEval_def, Finset.mul_sum, Finset.sum_mul, phi2D_def]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hfun, intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun p _ ↦ intervalIntegral.integral_const_mul _ _
    · intro p _
      have hc : Continuous (fun ξ : ℝ ↦ (Q p * w η * phi1D p.1.2 η) *
          (phi1D p.1.1 ξ * phi1D ℓ ξ)) :=
        continuous_const.mul ((continuous_phi1D p.1.1).mul (continuous_phi1D ℓ))
      exact hc.intervalIntegrable (-1) 1
  simp_rw [hinner]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have houter : (fun η : ℝ ↦ (Q p * w η * phi1D p.1.2 η) *
          ∫ ξ in (-1 : ℝ)..1, phi1D p.1.1 ξ * phi1D ℓ ξ) =
        fun η ↦ (Q p * ∫ ξ in (-1 : ℝ)..1, phi1D p.1.1 ξ * phi1D ℓ ξ) *
          (w η * phi1D p.1.2 η) := by
      ext η; ring
    rw [houter, intervalIntegral.integral_const_mul]
    have hfact : (1 / 4 : ℝ) * ((Q p * ∫ ξ in (-1 : ℝ)..1, phi1D p.1.1 ξ * phi1D ℓ ξ) *
          ∫ η in (-1 : ℝ)..1, w η * phi1D p.1.2 η) =
        Q p * ((1 / 2 : ℝ) * ∫ ξ in (-1 : ℝ)..1, phi1D p.1.1 ξ * phi1D ℓ ξ) *
          ((1 / 2 : ℝ) * ∫ η in (-1 : ℝ)..1, w η * phi1D p.1.2 η) := by ring
    rw [hfact, phi1D_orthonormal p.1.1 ℓ]
  · intro p _
    exact (((continuous_const.mul hw).mul (continuous_phi1D p.1.2)).mul
      continuous_const).intervalIntegrable (-1) 1

private lemma integral_legendre_comb_eta (c₀ c₁ c₂ : ℝ) (m : ℕ) :
    (1 / 2 : ℝ) * ∫ η in (-1 : ℝ)..1,
        (c₀ * phi1D 0 η + c₁ * phi1D 1 η + c₂ * phi1D 2 η) * phi1D m η =
      (if 0 = m then c₀ else 0) + (if 1 = m then c₁ else 0) + (if 2 = m then c₂ else 0) := by
  have hfun : (fun η : ℝ ↦ (c₀ * phi1D 0 η + c₁ * phi1D 1 η + c₂ * phi1D 2 η) * phi1D m η) =
      fun η ↦ (c₀ * (phi1D 0 η * phi1D m η) + c₁ * (phi1D 1 η * phi1D m η)) +
        c₂ * (phi1D 2 η * phi1D m η) := by
    ext η; ring
  have hi0 : IntervalIntegrable (fun η ↦ c₀ * (phi1D 0 η * phi1D m η)) volume (-1) 1 :=
    (intervalIntegrable_phi1D_mul 0 m).const_mul c₀
  have hi1 : IntervalIntegrable (fun η ↦ c₁ * (phi1D 1 η * phi1D m η)) volume (-1) 1 :=
    (intervalIntegrable_phi1D_mul 1 m).const_mul c₁
  have hi2 : IntervalIntegrable (fun η ↦ c₂ * (phi1D 2 η * phi1D m η)) volume (-1) 1 :=
    (intervalIntegrable_phi1D_mul 2 m).const_mul c₂
  rw [hfun, intervalIntegral.integral_add (hi0.add hi1) hi2, intervalIntegral.integral_add hi0 hi1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hfact : (1 / 2 : ℝ) * (((c₀ * ∫ η in (-1 : ℝ)..1, phi1D 0 η * phi1D m η) +
        c₁ * ∫ η in (-1 : ℝ)..1, phi1D 1 η * phi1D m η) +
      c₂ * ∫ η in (-1 : ℝ)..1, phi1D 2 η * phi1D m η) =
      c₀ * ((1 / 2 : ℝ) * ∫ η in (-1 : ℝ)..1, phi1D 0 η * phi1D m η) +
        c₁ * ((1 / 2 : ℝ) * ∫ η in (-1 : ℝ)..1, phi1D 1 η * phi1D m η) +
        c₂ * ((1 / 2 : ℝ) * ∫ η in (-1 : ℝ)..1, phi1D 2 η * phi1D m η) := by ring
  rw [hfact, phi1D_orthonormal 0 m, phi1D_orthonormal 1 m, phi1D_orthonormal 2 m]
  split_ifs <;> ring

private lemma vel_linear_eq_legendre (vj dv : ℝ) (η : ℝ) :
    vj + η * (dv / 2) =
      vj * phi1D 0 η + (dv / (2 * Real.sqrt 3)) * phi1D 1 η + 0 * phi1D 2 η := by
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  rw [phi1D_zero, phi1D_one]
  field_simp [h3]
  ring

private lemma vel_energy_eq_legendre (vj dv : ℝ) (η : ℝ) :
    1 / 2 * (vj + η * (dv / 2)) ^ 2 =
      (1 / 2 * vj ^ 2 + 1 / 24 * dv ^ 2) * phi1D 0 η +
        (vj * (dv / (2 * Real.sqrt 3))) * phi1D 1 η +
        (dv ^ 2 / (12 * Real.sqrt 5)) * phi1D 2 η := by
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  rw [phi1D_zero, phi1D_one, phi1D_two]
  field_simp [h3, h5]
  ring

private lemma sum_fin_ten (f : Fin 10 → ℝ) :
    (∑ m : Fin 10, f m) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp [Fin.sum_univ_succ, add_assoc]

private lemma dv_sum_eq_sum_const {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S)
    (Q : Fin M.Nv → MultiIdx2D 3 → ℝ) (c₀ c₁ c₂ : Fin M.Nv → ℝ) (ℓ : ℕ) :
    (M.dv s / 4) * ∑ j : Fin M.Nv,
        ∫ η in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
          (c₀ j * phi1D 0 η + c₁ j * phi1D 1 η + c₂ j * phi1D 2 η) * dgCellEval (Q j) ξ η *
            phi1D ℓ ξ =
      ∑ m : Fin 10,
        if (basisIdx3Equiv m).1.1 = ℓ then
          if (basisIdx3Equiv m).1.2 = 0 then M.dv s * ∑ j : Fin M.Nv, c₀ j * Q j (basisIdx3Equiv m)
          else if (basisIdx3Equiv m).1.2 = 1 then
            M.dv s * ∑ j : Fin M.Nv, c₁ j * Q j (basisIdx3Equiv m)
          else if (basisIdx3Equiv m).1.2 = 2 then
            M.dv s * ∑ j : Fin M.Nv, c₂ j * Q j (basisIdx3Equiv m)
          else 0
        else 0 := by
  have hterm : ∀ j : Fin M.Nv,
      (1 / 4 : ℝ) * ∫ η in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
          (c₀ j * phi1D 0 η + c₁ j * phi1D 1 η + c₂ j * phi1D 2 η) * dgCellEval (Q j) ξ η *
            phi1D ℓ ξ =
        ∑ m : Fin 10,
          if (basisIdx3Equiv m).1.1 = ℓ then
            if (basisIdx3Equiv m).1.2 = 0 then c₀ j * Q j (basisIdx3Equiv m)
            else if (basisIdx3Equiv m).1.2 = 1 then c₁ j * Q j (basisIdx3Equiv m)
            else if (basisIdx3Equiv m).1.2 = 2 then c₂ j * Q j (basisIdx3Equiv m)
            else 0
          else 0 := by
    intro j
    have hw : Continuous (fun η ↦ c₀ j * phi1D 0 η + c₁ j * phi1D 1 η + c₂ j * phi1D 2 η) :=
      ((continuous_const.mul (continuous_phi1D 0)).add
        (continuous_const.mul (continuous_phi1D 1))).add
        (continuous_const.mul (continuous_phi1D 2))
    rw [integral_eta_cellEval_phi1D _ hw (Q j) ℓ]
    simp_rw [integral_legendre_comb_eta]
    rw [← Fintype.sum_equiv basisIdx3Equiv
      (fun m ↦ Q j (basisIdx3Equiv m) *
        (if (basisIdx3Equiv m).1.1 = ℓ then 1 else 0) *
        ((if 0 = (basisIdx3Equiv m).1.2 then c₀ j else 0) +
          (if 1 = (basisIdx3Equiv m).1.2 then c₁ j else 0) +
          (if 2 = (basisIdx3Equiv m).1.2 then c₂ j else 0))) _ (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hb : (basisIdx3Equiv m).1.2 ≤ 3 := by
      have h := (basisIdx3Equiv m).2
      omega
    by_cases ha : (basisIdx3Equiv m).1.1 = ℓ
    · simp only [ha, ↓reduceIte, mul_one]
      interval_cases hb' : (basisIdx3Equiv m).1.2 <;> simp <;> ring
    · simp [ha]
  have hscale : (M.dv s / 4) * ∑ j : Fin M.Nv,
      ∫ η in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
        (c₀ j * phi1D 0 η + c₁ j * phi1D 1 η + c₂ j * phi1D 2 η) * dgCellEval (Q j) ξ η *
          phi1D ℓ ξ =
      M.dv s * ∑ j : Fin M.Nv,
        ((1 / 4 : ℝ) * ∫ η in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
          (c₀ j * phi1D 0 η + c₁ j * phi1D 1 η + c₂ j * phi1D 2 η) * dgCellEval (Q j) ξ η *
            phi1D ℓ ξ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hscale]
  simp_rw [hterm]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs <;> simp [Finset.mul_sum]

/-- **Exact cubic (`M_deg = 3`) DG velocity-moment identities**: expresses the density, momentum,
and kinetic energy DG modal coefficients `ℓ = 0, 1, 2, 3` directly in terms of the column sums
`momentSum0`, `momentSum1`, and `momentSum2`. -/
theorem dgMoments_deg3_eq {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S)
    (Q : Fin M.Nv → MultiIdx2D 3 → ℝ) :
    let b := basisIdx3Equiv
    let α := M.dv s / (2 * Real.sqrt 3)
    let β := (M.dv s) ^ 2 / (12 * Real.sqrt 5)
    (dgMomentRho M s Q 0 = momentSum0 M s Q (b 0) ∧
      dgMomentRho M s Q 1 = momentSum0 M s Q (b 1) ∧
      dgMomentRho M s Q 2 = momentSum0 M s Q (b 3) ∧
      dgMomentRho M s Q 3 = momentSum0 M s Q (b 6)) ∧
    (dgMomentRhoU M s Q 0 = momentSum1 M s Q (b 0) + α * momentSum0 M s Q (b 2) ∧
      dgMomentRhoU M s Q 1 = momentSum1 M s Q (b 1) + α * momentSum0 M s Q (b 4) ∧
      dgMomentRhoU M s Q 2 = momentSum1 M s Q (b 3) + α * momentSum0 M s Q (b 7) ∧
      dgMomentRhoU M s Q 3 = momentSum1 M s Q (b 6)) ∧
    (dgMomentEnergy M s Q 0 =
        momentSum2 M s Q (b 0) + α * momentSum1 M s Q (b 2) + β * momentSum0 M s Q (b 5) ∧
      dgMomentEnergy M s Q 1 =
        momentSum2 M s Q (b 1) + α * momentSum1 M s Q (b 4) + β * momentSum0 M s Q (b 8) ∧
      dgMomentEnergy M s Q 2 = momentSum2 M s Q (b 3) + α * momentSum1 M s Q (b 7) ∧
      dgMomentEnergy M s Q 3 = momentSum2 M s Q (b 6)) := by
  intro b α β
  have hrho : ∀ ℓ : Fin 4,
      dgMomentRho M s Q ℓ =
        ∑ m : Fin 10,
          if (basisIdx3Equiv m).1.1 = ℓ.1 then
            if (basisIdx3Equiv m).1.2 = 0 then M.dv s * ∑ j : Fin M.Nv, Q j (basisIdx3Equiv m)
            else 0
          else 0 := by
    intro ℓ
    have h0 := dv_sum_eq_sum_const M s Q (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) ℓ.1
    have hrw : dgMomentRho M s Q ℓ =
        (M.dv s / 4) * ∑ j : Fin M.Nv,
          ∫ η in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
            (1 * phi1D 0 η + 0 * phi1D 1 η + 0 * phi1D 2 η) * dgCellEval (Q j) ξ η *
              phi1D ℓ.1 ξ := by
      simp [dgMomentRho_def]
    rw [hrw, h0]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> simp
  have hrhou : ∀ ℓ : Fin 4,
      dgMomentRhoU M s Q ℓ =
        ∑ m : Fin 10,
          if (basisIdx3Equiv m).1.1 = ℓ.1 then
            if (basisIdx3Equiv m).1.2 = 0 then
              M.dv s * ∑ j : Fin M.Nv, M.vCenter s j * Q j (basisIdx3Equiv m)
            else if (basisIdx3Equiv m).1.2 = 1 then
              M.dv s * ∑ j : Fin M.Nv, α * Q j (basisIdx3Equiv m)
            else 0
          else 0 := by
    intro ℓ
    have h0 := dv_sum_eq_sum_const M s Q (M.vCenter s) (fun _ ↦ α) (fun _ ↦ 0) ℓ.1
    have hrw : dgMomentRhoU M s Q ℓ =
        (M.dv s / 4) * ∑ j : Fin M.Nv,
          ∫ η in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
            (M.vCenter s j * phi1D 0 η + α * phi1D 1 η + 0 * phi1D 2 η) *
              dgCellEval (Q j) ξ η * phi1D ℓ.1 ξ := by
      rw [dgMomentRhoU_def]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; ext η; congr 1; ext ξ
      rw [vel_linear_eq_legendre (M.vCenter s j) (M.dv s) η]
    rw [hrw, h0]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> simp
  have henergy : ∀ ℓ : Fin 4,
      dgMomentEnergy M s Q ℓ =
        ∑ m : Fin 10,
          if (basisIdx3Equiv m).1.1 = ℓ.1 then
            if (basisIdx3Equiv m).1.2 = 0 then
              M.dv s * ∑ j : Fin M.Nv,
                (1 / 2 * (M.vCenter s j) ^ 2 + 1 / 24 * (M.dv s) ^ 2) * Q j (basisIdx3Equiv m)
            else if (basisIdx3Equiv m).1.2 = 1 then
              M.dv s * ∑ j : Fin M.Nv, (M.vCenter s j * α) * Q j (basisIdx3Equiv m)
            else if (basisIdx3Equiv m).1.2 = 2 then
              M.dv s * ∑ j : Fin M.Nv, β * Q j (basisIdx3Equiv m)
            else 0
          else 0 := by
    intro ℓ
    have h0 := dv_sum_eq_sum_const M s Q
      (fun j ↦ 1 / 2 * (M.vCenter s j) ^ 2 + 1 / 24 * (M.dv s) ^ 2)
      (fun j ↦ M.vCenter s j * α) (fun _ ↦ β) ℓ.1
    have hrw : dgMomentEnergy M s Q ℓ =
        (M.dv s / 4) * ∑ j : Fin M.Nv,
          ∫ η in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
            ((1 / 2 * (M.vCenter s j) ^ 2 + 1 / 24 * (M.dv s) ^ 2) * phi1D 0 η +
              (M.vCenter s j * α) * phi1D 1 η + β * phi1D 2 η) *
              dgCellEval (Q j) ξ η * phi1D ℓ.1 ξ := by
      rw [dgMomentEnergy_def]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; ext η; congr 1; ext ξ
      rw [vel_energy_eq_legendre (M.vCenter s j) (M.dv s) η]
    rw [hrw, h0]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hrho 0, sum_fin_ten]; simp [b]
  · rw [hrho 1, sum_fin_ten]; simp [b]
  · rw [hrho 2, sum_fin_ten]; simp [b]
  · rw [hrho 3, sum_fin_ten]; simp [b]
  · rw [hrhou 0, sum_fin_ten]
    simp [b, ← Finset.mul_sum]; ring
  · rw [hrhou 1, sum_fin_ten]
    simp [b, ← Finset.mul_sum]; ring
  · rw [hrhou 2, sum_fin_ten]
    simp [b, ← Finset.mul_sum]; ring
  · rw [hrhou 3, sum_fin_ten]; simp [b]
  · rw [henergy 0, sum_fin_ten]
    simp only [basisIdx3Equiv_0, basisIdx3Equiv_1, basisIdx3Equiv_2, basisIdx3Equiv_3,
      basisIdx3Equiv_4, basisIdx3Equiv_5, basisIdx3Equiv_6, basisIdx3Equiv_7, basisIdx3Equiv_8,
      basisIdx3Equiv_9, Fin.val_zero, ↓reduceIte, Nat.reduceEqDiff, add_zero, momentSum2_def,
      momentSum1_def, momentSum0_def, b]
    have hmul : (∑ j : Fin M.Nv, M.vCenter s j * α * Q j (basisIdx3Equiv 2)) =
        α * ∑ j : Fin M.Nv, M.vCenter s j * Q j (basisIdx3Equiv 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, ← Finset.mul_sum]
    ring
  · rw [henergy 1, sum_fin_ten]
    simp only [basisIdx3Equiv_0, basisIdx3Equiv_1, basisIdx3Equiv_2, basisIdx3Equiv_3,
      basisIdx3Equiv_4, basisIdx3Equiv_5, basisIdx3Equiv_6, basisIdx3Equiv_7, basisIdx3Equiv_8,
      basisIdx3Equiv_9, Fin.val_one, ↓reduceIte, Nat.reduceEqDiff, add_zero, zero_add,
      momentSum2_def, momentSum1_def, momentSum0_def, b]
    have hmul : (∑ j : Fin M.Nv, M.vCenter s j * α * Q j (basisIdx3Equiv 4)) =
        α * ∑ j : Fin M.Nv, M.vCenter s j * Q j (basisIdx3Equiv 4) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, ← Finset.mul_sum]
    ring
  · rw [henergy 2, sum_fin_ten]
    simp only [basisIdx3Equiv_0, basisIdx3Equiv_1, basisIdx3Equiv_2, basisIdx3Equiv_3,
      basisIdx3Equiv_4, basisIdx3Equiv_5, basisIdx3Equiv_6, basisIdx3Equiv_7, basisIdx3Equiv_8,
      basisIdx3Equiv_9, Fin.val_two, ↓reduceIte, Nat.reduceEqDiff, add_zero, zero_add,
      momentSum2_def, momentSum1_def, b]
    have hmul : (∑ j : Fin M.Nv, M.vCenter s j * α * Q j (basisIdx3Equiv 7)) =
        α * ∑ j : Fin M.Nv, M.vCenter s j * Q j (basisIdx3Equiv 7) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul]
    ring
  · rw [henergy 3, sum_fin_ten]
    simp only [basisIdx3Equiv_0, basisIdx3Equiv_1, basisIdx3Equiv_2, basisIdx3Equiv_3,
      basisIdx3Equiv_4, basisIdx3Equiv_5, basisIdx3Equiv_6, basisIdx3Equiv_7, basisIdx3Equiv_8,
      basisIdx3Equiv_9, show (3 : Fin 4).1 = 3 from rfl, ↓reduceIte, Nat.reduceEqDiff,
      add_zero, zero_add, momentSum2_def, b]

end DGMoments

/-! ### 4. Concrete Non-Degenerate Two-Species Mesh and DG Moment Witnesses -/

section Witnesses

/-- Concrete non-degenerate two-species 1D1V Cartesian mesh on `(0, 4) × (-6, 6)` (species 0)
and `(0, 4) × (-4, 4)` (species 1) with `Nx = 2`, `Nv = 2`. -/
noncomputable def twoSpeciesWitnessMesh : PhaseMesh1D1V 2 where
  xMin := 0
  xMax := 4
  vMin := ![-6, -4]
  vMax := ![6, 4]
  Nx := 2
  Nv := 2
  hx := by norm_num
  hv s := by fin_cases s <;> norm_num
  hNx := by norm_num
  hNv := by norm_num

private lemma coord_mem_polyFunSubmodule_euc2_three (i : Fin 2) :
    (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 3 := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] (Fin 2 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toAffineEquiv
  refine (Module.mem_polyFunSubmodule_iff_of_affineEquiv e).mpr
    ⟨MvPolynomial.X i, ?_, fun p ↦ by simp [e]⟩
  rw [MvPolynomial.mem_restrictTotalDegree]
  exact (MvPolynomial.totalDegree_X (R := ℝ) i).le.trans (by norm_num)

/-- **Non-degenerate broken DG jump witness**: on `twoSpeciesWitnessMesh`, assembling cubic
polynomials `p₀(x, v) = x` on cell `(0, 0)` and `p₁(x, v) = 5 - x` on adjacent cell `(1, 0)`
produces a genuine element of `brokenDGSpace twoSpeciesWitnessMesh 0 3` with distinct cell
polynomial representatives (`p₀(2, -3) = 2 ≠ 3 = p₁(2, -3)`) across the cell interface `x = 2`. -/
theorem exists_brokenDGSpace_jump_witness :
    let M := twoSpeciesWitnessMesh
    ∃ (w : brokenDGSpace M 0 3)
      (h0 : (interior (M.cellRect 0 (⟨0, M.hNx⟩, ⟨0, M.hNv⟩))).Nonempty)
      (h1 : (interior (M.cellRect 0 (⟨1, by simp [M, twoSpeciesWitnessMesh]⟩,
        ⟨0, M.hNv⟩))).Nonempty),
      let pt := WithLp.toLp 2 ![(2 : ℝ), -3]
      (FiniteElement.cellPolyRep volume 3 (M.cellRect 0)
        (⟨0, M.hNx⟩, ⟨0, M.hNv⟩) h0 w).1 pt = 2 ∧
      (FiniteElement.cellPolyRep volume 3 (M.cellRect 0)
        (⟨1, by simp [M, twoSpeciesWitnessMesh]⟩, ⟨0, M.hNv⟩) h1 w).1 pt = 3 ∧
      (FiniteElement.cellPolyRep volume 3 (M.cellRect 0)
          (⟨0, M.hNx⟩, ⟨0, M.hNv⟩) h0 w).1 pt ≠
        (FiniteElement.cellPolyRep volume 3 (M.cellRect 0)
          (⟨1, by simp [M, twoSpeciesWitnessMesh]⟩, ⟨0, M.hNv⟩) h1 w).1 pt := by
  intro M
  let i0 : Fin M.Nx := ⟨0, M.hNx⟩
  let i1 : Fin M.Nx := ⟨1, by simp [M, twoSpeciesWitnessMesh]⟩
  let j0 : Fin M.Nv := ⟨0, M.hNv⟩
  let p0 : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 3 :=
    ⟨fun p ↦ p 0, coord_mem_polyFunSubmodule_euc2_three 0⟩
  let p1 : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 3 :=
    ⟨fun _ ↦ 5, FiniteElement.const_mem_polyFunSubmodule 3 5⟩ - p0
  let P : Fin M.Nx × Fin M.Nv → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 3 :=
    fun κ ↦ if κ.1 = i0 then p0 else p1
  let w : brokenDGSpace M 0 3 :=
    FiniteElement.assembleBrokenPoly volume 3 (M.cellRect 0)
      (M.measurableSet_cellRect 0) (M.pairwise_aedisjoint_cellRect 0) P
  let h0 := M.cellRect_nonempty_interior 0 (i0, j0)
  let h1 := M.cellRect_nonempty_interior 0 (i1, j0)
  have hi1_ne : i1 ≠ i0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [i0, i1] at hv
  refine ⟨w, h0, h1, ?_, ?_, ?_⟩
  · rw [FiniteElement.cellPolyRep_assembleBrokenPoly]
    have hP : P (i0, j0) = p0 := by simp [P]
    rw [hP]
    change (WithLp.toLp 2 ![(2 : ℝ), -3] : EuclideanSpace ℝ (Fin 2)) 0 = 2
    rfl
  · rw [FiniteElement.cellPolyRep_assembleBrokenPoly]
    have hP : P (i1, j0) = p1 := by simp [P, hi1_ne]
    rw [hP]
    change (5 : ℝ) - 2 = 3
    norm_num
  · rw [FiniteElement.cellPolyRep_assembleBrokenPoly, FiniteElement.cellPolyRep_assembleBrokenPoly]
    have hP0 : P (i0, j0) = p0 := by simp [P]
    have hP1 : P (i1, j0) = p1 := by simp [P, hi1_ne]
    rw [hP0, hP1]
    change (2 : ℝ) ≠ 5 - 2
    norm_num

/-- **Non-degenerate cubic moment witness**: evaluating `dgMoments_deg3_eq` on
`twoSpeciesWitnessMesh` (species 0, `vMin = -6, vMax = 6, Nv = 2`, so `dv = 6`, `vCenter = ±3`)
with nonzero modes `Q j 0 = 1`, `Q j 2 = 1`, `Q j 5 = 1` gives `dgMomentRho 0 = 12`,
`dgMomentRhoU 0 = 12 * √3`, and `dgMomentEnergy 0 = 72 + 36 / √5`. -/
theorem exists_dgMoments_deg3_witness :
    let M := twoSpeciesWitnessMesh
    let Q : Fin M.Nv → MultiIdx2D 3 → ℝ :=
      fun _ p ↦ if p = basisIdx3Equiv 0 ∨ p = basisIdx3Equiv 2 ∨ p = basisIdx3Equiv 5 then 1 else 0
    dgMomentRho M 0 Q 0 = 12 ∧
      dgMomentRhoU M 0 Q 0 = 12 * Real.sqrt 3 ∧
      dgMomentEnergy M 0 Q 0 = 72 + 36 / Real.sqrt 5 := by
  intro M Q
  obtain ⟨⟨hrho, _⟩, ⟨hrhou, _⟩, ⟨henergy, _⟩⟩ := dgMoments_deg3_eq M 0 Q
  have hNv : M.Nv = 2 := rfl
  let j0 : Fin M.Nv := ⟨0, M.hNv⟩
  let j1 : Fin M.Nv := ⟨1, by omega⟩
  have hdv : M.dv 0 = 6 := by
    change ((![(6 : ℝ), 4] 0) - (![(-6 : ℝ), -4] 0)) / (2 : ℕ) = 6
    norm_num
  have hv0 : M.vCenter 0 j0 = -3 := by
    rw [PhaseMesh1D1V.vCenter_def, hdv]
    change (![(-6 : ℝ), -4] 0) + (((0 : ℕ) : ℝ) + 1 / 2) * 6 = -3
    norm_num
  have hv1 : M.vCenter 0 j1 = 3 := by
    rw [PhaseMesh1D1V.vCenter_def, hdv]
    change (![(-6 : ℝ), -4] 0) + (((1 : ℕ) : ℝ) + 1 / 2) * 6 = 3
    norm_num
  have hsum_nv : ∀ f : Fin M.Nv → ℝ, (∑ j : Fin M.Nv, f j) = f j0 + f j1 := by
    intro f
    have he := Fintype.sum_equiv (finCongr hNv) f (fun k ↦ f (finCongr hNv |>.symm k))
      (fun j ↦ by simp)
    rw [he, Fin.sum_univ_two]
    rfl
  have hM0_0 : momentSum0 M 0 Q (basisIdx3Equiv 0) = 12 := by
    rw [momentSum0_def, hsum_nv, hdv]
    simp [Q]
    norm_num
  have hM0_2 : momentSum0 M 0 Q (basisIdx3Equiv 2) = 12 := by
    rw [momentSum0_def, hsum_nv, hdv]
    simp [Q]
    norm_num
  have hM0_5 : momentSum0 M 0 Q (basisIdx3Equiv 5) = 12 := by
    rw [momentSum0_def, hsum_nv, hdv]
    simp [Q]
    norm_num
  have hM1_0 : momentSum1 M 0 Q (basisIdx3Equiv 0) = 0 := by
    rw [momentSum1_def, hsum_nv, hdv, hv0, hv1]
    simp [Q]
  have hM1_2 : momentSum1 M 0 Q (basisIdx3Equiv 2) = 0 := by
    rw [momentSum1_def, hsum_nv, hdv, hv0, hv1]
    simp [Q]
  have hM2_0 : momentSum2 M 0 Q (basisIdx3Equiv 0) = 72 := by
    rw [momentSum2_def, hsum_nv, hdv, hv0, hv1]
    simp [Q]
    norm_num
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  have h3sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [hrho, hM0_0]
  · rw [hrhou, hM1_0, hM0_2, hdv]
    field_simp [h3]
    linarith [h3sq]
  · rw [henergy, hM2_0, hM1_2, hM0_5, hdv]
    field_simp [h5]
    ring

end Witnesses

end Papers.arxiv_2609_32206

end
