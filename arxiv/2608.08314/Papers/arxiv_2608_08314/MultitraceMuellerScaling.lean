module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chien V. Le and Kristof Cools,
   "Suppressing Low-Frequency Cancellation Errors in Far-Field Computation with the MFIE,
   Müller, and Multitrace Müller Integral Equations", arXiv:2608.08314 (v1),
   https://arxiv.org/abs/2608.08314. Original paper copyright (c) 2026 Chien V. Le and Kristof
   Cools, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.BoundaryElement.BlockConditioning
public import PaperLib.NumericalAnalysis.BoundaryElement.BlockScaling
public import PaperLib.NumericalAnalysis.BoundaryElement.BlockVectorScaling
public import PaperLib.NumericalAnalysis.BoundaryElement.QuasiHelmholtzProjector
public import PaperLib.NumericalAnalysis.BoundaryElement.SurfaceMeshExt
public import Papers.arxiv_2608_08314.FarField
public import Papers.arxiv_2608_08314.MFIE
public import Papers.arxiv_2608_08314.MFIEScaling
public import Papers.arxiv_2608_08314.Mueller
public import Papers.arxiv_2608_08314.MuellerScaling
public import Papers.arxiv_2608_08314.MultitraceMueller

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Stabilized Multitrace Müller Scaling, Conditioning, Far Field, and Joint Witnesses

Formalization under standard Lean axioms of the low-frequency scaling, conditioning convergence,
and discrete stabilized far-field equivalence for the stabilized multitrace Müller formulation
(Section IV, lines 616–636 of `arXiv:2608.08314v1`), together with joint non-vacuity witnesses on
`octahedronMesh` ($g = 0$) and `torus7Mesh` ($g = 1$).

## Main declarations

* Multitrace Helmholtz basis transforms: `mtMuellerHelmholtzBasis`,
  `mtMuellerHelmholtzBasisInv`, `mtMuellerDualHelmholtzBasis`, `mtMuellerDualHelmholtzBasisInv`,
  `mtMuellerReorderedDualHelmholtzBasis`, `mtMuellerReorderedDualHelmholtzBasisInv`, and their
  two-sided inverse identities.
* Full $(j, k)$ $6 \times 6$ subdomain block scaling of `stabilizedMTMuellerMatrix`:
  `hasBlockScaling2x3_stabilizedMTMueller_literalDual`,
  `hasBlockScaling2x3_stabilizedMTMueller_reorderedDual`,
  `hasBlockScaling2x3_stabilizedMTMueller_uniform_literalDual`.
* Balanced excitation scaling, conditioning convergence, and discrete far field:
  `hasVecScaling2x3_stabilizedMTMuellerRhs_literalDual`,
  `tendsto_l2CondNumber_stabilizedMTMueller`, `discreteStabilizedMTMuellerFarField`,
  `discreteStabilizedMTMuellerFarField_eq_unextracted`.
* Joint non-vacuity witnesses: `exists_jointWitness_stabilizedMFIE_octahedronMesh`,
  `exists_jointWitness_stabilizedMueller_torus7Mesh`,
  `exists_jointWitness_stabilizedMTMueller_octahedron_torus7`.

## Source correspondence

* `arXiv_qHP_MFIE_Mueller.tex` (Section IV,
  , lines 616–636).
-/

public section

namespace Papers.arxiv_2608_08314

open Asymptotics BoundaryElement Filter MeasureTheory Set
open scoped Matrix Topology

/-! ### Multitrace Discrete Helmholtz Basis Transforms -/

section MTHelmholtzBases

/-- Block-diagonal multitrace primal discrete RWG Helmholtz basis transformation
$\mathbb{D} = \mathrm{diag}(\mathbf{D}_k)_{k \in \iota}$. -/
noncomputable def mtMuellerHelmholtzBasis {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (f₀ : ∀ k, (M k).F) (v₀ : ∀ k, (M k).V)
    (bH : ∀ k, Module.Basis (Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace)) ℝ
      (M k).quasiHarmonicSubspace) :
    Matrix (MTTrialIdx M) (MTHelmholtzIdx M f₀ v₀) ℂ :=
  mtDiag (fun k ↦ muellerHelmholtzBasis (M k) (f₀ k) (v₀ k) (bH k))

/-- Definitional expansion of `mtMuellerHelmholtzBasis`. -/
lemma mtMuellerHelmholtzBasis_def {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (f₀ : ∀ k, (M k).F) (v₀ : ∀ k, (M k).V)
    (bH : ∀ k, Module.Basis (Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace)) ℝ
      (M k).quasiHarmonicSubspace) :
    mtMuellerHelmholtzBasis M f₀ v₀ bH =
      mtDiag (fun k ↦ muellerHelmholtzBasis (M k) (f₀ k) (v₀ k) (bH k)) := by rfl

/-- Block-diagonal inverse multitrace primal Helmholtz basis transformation
$\mathbb{D}^{-1} = \mathrm{diag}(\mathbf{D}_k^{-1})_{k \in \iota}$. -/
noncomputable def mtMuellerHelmholtzBasisInv {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (f₀ : ∀ k, (M k).F) (v₀ : ∀ k, (M k).V)
    (bH : ∀ k, Module.Basis (Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace)) ℝ
      (M k).quasiHarmonicSubspace) :
    Matrix (MTHelmholtzIdx M f₀ v₀) (MTTrialIdx M) ℂ :=
  mtDiag (fun k ↦ muellerHelmholtzBasisInv (M k) (f₀ k) (v₀ k) (bH k))

/-- Definitional expansion of `mtMuellerHelmholtzBasisInv`. -/
lemma mtMuellerHelmholtzBasisInv_def {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (f₀ : ∀ k, (M k).F) (v₀ : ∀ k, (M k).V)
    (bH : ∀ k, Module.Basis (Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace)) ℝ
      (M k).quasiHarmonicSubspace) :
    mtMuellerHelmholtzBasisInv M f₀ v₀ bH =
      mtDiag (fun k ↦ muellerHelmholtzBasisInv (M k) (f₀ k) (v₀ k) (bH k)) := by rfl

/-- Block-diagonal multitrace literal dual BC Helmholtz basis transformation
$\widetilde{\mathbb{D}} = \mathrm{diag}(\widetilde{\mathbf{D}}_k)_{k \in \iota}$. -/
noncomputable def mtMuellerDualHelmholtzBasis {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (f₀ : ∀ k, (M k).F) (v₀ : ∀ k, (M k).V)
    (bH : ∀ k, Module.Basis (Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace)) ℝ
      (M k).quasiHarmonicSubspace) :
    Matrix (MTTrialIdx M) (MTDualHelmholtzIdx M f₀ v₀) ℂ :=
  mtDiag (fun k ↦ muellerDualHelmholtzBasis (M k) (f₀ k) (v₀ k) (bH k))

/-- Definitional expansion of `mtMuellerDualHelmholtzBasis`. -/
lemma mtMuellerDualHelmholtzBasis_def {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (f₀ : ∀ k, (M k).F) (v₀ : ∀ k, (M k).V)
    (bH : ∀ k, Module.Basis (Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace)) ℝ
      (M k).quasiHarmonicSubspace) :
    mtMuellerDualHelmholtzBasis M f₀ v₀ bH =
      mtDiag (fun k ↦ muellerDualHelmholtzBasis (M k) (f₀ k) (v₀ k) (bH k)) := by rfl

/-- Block-diagonal inverse multitrace literal dual BC Helmholtz basis transformation. -/
noncomputable def mtMuellerDualHelmholtzBasisInv {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (f₀ : ∀ k, (M k).F) (v₀ : ∀ k, (M k).V)
    (bH : ∀ k, Module.Basis (Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace)) ℝ
      (M k).quasiHarmonicSubspace) :
    Matrix (MTDualHelmholtzIdx M f₀ v₀) (MTTrialIdx M) ℂ :=
  mtDiag (fun k ↦ muellerDualHelmholtzBasisInv (M k) (f₀ k) (v₀ k) (bH k))

/-- Definitional expansion of `mtMuellerDualHelmholtzBasisInv`. -/
lemma mtMuellerDualHelmholtzBasisInv_def {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (f₀ : ∀ k, (M k).F) (v₀ : ∀ k, (M k).V)
    (bH : ∀ k, Module.Basis (Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace)) ℝ
      (M k).quasiHarmonicSubspace) :
    mtMuellerDualHelmholtzBasisInv M f₀ v₀ bH =
      mtDiag (fun k ↦ muellerDualHelmholtzBasisInv (M k) (f₀ k) (v₀ k) (bH k)) := by rfl

/-- Block-diagonal multitrace reordered dual BC Helmholtz basis transformation
$\widetilde{\mathbb{D}}_{\mathrm{ord}} =
\mathrm{diag}(\widetilde{\mathbf{D}}_{\mathrm{ord}, k})_{k \in \iota}$. -/
noncomputable def mtMuellerReorderedDualHelmholtzBasis {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (f₀ : ∀ k, (M k).F) (v₀ : ∀ k, (M k).V)
    (bH : ∀ k, Module.Basis (Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace)) ℝ
      (M k).quasiHarmonicSubspace) :
    Matrix (MTTrialIdx M) (MTHelmholtzIdx M f₀ v₀) ℂ :=
  mtDiag (fun k ↦ muellerReorderedDualHelmholtzBasis (M k) (f₀ k) (v₀ k) (bH k))

/-- Definitional expansion of `mtMuellerReorderedDualHelmholtzBasis`. -/
lemma mtMuellerReorderedDualHelmholtzBasis_def {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (f₀ : ∀ k, (M k).F) (v₀ : ∀ k, (M k).V)
    (bH : ∀ k, Module.Basis (Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace)) ℝ
      (M k).quasiHarmonicSubspace) :
    mtMuellerReorderedDualHelmholtzBasis M f₀ v₀ bH =
      mtDiag (fun k ↦ muellerReorderedDualHelmholtzBasis (M k) (f₀ k) (v₀ k) (bH k)) := by rfl

/-- Block-diagonal inverse multitrace reordered dual BC Helmholtz basis transformation. -/
noncomputable def mtMuellerReorderedDualHelmholtzBasisInv {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (f₀ : ∀ k, (M k).F) (v₀ : ∀ k, (M k).V)
    (bH : ∀ k, Module.Basis (Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace)) ℝ
      (M k).quasiHarmonicSubspace) :
    Matrix (MTHelmholtzIdx M f₀ v₀) (MTTrialIdx M) ℂ :=
  mtDiag (fun k ↦ muellerReorderedDualHelmholtzBasisInv (M k) (f₀ k) (v₀ k) (bH k))

/-- Definitional expansion of `mtMuellerReorderedDualHelmholtzBasisInv`. -/
lemma mtMuellerReorderedDualHelmholtzBasisInv_def {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (f₀ : ∀ k, (M k).F) (v₀ : ∀ k, (M k).V)
    (bH : ∀ k, Module.Basis (Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace)) ℝ
      (M k).quasiHarmonicSubspace) :
    mtMuellerReorderedDualHelmholtzBasisInv M f₀ v₀ bH =
      mtDiag (fun k ↦ muellerReorderedDualHelmholtzBasisInv (M k) (f₀ k) (v₀ k) (bH k)) := by
  rfl

/-- Right-inverse identity $\mathbb{D} \mathbb{D}^{-1} = \mathbb{I}$. -/
theorem mtMuellerHelmholtzBasis_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (f₀ : ∀ k, (M k).F) (v₀ : ∀ k, (M k).V)
    (bH : ∀ k, Module.Basis (Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace)) ℝ
      (M k).quasiHarmonicSubspace) :
    mtMuellerHelmholtzBasis M f₀ v₀ bH * mtMuellerHelmholtzBasisInv M f₀ v₀ bH = 1 := by
  rw [mtMuellerHelmholtzBasis_def, mtMuellerHelmholtzBasisInv_def, mtDiag_mul_mtDiag]
  simp_rw [muellerHelmholtzBasis_mul_inv]; exact mtDiag_one

/-- Left-inverse identity $\mathbb{D}^{-1} \mathbb{D} = \mathbb{I}$. -/
theorem mtMuellerHelmholtzBasisInv_mul_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (f₀ : ∀ k, (M k).F) (v₀ : ∀ k, (M k).V)
    (bH : ∀ k, Module.Basis (Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace)) ℝ
      (M k).quasiHarmonicSubspace) :
    mtMuellerHelmholtzBasisInv M f₀ v₀ bH * mtMuellerHelmholtzBasis M f₀ v₀ bH = 1 := by
  rw [mtMuellerHelmholtzBasisInv_def, mtMuellerHelmholtzBasis_def, mtDiag_mul_mtDiag]
  simp_rw [muellerHelmholtzBasisInv_mul_matrix]; exact mtDiag_one

/-- Right-inverse identity $\widetilde{\mathbb{D}} \widetilde{\mathbb{D}}^{-1} = \mathbb{I}$. -/
theorem mtMuellerDualHelmholtzBasis_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (f₀ : ∀ k, (M k).F) (v₀ : ∀ k, (M k).V)
    (bH : ∀ k, Module.Basis (Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace)) ℝ
      (M k).quasiHarmonicSubspace) :
    mtMuellerDualHelmholtzBasis M f₀ v₀ bH * mtMuellerDualHelmholtzBasisInv M f₀ v₀ bH = 1 := by
  rw [mtMuellerDualHelmholtzBasis_def, mtMuellerDualHelmholtzBasisInv_def, mtDiag_mul_mtDiag]
  simp_rw [muellerDualHelmholtzBasis_mul_inv]; exact mtDiag_one

/-- Left-inverse identity $\widetilde{\mathbb{D}}^{-1} \widetilde{\mathbb{D}} = \mathbb{I}$. -/
theorem mtMuellerDualHelmholtzBasisInv_mul_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (f₀ : ∀ k, (M k).F) (v₀ : ∀ k, (M k).V)
    (bH : ∀ k, Module.Basis (Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace)) ℝ
      (M k).quasiHarmonicSubspace) :
    mtMuellerDualHelmholtzBasisInv M f₀ v₀ bH * mtMuellerDualHelmholtzBasis M f₀ v₀ bH = 1 := by
  rw [mtMuellerDualHelmholtzBasisInv_def, mtMuellerDualHelmholtzBasis_def, mtDiag_mul_mtDiag]
  simp_rw [muellerDualHelmholtzBasisInv_mul_matrix]; exact mtDiag_one

/-- Right-inverse identity
$\widetilde{\mathbb{D}}_{\mathrm{ord}} \widetilde{\mathbb{D}}_{\mathrm{ord}}^{-1} = \mathbb{I}$. -/
theorem mtMuellerReorderedDualHelmholtzBasis_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (f₀ : ∀ k, (M k).F) (v₀ : ∀ k, (M k).V)
    (bH : ∀ k, Module.Basis (Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace)) ℝ
      (M k).quasiHarmonicSubspace) :
    mtMuellerReorderedDualHelmholtzBasis M f₀ v₀ bH *
      mtMuellerReorderedDualHelmholtzBasisInv M f₀ v₀ bH = 1 := by
  rw [mtMuellerReorderedDualHelmholtzBasis_def, mtMuellerReorderedDualHelmholtzBasisInv_def,
    mtDiag_mul_mtDiag]
  simp_rw [muellerReorderedDualHelmholtzBasis_mul_inv]; exact mtDiag_one

/-- Left-inverse identity
$\widetilde{\mathbb{D}}_{\mathrm{ord}}^{-1} \widetilde{\mathbb{D}}_{\mathrm{ord}} = \mathbb{I}$. -/
theorem mtMuellerReorderedDualHelmholtzBasisInv_mul_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (f₀ : ∀ k, (M k).F) (v₀ : ∀ k, (M k).V)
    (bH : ∀ k, Module.Basis (Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace)) ℝ
      (M k).quasiHarmonicSubspace) :
    mtMuellerReorderedDualHelmholtzBasisInv M f₀ v₀ bH *
      mtMuellerReorderedDualHelmholtzBasis M f₀ v₀ bH = 1 := by
  rw [mtMuellerReorderedDualHelmholtzBasisInv_def, mtMuellerReorderedDualHelmholtzBasis_def,
    mtDiag_mul_mtDiag]
  simp_rw [muellerReorderedDualHelmholtzBasisInv_mul_matrix]; exact mtDiag_one

private lemma mtDiag_transpose {ι : Type*} [DecidableEq ι] {α β : ι → Type*}
    (B : ∀ k : ι, Matrix (α k) (β k) ℂ) : (mtDiag B)ᵀ = mtDiag (fun k ↦ (B k)ᵀ) := by
  ext ⟨j, r⟩ ⟨k, c⟩
  by_cases h : j = k
  · subst h; simp
  · rw [Matrix.transpose_apply, mtDiag_apply_ne B (Ne.symm h), mtDiag_apply_ne _ h]

/-- Subdomain $(j, k)$ block of $\widetilde{\mathbb{D}}^\top A \mathbb{D}$. -/
theorem mtBlock_dualHelmholtz_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (f₀ : ∀ k, (M k).F) (v₀ : ∀ k, (M k).V)
    (bH : ∀ k, Module.Basis (Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace)) ℝ
      (M k).quasiHarmonicSubspace)
    (A : Matrix (MTTrialIdx M) (MTTrialIdx M) ℂ) (j k : ι) :
    mtBlock ((mtMuellerDualHelmholtzBasis M f₀ v₀ bH)ᵀ * A *
        mtMuellerHelmholtzBasis M f₀ v₀ bH) j k =
      (muellerDualHelmholtzBasis (M j) (f₀ j) (v₀ j) (bH j))ᵀ * mtBlock A j k *
        muellerHelmholtzBasis (M k) (f₀ k) (v₀ k) (bH k) := by
  rw [mtMuellerDualHelmholtzBasis_def, mtDiag_transpose, mtMuellerHelmholtzBasis_def,
    mtBlock_mul_mtDiag, mtBlock_mtDiag_mul]

/-- Subdomain $(j, k)$ block of $\widetilde{\mathbb{D}}_{\mathrm{ord}}^\top A \mathbb{D}$. -/
theorem mtBlock_reorderedDualHelmholtz_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (f₀ : ∀ k, (M k).F) (v₀ : ∀ k, (M k).V)
    (bH : ∀ k, Module.Basis (Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace)) ℝ
      (M k).quasiHarmonicSubspace)
    (A : Matrix (MTTrialIdx M) (MTTrialIdx M) ℂ) (j k : ι) :
    mtBlock ((mtMuellerReorderedDualHelmholtzBasis M f₀ v₀ bH)ᵀ * A *
        mtMuellerHelmholtzBasis M f₀ v₀ bH) j k =
      (muellerReorderedDualHelmholtzBasis (M j) (f₀ j) (v₀ j) (bH j))ᵀ * mtBlock A j k *
        muellerHelmholtzBasis (M k) (f₀ k) (v₀ k) (bH k) := by
  rw [mtMuellerReorderedDualHelmholtzBasis_def, mtDiag_transpose, mtMuellerHelmholtzBasis_def,
    mtBlock_mul_mtDiag, mtBlock_mtDiag_mul]

/-- Subdomain $(j, k)$ block of the Helmholtz-coordinate stabilized multitrace Müller matrix
$\mathbb{D}^{-1} \mathbb{P}(\omega)^{-1} \mathbb{G}^{-1} \mathbb{M} \mathbb{P}(\omega)
\mathbb{D}$. -/
theorem mtBlock_helmholtz_stabilizedMTMuellerMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (f₀ : ∀ k, (M k).F) (v₀ : ∀ k, (M k).V)
    (bH : ∀ k, Module.Basis (Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace)) ℝ
      (M k).quasiHarmonicSubspace)
    {cLoc dLoc : ι → ℝ} {ω : ℝ} (hc : ∀ k, cLoc k ≠ 0) (hd : ∀ k, dLoc k ≠ 0) (hω : ω ≠ 0)
    {G : ∀ k : ι, Matrix (M k).E (M k).E ℂ} (hG : ∀ k, IsUnit (G k))
    (Msys : Matrix (MTTrialIdx M) (MTTrialIdx M) ℂ) (j k : ι) :
    mtBlock (mtMuellerHelmholtzBasisInv M f₀ v₀ bH *
        stabilizedMTMuellerMatrix M cLoc dLoc ω G Msys *
        mtMuellerHelmholtzBasis M f₀ v₀ bH) j k =
      muellerHelmholtzBasisInv (M j) (f₀ j) (v₀ j) (bH j) *
        (muellerRescaling (M j) (cLoc j) (dLoc j) ω)⁻¹ * (muellerGramMatrix (G j))⁻¹ *
        mtBlock Msys j k * muellerRescaling (M k) (cLoc k) (dLoc k) ω *
        muellerHelmholtzBasis (M k) (f₀ k) (v₀ k) (bH k) := by
  rw [mtMuellerHelmholtzBasisInv_def, mtMuellerHelmholtzBasis_def, mtBlock_mul_mtDiag,
    mtBlock_mtDiag_mul, mtBlock_stabilizedMTMuellerMatrix M hc hd hω hG Msys j k]
  simp only [Matrix.mul_assoc]

end MTHelmholtzBases

/-! ### Full `(j, k)` $6 \times 6$ Block Scaling of Stabilized MT-Müller (`§IV`) -/

section MTMuellerBlockScaling

private noncomputable def mtRightRescalingFactor (c d : ℝ) (_ : Fin 2) (i : Fin 3) (ω : ℝ) :
    ℂ :=
  match i with | 0 => Complex.I * (ω : ℂ) * (c : ℂ)⁻¹ * (d : ℂ) | 1 => 1 | 2 => 1

private noncomputable def mtInvRightRescalingFactor (c d : ℝ) (_ : Fin 2) (i : Fin 3) (ω : ℝ) :
    ℂ :=
  match i with | 0 => (Complex.I * (ω : ℂ) * (c : ℂ)⁻¹ * (d : ℂ))⁻¹ | 1 => 1 | 2 => 1

private lemma mtOne_isBigO_zpow_zero :
    (fun _ : ℝ ↦ (1 : ℂ)) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω : ℝ ↦ ω ^ (0 : ℤ) :=
  Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun _ ↦ by simp)

private lemma mtRightRescaling_diag_exponents (c d : ℝ) (r : Fin 2) (i : Fin 3) :
    mtRightRescalingFactor c d r i =O[nhdsWithin 0 (Set.Ioi 0)]
      fun ω : ℝ ↦ ω ^ (match i with | 0 => (1 : ℤ) | 1 => 0 | 2 => 0) := by
  fin_cases i
  · change (fun ω : ℝ ↦ Complex.I * (ω : ℂ) * (c : ℂ)⁻¹ * (d : ℂ)) =O[_] fun ω ↦ ω ^ (1 : ℤ)
    refine Asymptotics.IsBigO.of_bound (|c⁻¹ * d|) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [zpow_one, Real.norm_eq_abs, Complex.norm_mul, Complex.norm_mul, Complex.norm_mul,
      Complex.norm_I, one_mul, norm_inv, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, ← abs_inv, abs_mul c⁻¹ d]
    exact le_of_eq (by ring)
  · exact mtOne_isBigO_zpow_zero
  · exact mtOne_isBigO_zpow_zero

private lemma mtInvRightRescaling_diag_exponents {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (r : Fin 2) (i : Fin 3) :
    mtInvRightRescalingFactor c d r i =O[nhdsWithin 0 (Set.Ioi 0)]
      fun ω : ℝ ↦ ω ^ (match i with | 0 => (-1 : ℤ) | 1 => 0 | 2 => 0) := by
  fin_cases i
  · change (fun ω : ℝ ↦ (Complex.I * (ω : ℂ) * (c : ℂ)⁻¹ * (d : ℂ))⁻¹) =O[_]
      fun ω ↦ ω ^ (-1 : ℤ)
    refine Asymptotics.IsBigO.of_bound (c * d⁻¹) ?_
    filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
    rw [zpow_neg_one, Real.norm_of_nonneg (inv_nonneg.mpr hω.le), norm_inv, Complex.norm_mul,
      Complex.norm_mul, Complex.norm_mul, Complex.norm_I, one_mul, norm_inv, Complex.norm_real,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hω.le,
      Real.norm_of_nonneg hc.le, Real.norm_of_nonneg hd.le]
    exact le_of_eq (by field_simp [hc.ne', hd.ne', hω.ne'])
  · exact mtOne_isBigO_zpow_zero
  · exact mtOne_isBigO_zpow_zero

private lemma mtHasBlockScaling2x3_congr_eventuallyEq {α₁ α₂ α₃ β₁ β₂ β₃ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype β₁] [Fintype β₂] [Fintype β₃]
    {A B : ℝ → Matrix ((α₁ ⊕ α₂ ⊕ α₃) ⊕ (α₁ ⊕ α₂ ⊕ α₃))
      ((β₁ ⊕ β₂ ⊕ β₃) ⊕ (β₁ ⊕ β₂ ⊕ β₃)) ℂ} {p : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℤ}
    (hA : HasBlockScaling2x3 A p) (heq : ∀ᶠ ω in nhdsWithin (0 : ℝ) (Set.Ioi 0), A ω = B ω) :
    HasBlockScaling2x3 B p := by
  rw [hasBlockScaling2x3_iff] at hA ⊢; intro r c; rw [hasBlockScaling3_iff]; intro i j
  exact ((hasBlockScaling3_iff _ _).mp (hA r c) i j).congr'
    (heq.mono fun ω hω ↦ by dsimp only; rw [hω]) Filter.EventuallyEq.rfl

private lemma mtStabilized_of_left_transformed {ι γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    (M : ι → ClosedOrientableSurfaceMesh) (f₀ : ∀ k, (M k).F) (v₀ : ∀ k, (M k).V)
    (bH : ∀ k, Module.Basis (Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace)) ℝ
      (M k).quasiHarmonicSubspace)
    {cLoc dLoc : ι → ℝ} (hc : ∀ k, 0 < cLoc k) (hd : ∀ k, 0 < dLoc k)
    {G : ∀ k : ι, Matrix (M k).E (M k).E ℂ} (hG : ∀ k, IsUnit (G k))
    (Msys : ℝ → Matrix (MTTrialIdx M) (MTTrialIdx M) ℂ) (j k : ι)
    (Dtildej : Matrix (M j).E γ ℂ) (DtildeInvj : Matrix γ (M j).E ℂ)
    (hDtildej : Dtildej * DtildeInvj = 1) {p2 : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℤ}
    (hp2 : ∀ r c a b, muellerTransformedExponents r c a b ≤ p2 r c a b)
    (h2 : HasBlockScaling2x3 (fun ω ↦
      Matrix.fromBlocks (helmholtzBasisInvComplex (M j) (f₀ j) (v₀ j) (bH j) * (G j)⁻¹ *
        DtildeInvjᵀ) 0 0 (helmholtzBasisInvComplex (M j) (f₀ j) (v₀ j) (bH j) * (G j)⁻¹ *
        DtildeInvjᵀ) * (((Matrix.fromBlocks Dtildej 0 0 Dtildej)ᵀ * mtBlock (Msys ω) j k *
        muellerHelmholtzBasis (M k) (f₀ k) (v₀ k) (bH k)) *
        blockDiag2x3 (α₁ := {f : (M k).F // f ≠ f₀ k})
          (α₂ := Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace))
          (α₃ := {v : (M k).V // v ≠ v₀ k})
          (fun r i ↦ mtRightRescalingFactor (cLoc k) (dLoc k) r i ω))) p2) :
    HasBlockScaling2x3
      (fun ω ↦ mtBlock (mtMuellerHelmholtzBasisInv M f₀ v₀ bH *
        stabilizedMTMuellerMatrix M cLoc dLoc ω G (Msys ω) *
        mtMuellerHelmholtzBasis M f₀ v₀ bH) j k)
      muellerStabilizedExponents := by
  have htr : HasBlockScaling2x3 (fun ω ↦
      muellerHelmholtzBasisInv (M j) (f₀ j) (v₀ j) (bH j) * (muellerGramMatrix (G j))⁻¹ *
        mtBlock (Msys ω) j k * muellerRescaling (M k) (cLoc k) (dLoc k) ω *
        muellerHelmholtzBasis (M k) (f₀ k) (v₀ k) (bH k)) p2 :=
    mtHasBlockScaling2x3_congr_eventuallyEq h2 <| Filter.Eventually.of_forall fun ω ↦ by
      let Bj := Matrix.fromBlocks Dtildej 0 0 Dtildej
      let Binvj := Matrix.fromBlocks DtildeInvj 0 0 DtildeInvj
      have hBj : Bj * Binvj = 1 := by
        rw [Matrix.fromBlocks_multiply]; simp [hDtildej, Matrix.fromBlocks_one]
      have hL : Matrix.fromBlocks
            (helmholtzBasisInvComplex (M j) (f₀ j) (v₀ j) (bH j) * (G j)⁻¹ * DtildeInvjᵀ) 0 0
            (helmholtzBasisInvComplex (M j) (f₀ j) (v₀ j) (bH j) * (G j)⁻¹ * DtildeInvjᵀ) =
          muellerHelmholtzBasisInv (M j) (f₀ j) (v₀ j) (bH j) * (muellerGramMatrix (G j))⁻¹ *
            Binvjᵀ := by
        rw [inv_muellerGramMatrix (hG j), muellerHelmholtzBasisInv_def, muellerGramMatrix_def,
          Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
          Matrix.fromBlocks_multiply]; simp
      have hPk : blockDiag2x3 (α₁ := {f : (M k).F // f ≠ f₀ k})
            (α₂ := Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace))
            (α₃ := {v : (M k).V // v ≠ v₀ k})
            (fun r i ↦ mtRightRescalingFactor (cLoc k) (dLoc k) r i ω) =
          muellerHelmholtzBasisInv (M k) (f₀ k) (v₀ k) (bH k) *
            muellerRescaling (M k) (cLoc k) (dLoc k) ω *
            muellerHelmholtzBasis (M k) (f₀ k) (v₀ k) (bH k) :=
        (muellerHelmholtzBasisInv_mul_muellerRescaling_mul (M k) (f₀ k) (v₀ k) (bH k)
          (cLoc k) (dLoc k) ω).symm
      rw [hL, hPk]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Binvjᵀ, ← Matrix.transpose_mul, hBj, Matrix.transpose_one,
        Matrix.one_mul, ← Matrix.mul_assoc (muellerHelmholtzBasis (M k) (f₀ k) (v₀ k) (bH k)),
        muellerHelmholtzBasis_mul_inv, Matrix.one_mul]
  have hleft : HasBlockScaling2x3 (fun ω ↦
      muellerHelmholtzBasisInv (M j) (f₀ j) (v₀ j) (bH j) *
        (muellerRescaling (M j) (cLoc j) (dLoc j) ω)⁻¹ * (muellerGramMatrix (G j))⁻¹ *
        mtBlock (Msys ω) j k * muellerRescaling (M k) (cLoc k) (dLoc k) ω *
        muellerHelmholtzBasis (M k) (f₀ k) (v₀ k) (bH k))
      (fun r c i a ↦ (match i with | 0 => (-1 : ℤ) | 1 => 0 | 2 => 0) +
        muellerTransformedExponents r c i a) := by
    refine mtHasBlockScaling2x3_congr_eventuallyEq
      ((htr.mono hp2).blockDiag2x3_mul (mtInvRightRescaling_diag_exponents (hc j) (hd j))) ?_
    filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
    have hPjInv : blockDiag2x3 (α₁ := {f : (M j).F // f ≠ f₀ j})
          (α₂ := Fin (Module.finrank ℝ (M j).quasiHarmonicSubspace))
          (α₃ := {v : (M j).V // v ≠ v₀ j})
          (fun r i ↦ mtInvRightRescalingFactor (cLoc j) (dLoc j) r i ω) =
        muellerHelmholtzBasisInv (M j) (f₀ j) (v₀ j) (bH j) *
          (muellerRescaling (M j) (cLoc j) (dLoc j) ω)⁻¹ *
          muellerHelmholtzBasis (M j) (f₀ j) (v₀ j) (bH j) :=
      (muellerHelmholtzBasisInv_mul_inv_muellerRescaling_mul (M j) (f₀ j) (v₀ j) (bH j)
        (hc j).ne' (hd j).ne' hω.ne').symm
    rw [hPjInv]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (muellerHelmholtzBasis (M j) (f₀ j) (v₀ j) (bH j)),
      muellerHelmholtzBasis_mul_inv, Matrix.one_mul]
  refine mtHasBlockScaling2x3_congr_eventuallyEq (hleft.mono fun r c a b ↦ ?_) ?_
  · by_cases hrc : r = c <;> fin_cases a <;> fin_cases b <;>
      simp [hrc, muellerTransformedExponents_apply, mfieTransformedExponents_apply,
        muellerStabilizedExponents_apply, mfieStabilizedExponents_apply]
  · filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
    rw [mtBlock_helmholtz_stabilizedMTMuellerMatrix M f₀ v₀ bH (fun l ↦ (hc l).ne')
      (fun l ↦ (hd l).ne') hω.ne' hG (Msys ω) j k]

/-- Full $(j, k)$ $6 \times 6$ subdomain block scaling of `stabilizedMTMuellerMatrix` under the
literal dual bases
$\widetilde{\mathbb{D}} = \mathrm{diag}(\widetilde{\mathbf{D}}_k)_{k \in \iota}$, holding for
arbitrary local parameters `(cLoc, dLoc)` and every pair of subdomains `(j, k : ι)`. -/
theorem hasBlockScaling2x3_stabilizedMTMueller_literalDual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (f₀ : ∀ k, (M k).F) (v₀ : ∀ k, (M k).V)
    (bH : ∀ k, Module.Basis (Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace)) ℝ
      (M k).quasiHarmonicSubspace)
    {cLoc dLoc : ι → ℝ} (hc : ∀ k, 0 < cLoc k) (hd : ∀ k, 0 < dLoc k)
    {G : ∀ k : ι, Matrix (M k).E (M k).E ℂ} (hG : ∀ k, IsUnit (G k))
    (hanti : ∀ k, IsBlockAntiUpperTri3
      ((dualHelmholtzBasisComplex (M k) (f₀ k) (v₀ k) (bH k))ᵀ * G k *
        helmholtzBasisComplex (M k) (f₀ k) (v₀ k) (bH k)))
    (Msys : ℝ → Matrix (MTTrialIdx M) (MTTrialIdx M) ℂ)
    (hM : ∀ j k : ι, HasBlockScaling2x3
      (fun ω ↦ mtBlock ((mtMuellerDualHelmholtzBasis M f₀ v₀ bH)ᵀ * Msys ω *
        mtMuellerHelmholtzBasis M f₀ v₀ bH) j k)
      muellerUnscaledExponentsLiteralDual) :
    ∀ j k : ι, HasBlockScaling2x3
      (fun ω ↦ mtBlock (mtMuellerHelmholtzBasisInv M f₀ v₀ bH *
        stabilizedMTMuellerMatrix M cLoc dLoc ω G (Msys ω) *
        mtMuellerHelmholtzBasis M f₀ v₀ bH) j k)
      muellerStabilizedExponents := by
  intro j k
  have hL := isBlockAntiLowerTri3_invGram_literalDual (M j) (f₀ j) (v₀ j) (bH j) (hG j) (hanti j)
  let Lj := helmholtzBasisInvComplex (M j) (f₀ j) (v₀ j) (bH j) * (G j)⁻¹ *
    (dualHelmholtzBasisInvComplex (M j) (f₀ j) (v₀ j) (bH j))ᵀ
  have hMjk := hM j k
  simp_rw [mtBlock_dualHelmholtz_conj, muellerDualHelmholtzBasis_def] at hMjk
  have h00 : block300 Lj = 0 := by
    ext x y; rw [block300_apply, Matrix.zero_apply]; exact hL.apply₁₁ x y
  have h01 : block301 Lj = 0 := by
    ext x y; rw [block301_apply, Matrix.zero_apply]; exact hL.apply₁₂ x y
  have h10 : block310 Lj = 0 := by
    ext x y; rw [block310_apply, Matrix.zero_apply]; exact hL.apply₂₁ x y
  exact mtStabilized_of_left_transformed M f₀ v₀ bH hc hd hG Msys j k
    (dualHelmholtzBasisComplex (M j) (f₀ j) (v₀ j) (bH j))
    (dualHelmholtzBasisInvComplex (M j) (f₀ j) (v₀ j) (bH j))
    (dualHelmholtzBasisComplex_mul_inv (M j) (f₀ j) (v₀ j) (bH j))
    (fun r c a b ↦ by by_cases hrc : r = c <;> fin_cases a <;> fin_cases b <;> simp [hrc])
    (hasBlockScaling2x3_const_diagBlockAntiLowerTri_mul h00 h01 h10 h00 h01 h10
      (hMjk.mul_blockDiag2x3 (mtRightRescaling_diag_exponents (cLoc k) (dLoc k))))

/-- Full $(j, k)$ $6 \times 6$ subdomain block scaling of `stabilizedMTMuellerMatrix` under the
reordered dual bases
$\widetilde{\mathbb{D}}_{\mathrm{ord}} =
\mathrm{diag}(\widetilde{\mathbf{D}}_{\mathrm{ord}, k})_{k \in \iota}$. -/
theorem hasBlockScaling2x3_stabilizedMTMueller_reorderedDual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (f₀ : ∀ k, (M k).F) (v₀ : ∀ k, (M k).V)
    (bH : ∀ k, Module.Basis (Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace)) ℝ
      (M k).quasiHarmonicSubspace)
    {cLoc dLoc : ι → ℝ} (hc : ∀ k, 0 < cLoc k) (hd : ∀ k, 0 < dLoc k)
    {G : ∀ k : ι, Matrix (M k).E (M k).E ℂ} (hG : ∀ k, IsUnit (G k))
    (hanti : ∀ k, IsBlockAntiUpperTri3
      ((dualHelmholtzBasisComplex (M k) (f₀ k) (v₀ k) (bH k))ᵀ * G k *
        helmholtzBasisComplex (M k) (f₀ k) (v₀ k) (bH k)))
    (Msys : ℝ → Matrix (MTTrialIdx M) (MTTrialIdx M) ℂ)
    (hM : ∀ j k : ι, HasBlockScaling2x3
      (fun ω ↦ mtBlock ((mtMuellerReorderedDualHelmholtzBasis M f₀ v₀ bH)ᵀ * Msys ω *
        mtMuellerHelmholtzBasis M f₀ v₀ bH) j k)
      muellerUnscaledExponentsReordered) :
    ∀ j k : ι, HasBlockScaling2x3
      (fun ω ↦ mtBlock (mtMuellerHelmholtzBasisInv M f₀ v₀ bH *
        stabilizedMTMuellerMatrix M cLoc dLoc ω G (Msys ω) *
        mtMuellerHelmholtzBasis M f₀ v₀ bH) j k)
      muellerStabilizedExponents := by
  intro j k
  have hL := isBlockLowerTri3_invGram_reorderedDual (M j) (f₀ j) (v₀ j) (bH j) (hG j) (hanti j)
  let Lj := helmholtzBasisInvComplex (M j) (f₀ j) (v₀ j) (bH j) * (G j)⁻¹ *
    (reorderedDualHelmholtzBasisInvComplex (M j) (f₀ j) (v₀ j) (bH j))ᵀ
  have hMjk := hM j k
  simp_rw [mtBlock_reorderedDualHelmholtz_conj, muellerReorderedDualHelmholtzBasis_def] at hMjk
  have h01 : block301 Lj = 0 := by
    ext x y; rw [block301_apply, Matrix.zero_apply]; exact hL.apply₁₂ x y
  have h02 : block302 Lj = 0 := by
    ext x y; rw [block302_apply, Matrix.zero_apply]; exact hL.apply₁₃ x y
  have h12 : block312 Lj = 0 := by
    ext x y; rw [block312_apply, Matrix.zero_apply]; exact hL.apply₂₃ x y
  exact mtStabilized_of_left_transformed M f₀ v₀ bH hc hd hG Msys j k
    (reorderedDualHelmholtzBasisComplex (M j) (f₀ j) (v₀ j) (bH j))
    (reorderedDualHelmholtzBasisInvComplex (M j) (f₀ j) (v₀ j) (bH j))
    (reorderedDualHelmholtzBasisComplex_mul_inv (M j) (f₀ j) (v₀ j) (bH j))
    (fun r c a b ↦ by by_cases hrc : r = c <;> fin_cases a <;> fin_cases b <;> simp [hrc])
    ((hMjk.mul_blockDiag2x3
      (mtRightRescaling_diag_exponents (cLoc k) (dLoc k))).const_diagBlockLowerTri_mul
      h01 h02 h12 h01 h02 h12)

/-- Uniform background-parameter specialization `(fun _ ↦ c₀) (fun _ ↦ d)` of
`hasBlockScaling2x3_stabilizedMTMueller_literalDual` (Section IV, lines 635–636). -/
theorem hasBlockScaling2x3_stabilizedMTMueller_uniform_literalDual {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M : ι → ClosedOrientableSurfaceMesh) (f₀ : ∀ k, (M k).F) (v₀ : ∀ k, (M k).V)
    (bH : ∀ k, Module.Basis (Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace)) ℝ
      (M k).quasiHarmonicSubspace)
    {c₀ d : ℝ} (hc₀ : 0 < c₀) (hd : 0 < d)
    {G : ∀ k : ι, Matrix (M k).E (M k).E ℂ} (hG : ∀ k, IsUnit (G k))
    (hanti : ∀ k, IsBlockAntiUpperTri3
      ((dualHelmholtzBasisComplex (M k) (f₀ k) (v₀ k) (bH k))ᵀ * G k *
        helmholtzBasisComplex (M k) (f₀ k) (v₀ k) (bH k)))
    (Msys : ℝ → Matrix (MTTrialIdx M) (MTTrialIdx M) ℂ)
    (hM : ∀ j k : ι, HasBlockScaling2x3
      (fun ω ↦ mtBlock ((mtMuellerDualHelmholtzBasis M f₀ v₀ bH)ᵀ * Msys ω *
        mtMuellerHelmholtzBasis M f₀ v₀ bH) j k)
      muellerUnscaledExponentsLiteralDual) :
    ∀ j k : ι, HasBlockScaling2x3
      (fun ω ↦ mtBlock (mtMuellerHelmholtzBasisInv M f₀ v₀ bH *
        stabilizedMTMuellerMatrix M (fun _ ↦ c₀) (fun _ ↦ d) ω G (Msys ω) *
        mtMuellerHelmholtzBasis M f₀ v₀ bH) j k)
      muellerStabilizedExponents :=
  hasBlockScaling2x3_stabilizedMTMueller_literalDual M f₀ v₀ bH (fun _ ↦ hc₀) (fun _ ↦ hd) hG
    hanti Msys hM

end MTMuellerBlockScaling

/-! ### Balanced RHS Scaling, Conditioning Convergence, and Discrete MT Far Field (`§IV`) -/

section RhsConditioningFarField

/-- Balanced $\mathcal{O}(1)$ low-frequency scaling of every subdomain slice of
`stabilizedMTMuellerRhs` under the literal dual basis $\widetilde{\mathbb{D}}$. -/
theorem hasVecScaling2x3_stabilizedMTMuellerRhs_literalDual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (f₀ : ∀ k, (M k).F) (v₀ : ∀ k, (M k).V)
    (bH : ∀ k, Module.Basis (Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace)) ℝ
      (M k).quasiHarmonicSubspace)
    {cLoc dLoc : ι → ℝ} (hc : ∀ k, 0 < cLoc k) (hd : ∀ k, 0 < dLoc k)
    {G : ∀ k : ι, Matrix (M k).E (M k).E ℂ} (hG : ∀ k, IsUnit (G k))
    (hanti : ∀ k, IsBlockAntiUpperTri3
      ((dualHelmholtzBasisComplex (M k) (f₀ k) (v₀ k) (bH k))ᵀ * G k *
        helmholtzBasisComplex (M k) (f₀ k) (v₀ k) (bH k)))
    (uInc : ℝ → (MTTrialIdx M → ℂ))
    (hu : ∀ k : ι, HasVecScaling2x3
      (fun ω ↦ (muellerDualHelmholtzBasis (M k) (f₀ k) (v₀ k) (bH k))ᵀ *ᵥ
        mtVecBlock (uInc ω) k) (fun _ ↦ ![0, 0, 1])) :
    ∀ k : ι, HasVecScaling2x3
      (fun ω ↦ muellerHelmholtzBasisInv (M k) (f₀ k) (v₀ k) (bH k) *ᵥ
        mtVecBlock (stabilizedMTMuellerRhs M cLoc dLoc ω G (uInc ω)) k)
      (fun _ _ ↦ 0) := by
  intro k
  have hsingle := hasVecScaling2x3_stabilizedMuellerRhs_literalDual (M k) (f₀ k) (v₀ k) (bH k)
    (hc k) (hd k) (hG k) (hanti k) (fun ω ↦ mtVecBlock (uInc ω) k) (hu k)
  rw [hasVecScaling2x3_iff] at hsingle ⊢; intro r
  have hr := (hasVecScaling3_iff _ _).mp (hsingle r); rw [hasVecScaling3_iff]; intro i
  refine (hr i).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
  rw [mtVecBlock_stabilizedMTMuellerRhs M (fun l ↦ (hc l).ne') (fun l ↦ (hd l).ne') hω.ne'
    hG (uInc ω) k, stabilizedMuellerRhs_def]

/-- Low-frequency $l_2$ conditioning convergence of the stabilized multitrace Müller matrix:
whenever `A ω = S₀ + R ω` in `MTHelmholtzIdx M f₀ v₀` with `IsUnit S₀` and every `(j, k)`
subdomain block `mtBlock (R ω) j k` has positive scaling exponents `≥ 1`, both `A ω` and the
trial-coordinate conjugate `D_MT * A ω * D_MT⁻¹` are eventually invertible as `ω → 0⁺` with
convergent $l_2$-condition numbers. -/
theorem tendsto_l2CondNumber_stabilizedMTMueller {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (f₀ : ∀ k, (M k).F) (v₀ : ∀ k, (M k).V)
    (bH : ∀ k, Module.Basis (Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace)) ℝ
      (M k).quasiHarmonicSubspace)
    (A R : ℝ → Matrix (MTHelmholtzIdx M f₀ v₀) (MTHelmholtzIdx M f₀ v₀) ℂ)
    (S₀ : Matrix (MTHelmholtzIdx M f₀ v₀) (MTHelmholtzIdx M f₀ v₀) ℂ)
    (hS₀ : IsUnit S₀) {p : ι → ι → Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℤ}
    (hp : ∀ j k r c a b, 1 ≤ p j k r c a b)
    (hR : ∀ j k : ι, HasBlockScaling2x3 (fun ω ↦ mtBlock (R ω) j k) (p j k))
    (hEq : ∀ ω, A ω = S₀ + R ω) :
    (∀ᶠ ω in nhdsWithin (0 : ℝ) (Set.Ioi 0), IsUnit (A ω)) ∧
      Filter.Tendsto (fun ω ↦ (A ω).l2CondNumber) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds S₀.l2CondNumber) ∧
      Filter.Tendsto
        (fun ω ↦ (mtMuellerHelmholtzBasis M f₀ v₀ bH * A ω *
          mtMuellerHelmholtzBasisInv M f₀ v₀ bH).l2CondNumber)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (mtMuellerHelmholtzBasis M f₀ v₀ bH * S₀ *
          mtMuellerHelmholtzBasisInv M f₀ v₀ bH).l2CondNumber) := by
  have hRt : Filter.Tendsto R (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine tendsto_pi_nhds.mpr fun ⟨j, r⟩ ↦ tendsto_pi_nhds.mpr fun ⟨k, c⟩ ↦ ?_
    have hblk := (hR j k).tendsto_of_pos (hp j k) (A₀ := 0) (fun _ ↦ (zero_add _).symm)
    simpa only [mtBlock_apply, Matrix.zero_apply] using
      (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hblk) r)) c
  have hAt : Filter.Tendsto A (nhdsWithin 0 (Set.Ioi 0)) (nhds S₀) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hRt).congr fun ω ↦ (hEq ω).symm
  have hC := tendsto_l2CondNumber_of_tendsto_isUnit hAt hS₀
  let D_MT := mtMuellerHelmholtzBasis M f₀ v₀ bH
  let D_MT_inv := mtMuellerHelmholtzBasisInv M f₀ v₀ bH
  have hDUnit : IsUnit (D_MT * S₀ * D_MT_inv) := by
    obtain ⟨S₀Inv, hS₀Inv⟩ := hS₀
    refine ⟨⟨D_MT * S₀ * D_MT_inv, D_MT * S₀Inv.inv * D_MT_inv, ?_, ?_⟩, rfl⟩
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D_MT_inv D_MT _, mtMuellerHelmholtzBasisInv_mul_matrix,
        Matrix.one_mul, ← Matrix.mul_assoc S₀ _ _, ← hS₀Inv, S₀Inv.val_inv, Matrix.one_mul,
        mtMuellerHelmholtzBasis_mul_inv]
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D_MT_inv D_MT _, mtMuellerHelmholtzBasisInv_mul_matrix,
        Matrix.one_mul, ← Matrix.mul_assoc S₀Inv.inv _ _, ← hS₀Inv, S₀Inv.inv_val,
        Matrix.one_mul, mtMuellerHelmholtzBasis_mul_inv]
  have hDAt : Filter.Tendsto (fun ω ↦ D_MT * A ω * D_MT_inv) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (D_MT * S₀ * D_MT_inv)) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul
      continuous_const).continuousAt.tendsto.comp hAt
  exact ⟨hC.1, hC.2, (tendsto_l2CondNumber_of_tendsto_isUnit hDAt hDUnit).2⟩

/-- Discrete stabilized multitrace far-field evaluation obtained by summing
`discreteStabilizedMuellerFarField` over subdomains `k : ι` from the balanced auxiliary unknown
$\underline{\mathbf{v}}$. -/
noncomputable def discreteStabilizedMTMuellerFarField {ι : Type*} [Fintype ι]
    (M : ι → ClosedOrientableSurfaceMesh) (σ : ι → Measure Euclid3) (μ₀ ε₀ : ℝ)
    (cLoc dLoc : ι → ℝ) (ω : ℝ) (xHat : Euclid3)
    (f : ∀ k : ι, (M k).E → Euclid3 → Vec3C) (vVec : MTTrialIdx M → ℂ) : Vec3C × Vec3C :=
  ∑ k : ι, discreteStabilizedMuellerFarField (M k) (σ k) μ₀ ε₀ (cLoc k) (dLoc k) ω xHat
    (f k) (mtVecBlock vVec k)

/-- Definitional expansion of `discreteStabilizedMTMuellerFarField`. -/
lemma discreteStabilizedMTMuellerFarField_def {ι : Type*} [Fintype ι]
    (M : ι → ClosedOrientableSurfaceMesh) (σ : ι → Measure Euclid3) (μ₀ ε₀ : ℝ)
    (cLoc dLoc : ι → ℝ) (ω : ℝ) (xHat : Euclid3)
    (f : ∀ k : ι, (M k).E → Euclid3 → Vec3C) (vVec : MTTrialIdx M → ℂ) :
    discreteStabilizedMTMuellerFarField M σ μ₀ ε₀ cLoc dLoc ω xHat f vVec =
      ∑ k : ι, discreteStabilizedMuellerFarField (M k) (σ k) μ₀ ε₀ (cLoc k) (dLoc k) ω xHat
        (f k) (mtVecBlock vVec k) := by rfl

/-- Exact equivalence between `discreteStabilizedMTMuellerFarField` (in terms of
$\underline{\mathbf{v}}$) and the subdomain sum of `unextractedFarField` (in terms of
$\underline{\mathbf{u}} = \mathbb{P}(\omega)\underline{\mathbf{v}}$) whenever the solenoidal
projections on every subdomain have zero surface mean. -/
theorem discreteStabilizedMTMuellerFarField_eq_unextracted {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (σ : ι → Measure Euclid3) (μ₀ ε₀ : ℝ)
    (cLoc dLoc : ι → ℝ) (ω : ℝ) (xHat : Euclid3)
    (f : ∀ k : ι, (M k).E → Euclid3 → Vec3C) (vVec : MTTrialIdx M → ℂ)
    (hf : ∀ k n, Integrable (f k n) (σ k))
    (hmean₀ : ∀ k, ∫ y, rwgExpansion (f k)
      (vecBlock2 (mtVecBlock (mtMuellerSolenoidalProjector M *ᵥ vVec) k) 0) y ∂σ k = 0)
    (hmean₁ : ∀ k, ∫ y, rwgExpansion (f k)
      (vecBlock2 (mtVecBlock (mtMuellerSolenoidalProjector M *ᵥ vVec) k) 1) y ∂σ k = 0) :
    discreteStabilizedMTMuellerFarField M σ μ₀ ε₀ cLoc dLoc ω xHat f vVec =
      ∑ k : ι,
        (unextractedFarField (σ k) μ₀ ε₀ ω xHat
            (rwgExpansion (f k)
              (vecBlock2 (mtVecBlock (mtMuellerRescaling M cLoc dLoc ω *ᵥ vVec) k) 0)),
          unextractedFarField (σ k) μ₀ ε₀ ω xHat
            (rwgExpansion (f k)
              (vecBlock2 (mtVecBlock (mtMuellerRescaling M cLoc dLoc ω *ᵥ vVec) k) 1))) := by
  rw [discreteStabilizedMTMuellerFarField_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hm₀ := hmean₀ k
  have hm₁ := hmean₁ k
  rw [mtVecBlock_mtMuellerSolenoidalProjector_mulVec] at hm₀ hm₁
  rw [mtMuellerRescaling_def, mtVecBlock_mtDiag_mulVec]
  exact discreteStabilizedMuellerFarField_eq_unextracted (M k) (σ k) μ₀ ε₀ (cLoc k) (dLoc k) ω
    xHat (f k) (mtVecBlock vVec k) (hf k) hm₀ hm₁

end RhsConditioningFarField

/-! ### Joint Non-Vacuity Witnesses on `octahedronMesh` and `torus7Mesh` -/

section JointNonVacuityWitnesses

private noncomputable def witnessGram (M : ClosedOrientableSurfaceMesh) (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) : Matrix M.E M.E ℂ :=
  (dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ *
    antiDiagSwap {f : M.F // f ≠ f₀} (Fin (Module.finrank ℝ M.quasiHarmonicSubspace))
      {v : M.V // v ≠ v₀} ℂ *
    helmholtzBasisInvComplex M f₀ v₀ bH

private lemma isUnit_witnessGram (M : ClosedOrientableSurfaceMesh) (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) : IsUnit (witnessGram M f₀ v₀ bH) := by
  let inv := helmholtzBasisComplex M f₀ v₀ bH *
    (antiDiagSwap {f : M.F // f ≠ f₀} (Fin (Module.finrank ℝ M.quasiHarmonicSubspace))
      {v : M.V // v ≠ v₀} ℂ)ᵀ *
    (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ
  refine ⟨⟨witnessGram M f₀ v₀ bH, inv, ?_, ?_⟩, rfl⟩
  · simp only [witnessGram, inv, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (helmholtzBasisInvComplex M f₀ v₀ bH),
      helmholtzBasisInvComplex_mul_matrix, Matrix.one_mul,
      ← Matrix.mul_assoc (antiDiagSwap _ _ _ ℂ), antiDiagSwap_mul_transpose, Matrix.one_mul,
      ← Matrix.transpose_mul, dualHelmholtzBasisComplex_mul_inv, Matrix.transpose_one]
  · simp only [witnessGram, inv, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ, ← Matrix.transpose_mul,
      dualHelmholtzBasisInvComplex_mul_matrix, Matrix.transpose_one, Matrix.one_mul,
      ← Matrix.mul_assoc (antiDiagSwap _ _ _ ℂ)ᵀ, transpose_antiDiagSwap_mul, Matrix.one_mul,
      helmholtzBasisComplex_mul_inv]

private lemma dual_mul_witnessGram_mul (M : ClosedOrientableSurfaceMesh) (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * witnessGram M f₀ v₀ bH *
        helmholtzBasisComplex M f₀ v₀ bH =
      antiDiagSwap {f : M.F // f ≠ f₀} (Fin (Module.finrank ℝ M.quasiHarmonicSubspace))
        {v : M.V // v ≠ v₀} ℂ := by
  simp only [witnessGram, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ, ← Matrix.transpose_mul,
    dualHelmholtzBasisInvComplex_mul_matrix, Matrix.transpose_one, Matrix.one_mul,
    helmholtzBasisInvComplex_mul_matrix, Matrix.mul_one]

private lemma isBlockAntiUpperTri3_witnessGram (M : ClosedOrientableSurfaceMesh) (f₀ : M.F)
    (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    IsBlockAntiUpperTri3
      ((dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * witnessGram M f₀ v₀ bH *
        helmholtzBasisComplex M f₀ v₀ bH) := by
  rw [dual_mul_witnessGram_mul]; exact isBlockAntiUpperTri3_antiDiagSwap _ _ _ ℂ

private lemma reordered_mul_witnessGram_mul (M : ClosedOrientableSurfaceMesh) (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    (reorderedDualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * witnessGram M f₀ v₀ bH *
        helmholtzBasisComplex M f₀ v₀ bH = 1 := by
  rw [reorderedDualHelmholtzBasisComplex_def, Matrix.transpose_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_assoc _ (witnessGram M f₀ v₀ bH) _,
    dual_mul_witnessGram_mul, transpose_antiDiagSwap_mul]

private lemma mtHasBlockScaling3_congr_eventuallyEq {α₁ α₂ α₃ β₁ β₂ β₃ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype β₁] [Fintype β₂] [Fintype β₃]
    {A B : ℝ → Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ} {p : Fin 3 → Fin 3 → ℤ}
    (hA : HasBlockScaling3 A p) (heq : ∀ᶠ ω in nhdsWithin (0 : ℝ) (Set.Ioi 0), A ω = B ω) :
    HasBlockScaling3 B p := by
  rw [hasBlockScaling3_iff] at hA ⊢; intro i j
  exact (hA i j).congr' (heq.mono fun ω hω ↦ by dsimp only; rw [hω]) Filter.EventuallyEq.rfl

private lemma hasBlockScaling3_const_smul_zpow {α₁ α₂ α₃ β₁ β₂ β₃ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype β₁] [Fintype β₂] [Fintype β₃]
    (C : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) (k : ℤ) :
    HasBlockScaling3 (fun ω : ℝ ↦ ((ω ^ k : ℝ) : ℂ) • C) (fun _ _ ↦ k) := by
  simpa only [add_zero] using (HasBlockScaling3.const C).smul_zpow k

private lemma hasBlockScaling3_witnessHalf {α₁ α₂ α₃ β₁ β₂ β₃ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype β₁] [Fintype β₂] [Fintype β₃]
    (C : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) {p : Fin 3 → Fin 3 → ℤ}
    (hp : ∀ i j, p i j ≤ 2) (hzero : ∀ i j, p i j ≠ 0 → block3Norm C i j = 0) :
    HasBlockScaling3 (fun ω : ℝ ↦ (1 / 2 : ℂ) • C + ((ω ^ (2 : ℤ) : ℝ) : ℂ) • C) p := by
  have hconst := (hasBlockScaling3_iff _ _).mp (HasBlockScaling3.const ((1 / 2 : ℂ) • C))
  have hhalf : HasBlockScaling3 (fun _ : ℝ ↦ (1 / 2 : ℂ) • C) p := by
    rw [hasBlockScaling3_iff]; intro i j
    by_cases hp0 : p i j = 0
    · simpa [hp0] using hconst i j
    · simpa [block3Norm_smul, hzero i j hp0] using
        Asymptotics.isBigO_zero (fun ω : ℝ ↦ ω ^ p i j) (nhdsWithin 0 (Set.Ioi 0))
  exact (hhalf.add (hasBlockScaling3_const_smul_zpow C 2)).mono fun i j ↦ le_min le_rfl (hp i j)

private lemma hasBlockScaling3_witnessHalfLit {α₁ α₂ α₃ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃] :
    HasBlockScaling3 (fun ω : ℝ ↦ (1 / 2 : ℂ) • antiDiagSwap α₁ α₂ α₃ ℂ +
      ((ω ^ (2 : ℤ) : ℝ) : ℂ) • antiDiagSwap α₁ α₂ α₃ ℂ) mfieUnscaledExponentsLiteralDual :=
  hasBlockScaling3_witnessHalf _
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [mfieUnscaledExponentsLiteralDual_apply])
    (fun i j hne ↦ by
      fin_cases i <;> fin_cases j <;> simp [mfieUnscaledExponentsLiteralDual_apply] at hne
      all_goals rw [block3Norm_def]
                refine (congrArg l2OpNorm ?_).trans l2OpNorm_zero; ext x y; simp)

private lemma hasBlockScaling3_witnessHalfReord {α₁ α₂ α₃ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃] :
    HasBlockScaling3 (fun ω : ℝ ↦
      (1 / 2 : ℂ) • (1 : Matrix (α₁ ⊕ α₂ ⊕ α₃) (α₁ ⊕ α₂ ⊕ α₃) ℂ) +
      ((ω ^ (2 : ℤ) : ℝ) : ℂ) • (1 : Matrix (α₁ ⊕ α₂ ⊕ α₃) (α₁ ⊕ α₂ ⊕ α₃) ℂ))
      mfieUnscaledExponentsReordered :=
  hasBlockScaling3_witnessHalf _
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [mfieUnscaledExponentsReordered_apply])
    (fun i j hne ↦ by
      fin_cases i <;> fin_cases j <;> simp [mfieUnscaledExponentsReordered_apply] at hne
      all_goals rw [block3Norm_def]
                refine (congrArg l2OpNorm ?_).trans l2OpNorm_zero; ext x y; simp)

private lemma hasBlockScaling2x3_smul_zpow {α₁ α₂ α₃ β₁ β₂ β₃ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype β₁] [Fintype β₂] [Fintype β₃]
    {A : ℝ → Matrix ((α₁ ⊕ α₂ ⊕ α₃) ⊕ (α₁ ⊕ α₂ ⊕ α₃))
      ((β₁ ⊕ β₂ ⊕ β₃) ⊕ (β₁ ⊕ β₂ ⊕ β₃)) ℂ} {p : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℤ}
    (hA : HasBlockScaling2x3 A p) (k : ℤ) :
    HasBlockScaling2x3 (fun ω : ℝ ↦ ((ω ^ k : ℝ) : ℂ) • A ω) (fun r c i j ↦ k + p r c i j) := by
  rw [hasBlockScaling2x3_iff] at hA ⊢; intro r c; rw [hasBlockScaling3_iff]; intro i j
  exact ((hasBlockScaling3_iff _ _).mp ((hA r c).smul_zpow k) i j).congr'
    (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only; rw [show block2 (((ω ^ k : ℝ) : ℂ) • A ω) r c =
        ((ω ^ k : ℝ) : ℂ) • block2 (A ω) r c from by
          fin_cases r <;> fin_cases c <;> ext x y <;> simp]) Filter.EventuallyEq.rfl

private lemma hasBlockScaling2x3_const_smul_zpow {α₁ α₂ α₃ β₁ β₂ β₃ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype β₁] [Fintype β₂] [Fintype β₃]
    (C : Matrix ((α₁ ⊕ α₂ ⊕ α₃) ⊕ (α₁ ⊕ α₂ ⊕ α₃))
      ((β₁ ⊕ β₂ ⊕ β₃) ⊕ (β₁ ⊕ β₂ ⊕ β₃)) ℂ) (k : ℤ) :
    HasBlockScaling2x3 (fun ω : ℝ ↦ ((ω ^ k : ℝ) : ℂ) • C) (fun _ _ _ _ ↦ k) := by
  simpa only [add_zero] using hasBlockScaling2x3_smul_zpow
    ((hasBlockScaling2x3_iff _ _).mpr fun r c ↦ HasBlockScaling3.const (block2 C r c)) k

private lemma hasBlockScaling2x3_fromBlocks {α₁ α₂ α₃ β₁ β₂ β₃ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype β₁] [Fintype β₂] [Fintype β₃]
    {A B C D : ℝ → Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ}
    {p : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℤ}
    (h00 : HasBlockScaling3 A (p 0 0)) (h01 : HasBlockScaling3 B (p 0 1))
    (h10 : HasBlockScaling3 C (p 1 0)) (h11 : HasBlockScaling3 D (p 1 1)) :
    HasBlockScaling2x3 (fun ω ↦ Matrix.fromBlocks (A ω) (B ω) (C ω) (D ω)) p := by
  rw [hasBlockScaling2x3_iff]; intro r c
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;>
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
  · convert h00 using 1; ext ω i j; simp
  · convert h01 using 1; ext ω i j; simp
  · convert h10 using 1; ext ω i j; simp
  · convert h11 using 1; ext ω i j; simp

private noncomputable def witnessDualVec3 {α₁ α₂ α₃ : Type*} (ω : ℝ) : α₁ ⊕ α₂ ⊕ α₃ → ℂ :=
  fun x ↦ match x with | Sum.inl _ => 1 | Sum.inr (Sum.inl _) => 1 | Sum.inr (Sum.inr _) => ω

private lemma hasVecScaling3_witnessDualVec3 {α₁ α₂ α₃ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] :
    HasVecScaling3 (fun ω : ℝ ↦ witnessDualVec3 (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) ω)
      ![0, 0, 1] := by
  rw [hasVecScaling3_iff]; intro i
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · refine Asymptotics.IsBigO.of_bound ‖WithLp.toLp 2 (fun _ : α₁ ↦ (1 : ℂ))‖
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [vecBlock3Norm_def, show vecBlock30 (witnessDualVec3 (α₁ := α₁) (α₂ := α₂)
      (α₃ := α₃) ω) = fun _ ↦ 1 from funext fun x ↦ vecBlock30_apply _ x]
    simp
  · refine Asymptotics.IsBigO.of_bound ‖WithLp.toLp 2 (fun _ : α₂ ↦ (1 : ℂ))‖
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [vecBlock3Norm_def, show vecBlock31 (witnessDualVec3 (α₁ := α₁) (α₂ := α₂)
      (α₃ := α₃) ω) = fun _ ↦ 1 from funext fun x ↦ vecBlock31_apply _ x]
    simp
  · refine Asymptotics.IsBigO.of_bound ‖WithLp.toLp 2 (fun _ : α₃ ↦ (1 : ℂ))‖
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [vecBlock3Norm_def, show vecBlock32 (witnessDualVec3 (α₁ := α₁) (α₂ := α₂)
      (α₃ := α₃) ω) = (ω : ℂ) • fun _ ↦ 1 from funext fun x ↦
        (vecBlock32_apply _ x).trans (by simp [witnessDualVec3])]
    change ‖‖(ω : ℂ) • WithLp.toLp 2 (fun _ : α₃ ↦ (1 : ℂ))‖‖ ≤ _
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, Complex.norm_real, Real.norm_eq_abs,
      mul_comm]; simp

private lemma hasVecScaling2x3_witnessDualVec {α₁ α₂ α₃ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] :
    HasVecScaling2x3 (fun ω : ℝ ↦ Sum.elim
      (witnessDualVec3 (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) ω) (witnessDualVec3 ω))
      (fun _ ↦ ![0, 0, 1]) := by
  rw [hasVecScaling2x3_iff]; intro r
  obtain rfl | rfl : r = 0 ∨ r = 1 := by fin_cases r <;> simp
  · rw [show (fun ω ↦ vecBlock2 (Sum.elim (witnessDualVec3 (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) ω)
          (witnessDualVec3 ω)) 0) = witnessDualVec3 from
        funext fun ω ↦ by simp [vecBlock2_zero]]
    exact hasVecScaling3_witnessDualVec3
  · rw [show (fun ω ↦ vecBlock2 (Sum.elim (witnessDualVec3 (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) ω)
          (witnessDualVec3 ω)) 1) = witnessDualVec3 from
        funext fun ω ↦ by simp [vecBlock2_one]]
    exact hasVecScaling3_witnessDualVec3

private lemma isUnit_half_one {α : Type*} [Fintype α] [DecidableEq α] :
    IsUnit ((1 / 2 : ℂ) • (1 : Matrix α α ℂ)) :=
  ⟨⟨(1 / 2 : ℂ) • 1, (2 : ℂ) • 1, by simp [smul_smul], by simp [smul_smul]⟩, rfl⟩

private noncomputable def witnessMuellerDiagSys (M : ClosedOrientableSurfaceMesh)
    (G : Matrix M.E M.E ℂ) (ω : ℝ) : Matrix (M.E ⊕ M.E) (M.E ⊕ M.E) ℂ :=
  ((1 / 2 : ℂ) + ((ω ^ (2 : ℤ) : ℝ) : ℂ)) • muellerGramMatrix G +
    ((ω ^ (1 : ℤ) : ℝ) : ℂ) • Matrix.fromBlocks 0 (-G) G 0

private noncomputable def witnessMuellerDiagHelmh {α : Type*} [DecidableEq α] (ω : ℝ) :
    Matrix (α ⊕ α) (α ⊕ α) ℂ :=
  ((ω ^ (2 : ℤ) : ℝ) : ℂ) • (1 : Matrix (α ⊕ α) (α ⊕ α) ℂ) +
    ((ω ^ (1 : ℤ) : ℝ) : ℂ) • Matrix.fromBlocks 0 (-1) 1 0

private lemma hasBlockScaling2x3_witnessMuellerDiagHelmh {α₁ α₂ α₃ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃] :
    HasBlockScaling2x3
      (fun ω ↦ witnessMuellerDiagHelmh (α := α₁ ⊕ α₂ ⊕ α₃) ω) (fun _ _ _ _ ↦ 1) :=
  ((hasBlockScaling2x3_const_smul_zpow (1 : Matrix ((α₁ ⊕ α₂ ⊕ α₃) ⊕ (α₁ ⊕ α₂ ⊕ α₃))
    ((α₁ ⊕ α₂ ⊕ α₃) ⊕ (α₁ ⊕ α₂ ⊕ α₃)) ℂ) 2).add
    (hasBlockScaling2x3_const_smul_zpow (Matrix.fromBlocks (0 : Matrix (α₁ ⊕ α₂ ⊕ α₃) _ ℂ)
      (-1) 1 0) 1)).mono fun _ _ _ _ ↦ by norm_num

private lemma dual_mul_muellerGram_mul (M : ClosedOrientableSurfaceMesh) (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    (muellerDualHelmholtzBasis M f₀ v₀ bH)ᵀ * muellerGramMatrix (witnessGram M f₀ v₀ bH) *
        muellerHelmholtzBasis M f₀ v₀ bH =
      Matrix.fromBlocks
        (antiDiagSwap {f : M.F // f ≠ f₀} (Fin (Module.finrank ℝ M.quasiHarmonicSubspace))
          {v : M.V // v ≠ v₀} ℂ)
        0 0
        (antiDiagSwap {f : M.F // f ≠ f₀} (Fin (Module.finrank ℝ M.quasiHarmonicSubspace))
          {v : M.V // v ≠ v₀} ℂ) := by
  rw [muellerDualHelmholtzBasis_def, muellerGramMatrix_def, muellerHelmholtzBasis_def,
    Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]; simp [dual_mul_witnessGram_mul]

private lemma reordered_mul_muellerGram_mul (M : ClosedOrientableSurfaceMesh) (f₀ : M.F)
    (v₀ : M.V) (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    (muellerReorderedDualHelmholtzBasis M f₀ v₀ bH)ᵀ *
        muellerGramMatrix (witnessGram M f₀ v₀ bH) * muellerHelmholtzBasis M f₀ v₀ bH = 1 := by
  rw [muellerReorderedDualHelmholtzBasis_def, muellerGramMatrix_def, muellerHelmholtzBasis_def,
    Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]; simp [reordered_mul_witnessGram_mul, Matrix.fromBlocks_one]

private lemma fromBlocks_witnessMuellerDiagSys {β₁ β₂ : Type*}
    (M : ClosedOrientableSurfaceMesh) (G : Matrix M.E M.E ℂ) (L : Matrix β₁ M.E ℂ)
    (R : Matrix M.E β₂ ℂ) (S : Matrix β₁ β₂ ℂ) (hS : L * G * R = S) (ω : ℝ) :
    Matrix.fromBlocks L 0 0 L * witnessMuellerDiagSys M G ω * Matrix.fromBlocks R 0 0 R =
      Matrix.fromBlocks ((1 / 2 : ℂ) • S + ((ω ^ (2 : ℤ) : ℝ) : ℂ) • S)
        (((ω ^ (1 : ℤ) : ℝ) : ℂ) • (-S)) (((ω ^ (1 : ℤ) : ℝ) : ℂ) • S)
        ((1 / 2 : ℂ) • S + ((ω ^ (2 : ℤ) : ℝ) : ℂ) • S) := by
  simp only [witnessMuellerDiagSys, muellerGramMatrix_def, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp [hS, add_mul]

private lemma witness_mueller_conj_scaling {γ₁ γ₂ γ₃ : Type*} [Fintype γ₁] [Fintype γ₂]
    [Fintype γ₃] (M : ClosedOrientableSurfaceMesh) (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace)
    (L : Matrix M.E (γ₁ ⊕ γ₂ ⊕ γ₃) ℂ) (S : Matrix (γ₁ ⊕ γ₂ ⊕ γ₃) (M.HelmholtzIdx f₀ v₀) ℂ)
    (hS : Lᵀ * witnessGram M f₀ v₀ bH * helmholtzBasisComplex M f₀ v₀ bH = S)
    {p3 : Fin 3 → Fin 3 → ℤ}
    (h00 : HasBlockScaling3 (fun ω : ℝ ↦ (1 / 2 : ℂ) • S + ((ω ^ (2 : ℤ) : ℝ) : ℂ) • S) p3)
    {p : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℤ}
    (hp00 : ∀ i j, p 0 0 i j ≤ p3 i j) (hp01 : ∀ i j, p 0 1 i j ≤ 1)
    (hp10 : ∀ i j, p 1 0 i j ≤ 1) (hp11 : ∀ i j, p 1 1 i j ≤ p3 i j) :
    HasBlockScaling2x3 (fun ω ↦ (Matrix.fromBlocks L 0 0 L)ᵀ *
        witnessMuellerDiagSys M (witnessGram M f₀ v₀ bH) ω * muellerHelmholtzBasis M f₀ v₀ bH)
      p := by
  rw [show (fun ω ↦ (Matrix.fromBlocks L 0 0 L)ᵀ *
        witnessMuellerDiagSys M (witnessGram M f₀ v₀ bH) ω * muellerHelmholtzBasis M f₀ v₀ bH) =
      fun ω ↦ Matrix.fromBlocks ((1 / 2 : ℂ) • S + ((ω ^ (2 : ℤ) : ℝ) : ℂ) • S)
        (((ω ^ (1 : ℤ) : ℝ) : ℂ) • (-S)) (((ω ^ (1 : ℤ) : ℝ) : ℂ) • S)
        ((1 / 2 : ℂ) • S + ((ω ^ (2 : ℤ) : ℝ) : ℂ) • S) from funext fun ω ↦ by
    rw [muellerHelmholtzBasis_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero]
    exact fromBlocks_witnessMuellerDiagSys M (witnessGram M f₀ v₀ bH) _ _ S hS ω]
  exact hasBlockScaling2x3_fromBlocks (h00.mono hp00)
    ((hasBlockScaling3_const_smul_zpow (-S) 1).mono hp01)
    ((hasBlockScaling3_const_smul_zpow S 1).mono hp10) (h00.mono hp11)

private lemma witness_mueller_unscaled_literalDual (M : ClosedOrientableSurfaceMesh)
    (f₀ : M.F) (v₀ : M.V) (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    HasBlockScaling2x3 (fun ω ↦ (muellerDualHelmholtzBasis M f₀ v₀ bH)ᵀ *
      witnessMuellerDiagSys M (witnessGram M f₀ v₀ bH) ω * muellerHelmholtzBasis M f₀ v₀ bH)
      muellerUnscaledExponentsLiteralDual := by
  rw [muellerDualHelmholtzBasis_def]
  exact witness_mueller_conj_scaling M f₀ v₀ bH _ _ (dual_mul_witnessGram_mul M f₀ v₀ bH)
    hasBlockScaling3_witnessHalfLit (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp)

private lemma witness_mueller_unscaled_reordered (M : ClosedOrientableSurfaceMesh)
    (f₀ : M.F) (v₀ : M.V) (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    HasBlockScaling2x3 (fun ω ↦ (muellerReorderedDualHelmholtzBasis M f₀ v₀ bH)ᵀ *
      witnessMuellerDiagSys M (witnessGram M f₀ v₀ bH) ω * muellerHelmholtzBasis M f₀ v₀ bH)
      muellerUnscaledExponentsReordered := by
  rw [muellerReorderedDualHelmholtzBasis_def]
  exact witness_mueller_conj_scaling M f₀ v₀ bH _ _ (reordered_mul_witnessGram_mul M f₀ v₀ bH)
    hasBlockScaling3_witnessHalfReord (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp)

private lemma witness_mueller_stabilized_eq (M : ClosedOrientableSurfaceMesh) (f₀ : M.F)
    (v₀ : M.V) (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) {c d ω : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) (hω : ω ≠ 0)
    {G : Matrix M.E M.E ℂ} (hG : IsUnit G) :
    muellerHelmholtzBasisInv M f₀ v₀ bH * (muellerRescaling M c d ω)⁻¹ * (muellerGramMatrix G)⁻¹ *
        witnessMuellerDiagSys M G ω * muellerRescaling M c d ω * muellerHelmholtzBasis M f₀ v₀ bH =
      (1 / 2 : ℂ) • 1 + witnessMuellerDiagHelmh ω := by
  have hXGY : (helmholtzBasisInvComplex M f₀ v₀ bH * (mfieRightRescaling M c d ω)⁻¹ * G⁻¹) *
      G * (mfieRightRescaling M c d ω * helmholtzBasisComplex M f₀ v₀ bH) = 1 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc G⁻¹ G, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det G).mp hG),
      Matrix.one_mul, ← Matrix.mul_assoc (mfieRightRescaling M c d ω)⁻¹,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (isUnit_mfieRightRescaling M hc hd hω)),
      Matrix.one_mul, helmholtzBasisInvComplex_mul_matrix]
  have hL : muellerHelmholtzBasisInv M f₀ v₀ bH * (muellerRescaling M c d ω)⁻¹ *
      (muellerGramMatrix G)⁻¹ = Matrix.fromBlocks
        (helmholtzBasisInvComplex M f₀ v₀ bH * (mfieRightRescaling M c d ω)⁻¹ * G⁻¹) 0 0
        (helmholtzBasisInvComplex M f₀ v₀ bH * (mfieRightRescaling M c d ω)⁻¹ * G⁻¹) := by
    rw [muellerHelmholtzBasisInv_def, inv_muellerRescaling M hc hd hω, inv_muellerGramMatrix hG,
      muellerGramMatrix_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp
  have hR : muellerRescaling M c d ω * muellerHelmholtzBasis M f₀ v₀ bH = Matrix.fromBlocks
      (mfieRightRescaling M c d ω * helmholtzBasisComplex M f₀ v₀ bH) 0 0
      (mfieRightRescaling M c d ω * helmholtzBasisComplex M f₀ v₀ bH) := by
    rw [muellerRescaling_def, muellerHelmholtzBasis_def, Matrix.fromBlocks_multiply]; simp
  rw [Matrix.mul_assoc _ (muellerRescaling M c d ω) (muellerHelmholtzBasis M f₀ v₀ bH),
    hL, hR, fromBlocks_witnessMuellerDiagSys M G _ _ 1 hXGY ω]
  ext (i | i) (j | j) <;> simp [witnessMuellerDiagHelmh, Matrix.one_apply]

private noncomputable def mtOffDiag {ι : Type*} [DecidableEq ι] {α β : ι → Type*}
    (O : ∀ j k : ι, Matrix (α j ⊕ α j) (β k ⊕ β k) ℂ) :
    Matrix ((k : ι) × (α k ⊕ α k)) ((k : ι) × (β k ⊕ β k)) ℂ :=
  Matrix.of fun ⟨j, r⟩ ⟨k, c⟩ ↦ if j = k then 0 else O j k r c

private lemma mtBlock_mtOffDiag_eq {ι : Type*} [DecidableEq ι] {α β : ι → Type*}
    (O : ∀ j k : ι, Matrix (α j ⊕ α j) (β k ⊕ β k) ℂ) (k : ι) :
    mtBlock (mtOffDiag O) k k = 0 := by ext r c; simp [mtBlock_apply, mtOffDiag]

private lemma mtBlock_mtOffDiag_ne {ι : Type*} [DecidableEq ι] {α β : ι → Type*}
    (O : ∀ j k : ι, Matrix (α j ⊕ α j) (β k ⊕ β k) ℂ) {j k : ι} (h : j ≠ k) :
    mtBlock (mtOffDiag O) j k = O j k := by ext r c; simp [mtBlock_apply, mtOffDiag, h]

private lemma ext_mtBlock {ι : Type*} {α β : ι → Type*}
    {A B : Matrix ((k : ι) × (α k ⊕ α k)) ((k : ι) × (β k ⊕ β k)) ℂ}
    (h : ∀ j k, mtBlock A j k = mtBlock B j k) : A = B := by
  ext ⟨j, r⟩ ⟨k, c⟩; simpa only [mtBlock_apply] using congrFun (congrFun (h j k) r) c

private lemma exists_ne_face (M : ClosedOrientableSurfaceMesh) (f₀ : M.F) : ∃ f : M.F, f ≠ f₀ := by
  obtain ⟨e⟩ := M.nonemptyE
  by_cases h : M.tPlus e = f₀
  · exact ⟨M.tMinus e, fun h2 ↦ M.tPlus_ne_tMinus e (h.trans h2.symm)⟩
  · exact ⟨M.tPlus e, h⟩

/-- **Joint Non-Vacuity Witness for Stabilized MFIE on `octahedronMesh`** ($g = 0$):
there exist reference face/vertex, harmonic basis, positive physical parameters `c₀, d`,
invertible Gram matrix `G`, dynamic operator `K`, incident excitation `hInc`, and Helmholtz
decomposition `A = S₀ + R` simultaneously satisfying all hypotheses and conclusions of the
stabilized MFIE literal/reordered block scaling, balanced RHS scaling, and conditioning
theorems (`MFIEScaling.lean`) as well as the dual-basis Gram counterexample (`MFIE.lean`). -/
theorem exists_jointWitness_stabilizedMFIE_octahedronMesh :
    ∃ (f₀ : octahedronMesh.F) (v₀ : octahedronMesh.V)
      (bH : Module.Basis (Fin (Module.finrank ℝ octahedronMesh.quasiHarmonicSubspace)) ℝ
        octahedronMesh.quasiHarmonicSubspace)
      (c₀ d : ℝ) (G : Matrix octahedronMesh.E octahedronMesh.E ℂ)
      (K : ℝ → Matrix octahedronMesh.E octahedronMesh.E ℂ)
      (hInc : ℝ → octahedronMesh.E → ℂ)
      (A R : ℝ → Matrix (octahedronMesh.HelmholtzIdx f₀ v₀)
        (octahedronMesh.HelmholtzIdx f₀ v₀) ℂ)
      (S₀ : Matrix (octahedronMesh.HelmholtzIdx f₀ v₀) (octahedronMesh.HelmholtzIdx f₀ v₀) ℂ),
      0 < c₀ ∧ 0 < d ∧ IsUnit G ∧
      IsBlockAntiUpperTri3
        ((dualHelmholtzBasisComplex octahedronMesh f₀ v₀ bH)ᵀ * G *
          helmholtzBasisComplex octahedronMesh f₀ v₀ bH) ∧
      ¬ IsBlockLowerTri3
          (helmholtzBasisInvComplex octahedronMesh f₀ v₀ bH * G⁻¹ *
            (dualHelmholtzBasisInvComplex octahedronMesh f₀ v₀ bH)ᵀ) ∧
      HasBlockScaling3
        (fun ω ↦ (dualHelmholtzBasisComplex octahedronMesh f₀ v₀ bH)ᵀ *
          mfieSystemMatrix G (K ω) * helmholtzBasisComplex octahedronMesh f₀ v₀ bH)
        mfieUnscaledExponentsLiteralDual ∧
      HasBlockScaling3
        (fun ω ↦ (reorderedDualHelmholtzBasisComplex octahedronMesh f₀ v₀ bH)ᵀ *
          mfieSystemMatrix G (K ω) * helmholtzBasisComplex octahedronMesh f₀ v₀ bH)
        mfieUnscaledExponentsReordered ∧
      HasVecScaling3 (fun ω ↦ (dualHelmholtzBasisComplex octahedronMesh f₀ v₀ bH)ᵀ *ᵥ hInc ω)
        ![0, 0, 1] ∧
      IsUnit S₀ ∧ HasBlockScaling3 R (fun _ _ ↦ 2) ∧ (∀ ω, A ω = S₀ + R ω) ∧
      (∀ ω, 0 < ω → A ω = helmholtzBasisInvComplex octahedronMesh f₀ v₀ bH *
        stabilizedMFIEMatrix octahedronMesh c₀ d ω G (K ω) *
        helmholtzBasisComplex octahedronMesh f₀ v₀ bH) ∧
      HasBlockScaling3
        (fun ω ↦ helmholtzBasisInvComplex octahedronMesh f₀ v₀ bH *
          stabilizedMFIEMatrix octahedronMesh c₀ d ω G (K ω) *
          helmholtzBasisComplex octahedronMesh f₀ v₀ bH)
        mfieStabilizedExponents ∧
      HasVecScaling3
        (fun ω ↦ helmholtzBasisInvComplex octahedronMesh f₀ v₀ bH *ᵥ
          stabilizedMFIERhs octahedronMesh c₀ d ω G (hInc ω))
        (fun _ ↦ 0) ∧
      (∀ᶠ ω in nhdsWithin (0 : ℝ) (Set.Ioi 0), IsUnit (A ω)) ∧
      Filter.Tendsto (fun ω ↦ (A ω).l2CondNumber) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds S₀.l2CondNumber) := by
  let f₀ := Classical.arbitrary octahedronMesh.F
  let v₀ := Classical.arbitrary octahedronMesh.V
  let bH := Module.finBasis ℝ octahedronMesh.quasiHarmonicSubspace
  let G := witnessGram octahedronMesh f₀ v₀ bH
  let K : ℝ → Matrix octahedronMesh.E octahedronMesh.E ℂ := fun ω ↦ -((ω ^ (2 : ℤ) : ℝ) : ℂ) • G
  let hInc : ℝ → octahedronMesh.E → ℂ := fun ω ↦
    (dualHelmholtzBasisInvComplex octahedronMesh f₀ v₀ bH)ᵀ *ᵥ witnessDualVec3 ω
  let S₀ : Matrix (octahedronMesh.HelmholtzIdx f₀ v₀) (octahedronMesh.HelmholtzIdx f₀ v₀) ℂ :=
    (1 / 2 : ℂ) • 1
  let R : ℝ → Matrix (octahedronMesh.HelmholtzIdx f₀ v₀) (octahedronMesh.HelmholtzIdx f₀ v₀) ℂ :=
    fun ω ↦ ((ω ^ (2 : ℤ) : ℝ) : ℂ) • 1
  let A := fun ω ↦ S₀ + R ω
  have hG : IsUnit G := isUnit_witnessGram octahedronMesh f₀ v₀ bH
  have hanti := isBlockAntiUpperTri3_witnessGram octahedronMesh f₀ v₀ bH
  have hMsys (ω : ℝ) :
      mfieSystemMatrix G (K ω) = ((1 / 2 : ℂ) • G) + ((ω ^ (2 : ℤ) : ℝ) : ℂ) • G := by
    rw [mfieSystemMatrix_def]; dsimp only [K]; rw [neg_smul, sub_neg_eq_add]
  have hLit : HasBlockScaling3
      (fun ω ↦ (dualHelmholtzBasisComplex octahedronMesh f₀ v₀ bH)ᵀ *
        mfieSystemMatrix G (K ω) * helmholtzBasisComplex octahedronMesh f₀ v₀ bH)
      mfieUnscaledExponentsLiteralDual :=
    mtHasBlockScaling3_congr_eventuallyEq hasBlockScaling3_witnessHalfLit
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [G, hMsys ω, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          dual_mul_witnessGram_mul])
  have hReord : HasBlockScaling3
      (fun ω ↦ (reorderedDualHelmholtzBasisComplex octahedronMesh f₀ v₀ bH)ᵀ *
        mfieSystemMatrix G (K ω) * helmholtzBasisComplex octahedronMesh f₀ v₀ bH)
      mfieUnscaledExponentsReordered :=
    mtHasBlockScaling3_congr_eventuallyEq hasBlockScaling3_witnessHalfReord
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [G, hMsys ω, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          reordered_mul_witnessGram_mul])
  have hRhs : HasVecScaling3
      (fun ω ↦ (dualHelmholtzBasisComplex octahedronMesh f₀ v₀ bH)ᵀ *ᵥ hInc ω) ![0, 0, 1] := by
    rw [show (fun ω ↦ (dualHelmholtzBasisComplex octahedronMesh f₀ v₀ bH)ᵀ *ᵥ hInc ω) =
        witnessDualVec3 from funext fun ω ↦ by
      dsimp only [hInc]
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, dualHelmholtzBasisInvComplex_mul_matrix,
        Matrix.transpose_one, Matrix.one_mulVec]]
    exact hasVecScaling3_witnessDualVec3
  have hR : HasBlockScaling3 R (fun _ _ ↦ 2) := hasBlockScaling3_const_smul_zpow 1 2
  have hAω : ∀ ω, 0 < ω → A ω = helmholtzBasisInvComplex octahedronMesh f₀ v₀ bH *
      stabilizedMFIEMatrix octahedronMesh 1 2 ω G (K ω) *
      helmholtzBasisComplex octahedronMesh f₀ v₀ bH := fun ω hω ↦ by
    rw [stabilizedMFIEMatrix_eq_inv_mul_system_mul octahedronMesh one_ne_zero two_ne_zero hω.ne' hG,
      hMsys ω, ← add_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc _ G⁻¹ G,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det G).mp hG), Matrix.mul_one,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (isUnit_mfieRightRescaling octahedronMesh one_ne_zero two_ne_zero hω.ne')),
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, helmholtzBasisInvComplex_mul_matrix,
      add_smul]
  have hStabMat : HasBlockScaling3
      (fun ω ↦ helmholtzBasisInvComplex octahedronMesh f₀ v₀ bH *
        stabilizedMFIEMatrix octahedronMesh 1 2 ω G (K ω) *
        helmholtzBasisComplex octahedronMesh f₀ v₀ bH) mfieStabilizedExponents :=
    mtHasBlockScaling3_congr_eventuallyEq (hasBlockScaling3_stabilizedMFIE_literalDual
      octahedronMesh f₀ v₀ bH one_pos zero_lt_two hG hanti (fun ω ↦ mfieSystemMatrix G (K ω)) hLit)
      (by filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
          rw [stabilizedMFIEMatrix_eq_inv_mul_system_mul octahedronMesh one_ne_zero two_ne_zero
            hω.ne' hG]
          simp only [Matrix.mul_assoc])
  have hCond := tendsto_l2CondNumber_stabilizedMFIE octahedronMesh f₀ v₀ bH A R S₀ isUnit_half_one
    (fun _ _ ↦ by norm_num) hR (fun _ ↦ rfl)
  exact ⟨f₀, v₀, bH, 1, 2, G, K, hInc, A, R, S₀, one_pos, zero_lt_two, hG, hanti,
    not_isBlockLowerTri3_invGram_literalDual octahedronMesh
      card_vertices_lt_card_faces_octahedronMesh f₀ v₀ bH hG,
    hLit, hReord, hRhs, isUnit_half_one, hR, fun _ ↦ rfl, hAω, hStabMat,
    hasVecScaling3_stabilizedMFIERhs_literalDual octahedronMesh f₀ v₀ bH one_pos zero_lt_two hG
      hanti hInc hRhs,
    hCond.1, hCond.2.1⟩

/-- **Joint Non-Vacuity Witness for Stabilized Müller on `torus7Mesh`** ($g = 1$):
there exist reference face/vertex, harmonic basis, positive physical parameters `c, d`,
invertible Gram matrix `G`, Müller system `Msys`, excitation `uInc`, and Helmholtz decomposition
`A = S₀ + R` simultaneously satisfying all hypotheses and conclusions of the stabilized Müller
literal/reordered block scaling, balanced RHS scaling, and conditioning theorems
(`MuellerScaling.lean`) as well as `0 < dim Wᴴ = 2` and the dual-basis Gram counterexample
(`MFIE.lean`). -/
theorem exists_jointWitness_stabilizedMueller_torus7Mesh :
    ∃ (f₀ : torus7Mesh.F) (v₀ : torus7Mesh.V)
      (bH : Module.Basis (Fin (Module.finrank ℝ torus7Mesh.quasiHarmonicSubspace)) ℝ
        torus7Mesh.quasiHarmonicSubspace)
      (c d : ℝ) (G : Matrix torus7Mesh.E torus7Mesh.E ℂ)
      (Msys : ℝ → Matrix (torus7Mesh.E ⊕ torus7Mesh.E) (torus7Mesh.E ⊕ torus7Mesh.E) ℂ)
      (uInc : ℝ → (torus7Mesh.E ⊕ torus7Mesh.E → ℂ))
      (A R : ℝ → Matrix (torus7Mesh.HelmholtzIdx f₀ v₀ ⊕ torus7Mesh.HelmholtzIdx f₀ v₀)
        (torus7Mesh.HelmholtzIdx f₀ v₀ ⊕ torus7Mesh.HelmholtzIdx f₀ v₀) ℂ)
      (S₀ : Matrix (torus7Mesh.HelmholtzIdx f₀ v₀ ⊕ torus7Mesh.HelmholtzIdx f₀ v₀)
        (torus7Mesh.HelmholtzIdx f₀ v₀ ⊕ torus7Mesh.HelmholtzIdx f₀ v₀) ℂ),
      0 < c ∧ 0 < d ∧ 0 < Module.finrank ℝ torus7Mesh.quasiHarmonicSubspace ∧ IsUnit G ∧
      IsBlockAntiUpperTri3
        ((dualHelmholtzBasisComplex torus7Mesh f₀ v₀ bH)ᵀ * G *
          helmholtzBasisComplex torus7Mesh f₀ v₀ bH) ∧
      ¬ IsBlockLowerTri3
          (helmholtzBasisInvComplex torus7Mesh f₀ v₀ bH * G⁻¹ *
            (dualHelmholtzBasisInvComplex torus7Mesh f₀ v₀ bH)ᵀ) ∧
      HasBlockScaling2x3
        (fun ω ↦ (muellerDualHelmholtzBasis torus7Mesh f₀ v₀ bH)ᵀ * Msys ω *
          muellerHelmholtzBasis torus7Mesh f₀ v₀ bH)
        muellerUnscaledExponentsLiteralDual ∧
      HasBlockScaling2x3
        (fun ω ↦ (muellerReorderedDualHelmholtzBasis torus7Mesh f₀ v₀ bH)ᵀ * Msys ω *
          muellerHelmholtzBasis torus7Mesh f₀ v₀ bH)
        muellerUnscaledExponentsReordered ∧
      HasVecScaling2x3
        (fun ω ↦ (muellerDualHelmholtzBasis torus7Mesh f₀ v₀ bH)ᵀ *ᵥ uInc ω)
        (fun _ ↦ ![0, 0, 1]) ∧
      IsUnit S₀ ∧ HasBlockScaling2x3 R (fun _ _ _ _ ↦ 1) ∧ (∀ ω, A ω = S₀ + R ω) ∧
      (∀ ω, 0 < ω → A ω = muellerHelmholtzBasisInv torus7Mesh f₀ v₀ bH *
        stabilizedMuellerMatrix torus7Mesh c d ω G (Msys ω) *
        muellerHelmholtzBasis torus7Mesh f₀ v₀ bH) ∧
      HasBlockScaling2x3
        (fun ω ↦ muellerHelmholtzBasisInv torus7Mesh f₀ v₀ bH *
          stabilizedMuellerMatrix torus7Mesh c d ω G (Msys ω) *
          muellerHelmholtzBasis torus7Mesh f₀ v₀ bH)
        muellerStabilizedExponents ∧
      HasVecScaling2x3
        (fun ω ↦ muellerHelmholtzBasisInv torus7Mesh f₀ v₀ bH *ᵥ
          stabilizedMuellerRhs torus7Mesh c d ω G (uInc ω))
        (fun _ _ ↦ 0) ∧
      (∀ᶠ ω in nhdsWithin (0 : ℝ) (Set.Ioi 0), IsUnit (A ω)) ∧
      Filter.Tendsto (fun ω ↦ (A ω).l2CondNumber) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds S₀.l2CondNumber) ∧
      Filter.Tendsto
        (fun ω ↦ (muellerHelmholtzBasis torus7Mesh f₀ v₀ bH * A ω *
          muellerHelmholtzBasisInv torus7Mesh f₀ v₀ bH).l2CondNumber)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (muellerHelmholtzBasis torus7Mesh f₀ v₀ bH * S₀ *
          muellerHelmholtzBasisInv torus7Mesh f₀ v₀ bH).l2CondNumber) := by
  let f₀ := Classical.arbitrary torus7Mesh.F
  let v₀ := Classical.arbitrary torus7Mesh.V
  let bH := Module.finBasis ℝ torus7Mesh.quasiHarmonicSubspace
  let G := witnessGram torus7Mesh f₀ v₀ bH
  let Msys := fun ω ↦ witnessMuellerDiagSys torus7Mesh G ω
  let uInc : ℝ → (torus7Mesh.E ⊕ torus7Mesh.E → ℂ) := fun ω ↦
    (muellerDualHelmholtzBasisInv torus7Mesh f₀ v₀ bH)ᵀ *ᵥ
      Sum.elim (witnessDualVec3 ω) (witnessDualVec3 ω)
  let S₀ : Matrix (torus7Mesh.HelmholtzIdx f₀ v₀ ⊕ torus7Mesh.HelmholtzIdx f₀ v₀)
      (torus7Mesh.HelmholtzIdx f₀ v₀ ⊕ torus7Mesh.HelmholtzIdx f₀ v₀) ℂ := (1 / 2 : ℂ) • 1
  let R := fun ω ↦ witnessMuellerDiagHelmh (α := torus7Mesh.HelmholtzIdx f₀ v₀) ω
  let A := fun ω ↦ S₀ + R ω
  have hg : 0 < Module.finrank ℝ torus7Mesh.quasiHarmonicSubspace := by
    rw [finrank_quasiHarmonicSubspace_torus7Mesh]; exact zero_lt_two
  have hG : IsUnit G := isUnit_witnessGram torus7Mesh f₀ v₀ bH
  have hanti := isBlockAntiUpperTri3_witnessGram torus7Mesh f₀ v₀ bH
  have hLit := witness_mueller_unscaled_literalDual torus7Mesh f₀ v₀ bH
  have hRhs : HasVecScaling2x3
      (fun ω ↦ (muellerDualHelmholtzBasis torus7Mesh f₀ v₀ bH)ᵀ *ᵥ uInc ω)
      (fun _ ↦ ![0, 0, 1]) := by
    rw [show (fun ω ↦ (muellerDualHelmholtzBasis torus7Mesh f₀ v₀ bH)ᵀ *ᵥ uInc ω) =
        fun ω ↦ Sum.elim (witnessDualVec3 ω) (witnessDualVec3 ω) from funext fun ω ↦ by
      dsimp only [uInc]
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, muellerDualHelmholtzBasisInv_mul_matrix,
        Matrix.transpose_one, Matrix.one_mulVec]]
    exact hasVecScaling2x3_witnessDualVec
  have hCond := tendsto_l2CondNumber_stabilizedMueller torus7Mesh f₀ v₀ bH A R S₀ isUnit_half_one
    (fun _ _ _ _ ↦ le_rfl) hasBlockScaling2x3_witnessMuellerDiagHelmh (fun _ ↦ rfl)
  exact ⟨f₀, v₀, bH, 1, 2, G, Msys, uInc, A, R, S₀, one_pos, zero_lt_two, hg, hG, hanti,
    not_isBlockLowerTri3_invGram_literalDual torus7Mesh
      card_vertices_lt_card_faces_torus7Mesh f₀ v₀ bH hG,
    hLit, witness_mueller_unscaled_reordered torus7Mesh f₀ v₀ bH, hRhs, isUnit_half_one,
    hasBlockScaling2x3_witnessMuellerDiagHelmh, fun _ ↦ rfl,
    fun ω hω ↦ by simpa only [stabilizedMuellerMatrix_def, Matrix.mul_assoc] using
      (witness_mueller_stabilized_eq torus7Mesh f₀ v₀ bH one_ne_zero two_ne_zero hω.ne' hG).symm,
    hasBlockScaling2x3_stabilizedMuellerMatrix_literalDual torus7Mesh f₀ v₀ bH one_pos zero_lt_two
      hG hanti Msys hLit,
    hasVecScaling2x3_stabilizedMuellerRhs_literalDual torus7Mesh f₀ v₀ bH one_pos zero_lt_two hG
      hanti uInc hRhs,
    hCond.1, hCond.2.1, hCond.2.2⟩

/-- **Joint Non-Vacuity Witness for 2-Subdomain Stabilized Multitrace Müller** (`Fin 2`,
`![octahedronMesh, torus7Mesh]` with $g_0 = 0, g_1 = 1$, distinct local parameters `cLoc, dLoc`,
and nonzero inter-subdomain coupling): all standing and local hypotheses and conclusions of
`hasBlockScaling2x3_stabilizedMTMueller_literalDual`,
`hasBlockScaling2x3_stabilizedMTMueller_reorderedDual`,
`hasVecScaling2x3_stabilizedMTMuellerRhs_literalDual`, and
`tendsto_l2CondNumber_stabilizedMTMueller` hold simultaneously. -/
theorem exists_jointWitness_stabilizedMTMueller_octahedron_torus7 :
    let M : Fin 2 → ClosedOrientableSurfaceMesh := ![octahedronMesh, torus7Mesh]
    ∃ (f₀ : ∀ k, (M k).F) (v₀ : ∀ k, (M k).V)
      (bH : ∀ k, Module.Basis (Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace)) ℝ
        (M k).quasiHarmonicSubspace)
      (cLoc dLoc : Fin 2 → ℝ) (G : ∀ k : Fin 2, Matrix (M k).E (M k).E ℂ)
      (Msys : ℝ → Matrix (MTTrialIdx M) (MTTrialIdx M) ℂ)
      (uInc : ℝ → (MTTrialIdx M → ℂ))
      (A R : ℝ → Matrix (MTHelmholtzIdx M f₀ v₀) (MTHelmholtzIdx M f₀ v₀) ℂ)
      (S₀ : Matrix (MTHelmholtzIdx M f₀ v₀) (MTHelmholtzIdx M f₀ v₀) ℂ),
      (∀ k, 0 < cLoc k) ∧ (∀ k, 0 < dLoc k) ∧
      Module.finrank ℝ (M 0).quasiHarmonicSubspace = 0 ∧
      Module.finrank ℝ (M 1).quasiHarmonicSubspace = 2 ∧
      (∀ k, IsUnit (G k)) ∧
      (∀ k, IsBlockAntiUpperTri3
        ((dualHelmholtzBasisComplex (M k) (f₀ k) (v₀ k) (bH k))ᵀ * G k *
          helmholtzBasisComplex (M k) (f₀ k) (v₀ k) (bH k))) ∧
      (∀ k, ¬ IsBlockLowerTri3
        (helmholtzBasisInvComplex (M k) (f₀ k) (v₀ k) (bH k) * (G k)⁻¹ *
          (dualHelmholtzBasisInvComplex (M k) (f₀ k) (v₀ k) (bH k))ᵀ)) ∧
      (∀ ω, 0 < ω → mtBlock (Msys ω) 0 1 ≠ 0) ∧
      (∀ j k : Fin 2, HasBlockScaling2x3
        (fun ω ↦ mtBlock ((mtMuellerDualHelmholtzBasis M f₀ v₀ bH)ᵀ * Msys ω *
          mtMuellerHelmholtzBasis M f₀ v₀ bH) j k)
        muellerUnscaledExponentsLiteralDual) ∧
      (∀ j k : Fin 2, HasBlockScaling2x3
        (fun ω ↦ mtBlock ((mtMuellerReorderedDualHelmholtzBasis M f₀ v₀ bH)ᵀ * Msys ω *
          mtMuellerHelmholtzBasis M f₀ v₀ bH) j k)
        muellerUnscaledExponentsReordered) ∧
      (∀ k : Fin 2, HasVecScaling2x3
        (fun ω ↦ (muellerDualHelmholtzBasis (M k) (f₀ k) (v₀ k) (bH k))ᵀ *ᵥ
          mtVecBlock (uInc ω) k)
        (fun _ ↦ ![0, 0, 1])) ∧
      IsUnit S₀ ∧ (∀ j k : Fin 2, HasBlockScaling2x3 (fun ω ↦ mtBlock (R ω) j k)
        (fun _ _ _ _ ↦ 1)) ∧ (∀ ω, A ω = S₀ + R ω) ∧
      (∀ ω, 0 < ω → A ω = mtMuellerHelmholtzBasisInv M f₀ v₀ bH *
        stabilizedMTMuellerMatrix M cLoc dLoc ω G (Msys ω) *
        mtMuellerHelmholtzBasis M f₀ v₀ bH) ∧
      (∀ j k : Fin 2, HasBlockScaling2x3
        (fun ω ↦ mtBlock (mtMuellerHelmholtzBasisInv M f₀ v₀ bH *
          stabilizedMTMuellerMatrix M cLoc dLoc ω G (Msys ω) *
          mtMuellerHelmholtzBasis M f₀ v₀ bH) j k)
        muellerStabilizedExponents) ∧
      (∀ k : Fin 2, HasVecScaling2x3
        (fun ω ↦ muellerHelmholtzBasisInv (M k) (f₀ k) (v₀ k) (bH k) *ᵥ
          mtVecBlock (stabilizedMTMuellerRhs M cLoc dLoc ω G (uInc ω)) k)
        (fun _ _ ↦ 0)) ∧
      (∀ᶠ ω in nhdsWithin (0 : ℝ) (Set.Ioi 0), IsUnit (A ω)) ∧
      Filter.Tendsto (fun ω ↦ (A ω).l2CondNumber) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds S₀.l2CondNumber) ∧
      Filter.Tendsto
        (fun ω ↦ (mtMuellerHelmholtzBasis M f₀ v₀ bH * A ω *
          mtMuellerHelmholtzBasisInv M f₀ v₀ bH).l2CondNumber)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (mtMuellerHelmholtzBasis M f₀ v₀ bH * S₀ *
          mtMuellerHelmholtzBasisInv M f₀ v₀ bH).l2CondNumber) := by
  let M : Fin 2 → ClosedOrientableSurfaceMesh := ![octahedronMesh, torus7Mesh]
  let f₀ : ∀ k, (M k).F := fun k ↦ Classical.arbitrary (M k).F
  let v₀ : ∀ k, (M k).V := fun k ↦ Classical.arbitrary (M k).V
  let bH : ∀ k, Module.Basis (Fin (Module.finrank ℝ (M k).quasiHarmonicSubspace)) ℝ
      (M k).quasiHarmonicSubspace := fun k ↦ Module.finBasis ℝ (M k).quasiHarmonicSubspace
  let cLoc : Fin 2 → ℝ := ![1, 2]; let dLoc : Fin 2 → ℝ := ![2, 3]
  let G := fun k ↦ witnessGram (M k) (f₀ k) (v₀ k) (bH k)
  let H := fun k ↦ muellerHelmholtzBasis (M k) (f₀ k) (v₀ k) (bH k)
  let Hinv := fun k ↦ muellerHelmholtzBasisInv (M k) (f₀ k) (v₀ k) (bH k)
  let D := fun k ↦ muellerDualHelmholtzBasis (M k) (f₀ k) (v₀ k) (bH k)
  let Dr := fun k ↦ muellerReorderedDualHelmholtzBasis (M k) (f₀ k) (v₀ k) (bH k)
  let Gm := fun k ↦ muellerGramMatrix (G k)
  let Pr := fun ω k ↦ muellerRescaling (M k) (cLoc k) (dLoc k) ω
  let Jblk (j k : Fin 2) : Matrix ((M j).HelmholtzIdx (f₀ j) (v₀ j) ⊕
      (M j).HelmholtzIdx (f₀ j) (v₀ j))
      ((M k).HelmholtzIdx (f₀ k) (v₀ k) ⊕ (M k).HelmholtzIdx (f₀ k) (v₀ k)) ℂ :=
    Matrix.of fun _ _ ↦ 1
  let C (j k : Fin 2) := Gm j * H j * Jblk j k * Hinv k
  let Msys : ℝ → Matrix (MTTrialIdx M) (MTTrialIdx M) ℂ := fun ω ↦
    mtDiag (fun k ↦ witnessMuellerDiagSys (M k) (G k) ω) +
      mtOffDiag (fun j k ↦ ((ω ^ (2 : ℤ) : ℝ) : ℂ) • C j k)
  let uInc : ℝ → (MTTrialIdx M → ℂ) := fun ω ↦
    (mtMuellerDualHelmholtzBasisInv M f₀ v₀ bH)ᵀ *ᵥ
      fun ⟨_, x⟩ ↦ Sum.elim (witnessDualVec3 ω) (witnessDualVec3 ω) x
  let S₀ : Matrix (MTHelmholtzIdx M f₀ v₀) (MTHelmholtzIdx M f₀ v₀) ℂ := (1 / 2 : ℂ) • 1
  let Roff (ω : ℝ) (j k : Fin 2) := ((ω ^ (2 : ℤ) : ℝ) : ℂ) •
    ((Hinv j * (Pr ω j)⁻¹ * H j) * Jblk j k * (Hinv k * Pr ω k * H k))
  let R : ℝ → Matrix (MTHelmholtzIdx M f₀ v₀) (MTHelmholtzIdx M f₀ v₀) ℂ := fun ω ↦
    mtDiag (fun _ ↦ witnessMuellerDiagHelmh ω) + mtOffDiag (Roff ω)
  let A := fun ω ↦ S₀ + R ω
  have hc : ∀ k, 0 < cLoc k := fun k ↦ by fin_cases k <;> norm_num [cLoc]
  have hd : ∀ k, 0 < dLoc k := fun k ↦ by fin_cases k <;> norm_num [dLoc]
  have hG : ∀ k, IsUnit (G k) := fun k ↦ isUnit_witnessGram (M k) (f₀ k) (v₀ k) (bH k)
  have hGdet (l : Fin 2) : IsUnit (Gm l).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_muellerGramMatrix (hG l))
  have hHH (l : Fin 2) : Hinv l * H l = 1 := muellerHelmholtzBasisInv_mul_matrix ..
  have hanti := fun k ↦ isBlockAntiUpperTri3_witnessGram (M k) (f₀ k) (v₀ k) (bH k)
  have hnot : ∀ k, ¬ IsBlockLowerTri3 (helmholtzBasisInvComplex (M k) (f₀ k) (v₀ k) (bH k) *
      (G k)⁻¹ * (dualHelmholtzBasisInvComplex (M k) (f₀ k) (v₀ k) (bH k))ᵀ) := fun k ↦ by
    fin_cases k
    · exact not_isBlockLowerTri3_invGram_literalDual octahedronMesh
        card_vertices_lt_card_faces_octahedronMesh (f₀ 0) (v₀ 0) (bH 0) (hG 0)
    · exact not_isBlockLowerTri3_invGram_literalDual torus7Mesh
        card_vertices_lt_card_faces_torus7Mesh (f₀ 1) (v₀ 1) (bH 1) (hG 1)
  have hMblock_eq (k : Fin 2) (ω : ℝ) :
      mtBlock (Msys ω) k k = witnessMuellerDiagSys (M k) (G k) ω := by
    dsimp only [Msys]; rw [mtBlock_add, mtBlock_mtDiag_eq, mtBlock_mtOffDiag_eq, add_zero]
  have hMblock_ne {j k : Fin 2} (hjk : j ≠ k) (ω : ℝ) :
      mtBlock (Msys ω) j k = ((ω ^ (2 : ℤ) : ℝ) : ℂ) • C j k := by
    dsimp only [Msys]
    rw [mtBlock_add, mtBlock_mtDiag_ne _ hjk, mtBlock_mtOffDiag_ne _ hjk, zero_add]
  have hCoup : ∀ ω, 0 < ω → mtBlock (Msys ω) 0 1 ≠ 0 := fun ω hω h0 ↦ by
    have hmul : (Hinv 0 * (Gm 0)⁻¹) * mtBlock (Msys ω) 0 1 * H 1 = 0 := by
      rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    rw [hMblock_ne (by decide : (0 : Fin 2) ≠ 1) ω, Matrix.mul_smul, Matrix.smul_mul] at hmul
    have heq : (Hinv 0 * (Gm 0)⁻¹) * C 0 1 * H 1 = Jblk 0 1 := by
      dsimp only [C]; simp only [Matrix.mul_assoc, hHH 1, Matrix.mul_one]
      rw [← Matrix.mul_assoc (Gm 0)⁻¹, Matrix.nonsing_inv_mul _ (hGdet 0), Matrix.one_mul,
        ← Matrix.mul_assoc (Hinv 0), hHH 0, Matrix.one_mul]
    rw [heq] at hmul
    obtain ⟨f0', hf0'⟩ := exists_ne_face (M 0) (f₀ 0)
    obtain ⟨f1', hf1'⟩ := exists_ne_face (M 1) (f₀ 1)
    have h1 := congrFun (congrFun hmul (Sum.inl (Sum.inl ⟨f0', hf0'⟩)))
      (Sum.inl (Sum.inl ⟨f1', hf1'⟩))
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, Matrix.zero_apply,
      Jblk] at h1
    exact (zpow_ne_zero 2 hω.ne') (Complex.ofReal_eq_zero.mp h1)
  have hLit : ∀ j k : Fin 2, HasBlockScaling2x3
      (fun ω ↦ mtBlock ((mtMuellerDualHelmholtzBasis M f₀ v₀ bH)ᵀ * Msys ω *
        mtMuellerHelmholtzBasis M f₀ v₀ bH) j k)
      muellerUnscaledExponentsLiteralDual := fun j k ↦ by
    simp_rw [mtBlock_dualHelmholtz_conj]
    by_cases hjk : j = k
    · subst hjk; simpa only [hMblock_eq] using
        witness_mueller_unscaled_literalDual (M j) (f₀ j) (v₀ j) (bH j)
    · let S := antiDiagSwap {f : (M j).F // f ≠ f₀ j}
        (Fin (Module.finrank ℝ (M j).quasiHarmonicSubspace)) {v : (M j).V // v ≠ v₀ j} ℂ
      let K₀ := Matrix.fromBlocks S 0 0 S * Jblk j k
      rw [show (fun ω ↦ (D j)ᵀ * mtBlock (Msys ω) j k * H k) =
          fun ω ↦ ((ω ^ (2 : ℤ) : ℝ) : ℂ) • K₀ from funext fun ω ↦ by
        rw [hMblock_ne hjk ω, Matrix.mul_smul, Matrix.smul_mul]; congr 1
        dsimp only [C]; simp only [Matrix.mul_assoc, hHH k, Matrix.mul_one]
        rw [← Matrix.mul_assoc (D j)ᵀ, ← Matrix.mul_assoc ((D j)ᵀ * Gm j),
          dual_mul_muellerGram_mul]]
      exact (hasBlockScaling2x3_const_smul_zpow K₀ 2).mono fun r c a b ↦ by
        by_cases hrc : r = c <;> fin_cases a <;> fin_cases b <;>
          simp [hrc, muellerUnscaledExponentsLiteralDual_apply]
  have hReord : ∀ j k : Fin 2, HasBlockScaling2x3
      (fun ω ↦ mtBlock ((mtMuellerReorderedDualHelmholtzBasis M f₀ v₀ bH)ᵀ * Msys ω *
        mtMuellerHelmholtzBasis M f₀ v₀ bH) j k)
      muellerUnscaledExponentsReordered := fun j k ↦ by
    simp_rw [mtBlock_reorderedDualHelmholtz_conj]
    by_cases hjk : j = k
    · subst hjk; simpa only [hMblock_eq] using
        witness_mueller_unscaled_reordered (M j) (f₀ j) (v₀ j) (bH j)
    · rw [show (fun ω ↦ (Dr j)ᵀ * mtBlock (Msys ω) j k * H k) =
          fun ω ↦ ((ω ^ (2 : ℤ) : ℝ) : ℂ) • Jblk j k from funext fun ω ↦ by
        rw [hMblock_ne hjk ω, Matrix.mul_smul, Matrix.smul_mul]; congr 1
        dsimp only [C]; simp only [Matrix.mul_assoc, hHH k, Matrix.mul_one]
        rw [← Matrix.mul_assoc (Dr j)ᵀ, ← Matrix.mul_assoc ((Dr j)ᵀ * Gm j),
          reordered_mul_muellerGram_mul, Matrix.one_mul]]
      exact (hasBlockScaling2x3_const_smul_zpow (Jblk j k) 2).mono fun r c a b ↦ by
        by_cases hrc : r = c <;> fin_cases a <;> fin_cases b <;>
          simp [hrc, muellerUnscaledExponentsReordered_apply]
  have hRhs : ∀ k : Fin 2, HasVecScaling2x3
      (fun ω ↦ (D k)ᵀ *ᵥ mtVecBlock (uInc ω) k) (fun _ ↦ ![0, 0, 1]) := fun k ↦ by
    rw [show (fun ω ↦ (D k)ᵀ *ᵥ mtVecBlock (uInc ω) k) =
        fun ω ↦ Sum.elim (witnessDualVec3 ω) (witnessDualVec3 ω) from funext fun ω ↦ by
      dsimp only [uInc, D]
      rw [mtMuellerDualHelmholtzBasisInv_def, mtDiag_transpose, mtVecBlock_mtDiag_mulVec,
        mtVecBlock_def, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
        muellerDualHelmholtzBasisInv_mul_matrix, Matrix.transpose_one, Matrix.one_mulVec]]
    exact hasVecScaling2x3_witnessDualVec
  have hR : ∀ j k : Fin 2, HasBlockScaling2x3 (fun ω ↦ mtBlock (R ω) j k) (fun _ _ _ _ ↦ 1) :=
    fun j k ↦ by
      by_cases hjk : j = k
      · subst hjk
        rw [show (fun ω ↦ mtBlock (R ω) j j) = witnessMuellerDiagHelmh from funext fun ω ↦ by
          dsimp only [R]; rw [mtBlock_add, mtBlock_mtDiag_eq, mtBlock_mtOffDiag_eq, add_zero]]
        exact hasBlockScaling2x3_witnessMuellerDiagHelmh
      · rw [show (fun ω ↦ mtBlock (R ω) j k) = fun ω ↦ Roff ω j k from funext fun ω ↦ by
          dsimp only [R]; rw [mtBlock_add, mtBlock_mtDiag_ne _ hjk, mtBlock_mtOffDiag_ne _ hjk,
            zero_add]]
        have hJ : HasBlockScaling2x3 (fun _ : ℝ ↦ Jblk j k) (fun _ _ _ _ ↦ 0) :=
          (hasBlockScaling2x3_iff _ _).mpr fun r c ↦ HasBlockScaling3.const (block2 (Jblk j k) r c)
        refine mtHasBlockScaling2x3_congr_eventuallyEq
          ((hasBlockScaling2x3_smul_zpow ((hJ.mul_blockDiag2x3
            (mtRightRescaling_diag_exponents (cLoc k) (dLoc k))).blockDiag2x3_mul
            (mtInvRightRescaling_diag_exponents (hc j) (hd j))) 2).mono fun _ _ a b ↦ by
            fin_cases a <;> fin_cases b <;> norm_num) ?_
        filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
        dsimp only [Roff, H, Hinv, Pr, mtInvRightRescalingFactor, mtRightRescalingFactor]
        rw [muellerHelmholtzBasisInv_mul_muellerRescaling_mul,
          muellerHelmholtzBasisInv_mul_inv_muellerRescaling_mul (M j) (f₀ j) (v₀ j) (bH j)
            (hc j).ne' (hd j).ne' hω.ne', Matrix.mul_assoc]; rfl
  have hAω : ∀ ω, 0 < ω → A ω = mtMuellerHelmholtzBasisInv M f₀ v₀ bH *
      stabilizedMTMuellerMatrix M cLoc dLoc ω G (Msys ω) *
      mtMuellerHelmholtzBasis M f₀ v₀ bH := fun ω hω ↦ ext_mtBlock fun j k ↦ by
    rw [mtBlock_helmholtz_stabilizedMTMuellerMatrix M f₀ v₀ bH (fun l ↦ (hc l).ne')
      (fun l ↦ (hd l).ne') hω.ne' hG (Msys ω) j k]
    by_cases hjk : j = k
    · subst hjk
      rw [hMblock_eq j ω, witness_mueller_stabilized_eq (M j) (f₀ j) (v₀ j) (bH j)
        (hc j).ne' (hd j).ne' hω.ne' (hG j)]
      dsimp only [A, S₀, R]
      rw [mtBlock_add, mtBlock_add, mtBlock_mtDiag_eq, mtBlock_mtOffDiag_eq, add_zero,
        show mtBlock ((1 / 2 : ℂ) • (1 : Matrix (MTHelmholtzIdx M f₀ v₀) _ ℂ)) j j =
          (1 / 2 : ℂ) • 1 from by ext a b; simp [mtBlock_apply, Matrix.one_apply]]
    · rw [hMblock_ne hjk ω]
      dsimp only [A, S₀, R]
      rw [mtBlock_add, mtBlock_add, mtBlock_mtDiag_ne _ hjk, mtBlock_mtOffDiag_ne _ hjk, zero_add,
        show mtBlock ((1 / 2 : ℂ) • (1 : Matrix (MTHelmholtzIdx M f₀ v₀) _ ℂ)) j k = 0 from by
          ext a b; simp [mtBlock_apply, hjk], zero_add]
      dsimp only [C, Roff, H, Hinv, Gm, Pr]
      simp only [Matrix.mul_smul, Matrix.smul_mul]
      congr 1; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (muellerGramMatrix (G j))⁻¹ (muellerGramMatrix (G j)),
        Matrix.nonsing_inv_mul _ (hGdet j), Matrix.one_mul]
  have hCond := tendsto_l2CondNumber_stabilizedMTMueller M f₀ v₀ bH A R S₀ isUnit_half_one
    (fun _ _ _ _ _ _ ↦ le_rfl) hR (fun _ ↦ rfl)
  exact ⟨f₀, v₀, bH, cLoc, dLoc, G, Msys, uInc, A, R, S₀, hc, hd,
    finrank_quasiHarmonicSubspace_octahedronMesh, finrank_quasiHarmonicSubspace_torus7Mesh,
    hG, hanti, hnot, hCoup, hLit, hReord, hRhs, isUnit_half_one, hR, fun _ ↦ rfl, hAω,
    hasBlockScaling2x3_stabilizedMTMueller_literalDual M f₀ v₀ bH hc hd hG hanti Msys hLit,
    hasVecScaling2x3_stabilizedMTMuellerRhs_literalDual M f₀ v₀ bH hc hd hG hanti uInc hRhs,
    hCond.1, hCond.2.1, hCond.2.2⟩

end JointNonVacuityWitnesses

end Papers.arxiv_2608_08314
