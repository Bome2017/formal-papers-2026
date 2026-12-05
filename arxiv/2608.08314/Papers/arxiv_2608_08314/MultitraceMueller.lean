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
public import PaperLib.NumericalAnalysis.BoundaryElement.BlockVectorScaling
public import PaperLib.NumericalAnalysis.BoundaryElement.ProjectionRescaling
public import PaperLib.NumericalAnalysis.BoundaryElement.QuasiHelmholtzProjector
public import PaperLib.NumericalAnalysis.BoundaryElement.SurfaceMeshExt
public import Papers.arxiv_2608_08314.GalerkinMatrices
public import Papers.arxiv_2608_08314.IntegralOperators
public import Papers.arxiv_2608_08314.MFIE
public import Papers.arxiv_2608_08314.Mueller
public import Papers.arxiv_2608_08314.MultitraceGeometry

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Multitrace Müller Integral Equation and Low-Frequency Stabilization

Formalization under standard Lean axioms of Section IV (, lines 539–636)
of Chien V. Le and Kristof Cools, *Suppressing Low-Frequency Cancellation Errors in Far-Field
Computation with the MFIE, Müller, and Multitrace Müller Integral Equations* (`arXiv:2608.08314v1`).

## Main declarations

* Composite indices & block algebra: `MTTrialIdx`, `MTHelmholtzIdx`, `MTDualHelmholtzIdx`,
  `mtBlock`, `mtVecBlock`, `mtDiag`.
* Continuous MT-Müller & interface restriction: `mtGeometricIdentity`, `mtGeometricIdentityMatrix`,
  `mtGeometricIdentityMatrix_disjoint`, `mtGeometricIdentity_interface_cancellation`,
  `mtMuellerDiagOp`, `mtMuellerOffDiagOp`, `mtMuellerOffDiagOp_comb_eq_ext`,
  `mtMuellerSubdomainAction`, `mtMuellerContinuousEq`, `mtMuellerContinuousEq_unit_iff`.
* Discretized MT-Müller & product spaces: `mtSingleLayerOpMatrix`, `mtSingleLayerOpExtMatrix`,
  `mtSingleLayerOffDiagMatrix_eq_ext`, `mtSingleLayerOffDiagMatrix_sub_eq_ext`,
  `mtMuellerSubdomainBlock`, `mtMuellerSystemMatrix`, `mtMuellerRhsVector`,
  `mtMuellerSystemMatrix_eq_singleLayerExt`, `nonconformal_mesh_independence`,
  `singleTrace_bc_junction_obstruction`, `singleTrace_conforming_subspace_not_dual`,
  `singleTrace_bc_junction_obstruction_witness`.
* Stabilized MT-Müller: `mtMuellerGramMatrix`, `mtMuellerStarProjector`,
  `mtMuellerSolenoidalProjector`, `mtMuellerRescaling`, `mtMuellerParamRatio`,
  `mtMuellerRescaling_param_ratio`, `stabilizedMTMuellerMatrix`, `stabilizedMTMuellerRhs`,
  `stabilizedMTMueller_mulVec_iff`, `hasVecScaling_mtMuellerAuxUnknown`.

## Source correspondence

* `arXiv_qHP_MFIE_Mueller.tex` (Section IV, lines 539–636):
  * , ,
    (lines 564–596): `mtGeometricIdentity`, `mtGeometricIdentity_interface_cancellation`,
    `mtMuellerDiagOp`, `mtMuellerOffDiagOp`, `mtMuellerOffDiagOp_comb_eq_ext`,
    `mtMuellerSubdomainAction`, `mtMuellerContinuousEq`, `mtMuellerContinuousEq_unit_iff`.
  *  (lines 546, 598–615): `MTTrialIdx`, `MTHelmholtzIdx`,
    `MTDualHelmholtzIdx`, `mtGeometricIdentityMatrix`, `mtMuellerSubdomainBlock`,
    `mtMuellerSystemMatrix`, `mtMuellerRhsVector`, `mtMuellerSystemMatrix_eq_singleLayerExt`,
    `nonconformal_mesh_independence`, `singleTrace_bc_junction_obstruction`,
    `singleTrace_conforming_subspace_not_dual`, `singleTrace_bc_junction_obstruction_witness`.
  *  (lines 618–636): `mtMuellerGramMatrix`,
    `mtMuellerStarProjector`, `mtMuellerSolenoidalProjector`, `mtMuellerRescaling`,
    `mtMuellerParamRatio`, `mtMuellerRescaling_param_ratio`, `stabilizedMTMuellerMatrix`,
    `stabilizedMTMuellerRhs`, `stabilizedMTMueller_mulVec_iff`, `hasVecScaling_mtMuellerAuxUnknown`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_08314

open Asymptotics BoundaryElement Filter MeasureTheory Set
open scoped Matrix Topology

/-! ### Composite Index Types and Subdomain Block Algebra -/

section CompositeBlocks

/-- Global RWG/BC trial-space index $\bigsqcup_{k \in \iota} (\mathcal{E}_k \sqcup \mathcal{E}_k)$
for the composite multitrace product spaces. -/
abbrev MTTrialIdx {ι : Type*} (M : ι → ClosedOrientableSurfaceMesh) : Type _ :=
  (k : ι) × ((M k).E ⊕ (M k).E)

/-- Global discrete RWG Helmholtz-basis index
$\bigsqcup_{k \in \iota} (\mathcal{H}_k \sqcup \mathcal{H}_k)$. -/
abbrev MTHelmholtzIdx {ι : Type*} (M : ι → ClosedOrientableSurfaceMesh)
    (f₀ : ∀ k, (M k).F) (v₀ : ∀ k, (M k).V) : Type _ :=
  (k : ι) × ((M k).HelmholtzIdx (f₀ k) (v₀ k) ⊕ (M k).HelmholtzIdx (f₀ k) (v₀ k))

/-- Global discrete BC dual Helmholtz-basis index
$\bigsqcup_{k \in \iota} (\widetilde{\mathcal{H}}_k \sqcup \widetilde{\mathcal{H}}_k)$. -/
abbrev MTDualHelmholtzIdx {ι : Type*} (M : ι → ClosedOrientableSurfaceMesh)
    (f₀ : ∀ k, (M k).F) (v₀ : ∀ k, (M k).V) : Type _ :=
  (k : ι) × ((M k).DualHelmholtzIdx (f₀ k) (v₀ k) ⊕ (M k).DualHelmholtzIdx (f₀ k) (v₀ k))

/-- Extracts the $(j, k)$ subdomain block from a composite multitrace matrix. -/
def mtBlock {ι : Type*} {α β : ι → Type*}
    (A : Matrix ((k : ι) × (α k ⊕ α k)) ((k : ι) × (β k ⊕ β k)) ℂ) (j k : ι) :
    Matrix (α j ⊕ α j) (β k ⊕ β k) ℂ := Matrix.of fun r c ↦ A ⟨j, r⟩ ⟨k, c⟩

/-- Definitional expansion of `mtBlock`. -/
lemma mtBlock_def {ι : Type*} {α β : ι → Type*}
    (A : Matrix ((k : ι) × (α k ⊕ α k)) ((k : ι) × (β k ⊕ β k)) ℂ) (j k : ι) :
    mtBlock A j k = Matrix.of fun r c ↦ A ⟨j, r⟩ ⟨k, c⟩ := by rfl

@[simp, grind =] theorem mtBlock_apply {ι : Type*} {α β : ι → Type*}
    (A : Matrix ((k : ι) × (α k ⊕ α k)) ((k : ι) × (β k ⊕ β k)) ℂ) (j k : ι)
    (r : α j ⊕ α j) (c : β k ⊕ β k) : mtBlock A j k r c = A ⟨j, r⟩ ⟨k, c⟩ := by rfl

@[simp, grind =] theorem mtBlock_zero {ι : Type*} {α β : ι → Type*} (j k : ι) :
    mtBlock (0 : Matrix ((k : ι) × (α k ⊕ α k)) ((k : ι) × (β k ⊕ β k)) ℂ) j k = 0 := by
  ext r c; rfl

@[simp, grind =] theorem mtBlock_add {ι : Type*} {α β : ι → Type*}
    (A B : Matrix ((k : ι) × (α k ⊕ α k)) ((k : ι) × (β k ⊕ β k)) ℂ) (j k : ι) :
    mtBlock (A + B) j k = mtBlock A j k + mtBlock B j k := by ext r c; rfl

@[simp, grind =] theorem mtBlock_sub {ι : Type*} {α β : ι → Type*}
    (A B : Matrix ((k : ι) × (α k ⊕ α k)) ((k : ι) × (β k ⊕ β k)) ℂ) (j k : ι) :
    mtBlock (A - B) j k = mtBlock A j k - mtBlock B j k := by ext r c; rfl

@[simp, grind =] theorem mtBlock_smul {ι : Type*} {α β : ι → Type*} (a : ℂ)
    (A : Matrix ((k : ι) × (α k ⊕ α k)) ((k : ι) × (β k ⊕ β k)) ℂ) (j k : ι) :
    mtBlock (a • A) j k = a • mtBlock A j k := by ext r c; rfl

/-- Extracts the $k$-th subdomain slice of a composite multitrace vector. -/
def mtVecBlock {ι : Type*} {α : ι → Type*} (v : (k : ι) × (α k ⊕ α k) → ℂ) (k : ι) :
    α k ⊕ α k → ℂ := fun r ↦ v ⟨k, r⟩

/-- Definitional expansion of `mtVecBlock`. -/
lemma mtVecBlock_def {ι : Type*} {α : ι → Type*} (v : (k : ι) × (α k ⊕ α k) → ℂ) (k : ι) :
    mtVecBlock v k = fun r ↦ v ⟨k, r⟩ := by rfl

@[simp, grind =] theorem mtVecBlock_apply {ι : Type*} {α : ι → Type*}
    (v : (k : ι) × (α k ⊕ α k) → ℂ) (k : ι) (r : α k ⊕ α k) :
    mtVecBlock v k r = v ⟨k, r⟩ := by rfl

@[simp, grind =] theorem mtVecBlock_add {ι : Type*} {α : ι → Type*}
    (u v : (k : ι) × (α k ⊕ α k) → ℂ) (k : ι) :
    mtVecBlock (u + v) k = mtVecBlock u k + mtVecBlock v k := by ext r; rfl

@[simp, grind =] theorem mtVecBlock_sub {ι : Type*} {α : ι → Type*}
    (u v : (k : ι) × (α k ⊕ α k) → ℂ) (k : ι) :
    mtVecBlock (u - v) k = mtVecBlock u k - mtVecBlock v k := by ext r; rfl

@[simp, grind =] theorem mtVecBlock_smul {ι : Type*} {α : ι → Type*} (a : ℂ)
    (v : (k : ι) × (α k ⊕ α k) → ℂ) (k : ι) :
    mtVecBlock (a • v) k = a • mtVecBlock v k := by ext r; rfl

/-- Subdomain-block-diagonal matrix $\mathrm{diag}(B_k)_{k \in \iota}$. -/
def mtDiag {ι : Type*} [DecidableEq ι] {α β : ι → Type*}
    (B : ∀ k : ι, Matrix (α k) (β k) ℂ) : Matrix ((k : ι) × α k) ((k : ι) × β k) ℂ :=
  Matrix.blockDiagonal' B

/-- Definitional expansion of `mtDiag`. -/
lemma mtDiag_def {ι : Type*} [DecidableEq ι] {α β : ι → Type*}
    (B : ∀ k : ι, Matrix (α k) (β k) ℂ) : mtDiag B = Matrix.blockDiagonal' B := by rfl

@[simp, grind =] theorem mtDiag_apply_eq {ι : Type*} [DecidableEq ι] {α β : ι → Type*}
    (B : ∀ k : ι, Matrix (α k) (β k) ℂ) (k : ι) (r : α k) (c : β k) :
    mtDiag B ⟨k, r⟩ ⟨k, c⟩ = B k r c := by rw [mtDiag_def, Matrix.blockDiagonal'_apply_eq]

theorem mtDiag_apply_ne {ι : Type*} [DecidableEq ι] {α β : ι → Type*}
    (B : ∀ k : ι, Matrix (α k) (β k) ℂ) {j k : ι} (h : j ≠ k) (r : α j) (c : β k) :
    mtDiag B ⟨j, r⟩ ⟨k, c⟩ = 0 := by rw [mtDiag_def, Matrix.blockDiagonal'_apply_ne _ _ _ h]

@[simp] theorem mtBlock_mtDiag_eq {ι : Type*} [DecidableEq ι] {α β : ι → Type*}
    (B : ∀ k : ι, Matrix (α k ⊕ α k) (β k ⊕ β k) ℂ) (k : ι) :
    mtBlock (mtDiag B) k k = B k := by ext r c; simp

theorem mtBlock_mtDiag_ne {ι : Type*} [DecidableEq ι] {α β : ι → Type*}
    (B : ∀ k : ι, Matrix (α k ⊕ α k) (β k ⊕ β k) ℂ) {j k : ι} (h : j ≠ k) :
    mtBlock (mtDiag B) j k = 0 := by
  ext r c; rw [mtBlock_apply, mtDiag_apply_ne B h, Matrix.zero_apply]

theorem mtDiag_one {ι : Type*} [DecidableEq ι] {α : ι → Type*} [∀ k, DecidableEq (α k)] :
    mtDiag (fun k ↦ (1 : Matrix (α k) (α k) ℂ)) = 1 := by
  rw [mtDiag_def]; exact Matrix.blockDiagonal'_one

theorem mtDiag_add {ι : Type*} [DecidableEq ι] {α β : ι → Type*}
    (A B : ∀ k : ι, Matrix (α k) (β k) ℂ) :
    mtDiag (fun k ↦ A k + B k) = mtDiag A + mtDiag B := by
  rw [mtDiag_def, mtDiag_def, mtDiag_def]; exact Matrix.blockDiagonal'_add A B

theorem mtDiag_smul {ι : Type*} [DecidableEq ι] {α β : ι → Type*} (a : ℂ)
    (A : ∀ k : ι, Matrix (α k) (β k) ℂ) :
    mtDiag (fun k ↦ a • A k) = a • mtDiag A := by
  rw [mtDiag_def, mtDiag_def]; exact Matrix.blockDiagonal'_smul a A

theorem mtDiag_conjTranspose {ι : Type*} [DecidableEq ι] {α β : ι → Type*}
    (A : ∀ k : ι, Matrix (α k) (β k) ℂ) : (mtDiag A)ᴴ = mtDiag (fun k ↦ (A k)ᴴ) := by
  rw [mtDiag_def, mtDiag_def, Matrix.blockDiagonal'_conjTranspose]

theorem mtDiag_mul_mtDiag {ι : Type*} [Fintype ι] [DecidableEq ι] {α β γ : ι → Type*}
    [∀ k, Fintype (β k)] (A : ∀ k : ι, Matrix (α k) (β k) ℂ)
    (B : ∀ k : ι, Matrix (β k) (γ k) ℂ) : mtDiag A * mtDiag B = mtDiag (fun k ↦ A k * B k) := by
  rw [mtDiag_def, mtDiag_def, mtDiag_def, ← Matrix.blockDiagonal'_mul]

theorem isUnit_mtDiag {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    {A : ∀ k : ι, Matrix (α k) (α k) ℂ} (hA : ∀ k, IsUnit (A k)) : IsUnit (mtDiag A) := by
  choose u hu using hA
  refine ⟨⟨mtDiag A, mtDiag (fun k ↦ (u k).inv), ?_, ?_⟩, rfl⟩
  · rw [mtDiag_mul_mtDiag, show (fun k ↦ A k * (u k).inv) = fun k ↦
        (1 : Matrix (α k) (α k) ℂ) from funext fun k ↦ by rw [← hu k]; exact (u k).mul_inv]
    exact mtDiag_one
  · rw [mtDiag_mul_mtDiag, show (fun k ↦ (u k).inv * A k) = fun k ↦
        (1 : Matrix (α k) (α k) ℂ) from funext fun k ↦ by rw [← hu k]; exact (u k).inv_mul]
    exact mtDiag_one

theorem inv_mtDiag {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    {A : ∀ k : ι, Matrix (α k) (α k) ℂ} (hA : ∀ k, IsUnit (A k)) :
    (mtDiag A)⁻¹ = mtDiag (fun k ↦ (A k)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [mtDiag_mul_mtDiag, show (fun k ↦ A k * (A k)⁻¹) = fun k ↦ (1 : Matrix (α k) (α k) ℂ) from
    funext fun k ↦ Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hA k))]
  exact mtDiag_one

theorem isHermitian_mtDiag_iff {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    {A : ∀ k : ι, Matrix (α k) (α k) ℂ} :
    (mtDiag A).IsHermitian ↔ ∀ k, (A k).IsHermitian := by
  constructor
  · intro h k; ext r c
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h.eq ⟨k, r⟩) ⟨k, c⟩
  · intro h; rw [Matrix.IsHermitian, mtDiag_conjTranspose]; congr 1; ext k r c
    exact (h k).apply r c

/-- Subdomain block formula for composite matrix multiplication. -/
theorem mtBlock_mul {ι : Type*} [Fintype ι] {α β γ : ι → Type*} [∀ k, Fintype (β k)]
    (A : Matrix ((k : ι) × (α k ⊕ α k)) ((k : ι) × (β k ⊕ β k)) ℂ)
    (B : Matrix ((k : ι) × (β k ⊕ β k)) ((k : ι) × (γ k ⊕ γ k)) ℂ) (j k : ι) :
    mtBlock (A * B) j k = ∑ l : ι, mtBlock A j l * mtBlock B l k := by
  ext r c; simp only [mtBlock_apply, Matrix.mul_apply, Fintype.sum_sigma, Matrix.sum_apply]

/-- Right multiplication by a block-diagonal matrix acts column-blockwise. -/
theorem mtBlock_mul_mtDiag {ι : Type*} [Fintype ι] [DecidableEq ι] {α β γ : ι → Type*}
    [∀ k, Fintype (β k)] (A : Matrix ((k : ι) × (α k ⊕ α k)) ((k : ι) × (β k ⊕ β k)) ℂ)
    (B : ∀ k : ι, Matrix (β k ⊕ β k) (γ k ⊕ γ k) ℂ) (j k : ι) :
    mtBlock (A * mtDiag B) j k = mtBlock A j k * B k := by
  rw [mtBlock_mul]
  refine (Finset.sum_eq_single k (fun l _ hlk ↦ ?_)
    (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans (by rw [mtBlock_mtDiag_eq])
  rw [mtBlock_mtDiag_ne B hlk, Matrix.mul_zero]

/-- Left multiplication by a block-diagonal matrix acts row-blockwise. -/
theorem mtBlock_mtDiag_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {α β γ : ι → Type*}
    [∀ k, Fintype (β k)] (A : ∀ k : ι, Matrix (α k ⊕ α k) (β k ⊕ β k) ℂ)
    (B : Matrix ((k : ι) × (β k ⊕ β k)) ((k : ι) × (γ k ⊕ γ k)) ℂ) (j k : ι) :
    mtBlock (mtDiag A * B) j k = A j * mtBlock B j k := by
  rw [mtBlock_mul]
  refine (Finset.sum_eq_single j (fun l _ hlj ↦ ?_)
    (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans (by rw [mtBlock_mtDiag_eq])
  rw [mtBlock_mtDiag_ne A hlj.symm, Matrix.zero_mul]

/-- Subdomain block formula for composite matrix-vector multiplication. -/
theorem mtVecBlock_mulVec {ι : Type*} [Fintype ι] {α β : ι → Type*} [∀ k, Fintype (β k)]
    (A : Matrix ((k : ι) × (α k ⊕ α k)) ((k : ι) × (β k ⊕ β k)) ℂ)
    (v : (k : ι) × (β k ⊕ β k) → ℂ) (j : ι) :
    mtVecBlock (A *ᵥ v) j = ∑ k : ι, mtBlock A j k *ᵥ mtVecBlock v k := by
  ext r; simp only [mtVecBlock_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma,
    Finset.sum_apply, mtBlock_apply]

/-- Multiplication of a composite vector by a block-diagonal matrix acts subdomainwise. -/
theorem mtVecBlock_mtDiag_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] {α β : ι → Type*}
    [∀ k, Fintype (β k)] (A : ∀ k : ι, Matrix (α k ⊕ α k) (β k ⊕ β k) ℂ)
    (v : (k : ι) × (β k ⊕ β k) → ℂ) (k : ι) :
    mtVecBlock (mtDiag A *ᵥ v) k = A k *ᵥ mtVecBlock v k := by
  rw [mtVecBlock_mulVec]
  refine (Finset.sum_eq_single k (fun l _ hlk ↦ ?_)
    (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans (by rw [mtBlock_mtDiag_eq])
  rw [mtBlock_mtDiag_ne A hlk.symm, Matrix.zero_mulVec]

end CompositeBlocks

/-! ### Continuous Multitrace Müller Equation -/

section ContinuousMTMueller

/-- Diagonal continuous multitrace Müller subdomain block $[\mathbb{M}]_{kk}$ acting on
currents `(mk, jk)`, coinciding with `muellerContinuousOp`. -/
noncomputable def mtMuellerDiagOp (σk : Measure Euclid3) (nk : Euclid3 → Euclid3)
    (ε₀ μ₀ εk μk c₀ ck : ℝ) (κ₀ κk : ℂ) (mk jk : Euclid3 → Vec3C)
    (divMk divJk : Euclid3 → ℂ) (x : Euclid3) : Vec3C × Vec3C :=
  muellerContinuousOp σk nk ε₀ μ₀ εk μk c₀ ck κ₀ κk mk jk divMk divJk x

/-- Definitional expansion of `mtMuellerDiagOp`. -/
lemma mtMuellerDiagOp_def (σk : Measure Euclid3) (nk : Euclid3 → Euclid3)
    (ε₀ μ₀ εk μk c₀ ck : ℝ) (κ₀ κk : ℂ) (mk jk : Euclid3 → Vec3C)
    (divMk divJk : Euclid3 → ℂ) (x : Euclid3) :
    mtMuellerDiagOp σk nk ε₀ μ₀ εk μk c₀ ck κ₀ κk mk jk divMk divJk x =
      muellerContinuousOp σk nk ε₀ μ₀ εk μk c₀ ck κ₀ κk mk jk divMk divJk x := by rfl

@[simp, grind =] theorem mtMuellerDiagOp_apply (σk : Measure Euclid3) (nk : Euclid3 → Euclid3)
    (ε₀ μ₀ εk μk c₀ ck : ℝ) (κ₀ κk : ℂ) (mk jk : Euclid3 → Vec3C)
    (divMk divJk : Euclid3 → ℂ) (x : Euclid3) :
    mtMuellerDiagOp σk nk ε₀ μ₀ εk μk c₀ ck κ₀ κk mk jk divMk divJk x =
      ((((εk + ε₀) / 2 : ℝ) : ℂ) • mk x + (εk : ℂ) • mfieOp σk nk κk mk x -
          (ε₀ : ℂ) • mfieOp σk nk κ₀ mk x - (ck⁻¹ : ℂ) • singleLayerOp σk nk κk jk divJk x +
          (c₀⁻¹ : ℂ) • singleLayerOp σk nk κ₀ jk divJk x,
        (ck⁻¹ : ℂ) • singleLayerOp σk nk κk mk divMk x -
          (c₀⁻¹ : ℂ) • singleLayerOp σk nk κ₀ mk divMk x +
          (((μk + μ₀) / 2 : ℝ) : ℂ) • jk x + (μk : ℂ) • mfieOp σk nk κk jk x -
          (μ₀ : ℂ) • mfieOp σk nk κ₀ jk x) := by
  rw [mtMuellerDiagOp_def, muellerContinuousOp_apply]

/-- Geometric interface-restricted identity operator $\mathcal{I}_{jk}$ restricting a surface
current `f` to the shared interface $\Gamma_j \cap \Gamma_k$. -/
noncomputable def mtGeometricIdentity (Γj Γk : Set Euclid3) (f : Euclid3 → Vec3C) (x : Euclid3) :
    Vec3C :=
  (Γj ∩ Γk).indicator f x

/-- Definitional expansion of `mtGeometricIdentity`. -/
lemma mtGeometricIdentity_def (Γj Γk : Set Euclid3) (f : Euclid3 → Vec3C) (x : Euclid3) :
    mtGeometricIdentity Γj Γk f x = (Γj ∩ Γk).indicator f x := by rfl

theorem mtGeometricIdentity_of_mem {Γj Γk : Set Euclid3} {f : Euclid3 → Vec3C} {x : Euclid3}
    (hx : x ∈ Γj ∩ Γk) : mtGeometricIdentity Γj Γk f x = f x := by
  rw [mtGeometricIdentity_def, Set.indicator_of_mem hx]

theorem mtGeometricIdentity_of_notMem {Γj Γk : Set Euclid3} {f : Euclid3 → Vec3C} {x : Euclid3}
    (hx : x ∉ Γj ∩ Γk) : mtGeometricIdentity Γj Γk f x = 0 := by
  rw [mtGeometricIdentity_def, Set.indicator_of_notMem hx]

theorem mtGeometricIdentity_disjoint {Γj Γk : Set Euclid3} (hdisj : Disjoint Γj Γk)
    (f : Euclid3 → Vec3C) (x : Euclid3) : mtGeometricIdentity Γj Γk f x = 0 := by
  refine mtGeometricIdentity_of_notMem ?_
  rw [Set.disjoint_iff_inter_eq_empty.mp hdisj]
  exact Set.notMem_empty x

/-- Exact cancellation of background medium parameters $(\varepsilon_0, \mu_0)$ at any shared
interface point $x \in \Gamma_j \cap \Gamma_k$ where opposite outward normals induce opposite
equivalent currents $m_k(x) = -m_j(x)$ and $j_k(x) = -j_j(x)$. -/
theorem mtGeometricIdentity_interface_cancellation {Γj Γk : Set Euclid3}
    (ε₀ μ₀ εj μj εk μk : ℝ) {mj jj mk jk : Euclid3 → Vec3C} {x : Euclid3}
    (hx : x ∈ Γj ∩ Γk) (hm : mk x = -mj x) (hj : jk x = -jj x) :
    ((((ε₀ + εj) / 2 : ℝ) : ℂ) • mj x +
        (((ε₀ - εk) / 2 : ℝ) : ℂ) • mtGeometricIdentity Γj Γk mk x =
      (((εj + εk) / 2 : ℝ) : ℂ) • mj x) ∧
    ((((μ₀ + μj) / 2 : ℝ) : ℂ) • jj x +
        (((μ₀ - μk) / 2 : ℝ) : ℂ) • mtGeometricIdentity Γj Γk jk x =
      (((μj + μk) / 2 : ℝ) : ℂ) • jj x) := by
  rw [mtGeometricIdentity_of_mem hx, mtGeometricIdentity_of_mem hx, hm, hj, smul_neg, smul_neg,
    ← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_smul, ← sub_smul]
  constructor <;> congr 1 <;> push_cast <;> ring

/-- Off-diagonal continuous multitrace Müller subdomain block $[\mathbb{M}]_{jk}$ ($j \neq k$)
acting on source currents `(mk, jk)` on $(\Gamma_k, \sigma_k)$ evaluated at $x$ with target
normal `nj` and geometric identity restricted to $\Gamma_j \cap \Gamma_k$. -/
noncomputable def mtMuellerOffDiagOp (σk : Measure Euclid3) (nj : Euclid3 → Euclid3)
    (Γj Γk : Set Euclid3) (ε₀ μ₀ εk μk c₀ ck : ℝ) (κ₀ κk : ℂ) (mk jk : Euclid3 → Vec3C)
    (divMk divJk : Euclid3 → ℂ) (x : Euclid3) : Vec3C × Vec3C :=
  ((((ε₀ - εk) / 2 : ℝ) : ℂ) • mtGeometricIdentity Γj Γk mk x +
      (εk : ℂ) • mfieOp σk nj κk mk x - (ε₀ : ℂ) • mfieOp σk nj κ₀ mk x -
      (ck⁻¹ : ℂ) • singleLayerOp σk nj κk jk divJk x +
      (c₀⁻¹ : ℂ) • singleLayerOp σk nj κ₀ jk divJk x,
    (ck⁻¹ : ℂ) • singleLayerOp σk nj κk mk divMk x -
      (c₀⁻¹ : ℂ) • singleLayerOp σk nj κ₀ mk divMk x +
      (((μ₀ - μk) / 2 : ℝ) : ℂ) • mtGeometricIdentity Γj Γk jk x +
      (μk : ℂ) • mfieOp σk nj κk jk x - (μ₀ : ℂ) • mfieOp σk nj κ₀ jk x)

/-- Definitional expansion of `mtMuellerOffDiagOp`. -/
lemma mtMuellerOffDiagOp_def (σk : Measure Euclid3) (nj : Euclid3 → Euclid3)
    (Γj Γk : Set Euclid3) (ε₀ μ₀ εk μk c₀ ck : ℝ) (κ₀ κk : ℂ) (mk jk : Euclid3 → Vec3C)
    (divMk divJk : Euclid3 → ℂ) (x : Euclid3) :
    mtMuellerOffDiagOp σk nj Γj Γk ε₀ μ₀ εk μk c₀ ck κ₀ κk mk jk divMk divJk x =
      ((((ε₀ - εk) / 2 : ℝ) : ℂ) • mtGeometricIdentity Γj Γk mk x +
          (εk : ℂ) • mfieOp σk nj κk mk x - (ε₀ : ℂ) • mfieOp σk nj κ₀ mk x -
          (ck⁻¹ : ℂ) • singleLayerOp σk nj κk jk divJk x +
          (c₀⁻¹ : ℂ) • singleLayerOp σk nj κ₀ jk divJk x,
        (ck⁻¹ : ℂ) • singleLayerOp σk nj κk mk divMk x -
          (c₀⁻¹ : ℂ) • singleLayerOp σk nj κ₀ mk divMk x +
          (((μ₀ - μk) / 2 : ℝ) : ℂ) • mtGeometricIdentity Γj Γk jk x +
          (μk : ℂ) • mfieOp σk nj κk jk x - (μ₀ : ℂ) • mfieOp σk nj κ₀ jk x) := by rfl

@[simp, grind =] theorem mtMuellerOffDiagOp_apply (σk : Measure Euclid3) (nj : Euclid3 → Euclid3)
    (Γj Γk : Set Euclid3) (ε₀ μ₀ εk μk c₀ ck : ℝ) (κ₀ κk : ℂ) (mk jk : Euclid3 → Vec3C)
    (divMk divJk : Euclid3 → ℂ) (x : Euclid3) :
    mtMuellerOffDiagOp σk nj Γj Γk ε₀ μ₀ εk μk c₀ ck κ₀ κk mk jk divMk divJk x =
      ((((ε₀ - εk) / 2 : ℝ) : ℂ) • mtGeometricIdentity Γj Γk mk x +
          (εk : ℂ) • mfieOp σk nj κk mk x - (ε₀ : ℂ) • mfieOp σk nj κ₀ mk x -
          (ck⁻¹ : ℂ) • singleLayerOp σk nj κk jk divJk x +
          (c₀⁻¹ : ℂ) • singleLayerOp σk nj κ₀ jk divJk x,
        (ck⁻¹ : ℂ) • singleLayerOp σk nj κk mk divMk x -
          (c₀⁻¹ : ℂ) • singleLayerOp σk nj κ₀ mk divMk x +
          (((μ₀ - μk) / 2 : ℝ) : ℂ) • mtGeometricIdentity Γj Γk jk x +
          (μk : ℂ) • mfieOp σk nj κk jk x - (μ₀ : ℂ) • mfieOp σk nj κ₀ jk x) := by
  rfl

/-- Exact hyper-singularity cancellation inside every continuous off-diagonal multitrace Müller
subdomain block, replacing `singleLayerOp` with `singleLayerOpExt`. -/
theorem mtMuellerOffDiagOp_comb_eq_ext {σk : Measure Euclid3} [NullSingletonClass σk]
    (nj : Euclid3 → Euclid3) (Γj Γk : Set Euclid3) (ε₀ μ₀ εk μk : ℝ) {c₀ ck ω : ℝ}
    (hc₀ : c₀ ≠ 0) (hck : ck ≠ 0) (hω : ω ≠ 0) (mk jk : Euclid3 → Vec3C)
    {divMk divJk : Euclid3 → ℂ} (hdivM : Integrable divMk σk) (hdivJ : Integrable divJk σk)
    (x : Euclid3)
    (hstatM_int : ∀ d : Fin 3, ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      Integrable (fun y ↦ staticGreen (x + t • tangentCrossDir (nj x) d) y * divMk y) σk)
    (hstatM_diff : ∀ d : Fin 3,
      DifferentiableAt ℝ
        (fun t : ℝ ↦ ∫ y, staticGreen (x + t • tangentCrossDir (nj x) d) y * divMk y ∂σk) 0)
    (hstatJ_int : ∀ d : Fin 3, ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      Integrable (fun y ↦ staticGreen (x + t • tangentCrossDir (nj x) d) y * divJk y) σk)
    (hstatJ_diff : ∀ d : Fin 3,
      DifferentiableAt ℝ
        (fun t : ℝ ↦ ∫ y, staticGreen (x + t • tangentCrossDir (nj x) d) y * divJk y ∂σk) 0) :
    mtMuellerOffDiagOp σk nj Γj Γk ε₀ μ₀ εk μk c₀ ck ((ω / c₀ : ℝ) : ℂ) ((ω / ck : ℝ) : ℂ)
        mk jk divMk divJk x =
      ((((ε₀ - εk) / 2 : ℝ) : ℂ) • mtGeometricIdentity Γj Γk mk x +
          (εk : ℂ) • mfieOp σk nj ((ω / ck : ℝ) : ℂ) mk x -
          (ε₀ : ℂ) • mfieOp σk nj ((ω / c₀ : ℝ) : ℂ) mk x -
          (ck⁻¹ : ℂ) • singleLayerOpExt σk nj ((ω / ck : ℝ) : ℂ) jk divJk x +
          (c₀⁻¹ : ℂ) • singleLayerOpExt σk nj ((ω / c₀ : ℝ) : ℂ) jk divJk x,
        (ck⁻¹ : ℂ) • singleLayerOpExt σk nj ((ω / ck : ℝ) : ℂ) mk divMk x -
          (c₀⁻¹ : ℂ) • singleLayerOpExt σk nj ((ω / c₀ : ℝ) : ℂ) mk divMk x +
          (((μ₀ - μk) / 2 : ℝ) : ℂ) • mtGeometricIdentity Γj Γk jk x +
          (μk : ℂ) • mfieOp σk nj ((ω / ck : ℝ) : ℂ) jk x -
          (μ₀ : ℂ) • mfieOp σk nj ((ω / c₀ : ℝ) : ℂ) jk x) := by
  have hJ := singleLayerOp_mueller_comb_eq_ext nj hc₀ hck hω jk hdivJ x hstatJ_int hstatJ_diff
  have hM := singleLayerOp_mueller_comb_eq_ext nj hc₀ hck hω mk hdivM x hstatM_int hstatM_diff
  have hM_sub :
      (ck⁻¹ : ℂ) • singleLayerOp σk nj ((ω / ck : ℝ) : ℂ) mk divMk x -
          (c₀⁻¹ : ℂ) • singleLayerOp σk nj ((ω / c₀ : ℝ) : ℂ) mk divMk x =
        (ck⁻¹ : ℂ) • singleLayerOpExt σk nj ((ω / ck : ℝ) : ℂ) mk divMk x -
          (c₀⁻¹ : ℂ) • singleLayerOpExt σk nj ((ω / c₀ : ℝ) : ℂ) mk divMk x := by
    simpa only [neg_add, neg_smul, sub_eq_add_neg, neg_neg] using congrArg Neg.neg hM
  rw [mtMuellerOffDiagOp_def]
  congr 1
  · have hJ' := hJ
    simp only [sub_eq_add_neg, neg_smul, add_assoc] at hJ' ⊢
    rw [hJ']
  · rw [hM_sub]

/-- Action of the global multitrace Müller operator $\mathbb{M}$ on subdomain `target`. -/
noncomputable def mtMuellerSubdomainAction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ι → Measure Euclid3) (n : ι → Euclid3 → Euclid3) (Γ : ι → Set Euclid3)
    (ε₀ μ₀ : ℝ) (ε μ : ι → ℝ) (c₀ : ℝ) (c : ι → ℝ) (κ₀ : ℂ) (κ : ι → ℂ)
    (m j : ι → Euclid3 → Vec3C) (divM divJ : ι → Euclid3 → ℂ) (target : ι) (x : Euclid3) :
    Vec3C × Vec3C :=
  ∑ k : ι, if target = k then
      mtMuellerDiagOp (σ k) (n target) ε₀ μ₀ (ε k) (μ k) c₀ (c k) κ₀ (κ k)
        (m k) (j k) (divM k) (divJ k) x
    else
      mtMuellerOffDiagOp (σ k) (n target) (Γ target) (Γ k) ε₀ μ₀ (ε k) (μ k) c₀ (c k) κ₀ (κ k)
        (m k) (j k) (divM k) (divJ k) x

/-- Definitional expansion of `mtMuellerSubdomainAction`. -/
lemma mtMuellerSubdomainAction_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ι → Measure Euclid3) (n : ι → Euclid3 → Euclid3) (Γ : ι → Set Euclid3)
    (ε₀ μ₀ : ℝ) (ε μ : ι → ℝ) (c₀ : ℝ) (c : ι → ℝ) (κ₀ : ℂ) (κ : ι → ℂ)
    (m j : ι → Euclid3 → Vec3C) (divM divJ : ι → Euclid3 → ℂ) (target : ι) (x : Euclid3) :
    mtMuellerSubdomainAction σ n Γ ε₀ μ₀ ε μ c₀ c κ₀ κ m j divM divJ target x =
      ∑ k : ι, if target = k then
          mtMuellerDiagOp (σ k) (n target) ε₀ μ₀ (ε k) (μ k) c₀ (c k) κ₀ (κ k)
            (m k) (j k) (divM k) (divJ k) x
        else
          mtMuellerOffDiagOp (σ k) (n target) (Γ target) (Γ k) ε₀ μ₀ (ε k) (μ k) c₀ (c k) κ₀ (κ k)
            (m k) (j k) (divM k) (divJ k) x := by rfl

/-- Continuous global multitrace Müller integral equation $\mathbb{M}\mathbf{u} =
\mathbf{u}^{\mathrm{inc}}$. -/
def mtMuellerContinuousEq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ι → Measure Euclid3) (n : ι → Euclid3 → Euclid3) (Γ : ι → Set Euclid3)
    (ε₀ μ₀ : ℝ) (ε μ : ι → ℝ) (c₀ : ℝ) (c : ι → ℝ) (κ₀ : ℂ) (κ : ι → ℂ)
    (m j : ι → Euclid3 → Vec3C) (divM divJ : ι → Euclid3 → ℂ)
    (eInc hInc : Euclid3 → Vec3C) : Prop :=
  ∀ target : ι, ∀ᵐ x ∂σ target,
    mtMuellerSubdomainAction σ n Γ ε₀ μ₀ ε μ c₀ c κ₀ κ m j divM divJ target x =
      ((ε₀ : ℂ) • crossVec3C (eInc x) (realToVec3C (n target x)),
       (μ₀ : ℂ) • crossVec3C (realToVec3C (n target x)) (hInc x))

/-- Definitional expansion of `mtMuellerContinuousEq`. -/
lemma mtMuellerContinuousEq_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ι → Measure Euclid3) (n : ι → Euclid3 → Euclid3) (Γ : ι → Set Euclid3)
    (ε₀ μ₀ : ℝ) (ε μ : ι → ℝ) (c₀ : ℝ) (c : ι → ℝ) (κ₀ : ℂ) (κ : ι → ℂ)
    (m j : ι → Euclid3 → Vec3C) (divM divJ : ι → Euclid3 → ℂ)
    (eInc hInc : Euclid3 → Vec3C) :
    mtMuellerContinuousEq σ n Γ ε₀ μ₀ ε μ c₀ c κ₀ κ m j divM divJ eInc hInc ↔
      ∀ target : ι, ∀ᵐ x ∂σ target,
        mtMuellerSubdomainAction σ n Γ ε₀ μ₀ ε μ c₀ c κ₀ κ m j divM divJ target x =
          ((ε₀ : ℂ) • crossVec3C (eInc x) (realToVec3C (n target x)),
           (μ₀ : ℂ) • crossVec3C (realToVec3C (n target x)) (hInc x)) := by rfl

/-- For a single subdomain (`ι = Unit`), `mtMuellerContinuousEq` reduces identically to
`muellerContinuousEq`. -/
theorem mtMuellerContinuousEq_unit_iff
    (σ : Unit → Measure Euclid3) (n : Unit → Euclid3 → Euclid3) (Γ : Unit → Set Euclid3)
    (ε₀ μ₀ : ℝ) (ε μ : Unit → ℝ) (c₀ : ℝ) (c : Unit → ℝ) (κ₀ : ℂ) (κ : Unit → ℂ)
    (m j : Unit → Euclid3 → Vec3C) (divM divJ : Unit → Euclid3 → ℂ)
    (eInc hInc : Euclid3 → Vec3C) :
    mtMuellerContinuousEq σ n Γ ε₀ μ₀ ε μ c₀ c κ₀ κ m j divM divJ eInc hInc ↔
      muellerContinuousEq (σ ()) (n ()) ε₀ μ₀ (ε ()) (μ ()) c₀ (c ()) κ₀ (κ ())
        (m ()) (j ()) (divM ()) (divJ ()) eInc hInc := by
  rw [mtMuellerContinuousEq_def, muellerContinuousEq_def]
  simp only [mtMuellerSubdomainAction_def, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, ↓reduceIte, mtMuellerDiagOp_def]
  exact ⟨fun h ↦ h (), fun h _ ↦ h⟩

end ContinuousMTMueller

/-! ### Discretized Multitrace Müller System and Product-Space Properties -/

section DiscretizedMTMueller

/-- Multitrace mixed Petrov--Galerkin geometric identity matrix $\mathbf{G}_{jk}$ integrating
the interface-restricted identity operator `mtGeometricIdentity Γj Γk`. -/
noncomputable def mtGeometricIdentityMatrix {α β : Type*} (σj : Measure Euclid3)
    (nj : Euclid3 → Euclid3) (Γj Γk : Set Euclid3) (g : α → Euclid3 → Vec3C)
    (f : β → Euclid3 → Vec3C) : Matrix α β ℂ :=
  skewGalerkinMatrix σj nj g (fun l ↦ mtGeometricIdentity Γj Γk (f l))

/-- Definitional expansion of `mtGeometricIdentityMatrix`. -/
lemma mtGeometricIdentityMatrix_def {α β : Type*} (σj : Measure Euclid3)
    (nj : Euclid3 → Euclid3) (Γj Γk : Set Euclid3) (g : α → Euclid3 → Vec3C)
    (f : β → Euclid3 → Vec3C) :
    mtGeometricIdentityMatrix σj nj Γj Γk g f =
      skewGalerkinMatrix σj nj g (fun l ↦ mtGeometricIdentity Γj Γk (f l)) := by rfl

@[simp, grind =] theorem mtGeometricIdentityMatrix_apply {α β : Type*} (σj : Measure Euclid3)
    (nj : Euclid3 → Euclid3) (Γj Γk : Set Euclid3) (g : α → Euclid3 → Vec3C)
    (f : β → Euclid3 → Vec3C) (m : α) (l : β) :
    mtGeometricIdentityMatrix σj nj Γj Γk g f m l =
      skewSurfacePairing σj nj (g m) (mtGeometricIdentity Γj Γk (f l)) := by
  rw [mtGeometricIdentityMatrix_def, skewGalerkinMatrix_apply]

/-- For disjoint subdomain boundaries $\Gamma_j \cap \Gamma_k = \emptyset$, the off-diagonal
geometric identity matrix vanishes identically. -/
theorem mtGeometricIdentityMatrix_disjoint {α β : Type*} (σj : Measure Euclid3)
    (nj : Euclid3 → Euclid3) {Γj Γk : Set Euclid3} (hdisj : Disjoint Γj Γk)
    (g : α → Euclid3 → Vec3C) (f : β → Euclid3 → Vec3C) :
    mtGeometricIdentityMatrix σj nj Γj Γk g f = 0 := by
  ext m l
  rw [mtGeometricIdentityMatrix_apply, Matrix.zero_apply, skewSurfacePairing_def]
  simp only [mtGeometricIdentity_disjoint hdisj, dotVec3C_zero_right, integral_zero]

/-- Multitrace mixed Petrov--Galerkin single-layer operator matrix $T^{(\kappa)}_{jk}$. -/
noncomputable def mtSingleLayerOpMatrix {α β : Type*} (σTgt σSrc : Measure Euclid3)
    (nTgt : Euclid3 → Euclid3) (κ : ℂ) (g : α → Euclid3 → Vec3C) (f : β → Euclid3 → Vec3C)
    (divF : β → Euclid3 → ℂ) : Matrix α β ℂ :=
  skewGalerkinMatrix σTgt nTgt g (fun l ↦ singleLayerOp σSrc nTgt κ (f l) (divF l))

/-- Definitional expansion of `mtSingleLayerOpMatrix`. -/
lemma mtSingleLayerOpMatrix_def {α β : Type*} (σTgt σSrc : Measure Euclid3)
    (nTgt : Euclid3 → Euclid3) (κ : ℂ) (g : α → Euclid3 → Vec3C) (f : β → Euclid3 → Vec3C)
    (divF : β → Euclid3 → ℂ) :
    mtSingleLayerOpMatrix σTgt σSrc nTgt κ g f divF =
      skewGalerkinMatrix σTgt nTgt g (fun l ↦ singleLayerOp σSrc nTgt κ (f l) (divF l)) := by rfl

@[simp, grind =] theorem mtSingleLayerOpMatrix_apply {α β : Type*} (σTgt σSrc : Measure Euclid3)
    (nTgt : Euclid3 → Euclid3) (κ : ℂ) (g : α → Euclid3 → Vec3C) (f : β → Euclid3 → Vec3C)
    (divF : β → Euclid3 → ℂ) (m : α) (l : β) :
    mtSingleLayerOpMatrix σTgt σSrc nTgt κ g f divF m l =
      skewSurfacePairing σTgt nTgt (g m) (singleLayerOp σSrc nTgt κ (f l) (divF l)) := by
  rw [mtSingleLayerOpMatrix_def, skewGalerkinMatrix_apply]

theorem mtSingleLayerOpMatrix_diag {α β : Type*} (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (κ : ℂ) (g : α → Euclid3 → Vec3C) (f : β → Euclid3 → Vec3C) (divF : β → Euclid3 → ℂ) :
    mtSingleLayerOpMatrix σ σ n κ g f divF = singleLayerOpMatrix σ n κ g f divF := by
  rw [mtSingleLayerOpMatrix_def, singleLayerOpMatrix_def]

/-- Multitrace static-extracted single-layer Galerkin matrix
$T_{\mathrm{ext}, jk}^{(\kappa)}$. -/
noncomputable def mtSingleLayerOpExtMatrix {α β : Type*} (σTgt σSrc : Measure Euclid3)
    (nTgt : Euclid3 → Euclid3) (κ : ℂ) (g : α → Euclid3 → Vec3C) (f : β → Euclid3 → Vec3C)
    (divF : β → Euclid3 → ℂ) : Matrix α β ℂ :=
  skewGalerkinMatrix σTgt nTgt g (fun l ↦ singleLayerOpExt σSrc nTgt κ (f l) (divF l))

/-- Definitional expansion of `mtSingleLayerOpExtMatrix`. -/
lemma mtSingleLayerOpExtMatrix_def {α β : Type*} (σTgt σSrc : Measure Euclid3)
    (nTgt : Euclid3 → Euclid3) (κ : ℂ) (g : α → Euclid3 → Vec3C) (f : β → Euclid3 → Vec3C)
    (divF : β → Euclid3 → ℂ) :
    mtSingleLayerOpExtMatrix σTgt σSrc nTgt κ g f divF =
      skewGalerkinMatrix σTgt nTgt g (fun l ↦ singleLayerOpExt σSrc nTgt κ (f l) (divF l)) := by
  rfl

@[simp, grind =] theorem mtSingleLayerOpExtMatrix_apply {α β : Type*}
    (σTgt σSrc : Measure Euclid3) (nTgt : Euclid3 → Euclid3) (κ : ℂ)
    (g : α → Euclid3 → Vec3C) (f : β → Euclid3 → Vec3C) (divF : β → Euclid3 → ℂ) (m : α) (l : β) :
    mtSingleLayerOpExtMatrix σTgt σSrc nTgt κ g f divF m l =
      skewSurfacePairing σTgt nTgt (g m) (singleLayerOpExt σSrc nTgt κ (f l) (divF l)) := by
  rw [mtSingleLayerOpExtMatrix_def, skewGalerkinMatrix_apply]

theorem mtSingleLayerOpExtMatrix_diag {α β : Type*} (σ : Measure Euclid3)
    (n : Euclid3 → Euclid3) (κ : ℂ) (g : α → Euclid3 → Vec3C) (f : β → Euclid3 → Vec3C)
    (divF : β → Euclid3 → ℂ) :
    mtSingleLayerOpExtMatrix σ σ n κ g f divF = singleLayerOpExtMatrix σ n κ g f divF := by
  rw [mtSingleLayerOpExtMatrix_def, singleLayerOpExtMatrix_def]

/-- Exact hyper-singularity cancellation for any multitrace $(0, 1)$ single-layer block
$-c_k^{-1} T_{jk}(\omega/c_k) + c_0^{-1} T_{jk}(\omega/c_0)$. -/
theorem mtSingleLayerOffDiagMatrix_eq_ext {α β : Type*}
    (σTgt : Measure Euclid3) {σSrc : Measure Euclid3} [NullSingletonClass σSrc]
    (nTgt : Euclid3 → Euclid3) {c₀ ck ω : ℝ} (hc₀ : c₀ ≠ 0) (hck : ck ≠ 0) (hω : ω ≠ 0)
    (g : α → Euclid3 → Vec3C) (f : β → Euclid3 → Vec3C) (divF : β → Euclid3 → ℂ)
    (hdiv : ∀ l, Integrable (divF l) σSrc)
    (hstat_int : ∀ l, ∀ᵐ x ∂σTgt, ∀ d : Fin 3, ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      Integrable (fun y ↦ staticGreen (x + t • tangentCrossDir (nTgt x) d) y * divF l y) σSrc)
    (hstat_diff : ∀ l, ∀ᵐ x ∂σTgt, ∀ d : Fin 3,
      DifferentiableAt ℝ
        (fun t : ℝ ↦ ∫ y, staticGreen (x + t • tangentCrossDir (nTgt x) d) y * divF l y ∂σSrc) 0)
    (hp1 : ∀ m l, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (nTgt x)) (g m x))
      (singleLayerOp σSrc nTgt ((ω / ck : ℝ) : ℂ) (f l) (divF l) x)) σTgt)
    (hp0 : ∀ m l, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (nTgt x)) (g m x))
      (singleLayerOp σSrc nTgt ((ω / c₀ : ℝ) : ℂ) (f l) (divF l) x)) σTgt)
    (hpe1 : ∀ m l, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (nTgt x)) (g m x))
      (singleLayerOpExt σSrc nTgt ((ω / ck : ℝ) : ℂ) (f l) (divF l) x)) σTgt)
    (hpe0 : ∀ m l, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (nTgt x)) (g m x))
      (singleLayerOpExt σSrc nTgt ((ω / c₀ : ℝ) : ℂ) (f l) (divF l) x)) σTgt) :
    -(ck⁻¹ : ℂ) • mtSingleLayerOpMatrix σTgt σSrc nTgt ((ω / ck : ℝ) : ℂ) g f divF +
        (c₀⁻¹ : ℂ) • mtSingleLayerOpMatrix σTgt σSrc nTgt ((ω / c₀ : ℝ) : ℂ) g f divF =
      -(ck⁻¹ : ℂ) • mtSingleLayerOpExtMatrix σTgt σSrc nTgt ((ω / ck : ℝ) : ℂ) g f divF +
        (c₀⁻¹ : ℂ) • mtSingleLayerOpExtMatrix σTgt σSrc nTgt ((ω / c₀ : ℝ) : ℂ) g f divF := by
  ext m l
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mtSingleLayerOpMatrix_apply,
    mtSingleLayerOpExtMatrix_apply, skewSurfacePairing_def]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hp1 m l).const_mul _) ((hp0 m l).const_mul _),
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hpe1 m l).const_mul _) ((hpe0 m l).const_mul _)]
  refine integral_congr_ae (((hstat_int l).and (hstat_diff l)).mono fun x ⟨hi, hd⟩ ↦ ?_)
  dsimp only
  have hcomb := singleLayerOp_mueller_comb_eq_ext nTgt hc₀ hck hω (f l) (hdiv l) x hi hd
  simpa only [dotVec3C_add_right, dotVec3C_smul_right] using
    congrArg (dotVec3C (crossVec3C (realToVec3C (nTgt x)) (g m x))) hcomb

/-- Companion hyper-singularity cancellation identity for the $(1, 0)$ block
$c_k^{-1} T_{jk}(\omega/c_k) - c_0^{-1} T_{jk}(\omega/c_0)$. -/
theorem mtSingleLayerOffDiagMatrix_sub_eq_ext {α β : Type*}
    (σTgt : Measure Euclid3) {σSrc : Measure Euclid3} [NullSingletonClass σSrc]
    (nTgt : Euclid3 → Euclid3) {c₀ ck ω : ℝ} (hc₀ : c₀ ≠ 0) (hck : ck ≠ 0) (hω : ω ≠ 0)
    (g : α → Euclid3 → Vec3C) (f : β → Euclid3 → Vec3C) (divF : β → Euclid3 → ℂ)
    (hdiv : ∀ l, Integrable (divF l) σSrc)
    (hstat_int : ∀ l, ∀ᵐ x ∂σTgt, ∀ d : Fin 3, ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      Integrable (fun y ↦ staticGreen (x + t • tangentCrossDir (nTgt x) d) y * divF l y) σSrc)
    (hstat_diff : ∀ l, ∀ᵐ x ∂σTgt, ∀ d : Fin 3,
      DifferentiableAt ℝ
        (fun t : ℝ ↦ ∫ y, staticGreen (x + t • tangentCrossDir (nTgt x) d) y * divF l y ∂σSrc) 0)
    (hp1 : ∀ m l, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (nTgt x)) (g m x))
      (singleLayerOp σSrc nTgt ((ω / ck : ℝ) : ℂ) (f l) (divF l) x)) σTgt)
    (hp0 : ∀ m l, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (nTgt x)) (g m x))
      (singleLayerOp σSrc nTgt ((ω / c₀ : ℝ) : ℂ) (f l) (divF l) x)) σTgt)
    (hpe1 : ∀ m l, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (nTgt x)) (g m x))
      (singleLayerOpExt σSrc nTgt ((ω / ck : ℝ) : ℂ) (f l) (divF l) x)) σTgt)
    (hpe0 : ∀ m l, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (nTgt x)) (g m x))
      (singleLayerOpExt σSrc nTgt ((ω / c₀ : ℝ) : ℂ) (f l) (divF l) x)) σTgt) :
    (ck⁻¹ : ℂ) • mtSingleLayerOpMatrix σTgt σSrc nTgt ((ω / ck : ℝ) : ℂ) g f divF -
        (c₀⁻¹ : ℂ) • mtSingleLayerOpMatrix σTgt σSrc nTgt ((ω / c₀ : ℝ) : ℂ) g f divF =
      (ck⁻¹ : ℂ) • mtSingleLayerOpExtMatrix σTgt σSrc nTgt ((ω / ck : ℝ) : ℂ) g f divF -
        (c₀⁻¹ : ℂ) • mtSingleLayerOpExtMatrix σTgt σSrc nTgt ((ω / c₀ : ℝ) : ℂ) g f divF := by
  have h := congrArg Neg.neg (mtSingleLayerOffDiagMatrix_eq_ext σTgt nTgt hc₀ hck hω g f divF
    hdiv hstat_int hstat_diff hp1 hp0 hpe1 hpe0)
  simpa only [neg_add, neg_smul, neg_neg, sub_eq_add_neg] using h

/-- Discretized $(j, k)$ subdomain block $[\mathbb{M}]_{jk}$ of the mixed multitrace Müller
system matrix. -/
noncomputable def mtMuellerSubdomainBlock {ι : Type*} [DecidableEq ι] {α β : ι → Type*}
    (ε₀ μ₀ c₀ : ℝ) (ε μ c : ι → ℝ) (G K₀ K₁ T₀ T₁ : ∀ j k, Matrix (α j) (β k) ℂ)
    (j k : ι) : Matrix (α j ⊕ α j) (β k ⊕ β k) ℂ :=
  let εId : ℝ := if j = k then (ε₀ + ε k) / 2 else (ε₀ - ε k) / 2
  let μId : ℝ := if j = k then (μ₀ + μ k) / 2 else (μ₀ - μ k) / 2
  Matrix.fromBlocks
    ((εId : ℂ) • G j k + (ε k : ℂ) • K₁ j k - (ε₀ : ℂ) • K₀ j k)
    (-((c k)⁻¹ : ℂ) • T₁ j k + (c₀⁻¹ : ℂ) • T₀ j k)
    (((c k)⁻¹ : ℂ) • T₁ j k - (c₀⁻¹ : ℂ) • T₀ j k)
    ((μId : ℂ) • G j k + (μ k : ℂ) • K₁ j k - (μ₀ : ℂ) • K₀ j k)

/-- Definitional expansion of `mtMuellerSubdomainBlock`. -/
lemma mtMuellerSubdomainBlock_def {ι : Type*} [DecidableEq ι] {α β : ι → Type*}
    (ε₀ μ₀ c₀ : ℝ) (ε μ c : ι → ℝ) (G K₀ K₁ T₀ T₁ : ∀ j k, Matrix (α j) (β k) ℂ)
    (j k : ι) :
    mtMuellerSubdomainBlock ε₀ μ₀ c₀ ε μ c G K₀ K₁ T₀ T₁ j k =
      let εId : ℝ := if j = k then (ε₀ + ε k) / 2 else (ε₀ - ε k) / 2
      let μId : ℝ := if j = k then (μ₀ + μ k) / 2 else (μ₀ - μ k) / 2
      Matrix.fromBlocks
        ((εId : ℂ) • G j k + (ε k : ℂ) • K₁ j k - (ε₀ : ℂ) • K₀ j k)
        (-((c k)⁻¹ : ℂ) • T₁ j k + (c₀⁻¹ : ℂ) • T₀ j k)
        (((c k)⁻¹ : ℂ) • T₁ j k - (c₀⁻¹ : ℂ) • T₀ j k)
        ((μId : ℂ) • G j k + (μ k : ℂ) • K₁ j k - (μ₀ : ℂ) • K₀ j k) := by rfl

theorem mtMuellerSubdomainBlock_diag {ι : Type*} [DecidableEq ι] {α β : ι → Type*}
    (ε₀ μ₀ c₀ : ℝ) (ε μ c : ι → ℝ) (G K₀ K₁ T₀ T₁ : ∀ j k, Matrix (α j) (β k) ℂ) (k : ι) :
    mtMuellerSubdomainBlock ε₀ μ₀ c₀ ε μ c G K₀ K₁ T₀ T₁ k k =
      muellerSystemMatrix ε₀ μ₀ (ε k) (μ k) c₀ (c k)
        (G k k) (K₀ k k) (K₁ k k) (T₀ k k) (T₁ k k) := by
  rw [mtMuellerSubdomainBlock_def, muellerSystemMatrix_def]
  simp only [↓reduceIte, add_comm ε₀ (ε k), add_comm μ₀ (μ k)]

theorem mtMuellerSubdomainBlock_offDiag {ι : Type*} [DecidableEq ι] {α β : ι → Type*}
    (ε₀ μ₀ c₀ : ℝ) (ε μ c : ι → ℝ) (G K₀ K₁ T₀ T₁ : ∀ j k, Matrix (α j) (β k) ℂ)
    {j k : ι} (h : j ≠ k) :
    mtMuellerSubdomainBlock ε₀ μ₀ c₀ ε μ c G K₀ K₁ T₀ T₁ j k =
      Matrix.fromBlocks
        ((((ε₀ - ε k) / 2 : ℝ) : ℂ) • G j k + (ε k : ℂ) • K₁ j k - (ε₀ : ℂ) • K₀ j k)
        (-((c k)⁻¹ : ℂ) • T₁ j k + (c₀⁻¹ : ℂ) • T₀ j k)
        (((c k)⁻¹ : ℂ) • T₁ j k - (c₀⁻¹ : ℂ) • T₀ j k)
        ((((μ₀ - μ k) / 2 : ℝ) : ℂ) • G j k + (μ k : ℂ) • K₁ j k - (μ₀ : ℂ) • K₀ j k) := by
  rw [mtMuellerSubdomainBlock_def]; simp only [h, ↓reduceIte]

/-- Global mixed Petrov--Galerkin multitrace Müller system matrix $\mathbb{M}$. -/
noncomputable def mtMuellerSystemMatrix {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (ε₀ μ₀ c₀ : ℝ) (ε μ c : ι → ℝ)
    (G K₀ K₁ T₀ T₁ : ∀ j k, Matrix (M j).E (M k).E ℂ) :
    Matrix (MTTrialIdx M) (MTTrialIdx M) ℂ :=
  Matrix.of fun ⟨j, r⟩ ⟨k, s⟩ ↦ mtMuellerSubdomainBlock ε₀ μ₀ c₀ ε μ c G K₀ K₁ T₀ T₁ j k r s

/-- Definitional expansion of `mtMuellerSystemMatrix`. -/
lemma mtMuellerSystemMatrix_def {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (ε₀ μ₀ c₀ : ℝ) (ε μ c : ι → ℝ)
    (G K₀ K₁ T₀ T₁ : ∀ j k, Matrix (M j).E (M k).E ℂ) :
    mtMuellerSystemMatrix M ε₀ μ₀ c₀ ε μ c G K₀ K₁ T₀ T₁ =
      Matrix.of fun ⟨j, r⟩ ⟨k, s⟩ ↦
        mtMuellerSubdomainBlock ε₀ μ₀ c₀ ε μ c G K₀ K₁ T₀ T₁ j k r s := by rfl

@[simp, grind =] theorem mtBlock_mtMuellerSystemMatrix {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (ε₀ μ₀ c₀ : ℝ) (ε μ c : ι → ℝ)
    (G K₀ K₁ T₀ T₁ : ∀ j k, Matrix (M j).E (M k).E ℂ) (j k : ι) :
    mtBlock (mtMuellerSystemMatrix M ε₀ μ₀ c₀ ε μ c G K₀ K₁ T₀ T₁) j k =
      mtMuellerSubdomainBlock ε₀ μ₀ c₀ ε μ c G K₀ K₁ T₀ T₁ j k := by ext r s; rfl

/-- Global multitrace Müller right-hand side vector $\underline{\mathbf{u}}^{\mathrm{inc}}$. -/
def mtMuellerRhsVector {ι : Type*} (M : ι → ClosedOrientableSurfaceMesh) (ε₀ μ₀ : ℝ)
    (eIncVec hIncVec : ∀ k : ι, (M k).E → ℂ) : MTTrialIdx M → ℂ :=
  fun ⟨k, r⟩ ↦ muellerRhsVector ε₀ μ₀ (eIncVec k) (hIncVec k) r

/-- Definitional expansion of `mtMuellerRhsVector`. -/
lemma mtMuellerRhsVector_def {ι : Type*} (M : ι → ClosedOrientableSurfaceMesh) (ε₀ μ₀ : ℝ)
    (eIncVec hIncVec : ∀ k : ι, (M k).E → ℂ) :
    mtMuellerRhsVector M ε₀ μ₀ eIncVec hIncVec =
      fun ⟨k, r⟩ ↦ muellerRhsVector ε₀ μ₀ (eIncVec k) (hIncVec k) r := by rfl

@[simp, grind =] theorem mtVecBlock_mtMuellerRhsVector {ι : Type*}
    (M : ι → ClosedOrientableSurfaceMesh) (ε₀ μ₀ : ℝ)
    (eIncVec hIncVec : ∀ k : ι, (M k).E → ℂ) (k : ι) :
    mtVecBlock (mtMuellerRhsVector M ε₀ μ₀ eIncVec hIncVec) k =
      muellerRhsVector ε₀ μ₀ (eIncVec k) (hIncVec k) := by ext r; rfl

/-- Uniform hyper-singularity cancellation across all $(j, k)$ subdomain blocks of
`mtMuellerSystemMatrix`. -/
theorem mtMuellerSystemMatrix_eq_singleLayerExt {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (σ : ι → Measure Euclid3)
    [∀ k, NullSingletonClass (σ k)] (n : ι → Euclid3 → Euclid3) (ε₀ μ₀ : ℝ) (ε μ : ι → ℝ)
    {c₀ ω : ℝ} {c : ι → ℝ} (hc₀ : c₀ ≠ 0) (hc : ∀ k, c k ≠ 0) (hω : ω ≠ 0)
    (G K₀ K₁ : ∀ j k, Matrix (M j).E (M k).E ℂ)
    (g f : ∀ k, (M k).E → Euclid3 → Vec3C) (divF : ∀ k, (M k).E → Euclid3 → ℂ)
    (hdiv : ∀ k l, Integrable (divF k l) (σ k))
    (hstat_int : ∀ j k l, ∀ᵐ x ∂σ j, ∀ d : Fin 3, ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      Integrable (fun y ↦ staticGreen (x + t • tangentCrossDir (n j x) d) y * divF k l y) (σ k))
    (hstat_diff : ∀ j k l, ∀ᵐ x ∂σ j, ∀ d : Fin 3,
      DifferentiableAt ℝ
        (fun t : ℝ ↦ ∫ y, staticGreen (x + t • tangentCrossDir (n j x) d) y * divF k l y ∂σ k) 0)
    (hp1 : ∀ j k m l, Integrable (fun x ↦
      dotVec3C (crossVec3C (realToVec3C (n j x)) (g j m x))
        (singleLayerOp (σ k) (n j) ((ω / c k : ℝ) : ℂ) (f k l) (divF k l) x)) (σ j))
    (hp0 : ∀ j k m l, Integrable (fun x ↦
      dotVec3C (crossVec3C (realToVec3C (n j x)) (g j m x))
        (singleLayerOp (σ k) (n j) ((ω / c₀ : ℝ) : ℂ) (f k l) (divF k l) x)) (σ j))
    (hpe1 : ∀ j k m l, Integrable (fun x ↦
      dotVec3C (crossVec3C (realToVec3C (n j x)) (g j m x))
        (singleLayerOpExt (σ k) (n j) ((ω / c k : ℝ) : ℂ) (f k l) (divF k l) x)) (σ j))
    (hpe0 : ∀ j k m l, Integrable (fun x ↦
      dotVec3C (crossVec3C (realToVec3C (n j x)) (g j m x))
        (singleLayerOpExt (σ k) (n j) ((ω / c₀ : ℝ) : ℂ) (f k l) (divF k l) x)) (σ j)) :
    mtMuellerSystemMatrix M ε₀ μ₀ c₀ ε μ c G K₀ K₁
        (fun j k ↦ mtSingleLayerOpMatrix (σ j) (σ k) (n j) ((ω / c₀ : ℝ) : ℂ)
          (g j) (f k) (divF k))
        (fun j k ↦ mtSingleLayerOpMatrix (σ j) (σ k) (n j) ((ω / c k : ℝ) : ℂ)
          (g j) (f k) (divF k)) =
      mtMuellerSystemMatrix M ε₀ μ₀ c₀ ε μ c G K₀ K₁
        (fun j k ↦ mtSingleLayerOpExtMatrix (σ j) (σ k) (n j) ((ω / c₀ : ℝ) : ℂ)
          (g j) (f k) (divF k))
        (fun j k ↦ mtSingleLayerOpExtMatrix (σ j) (σ k) (n j) ((ω / c k : ℝ) : ℂ)
          (g j) (f k) (divF k)) := by
  ext ⟨j, r⟩ ⟨k, s⟩
  have h01 := mtSingleLayerOffDiagMatrix_eq_ext (σ j) (n j) hc₀ (hc k) hω (g j) (f k) (divF k)
    (hdiv k) (hstat_int j k) (hstat_diff j k) (hp1 j k) (hp0 j k) (hpe1 j k) (hpe0 j k)
  have h10 := mtSingleLayerOffDiagMatrix_sub_eq_ext (σ j) (n j) hc₀ (hc k) hω (g j) (f k) (divF k)
    (hdiv k) (hstat_int j k) (hstat_diff j k) (hp1 j k) (hp0 j k) (hpe1 j k) (hpe0 j k)
  rcases r with r | r <;> rcases s with s | s
  · rfl
  · exact congrFun (congrFun h01 r) s
  · exact congrFun (congrFun h10 r) s
  · rfl

theorem card_mtTrialIdx {ι : Type*} [Fintype ι] (M : ι → ClosedOrientableSurfaceMesh) :
    Fintype.card (MTTrialIdx M) = ∑ k : ι, 2 * Fintype.card (M k).E := by
  simp only [MTTrialIdx, Fintype.card_sigma, Fintype.card_sum, two_mul]

/-- Genuine 3D geometric non-conformal mesh independence of `MTTrialIdx`: `octahedronEmbedded`
and `tetrahedronEmbedded` share a non-degenerate 2D interface triangle, fail mutual vertex
conformity (hanging vertices on the shared interface), and still assemble independently into
`MTTrialIdx M` of cardinality `2 * 12 + 2 * 6 = 36`. -/
theorem nonconformal_mesh_independence :
    let M : Fin 2 → ClosedOrientableSurfaceMesh :=
      ![octahedronEmbedded.mesh, tetrahedronEmbedded.mesh]
    (convexHull ℝ
        {tetrahedronEmbedded.pos (0 : Fin 4), tetrahedronEmbedded.pos (1 : Fin 4),
          tetrahedronEmbedded.pos (2 : Fin 4)} ⊆
      octahedronEmbedded.surface ∩ tetrahedronEmbedded.surface ∧
      AffineIndependent ℝ (fun i : Fin 3 ↦ tetrahedronEmbedded.pos i.castSucc)) ∧
    ¬ AreMutuallyConformalOnInterface octahedronEmbedded tetrahedronEmbedded ∧
    Fintype.card (M 0).E ≠ Fintype.card (M 1).E ∧ (∀ k : Fin 2, (M k).IsTriangulated) ∧
      Fintype.card (MTTrialIdx M) = 36 := by
  dsimp only
  refine ⟨shared_interface_octahedron_tetrahedron_contains_triangle,
    not_areMutuallyConformalOnInterface_octahedron_tetrahedron, ?_, ?_, ?_⟩
  · change Fintype.card octahedronEmbedded.mesh.E ≠ Fintype.card tetrahedronEmbedded.mesh.E
    rw [octahedronEmbedded_mesh, tetrahedronEmbedded_mesh, card_edges_octahedronMesh,
      Papers.arxiv_2608_08314.card_edges_tetrahedronMesh]
    norm_num
  · intro k
    fin_cases k
    · change octahedronEmbedded.mesh.IsTriangulated
      rw [octahedronEmbedded_mesh]
      exact octahedronMesh_isTriangulated
    · change tetrahedronEmbedded.mesh.IsTriangulated
      rw [tetrahedronEmbedded_mesh]
      exact Papers.arxiv_2608_08314.tetrahedronMesh_isTriangulated
  · rw [card_mtTrialIdx, Fin.sum_univ_two]
    change 2 * Fintype.card octahedronEmbedded.mesh.E +
      2 * Fintype.card tetrahedronEmbedded.mesh.E = 36
    rw [octahedronEmbedded_mesh, tetrahedronEmbedded_mesh, card_edges_octahedronMesh,
      Papers.arxiv_2608_08314.card_edges_tetrahedronMesh]

/-- Structural junction obstruction for single-trace Buffa--Christiansen dual-cell spaces: on any
connected subdomain adjacency graph `G` containing an odd cycle (with `2 ≠ 0` in `K`), the
single-trace BC dual-cell space collapses to `⊥`, has strictly smaller dimension than the dual of
the single-trace RWG interface space, and admits no surjective linear map onto it. -/
theorem singleTrace_bc_junction_obstruction {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {ι : Type*} [Finite ι] {G : SimpleGraph ι} (hconn : G.Connected)
    (hodd : ∃ u : ι, ∃ w : G.Walk u u, Odd w.length) :
    singleTraceBCDualCellSpace K G = ⊥ ∧
      Module.finrank K (singleTraceBCDualCellSpace K G) <
        Module.finrank K (Module.Dual K (singleTraceRwgInterfaceSpace K G)) ∧
      ∀ q : singleTraceBCDualCellSpace K G →ₗ[K]
        Module.Dual K (singleTraceRwgInterfaceSpace K G), ¬ Function.Surjective q := by
  have hadj : ∃ j k, G.Adj j k := by
    obtain ⟨u, w, hw⟩ := hodd
    cases w with
    | nil => exact absurd hw (by simp)
    | @cons _ b _ hab _ => exact ⟨u, b, hab⟩
  have hbot := singleTraceBCDualCellSpace_eq_bot_of_connected_odd_cycle (K := K) hconn hodd h2
  have hpos := finrank_singleTraceRwgInterfaceSpace_pos (K := K) hadj
  have hlt : Module.finrank K (singleTraceBCDualCellSpace K G) <
      Module.finrank K (Module.Dual K (singleTraceRwgInterfaceSpace K G)) := by
    rw [hbot, finrank_bot, Subspace.dual_finrank_eq]
    exact hpos
  refine ⟨hbot, hlt, fun q hq ↦ ?_⟩
  exact absurd (LinearMap.finrank_le_finrank_of_surjective hq) (not_le_of_gt hlt)

/-- Dual counterpart of `singleTrace_bc_junction_obstruction`: any space `Bst` embedding
injectively into `singleTraceBCDualCellSpace K G` on a connected odd-cycle adjacency graph `G`
admits no surjective linear pairing with `Module.Dual K (singleTraceRwgInterfaceSpace K G)`. -/
theorem singleTrace_conforming_subspace_not_dual {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {ι : Type*} [Finite ι] {G : SimpleGraph ι} (hconn : G.Connected)
    (hodd : ∃ u : ι, ∃ w : G.Walk u u, Odd w.length)
    {Bst : Type*} [AddCommGroup Bst] [Module K Bst]
    (ι_map : Bst →ₗ[K] singleTraceBCDualCellSpace K G) (hι : Function.Injective ι_map) :
    Module.finrank K Bst <
        Module.finrank K (Module.Dual K (singleTraceRwgInterfaceSpace K G)) ∧
      ∀ q : Bst →ₗ[K] Module.Dual K (singleTraceRwgInterfaceSpace K G),
        ¬ Function.Surjective q := by
  obtain ⟨_, hlt, _⟩ := singleTrace_bc_junction_obstruction h2 hconn hodd
  have hle : Module.finrank K Bst ≤ Module.finrank K (singleTraceBCDualCellSpace K G) :=
    LinearMap.finrank_le_finrank_of_injective hι
  have hlt' : Module.finrank K Bst <
      Module.finrank K (Module.Dual K (singleTraceRwgInterfaceSpace K G)) :=
    lt_of_le_of_lt hle hlt
  refine ⟨hlt', fun q hq ↦ ?_⟩
  have : FiniteDimensional K Bst := FiniteDimensional.of_injective ι_map hι
  exact absurd (LinearMap.finrank_le_finrank_of_surjective hq) (not_le_of_gt hlt')

/-- Concrete complex witness contrasting a three-subdomain junction (`G = ⊤ : SimpleGraph (Fin 3)`,
where single-trace BC dual-cell collapses to `⊥` while single-trace RWG has dimension `3` and is
self-dual) against a two-subdomain interface (`G = ⊤ : SimpleGraph (Fin 2)`, where single-trace BC
is isomorphic to the dual of single-trace RWG). -/
theorem singleTrace_bc_junction_obstruction_witness :
    singleTraceBCDualCellSpace ℂ (⊤ : SimpleGraph (Fin 3)) = ⊥ ∧
    Module.finrank ℂ (singleTraceRwgInterfaceSpace ℂ (⊤ : SimpleGraph (Fin 3))) = 3 ∧
    (∀ q : singleTraceBCDualCellSpace ℂ (⊤ : SimpleGraph (Fin 3)) →ₗ[ℂ]
        Module.Dual ℂ (singleTraceRwgInterfaceSpace ℂ (⊤ : SimpleGraph (Fin 3))),
      ¬ Function.Surjective q) ∧
    Nonempty (singleTraceBCDualCellSpace ℂ (⊤ : SimpleGraph (Fin 2)) ≃ₗ[ℂ]
      Module.Dual ℂ (singleTraceRwgInterfaceSpace ℂ (⊤ : SimpleGraph (Fin 2)))) ∧
    Nonempty (singleTraceRwgInterfaceSpace ℂ (⊤ : SimpleGraph (Fin 3)) ≃ₗ[ℂ]
      Module.Dual ℂ (singleTraceRwgInterfaceSpace ℂ (⊤ : SimpleGraph (Fin 3)))) := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := by
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    by_cases huv : u = v
    · subst huv; exact ⟨SimpleGraph.Walk.nil⟩
    · exact ⟨SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil⟩
  let w : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
    SimpleGraph.Walk.cons (by decide : (0 : Fin 3) ≠ 1)
      (SimpleGraph.Walk.cons (by decide : (1 : Fin 3) ≠ 2)
        (SimpleGraph.Walk.cons (by decide : (2 : Fin 3) ≠ 0) SimpleGraph.Walk.nil))
  have hobs := singleTrace_bc_junction_obstruction h2 hconn ⟨0, w, ⟨1, rfl⟩⟩
  exact ⟨hobs.1, finrank_singleTraceRwgInterfaceSpace_fin3, hobs.2.2,
    singleTrace_bc_twoSubdomain_dual_equiv, singleTrace_rwg_threeSubdomain_dual_equiv⟩

end DiscretizedMTMueller

/-! ### Stabilized Multitrace Müller Formulation and Rescaling Calculus -/

section StabilizedMTMueller

/-- Block-diagonal Gram matrix $\mathbb{G} = \mathrm{diag}(\mathbf{G}_k)_{k \in \iota}$. -/
def mtMuellerGramMatrix {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (G : ∀ k : ι, Matrix (M k).E (M k).E ℂ) :
    Matrix (MTTrialIdx M) (MTTrialIdx M) ℂ := mtDiag (fun k ↦ muellerGramMatrix (G k))

/-- Definitional expansion of `mtMuellerGramMatrix`. -/
lemma mtMuellerGramMatrix_def {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (G : ∀ k : ι, Matrix (M k).E (M k).E ℂ) :
    mtMuellerGramMatrix M G = mtDiag (fun k ↦ muellerGramMatrix (G k)) := by rfl

@[simp] theorem mtBlock_mtMuellerGramMatrix {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (G : ∀ k : ι, Matrix (M k).E (M k).E ℂ) (k : ι) :
    mtBlock (mtMuellerGramMatrix M G) k k = muellerGramMatrix (G k) :=
  mtBlock_mtDiag_eq (fun l ↦ muellerGramMatrix (G l)) k

theorem mtBlock_mtMuellerGramMatrix_ne {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (G : ∀ k : ι, Matrix (M k).E (M k).E ℂ)
    {j k : ι} (h : j ≠ k) : mtBlock (mtMuellerGramMatrix M G) j k = 0 :=
  mtBlock_mtDiag_ne (fun l ↦ muellerGramMatrix (G l)) h

theorem isUnit_mtMuellerGramMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) {G : ∀ k : ι, Matrix (M k).E (M k).E ℂ}
    (hG : ∀ k, IsUnit (G k)) : IsUnit (mtMuellerGramMatrix M G) :=
  isUnit_mtDiag fun k ↦ isUnit_muellerGramMatrix (hG k)

theorem inv_mtMuellerGramMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) {G : ∀ k : ι, Matrix (M k).E (M k).E ℂ}
    (hG : ∀ k, IsUnit (G k)) :
    (mtMuellerGramMatrix M G)⁻¹ = mtDiag (fun k ↦ (muellerGramMatrix (G k))⁻¹) :=
  inv_mtDiag fun k ↦ isUnit_muellerGramMatrix (hG k)

@[simp] theorem mtBlock_inv_mtMuellerGramMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) {G : ∀ k : ι, Matrix (M k).E (M k).E ℂ}
    (hG : ∀ k, IsUnit (G k)) (k : ι) :
    mtBlock (mtMuellerGramMatrix M G)⁻¹ k k = (muellerGramMatrix (G k))⁻¹ := by
  rw [inv_mtMuellerGramMatrix M hG, mtBlock_mtDiag_eq]

theorem mtBlock_inv_mtMuellerGramMatrix_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) {G : ∀ k : ι, Matrix (M k).E (M k).E ℂ}
    (hG : ∀ k, IsUnit (G k)) {j k : ι} (h : j ≠ k) :
    mtBlock (mtMuellerGramMatrix M G)⁻¹ j k = 0 := by
  rw [inv_mtMuellerGramMatrix M hG, mtBlock_mtDiag_ne _ h]

/-- Block-diagonal non-solenoidal projector $\mathbb{P}^{\Sigma}$. -/
noncomputable def mtMuellerStarProjector {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) : Matrix (MTTrialIdx M) (MTTrialIdx M) ℂ :=
  mtDiag (fun k ↦ muellerStarProjector (M k))

/-- Definitional expansion of `mtMuellerStarProjector`. -/
lemma mtMuellerStarProjector_def {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) :
    mtMuellerStarProjector M = mtDiag (fun k ↦ muellerStarProjector (M k)) := by rfl

/-- Block-diagonal solenoidal projector $\mathbb{P}^{\Lambda\mathrm{H}}$. -/
noncomputable def mtMuellerSolenoidalProjector {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) : Matrix (MTTrialIdx M) (MTTrialIdx M) ℂ :=
  mtDiag (fun k ↦ muellerSolenoidalProjector (M k))

/-- Definitional expansion of `mtMuellerSolenoidalProjector`. -/
lemma mtMuellerSolenoidalProjector_def {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) :
    mtMuellerSolenoidalProjector M = mtDiag (fun k ↦ muellerSolenoidalProjector (M k)) := by rfl

@[simp, grind =] theorem mtMuellerStarProjector_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) :
    mtMuellerStarProjector M * mtMuellerStarProjector M = mtMuellerStarProjector M := by
  rw [mtMuellerStarProjector_def, mtDiag_mul_mtDiag]; simp_rw [muellerStarProjector_mul_self]

@[simp, grind =] theorem mtMuellerSolenoidalProjector_mul_self {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M : ι → ClosedOrientableSurfaceMesh) :
    mtMuellerSolenoidalProjector M * mtMuellerSolenoidalProjector M =
      mtMuellerSolenoidalProjector M := by
  rw [mtMuellerSolenoidalProjector_def, mtDiag_mul_mtDiag]
  simp_rw [muellerSolenoidalProjector_mul_self]

@[simp, grind =] theorem mtMuellerStarProjector_mul_solenoidalProjector {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M : ι → ClosedOrientableSurfaceMesh) :
    mtMuellerStarProjector M * mtMuellerSolenoidalProjector M = 0 := by
  rw [mtMuellerStarProjector_def, mtMuellerSolenoidalProjector_def, mtDiag_mul_mtDiag]
  simp_rw [muellerStarProjector_mul_solenoidalProjector]
  rw [mtDiag_def, show (fun _ : ι ↦ (0 : Matrix _ _ ℂ)) = 0 from rfl, Matrix.blockDiagonal'_zero]

@[simp, grind =] theorem mtMuellerSolenoidalProjector_mul_starProjector {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M : ι → ClosedOrientableSurfaceMesh) :
    mtMuellerSolenoidalProjector M * mtMuellerStarProjector M = 0 := by
  rw [mtMuellerStarProjector_def, mtMuellerSolenoidalProjector_def, mtDiag_mul_mtDiag]
  simp_rw [muellerSolenoidalProjector_mul_starProjector]
  rw [mtDiag_def, show (fun _ : ι ↦ (0 : Matrix _ _ ℂ)) = 0 from rfl, Matrix.blockDiagonal'_zero]

@[simp, grind =] theorem mtMuellerStarProjector_add_solenoidalProjector {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) :
    mtMuellerStarProjector M + mtMuellerSolenoidalProjector M = 1 := by
  rw [mtMuellerStarProjector_def, mtMuellerSolenoidalProjector_def, ← mtDiag_add]
  simp_rw [muellerStarProjector_add_solenoidalProjector]; exact mtDiag_one

@[simp, grind =] theorem mtMuellerSolenoidalProjector_add_starProjector {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) :
    mtMuellerSolenoidalProjector M + mtMuellerStarProjector M = 1 := by
  rw [add_comm, mtMuellerStarProjector_add_solenoidalProjector]

theorem one_sub_mtMuellerStarProjector {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) :
    1 - mtMuellerStarProjector M = mtMuellerSolenoidalProjector M := by
  rw [← mtMuellerStarProjector_add_solenoidalProjector M, add_sub_cancel_left]

theorem one_sub_mtMuellerSolenoidalProjector {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) :
    1 - mtMuellerSolenoidalProjector M = mtMuellerStarProjector M := by
  rw [← mtMuellerSolenoidalProjector_add_starProjector M, add_sub_cancel_left]

@[simp] theorem isHermitian_mtMuellerStarProjector {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) : (mtMuellerStarProjector M).IsHermitian := by
  rw [mtMuellerStarProjector_def, isHermitian_mtDiag_iff]
  exact fun k ↦ isHermitian_muellerStarProjector (M k)

@[simp] theorem isHermitian_mtMuellerSolenoidalProjector {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) : (mtMuellerSolenoidalProjector M).IsHermitian := by
  rw [mtMuellerSolenoidalProjector_def, isHermitian_mtDiag_iff]
  exact fun k ↦ isHermitian_muellerSolenoidalProjector (M k)

theorem mtVecBlock_mtMuellerStarProjector_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (u : MTTrialIdx M → ℂ) (k : ι) :
    mtVecBlock (mtMuellerStarProjector M *ᵥ u) k =
      muellerStarProjector (M k) *ᵥ mtVecBlock u k := mtVecBlock_mtDiag_mulVec _ u k

theorem mtVecBlock_mtMuellerSolenoidalProjector_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (u : MTTrialIdx M → ℂ) (k : ι) :
    mtVecBlock (mtMuellerSolenoidalProjector M *ᵥ u) k =
      muellerSolenoidalProjector (M k) *ᵥ mtVecBlock u k := mtVecBlock_mtDiag_mulVec _ u k

/-- Block-diagonal multitrace right rescaling operator
$\mathbb{P}(\omega) = \mathrm{diag}(\mathbf{P}_k(\omega))_{k \in \iota}$ parameterized by
subdomain wave speeds `cLoc` and characteristic lengths `dLoc`. -/
noncomputable def mtMuellerRescaling {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (cLoc dLoc : ι → ℝ) (ω : ℝ) :
    Matrix (MTTrialIdx M) (MTTrialIdx M) ℂ :=
  mtDiag (fun k ↦ muellerRescaling (M k) (cLoc k) (dLoc k) ω)

/-- Definitional expansion of `mtMuellerRescaling`. -/
lemma mtMuellerRescaling_def {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (cLoc dLoc : ι → ℝ) (ω : ℝ) :
    mtMuellerRescaling M cLoc dLoc ω =
      mtDiag (fun k ↦ muellerRescaling (M k) (cLoc k) (dLoc k) ω) := by rfl

@[simp] theorem mtBlock_mtMuellerRescaling {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (cLoc dLoc : ι → ℝ) (ω : ℝ) (k : ι) :
    mtBlock (mtMuellerRescaling M cLoc dLoc ω) k k =
      muellerRescaling (M k) (cLoc k) (dLoc k) ω := mtBlock_mtDiag_eq _ k

theorem mtBlock_mtMuellerRescaling_ne {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (cLoc dLoc : ι → ℝ) (ω : ℝ) {j k : ι} (h : j ≠ k) :
    mtBlock (mtMuellerRescaling M cLoc dLoc ω) j k = 0 := mtBlock_mtDiag_ne _ h

theorem mtMuellerRescaling_uniform_eq_projRescaling {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (c₀ d ω : ℝ) :
    mtMuellerRescaling M (fun _ ↦ c₀) (fun _ ↦ d) ω =
      projRescaling (mtMuellerStarProjector M) (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ)) := by
  rw [mtMuellerRescaling_def, projRescaling_def, one_sub_mtMuellerStarProjector,
    mtMuellerStarProjector_def, mtMuellerSolenoidalProjector_def, ← mtDiag_smul, ← mtDiag_add]
  congr 1; ext k r c; rw [muellerRescaling_eq]

theorem isUnit_mtMuellerRescaling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) {cLoc dLoc : ι → ℝ} {ω : ℝ}
    (hc : ∀ k, cLoc k ≠ 0) (hd : ∀ k, dLoc k ≠ 0) (hω : ω ≠ 0) :
    IsUnit (mtMuellerRescaling M cLoc dLoc ω) :=
  isUnit_mtDiag fun k ↦ isUnit_muellerRescaling (M k) (hc k) (hd k) hω

theorem inv_mtMuellerRescaling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) {cLoc dLoc : ι → ℝ} {ω : ℝ}
    (hc : ∀ k, cLoc k ≠ 0) (hd : ∀ k, dLoc k ≠ 0) (hω : ω ≠ 0) :
    (mtMuellerRescaling M cLoc dLoc ω)⁻¹ =
      mtDiag (fun k ↦ (muellerRescaling (M k) (cLoc k) (dLoc k) ω)⁻¹) :=
  inv_mtDiag fun k ↦ isUnit_muellerRescaling (M k) (hc k) (hd k) hω

@[simp] theorem mtBlock_inv_mtMuellerRescaling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) {cLoc dLoc : ι → ℝ} {ω : ℝ}
    (hc : ∀ k, cLoc k ≠ 0) (hd : ∀ k, dLoc k ≠ 0) (hω : ω ≠ 0) (k : ι) :
    mtBlock (mtMuellerRescaling M cLoc dLoc ω)⁻¹ k k =
      (muellerRescaling (M k) (cLoc k) (dLoc k) ω)⁻¹ := by
  rw [inv_mtMuellerRescaling M hc hd hω, mtBlock_mtDiag_eq]

theorem mtBlock_inv_mtMuellerRescaling_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) {cLoc dLoc : ι → ℝ} {ω : ℝ}
    (hc : ∀ k, cLoc k ≠ 0) (hd : ∀ k, dLoc k ≠ 0) (hω : ω ≠ 0) {j k : ι} (h : j ≠ k) :
    mtBlock (mtMuellerRescaling M cLoc dLoc ω)⁻¹ j k = 0 := by
  rw [inv_mtMuellerRescaling M hc hd hω, mtBlock_mtDiag_ne _ h]

/-- Constant ($\omega$-independent) block-diagonal projector ratio relating two parameter
choices `(cLoc₀, dLoc₀)` and `(cLoc₁, dLoc₁)` via $(c_{1,k}^{-1} d_{1,k}) / (c_{0,k}^{-1}
d_{0,k})$. -/
noncomputable def mtMuellerParamRatio {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (cLoc₀ dLoc₀ cLoc₁ dLoc₁ : ι → ℝ) :
    Matrix (MTTrialIdx M) (MTTrialIdx M) ℂ :=
  mtDiag (fun k ↦ projRescaling (muellerStarProjector (M k))
    (((cLoc₁ k)⁻¹ * dLoc₁ k / ((cLoc₀ k)⁻¹ * dLoc₀ k) : ℝ) : ℂ))

/-- Definitional expansion of `mtMuellerParamRatio`. -/
lemma mtMuellerParamRatio_def {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (cLoc₀ dLoc₀ cLoc₁ dLoc₁ : ι → ℝ) :
    mtMuellerParamRatio M cLoc₀ dLoc₀ cLoc₁ dLoc₁ =
      mtDiag (fun k ↦ projRescaling (muellerStarProjector (M k))
        (((cLoc₁ k)⁻¹ * dLoc₁ k / ((cLoc₀ k)⁻¹ * dLoc₀ k) : ℝ) : ℂ)) := by rfl

theorem isUnit_mtMuellerParamRatio {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) {cLoc₀ dLoc₀ cLoc₁ dLoc₁ : ι → ℝ}
    (hc₀ : ∀ k, cLoc₀ k ≠ 0) (hd₀ : ∀ k, dLoc₀ k ≠ 0)
    (hc₁ : ∀ k, cLoc₁ k ≠ 0) (hd₁ : ∀ k, dLoc₁ k ≠ 0) :
    IsUnit (mtMuellerParamRatio M cLoc₀ dLoc₀ cLoc₁ dLoc₁) :=
  isUnit_mtDiag fun k ↦ isUnit_projRescaling (muellerStarProjector_mul_self (M k))
    (Complex.ofReal_ne_zero.mpr (div_ne_zero (mul_ne_zero (inv_ne_zero (hc₁ k)) (hd₁ k))
      (mul_ne_zero (inv_ne_zero (hc₀ k)) (hd₀ k))))

theorem inv_mtMuellerParamRatio {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) {cLoc₀ dLoc₀ cLoc₁ dLoc₁ : ι → ℝ}
    (hc₀ : ∀ k, cLoc₀ k ≠ 0) (hd₀ : ∀ k, dLoc₀ k ≠ 0)
    (hc₁ : ∀ k, cLoc₁ k ≠ 0) (hd₁ : ∀ k, dLoc₁ k ≠ 0) :
    (mtMuellerParamRatio M cLoc₀ dLoc₀ cLoc₁ dLoc₁)⁻¹ =
      mtMuellerParamRatio M cLoc₁ dLoc₁ cLoc₀ dLoc₀ := by
  have hne : ∀ k, (((cLoc₁ k)⁻¹ * dLoc₁ k / ((cLoc₀ k)⁻¹ * dLoc₀ k) : ℝ) : ℂ) ≠ 0 := fun k ↦
    Complex.ofReal_ne_zero.mpr (div_ne_zero (mul_ne_zero (inv_ne_zero (hc₁ k)) (hd₁ k))
      (mul_ne_zero (inv_ne_zero (hc₀ k)) (hd₀ k)))
  rw [mtMuellerParamRatio_def, mtMuellerParamRatio_def, inv_mtDiag fun k ↦
    isUnit_projRescaling (muellerStarProjector_mul_self (M k)) (hne k)]
  congr 1; ext k r c
  rw [inv_projRescaling (muellerStarProjector_mul_self (M k)) (hne k), ← Complex.ofReal_inv,
    inv_div]

theorem mtBlock_mtMuellerParamRatio_uniform {ι : Type*} [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) {c₀ c₁ d : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0)
    (hd : d ≠ 0) (k : ι) :
    mtBlock (mtMuellerParamRatio M (fun _ ↦ c₀) (fun _ ↦ d) (fun _ ↦ c₁) (fun _ ↦ d)) k k =
      muellerSpeedRatio (M k) c₀ c₁ := by
  rw [mtMuellerParamRatio_def, mtBlock_mtDiag_eq, muellerSpeedRatio_eq_projRescaling]
  congr 2; field_simp [hc₀, hc₁, hd]

/-- Wave-travel-time invariance of `mtMuellerRescaling`: for nonzero parameters and frequency,
`(mtMuellerRescaling M cLoc₀ dLoc₀ ω)⁻¹ * mtMuellerRescaling M cLoc₁ dLoc₁ ω` equals
`mtMuellerParamRatio M cLoc₀ dLoc₀ cLoc₁ dLoc₁`, relating the two auxiliary unknowns. -/
theorem mtMuellerRescaling_param_ratio {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) {cLoc₀ dLoc₀ cLoc₁ dLoc₁ : ι → ℝ} {ω : ℝ}
    (hc₀ : ∀ k, cLoc₀ k ≠ 0) (hd₀ : ∀ k, dLoc₀ k ≠ 0)
    (hc₁ : ∀ k, cLoc₁ k ≠ 0) (hd₁ : ∀ k, dLoc₁ k ≠ 0) (hω : ω ≠ 0) :
    (mtMuellerRescaling M cLoc₀ dLoc₀ ω)⁻¹ * mtMuellerRescaling M cLoc₁ dLoc₁ ω =
        mtMuellerParamRatio M cLoc₀ dLoc₀ cLoc₁ dLoc₁ ∧
      ∀ u : MTTrialIdx M → ℂ, (mtMuellerRescaling M cLoc₀ dLoc₀ ω)⁻¹ *ᵥ u =
        mtMuellerParamRatio M cLoc₀ dLoc₀ cLoc₁ dLoc₁ *ᵥ
          ((mtMuellerRescaling M cLoc₁ dLoc₁ ω)⁻¹ *ᵥ u) := by
  have hmat : (mtMuellerRescaling M cLoc₀ dLoc₀ ω)⁻¹ * mtMuellerRescaling M cLoc₁ dLoc₁ ω =
      mtMuellerParamRatio M cLoc₀ dLoc₀ cLoc₁ dLoc₁ := by
    rw [inv_mtMuellerRescaling M hc₀ hd₀ hω, mtMuellerRescaling_def, mtDiag_mul_mtDiag,
      mtMuellerParamRatio_def]
    congr 1; ext k r c
    have hne : Complex.I * (ω : ℂ) * (cLoc₀ k : ℂ)⁻¹ * (dLoc₀ k : ℂ) ≠ 0 := by
      simp [Complex.I_ne_zero, hω, hc₀ k, hd₀ k]
    rw [muellerRescaling_eq_projRescaling, muellerRescaling_eq_projRescaling,
      inv_projRescaling (muellerStarProjector_mul_self (M k)) hne,
      projRescaling_mul_projRescaling (muellerStarProjector_mul_self (M k))]
    congr 2; push_cast; field_simp [hc₀ k, hd₀ k, hc₁ k, hd₁ k, hω, Complex.I_ne_zero]
  refine ⟨hmat, fun u ↦ ?_⟩
  have hdet₁ : IsUnit (mtMuellerRescaling M cLoc₁ dLoc₁ ω).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mtMuellerRescaling M hc₁ hd₁ hω)
  calc (mtMuellerRescaling M cLoc₀ dLoc₀ ω)⁻¹ *ᵥ u
      = ((mtMuellerRescaling M cLoc₀ dLoc₀ ω)⁻¹ *
          (mtMuellerRescaling M cLoc₁ dLoc₁ ω * (mtMuellerRescaling M cLoc₁ dLoc₁ ω)⁻¹)) *ᵥ u :=
          by rw [Matrix.mul_nonsing_inv _ hdet₁, Matrix.mul_one]
    _ = mtMuellerParamRatio M cLoc₀ dLoc₀ cLoc₁ dLoc₁ *ᵥ
          ((mtMuellerRescaling M cLoc₁ dLoc₁ ω)⁻¹ *ᵥ u) := by
          rw [← Matrix.mul_assoc, hmat, Matrix.mulVec_mulVec]

/-- Stabilized multitrace Müller system matrix
$\mathbb{P}(\omega)^{-1} \mathbb{G}^{-1} \mathbb{M} \mathbb{P}(\omega)$. -/
noncomputable def stabilizedMTMuellerMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (cLoc dLoc : ι → ℝ) (ω : ℝ)
    (G : ∀ k : ι, Matrix (M k).E (M k).E ℂ) (Msys : Matrix (MTTrialIdx M) (MTTrialIdx M) ℂ) :
    Matrix (MTTrialIdx M) (MTTrialIdx M) ℂ :=
  (mtMuellerRescaling M cLoc dLoc ω)⁻¹ * (mtMuellerGramMatrix M G)⁻¹ * Msys *
    mtMuellerRescaling M cLoc dLoc ω

/-- Definitional expansion of `stabilizedMTMuellerMatrix`. -/
lemma stabilizedMTMuellerMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (cLoc dLoc : ι → ℝ) (ω : ℝ)
    (G : ∀ k : ι, Matrix (M k).E (M k).E ℂ) (Msys : Matrix (MTTrialIdx M) (MTTrialIdx M) ℂ) :
    stabilizedMTMuellerMatrix M cLoc dLoc ω G Msys =
      (mtMuellerRescaling M cLoc dLoc ω)⁻¹ * (mtMuellerGramMatrix M G)⁻¹ * Msys *
        mtMuellerRescaling M cLoc dLoc ω := by rfl

/-- Stabilized multitrace Müller right-hand side vector
$\mathbb{P}(\omega)^{-1} \mathbb{G}^{-1} \underline{\mathbf{u}}^{\mathrm{inc}}$. -/
noncomputable def stabilizedMTMuellerRhs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (cLoc dLoc : ι → ℝ) (ω : ℝ)
    (G : ∀ k : ι, Matrix (M k).E (M k).E ℂ) (uInc : MTTrialIdx M → ℂ) : MTTrialIdx M → ℂ :=
  (mtMuellerRescaling M cLoc dLoc ω)⁻¹ *ᵥ ((mtMuellerGramMatrix M G)⁻¹ *ᵥ uInc)

/-- Definitional expansion of `stabilizedMTMuellerRhs`. -/
lemma stabilizedMTMuellerRhs_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) (cLoc dLoc : ι → ℝ) (ω : ℝ)
    (G : ∀ k : ι, Matrix (M k).E (M k).E ℂ) (uInc : MTTrialIdx M → ℂ) :
    stabilizedMTMuellerRhs M cLoc dLoc ω G uInc =
      (mtMuellerRescaling M cLoc dLoc ω)⁻¹ *ᵥ ((mtMuellerGramMatrix M G)⁻¹ *ᵥ uInc) := by rfl

/-- Exact $(j, k)$ subdomain block decomposition of `stabilizedMTMuellerMatrix`. -/
theorem mtBlock_stabilizedMTMuellerMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) {cLoc dLoc : ι → ℝ} {ω : ℝ}
    (hc : ∀ k, cLoc k ≠ 0) (hd : ∀ k, dLoc k ≠ 0) (hω : ω ≠ 0)
    {G : ∀ k : ι, Matrix (M k).E (M k).E ℂ} (hG : ∀ k, IsUnit (G k))
    (Msys : Matrix (MTTrialIdx M) (MTTrialIdx M) ℂ) (j k : ι) :
    mtBlock (stabilizedMTMuellerMatrix M cLoc dLoc ω G Msys) j k =
      (muellerRescaling (M j) (cLoc j) (dLoc j) ω)⁻¹ * (muellerGramMatrix (G j))⁻¹ *
        mtBlock Msys j k * muellerRescaling (M k) (cLoc k) (dLoc k) ω := by
  rw [stabilizedMTMuellerMatrix_def, inv_mtMuellerRescaling M hc hd hω,
    inv_mtMuellerGramMatrix M hG, mtDiag_mul_mtDiag, mtMuellerRescaling_def,
    mtBlock_mul_mtDiag, mtBlock_mtDiag_mul, Matrix.mul_assoc]

/-- Exact $k$-th subdomain slice of `stabilizedMTMuellerRhs`. -/
theorem mtVecBlock_stabilizedMTMuellerRhs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) {cLoc dLoc : ι → ℝ} {ω : ℝ}
    (hc : ∀ k, cLoc k ≠ 0) (hd : ∀ k, dLoc k ≠ 0) (hω : ω ≠ 0)
    {G : ∀ k : ι, Matrix (M k).E (M k).E ℂ} (hG : ∀ k, IsUnit (G k))
    (uInc : MTTrialIdx M → ℂ) (k : ι) :
    mtVecBlock (stabilizedMTMuellerRhs M cLoc dLoc ω G uInc) k =
      (muellerRescaling (M k) (cLoc k) (dLoc k) ω)⁻¹ *ᵥ
        ((muellerGramMatrix (G k))⁻¹ *ᵥ mtVecBlock uInc k) := by
  rw [stabilizedMTMuellerRhs_def, inv_mtMuellerRescaling M hc hd hω,
    inv_mtMuellerGramMatrix M hG, mtVecBlock_mtDiag_mulVec, mtVecBlock_mtDiag_mulVec]

/-- Exact equivalence between the stabilized multitrace Müller system and the original mixed
multitrace Müller system under
$\underline{\mathbf{u}} = \mathbb{P}(\omega) \underline{\mathbf{v}}$. -/
theorem stabilizedMTMueller_mulVec_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) {cLoc dLoc : ι → ℝ} {ω : ℝ}
    (hc : ∀ k, cLoc k ≠ 0) (hd : ∀ k, dLoc k ≠ 0) (hω : ω ≠ 0)
    {G : ∀ k : ι, Matrix (M k).E (M k).E ℂ} (hG : ∀ k, IsUnit (G k))
    (Msys : Matrix (MTTrialIdx M) (MTTrialIdx M) ℂ) (v uInc : MTTrialIdx M → ℂ) :
    stabilizedMTMuellerMatrix M cLoc dLoc ω G Msys *ᵥ v =
        stabilizedMTMuellerRhs M cLoc dLoc ω G uInc ↔
      Msys *ᵥ (mtMuellerRescaling M cLoc dLoc ω *ᵥ v) = uInc := by
  let P := mtMuellerRescaling M cLoc dLoc ω
  let G₂ := mtMuellerGramMatrix M G
  have hPdet : IsUnit P.det :=
    (Matrix.isUnit_iff_isUnit_det P).mp (isUnit_mtMuellerRescaling M hc hd hω)
  have hGdet : IsUnit G₂.det :=
    (Matrix.isUnit_iff_isUnit_det G₂).mp (isUnit_mtMuellerGramMatrix M hG)
  rw [stabilizedMTMuellerMatrix_def, stabilizedMTMuellerRhs_def]
  change (P⁻¹ * G₂⁻¹ * Msys * P) *ᵥ v = P⁻¹ *ᵥ (G₂⁻¹ *ᵥ uInc) ↔ Msys *ᵥ (P *ᵥ v) = uInc
  constructor
  · intro heq
    have hmul := congrArg (fun w ↦ G₂ *ᵥ (P *ᵥ w)) heq
    have hlhs : G₂ *ᵥ (P *ᵥ ((P⁻¹ * G₂⁻¹ * Msys * P) *ᵥ v)) = Msys *ᵥ (P *ᵥ v) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P P⁻¹, Matrix.mul_nonsing_inv _ hPdet, Matrix.one_mul,
        ← Matrix.mul_assoc G₂ G₂⁻¹, Matrix.mul_nonsing_inv _ hGdet, Matrix.one_mul]
    have hrhs : G₂ *ᵥ (P *ᵥ (P⁻¹ *ᵥ (G₂⁻¹ *ᵥ uInc))) = uInc := by
      simp only [Matrix.mulVec_mulVec]
      rw [← Matrix.mul_assoc P P⁻¹, Matrix.mul_nonsing_inv _ hPdet, Matrix.one_mul,
        Matrix.mul_nonsing_inv _ hGdet, Matrix.one_mulVec]
    exact hlhs.symm.trans (hmul.trans hrhs)
  · intro heq
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, heq]

/-- Balanced $\mathcal{O}(1)$ low-frequency scaling of each subdomain slice of the multitrace
auxiliary unknown $\underline{\mathbf{v}}(\omega) = \mathbb{P}(\omega)^{-1}
\underline{\mathbf{u}}(\omega)$ as $\omega \to 0^+$. -/
theorem hasVecScaling_mtMuellerAuxUnknown {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ClosedOrientableSurfaceMesh) {cLoc dLoc : ι → ℝ}
    (hc : ∀ k, 0 < cLoc k) (hd : ∀ k, 0 < dLoc k) (u : ℝ → MTTrialIdx M → ℂ)
    (hSigma : ∀ k,
      (fun ω ↦ ‖WithLp.toLp 2 (muellerStarProjector (M k) *ᵥ mtVecBlock (u ω) k)‖)
        =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω)
    (hSol : ∀ k,
      (fun ω ↦ ‖WithLp.toLp 2 (muellerSolenoidalProjector (M k) *ᵥ mtVecBlock (u ω) k)‖)
        =O[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (1 : ℝ)) :
    ∀ k : ι,
      ((fun ω ↦ ‖WithLp.toLp 2 (muellerStarProjector (M k) *ᵥ
          mtVecBlock ((mtMuellerRescaling M cLoc dLoc ω)⁻¹ *ᵥ u ω) k)‖)
        =O[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (1 : ℝ)) ∧
      ((fun ω ↦ ‖WithLp.toLp 2 (muellerSolenoidalProjector (M k) *ᵥ
          mtVecBlock ((mtMuellerRescaling M cLoc dLoc ω)⁻¹ *ᵥ u ω) k)‖)
        =O[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (1 : ℝ)) := by
  intro k
  have hcne : ∀ l, cLoc l ≠ 0 := fun l ↦ (hc l).ne'
  have hdne : ∀ l, dLoc l ≠ 0 := fun l ↦ (hd l).ne'
  have hsub := hasVecScaling2_muellerAuxUnknown (M k) (hc k) (hd k)
    (fun ω ↦ mtVecBlock (u ω) k) (hSigma k) (hSol k)
  have hev : ∀ᶠ ω : ℝ in nhdsWithin 0 (Set.Ioi 0),
      mtVecBlock ((mtMuellerRescaling M cLoc dLoc ω)⁻¹ *ᵥ u ω) k =
        (muellerRescaling (M k) (cLoc k) (dLoc k) ω)⁻¹ *ᵥ mtVecBlock (u ω) k := by
    filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
    rw [inv_mtMuellerRescaling M hcne hdne hω.ne', mtVecBlock_mtDiag_mulVec]
  exact ⟨hsub.1.congr' (hev.mono fun ω hω ↦ by dsimp only; rw [hω]) Filter.EventuallyEq.rfl,
    hsub.2.congr' (hev.mono fun ω hω ↦ by dsimp only; rw [hω]) Filter.EventuallyEq.rfl⟩

end StabilizedMTMueller

end Papers.arxiv_2608_08314
