module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Shen, Zuodong Wang, "Two nodally
   bound-preserving and mass-conservative discontinuous Galerkin methods for reaction-diffusion
   problems", arXiv:2611.13588 (v1), https://arxiv.org/licenses/by/4.0/,
   https://arxiv.org/abs/2611.13588v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_13588.WellPosedness
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.NumericalAnalysis.FiniteElement.CrouzeixRaviart

/-!
# Primal-Dual Active-Set (PDAS) Solver for Bound-Preserving Mass-Conservative DG

Formalization of Section 2.5 and Algorithm 1 of Jie Shen and Zuodong Wang
(`arXiv:2611.13588v1`) over `BrokenDGSpace hmesh p`:
- Discrete operators (`dgStiffnessMatrix`, `dgMassMatrix`, `lumpedMassVec`) and equivalence
  between `IsDGEnergyCorrectionSol` on `admissibleBoundMassSet` and `IsMatrixQPSol`.
- Algorithm 1 (`PDASState`, `pdasActiveUpdate`, provably terminating `pdasInnerResolve` via
  `exists_pdas_mass_restart_index`, `pdasStep`, `pdasRun`, `pdasReconstructMultiplier`).
- Soundness (`pdas_step_mass_conserving`, `pdas_fixed_point_iff_kkt`, `pdas_dg_converged_spec`)
  and `refTriangle2D` (`p = 1`) non-vacuity witnesses.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function Matrix MeasureTheory Metric Set
open FiniteElement NumericalAnalysis.DiscontinuousGalerkin
open scoped Matrix RealInnerProductSpace

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Symmetry, Mass Linearity, and Discrete Matrix Operators -/

section DiscreteOperators

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}

omit [NeZero d] in
theorem dgVolBilinear_symm (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) (v w : BrokenDGSpace hmesh p) :
    dgVolBilinear data hmesh p v w = dgVolBilinear data hmesh p w v := by
  change (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
      data.μ * ((v.cellPoly T : Euc[d] → ℝ) x * (w.cellPoly T : Euc[d] → ℝ) x) +
        ⟪data.cellK T.1 (v.cellGrad T x), w.cellGrad T x⟫) =
    ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
      data.μ * ((w.cellPoly T : Euc[d] → ℝ) x * (v.cellPoly T : Euc[d] → ℝ) x) +
        ⟪data.cellK T.1 (w.cellGrad T x), v.cellGrad T x⟫
  refine Finset.sum_congr rfl fun T _ ↦ integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [mul_comm ((v.cellPoly T : Euc[d] → ℝ) x), data.kSymm T.1 T.2, real_inner_comm]

theorem dgIntBilinear_symm (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (γ₀ : ℝ) (p : ℕ) (v w : BrokenDGSpace hmesh p) :
    dgIntBilinear data hmesh γ₀ p v w = dgIntBilinear data hmesh γ₀ p w v :=
  Finset.sum_congr rfl fun _ _ ↦ integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)

theorem dgDirBilinear_symm (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) (v w : BrokenDGSpace hmesh p) :
    dgDirBilinear data hmesh hpart γ₀ p v w = dgDirBilinear data hmesh hpart γ₀ p w v :=
  Finset.sum_congr rfl fun _ _ ↦ integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)

omit [NeZero d] in
private lemma integrableOn_cellPoly (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ)
    (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}) :
    IntegrableOn (v.cellPoly T : Euc[d] → ℝ) T.1.closedInterior volume :=
  integrableOn_closedInterior_continuous
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule (v.cellPoly T).2).1.continuous

omit [NeZero d] in
theorem totalMass_zero (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) :
    totalMass hmesh p 0 = 0 := by
  change (∑ T ∈ mesh.attach,
    ∫ x in T.1.closedInterior, ((0 : BrokenDGSpace hmesh p).cellPoly T : Euc[d] → ℝ) x) = 0
  simp

omit [NeZero d] in
theorem totalMass_add (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ)
    (u v : BrokenDGSpace hmesh p) :
    totalMass hmesh p (u + v) = totalMass hmesh p u + totalMass hmesh p v := by
  change (∑ T ∈ mesh.attach,
      ∫ x in T.1.closedInterior, ((u + v).cellPoly T : Euc[d] → ℝ) x) =
    (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, (u.cellPoly T : Euc[d] → ℝ) x) +
    ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, (v.cellPoly T : Euc[d] → ℝ) x
  simp only [BrokenDGSpace.add_cellPoly, Submodule.coe_add, Pi.add_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun T _ ↦
    integral_add (integrableOn_cellPoly hmesh p u T) (integrableOn_cellPoly hmesh p v T)

omit [NeZero d] in
theorem totalMass_smul (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) (r : ℝ)
    (v : BrokenDGSpace hmesh p) : totalMass hmesh p (r • v) = r * totalMass hmesh p v := by
  change (∑ T ∈ mesh.attach,
      ∫ x in T.1.closedInterior, ((r • v).cellPoly T : Euc[d] → ℝ) x) =
    r * ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, (v.cellPoly T : Euc[d] → ℝ) x
  simp only [BrokenDGSpace.smul_cellPoly, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ ↦ integral_const_mul r _

theorem inner_constDG_left (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) (c : ℝ)
    (v : BrokenDGSpace hmesh p) : ⟪constDG hmesh p c, v⟫ = c * totalMass hmesh p v :=
  inner_constDG hmesh p c v

/-- Stiffness matrix `A_{i,j} = a_h(φ_j, φ_i)` of `dgBilinear` in the Lagrange nodal basis. -/
def dgStiffnessMatrix (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) :
    Matrix (BrokenDGSpace.BrokenDGDoF mesh p) (BrokenDGSpace.BrokenDGDoF mesh p) ℝ :=
  Matrix.of fun i j ↦ dgBilinear data hmesh hpart γ₀ p
    (BrokenDGSpace.nodalBasis hmesh p j) (BrokenDGSpace.nodalBasis hmesh p i)

@[simp, grind =]
theorem dgStiffnessMatrix_apply (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) (i j : BrokenDGSpace.BrokenDGDoF mesh p) :
    dgStiffnessMatrix data hmesh hpart γ₀ p i j = dgBilinear data hmesh hpart γ₀ p
      (BrokenDGSpace.nodalBasis hmesh p j) (BrokenDGSpace.nodalBasis hmesh p i) := rfl

theorem dgStiffnessMatrix_isSymm (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) : (dgStiffnessMatrix data hmesh hpart γ₀ p).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, dgStiffnessMatrix_apply]
  exact dgBilinear_symm data hmesh hpart γ₀ p _ _

theorem dgStiffnessMatrix_isHermitian (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) : (dgStiffnessMatrix data hmesh hpart γ₀ p).IsHermitian :=
  (isHermitian_iff_isSymm).mpr (dgStiffnessMatrix_isSymm data hmesh hpart γ₀ p)

theorem dgBilinear_eq_dotProduct_mulVec (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) (v w : BrokenDGSpace hmesh p) :
    dgBilinear data hmesh hpart γ₀ p v w = BrokenDGSpace.dofCoordsEquiv hmesh p w ⬝ᵥ
      (dgStiffnessMatrix data hmesh hpart γ₀ p *ᵥ BrokenDGSpace.dofCoordsEquiv hmesh p v) := by
  have hv := BrokenDGSpace.sum_dofEval_smul_nodalBasis v
  have hw := BrokenDGSpace.sum_dofEval_smul_nodalBasis w
  conv_lhs => rw [← hv, ← hw]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    dotProduct, mulVec, BrokenDGSpace.dofCoordsEquiv_apply, dgStiffnessMatrix_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem dgStiffnessMatrix_posDef_iff (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) :
    (dgStiffnessMatrix data hmesh hpart γ₀ p).PosDef ↔
      ∀ v : BrokenDGSpace hmesh p, v ≠ 0 → 0 < dgBilinear data hmesh hpart γ₀ p v v := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ v hv ↦ ?_,
      fun hpos ↦ ⟨dgStiffnessMatrix_isHermitian data hmesh hpart γ₀ p, fun V hV ↦ ?_⟩⟩
  · rw [dgBilinear_eq_dotProduct_mulVec]
    simpa using hpos (by simpa using (BrokenDGSpace.dofCoordsEquiv hmesh p).map_ne_zero_iff.mpr hv)
  · let v := (BrokenDGSpace.dofCoordsEquiv hmesh p).symm V
    have hVeq : V = BrokenDGSpace.dofCoordsEquiv hmesh p v :=
      ((BrokenDGSpace.dofCoordsEquiv hmesh p).apply_symm_apply V).symm
    simpa [hVeq, ← dgBilinear_eq_dotProduct_mulVec] using
      hpos v ((BrokenDGSpace.dofCoordsEquiv hmesh p).symm.map_ne_zero_iff.mpr hV)

theorem dgStiffnessMatrix_posDef_of_coercive (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : BrokenDGSpace hmesh p,
      c * ‖v‖ ^ 2 ≤ dgBilinear data hmesh hpart γ₀ p v v) :
    (dgStiffnessMatrix data hmesh hpart γ₀ p).PosDef :=
  (dgStiffnessMatrix_posDef_iff data hmesh hpart γ₀ p).mpr fun v hv ↦
    (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hcoerc v)

/-- Coercivity with respect to `dgEnergyNormSq` implies positive definiteness of
`dgStiffnessMatrix`. -/
theorem dgStiffnessMatrix_posDef_of_energy_coercive
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : BrokenDGSpace hmesh p,
      c * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p v) ≤
        dgBilinear data hmesh hpart γ₀ p v v) :
    (dgStiffnessMatrix data hmesh hpart γ₀ p).PosDef := by
  refine dgStiffnessMatrix_posDef_of_coercive data hmesh hpart γ₀ p (mul_pos hc data.hμ)
    fun v ↦ ?_
  calc (c * data.μ) * ‖v‖ ^ 2 = c * (data.μ * ‖v‖ ^ 2) := by ring
    _ ≤ c * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p v) :=
        mul_le_mul_of_nonneg_left (mu_mul_norm_sq_le_dgEnergyNormSq data hmesh hpart v) hc.le
    _ ≤ dgBilinear data hmesh hpart γ₀ p v v := hcoerc v

/-- Mass matrix `M_{i,j} = ⟪φ_j, φ_i⟫_{L^2(Ω)}` of `BrokenDGSpace hmesh p`. -/
def dgMassMatrix (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) :
    Matrix (BrokenDGSpace.BrokenDGDoF mesh p) (BrokenDGSpace.BrokenDGDoF mesh p) ℝ :=
  Matrix.of fun i j ↦ ⟪BrokenDGSpace.nodalBasis hmesh p j, BrokenDGSpace.nodalBasis hmesh p i⟫

@[simp, grind =]
theorem dgMassMatrix_apply (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ)
    (i j : BrokenDGSpace.BrokenDGDoF mesh p) : dgMassMatrix hmesh p i j =
      ⟪BrokenDGSpace.nodalBasis hmesh p j, BrokenDGSpace.nodalBasis hmesh p i⟫ := rfl

theorem dgMassMatrix_isSymm (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) :
    (dgMassMatrix hmesh p).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, dgMassMatrix_apply, real_inner_comm]

theorem dgMassMatrix_isHermitian (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) :
    (dgMassMatrix hmesh p).IsHermitian :=
  (isHermitian_iff_isSymm).mpr (dgMassMatrix_isSymm hmesh p)

theorem inner_eq_dotProduct_mulVec (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ)
    (v w : BrokenDGSpace hmesh p) : ⟪v, w⟫ = BrokenDGSpace.dofCoordsEquiv hmesh p w ⬝ᵥ
      (dgMassMatrix hmesh p *ᵥ BrokenDGSpace.dofCoordsEquiv hmesh p v) := by
  conv_lhs => rw [← BrokenDGSpace.sum_dofEval_smul_nodalBasis v,
    ← BrokenDGSpace.sum_dofEval_smul_nodalBasis w]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    dotProduct, mulVec, BrokenDGSpace.dofCoordsEquiv_apply, dgMassMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The broken $L^2(\Omega)$ mass matrix `dgMassMatrix hmesh p` is strictly positive definite. -/
theorem dgMassMatrix_posDef (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) :
    (dgMassMatrix hmesh p).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨dgMassMatrix_isHermitian hmesh p, fun V hV ↦ ?_⟩
  let v := (BrokenDGSpace.dofCoordsEquiv hmesh p).symm V
  have hVeq : V = BrokenDGSpace.dofCoordsEquiv hmesh p v :=
    ((BrokenDGSpace.dofCoordsEquiv hmesh p).apply_symm_apply V).symm
  simpa [hVeq, ← inner_eq_dotProduct_mulVec, real_inner_self_eq_norm_sq] using
    sq_pos_of_pos (norm_pos_iff.mpr
      ((BrokenDGSpace.dofCoordsEquiv hmesh p).symm.map_ne_zero_iff.mpr hV))

/-- Lumped mass vector `M_L = (∫_Ω φ_i)_{i ∈ DoFSet}` (`m_i = totalMass φ_i`). -/
def lumpedMassVec (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) :
    BrokenDGSpace.BrokenDGDoF mesh p → ℝ :=
  fun i ↦ totalMass hmesh p (BrokenDGSpace.nodalBasis hmesh p i)

omit [NeZero d] in
@[simp, grind =]
theorem lumpedMassVec_apply (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ)
    (i : BrokenDGSpace.BrokenDGDoF mesh p) :
    lumpedMassVec hmesh p i = totalMass hmesh p (BrokenDGSpace.nodalBasis hmesh p i) := rfl

omit [NeZero d] in
theorem lumpedMassVec_dotProduct_eq_totalMass (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ)
    (v : BrokenDGSpace hmesh p) :
    lumpedMassVec hmesh p ⬝ᵥ BrokenDGSpace.dofCoordsEquiv hmesh p v = totalMass hmesh p v := by
  conv_rhs => rw [← BrokenDGSpace.sum_dofEval_smul_nodalBasis v, ← totalMassLM_apply]
  rw [map_sum]; simp only [dotProduct, lumpedMassVec_apply, BrokenDGSpace.dofCoordsEquiv_apply,
    map_smul, totalMassLM_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

theorem sum_lumpedMassVec_eq_volume_real (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) :
    ∑ i : BrokenDGSpace.BrokenDGDoF mesh p, lumpedMassVec hmesh p i = volume.real Ω := by
  have h1 : (fun _ : BrokenDGSpace.BrokenDGDoF mesh p ↦ (1 : ℝ)) =
      BrokenDGSpace.dofCoordsEquiv hmesh p (constDG hmesh p 1) := by ext i; simp
  rw [show ∑ i : BrokenDGSpace.BrokenDGDoF mesh p, lumpedMassVec hmesh p i =
      lumpedMassVec hmesh p ⬝ᵥ BrokenDGSpace.dofCoordsEquiv hmesh p (constDG hmesh p 1) by
    rw [← h1]; simp [dotProduct], lumpedMassVec_dotProduct_eq_totalMass, totalMass_constDG,
    one_mul]

theorem sum_lumpedMassVec_pos (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) :
    0 < ∑ i : BrokenDGSpace.BrokenDGDoF mesh p, lumpedMassVec hmesh p i := by
  rw [sum_lumpedMassVec_eq_volume_real]; exact volume_real_domain_pos hmesh

end DiscreteOperators

/-! ### 2. Matrix Quadratic Program and KKT Conditions -/

section MatrixQP

variable {ι : Type*} [Fintype ι]

/-- Matrix quadratic program `(1/2) (U - Ū)ᵀ A (U - Ū)` over box `[a, b]` and
mass `mᵀ U = M₀`. -/
def IsMatrixQPSol (A : Matrix ι ι ℝ) (Ubar m : ι → ℝ) (M₀ a b : ℝ) (U : ι → ℝ) :
    Prop :=
  (∀ i, U i ∈ Set.Icc a b) ∧ m ⬝ᵥ U = M₀ ∧
    ∀ V : ι → ℝ, (∀ i, V i ∈ Set.Icc a b) → m ⬝ᵥ V = M₀ →
      (1 / 2 : ℝ) * ((U - Ubar) ⬝ᵥ (A *ᵥ (U - Ubar))) ≤
        (1 / 2 : ℝ) * ((V - Ubar) ⬝ᵥ (A *ᵥ (V - Ubar)))

/-- KKT conditions for `IsMatrixQPSol` with mass multiplier `ell` and gradient
`Y = A (U - Ū) + ell * m`. -/
def IsMatrixQPKKT (A : Matrix ι ι ℝ) (Ubar m : ι → ℝ) (M₀ a b : ℝ) (U : ι → ℝ)
    (ell : ℝ) : Prop :=
  (∀ i, U i ∈ Set.Icc a b) ∧ m ⬝ᵥ U = M₀ ∧ let Y := A *ᵥ (U - Ubar) + ell • m
    ∀ i, (U i = a → 0 ≤ Y i) ∧ (U i = b → Y i ≤ 0) ∧ (a < U i → U i < b → Y i = 0)

theorem isMatrixQPSol_of_kkt {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {Ubar m : ι → ℝ}
    {M₀ a b : ℝ} {U : ι → ℝ} {ell : ℝ} (hkkt : IsMatrixQPKKT A Ubar m M₀ a b U ell) :
    IsMatrixQPSol A Ubar m M₀ a b U := by
  rcases hkkt with ⟨hUbox, hUmass, hY⟩
  refine ⟨hUbox, hUmass, fun V hVbox hVmass ↦ ?_⟩
  let Y := A *ᵥ (U - Ubar) + ell • m
  have hsymm : ∀ x y : ι → ℝ, x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := fun x y ↦ by
    rw [dotProduct_mulVec, ← dotProduct_comm, ← mulVec_transpose,
      (isHermitian_iff_isSymm).mp hA.isHermitian]
  have hlin : (V - U) ⬝ᵥ (A *ᵥ (U - Ubar)) = (V - U) ⬝ᵥ Y := by
    have hm : (V - U) ⬝ᵥ (ell • m) = 0 := by
      rw [sub_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        dotProduct_comm V m, dotProduct_comm U m, hVmass, hUmass, sub_self]
    simp only [Y, dotProduct_add, hm, add_zero]
  have hnonneg : 0 ≤ (V - U) ⬝ᵥ Y := by
    rw [dotProduct]; refine Finset.sum_nonneg fun i _ ↦ ?_; simp only [Pi.sub_apply]
    rcases (hUbox i).1.eq_or_lt with hUa | hUa
    · exact mul_nonneg (by linarith [(hVbox i).1]) ((hY i).1 hUa.symm)
    · rcases (hUbox i).2.eq_or_lt with hUb | hUb
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [(hVbox i).2]) ((hY i).2.1 hUb)
      · have hYi : Y i = 0 := (hY i).2.2 hUa hUb; rw [hYi, mul_zero]
  have hexp : (V - Ubar) ⬝ᵥ (A *ᵥ (V - Ubar)) = (U - Ubar) ⬝ᵥ (A *ᵥ (U - Ubar)) +
      2 * ((V - U) ⬝ᵥ (A *ᵥ (U - Ubar))) + (V - U) ⬝ᵥ (A *ᵥ (V - U)) := by
    rw [show V - Ubar = (U - Ubar) + (V - U) by ext i; simp, mulVec_add, add_dotProduct,
      dotProduct_add, dotProduct_add, hsymm (U - Ubar) (V - U)]; ring
  have hquad : 0 ≤ (V - U) ⬝ᵥ (A *ᵥ (V - U)) := by
    simpa using hA.dotProduct_mulVec_nonneg (V - U)
  linarith [hlin ▸ hnonneg]

theorem isMatrixQPSol_unique_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ubar m : ι → ℝ}
    {M₀ a b : ℝ} {U V : ι → ℝ} (hU : IsMatrixQPSol A Ubar m M₀ a b U)
    (hV : IsMatrixQPSol A Ubar m M₀ a b V) : U = V := by
  by_contra hne
  have hpos : 0 < (U - V) ⬝ᵥ (A *ᵥ (U - V)) := by
    simpa using hA.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  have hsymm : ∀ x y : ι → ℝ, x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := fun x y ↦ by
    rw [dotProduct_mulVec, ← dotProduct_comm, ← mulVec_transpose,
      (isHermitian_iff_isSymm).mp hA.isHermitian]
  let W : ι → ℝ := (1 / 2 : ℝ) • U + (1 / 2 : ℝ) • V
  have hWbox : ∀ i, W i ∈ Set.Icc a b := fun i ↦
    ⟨by dsimp [W]; linarith [(hU.1 i).1, (hV.1 i).1],
     by dsimp [W]; linarith [(hU.1 i).2, (hV.1 i).2]⟩
  have hWmass : m ⬝ᵥ W = M₀ := by
    simp only [W, dotProduct_add, dotProduct_smul, smul_eq_mul, hU.2.1, hV.2.1]; ring
  have hleU := hU.2.2 W hWbox hWmass; have hleV := hV.2.2 W hWbox hWmass
  let X := U - Ubar; let Y := V - Ubar
  have hid : (1 / 2 : ℝ) * (X ⬝ᵥ (A *ᵥ X)) + (1 / 2 : ℝ) * (Y ⬝ᵥ (A *ᵥ Y)) -
      ((W - Ubar) ⬝ᵥ (A *ᵥ (W - Ubar))) =
      (1 / 4 : ℝ) * ((U - V) ⬝ᵥ (A *ᵥ (U - V))) := by
    rw [show W - Ubar = (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y by ext i; simp [W, X, Y]; ring,
      ← show X - Y = U - V by ext i; simp [X, Y]]
    simp only [mulVec_add, mulVec_sub, mulVec_smul, add_dotProduct, sub_dotProduct,
      dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hsymm Y X]
    ring
  linarith

section DGEquiv

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}

/-- `IsDGEnergyCorrectionSol` on `admissibleBoundMassSet` is equivalent to `IsMatrixQPSol`. -/
theorem isDGEnergyCorrectionSol_iff_isMatrixQPSol
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (γ₀ : ℝ) (p : ℕ)
    (a b m₀ : ℝ) (ubar u_h : BrokenDGSpace hmesh p) :
    IsDGEnergyCorrectionSol data hmesh hpart γ₀ p
        (admissibleBoundMassSet hmesh p a b m₀) ubar u_h ↔
      IsMatrixQPSol (dgStiffnessMatrix data hmesh hpart γ₀ p)
        (BrokenDGSpace.dofCoordsEquiv hmesh p ubar) (lumpedMassVec hmesh p) m₀ a b
        (BrokenDGSpace.dofCoordsEquiv hmesh p u_h) := by
  have hmem : ∀ v : BrokenDGSpace hmesh p,
      v ∈ admissibleBoundMassSet hmesh p a b m₀ ↔
        (∀ i, BrokenDGSpace.dofCoordsEquiv hmesh p v i ∈ Set.Icc a b) ∧
          lumpedMassVec hmesh p ⬝ᵥ BrokenDGSpace.dofCoordsEquiv hmesh p v = m₀ := fun v ↦ by
    change (∀ i, BrokenDGSpace.dofEval v i ∈ Set.Icc a b) ∧ totalMass hmesh p v = m₀ ↔ _
    simp only [BrokenDGSpace.dofCoordsEquiv_apply, lumpedMassVec_dotProduct_eq_totalMass]
  have hquad : ∀ v : BrokenDGSpace hmesh p,
      dgBilinear data hmesh hpart γ₀ p (v - ubar) (v - ubar) =
        (BrokenDGSpace.dofCoordsEquiv hmesh p v - BrokenDGSpace.dofCoordsEquiv hmesh p ubar) ⬝ᵥ
          (dgStiffnessMatrix data hmesh hpart γ₀ p *ᵥ (BrokenDGSpace.dofCoordsEquiv hmesh p v -
            BrokenDGSpace.dofCoordsEquiv hmesh p ubar)) := fun v ↦ by
    rw [dgBilinear_eq_dotProduct_mulVec, map_sub]
  constructor
  · rintro ⟨hu, hmin⟩; obtain ⟨hubox, humass⟩ := (hmem u_h).mp hu
    refine ⟨hubox, humass, fun V hVbox hVmass ↦ ?_⟩
    let v := (BrokenDGSpace.dofCoordsEquiv hmesh p).symm V
    have hVeq : BrokenDGSpace.dofCoordsEquiv hmesh p v = V :=
      (BrokenDGSpace.dofCoordsEquiv hmesh p).apply_symm_apply V
    have hle := hmin v ((hmem v).mpr ⟨hVeq ▸ hVbox, hVeq ▸ hVmass⟩)
    rw [hquad u_h, hquad v, hVeq] at hle; linarith
  · rintro ⟨hubox, humass, hmin⟩
    refine ⟨(hmem u_h).mpr ⟨hubox, humass⟩, fun v hv ↦ ?_⟩
    obtain ⟨hvbox, hvmass⟩ := (hmem v).mp hv
    have hle := hmin (BrokenDGSpace.dofCoordsEquiv hmesh p v) hvbox hvmass
    rw [hquad u_h, hquad v]; linarith

end DGEquiv

end MatrixQP

/-! ### 3. PDAS State, Inner Mass-Feasibility Restart, and Single Step -/

section PDASAlgorithm

/-- State of the primal-dual active-set (PDAS) iteration on finite DoF index type `ι`. -/
@[ext] structure PDASState (ι : Type*) where
  /-- Current primal DoF vector `U^k`. -/
  U : ι → ℝ
  /-- Current scalar Lagrange multiplier `ℓ^k` for the mass constraint. -/
  ell : ℝ
  /-- Current lower active set `A_a^k`. -/
  Aa : Finset ι
  /-- Current upper active set `A_b^k`. -/
  Ab : Finset ι

namespace PDASState
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Inactive (free) DoF set `F^k = univ \ (A_a^k ∪ A_b^k)`. -/
def freeSet (s : PDASState ι) : Finset ι := Finset.univ \ (s.Aa ∪ s.Ab)
end PDASState

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Initial PDAS state: `U⁰ = Ū`, `ℓ⁰ = 0`, `A_a⁰ = {i | Ū_i ≤ a}`,
`A_b⁰ = {i | Ū_i ≥ b}`. -/
def pdasInit (Ubar : ι → ℝ) (a b : ℝ) : PDASState ι where
  U := Ubar; ell := 0
  Aa := Finset.univ.filter fun i ↦ Ubar i ≤ a; Ab := Finset.univ.filter fun i ↦ Ubar i ≥ b

omit [DecidableEq ι] in
theorem pdasInit_disjoint {Ubar : ι → ℝ} {a b : ℝ} (hab : a < b) :
    Disjoint (pdasInit Ubar a b).Aa (pdasInit Ubar a b).Ab :=
  Finset.disjoint_left.mpr fun i ha hb ↦ by
    simp only [pdasInit, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; linarith

/-- Active-part vector `U_A` equal to `a` on `A_a`, `b` on `A_b`, and `0` on `F`. -/
def pdasActivePart (a b : ℝ) (Aa Ab : Finset ι) (i : ι) : ℝ :=
  if i ∈ Aa then a else if i ∈ Ab then b else 0

/-- Active mass `M_A = ∑_{i ∈ A_a} m_i a + ∑_{i ∈ A_b} m_i b`. -/
def pdasActiveMass (m : ι → ℝ) (a b : ℝ) (Aa Ab : Finset ι) : ℝ :=
  (∑ i ∈ Aa, m i * a) + ∑ i ∈ Ab, m i * b

/-- Mass defect `d_F = M₀ - M_A` to be absorbed by the free DoFs `F`. -/
def pdasMassDefect (m : ι → ℝ) (M₀ a b : ℝ) (Aa Ab : Finset ι) : ℝ :=
  M₀ - pdasActiveMass m a b Aa Ab

theorem pdasActivePart_dotProduct_eq_activeMass (m : ι → ℝ) (a b : ℝ) {Aa Ab : Finset ι}
    (hdisj : Disjoint Aa Ab) : m ⬝ᵥ pdasActivePart a b Aa Ab = pdasActiveMass m a b Aa Ab := by
  have huniv : Finset.univ = (Finset.univ \ (Aa ∪ Ab)) ∪ (Aa ∪ Ab) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]
    tauto
  rw [dotProduct, huniv, Finset.sum_union Finset.sdiff_disjoint, Finset.sum_union hdisj]
  have h1 : ∑ i ∈ Aa, m i * pdasActivePart a b Aa Ab i = ∑ i ∈ Aa, m i * a :=
    Finset.sum_congr rfl fun i hi ↦ by simp [pdasActivePart, hi]
  have h2 : ∑ i ∈ Ab, m i * pdasActivePart a b Aa Ab i = ∑ i ∈ Ab, m i * b :=
    Finset.sum_congr rfl fun i hi ↦ by
      simp [pdasActivePart, hi, Finset.disjoint_right.mp hdisj hi]
  have h3 : ∑ i ∈ Finset.univ \ (Aa ∪ Ab), m i * pdasActivePart a b Aa Ab i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hi
      simp [pdasActivePart, hi.2.1, hi.2.2]
  rw [h3, zero_add, h1, h2, pdasActiveMass]

omit [DecidableEq ι] in
/-- Any `M₀` with `M₀ / ∑ m_i ∈ [a, b]` admits a constant feasible vector in `[a, b]`. -/
theorem exists_feasible_of_mean_mem_Icc {m : ι → ℝ} (hm : 0 < ∑ i, m i) {M₀ a b : ℝ}
    (hmean : M₀ / ∑ i, m i ∈ Set.Icc a b) :
    ∃ V : ι → ℝ, (∀ i, V i ∈ Set.Icc a b) ∧ m ⬝ᵥ V = M₀ :=
  ⟨fun _ ↦ M₀ / ∑ i, m i, fun _ ↦ hmean,
    by simp only [dotProduct, ← Finset.sum_mul, mul_div_cancel₀ _ hm.ne']⟩

private lemma exists_pos_of_sum_pos {α : Type*} {s : Finset α} {f : α → ℝ}
    (h : 0 < ∑ i ∈ s, f i) : ∃ i ∈ s, 0 < f i :=
  Finset.exists_lt_of_sum_lt (by simpa using h)

/-- Whenever `m_F = 0` and `d_F ≠ 0` for a feasible problem, there exists an active index `j`
whose release can absorb the mass defect `d_F`. -/
theorem exists_pdas_mass_restart_index {m : ι → ℝ} {M₀ a b : ℝ} {Aa Ab : Finset ι}
    (hdisj : Disjoint Aa Ab) (hmF : ∀ i ∈ Finset.univ \ (Aa ∪ Ab), m i = 0)
    (hdF : pdasMassDefect m M₀ a b Aa Ab ≠ 0)
    (hfeas : ∃ V : ι → ℝ, (∀ i, V i ∈ Set.Icc a b) ∧ m ⬝ᵥ V = M₀) :
    ∃ j, (j ∈ Aa ∧ 0 < pdasMassDefect m M₀ a b Aa Ab * m j) ∨
      (j ∈ Ab ∧ pdasMassDefect m M₀ a b Aa Ab * m j < 0) := by
  obtain ⟨V, hVbox, hVmass⟩ := hfeas; set dF := pdasMassDefect m M₀ a b Aa Ab
  have huniv : Finset.univ = (Finset.univ \ (Aa ∪ Ab)) ∪ (Aa ∪ Ab) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]
    tauto
  have hM₀ : M₀ = (∑ i ∈ Aa, m i * V i) + ∑ i ∈ Ab, m i * V i := by
    rw [← hVmass, dotProduct, huniv, Finset.sum_union Finset.sdiff_disjoint,
      Finset.sum_union hdisj, Finset.sum_eq_zero (fun i hi ↦ by rw [hmF i hi, zero_mul]),
      zero_add]
  have hdF_eq : dF = (∑ i ∈ Aa, m i * (V i - a)) + ∑ i ∈ Ab, m i * (V i - b) := by
    dsimp [dF, pdasMassDefect, pdasActiveMass]; rw [hM₀]
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  have hsq : 0 < ∑ i ∈ Aa, dF * m i * (V i - a) + ∑ i ∈ Ab, dF * m i * (V i - b) := by
    calc 0 < dF * dF := mul_self_pos.mpr hdF
      _ = dF * ((∑ i ∈ Aa, m i * (V i - a)) + ∑ i ∈ Ab, m i * (V i - b)) := by
          rw [← hdF_eq]
      _ = ∑ i ∈ Aa, dF * m i * (V i - a) + ∑ i ∈ Ab, dF * m i * (V i - b) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
  by_cases ha : 0 < ∑ i ∈ Aa, dF * m i * (V i - a)
  · obtain ⟨j, hj, hjpos⟩ := exists_pos_of_sum_pos ha
    exact ⟨j, Or.inl ⟨hj, (mul_pos_iff_of_pos_right (lt_of_le_of_ne (sub_nonneg.mpr (hVbox j).1)
      fun h0 ↦ by simp [← h0] at hjpos)).mp hjpos⟩⟩
  · obtain ⟨j, hj, hjpos⟩ := exists_pos_of_sum_pos
      (show 0 < ∑ i ∈ Ab, dF * m i * (V i - b) by linarith)
    have hsub_neg : V j - b < 0 := lt_of_le_of_ne (sub_nonpos.mpr (hVbox j).2)
      fun h0 ↦ by simp [h0] at hjpos
    refine ⟨j, Or.inr ⟨hj, ?_⟩⟩
    by_contra hge; push Not at hge; linarith [mul_nonpos_of_nonneg_of_nonpos hge hsub_neg.le]

/-- Eligible active indices for restarting the inner mass-feasibility loop. -/
def pdasRestartCandidates (m : ι → ℝ) (M₀ a b : ℝ) (Aa Ab : Finset ι) : Finset ι :=
  let dF := pdasMassDefect m M₀ a b Aa Ab
  (Aa.filter fun j ↦ 0 < dF * m j) ∪ (Ab.filter fun j ↦ dF * m j < 0)

omit [Fintype ι] in
theorem pdasRestartCandidates_subset {m : ι → ℝ} {M₀ a b : ℝ} {Aa Ab : Finset ι} :
    pdasRestartCandidates m M₀ a b Aa Ab ⊆ Aa ∪ Ab :=
  Finset.union_subset ((Finset.filter_subset _ _).trans Finset.subset_union_left)
    ((Finset.filter_subset _ _).trans Finset.subset_union_right)

theorem pdasRestartCandidates_nonempty {m : ι → ℝ} {M₀ a b : ℝ} {Aa Ab : Finset ι}
    (hdisj : Disjoint Aa Ab) (hmF : ∀ i ∈ Finset.univ \ (Aa ∪ Ab), m i = 0)
    (hdF : pdasMassDefect m M₀ a b Aa Ab ≠ 0)
    (hfeas : ∃ V : ι → ℝ, (∀ i, V i ∈ Set.Icc a b) ∧ m ⬝ᵥ V = M₀) :
    (pdasRestartCandidates m M₀ a b Aa Ab).Nonempty := by
  obtain ⟨j, ⟨hj, hpos⟩ | ⟨hj, hneg⟩⟩ :=
    exists_pdas_mass_restart_index hdisj hmF hdF hfeas
  · exact ⟨j, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, hpos⟩)⟩
  · exact ⟨j, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, hneg⟩)⟩

omit [Fintype ι] in
private lemma card_erase_add_lt {Aa Ab : Finset ι} {j : ι} (hj : j ∈ Aa ∪ Ab) :
    (Aa.erase j).card + (Ab.erase j).card < Aa.card + Ab.card := by
  rcases Finset.mem_union.mp hj with hjA | hjB
  · exact Nat.add_lt_add_of_lt_of_le (Finset.card_erase_lt_of_mem hjA) Finset.card_erase_le
  · exact Nat.add_lt_add_of_le_of_lt Finset.card_erase_le (Finset.card_erase_lt_of_mem hjB)

/-- Inner mass-feasibility restart loop (`m_F = 0` and `d_F ≠ 0` releases eligible active DoFs
until either `m_F ≠ 0` or `d_F = 0`). Guaranteed terminating by `Aa.card + Ab.card`. -/
def pdasInnerResolve (m : ι → ℝ) (M₀ a b : ℝ) (Aa Ab : Finset ι) :
    Finset ι × Finset ι :=
  let F := Finset.univ \ (Aa ∪ Ab); let dF := pdasMassDefect m M₀ a b Aa Ab
  if _ : (∀ i ∈ F, m i = 0) ∧ dF ≠ 0 then
    let cands := pdasRestartCandidates m M₀ a b Aa Ab
    if hc : cands.Nonempty then
      pdasInnerResolve m M₀ a b (Aa.erase (Classical.choose hc)) (Ab.erase (Classical.choose hc))
    else (Aa, Ab)
  else (Aa, Ab)
termination_by Aa.card + Ab.card
decreasing_by exact card_erase_add_lt (pdasRestartCandidates_subset (Classical.choose_spec hc))

theorem pdasInnerResolve_subset (m : ι → ℝ) (M₀ a b : ℝ) (Aa Ab : Finset ι) :
    (pdasInnerResolve m M₀ a b Aa Ab).1 ⊆ Aa ∧
      (pdasInnerResolve m M₀ a b Aa Ab).2 ⊆ Ab := by
  induction hlen : Aa.card + Ab.card using Nat.strong_induction_on generalizing Aa Ab with
  | ind k ih =>
    rw [pdasInnerResolve]; dsimp only; split_ifs with h0 hc
    · set j := Classical.choose hc
      have hsub := ih _ (hlen ▸ card_erase_add_lt
        (pdasRestartCandidates_subset (Classical.choose_spec hc))) (Aa.erase j) (Ab.erase j) rfl
      exact ⟨hsub.1.trans (Finset.erase_subset j Aa), hsub.2.trans (Finset.erase_subset j Ab)⟩
    · exact ⟨Subset.rfl, Subset.rfl⟩
    · exact ⟨Subset.rfl, Subset.rfl⟩

theorem pdasInnerResolve_disjoint {m : ι → ℝ} {M₀ a b : ℝ} {Aa Ab : Finset ι}
    (hdisj : Disjoint Aa Ab) :
    Disjoint (pdasInnerResolve m M₀ a b Aa Ab).1 (pdasInnerResolve m M₀ a b Aa Ab).2 :=
  hdisj.mono (pdasInnerResolve_subset m M₀ a b Aa Ab).1
    (pdasInnerResolve_subset m M₀ a b Aa Ab).2

theorem pdasInnerResolve_eq_self {m : ι → ℝ} {M₀ a b : ℝ} {Aa Ab : Finset ι}
    (hok : (∃ i ∈ Finset.univ \ (Aa ∪ Ab), m i ≠ 0) ∨
      pdasMassDefect m M₀ a b Aa Ab = 0) :
    pdasInnerResolve m M₀ a b Aa Ab = (Aa, Ab) := by
  rw [pdasInnerResolve]; dsimp only
  have hneg : ¬ ((∀ i ∈ Finset.univ \ (Aa ∪ Ab), m i = 0) ∧
      pdasMassDefect m M₀ a b Aa Ab ≠ 0) := fun ⟨hm, hd⟩ ↦ by
    rcases hok with ⟨i, hi, hne⟩ | h0 <;> [exact hne (hm i hi); exact hd h0]
  exact dite_eq_right_iff.mpr fun h ↦ absurd h hneg

theorem pdasInnerResolve_spec {m : ι → ℝ} {M₀ a b : ℝ} {Aa Ab : Finset ι}
    (hdisj : Disjoint Aa Ab)
    (hfeas : ∃ V : ι → ℝ, (∀ i, V i ∈ Set.Icc a b) ∧ m ⬝ᵥ V = M₀) :
    let res := pdasInnerResolve m M₀ a b Aa Ab
    (∃ i ∈ Finset.univ \ (res.1 ∪ res.2), m i ≠ 0) ∨
      pdasMassDefect m M₀ a b res.1 res.2 = 0 := by
  induction hlen : Aa.card + Ab.card using Nat.strong_induction_on generalizing Aa Ab with
  | ind k ih =>
    rw [pdasInnerResolve]; dsimp only; split_ifs with h0 hc
    · exact ih _ (hlen ▸ card_erase_add_lt
        (pdasRestartCandidates_subset (Classical.choose_spec hc)))
        (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) rfl
    · exact absurd (pdasRestartCandidates_nonempty hdisj h0.1 h0.2 hfeas) hc
    · push Not at h0; by_cases hm : ∀ i ∈ Finset.univ \ (Aa ∪ Ab), m i = 0
      · exact Or.inr (h0 hm)
      · push Not at hm; exact Or.inl hm

/-- KKT gradient vector `Y = A (U - Ū) + ℓ m`. -/
def pdasKKTGrad (A : Matrix ι ι ℝ) (Ubar m U : ι → ℝ) (ell : ℝ) : ι → ℝ :=
  A *ᵥ (U - Ubar) + ell • m

omit [DecidableEq ι] in
@[simp, grind =]
theorem pdasKKTGrad_apply (A : Matrix ι ι ℝ) (Ubar m U : ι → ℝ) (ell : ℝ) (i : ι) :
    pdasKKTGrad A Ubar m U ell i = (A *ᵥ (U - Ubar)) i + ell * m i := rfl

/-- Primal-dual active-set update `(A_a^{k+1}, A_b^{k+1})` from `(U^{k+1}, ℓ^{k+1})`. -/
def pdasActiveUpdate (A : Matrix ι ι ℝ) (Ubar m : ι → ℝ) (a b : ℝ) (U : ι → ℝ)
    (ell : ℝ) : Finset ι × Finset ι :=
  let Y := pdasKKTGrad A Ubar m U ell
  (Finset.univ.filter fun i ↦ U i - (|A i i|)⁻¹ * Y i ≤ a,
   Finset.univ.filter fun i ↦ U i - (|A i i|)⁻¹ * Y i ≥ b)

omit [DecidableEq ι] in
theorem pdasActiveUpdate_disjoint (A : Matrix ι ι ℝ) (Ubar m : ι → ℝ) {a b : ℝ}
    (hab : a < b) (U : ι → ℝ) (ell : ℝ) :
    Disjoint (pdasActiveUpdate A Ubar m a b U ell).1
      (pdasActiveUpdate A Ubar m a b U ell).2 :=
  Finset.disjoint_left.mpr fun i ha hb ↦ by
    simp only [pdasActiveUpdate, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; linarith

/-- Solve the post-restart linear subproblem on `F'` to produce `(U^{k+1}, ℓ^{k+1})`. -/
def pdasSolveSubproblem (A : Matrix ι ι ℝ) (Ubar m : ι → ℝ) (M₀ a b ell : ℝ)
    (Aa' Ab' : Finset ι) : (ι → ℝ) × ℝ :=
  let F' := Finset.univ \ (Aa' ∪ Ab'); let U_A := pdasActivePart a b Aa' Ab'
  let dF := pdasMassDefect m M₀ a b Aa' Ab'
  let A_FF : Matrix {i // i ∈ F'} {i // i ∈ F'} ℝ := A.submatrix Subtype.val Subtype.val
  let rhs : {i // i ∈ F'} → ℝ := fun j ↦ (A *ᵥ Ubar) j.1 - (A *ᵥ U_A) j.1
  if _ : ∀ i ∈ F', m i = 0 then
    (if _ : F'.Nonempty then
        let U_F := A_FF⁻¹ *ᵥ rhs; fun i ↦ if hi : i ∈ F' then U_F ⟨i, hi⟩ else U_A i
      else U_A, ell)
  else
    let m_F : {i // i ∈ F'} → ℝ := fun j ↦ m j.1
    let Z_F := A_FF⁻¹ *ᵥ rhs; let W_F := A_FF⁻¹ *ᵥ m_F
    let ell' := (m_F ⬝ᵥ Z_F - dF) / (m_F ⬝ᵥ W_F)
    (fun i ↦ if hi : i ∈ F' then Z_F ⟨i, hi⟩ - ell' * W_F ⟨i, hi⟩ else U_A i, ell')

/-- Single PDAS iteration step (`\For{k = 0, ..., k_max}` body of Algorithm 1). -/
def pdasStep (A : Matrix ι ι ℝ) (Ubar m : ι → ℝ) (M₀ a b : ℝ) (s : PDASState ι) :
    PDASState ι :=
  let res := pdasInnerResolve m M₀ a b s.Aa s.Ab
  let sol := pdasSolveSubproblem A Ubar m M₀ a b s.ell res.1 res.2
  let act := pdasActiveUpdate A Ubar m a b sol.1 sol.2
  ⟨sol.1, sol.2, act.1, act.2⟩

/-- Post-restart active sets resolved during `pdasStep`. -/
def pdasResolvedActiveSets (m : ι → ℝ) (M₀ a b : ℝ) (s : PDASState ι) :
    Finset ι × Finset ι := pdasInnerResolve m M₀ a b s.Aa s.Ab

/-- Bounded PDAS loop running up to `k + 1` iterations, breaking early on convergence. -/
def pdasRunLoop (A : Matrix ι ι ℝ) (Ubar m : ι → ℝ) (M₀ a b : ℝ) :
    ℕ → PDASState ι → PDASState ι × Bool
  | 0, s =>
    let res := pdasResolvedActiveSets m M₀ a b s; let sNext := pdasStep A Ubar m M₀ a b s
    (sNext, decide ((sNext.Aa, sNext.Ab) = res))
  | k + 1, s =>
    let res := pdasResolvedActiveSets m M₀ a b s; let sNext := pdasStep A Ubar m M₀ a b s
    if (sNext.Aa, sNext.Ab) = res then (sNext, true) else pdasRunLoop A Ubar m M₀ a b k sNext

/-- Full Algorithm 1: iterate PDAS from `pdasInit` up to `kMax`. -/
def pdasRun (A : Matrix ι ι ℝ) (Ubar m : ι → ℝ) (M₀ a b : ℝ) (kMax : ℕ) :
    PDASState ι × Bool := pdasRunLoop A Ubar m M₀ a b kMax (pdasInit Ubar a b)

end PDASAlgorithm

/-! ### 4. Mass Conservation, KKT Equivalence, and DG Solution Theorems -/

section PDASSoundness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private lemma mulVec_submatrix_inv_cancel {A : Matrix ι ι ℝ} (hA : A.PosDef) (F : Finset ι)
    (y : {i // i ∈ F} → ℝ) :
    (A.submatrix (Subtype.val : {i // i ∈ F} → ι) Subtype.val) *ᵥ
      ((A.submatrix (Subtype.val : {i // i ∈ F} → ι) Subtype.val)⁻¹ *ᵥ y) = y := by
  have hAFF := hA.submatrix (@Subtype.coe_injective ι (· ∈ F))
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAFF.det_pos.ne'.isUnit, Matrix.one_mulVec]

omit [Fintype ι] in
private lemma mF_dot_WF_pos {A : Matrix ι ι ℝ} (hA : A.PosDef) (F : Finset ι) {m : ι → ℝ}
    (hm : ¬ ∀ i ∈ F, m i = 0) :
    0 < (fun j : {i // i ∈ F} ↦ m j.1) ⬝ᵥ
      ((A.submatrix (Subtype.val : {i // i ∈ F} → ι) Subtype.val)⁻¹ *ᵥ
        fun j : {i // i ∈ F} ↦ m j.1) := by
  have hAFF := hA.submatrix (@Subtype.coe_injective ι (· ∈ F))
  simpa using hAFF.inv.dotProduct_mulVec_pos fun h0 ↦ hm fun i hi ↦ congrFun h0 ⟨i, hi⟩

private lemma mulVec_patch_free_eq {A : Matrix ι ι ℝ} {F C : Finset ι}
    (huniv : Finset.univ = F ∪ C) (hdisj : Disjoint F C) {U_A U : ι → ℝ}
    {U_F : {i // i ∈ F} → ℝ} (hUA : ∀ j ∈ Cᶜ, U_A j = 0)
    (hU_F : ∀ j : {i // i ∈ F}, U j.1 = U_F j) (hU_C : ∀ j ∈ C, U j = U_A j)
    (i : {x // x ∈ F}) :
    (A *ᵥ U) i.1 = ((A.submatrix (Subtype.val : {i // i ∈ F} → ι) Subtype.val) *ᵥ U_F) i +
      (A *ᵥ U_A) i.1 := by
  have hFsum : ∑ j ∈ F, A i.1 j * U j =
      ((A.submatrix (Subtype.val : {i // i ∈ F} → ι) Subtype.val) *ᵥ U_F) i := by
    rw [mulVec, dotProduct, ← Finset.sum_coe_sort F]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hU_F j]; rfl
  have hCsum : ∑ j ∈ C, A i.1 j * U j = (A *ᵥ U_A) i.1 := by
    conv_rhs => rw [mulVec, dotProduct, huniv, Finset.sum_union hdisj]
    have hF0 : ∑ j ∈ F, A i.1 j * U_A j = 0 := Finset.sum_eq_zero fun j hj ↦ by
      rw [hUA j (Finset.mem_compl.mpr (Finset.disjoint_left.mp hdisj hj)), mul_zero]
    rw [hF0, zero_add]; exact Finset.sum_congr rfl fun j hj ↦ by rw [hU_C j hj]
  conv_lhs => rw [mulVec, dotProduct, huniv, Finset.sum_union hdisj]; rw [hFsum, hCsum]

private lemma pdasActivePart_eq_zero_on_free (a b : ℝ) (Aa Ab : Finset ι) {j : ι}
    (hj : j ∈ Finset.univ \ (Aa ∪ Ab)) : pdasActivePart a b Aa Ab j = 0 := by
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or] at hj
  simp [pdasActivePart, hj.1, hj.2]

omit [Fintype ι] in
private lemma pdasActivePart_eq_left {a b : ℝ} {Aa Ab : Finset ι} {i : ι} (hi : i ∈ Aa) :
    pdasActivePart a b Aa Ab i = a := by simp [pdasActivePart, hi]

omit [Fintype ι] in
private lemma pdasActivePart_eq_right {a b : ℝ} {Aa Ab : Finset ι} (hdisj : Disjoint Aa Ab)
    {i : ι} (hi : i ∈ Ab) : pdasActivePart a b Aa Ab i = b := by
  simp [pdasActivePart, hi, Finset.disjoint_right.mp hdisj hi]

private lemma pdasSolveSubproblem_free_kkt_zero {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (Ubar m : ι → ℝ) (M₀ a b ell : ℝ) {Aa' Ab' : Finset ι} :
    let sol := pdasSolveSubproblem A Ubar m M₀ a b ell Aa' Ab'
    ∀ i ∈ Finset.univ \ (Aa' ∪ Ab'), pdasKKTGrad A Ubar m sol.1 sol.2 i = 0 := by
  intro sol i hi
  set F' := Finset.univ \ (Aa' ∪ Ab'); set U_A := pdasActivePart a b Aa' Ab'
  set A_FF : Matrix {x // x ∈ F'} {x // x ∈ F'} ℝ := A.submatrix Subtype.val Subtype.val
  set rhs : {x // x ∈ F'} → ℝ := fun j ↦ (A *ᵥ Ubar) j.1 - (A *ᵥ U_A) j.1
  have huniv : Finset.univ = F' ∪ (Aa' ∪ Ab') := by
    ext x; simp only [F', Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]
    tauto
  have hUA : ∀ j ∈ (Aa' ∪ Ab')ᶜ, U_A j = 0 := fun j hj ↦
    pdasActivePart_eq_zero_on_free a b Aa' Ab' (by simpa [F'] using hj)
  dsimp only [sol, pdasSolveSubproblem]; split_ifs with hm hF
  · set U_F := A_FF⁻¹ *ᵥ rhs
    set U := fun x ↦ if hx : x ∈ F' then U_F ⟨x, hx⟩ else U_A x
    have hmul := mulVec_patch_free_eq (A := A) (U := U) (U_F := U_F) huniv Finset.sdiff_disjoint
      hUA (fun j ↦ by dsimp only [U]; simp only [j.2, ↓reduceDIte]) (fun j hj ↦ by
        dsimp only [U]; exact dite_eq_right_iff.mpr fun h ↦ absurd hj (Finset.mem_sdiff.mp h).2)
      ⟨i, hi⟩
    have hAu : (A *ᵥ U) i = (A *ᵥ Ubar) i := by
      rw [hmul, mulVec_submatrix_inv_cancel hA F' rhs]; dsimp [rhs]; ring
    simp only [pdasKKTGrad_apply, mulVec_sub, Pi.sub_apply, hAu, sub_self, hm i hi, mul_zero,
      add_zero]
  · exact absurd ⟨i, hi⟩ hF
  · set m_F : {x // x ∈ F'} → ℝ := fun j ↦ m j.1
    set Z_F := A_FF⁻¹ *ᵥ rhs; set W_F := A_FF⁻¹ *ᵥ m_F
    set ell' := (m_F ⬝ᵥ Z_F - pdasMassDefect m M₀ a b Aa' Ab') / (m_F ⬝ᵥ W_F)
    set U_F : {x // x ∈ F'} → ℝ := fun j ↦ Z_F j - ell' * W_F j
    set U := fun x ↦ if hx : x ∈ F' then Z_F ⟨x, hx⟩ - ell' * W_F ⟨x, hx⟩ else U_A x
    have hmul := mulVec_patch_free_eq (A := A) (U := U) (U_F := U_F) huniv Finset.sdiff_disjoint
      hUA (fun j ↦ by dsimp only [U, U_F]; simp only [j.2, ↓reduceDIte]) (fun j hj ↦ by
        dsimp only [U]; exact dite_eq_right_iff.mpr fun h ↦ absurd hj (Finset.mem_sdiff.mp h).2)
      ⟨i, hi⟩
    have hAFF_U : (A_FF *ᵥ U_F) ⟨i, hi⟩ = rhs ⟨i, hi⟩ - ell' * m i := by
      rw [show U_F = Z_F - ell' • W_F by ext j; simp [U_F, smul_eq_mul], mulVec_sub, mulVec_smul,
        mulVec_submatrix_inv_cancel hA F' rhs, mulVec_submatrix_inv_cancel hA F' m_F]
      simp [m_F, smul_eq_mul]
    have hAu : (A *ᵥ U) i = (A *ᵥ Ubar) i - ell' * m i := by
      rw [hmul, hAFF_U]; dsimp [rhs]; ring
    simp only [pdasKKTGrad_apply, mulVec_sub, Pi.sub_apply, hAu]; ring

private lemma pdasSolveSubproblem_active_vals {A : Matrix ι ι ℝ} (Ubar m : ι → ℝ)
    (M₀ a b ell : ℝ) {Aa' Ab' : Finset ι} (hdisj : Disjoint Aa' Ab') :
    let sol := pdasSolveSubproblem A Ubar m M₀ a b ell Aa' Ab'
    (∀ i ∈ Aa', sol.1 i = a) ∧ (∀ i ∈ Ab', sol.1 i = b) := by
  intro sol; dsimp only [sol, pdasSolveSubproblem]; split_ifs
  · exact ⟨fun i hi ↦ by simp [hi, pdasActivePart_eq_left hi],
      fun i hi ↦ by simp [hi, pdasActivePart_eq_right hdisj hi]⟩
  · exact ⟨fun i hi ↦ pdasActivePart_eq_left hi,
      fun i hi ↦ pdasActivePart_eq_right hdisj hi⟩
  · exact ⟨fun i hi ↦ by simp [hi, pdasActivePart_eq_left hi],
      fun i hi ↦ by simp [hi, pdasActivePart_eq_right hdisj hi]⟩

/-- Mass conservation after a single PDAS step (Algorithm 1): whenever the inner restart
succeeds (`m_F ≠ 0` or `d_F = 0`), `mᵀ U^{k+1} = M₀`. -/
theorem pdas_step_mass_conserving {A : Matrix ι ι ℝ} (hA : A.PosDef) (Ubar m : ι → ℝ)
    {M₀ a b : ℝ} {s : PDASState ι} (hdisj : Disjoint s.Aa s.Ab)
    (hres : let res := pdasResolvedActiveSets m M₀ a b s
      (∃ i ∈ Finset.univ \ (res.1 ∪ res.2), m i ≠ 0) ∨
        pdasMassDefect m M₀ a b res.1 res.2 = 0) :
    m ⬝ᵥ (pdasStep A Ubar m M₀ a b s).U = M₀ := by
  set res := pdasResolvedActiveSets m M₀ a b s
  have hdisj' : Disjoint res.1 res.2 := pdasInnerResolve_disjoint hdisj
  set F' := Finset.univ \ (res.1 ∪ res.2); set U_A := pdasActivePart a b res.1 res.2
  have huniv : Finset.univ = F' ∪ (res.1 ∪ res.2) := by
    ext x; simp only [F', Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]
    tauto
  have hact := pdasSolveSubproblem_active_vals (A := A) Ubar m M₀ a b s.ell hdisj'
  change m ⬝ᵥ (pdasSolveSubproblem A Ubar m M₀ a b s.ell res.1 res.2).1 = M₀
  set sol := pdasSolveSubproblem A Ubar m M₀ a b s.ell res.1 res.2
  have hAsum : ∑ i ∈ res.1 ∪ res.2, m i * sol.1 i = pdasActiveMass m a b res.1 res.2 := by
    rw [Finset.sum_union hdisj', pdasActiveMass]
    congr 1 <;> exact Finset.sum_congr rfl fun i hi ↦ by
      first | rw [hact.1 i hi] | rw [hact.2 i hi]
  conv_lhs => rw [dotProduct, huniv, Finset.sum_union Finset.sdiff_disjoint, hAsum]
  by_cases hm : ∀ i ∈ F', m i = 0
  · have hdF0 := hres.elim (fun ⟨i, hi, hne⟩ ↦ absurd (hm i hi) hne) id
    rw [Finset.sum_eq_zero (fun i hi ↦ by rw [hm i hi, zero_mul]), zero_add]
    dsimp [pdasMassDefect] at hdF0; linarith
  · have hmW_pos := mF_dot_WF_pos hA F' hm
    dsimp only [sol, pdasSolveSubproblem]; rw [dite_eq_right_iff.mpr fun h ↦ absurd h hm]
    set m_F : {x // x ∈ F'} → ℝ := fun j ↦ m j.1
    set Z_F := (A.submatrix (Subtype.val : {x // x ∈ F'} → ι) Subtype.val)⁻¹ *ᵥ
      fun j : {x // x ∈ F'} ↦ (A *ᵥ Ubar) j.1 - (A *ᵥ U_A) j.1
    set W_F := (A.submatrix (Subtype.val : {x // x ∈ F'} → ι) Subtype.val)⁻¹ *ᵥ m_F
    set ell' := (m_F ⬝ᵥ Z_F - pdasMassDefect m M₀ a b res.1 res.2) / (m_F ⬝ᵥ W_F)
    have hFsum : ∑ i ∈ F', m i *
          (if hi : i ∈ F' then Z_F ⟨i, hi⟩ - ell' * W_F ⟨i, hi⟩ else U_A i) =
        m_F ⬝ᵥ Z_F - ell' * (m_F ⬝ᵥ W_F) := by
      rw [← Finset.sum_coe_sort F', dotProduct, dotProduct, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [j.2, ↓reduceDIte, m_F]; ring
    rw [hFsum]; dsimp only [ell', pdasMassDefect]; rw [div_mul_cancel₀ _ hmW_pos.ne']; ring

/-- Mass conservation corollary under feasibility of `(M₀, a, b)`. -/
theorem pdas_step_mass_conserving_of_feasible {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (Ubar m : ι → ℝ) {M₀ a b : ℝ} {s : PDASState ι} (hdisj : Disjoint s.Aa s.Ab)
    (hfeas : ∃ V : ι → ℝ, (∀ i, V i ∈ Set.Icc a b) ∧ m ⬝ᵥ V = M₀) :
    m ⬝ᵥ (pdasStep A Ubar m M₀ a b s).U = M₀ :=
  pdas_step_mass_conserving hA Ubar m hdisj (pdasInnerResolve_spec hdisj hfeas)

/-- **Fixed-point soundness**: if a PDAS step converges (`(Aa^{k+1}, Ab^{k+1}) = (Aa', Ab')`),
then `(U^{k+1}, ℓ^{k+1})` satisfies the exact KKT conditions `IsMatrixQPKKT`. -/
theorem pdas_fixed_point_implies_kkt {A : Matrix ι ι ℝ} (hA : A.PosDef) (Ubar m : ι → ℝ)
    {M₀ a b : ℝ} (hab : a < b) {s : PDASState ι} (hdisj : Disjoint s.Aa s.Ab)
    (hres : let res := pdasResolvedActiveSets m M₀ a b s
      (∃ i ∈ Finset.univ \ (res.1 ∪ res.2), m i ≠ 0) ∨
        pdasMassDefect m M₀ a b res.1 res.2 = 0)
    (hconv : (pdasStep A Ubar m M₀ a b s).Aa = (pdasResolvedActiveSets m M₀ a b s).1 ∧
      (pdasStep A Ubar m M₀ a b s).Ab = (pdasResolvedActiveSets m M₀ a b s).2) :
    IsMatrixQPKKT A Ubar m M₀ a b (pdasStep A Ubar m M₀ a b s).U
      (pdasStep A Ubar m M₀ a b s).ell := by
  set res := pdasResolvedActiveSets m M₀ a b s; set sNext := pdasStep A Ubar m M₀ a b s
  have hdisj' : Disjoint res.1 res.2 := pdasInnerResolve_disjoint hdisj
  have hact := pdasSolveSubproblem_active_vals (A := A) Ubar m M₀ a b s.ell hdisj'
  have hfree0 : ∀ i ∈ Finset.univ \ (res.1 ∪ res.2),
      pdasKKTGrad A Ubar m sNext.U sNext.ell i = 0 :=
    pdasSolveSubproblem_free_kkt_zero hA Ubar m M₀ a b s.ell
  have hU_eq : sNext.U = (pdasSolveSubproblem A Ubar m M₀ a b s.ell res.1 res.2).1 := rfl
  have hAii_pos : ∀ i, 0 < |A i i| := fun i ↦ abs_pos.mpr hA.diag_pos.ne'
  refine ⟨fun i ↦ ?_, pdas_step_mass_conserving hA Ubar m hdisj hres,
      fun i ↦ ⟨fun hUa ↦ ?_, fun hUb ↦ ?_, fun hUa hUb ↦ ?_⟩⟩
  · by_cases ha : i ∈ res.1
    · rw [hU_eq, hact.1 i ha]; exact ⟨le_rfl, hab.le⟩
    · by_cases hb : i ∈ res.2
      · rw [hU_eq, hact.2 i hb]; exact ⟨hab.le, le_rfl⟩
      · have hnotAa : i ∉ sNext.Aa := by rwa [hconv.1]
        have hnotAb : i ∉ sNext.Ab := by rwa [hconv.2]
        simp only [sNext, pdasStep, pdasActiveUpdate, Finset.mem_filter, Finset.mem_univ,
          true_and, not_le] at hnotAa hnotAb
        change _ < sNext.U i - (|A i i|)⁻¹ * pdasKKTGrad A Ubar m sNext.U sNext.ell i at hnotAa
        change sNext.U i - (|A i i|)⁻¹ * pdasKKTGrad A Ubar m sNext.U sNext.ell i < _ at hnotAb
        rw [hfree0 i (by simp [ha, hb]), mul_zero, sub_zero] at hnotAa hnotAb
        exact ⟨hnotAa.le, hnotAb.le⟩
  · have hi_not_Ab : i ∉ res.2 := fun hb ↦ by linarith [hU_eq ▸ hact.2 i hb]
    by_cases hi_Aa : i ∈ res.1
    · have hiAaNext : i ∈ sNext.Aa := hconv.1.symm ▸ hi_Aa
      simp only [sNext, pdasStep, pdasActiveUpdate, Finset.mem_filter, Finset.mem_univ,
        true_and] at hiAaNext
      change sNext.U i - (|A i i|)⁻¹ * pdasKKTGrad A Ubar m sNext.U sNext.ell i ≤ a at hiAaNext
      rw [hUa] at hiAaNext; dsimp only [pdasKKTGrad] at hiAaNext ⊢
      by_contra hlt; push Not at hlt
      linarith [mul_neg_of_pos_of_neg (inv_pos.mpr (hAii_pos i)) hlt]
    · exact (hfree0 i (by simp [hi_Aa, hi_not_Ab])).symm.le
  · have hi_not_Aa : i ∉ res.1 := fun ha ↦ by linarith [hU_eq ▸ hact.1 i ha]
    by_cases hi_Ab : i ∈ res.2
    · have hiAbNext : i ∈ sNext.Ab := hconv.2.symm ▸ hi_Ab
      simp only [sNext, pdasStep, pdasActiveUpdate, Finset.mem_filter, Finset.mem_univ,
        true_and] at hiAbNext
      change b ≤ sNext.U i - (|A i i|)⁻¹ * pdasKKTGrad A Ubar m sNext.U sNext.ell i at hiAbNext
      rw [hUb] at hiAbNext; dsimp only [pdasKKTGrad] at hiAbNext ⊢
      by_contra hlt; push Not at hlt; linarith [mul_pos (inv_pos.mpr (hAii_pos i)) hlt]
    · exact (hfree0 i (by simp [hi_not_Aa, hi_Ab])).le
  · exact hfree0 i (by simp [show i ∉ res.1 from fun ha ↦ by linarith [hU_eq ▸ hact.1 i ha],
      show i ∉ res.2 from fun hb ↦ by linarith [hU_eq ▸ hact.2 i hb]])

/-- **Converse KKT → PDAS fixed point**: any KKT pair `(U, ℓ)` induces an active-set state
`⟨U, ℓ, Aa, Ab⟩` that is an exact fixed point of `pdasStep` without inner restarts. -/
theorem kkt_implies_pdas_fixed_point {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (Ubar m : ι → ℝ) {M₀ a b : ℝ} (hab : a < b) {U : ι → ℝ} {ell : ℝ}
    (hkkt : IsMatrixQPKKT A Ubar m M₀ a b U ell) :
    let act := pdasActiveUpdate A Ubar m a b U ell
    let s : PDASState ι := ⟨U, ell, act.1, act.2⟩
    pdasResolvedActiveSets m M₀ a b s = act ∧ pdasStep A Ubar m M₀ a b s = s := by
  rcases hkkt with ⟨hUbox, hUmass, hY⟩
  have hY' : ∀ i, (U i = a → 0 ≤ pdasKKTGrad A Ubar m U ell i) ∧
      (U i = b → pdasKKTGrad A Ubar m U ell i ≤ 0) ∧
      (a < U i → U i < b → pdasKKTGrad A Ubar m U ell i = 0) := hY
  set act := pdasActiveUpdate A Ubar m a b U ell; set s : PDASState ι := ⟨U, ell, act.1, act.2⟩
  have hdisj : Disjoint act.1 act.2 := pdasActiveUpdate_disjoint A Ubar m hab U ell
  have hAii_pos : ∀ i, 0 < |A i i| := fun i ↦ abs_pos.mpr hA.diag_pos.ne'
  have hchar : (∀ i ∈ act.1, U i = a) ∧ (∀ i ∈ act.2, U i = b) ∧
      (∀ i ∈ Finset.univ \ (act.1 ∪ act.2), a < U i ∧ U i < b ∧
        pdasKKTGrad A Ubar m U ell i = 0) := by
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · simp only [act, pdasActiveUpdate, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases (hUbox i).1.eq_or_lt with hUa | hUa
      · exact hUa.symm
      · rcases (hUbox i).2.eq_or_lt with hUb | hUb
        · have := mul_nonneg (inv_pos.mpr (hAii_pos i)).le (neg_nonneg.mpr ((hY' i).2.1 hUb))
          linarith
        · rw [(hY' i).2.2 hUa hUb, mul_zero, sub_zero] at hi; linarith
    · simp only [act, pdasActiveUpdate, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases (hUbox i).2.eq_or_lt with hUb | hUb
      · exact hUb
      · rcases (hUbox i).1.eq_or_lt with hUa | hUa
        · have := mul_nonneg (inv_pos.mpr (hAii_pos i)).le ((hY' i).1 hUa.symm); linarith
        · rw [(hY' i).2.2 hUa hUb, mul_zero, sub_zero] at hi; linarith
    · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or,
        act, pdasActiveUpdate, Finset.mem_filter, not_le] at hi
      have ha : a < U i := by
        by_contra h
        have := mul_nonneg (inv_pos.mpr (hAii_pos i)).le
          ((hY' i).1 (le_antisymm (not_lt.mp h) (hUbox i).1))
        linarith [hi.1]
      have hb : U i < b := by
        by_contra h
        have := mul_nonneg (inv_pos.mpr (hAii_pos i)).le
          (neg_nonneg.mpr ((hY' i).2.1 (le_antisymm (hUbox i).2 (not_lt.mp h))))
        linarith [hi.2]
      exact ⟨ha, hb, (hY' i).2.2 ha hb⟩
  set F := Finset.univ \ (act.1 ∪ act.2)
  have huniv : Finset.univ = F ∪ (act.1 ∪ act.2) := by
    ext x; simp only [F, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]
    tauto
  have hdF_eq : pdasMassDefect m M₀ a b act.1 act.2 = ∑ i ∈ F, m i * U i := by
    rw [pdasMassDefect, pdasActiveMass, ← hUmass, dotProduct, huniv,
      Finset.sum_union Finset.sdiff_disjoint, Finset.sum_union hdisj]
    have h1 : ∑ i ∈ act.1, m i * U i = ∑ i ∈ act.1, m i * a :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hchar.1 i hi]
    have h2 : ∑ i ∈ act.2, m i * U i = ∑ i ∈ act.2, m i * b :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hchar.2.1 i hi]
    rw [h1, h2]; ring
  have hok : (∃ i ∈ F, m i ≠ 0) ∨ pdasMassDefect m M₀ a b act.1 act.2 = 0 := by
    by_cases hm : ∀ i ∈ F, m i = 0
    · right; rw [hdF_eq]; exact Finset.sum_eq_zero fun i hi ↦ by rw [hm i hi, zero_mul]
    · push Not at hm; exact Or.inl hm
  have hres_eq : pdasResolvedActiveSets m M₀ a b s = act := pdasInnerResolve_eq_self hok
  have hsol_eq : pdasSolveSubproblem A Ubar m M₀ a b ell act.1 act.2 = (U, ell) := by
    set U_A := pdasActivePart a b act.1 act.2
    set A_FF : Matrix {x // x ∈ F} {x // x ∈ F} ℝ := A.submatrix Subtype.val Subtype.val
    set rhs : {x // x ∈ F} → ℝ := fun j ↦ (A *ᵥ Ubar) j.1 - (A *ᵥ U_A) j.1
    have hUA : ∀ j ∈ (act.1 ∪ act.2)ᶜ, U_A j = 0 := fun j hj ↦
      pdasActivePart_eq_zero_on_free a b act.1 act.2 (by simpa [F] using hj)
    have hU_C : ∀ j ∈ act.1 ∪ act.2, U j = U_A j := fun x hx ↦ by
      rcases Finset.mem_union.mp hx with ha | hb
      · rw [hchar.1 x ha]; exact (pdasActivePart_eq_left ha).symm
      · rw [hchar.2.1 x hb]; exact (pdasActivePart_eq_right hdisj hb).symm
    have hnotF : ∀ {x : ι}, x ∉ F → x ∈ act.1 ∪ act.2 := fun {x} hx ↦ by
      rw [Finset.mem_sdiff] at hx; push Not at hx; exact hx (Finset.mem_univ x)
    have hmulU := mulVec_patch_free_eq (A := A) huniv Finset.sdiff_disjoint hUA
      (U_F := fun j : {x // x ∈ F} ↦ U j.1) (fun _ ↦ rfl) hU_C
    have hAFF_inj : Function.Injective (A_FF *ᵥ ·) :=
      (hA.submatrix (@Subtype.coe_injective ι (· ∈ F))).mulVec_injective
    dsimp only [pdasSolveSubproblem]; split_ifs with hm hFne
    · refine Prod.ext (funext fun i ↦ ?_) rfl
      change (if hi : i ∈ F then (A_FF⁻¹ *ᵥ rhs) ⟨i, hi⟩ else U_A i) = U i
      split_ifs with hi
      · have heq : A_FF *ᵥ (fun j : {x // x ∈ F} ↦ U j.1) = rhs := by
          ext j; have hY0 := (hchar.2.2 j.1 j.2).2.2
          simp only [pdasKKTGrad_apply, hm j.1 j.2, mul_zero, add_zero, mulVec_sub,
            Pi.sub_apply] at hY0
          have hp := hmulU j; dsimp [rhs]; linarith
        exact congrFun (hAFF_inj ((mulVec_submatrix_inv_cancel hA F rhs).trans heq.symm))
          ⟨i, hi⟩
      · exact (hU_C i (hnotF hi)).symm
    · exact Prod.ext (funext fun i ↦ (hU_C i (hnotF (fun hi ↦ hFne ⟨i, hi⟩))).symm) rfl
    · set m_F : {x // x ∈ F} → ℝ := fun j ↦ m j.1
      set Z_F := A_FF⁻¹ *ᵥ rhs; set W_F := A_FF⁻¹ *ᵥ m_F
      have hmW_pos : 0 < m_F ⬝ᵥ W_F := mF_dot_WF_pos hA F hm
      have hUF_rel : (fun j : {x // x ∈ F} ↦ U j.1) = Z_F - ell • W_F := by
        apply hAFF_inj; dsimp only; rw [mulVec_sub, mulVec_smul,
          mulVec_submatrix_inv_cancel hA F rhs, mulVec_submatrix_inv_cancel hA F m_F]
        ext j; have hY0 := (hchar.2.2 j.1 j.2).2.2
        simp only [pdasKKTGrad_apply, mulVec_sub, Pi.sub_apply] at hY0
        have hp := hmulU j; dsimp [rhs, m_F]; linarith
      have hell_eq : (m_F ⬝ᵥ Z_F - pdasMassDefect m M₀ a b act.1 act.2) /
          (m_F ⬝ᵥ W_F) = ell := by
        have hdot : m_F ⬝ᵥ (fun j : {x // x ∈ F} ↦ U j.1) =
            m_F ⬝ᵥ Z_F - ell * (m_F ⬝ᵥ W_F) := by
          rw [hUF_rel, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        have hmF_U : m_F ⬝ᵥ (fun j : {x // x ∈ F} ↦ U j.1) =
            pdasMassDefect m M₀ a b act.1 act.2 := by
          rw [hdF_eq, ← Finset.sum_coe_sort F, dotProduct]
        rw [hmF_U] at hdot
        rw [show m_F ⬝ᵥ Z_F - pdasMassDefect m M₀ a b act.1 act.2 = ell * (m_F ⬝ᵥ W_F) by
          linarith, mul_div_cancel_right₀ _ hmW_pos.ne']
      refine Prod.ext (funext fun i ↦ ?_) hell_eq
      change (if hi : i ∈ F then Z_F ⟨i, hi⟩ - (m_F ⬝ᵥ Z_F - pdasMassDefect m M₀ a b
        act.1 act.2) / (m_F ⬝ᵥ W_F) * W_F ⟨i, hi⟩ else U_A i) = U i
      split_ifs with hi
      · have hji := congrFun hUF_rel ⟨i, hi⟩
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hji; rw [hell_eq]; exact hji.symm
      · exact (hU_C i (hnotF hi)).symm
  refine ⟨hres_eq, ?_⟩; rw [pdasStep]; dsimp only
  rw [← show pdasResolvedActiveSets m M₀ a b s = pdasInnerResolve m M₀ a b s.Aa s.Ab from rfl,
    hres_eq, hsol_eq]

/-- **Exact fixed-point characterization**: a PDAS step converges
(`(Aa^{k+1}, Ab^{k+1}) = (Aa', Ab')`) if and only if `(U^{k+1}, ℓ^{k+1})` satisfies
`IsMatrixQPKKT` and is strictly interior on `F'`. -/
theorem pdas_fixed_point_iff_kkt {A : Matrix ι ι ℝ} (hA : A.PosDef) (Ubar m : ι → ℝ)
    {M₀ a b : ℝ} (hab : a < b) {s : PDASState ι} (hdisj : Disjoint s.Aa s.Ab)
    (hres : let res := pdasResolvedActiveSets m M₀ a b s
      (∃ i ∈ Finset.univ \ (res.1 ∪ res.2), m i ≠ 0) ∨
        pdasMassDefect m M₀ a b res.1 res.2 = 0) :
    let res := pdasResolvedActiveSets m M₀ a b s
    let sNext := pdasStep A Ubar m M₀ a b s
    (sNext.Aa = res.1 ∧ sNext.Ab = res.2) ↔
      IsMatrixQPKKT A Ubar m M₀ a b sNext.U sNext.ell ∧
        ∀ i ∈ Finset.univ \ (res.1 ∪ res.2), a < sNext.U i ∧ sNext.U i < b := by
  intro res sNext
  have hdisj' : Disjoint res.1 res.2 := pdasInnerResolve_disjoint hdisj
  have hact := pdasSolveSubproblem_active_vals (A := A) Ubar m M₀ a b s.ell hdisj'
  have hfree0 : ∀ i ∈ Finset.univ \ (res.1 ∪ res.2),
      pdasKKTGrad A Ubar m sNext.U sNext.ell i = 0 :=
    pdasSolveSubproblem_free_kkt_zero hA Ubar m M₀ a b s.ell
  have hU_eq : sNext.U = (pdasSolveSubproblem A Ubar m M₀ a b s.ell res.1 res.2).1 := rfl
  have hAii_pos : ∀ i, 0 < |A i i| := fun i ↦ abs_pos.mpr hA.diag_pos.ne'
  constructor
  · intro hconv
    refine ⟨pdas_fixed_point_implies_kkt hA Ubar m hab hdisj hres hconv, fun i hiF ↦ ?_⟩
    have hnotAa : i ∉ sNext.Aa := hconv.1 ▸ fun ha ↦
      (Finset.mem_sdiff.mp hiF).2 (Finset.mem_union_left _ ha)
    have hnotAb : i ∉ sNext.Ab := hconv.2 ▸ fun hb ↦
      (Finset.mem_sdiff.mp hiF).2 (Finset.mem_union_right _ hb)
    simp only [sNext, pdasStep, pdasActiveUpdate, Finset.mem_filter, Finset.mem_univ,
      true_and, not_le] at hnotAa hnotAb
    change _ < sNext.U i - (|A i i|)⁻¹ * pdasKKTGrad A Ubar m sNext.U sNext.ell i at hnotAa
    change sNext.U i - (|A i i|)⁻¹ * pdasKKTGrad A Ubar m sNext.U sNext.ell i < _ at hnotAb
    rw [hfree0 i hiF, mul_zero, sub_zero] at hnotAa hnotAb; exact ⟨hnotAa, hnotAb⟩
  · rintro ⟨⟨_, _, hY⟩, hint⟩
    have hY' : ∀ i, (sNext.U i = a → 0 ≤ pdasKKTGrad A Ubar m sNext.U sNext.ell i) ∧
        (sNext.U i = b → pdasKKTGrad A Ubar m sNext.U sNext.ell i ≤ 0) ∧
        (a < sNext.U i → sNext.U i < b → pdasKKTGrad A Ubar m sNext.U sNext.ell i = 0) := hY
    constructor <;> ext i <;>
      simp only [sNext, pdasStep, pdasActiveUpdate, Finset.mem_filter, Finset.mem_univ, true_and]
    · change sNext.U i - (|A i i|)⁻¹ * pdasKKTGrad A Ubar m sNext.U sNext.ell i ≤ a ↔
        i ∈ res.1
      refine ⟨fun hle ↦ ?_, fun ha ↦ ?_⟩
      · by_contra hnot; by_cases hb : i ∈ res.2
        · have := mul_nonpos_of_nonneg_of_nonpos
            (inv_pos.mpr (hAii_pos i)).le ((hY' i).2.1 (hU_eq ▸ hact.2 i hb))
          linarith [hU_eq ▸ hact.2 i hb]
        · have hiF : i ∈ Finset.univ \ (res.1 ∪ res.2) := by simp [hnot, hb]
          rw [hfree0 i hiF, mul_zero, sub_zero] at hle; linarith [(hint i hiF).1]
      · have := mul_nonneg (inv_pos.mpr (hAii_pos i)).le ((hY' i).1 (hU_eq ▸ hact.1 i ha))
        linarith [hU_eq ▸ hact.1 i ha]
    · change b ≤ sNext.U i - (|A i i|)⁻¹ * pdasKKTGrad A Ubar m sNext.U sNext.ell i ↔
        i ∈ res.2
      refine ⟨fun hge ↦ ?_, fun hb ↦ ?_⟩
      · by_contra hnot; by_cases ha : i ∈ res.1
        · have := mul_nonneg (inv_pos.mpr (hAii_pos i)).le ((hY' i).1 (hU_eq ▸ hact.1 i ha))
          linarith [hU_eq ▸ hact.1 i ha]
        · have hiF : i ∈ Finset.univ \ (res.1 ∪ res.2) := by simp [ha, hnot]
          rw [hfree0 i hiF, mul_zero, sub_zero] at hge; linarith [(hint i hiF).2]
      · have := mul_nonpos_of_nonneg_of_nonpos
          (inv_pos.mpr (hAii_pos i)).le ((hY' i).2.1 (hU_eq ▸ hact.2 i hb))
        linarith [hU_eq ▸ hact.2 i hb]

theorem pdasRunLoop_converged_spec {A : Matrix ι ι ℝ} (hA : A.PosDef) (Ubar m : ι → ℝ)
    {M₀ a b : ℝ} (hab : a < b)
    (hfeas : ∃ V : ι → ℝ, (∀ i, V i ∈ Set.Icc a b) ∧ m ⬝ᵥ V = M₀)
    (k : ℕ) (s : PDASState ι) (hdisj : Disjoint s.Aa s.Ab)
    (hconv : (pdasRunLoop A Ubar m M₀ a b k s).2 = true) :
    let sOut := (pdasRunLoop A Ubar m M₀ a b k s).1
    IsMatrixQPKKT A Ubar m M₀ a b sOut.U sOut.ell ∧ IsMatrixQPSol A Ubar m M₀ a b sOut.U := by
  induction k generalizing s with
  | zero =>
    simp only [pdasRunLoop, decide_eq_true_eq] at hconv ⊢
    have hkkt := pdas_fixed_point_implies_kkt hA Ubar m hab hdisj
      (pdasInnerResolve_spec hdisj hfeas) ⟨congrArg Prod.fst hconv, congrArg Prod.snd hconv⟩
    exact ⟨hkkt, isMatrixQPSol_of_kkt hA.posSemidef hkkt⟩
  | succ k ih =>
    simp only [pdasRunLoop] at hconv ⊢
    split_ifs at hconv ⊢ with heq
    · have hkkt := pdas_fixed_point_implies_kkt hA Ubar m hab hdisj
        (pdasInnerResolve_spec hdisj hfeas) ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      exact ⟨hkkt, isMatrixQPSol_of_kkt hA.posSemidef hkkt⟩
    · exact ih (pdasStep A Ubar m M₀ a b s) (pdasActiveUpdate_disjoint A Ubar m hab _ _) hconv

theorem pdasRun_converged_spec {A : Matrix ι ι ℝ} (hA : A.PosDef) (Ubar m : ι → ℝ)
    {M₀ a b : ℝ} (hab : a < b)
    (hfeas : ∃ V : ι → ℝ, (∀ i, V i ∈ Set.Icc a b) ∧ m ⬝ᵥ V = M₀)
    (kMax : ℕ) (hconv : (pdasRun A Ubar m M₀ a b kMax).2 = true) :
    let sOut := (pdasRun A Ubar m M₀ a b kMax).1
    IsMatrixQPKKT A Ubar m M₀ a b sOut.U sOut.ell ∧ IsMatrixQPSol A Ubar m M₀ a b sOut.U :=
  pdasRunLoop_converged_spec hA Ubar m hab hfeas kMax (pdasInit Ubar a b) (pdasInit_disjoint hab)
    hconv

section DGConvergence

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}

/-- Inverse of a real matrix over a finite index type via `Classical.decEq`. -/
def dgInvMat {α : Type*} [Fintype α] (M : Matrix α α ℝ) : Matrix α α ℝ :=
  @Inv.inv (Matrix α α ℝ) (@Matrix.inv α ℝ _ (Classical.decEq α) _) M

private lemma dgMassMatrix_mulVec_inv (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ)
    (y : BrokenDGSpace.BrokenDGDoF mesh p → ℝ) :
    dgMassMatrix hmesh p *ᵥ (dgInvMat (dgMassMatrix hmesh p) *ᵥ y) = y := by
  let _ : DecidableEq (BrokenDGSpace.BrokenDGDoF mesh p) := Classical.decEq _
  dsimp only [dgInvMat]
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (dgMassMatrix_posDef hmesh p).det_pos.ne'.isUnit,
    Matrix.one_mulVec]

/-- Bounded PDAS run specialized to the broken dG energy-correction quadratic program. -/
def pdasRunDG (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) (ubar : BrokenDGSpace hmesh p) (m₀ a b : ℝ) (kMax : ℕ) :
    PDASState (BrokenDGSpace.BrokenDGDoF mesh p) × Bool :=
  @pdasRun _ _ (Classical.decEq _) (dgStiffnessMatrix data hmesh hpart γ₀ p)
    (BrokenDGSpace.dofCoordsEquiv hmesh p ubar) (lumpedMassVec hmesh p) m₀ a b kMax

/-- Reconstruct the Lagrange multiplier `σ_h ∈ V_h^p` via `M⁻¹ A (U - Ū)` (Algorithm 1,
final line). -/
def pdasReconstructMultiplier (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) (U Ubar : BrokenDGSpace.BrokenDGDoF mesh p → ℝ) :
    BrokenDGSpace hmesh p :=
  (BrokenDGSpace.dofCoordsEquiv hmesh p).symm (dgInvMat (dgMassMatrix hmesh p) *ᵥ
    (dgStiffnessMatrix data hmesh hpart γ₀ p *ᵥ (U - Ubar)))

private lemma inner_inv_dgMassMatrix_nodalBasis (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ)
    (μVec : BrokenDGSpace.BrokenDGDoF mesh p → ℝ) (i : BrokenDGSpace.BrokenDGDoF mesh p) :
    ⟪(BrokenDGSpace.dofCoordsEquiv hmesh p).symm (dgInvMat (dgMassMatrix hmesh p) *ᵥ μVec),
      BrokenDGSpace.nodalBasis hmesh p i⟫ = μVec i := by
  classical
  rw [inner_eq_dotProduct_mulVec, (BrokenDGSpace.dofCoordsEquiv hmesh p).apply_symm_apply,
    dgMassMatrix_mulVec_inv]
  have hnb : BrokenDGSpace.dofCoordsEquiv hmesh p (BrokenDGSpace.nodalBasis hmesh p i) =
      Pi.single i 1 := by
    ext j; rw [BrokenDGSpace.dofCoordsEquiv_apply]; by_cases hji : j = i
    · subst hji; simp [BrokenDGSpace.nodalBasis_kronecker_eq]
    · simp [BrokenDGSpace.nodalBasis_kronecker_ne hmesh p hji, Pi.single_eq_of_ne hji]
  rw [hnb, dotProduct, Finset.sum_eq_single i
    (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp

theorem pdasReconstructMultiplier_inner_eq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) (U Ubar : BrokenDGSpace.BrokenDGDoF mesh p → ℝ)
    (v : BrokenDGSpace hmesh p) :
    ⟪pdasReconstructMultiplier data hmesh hpart γ₀ p U Ubar, v⟫ =
      dgBilinear data hmesh hpart γ₀ p ((BrokenDGSpace.dofCoordsEquiv hmesh p).symm U -
        (BrokenDGSpace.dofCoordsEquiv hmesh p).symm Ubar) v := by
  rw [inner_eq_dotProduct_mulVec, pdasReconstructMultiplier,
    (BrokenDGSpace.dofCoordsEquiv hmesh p).apply_symm_apply, dgMassMatrix_mulVec_inv,
    dgBilinear_eq_dotProduct_mulVec, map_sub,
    (BrokenDGSpace.dofCoordsEquiv hmesh p).apply_symm_apply,
    (BrokenDGSpace.dofCoordsEquiv hmesh p).apply_symm_apply]

/-- Variational Lagrange-multiplier identity `a_h(u_h, v) = l_h(v) + ⟪σ_h, v⟫`
(`\eqref{eq_LM}`) for `σ_h = pdasReconstructMultiplier`. -/
theorem pdas_dg_variational_eq_LM (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) {ubar : BrokenDGSpace hmesh p}
    (hubar : IsPredictionSol data hmesh hpart γ₀ p ubar)
    (U : BrokenDGSpace.BrokenDGDoF mesh p → ℝ) (v : BrokenDGSpace hmesh p) :
    let u_h := (BrokenDGSpace.dofCoordsEquiv hmesh p).symm U
    let σ_h := pdasReconstructMultiplier data hmesh hpart γ₀ p U
      (BrokenDGSpace.dofCoordsEquiv hmesh p ubar)
    dgBilinear data hmesh hpart γ₀ p u_h v =
      dgLinearForm data hmesh hpart γ₀ p v + ⟪σ_h, v⟫ := by
  intro u_h σ_h
  rw [pdasReconstructMultiplier_inner_eq, (BrokenDGSpace.dofCoordsEquiv hmesh p).symm_apply_apply,
    map_sub, LinearMap.sub_apply, hubar v]; ring

/-- **End-to-end PDAS convergence soundness on `BrokenDGSpace hmesh p`**: when `pdasRunDG`
terminates via active-set convergence under `a < b`, `A.PosDef`, and mass feasibility
`m₀ / |Ω| ∈ [a, b]`, its output `u_h` is the unique solution of `IsDGEnergyCorrectionSol` on
`admissibleBoundMassSet hmesh p a b m₀`, satisfies `a_h(u_h, v) = l_h(v) + ⟪σ_h, v⟫`, and
admits the KKT decomposition `σ_h = λ_a - λ_b - ξ_h` (`\eqref{eq_sigma_h}`). -/
theorem pdas_dg_converged_spec (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) {ubar : BrokenDGSpace hmesh p}
    (hubar : IsPredictionSol data hmesh hpart γ₀ p ubar)
    (hA : (dgStiffnessMatrix data hmesh hpart γ₀ p).PosDef)
    {m₀ a b : ℝ} (hab : a < b) (hmean : m₀ / volume.real Ω ∈ Set.Icc a b) (kMax : ℕ)
    (hconv : (pdasRunDG data hmesh hpart γ₀ p ubar m₀ a b kMax).2 = true) :
    let sOut := (pdasRunDG data hmesh hpart γ₀ p ubar m₀ a b kMax).1
    let u_h := (BrokenDGSpace.dofCoordsEquiv hmesh p).symm sOut.U
    let σ_h := pdasReconstructMultiplier data hmesh hpart γ₀ p sOut.U
      (BrokenDGSpace.dofCoordsEquiv hmesh p ubar)
    IsDGEnergyCorrectionSol data hmesh hpart γ₀ p
        (admissibleBoundMassSet hmesh p a b m₀) ubar u_h ∧
      (∀ w, IsDGEnergyCorrectionSol data hmesh hpart γ₀ p
        (admissibleBoundMassSet hmesh p a b m₀) ubar w → w = u_h) ∧
      (∀ v, dgBilinear data hmesh hpart γ₀ p u_h v =
        dgLinearForm data hmesh hpart γ₀ p v + ⟪σ_h, v⟫) ∧
      (∃ lam_a lam_b : BrokenDGSpace hmesh p,
        (∀ i, 0 ≤ ⟪lam_a, BrokenDGSpace.nodalBasis hmesh p i⟫) ∧
        (∀ i, 0 ≤ ⟪lam_b, BrokenDGSpace.nodalBasis hmesh p i⟫) ∧
        (∀ i, a < BrokenDGSpace.dofEval u_h i →
          ⟪lam_a, BrokenDGSpace.nodalBasis hmesh p i⟫ = 0) ∧
        (∀ i, BrokenDGSpace.dofEval u_h i < b →
          ⟪lam_b, BrokenDGSpace.nodalBasis hmesh p i⟫ = 0) ∧
        σ_h = lam_a - lam_b - constDG hmesh p sOut.ell) := by
  have hfeas := exists_feasible_of_mean_mem_Icc (sum_lumpedMassVec_pos hmesh p)
    (by rwa [sum_lumpedMassVec_eq_volume_real])
  obtain ⟨hkkt, hqp⟩ := @pdasRun_converged_spec _ _ (Classical.decEq _) _ hA
    (BrokenDGSpace.dofCoordsEquiv hmesh p ubar) (lumpedMassVec hmesh p) _ _ _ hab hfeas kMax hconv
  set sOut := (pdasRunDG data hmesh hpart γ₀ p ubar m₀ a b kMax).1
  set u_h := (BrokenDGSpace.dofCoordsEquiv hmesh p).symm sOut.U
  set σ_h := pdasReconstructMultiplier data hmesh hpart γ₀ p sOut.U
    (BrokenDGSpace.dofCoordsEquiv hmesh p ubar)
  have hU_eq : BrokenDGSpace.dofCoordsEquiv hmesh p u_h = sOut.U :=
    (BrokenDGSpace.dofCoordsEquiv hmesh p).apply_symm_apply sOut.U
  refine ⟨(isDGEnergyCorrectionSol_iff_isMatrixQPSol data hmesh hpart γ₀ p a b m₀ ubar
      u_h).mpr (hU_eq ▸ hqp), fun w hw ↦ (BrokenDGSpace.dofCoordsEquiv hmesh p).injective
      ((isMatrixQPSol_unique_of_posDef hA ((isDGEnergyCorrectionSol_iff_isMatrixQPSol data hmesh
        hpart γ₀ p a b m₀ ubar w).mp hw) (hU_eq ▸ hqp)).trans hU_eq.symm),
    pdas_dg_variational_eq_LM data hmesh hpart γ₀ p hubar sOut.U, ?_⟩
  let Ubar := BrokenDGSpace.dofCoordsEquiv hmesh p ubar
  let Y := dgStiffnessMatrix data hmesh hpart γ₀ p *ᵥ (sOut.U - Ubar) +
    sOut.ell • lumpedMassVec hmesh p
  let μ_a := fun i ↦ max (Y i) 0; let μ_b := fun i ↦ max (-Y i) 0
  let lam_a :=
    (BrokenDGSpace.dofCoordsEquiv hmesh p).symm (dgInvMat (dgMassMatrix hmesh p) *ᵥ μ_a)
  let lam_b :=
    (BrokenDGSpace.dofCoordsEquiv hmesh p).symm (dgInvMat (dgMassMatrix hmesh p) *ᵥ μ_b)
  have hia := inner_inv_dgMassMatrix_nodalBasis hmesh p μ_a
  have hib := inner_inv_dgMassMatrix_nodalBasis hmesh p μ_b
  refine ⟨lam_a, lam_b, fun i ↦ hia i ▸ le_max_right _ _,
      fun i ↦ hib i ▸ le_max_right _ _, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · rw [hia]; dsimp only [μ_a]
    have hiU : a < sOut.U i := by simpa [← BrokenDGSpace.dofCoordsEquiv_apply, hU_eq] using hi
    rcases (hkkt.1 i).2.eq_or_lt with hUb | hUb
    · exact max_eq_right ((hkkt.2.2 i).2.1 hUb)
    · rw [show Y i = 0 from (hkkt.2.2 i).2.2 hiU hUb]; simp
  · rw [hib]; dsimp only [μ_b]
    have hiU : sOut.U i < b := by simpa [← BrokenDGSpace.dofCoordsEquiv_apply, hU_eq] using hi
    rcases (hkkt.1 i).1.eq_or_lt with hUa | hUa
    · have hY0 : 0 ≤ Y i := (hkkt.2.2 i).1 hUa.symm; exact max_eq_right (by linarith)
    · rw [show Y i = 0 from (hkkt.2.2 i).2.2 hUa hiU]; simp
  · apply ext_inner_right ℝ; intro v; have hnb := BrokenDGSpace.sum_dofEval_smul_nodalBasis v
    have hσ_inner : ⟪σ_h, v⟫ = BrokenDGSpace.dofCoordsEquiv hmesh p v ⬝ᵥ
        (dgStiffnessMatrix data hmesh hpart γ₀ p *ᵥ (sOut.U - Ubar)) := by
      rw [pdasReconstructMultiplier_inner_eq, dgBilinear_eq_dotProduct_mulVec, map_sub,
        (BrokenDGSpace.dofCoordsEquiv hmesh p).apply_symm_apply,
        (BrokenDGSpace.dofCoordsEquiv hmesh p).apply_symm_apply]
    have hmul : ∀ (w : BrokenDGSpace hmesh p) (μ : BrokenDGSpace.BrokenDGDoF mesh p → ℝ),
        (∀ i, ⟪w, BrokenDGSpace.nodalBasis hmesh p i⟫ = μ i) →
        ⟪w, v⟫ = ∑ i, BrokenDGSpace.dofEval v i * μ i := fun w μ hw ↦ by
      conv_lhs => rw [← hnb, inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right, hw]
    have hξ : ⟪constDG hmesh p sOut.ell, v⟫ =
        ∑ i, BrokenDGSpace.dofEval v i * (sOut.ell * lumpedMassVec hmesh p i) := by
      rw [inner_constDG_left, ← lumpedMassVec_dotProduct_eq_totalMass, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [BrokenDGSpace.dofCoordsEquiv_apply]; ring
    rw [inner_sub_left, inner_sub_left, hmul lam_a μ_a hia, hmul lam_b μ_b hib, hξ, hσ_inner,
      dotProduct]; simp only [← Finset.sum_sub_distrib, BrokenDGSpace.dofCoordsEquiv_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sub, ← mul_sub]; dsimp [μ_a, μ_b]; rcases le_total (Y i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; dsimp [Y]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; dsimp [Y]; ring

end DGConvergence

end PDASSoundness

/-! ### 5. Non-Vacuity Witnesses on `refTriangle2D` (`p = 1`) -/

section NonVacuity

private lemma posDef_one_real {ι : Type*} [Finite ι] [DecidableEq ι] :
    (1 : Matrix ι ι ℝ).PosDef := by
  let _ := Fintype.ofFinite ι
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_one, fun x hx ↦ ?_⟩
  simp only [star_trivial, Matrix.one_mulVec, dotProduct]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
    ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩

/-- Concrete non-vacuity sanity check on `refTriangle2D` (`p = 1`) for the broken $L^2(\Omega)$
mass matrix `dgMassMatrix`, lumped mass vector, and PDAS fixed-point convergence. -/
theorem pdas_refTriangle2D_l2_sanity_witness :
    let Ω : Set Euc[2] := interior refTriangle2D.closedInterior
    let mesh : Finset MeshSimplex[2] := {refTriangle2D}
    let σ : ℝ := Metric.diam refTriangle2D.closedInterior / simplexInradius refTriangle2D
    let hmesh : IsConformingMesh Ω mesh σ 1 := isConformingMesh_singleton refTriangle2D
    let M := dgMassMatrix hmesh 1; let m := lumpedMassVec hmesh 1
    let a : ℝ := 0; let b : ℝ := 1; let M₀ : ℝ := (1 / 2 : ℝ) * volume.real Ω
    let ubar := constDG hmesh 1 (1 / 2 : ℝ)
    M.PosDef ∧ 0 < ∑ i, m i ∧ ∃ res : PDASState (BrokenDGSpace.BrokenDGDoF mesh 1) × Bool,
      res.2 = true ∧
        IsMatrixQPSol M (BrokenDGSpace.dofCoordsEquiv hmesh 1 ubar) m M₀ a b res.1.U ∧
        res.1.U = BrokenDGSpace.dofCoordsEquiv hmesh 1 ubar := by
  intro Ω mesh σ hmesh M m a b M₀ ubar
  have hM := dgMassMatrix_posDef hmesh 1; have hm_pos := sum_lumpedMassVec_pos hmesh 1
  let Ubar := BrokenDGSpace.dofCoordsEquiv hmesh 1 ubar
  have hUbar_eq : Ubar = fun _ ↦ (1 / 2 : ℝ) := by ext i; simp [Ubar, ubar]
  have hkkt : IsMatrixQPKKT M Ubar m M₀ a b Ubar 0 := by
    refine ⟨fun i ↦ by rw [hUbar_eq]; norm_num [a, b], ?_, fun _ ↦ ?_⟩
    · rw [lumpedMassVec_dotProduct_eq_totalMass hmesh 1 ubar, totalMass_constDG]
    · simp [sub_self, mulVec_zero]
  have hfp := @kkt_implies_pdas_fixed_point _ _ (Classical.decEq _) M hM Ubar m M₀ a b
    (by norm_num [a, b]) Ubar 0 hkkt
  have hinit : @pdasInit (BrokenDGSpace.BrokenDGDoF mesh 1) _ Ubar a b = ⟨Ubar, 0,
      (pdasActiveUpdate M Ubar m a b Ubar 0).1, (pdasActiveUpdate M Ubar m a b Ubar 0).2⟩ := by
    ext i <;> simp [pdasInit, pdasActiveUpdate, hUbar_eq, a, b]
  refine ⟨hM, hm_pos, @pdasRun _ _ (Classical.decEq _) M Ubar m M₀ a b 0, ?_⟩
  rw [show @pdasRun _ _ (Classical.decEq _) M Ubar m M₀ a b 0 = (⟨Ubar, 0,
      (pdasActiveUpdate M Ubar m a b Ubar 0).1, (pdasActiveUpdate M Ubar m a b Ubar 0).2⟩,
      true) by dsimp only [pdasRun, pdasRunLoop]; rw [hinit, hfp.1, hfp.2]; simp]
  exact ⟨rfl, isMatrixQPSol_of_kkt hM.posSemidef hkkt, rfl⟩

/-- Concrete non-vacuity sanity check on `BrokenDGDoF {refTriangle2D} 1` with a bound-violating
prediction `Ū` (`Ū(i₀) = -1 < 0`) converging in 1 PDAS step with nonempty lower active set
`{i₀}` and positive Lagrange multiplier gradient. -/
theorem pdas_refTriangle2D_active_set_witness :
    let mesh : Finset MeshSimplex[2] := {refTriangle2D}
    let ι := BrokenDGSpace.BrokenDGDoF mesh 1
    let i₀ : ι := (⟨refTriangle2D, Finset.mem_singleton_self refTriangle2D⟩, default)
    let A : Matrix ι ι ℝ := 1; let m : ι → ℝ := fun _ ↦ 1
    let Ubar : ι → ℝ := fun i ↦ if i = i₀ then -1 else (1 / 2 : ℝ)
    let Usol : ι → ℝ := fun i ↦ if i = i₀ then 0 else (1 / 2 : ℝ)
    let run := @pdasRun ι _ (Classical.decEq ι) A Ubar m 1 0 1 0
    run.2 = true ∧ run.1.U = Usol ∧ run.1.ell = 0 ∧ run.1.Aa = {i₀} ∧ run.1.Ab = ∅ ∧
      IsMatrixQPSol A Ubar m 1 0 1 run.1.U := by
  intro mesh ι i₀ A m Ubar Usol run
  have hA : A.PosDef := posDef_one_real
  have hcard : Fintype.card ι = 3 := by
    dsimp [ι]; rw [Fintype.card_prod, Fintype.card_coe, Finset.card_singleton, one_mul,
      MvPolynomial.card_principalLattice]; decide
  have hsum_Usol : m ⬝ᵥ Usol = 1 := by
    let _ : DecidableEq ι := Classical.decEq ι
    rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      show m i₀ * Usol i₀ = 0 by simp [m, Usol], zero_add,
      Finset.sum_congr rfl fun i hi ↦ show m i * Usol i = (1 / 2 : ℝ) by
        simp [m, Usol, (Finset.mem_erase.mp hi).1],
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, hcard,
      nsmul_eq_mul]; norm_num
  have hYsol : A *ᵥ (Usol - Ubar) + (0 : ℝ) • m = fun i ↦ if i = i₀ then 1 else 0 := by
    ext i; simp only [A, Matrix.one_mulVec, zero_smul, add_zero, Pi.sub_apply, Usol, Ubar]
    split_ifs <;> norm_num
  have hkkt : IsMatrixQPKKT A Ubar m 1 0 1 Usol 0 := by
    refine ⟨fun i ↦ by dsimp [Usol]; split_ifs <;> norm_num, hsum_Usol, fun i ↦ ?_⟩
    rw [hYsol]; by_cases hi : i = i₀ <;> simp [Usol, hi]
  have hinit : @pdasInit ι _ Ubar 0 1 = ⟨Ubar, 0, {i₀}, ∅⟩ := by
    refine PDASState.ext rfl rfl (Finset.ext fun i ↦ ?_) (Finset.ext fun i ↦ ?_) <;>
      simp only [pdasInit, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_le, Ubar] <;>
      by_cases h : i = i₀ <;> simp [h]; norm_num
  have hact_eq : @pdasActiveUpdate ι _ A Ubar m 0 1 Usol 0 = ({i₀}, ∅) := by
    refine Prod.ext (Finset.ext fun i ↦ ?_) (Finset.ext fun i ↦ ?_) <;>
      simp only [pdasActiveUpdate, pdasKKTGrad, hYsol, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_le, A,
        Matrix.one_apply_eq, abs_one, inv_one, one_mul, Usol] <;>
      by_cases h : i = i₀ <;> simp [h]; norm_num
  have hfp := @kkt_implies_pdas_fixed_point ι _ (Classical.decEq ι) A hA Ubar m 1 0 1
    (by norm_num) Usol 0 hkkt
  rw [hact_eq] at hfp
  have hs : @pdasStep ι _ (Classical.decEq ι) A Ubar m 1 0 1 (@pdasInit ι _ Ubar 0 1) =
      @pdasStep ι _ (Classical.decEq ι) A Ubar m 1 0 1 ⟨Usol, 0, {i₀}, ∅⟩ := by
    dsimp [pdasStep]; rw [hinit]
  have hr : @pdasResolvedActiveSets ι _ (Classical.decEq ι) m 1 0 1 (@pdasInit ι _ Ubar 0 1) =
      @pdasResolvedActiveSets ι _ (Classical.decEq ι) m 1 0 1 ⟨Usol, 0, {i₀}, ∅⟩ := by
    dsimp [pdasResolvedActiveSets]; rw [hinit]
  rw [show run = (⟨Usol, 0, {i₀}, ∅⟩, true) by
    dsimp only [run, pdasRun, pdasRunLoop]; rw [hs, hr, hfp.2, hfp.1]; simp]
  exact ⟨rfl, rfl, rfl, rfl, rfl, isMatrixQPSol_of_kkt hA.posSemidef hkkt⟩

end NonVacuity

end Papers.arxiv_2611_13588
