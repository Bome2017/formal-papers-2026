module

/- Source paper attribution (adapted work):
P. N. Vabishchevich, "Computational homogenization of unsteady flows in a periodic porous medium",
arXiv:2604.25722 (v1, 2026-04-28), https://arxiv.org/abs/2604.25722v1.
Copyright © 2026 P. N. Vabishchevich. Licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original author or licensor is implied.
See README.md. -/

public import Papers.arxiv_2604_25722.CellStokes
public import PaperLib.Analysis.Matrix.KernelTruncation
public import PaperLib.NumericalAnalysis.TimeIntegration.MemoryLocalization
public import TauCeti.Analysis.Sobolev.W1p.Basic

/-!
# Spectral Permeability Hierarchy and Sobolev Tensor-Gradient Forms

Formalizes the spectral permeability hierarchy, steady-state cell bridge, and kernel truncations
of §3.1 of P. N. Vabishchevich (*"Computational homogenization of unsteady flows in a periodic
porous medium"*, `arXiv:2604.25722v1`), and the `TauCeti.W1p` bilinear forms for §§3.2 and 4.

## Main declarations

- **Spectral permeability & truncations**: `modalOuterMatrix`, `scaledModalOuterMatrix`,
  `cellDynamicPermeability`, `cellSteadyPermeability`, `cellTruncPermeability`,
  `cellTailPermeability`, `cellResidualPermeability`, `cellUnsteadyForcingTensor`,
  `SatisfiesCellSteadyStokes`, `steadyPermeabilityFromCell`,
  `steadyPermeabilityFromCell_eq_cellSteadyPermeability`,
  `setIntegral_Ioi_cellDynamicPermeability_apply`,
  `posDef_cellDynamicPermeability_of_posDef_cellSteadyPermeability`,
  `cellDynamicPermeability_eq_trunc_add_tail`, `cellResidualPermeability_eq_steady_sub_sum`,
  `cellResidualPermeability_add_intervalIntegral_trunc_eq`, `nascentDeltaKernel`,
  `tendsto_setIntegral_Ioi_nascentDeltaKernel_mul`.
- **Sobolev $H^1(\Omega)$ (`TauCeti.W1p`) forms**: `SobolevH1`, `DomainL2Vec`, `DomainL2Scalar`,
  `domainL2Scalar_inner_eq_setIntegral`, `eucMatrixCLM`, `domainL2MatrixCLM`, `sobolevGradCLM`,
  `sobolevGradForm`, `sobolevGradBilin`, `hasDerivAt_sobolevGradForm_self`, `sobolevForcingPairing`,
  `domainL2QuadForm`, `sobolevForcingPairing_le_half_add_inv`,
  `eq_zero_of_forall_inner_value_eq_zero`, `gradient_eq_zero_of_forall_inner_value_eq_zero`,
  `sobolevGradForm_self_eq_zero_of_forall_inner_value_eq_zero`,
  `eq_zero_of_forall_setIntegral_value_mul_eq_zero`,
  `sobolevGradForm_self_eq_zero_of_forall_setIntegral_value_mul_eq_zero`.

## Source correspondence

- `arXiv:2604.25722v1` (`filtrMem.tex`), §3.1: `\label{3.7}`–`\label{3.13}`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2604_25722

open Filter InnerProductSpace Laplacian Matrix MeasureTheory Set TopologicalSpace TauCeti.PDE
open scoped ContDiff ENNReal Gradient InnerProductSpace Topology

/-! ### 1. Spectral Permeability Hierarchy, Steady Cell Bridge, and Truncations -/

section PermeabilityHierarchy
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ
local notation "Vec" => EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
local notation "Sca" => EuclideanSpace ℝ (Fin d) → ℝ
local notation "Cell" => PeriodicPorousCell d
local notation "mCoeff" => cellModalCoeff

/-- Rank-one modal outer tensor $D^k_{ij} = a_i^k a_j^k$ associated with mode $k$. -/
def modalOuterMatrix (a : ℕ → Fin d → ℝ) (k : ℕ) : Mat := Matrix.rankOneOuter (a k)
theorem modalOuterMatrix_def (a : ℕ → Fin d → ℝ) (k : ℕ) :
    modalOuterMatrix a k = Matrix.rankOneOuter (a k) := rfl
@[simp, grind =] theorem modalOuterMatrix_apply (a : ℕ → Fin d → ℝ) (k : ℕ) (i j : Fin d) :
    modalOuterMatrix a k i j = a k i * a k j := Matrix.rankOneOuter_apply _ _ _
/-- Symmetry of the modal outer tensor $D^k$. -/
theorem isSymm_modalOuterMatrix (a : ℕ → Fin d → ℝ) (k : ℕ) : (modalOuterMatrix a k).IsSymm :=
  Matrix.isSymm_rankOneOuter (a k)
/-- Positive semidefiniteness of the modal outer tensor $D^k$. -/
theorem posSemidef_modalOuterMatrix (a : ℕ → Fin d → ℝ) (k : ℕ) :
    (modalOuterMatrix a k).PosSemidef := Matrix.posSemidef_rankOneOuter (a k)
/-- Eigenvalue-scaled modal outer tensor $\widetilde{D}^k_{ij} = a_i^k a_j^k / \lambda_k$. -/
def scaledModalOuterMatrix (a : ℕ → Fin d → ℝ) (lam : ℕ → ℝ) (k : ℕ) : Mat :=
  (1 / lam k) • Matrix.rankOneOuter (a k)
theorem scaledModalOuterMatrix_def (a : ℕ → Fin d → ℝ) (lam : ℕ → ℝ) (k : ℕ) :
    scaledModalOuterMatrix a lam k = (1 / lam k) • Matrix.rankOneOuter (a k) := rfl
@[simp, grind =] theorem scaledModalOuterMatrix_apply (a : ℕ → Fin d → ℝ) (lam : ℕ → ℝ) (k : ℕ)
    (i j : Fin d) : scaledModalOuterMatrix a lam k i j = a k i * a k j / lam k := by
  simp only [scaledModalOuterMatrix_def, Matrix.smul_apply, Matrix.rankOneOuter_apply,
    smul_eq_mul]; ring
/-- Symmetry of $\widetilde{D}^k$. -/
theorem isSymm_scaledModalOuterMatrix (a : ℕ → Fin d → ℝ) (lam : ℕ → ℝ) (k : ℕ) :
    (scaledModalOuterMatrix a lam k).IsSymm := (Matrix.isSymm_rankOneOuter (a k)).smul (1 / lam k)
/-- Positive semidefiniteness of $\widetilde{D}^k$ when $0 \le \lambda_k$. -/
theorem posSemidef_scaledModalOuterMatrix (a : ℕ → Fin d → ℝ) {lam : ℕ → ℝ} {k : ℕ}
    (hlam : 0 ≤ lam k) : (scaledModalOuterMatrix a lam k).PosSemidef :=
  Matrix.posSemidef_smul_rankOneOuter (a k) (one_div_nonneg.mpr hlam)
/-- Exact scaling relation $D^k = \lambda_k \widetilde{D}^k$ whenever $\lambda_k \ne 0$. -/
theorem modalOuterMatrix_eq_smul_scaledModalOuterMatrix (a : ℕ → Fin d → ℝ) {lam : ℕ → ℝ}
    {k : ℕ} (hlam : lam k ≠ 0) : modalOuterMatrix a k = lam k • scaledModalOuterMatrix a lam k := by
  rw [modalOuterMatrix_def, scaledModalOuterMatrix_def, smul_smul, mul_one_div_cancel hlam,
    one_smul]

/-- Spectral dynamic permeability tensor $K(t)$ on a well-formed cell. -/
def cellDynamicPermeability (c : Cell) (hc : c.IsWellFormed) (φ : ℕ → CellL2 c) (lam : ℕ → ℝ)
    (t : ℝ) : Mat := Matrix.expMemoryKernel (mCoeff c hc φ) lam t
theorem cellDynamicPermeability_def (c : Cell) (hc : c.IsWellFormed) (φ : ℕ → CellL2 c)
    (lam : ℕ → ℝ) (t : ℝ) : cellDynamicPermeability c hc φ lam t =
      Matrix.expMemoryKernel (mCoeff c hc φ) lam t := rfl
@[simp, grind =] theorem cellDynamicPermeability_apply (c : Cell) (hc : c.IsWellFormed)
    (φ : ℕ → CellL2 c) (lam : ℕ → ℝ) (t : ℝ) (i j : Fin d) :
    cellDynamicPermeability c hc φ lam t i j = ∑' k,
      mCoeff c hc φ k i * mCoeff c hc φ k j * Real.exp (-lam k * t) :=
  Matrix.expMemoryKernel_apply _ _ _ _ _
/-- Spectral steady-state permeability tensor $\bar{K}$ on a well-formed cell. -/
def cellSteadyPermeability (c : Cell) (hc : c.IsWellFormed) (φ : ℕ → CellL2 c) (lam : ℕ → ℝ) :
    Mat := Matrix.expSteadyTensor (mCoeff c hc φ) lam
theorem cellSteadyPermeability_def (c : Cell) (hc : c.IsWellFormed) (φ : ℕ → CellL2 c)
    (lam : ℕ → ℝ) : cellSteadyPermeability c hc φ lam =
      Matrix.expSteadyTensor (mCoeff c hc φ) lam := rfl
@[simp, grind =] theorem cellSteadyPermeability_apply (c : Cell) (hc : c.IsWellFormed)
    (φ : ℕ → CellL2 c) (lam : ℕ → ℝ) (i j : Fin d) : cellSteadyPermeability c hc φ lam i j =
      ∑' k, mCoeff c hc φ k i * mCoeff c hc φ k j / lam k := Matrix.expSteadyTensor_apply _ _ _ _
/-- Finite $m$-mode truncated dynamic permeability tensor $K^m(t)$. -/
def cellTruncPermeability (c : Cell) (hc : c.IsWellFormed) (φ : ℕ → CellL2 c) (lam : ℕ → ℝ)
    (m : ℕ) (t : ℝ) : Mat := Matrix.expTruncKernel (mCoeff c hc φ) lam m t
theorem cellTruncPermeability_def (c : Cell) (hc : c.IsWellFormed) (φ : ℕ → CellL2 c) (lam : ℕ → ℝ)
    (m : ℕ) (t : ℝ) : cellTruncPermeability c hc φ lam m t =
      Matrix.expTruncKernel (mCoeff c hc φ) lam m t := rfl
@[simp, grind =] theorem cellTruncPermeability_apply (c : Cell) (hc : c.IsWellFormed)
    (φ : ℕ → CellL2 c) (lam : ℕ → ℝ) (m : ℕ) (t : ℝ) (i j : Fin d) :
    cellTruncPermeability c hc φ lam m t i j = ∑ k ∈ Finset.range m,
      mCoeff c hc φ k i * mCoeff c hc φ k j * Real.exp (-lam k * t) :=
  Matrix.expTruncKernel_apply _ _ _ _ _ _
/-- High-frequency spectral tail permeability tensor $\delta K^m(t)$. -/
def cellTailPermeability (c : Cell) (hc : c.IsWellFormed) (φ : ℕ → CellL2 c) (lam : ℕ → ℝ)
    (m : ℕ) (t : ℝ) : Mat := Matrix.expTailKernel (mCoeff c hc φ) lam m t
theorem cellTailPermeability_def (c : Cell) (hc : c.IsWellFormed) (φ : ℕ → CellL2 c) (lam : ℕ → ℝ)
    (m : ℕ) (t : ℝ) : cellTailPermeability c hc φ lam m t =
      Matrix.expTailKernel (mCoeff c hc φ) lam m t := rfl
@[simp, grind =] theorem cellTailPermeability_apply (c : Cell) (hc : c.IsWellFormed)
    (φ : ℕ → CellL2 c) (lam : ℕ → ℝ) (m : ℕ) (t : ℝ) (i j : Fin d) :
    cellTailPermeability c hc φ lam m t i j = ∑' k,
      mCoeff c hc φ (m + k) i * mCoeff c hc φ (m + k) j * Real.exp (-lam (m + k) * t) :=
  Matrix.expTailKernel_apply _ _ _ _ _ _
/-- Residual steady-state permeability tensor $\widetilde{K}^m$. -/
def cellResidualPermeability (c : Cell) (hc : c.IsWellFormed) (φ : ℕ → CellL2 c) (lam : ℕ → ℝ)
    (m : ℕ) : Mat := Matrix.expResidualTensor (mCoeff c hc φ) lam m
theorem cellResidualPermeability_def (c : Cell) (hc : c.IsWellFormed) (φ : ℕ → CellL2 c)
    (lam : ℕ → ℝ) (m : ℕ) : cellResidualPermeability c hc φ lam m =
      Matrix.expResidualTensor (mCoeff c hc φ) lam m := rfl
@[simp, grind =] theorem cellResidualPermeability_apply (c : Cell) (hc : c.IsWellFormed)
    (φ : ℕ → CellL2 c) (lam : ℕ → ℝ) (m : ℕ) (i j : Fin d) :
    cellResidualPermeability c hc φ lam m i j =
      ∑' k, mCoeff c hc φ (m + k) i * mCoeff c hc φ (m + k) j / lam (m + k) :=
  Matrix.expResidualTensor_apply _ _ _ _ _
/-- Unsteady body-force relaxation tensor $\Phi^m(t)$ for constant-force filtration. -/
def cellUnsteadyForcingTensor (c : Cell) (hc : c.IsWellFormed) (φ : ℕ → CellL2 c) (lam : ℕ → ℝ)
    (m : ℕ) (t : ℝ) : Mat := Matrix.expUnsteadyForcingTensor (mCoeff c hc φ) lam m t
theorem cellUnsteadyForcingTensor_def (c : Cell) (hc : c.IsWellFormed) (φ : ℕ → CellL2 c)
    (lam : ℕ → ℝ) (m : ℕ) (t : ℝ) : cellUnsteadyForcingTensor c hc φ lam m t =
      Matrix.expUnsteadyForcingTensor (mCoeff c hc φ) lam m t := rfl
@[simp, grind =] theorem cellUnsteadyForcingTensor_apply (c : Cell) (hc : c.IsWellFormed)
    (φ : ℕ → CellL2 c) (lam : ℕ → ℝ) (m : ℕ) (t : ℝ) (i j : Fin d) :
    cellUnsteadyForcingTensor c hc φ lam m t i j = ∑ k ∈ Finset.range m,
      mCoeff c hc φ k i * mCoeff c hc φ k j * Real.exp (-lam k * t) / lam k :=
  Matrix.expUnsteadyForcingTensor_apply _ _ _ _ _ _

/-- Symmetry of `cellDynamicPermeability` at all times $t \in \mathbb{R}$. -/
theorem isSymm_cellDynamicPermeability (c : Cell) (hc : c.IsWellFormed) (φ : ℕ → CellL2 c)
    (lam : ℕ → ℝ) (t : ℝ) : (cellDynamicPermeability c hc φ lam t).IsSymm :=
  Matrix.isSymm_expMemoryKernel _ _ _
/-- Positive semidefiniteness of `cellDynamicPermeability` for $t \ge 0$ and monotone spectrum. -/
theorem posSemidef_cellDynamicPermeability {c : Cell} (hc : c.IsWellFormed) {φ : ℕ → CellL2 c}
    (hφ : Orthonormal ℝ φ) {lam : ℕ → ℝ} (hmono : Monotone lam) {t : ℝ} (ht : 0 ≤ t) :
    (cellDynamicPermeability c hc φ lam t).PosSemidef :=
  Matrix.posSemidef_expMemoryKernel_of_monotone (summable_sq_cellModalCoeff hc hφ) hmono ht
/-- Porosity-sharpened exponential decay $|K_{ij}(t)| \le |Y_f| e^{-\lambda_0 t}$ for $t \ge 0$. -/
theorem abs_cellDynamicPermeability_apply_le_mul_volume {c : Cell} (hc : c.IsWellFormed)
    {φ : ℕ → CellL2 c} (hφ : Orthonormal ℝ φ) {lam : ℕ → ℝ} (hmono : Monotone lam)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin d) : |cellDynamicPermeability c hc φ lam t i j| ≤
      Real.exp (-lam 0 * t) * (volume (c.fluidPart : Set Euc)).toReal := by
  have hbase := Matrix.abs_expMemoryKernel_apply_le_of_monotone
    (summable_sq_cellModalCoeff hc hφ) hmono ht i j
  have hsum := add_le_add (tsum_sq_cellModalCoeff_le hc hφ i) (tsum_sq_cellModalCoeff_le hc hφ j)
  rw [cellDynamicPermeability_def]
  exact hbase.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring))
/-- Entrywise exponential decay bound $|K_{ij}(t)| \le e^{-\lambda_0 t}$ for $t \ge 0$. -/
theorem abs_cellDynamicPermeability_apply_le {c : Cell} (hc : c.IsWellFormed) {φ : ℕ → CellL2 c}
    (hφ : Orthonormal ℝ φ) {lam : ℕ → ℝ} (hmono : Monotone lam) {t : ℝ} (ht : 0 ≤ t) (i j : Fin d) :
    |cellDynamicPermeability c hc φ lam t i j| ≤ Real.exp (-lam 0 * t) :=
  (abs_cellDynamicPermeability_apply_le_mul_volume hc hφ hmono ht i j).trans
    (mul_le_of_le_one_right (Real.exp_pos _).le (toReal_volume_fluidPart_le_one hc))
/-- Symmetry of the steady-state permeability tensor $\bar{K}$. -/
theorem isSymm_cellSteadyPermeability (c : Cell) (hc : c.IsWellFormed) (φ : ℕ → CellL2 c)
    (lam : ℕ → ℝ) : (cellSteadyPermeability c hc φ lam).IsSymm := Matrix.isSymm_expSteadyTensor _ _
/-- Positive semidefiniteness of $\bar{K}$ for monotone eigenvalues with $\lambda_0 > 0$. -/
theorem posSemidef_cellSteadyPermeability {c : Cell} (hc : c.IsWellFormed) {φ : ℕ → CellL2 c}
    (hφ : Orthonormal ℝ φ) {lam : ℕ → ℝ} (hlam₀ : 0 < lam 0) (hmono : Monotone lam) :
    (cellSteadyPermeability c hc φ lam).PosSemidef :=
  Matrix.posSemidef_expSteadyTensor_of_monotone (summable_sq_cellModalCoeff hc hφ) hlam₀ hmono

/-- Classical steady-state cell Stokes problem on $Y_f$ for the $j$-th unit coordinate force. -/
def SatisfiesCellSteadyStokes (cell : Cell) (j : Fin d) (w0 : Vec) (π0 : Sca) : Prop :=
  (∀ y ∈ cell.fluidPart, ContDiffAt ℝ 2 w0 y ∧ DifferentiableAt ℝ π0 y ∧
    -Δ w0 y + ∇ π0 y = EuclideanSpace.single j 1 ∧ pointwiseDiv w0 y = 0) ∧
  (∀ y ∈ cell.interface, w0 y = 0) ∧ IsUnitPeriodic w0
@[grind =] theorem satisfiesCellSteadyStokes_iff {cell : Cell} {j : Fin d} {w0 : Vec} {π0 : Sca} :
    SatisfiesCellSteadyStokes cell j w0 π0 ↔
      (∀ y ∈ cell.fluidPart, ContDiffAt ℝ 2 w0 y ∧ DifferentiableAt ℝ π0 y ∧
        -Δ w0 y + ∇ π0 y = EuclideanSpace.single j 1 ∧ pointwiseDiv w0 y = 0) ∧
      (∀ y ∈ cell.interface, w0 y = 0) ∧ IsUnitPeriodic w0 := Iff.rfl

/-- Steady-state permeability tensor obtained by cell-averaging steady velocity fields $w^0_j$. -/
def steadyPermeabilityFromCell (cell : Cell) (w0 : Fin d → Vec) : Mat :=
  Matrix.of fun i j ↦ ∫ y in (cell.fluidPart : Set Euc), ⟪w0 j y, EuclideanSpace.single i 1⟫_ℝ
theorem steadyPermeabilityFromCell_def (cell : Cell) (w0 : Fin d → Vec) :
    steadyPermeabilityFromCell cell w0 = Matrix.of fun i j ↦
      ∫ y in (cell.fluidPart : Set Euc), ⟪w0 j y, EuclideanSpace.single i 1⟫_ℝ := rfl
@[simp, grind =] theorem steadyPermeabilityFromCell_apply (cell : Cell) (w0 : Fin d → Vec)
    (i j : Fin d) : steadyPermeabilityFromCell cell w0 i j =
      ∫ y in (cell.fluidPart : Set Euc), ⟪w0 j y, EuclideanSpace.single i 1⟫_ℝ := rfl

private lemma hasSum_orthonormal_of_mem_closure_span {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : ℕ → H} (hφ : Orthonormal ℝ φ) {w : H}
    (hw : w ∈ (Submodule.span ℝ (Set.range φ)).topologicalClosure) :
    HasSum (fun k ↦ ⟪φ k, w⟫_ℝ • φ k) w := by
  let K : Submodule ℝ H := (Submodule.span ℝ (Set.range φ)).topologicalClosure
  have hK_comp : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let φK : ℕ → K := fun k ↦
    ⟨φ k, Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self k))⟩
  have hφK : Orthonormal ℝ φK := K.subtypeₗᵢ.orthonormal_comp_iff.mp hφ
  have horth : (Submodule.span ℝ (Set.range φK))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro z hz
    have hz_range : ∀ u ∈ Set.range φ, ⟪u, (z : H)⟫_ℝ = 0 := by
      rintro _ ⟨k, rfl⟩; exact hz (φK k) (Submodule.subset_span (Set.mem_range_self k))
    have hz_span : (z : H) ∈ (Submodule.span ℝ (Set.range φ))ᗮ :=
      (Submodule.mem_orthogonal _ _).mpr fun u hu ↦ Submodule.span_induction
        (fun x hx ↦ hz_range x hx) (by simp) (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx,
          hy, add_zero]) (fun _ _ _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hu
    have hzK : (z : H) ∈ Kᗮ := by rwa [Submodule.orthogonal_closure]
    exact Subtype.ext (inner_self_eq_zero.mp (hzK z.1 z.2))
  let b : HilbertBasis ℕ ℝ K := HilbertBasis.mkOfOrthogonalEqBot hφK horth
  have hb_coe : (b : ℕ → K) = φK := HilbertBasis.coe_mkOfOrthogonalEqBot hφK horth
  simpa only [HilbertBasis.repr_apply_apply, hb_coe, Submodule.coe_subtypeL, Submodule.coe_subtype,
    Submodule.coe_inner, Submodule.coe_smul_of_tower] using (b.hasSum_repr ⟨w, hw⟩).mapL K.subtypeL

/-- Hilbert-space spectral bridge: if $w_0(j) \in L^2(Y_f)$ lies in the closed span of $\varphi_k$
and satisfies $\lambda_k \langle \varphi_k, w_0(j) \rangle_{L^2(Y_f)} = a_j^k$ ($\lambda_k \ne 0$),
then cell-averaging $w_0$ agrees with `cellSteadyPermeability`. -/
theorem steadyPermeabilityFromCell_eq_cellSteadyPermeability {c : Cell} (hc : c.IsWellFormed)
    {φ : ℕ → CellL2 c} (hφ : Orthonormal ℝ φ) {lam : ℕ → ℝ} (hlam : ∀ k, lam k ≠ 0)
    (w0 : Fin d → CellL2 c)
    (hw0_mem : ∀ j, w0 j ∈ (Submodule.span ℝ (Set.range φ)).topologicalClosure)
    (hw0_mode : ∀ j k, lam k * ⟪φ k, w0 j⟫_ℝ = mCoeff c hc φ k j) :
    steadyPermeabilityFromCell c (fun j ↦ w0 j) = cellSteadyPermeability c hc φ lam := by
  ext i j; rw [steadyPermeabilityFromCell_apply, ← inner_cellBasisL2_right_eq_setIntegral c hc i,
    real_inner_comm, cellSteadyPermeability_apply, ← innerSL_apply_apply ℝ]
  have hsum := (hasSum_orthonormal_of_mem_closure_span hφ (hw0_mem j)).mapL
    (innerSL ℝ (cellBasisL2 c hc i))
  rw [← hsum.tsum_eq]; refine tsum_congr fun k ↦ ?_
  have hcoeff : ⟪φ k, w0 j⟫_ℝ = mCoeff c hc φ k j / lam k :=
    eq_div_of_mul_eq (hlam k) (by rw [mul_comm]; exact hw0_mode j k)
  rw [map_smul, innerSL_apply_apply, smul_eq_mul, hcoeff, ← cellModalCoeff_apply]; ring
/-- Half-line integrability of $t \mapsto K_{ij}(t)$ on $(0, \infty)$ for $\lambda_0 > 0$. -/
theorem integrableOn_cellDynamicPermeability_apply_Ioi {c : Cell} (hc : c.IsWellFormed)
    {φ : ℕ → CellL2 c} (hφ : Orthonormal ℝ φ) {lam : ℕ → ℝ} (hlam₀ : 0 < lam 0)
    (hmono : Monotone lam) (i j : Fin d) :
    IntegrableOn (fun t ↦ cellDynamicPermeability c hc φ lam t i j) (Ioi (0 : ℝ)) :=
  Matrix.integrableOn_expMemoryKernel_apply_Ioi (summable_sq_cellModalCoeff hc hφ) hlam₀
    (fun k ↦ hmono (Nat.zero_le k)) i j
/-- Exact half-line integral identity $\int_0^\infty K_{ij}(t)\,dt = \bar{K}_{ij}$. -/
theorem setIntegral_Ioi_cellDynamicPermeability_apply {c : Cell} (hc : c.IsWellFormed)
    {φ : ℕ → CellL2 c} (hφ : Orthonormal ℝ φ) {lam : ℕ → ℝ} (hlam₀ : 0 < lam 0)
    (hmono : Monotone lam) (i j : Fin d) :
    (∫ t in Ioi (0 : ℝ), cellDynamicPermeability c hc φ lam t i j) =
      cellSteadyPermeability c hc φ lam i j :=
  Matrix.setIntegral_Ioi_expMemoryKernel_apply_of_monotone
    (summable_sq_cellModalCoeff hc hφ) hlam₀ hmono i j
/-- Strict positive-definiteness transfer from $\bar{K}$ to $K(t)$ for all $t \ge 0$. -/
theorem posDef_cellDynamicPermeability_of_posDef_cellSteadyPermeability {c : Cell}
    (hc : c.IsWellFormed) {φ : ℕ → CellL2 c} (hφ : Orthonormal ℝ φ) {lam : ℕ → ℝ}
    (hlam₀ : 0 < lam 0) (hmono : Monotone lam)
    (hKbar : (cellSteadyPermeability c hc φ lam).PosDef) {t : ℝ} (ht : 0 ≤ t) :
    (cellDynamicPermeability c hc φ lam t).PosDef :=
  Matrix.posDef_expMemoryKernel_of_posDef_expSteadyTensor_of_monotone
    (summable_sq_cellModalCoeff hc hφ) hlam₀ hmono hKbar ht
/-- Exact decomposition $K(t) = K^m(t) + \delta K^m(t)$ for $t \ge 0$. -/
theorem cellDynamicPermeability_eq_trunc_add_tail {c : Cell} (hc : c.IsWellFormed)
    {φ : ℕ → CellL2 c} (hφ : Orthonormal ℝ φ) {lam : ℕ → ℝ} (hmono : Monotone lam)
    (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : cellDynamicPermeability c hc φ lam t =
      cellTruncPermeability c hc φ lam m t + cellTailPermeability c hc φ lam m t :=
  Matrix.expMemoryKernel_eq_trunc_add_tail (summable_sq_cellModalCoeff hc hφ)
    (fun k ↦ hmono (Nat.zero_le k)) m ht
/-- Finite-mode subtraction $\widetilde{K}^m = \bar{K} - \sum_{k=0}^{m-1} (1 / \lambda_k) D^k$. -/
theorem cellResidualPermeability_eq_steady_sub_sum {c : Cell} (hc : c.IsWellFormed)
    {φ : ℕ → CellL2 c} (hφ : Orthonormal ℝ φ) {lam : ℕ → ℝ} (hlam₀ : 0 < lam 0)
    (hmono : Monotone lam) (m : ℕ) : cellResidualPermeability c hc φ lam m =
      cellSteadyPermeability c hc φ lam -
        ∑ k ∈ Finset.range m, (1 / lam k) • Matrix.rankOneOuter (mCoeff c hc φ k) :=
  Matrix.expResidualTensor_eq_steady_sub_sum (summable_sq_cellModalCoeff hc hφ) hlam₀
    (fun k ↦ hmono (Nat.zero_le k)) m
/-- Reformulation of `cellResidualPermeability_eq_steady_sub_sum` via `scaledModalOuterMatrix`. -/
theorem cellResidualPermeability_eq_steady_sub_sum_scaledModal {c : Cell} (hc : c.IsWellFormed)
    {φ : ℕ → CellL2 c} (hφ : Orthonormal ℝ φ) {lam : ℕ → ℝ} (hlam₀ : 0 < lam 0)
    (hmono : Monotone lam) (m : ℕ) : cellResidualPermeability c hc φ lam m =
      cellSteadyPermeability c hc φ lam -
        ∑ k ∈ Finset.range m, scaledModalOuterMatrix (mCoeff c hc φ) lam k :=
  cellResidualPermeability_eq_steady_sub_sum hc hφ hlam₀ hmono m
/-- Symmetry of the $m$-mode truncated permeability tensor $K^m(t)$. -/
theorem isSymm_cellTruncPermeability (c : Cell) (hc : c.IsWellFormed) (φ : ℕ → CellL2 c)
    (lam : ℕ → ℝ) (m : ℕ) (t : ℝ) : (cellTruncPermeability c hc φ lam m t).IsSymm :=
  Matrix.isSymm_expTruncKernel _ _ _ _
/-- Positive semidefiniteness of the $m$-mode truncated permeability tensor $K^m(t)$. -/
theorem posSemidef_cellTruncPermeability (c : Cell) (hc : c.IsWellFormed) (φ : ℕ → CellL2 c)
    (lam : ℕ → ℝ) (m : ℕ) (t : ℝ) : (cellTruncPermeability c hc φ lam m t).PosSemidef :=
  Matrix.posSemidef_expTruncKernel _ _ _ _
/-- Symmetry of the spectral tail permeability tensor $\delta K^m(t)$. -/
theorem isSymm_cellTailPermeability (c : Cell) (hc : c.IsWellFormed) (φ : ℕ → CellL2 c)
    (lam : ℕ → ℝ) (m : ℕ) (t : ℝ) : (cellTailPermeability c hc φ lam m t).IsSymm :=
  Matrix.isSymm_expTailKernel _ _ _ _
/-- Positive semidefiniteness of $\delta K^m(t)$ for $t \ge 0$. -/
theorem posSemidef_cellTailPermeability {c : Cell} (hc : c.IsWellFormed) {φ : ℕ → CellL2 c}
    (hφ : Orthonormal ℝ φ) {lam : ℕ → ℝ} (hmono : Monotone lam) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (cellTailPermeability c hc φ lam m t).PosSemidef :=
  Matrix.posSemidef_expTailKernel (summable_sq_cellModalCoeff hc hφ)
    (fun k ↦ hmono (Nat.zero_le k)) m ht
/-- Symmetry of the residual permeability tensor $\widetilde{K}^m$. -/
theorem isSymm_cellResidualPermeability (c : Cell) (hc : c.IsWellFormed) (φ : ℕ → CellL2 c)
    (lam : ℕ → ℝ) (m : ℕ) : (cellResidualPermeability c hc φ lam m).IsSymm :=
  Matrix.isSymm_expResidualTensor _ _ _
/-- Positive semidefiniteness of $\widetilde{K}^m$ for monotone eigenvalues with $\lambda_0 > 0$. -/
theorem posSemidef_cellResidualPermeability {c : Cell} (hc : c.IsWellFormed) {φ : ℕ → CellL2 c}
    (hφ : Orthonormal ℝ φ) {lam : ℕ → ℝ} (hlam₀ : 0 < lam 0) (hmono : Monotone lam) (m : ℕ) :
    (cellResidualPermeability c hc φ lam m).PosSemidef :=
  Matrix.posSemidef_expResidualTensor (summable_sq_cellModalCoeff hc hφ) hlam₀
    (fun k ↦ hmono (Nat.zero_le k)) m
/-- Exact convolution identity $\widetilde{K}^m + \int_0^t K^m(t - s)\,ds = \bar{K} - \Phi^m(t)$. -/
theorem cellResidualPermeability_add_intervalIntegral_trunc_eq {c : Cell} (hc : c.IsWellFormed)
    {φ : ℕ → CellL2 c} (hφ : Orthonormal ℝ φ) {lam : ℕ → ℝ} (hlam₀ : 0 < lam 0)
    (hmono : Monotone lam) (m : ℕ) (t : ℝ) : cellResidualPermeability c hc φ lam m +
      Matrix.of (fun i j ↦ ∫ s in (0 : ℝ)..t, cellTruncPermeability c hc φ lam m (t - s) i j) =
      cellSteadyPermeability c hc φ lam - cellUnsteadyForcingTensor c hc φ lam m t :=
  Matrix.residual_add_intervalIntegral_trunc_eq (summable_sq_cellModalCoeff hc hφ) hlam₀
    (fun k ↦ hmono (Nat.zero_le k)) m t
/-- Causal nascent-delta profile $s_\lambda(t) = \lambda e^{-\lambda t}$ on $[0, \infty)$. -/
def nascentDeltaKernel (lam t : ℝ) : ℝ := if 0 ≤ t then lam * Real.exp (-lam * t) else 0
theorem nascentDeltaKernel_def (lam t : ℝ) :
    nascentDeltaKernel lam t = if 0 ≤ t then lam * Real.exp (-lam * t) else 0 := rfl
@[simp, grind =] theorem nascentDeltaKernel_of_nonneg (lam : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    nascentDeltaKernel lam t = lam * Real.exp (-lam * t) := by simp [nascentDeltaKernel_def, ht]
@[simp, grind =] theorem nascentDeltaKernel_of_lt_zero (lam : ℝ) {t : ℝ} (ht : t < 0) :
    nascentDeltaKernel lam t = 0 := by simp [nascentDeltaKernel_def, not_le.mpr ht]
/-- Unit-mass normalization $\int_0^\infty s_\lambda(t)\,dt = 1$ for $\lambda > 0$. -/
theorem setIntegral_Ioi_nascentDeltaKernel {lam : ℝ} (hlam : 0 < lam) :
    ∫ t in Ioi (0 : ℝ), nascentDeltaKernel lam t = 1 := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ nascentDeltaKernel_of_nonneg lam ht.le,
    Matrix.setIntegral_Ioi_mul_exp_neg_mul hlam]
/-- Nascent-delta convergence $\int_0^\infty s_\lambda(t) \psi(t)\,dt \to \psi(0)$ as
$\lambda \to +\infty$ for any continuous $\psi$ bounded on $(0, \infty)$. -/
theorem tendsto_setIntegral_Ioi_nascentDeltaKernel_mul {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    {M : ℝ} (hψ_bdd : ∀ t, 0 < t → |ψ t| ≤ M) :
    Tendsto (fun lam ↦ ∫ t in Ioi (0 : ℝ), nascentDeltaKernel lam t * ψ t) atTop (𝓝 (ψ 0)) := by
  have hcongr : (fun lam ↦ ∫ t in Ioi (0 : ℝ), nascentDeltaKernel lam t * ψ t) =
      fun lam ↦ ∫ t in Ioi (0 : ℝ), lam * Real.exp (-lam * t) * ψ t := funext fun _ ↦
    setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ by rw [nascentDeltaKernel_of_nonneg _ ht.le]
  rw [hcongr]; exact Matrix.tendsto_setIntegral_Ioi_mul_exp_neg_mul hψ_cont hψ_bdd
end PermeabilityHierarchy

/-! ### 2. Sobolev $H^1(\Omega)$ (`TauCeti.W1p`) Tensor-Gradient Forms -/

section SobolevTensorForms
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ
local notation "Dom" => Opens (EuclideanSpace ℝ (Fin d))
/-- First-order scalar Hilbert–Sobolev space $H^1(\Omega) = W^{1, 2}(\Omega)$ on $\Omega$. -/
abbrev SobolevH1 (Omega : Dom) := TauCeti.W1p volume Omega 2
/-- Hilbert space $L^2(\Omega; \mathbb{R}^d)$ of square-integrable vector fields on $\Omega$. -/
abbrev DomainL2Vec (Omega : Dom) := Lp Euc 2 (volume.restrict (Omega : Set Euc))
/-- Hilbert space $L^2(\Omega)$ of square-integrable scalar fields on $\Omega$. -/
abbrev DomainL2Scalar (Omega : Dom) := Lp ℝ 2 (volume.restrict (Omega : Set Euc))
/-- Set-integral representation of the inner product on `DomainL2Scalar Ω`. -/
theorem domainL2Scalar_inner_eq_setIntegral (Ω : Dom) (u v : DomainL2Scalar Ω) :
    ⟪u, v⟫_ℝ = ∫ x in (Ω : Set Euc), u x * v x := by
  rw [L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [mul_comm])
local notation "H1" => SobolevH1
local notation "L2V" => DomainL2Vec
/-- Continuous linear endomorphism $v \mapsto K v$ induced by $K \in \mathbb{R}^{d \times d}$. -/
def eucMatrixCLM (K : Mat) : Euc →L[ℝ] Euc := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) K
theorem eucMatrixCLM_def (K : Mat) :
    eucMatrixCLM K = Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) K := rfl
@[simp, grind =] theorem eucMatrixCLM_apply (K : Mat) (v : Euc) :
    eucMatrixCLM K v = WithLp.toLp 2 (K *ᵥ v.ofLp) := by
  simp [eucMatrixCLM_def, Matrix.toLpLin_apply]
/-- Continuous linear endomorphism on $L^2(\Omega; \mathbb{R}^d)$ acting pointwise a.e. by $K$. -/
def domainL2MatrixCLM (Ω : Dom) (K : Mat) : L2V Ω →L[ℝ] L2V Ω :=
  (eucMatrixCLM K).compLpL 2 (volume.restrict (Ω : Set Euc))
theorem domainL2MatrixCLM_def (Ω : Dom) (K : Mat) :
    domainL2MatrixCLM Ω K = (eucMatrixCLM K).compLpL 2 (volume.restrict (Ω : Set Euc)) := rfl
/-- Almost-everywhere evaluation of `domainL2MatrixCLM` on $\Omega$. -/
theorem coeFn_domainL2MatrixCLM (Ω : Dom) (K : Mat) (g : L2V Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set Euc),
      domainL2MatrixCLM Ω K g x = WithLp.toLp 2 (K *ᵥ (g x).ofLp) := by
  filter_upwards [(eucMatrixCLM K).coeFn_compLpL g] with x hx
  rw [domainL2MatrixCLM_def, hx, eucMatrixCLM_apply]
@[simp, grind =] theorem domainL2MatrixCLM_smul (Ω : Dom) (c : ℝ) (K : Mat) :
    domainL2MatrixCLM Ω (c • K) = c • domainL2MatrixCLM Ω K := by
  simp only [domainL2MatrixCLM_def, eucMatrixCLM_def, map_smul, ContinuousLinearMap.smul_compLpL]
@[simp, grind =] theorem domainL2MatrixCLM_zero (Ω : Dom) : domainL2MatrixCLM Ω (0 : Mat) = 0 := by
  simpa only [zero_smul] using domainL2MatrixCLM_smul Ω 0 0
@[simp, grind =] theorem domainL2MatrixCLM_add (Ω : Dom) (K₁ K₂ : Mat) :
    domainL2MatrixCLM Ω (K₁ + K₂) = domainL2MatrixCLM Ω K₁ + domainL2MatrixCLM Ω K₂ := by
  simp only [domainL2MatrixCLM_def, eucMatrixCLM_def, map_add, ContinuousLinearMap.add_compLpL]
@[simp, grind =] theorem domainL2MatrixCLM_sub (Ω : Dom) (K₁ K₂ : Mat) :
    domainL2MatrixCLM Ω (K₁ - K₂) = domainL2MatrixCLM Ω K₁ - domainL2MatrixCLM Ω K₂ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ K₂, domainL2MatrixCLM_add, domainL2MatrixCLM_smul,
    neg_one_smul, sub_eq_add_neg]

/-- Continuous bilinear tensor-gradient form on $H^1(\Omega)$. -/
def sobolevGradCLM (Ω : Dom) (K : Mat) : H1 Ω →L[ℝ] H1 Ω →L[ℝ] ℝ :=
  (innerSL ℝ (E := L2V Ω)).bilinearComp
    ((domainL2MatrixCLM Ω K).comp TauCeti.W1p.gradientL) TauCeti.W1p.gradientL
theorem sobolevGradCLM_def (Ω : Dom) (K : Mat) : sobolevGradCLM Ω K =
    (innerSL ℝ (E := L2V Ω)).bilinearComp
      ((domainL2MatrixCLM Ω K).comp TauCeti.W1p.gradientL) TauCeti.W1p.gradientL := rfl
/-- Hilbert-space inner-product characterization of `sobolevGradCLM`. -/
theorem sobolevGradCLM_apply_eq_inner (Ω : Dom) (K : Mat) (u v : H1 Ω) : sobolevGradCLM Ω K u v =
    ⟪domainL2MatrixCLM Ω K (TauCeti.W1p.gradient u), TauCeti.W1p.gradient v⟫_ℝ := by
  simp [sobolevGradCLM_def]
/-- Set-integral formula for `sobolevGradCLM`. -/
theorem sobolevGradCLM_apply (Ω : Dom) (K : Mat) (u v : H1 Ω) :
    sobolevGradCLM Ω K u v = ∫ x in (Ω : Set Euc),
      ⟪WithLp.toLp 2 (K *ᵥ (TauCeti.W1p.gradient u x).ofLp), TauCeti.W1p.gradient v x⟫_ℝ := by
  rw [sobolevGradCLM_apply_eq_inner, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_domainL2MatrixCLM Ω K (TauCeti.W1p.gradient u)] with x hx; rw [hx]

/-- Tensor-gradient bilinear pairing $(K \nabla u, \nabla v)_{L^2(\Omega)}$ on $H^1(\Omega)$. -/
def sobolevGradForm (Ω : Dom) (K : Mat) (u v : H1 Ω) : ℝ :=
  ⟪domainL2MatrixCLM Ω K (TauCeti.W1p.gradient u), TauCeti.W1p.gradient v⟫_ℝ
theorem sobolevGradForm_def (Ω : Dom) (K : Mat) (u v : H1 Ω) : sobolevGradForm Ω K u v =
    ⟪domainL2MatrixCLM Ω K (TauCeti.W1p.gradient u), TauCeti.W1p.gradient v⟫_ℝ := rfl
/-- Coincidence of `sobolevGradForm` and `sobolevGradCLM` on every pair $(u, v) \in H^1(\Omega)$. -/
theorem sobolevGradForm_eq_clm (Ω : Dom) (K : Mat) (u v : H1 Ω) :
    sobolevGradForm Ω K u v = sobolevGradCLM Ω K u v :=
  (sobolevGradCLM_apply_eq_inner Ω K u v).symm
/-- Hilbert-space inner-product characterization of `sobolevGradForm`. -/
theorem sobolevGradForm_eq_inner (Ω : Dom) (K : Mat) (u v : H1 Ω) : sobolevGradForm Ω K u v =
    ⟪domainL2MatrixCLM Ω K (TauCeti.W1p.gradient u), TauCeti.W1p.gradient v⟫_ℝ := rfl
/-- Set-integral formula for `sobolevGradForm`. -/
theorem sobolevGradForm_apply (Ω : Dom) (K : Mat) (u v : H1 Ω) :
    sobolevGradForm Ω K u v = ∫ x in (Ω : Set Euc),
      ⟪WithLp.toLp 2 (K *ᵥ (TauCeti.W1p.gradient u x).ofLp), TauCeti.W1p.gradient v x⟫_ℝ := by
  rw [sobolevGradForm_eq_clm, sobolevGradCLM_apply]
/-- Left-zero evaluation of `sobolevGradForm`. -/
@[simp, grind =] theorem sobolevGradForm_zero_left (Ω : Dom) (K : Mat) (v : H1 Ω) :
    sobolevGradForm Ω K 0 v = 0 := by
  rw [sobolevGradForm_def, ← TauCeti.W1p.gradientL_apply, map_zero, map_zero, inner_zero_left]
/-- Right-zero evaluation of `sobolevGradForm`. -/
@[simp, grind =] theorem sobolevGradForm_zero_right (Ω : Dom) (K : Mat) (u : H1 Ω) :
    sobolevGradForm Ω K u 0 = 0 := by
  rw [sobolevGradForm_def, ← TauCeti.W1p.gradientL_apply 0, map_zero, inner_zero_right]
/-- Left additivity of `sobolevGradForm`. -/
theorem sobolevGradForm_add_left (Ω : Dom) (K : Mat) (u₁ u₂ v : H1 Ω) :
    sobolevGradForm Ω K (u₁ + u₂) v = sobolevGradForm Ω K u₁ v + sobolevGradForm Ω K u₂ v := by
  rw [sobolevGradForm_def, sobolevGradForm_def, sobolevGradForm_def,
    ← TauCeti.W1p.gradientL_apply (u₁ + u₂), map_add, map_add, inner_add_left,
    TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]
/-- Left subtractivity of `sobolevGradForm`. -/
theorem sobolevGradForm_sub_left (Ω : Dom) (K : Mat) (u₁ u₂ v : H1 Ω) :
    sobolevGradForm Ω K (u₁ - u₂) v = sobolevGradForm Ω K u₁ v - sobolevGradForm Ω K u₂ v := by
  rw [sobolevGradForm_def, sobolevGradForm_def, sobolevGradForm_def,
    ← TauCeti.W1p.gradientL_apply (u₁ - u₂), map_sub, map_sub, inner_sub_left,
    TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]
/-- Left scalar linearity of `sobolevGradForm`. -/
theorem sobolevGradForm_smul_left (Ω : Dom) (K : Mat) (c : ℝ) (u v : H1 Ω) :
    sobolevGradForm Ω K (c • u) v = c * sobolevGradForm Ω K u v := by
  rw [sobolevGradForm_def, sobolevGradForm_def, ← TauCeti.W1p.gradientL_apply (c • u),
    map_smul, map_smul, real_inner_smul_left, TauCeti.W1p.gradientL_apply]
/-- Right additivity of `sobolevGradForm`. -/
theorem sobolevGradForm_add_right (Ω : Dom) (K : Mat) (u v₁ v₂ : H1 Ω) :
    sobolevGradForm Ω K u (v₁ + v₂) = sobolevGradForm Ω K u v₁ + sobolevGradForm Ω K u v₂ := by
  rw [sobolevGradForm_def, sobolevGradForm_def, sobolevGradForm_def,
    ← TauCeti.W1p.gradientL_apply (v₁ + v₂), map_add, inner_add_right,
    TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]
/-- Right subtractivity of `sobolevGradForm`. -/
theorem sobolevGradForm_sub_right (Ω : Dom) (K : Mat) (u v₁ v₂ : H1 Ω) :
    sobolevGradForm Ω K u (v₁ - v₂) = sobolevGradForm Ω K u v₁ - sobolevGradForm Ω K u v₂ := by
  rw [sobolevGradForm_def, sobolevGradForm_def, sobolevGradForm_def,
    ← TauCeti.W1p.gradientL_apply (v₁ - v₂), map_sub, inner_sub_right,
    TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]
/-- Right scalar linearity of `sobolevGradForm`. -/
theorem sobolevGradForm_smul_right (Ω : Dom) (K : Mat) (c : ℝ) (u v : H1 Ω) :
    sobolevGradForm Ω K u (c • v) = c * sobolevGradForm Ω K u v := by
  rw [sobolevGradForm_def, sobolevGradForm_def, ← TauCeti.W1p.gradientL_apply (c • v),
    map_smul, real_inner_smul_right, TauCeti.W1p.gradientL_apply]
/-- Scalar homogeneity of `sobolevGradForm` in the permeability matrix $K$. -/
theorem sobolevGradForm_smul (Ω : Dom) (c : ℝ) (K : Mat) (u v : H1 Ω) :
    sobolevGradForm Ω (c • K) u v = c * sobolevGradForm Ω K u v := by
  simp only [sobolevGradForm_def, domainL2MatrixCLM_smul, smul_apply, real_inner_smul_left]
/-- Additivity of `sobolevGradForm` in the permeability matrix $K$. -/
theorem sobolevGradForm_add (Ω : Dom) (K₁ K₂ : Mat) (u v : H1 Ω) :
    sobolevGradForm Ω (K₁ + K₂) u v = sobolevGradForm Ω K₁ u v + sobolevGradForm Ω K₂ u v := by
  simp only [sobolevGradForm_def, domainL2MatrixCLM_add, add_apply, inner_add_left]
/-- Subtractivity of `sobolevGradForm` in the permeability matrix $K$. -/
theorem sobolevGradForm_sub (Ω : Dom) (K₁ K₂ : Mat) (u v : H1 Ω) :
    sobolevGradForm Ω (K₁ - K₂) u v = sobolevGradForm Ω K₁ u v - sobolevGradForm Ω K₂ u v := by
  simp only [sobolevGradForm_def, domainL2MatrixCLM_sub, sub_apply, inner_sub_left]
/-- Algebraic bilinear map packaging `sobolevGradForm` on $H^1(\Omega)$. -/
def sobolevGradBilin (Ω : Dom) (K : Mat) : H1 Ω →ₗ[ℝ] H1 Ω →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ sobolevGradForm Ω K u v
      map_add' := fun v₁ v₂ ↦ sobolevGradForm_add_right Ω K u v₁ v₂
      map_smul' := fun c v ↦ by
        simpa only [RingHom.id_apply, smul_eq_mul] using sobolevGradForm_smul_right Ω K c u v }
  map_add' u₁ u₂ := by ext v; exact sobolevGradForm_add_left Ω K u₁ u₂ v
  map_smul' c u := by
    ext v
    change sobolevGradForm Ω K (c • u) v = c * sobolevGradForm Ω K u v
    exact sobolevGradForm_smul_left Ω K c u v
@[simp, grind =] theorem sobolevGradBilin_apply (Ω : Dom) (K : Mat) (u v : H1 Ω) :
    sobolevGradBilin Ω K u v = sobolevGradForm Ω K u v := rfl
@[simp, grind =] theorem sobolevGradBilin_smul (Ω : Dom) (c : ℝ) (K : Mat) :
    sobolevGradBilin Ω (c • K) = c • sobolevGradBilin Ω K := by
  ext u v
  simpa only [LinearMap.smul_apply, smul_eq_mul, sobolevGradBilin_apply] using
    sobolevGradForm_smul Ω c K u v
private lemma inner_eucMatrix_symm {K : Mat} (hK : K.IsSymm) (x y : Euc) :
    ⟪WithLp.toLp 2 (K *ᵥ x.ofLp), y⟫_ℝ = ⟪WithLp.toLp 2 (K *ᵥ y.ofLp), x⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_comm y.ofLp, dotProduct_mulVec, ← mulVec_transpose, hK.eq]
/-- Symmetry of `sobolevGradForm` whenever $K$ is symmetric. -/
theorem sobolevGradForm_symm (Ω : Dom) {K : Mat} (hK : K.IsSymm) (u v : H1 Ω) :
    sobolevGradForm Ω K u v = sobolevGradForm Ω K v u := by
  rw [sobolevGradForm_apply, sobolevGradForm_apply]
  exact setIntegral_congr_fun Ω.isOpen.measurableSet fun _ _ ↦ inner_eucMatrix_symm hK _ _
/-- Symmetry of `sobolevGradCLM` whenever $K$ is symmetric. -/
theorem sobolevGradCLM_symm (Ω : Dom) {K : Mat} (hK : K.IsSymm) (u v : H1 Ω) :
    sobolevGradCLM Ω K u v = sobolevGradCLM Ω K v u := by
  rw [← sobolevGradForm_eq_clm, ← sobolevGradForm_eq_clm]; exact sobolevGradForm_symm Ω hK u v
private lemma inner_eucMatrix_self_nonneg {K : Mat} (hK : K.PosSemidef) (x : Euc) :
    0 ≤ ⟪WithLp.toLp 2 (K *ᵥ x.ofLp), x⟫_ℝ := by
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
    hK.dotProduct_mulVec_nonneg x.ofLp
/-- Coercive nonnegativity `0 ≤ sobolevGradForm Ω K u u` when $K$ is positive semidefinite. -/
theorem sobolevGradForm_self_nonneg (Ω : Dom) {K : Mat} (hK : K.PosSemidef) (u : H1 Ω) :
    0 ≤ sobolevGradForm Ω K u u := by
  rw [sobolevGradForm_apply]
  exact integral_nonneg fun x ↦ inner_eucMatrix_self_nonneg hK (TauCeti.W1p.gradient u x)
/-- Time-derivative chain rule for $(K \nabla c(t), \nabla c(t))$ when $K$ is symmetric. -/
theorem hasDerivAt_sobolevGradForm_self (Ω : Dom) {K : Mat} (hK : K.IsSymm)
    {c : ℝ → H1 Ω} {c' : H1 Ω} {t : ℝ} (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s ↦ sobolevGradForm Ω K (c s) (c s)) (2 * sobolevGradForm Ω K (c t) c') t := by
  simpa only [sobolevGradForm_eq_clm] using
    NumericalAnalysis.hasDerivAt_clm_bilinear_self (sobolevGradCLM Ω K) (sobolevGradCLM_symm Ω hK)
      hc
/-- Continuous linear forcing functional
$z \mapsto \int_\Omega \langle g(x), \nabla z(x) \rangle\,dx$ on $H^1(\Omega)$. -/
def sobolevForcingPairing (Ω : Dom) (g : L2V Ω) : H1 Ω →L[ℝ] ℝ :=
  (innerSL ℝ g).comp TauCeti.W1p.gradientL
theorem sobolevForcingPairing_def (Ω : Dom) (g : L2V Ω) :
    sobolevForcingPairing Ω g = (innerSL ℝ g).comp TauCeti.W1p.gradientL := rfl
/-- $L^2(\Omega; \mathbb{R}^d)$ inner-product formula for `sobolevForcingPairing`. -/
theorem sobolevForcingPairing_eq_inner (Ω : Dom) (g : L2V Ω) (z : H1 Ω) :
    sobolevForcingPairing Ω g z = ⟪g, TauCeti.W1p.gradient z⟫_ℝ := by
  simp [sobolevForcingPairing_def]
@[simp, grind =] theorem sobolevForcingPairing_apply (Ω : Dom) (g : L2V Ω) (z : H1 Ω) :
    sobolevForcingPairing Ω g z = ∫ x in (Ω : Set Euc), ⟪g x, TauCeti.W1p.gradient z x⟫_ℝ := by
  rw [sobolevForcingPairing_eq_inner, L2.inner_def]
@[simp, grind =] theorem sobolevForcingPairing_add (Ω : Dom) (g₁ g₂ : L2V Ω) :
    sobolevForcingPairing Ω (g₁ + g₂) =
      sobolevForcingPairing Ω g₁ + sobolevForcingPairing Ω g₂ := by
  ext z; simp only [add_apply, sobolevForcingPairing_eq_inner, inner_add_left]
@[simp, grind =] theorem sobolevForcingPairing_smul (Ω : Dom) (c : ℝ) (g : L2V Ω) :
    sobolevForcingPairing Ω (c • g) = c • sobolevForcingPairing Ω g := by
  ext z; simp only [smul_apply, smul_eq_mul, sobolevForcingPairing_eq_inner, real_inner_smul_left]
/-- Tensor-weighted $L^2(\Omega; \mathbb{R}^d)$ quadratic form $(K g, g)$. -/
def domainL2QuadForm (Ω : Dom) (K : Mat) (g : L2V Ω) : ℝ :=
  ∫ x in (Ω : Set Euc), ⟪WithLp.toLp 2 (K *ᵥ (g x).ofLp), g x⟫_ℝ
theorem domainL2QuadForm_def (Ω : Dom) (K : Mat) (g : L2V Ω) : domainL2QuadForm Ω K g =
    ∫ x in (Ω : Set Euc), ⟪WithLp.toLp 2 (K *ᵥ (g x).ofLp), g x⟫_ℝ := rfl
@[simp, grind =] theorem domainL2QuadForm_apply (Ω : Dom) (K : Mat) (g : L2V Ω) :
    domainL2QuadForm Ω K g = ∫ x in (Ω : Set Euc), ⟪WithLp.toLp 2 (K *ᵥ (g x).ofLp), g x⟫_ℝ := rfl
/-- Inner-product representation of `domainL2QuadForm` on $L^2(\Omega; \mathbb{R}^d)$. -/
theorem domainL2QuadForm_eq_inner (Ω : Dom) (K : Mat) (g : L2V Ω) :
    domainL2QuadForm Ω K g = ⟪domainL2MatrixCLM Ω K g, g⟫_ℝ := by
  rw [domainL2QuadForm_apply, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_domainL2MatrixCLM Ω K g] with x hx; rw [hx]
/-- Continuity of `g ↦ domainL2QuadForm Ω K g` on $L^2(\Omega; \mathbb{R}^d)$. -/
theorem continuous_domainL2QuadForm (Ω : Dom) (K : Mat) : Continuous (domainL2QuadForm Ω K) := by
  rw [funext (domainL2QuadForm_eq_inner Ω K)]
  exact (domainL2MatrixCLM Ω K).continuous.inner continuous_id
/-- Nonnegativity of `domainL2QuadForm` when $K$ is positive semidefinite. -/
theorem domainL2QuadForm_nonneg (Ω : Dom) {K : Mat} (hK : K.PosSemidef) (g : L2V Ω) :
    0 ≤ domainL2QuadForm Ω K g := by
  rw [domainL2QuadForm_apply]; exact integral_nonneg fun x ↦ inner_eucMatrix_self_nonneg hK (g x)
private lemma integrable_inner_matrix_domainL2Vec (Ω : Dom) (K : Mat) (g : L2V Ω) :
    Integrable (fun x ↦ ⟪WithLp.toLp 2 (K *ᵥ (g x).ofLp), g x⟫_ℝ)
      (volume.restrict (Ω : Set Euc)) := by
  refine (L2.integrable_inner (𝕜 := ℝ) (domainL2MatrixCLM Ω K g) g).congr ?_
  filter_upwards [coeFn_domainL2MatrixCLM Ω K g] with x hx; rw [hx]
/-- **Sobolev Cauchy–Schwarz / inverse Young inequality** for $K > 0$. -/
theorem sobolevForcingPairing_le_half_add_inv {Ω : Dom} {K : Mat} (hK : K.PosDef) (g : L2V Ω)
    (u : H1 Ω) : sobolevForcingPairing Ω g u ≤
      (1 / 2 : ℝ) * sobolevGradForm Ω K u u + (1 / 2 : ℝ) * domainL2QuadForm Ω K⁻¹ g := by
  have hint_lhs := L2.integrable_inner (𝕜 := ℝ) g (TauCeti.W1p.gradient u)
  have hint_u := integrable_inner_matrix_domainL2Vec Ω K (TauCeti.W1p.gradient u)
  have hint_g := integrable_inner_matrix_domainL2Vec Ω K⁻¹ g
  rw [sobolevForcingPairing_apply, sobolevGradForm_apply, domainL2QuadForm_apply,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hint_u.const_mul _) (hint_g.const_mul _)]
  refine integral_mono hint_lhs ((hint_u.const_mul _).add (hint_g.const_mul _)) fun x ↦ ?_
  exact hK.inner_euclidean_le_half_add_inv (g x) (TauCeti.W1p.gradient u x)
/-- **Sobolev $L^2$-orthogonality vanishing lemma**: if $v_0 \in V^h$ for a submodule
$V^h \subseteq H^1(\Omega)$ and $\langle v_0, z \rangle_{L^2(\Omega)} = 0$ for every $z \in V^h$,
then $v_0 = 0$ in $H^1(\Omega)$. -/
theorem eq_zero_of_forall_inner_value_eq_zero {Ω : Dom} {Vh : Submodule ℝ (H1 Ω)} {v0 : H1 Ω}
    (hv0 : v0 ∈ Vh) (horth : ∀ z ∈ Vh, ⟪TauCeti.W1p.value v0, TauCeti.W1p.value z⟫_ℝ = 0) :
    v0 = 0 := by
  apply TauCeti.W1p.ext_value; rw [← TauCeti.W1p.valueL_apply 0, map_zero]
  exact inner_self_eq_zero.mp (horth v0 hv0)
/-- Under the hypotheses of `eq_zero_of_forall_inner_value_eq_zero`, $\nabla v_0 = 0$. -/
theorem gradient_eq_zero_of_forall_inner_value_eq_zero {Ω : Dom} {Vh : Submodule ℝ (H1 Ω)}
    {v0 : H1 Ω} (hv0 : v0 ∈ Vh)
    (horth : ∀ z ∈ Vh, ⟪TauCeti.W1p.value v0, TauCeti.W1p.value z⟫_ℝ = 0) :
    TauCeti.W1p.gradient v0 = 0 := by
  rw [eq_zero_of_forall_inner_value_eq_zero hv0 horth, ← TauCeti.W1p.gradientL_apply, map_zero]
/-- Under the hypotheses of `eq_zero_of_forall_inner_value_eq_zero`,
`sobolevGradForm Ω K v0 v0 = 0` for every matrix $K$. -/
theorem sobolevGradForm_self_eq_zero_of_forall_inner_value_eq_zero {Ω : Dom} (K : Mat)
    {Vh : Submodule ℝ (H1 Ω)} {v0 : H1 Ω} (hv0 : v0 ∈ Vh)
    (horth : ∀ z ∈ Vh, ⟪TauCeti.W1p.value v0, TauCeti.W1p.value z⟫_ℝ = 0) :
    sobolevGradForm Ω K v0 v0 = 0 := by
  rw [eq_zero_of_forall_inner_value_eq_zero hv0 horth, sobolevGradForm_zero_right]
/-- Set-integral version of `eq_zero_of_forall_inner_value_eq_zero`. -/
theorem eq_zero_of_forall_setIntegral_value_mul_eq_zero {Ω : Dom} {Vh : Submodule ℝ (H1 Ω)}
    {v0 : H1 Ω} (hv0 : v0 ∈ Vh) (horth : ∀ z ∈ Vh, ∫ x in (Ω : Set Euc),
      TauCeti.W1p.value v0 x * TauCeti.W1p.value z x = 0) : v0 = 0 :=
  eq_zero_of_forall_inner_value_eq_zero hv0 fun z hz ↦ by
    rw [TauCeti.W1p.inner_value_eq_setIntegral, horth z hz]
/-- Set-integral version of `sobolevGradForm_self_eq_zero_of_forall_inner_value_eq_zero`. -/
theorem sobolevGradForm_self_eq_zero_of_forall_setIntegral_value_mul_eq_zero {Ω : Dom} (K : Mat)
    {Vh : Submodule ℝ (H1 Ω)} {v0 : H1 Ω} (hv0 : v0 ∈ Vh) (horth : ∀ z ∈ Vh, ∫ x in (Ω : Set Euc),
      TauCeti.W1p.value v0 x * TauCeti.W1p.value z x = 0) : sobolevGradForm Ω K v0 v0 = 0 := by
  rw [eq_zero_of_forall_setIntegral_value_mul_eq_zero hv0 horth, sobolevGradForm_zero_right]
end SobolevTensorForms
end Papers.arxiv_2604_25722
