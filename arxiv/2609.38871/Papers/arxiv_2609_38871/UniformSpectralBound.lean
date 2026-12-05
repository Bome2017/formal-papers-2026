module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubin Fu and Xiang Zhong,
   "A Kernel-Aware Two-Grid Preconditioner for Cell-Centered Nearly Incompressible Elasticity",
   arXiv:2609.38871 (nearly-2g-arxiv.tex), https://arxiv.org/abs/2609.38871.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2609_38871.HybridComparison
public import Papers.arxiv_2609_38871.KernelDecomposition

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Auxiliary Inf-Sup Control and Lamé-Parameter-Uniform Spectral Bounds (`arXiv:2609.38871`)

Galerkin positivity and patch-support adapters, auxiliary divergence inf-sup stability `β_h > 0`,
volumetric-by-shear bound `q_h ≤ (d / β_d^2) s_h`, parameter-dependent complement control on
`W_{λ,h}` (`β_{λ,h} ≥ C_star^{-1/2} β_h`), uniform full-energy stable decompositions, split
additive Schwarz spectral bounds, Theorem 4.12 (`uniform_twoLevel_condition_bound_*`) wired to
`twoLevelAlgApply`, and concrete non-vacuous 2D (`4 × 4`) and 3D (`4 × 4 × 4`) domain witnesses
from Shubin Fu and Xiang Zhong, *A Kernel-Aware Two-Grid Preconditioner for Cell-Centered Nearly
Incompressible Elasticity* (`arXiv:2609.38871`,
`nearly-2g-arxiv.tex`, proved under standard Lean axioms).

## Main declarations

* **Section 1 (Galerkin positivity & patch support)**: `galerkin_posDef_2D`, `galerkin_posDef_3D`,
  and `vertexReducedMat_patch_supp`.
* **Section 2 (Auxiliary inf-sup `β_h`, divergence control, & complement `W_{λ,h}`)**:
  `auxDivInfSupForMat`, `auxDivInfSupForMat_def`, `auxDivInfSupConst`, `auxDivInfSupConst_def`,
  `auxDivParamInfSupConst`, `auxDivParamInfSupConst_def`, `exists_nonzero_discreteDiv`,
  `auxDivInfSupForMat_pos`, `auxDivInfSupConst_pos`, `volumetric_le_const_mul_shear`,
  `auxDivParamInfSupConst_ge`, `shearOrthComplement`, `mem_shearOrthComplement_iff`,
  `shearOrthComplement_splitting`, and `complement_shearParam_le_volumetric`.
* **Section 3 (Uniform full-energy decomposition & Theorem 4.12)**: `fullEnergyStableDecomp`,
  `fullEnergyStableDecomp_2D`, `fullEnergyStableDecomp_3D`, `additiveSchwarz_spectral_bounds`,
  `uniform_twoLevel_condition_bound_general`, `uniform_twoLevel_condition_bound_2D`,
  `uniform_twoLevel_condition_bound_3D`, `uniform_twoLevel_condition_bound_symm2D`,
  `uniform_twoLevel_condition_bound_pos3D`, `twoLevel_witness_2D`, and `twoLevel_witness_3D`.

## Source correspondence

`nearly-2g-arxiv.tex` (`arXiv:2609.38871`):

* Section 3.2–3.4:
  `galerkin_posDef_{2D,3D}`, `vertexReducedMat_patch_supp`, and `twoLevelAlgApply` wiring.
* Section 4.5 (`\label{eq:auxiliaryinfsup}`–`\label{eq:complement-control}`):
  `auxDivInfSup{ForMat,Const}`, `auxDivParamInfSupConst*`, `exists_nonzero_discreteDiv`,
  `volumetric_le_const_mul_shear`, `shearOrthComplement*`, `complement_shearParam_le_volumetric`.
* Section 4.5: `fullEnergyStableDecomp*`,
  `additiveSchwarz_spectral_bounds`, `uniform_twoLevel_condition_bound_*`, `twoLevel_witness_*`.
-/

public section

open scoped RealInnerProductSpace MatrixOrder
open Matrix

namespace Papers.arxiv_2609_38871

section Helpers

private lemma psd_nonneg_real {N : Type*} [Fintype N] {M : Matrix N N ℝ} (hM : M.PosSemidef)
    (x : N → ℝ) : 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg x

private lemma posDef_quad_pos_real {N : Type*} [Fintype N] {M : Matrix N N ℝ} (hM : M.PosDef)
    {x : N → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ (M *ᵥ x) := by
  simpa only [star_trivial] using hM.dotProduct_mulVec_pos hx

private lemma cauchy_schwarz_posDef_real {N : Type*} [Fintype N] {M : Matrix N N ℝ}
    (hM : M.PosDef) (x y : N → ℝ) :
    (x ⬝ᵥ (M *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ (M *ᵥ x)) * (y ⬝ᵥ (M *ᵥ y)) := by
  simpa only [star_trivial, sq] using hM.star_dotProduct_mulVec_mul_le x y

private lemma dotProduct_mulVec_left {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) (u : q → ℝ) (y : p → ℝ) : (M *ᵥ u) ⬝ᵥ y = u ⬝ᵥ (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.transpose_transpose M,
    Matrix.vecMul_transpose, Matrix.transpose_transpose, dotProduct_comm]

private lemma quad_add_le_two_mul {N : Type*} [Fintype N] {M : Matrix N N ℝ}
    (hM : M.PosDef) (u v : N → ℝ) :
    (u + v) ⬝ᵥ (M *ᵥ (u + v)) ≤ 2 * (u ⬝ᵥ (M *ᵥ u)) + 2 * (v ⬝ᵥ (M *ᵥ v)) := by
  have hnn := psd_nonneg_real hM.posSemidef (u - v)
  have hcomm : v ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ (M *ᵥ v) := hM.isHermitian.isSymm.dotProduct_mulVec_comm
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcomm] at hnn
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hcomm]; linarith

private lemma toEuclideanLin_apply_ofLp {p q : Type*} [Fintype q] [DecidableEq q]
    (M : Matrix p q ℝ) (v : EuclideanSpace ℝ q) : (M.toEuclideanLin v).ofLp = M *ᵥ v.ofLp := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp]

private def curryDispLin (d n : ℕ) : (GlobalDispDof d n → ℝ) →ₗ[ℝ] DispSpace d n where
  toFun := Function.curry
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma homogeneous_quad_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf_smul : ∀ (c : ℝ) (x : E), f (c • x) = c ^ 2 * f x)
    (hg_smul : ∀ (c : ℝ) (x : E), g (c • x) = c ^ 2 * g x)
    (hf0 : f 0 = 0) (hg_pos : ∀ x : E, x ≠ 0 → 0 < g x) (hne : ∃ x₀ : E, x₀ ≠ 0) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ x : E, f x ≤ Λ * g x := by
  obtain ⟨x₀, hx₀⟩ := hne
  let sp : Set E := Metric.sphere 0 1
  have hmem : ∀ {y : E}, y ≠ 0 → ‖y‖⁻¹ • y ∈ sp := fun {y} hy ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  obtain ⟨u_max, _, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn ⟨_, hmem hx₀⟩
    (hf.continuousOn.div hg.continuousOn fun u hu ↦ (hg_pos u fun h0 ↦ by simp [h0] at hu).ne')
  refine ⟨max 0 (f u_max / g u_max), le_max_left _ _, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · have hg0 : g 0 = 0 := by simpa using hg_smul 0 0
    simp [hx, hf0, hg0]
  · have hu := hmem hx
    have hmul : f (‖x‖⁻¹ • x) ≤ max 0 (f u_max / g u_max) * g (‖x‖⁻¹ • x) :=
      (div_le_iff₀ (hg_pos _ fun h0 ↦ by simp [sp, h0] at hu)).mp
        ((hmax hu).trans (le_max_right _ _))
    rw [hf_smul, hg_smul] at hmul
    exact le_of_mul_le_mul_left (hmul.trans_eq (by ring))
      (pow_pos (inv_pos.mpr (norm_pos_iff.mpr hx)) 2)

private lemma rayleigh_quotient_bdd_of_posDef {ι : Type*} [Fintype ι]
    {G J : Matrix ι ι ℝ} (hG : G.PosDef) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ x : ι → ℝ, x ⬝ᵥ (J *ᵥ x) ≤ Λ * (x ⬝ᵥ (G *ᵥ x)) := by
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    exact homogeneous_quad_le
      (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id))
      (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id))
      (fun c x ↦ by simp [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, sq, mul_assoc])
      (fun c x ↦ by simp [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, sq, mul_assoc])
      (by simp) (fun _ hx ↦ posDef_quad_pos_real hG hx)
      ⟨fun _ ↦ 1, fun h0 ↦ by simpa using congrFun h0 i₀⟩
  · exact ⟨0, le_rfl, fun x ↦ by have hx : x = 0 := funext fun i ↦ (hne ⟨i⟩).elim; simp [hx]⟩

private lemma globalReducedMat_eq_shearParam_add_volumetric {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {h μ lam : ℝ} (hh : 0 < h) (hμ : 0 < μ) (hlam : 0 ≤ lam) (x : GlobalDispDof d n → ℝ) :
    x ⬝ᵥ (globalReducedMat hn h μ lam *ᵥ x) =
      μ * (x ⬝ᵥ (shearParamMat d n hn h μ lam *ᵥ x)) +
        lam * (x ⬝ᵥ (volumetricMat d n h *ᵥ x)) := by
  have hex := congrArg (fun M ↦ μ * (x ⬝ᵥ (M *ᵥ x))) (exact_nearly_singular_form hd hn hh hμ hlam)
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.add_mulVec,
    dotProduct_add] at hex
  field_simp [hμ.ne'] at hex; linarith

private noncomputable def discreteDivMat (d n : ℕ) (h : ℝ) :
    Matrix (Vertex d n) (GlobalDispDof d n) ℝ :=
  Matrix.of fun a p ↦ if p.1 ∈ incidentCells a then divWeight h a * sideSign a p.1 p.2 else 0

private lemma discreteDivMat_mulVec_eq {d n : ℕ} (h : ℝ) (x : GlobalDispDof d n → ℝ) :
    discreteDivMat d n h *ᵥ x = discreteDiv h (Function.curry x) := by
  ext a
  simp only [Matrix.mulVec, dotProduct, discreteDivMat, Matrix.of_apply, discreteDiv_def,
    unweightedDiv_def, Fintype.sum_prod_type, Finset.mul_sum, Function.curry_apply]
  refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦
    Finset.sum_eq_zero fun j _ ↦ by simp [hc]).symm.trans (Finset.sum_congr rfl fun c hc ↦ ?_)
  simp [hc, mul_assoc]

private lemma volumetricMat_eq_transpose_mul_discreteDivMat (d n : ℕ) (h : ℝ) :
    volumetricMat d n h = (discreteDivMat d n h)ᵀ * discreteDivMat d n h := by
  ext p q; simp [volumetricMat_def, Matrix.mul_apply, discreteDivMat]

end Helpers

/-! ### 1. Galerkin Positivity and Vertex-Patch Support Bridge -/

section GalerkinAndSupport

/-- Positive definiteness of the coarse displacement, coarse kernel, and vertex-patch Galerkin
matrices for `globalReducedMat` in 2D (`1 ≤ nH`, `1 ≤ m`, `0 < h`, `0 < μ`, `0 ≤ lam`). -/
theorem galerkin_posDef_2D {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    (P : ColoredVertexPatches 2 (nH * m)) {h μ lam : ℝ} (hh : 0 < h) (hμ : 0 < μ)
    (hlam : 0 ≤ lam) :
    let A := globalReducedMat (d := 2) (Nat.mul_pos hnH hm) h μ lam
    (Matrix.amgCoarseMatrix (coarseDispProlongMat 2 nH m)ᵀ A
        (coarseDispProlongMat 2 nH m)).PosDef ∧
      (Matrix.amgCoarseMatrix (kernelTransferMat2D nH m h)ᵀ A
        (kernelTransferMat2D nH m h)).PosDef ∧
      ∀ a : Vertex 2 (nH * m),
        (Matrix.amgCoarseMatrix (patchRestrictMat (P.patchCells a)) A
          (patchRestrictMat (P.patchCells a))ᵀ).PosDef := by
  intro A
  have hA : A.PosDef := posDef_globalReducedMat (by omega) (Nat.mul_pos hnH hm) hh hμ hlam
  refine ⟨?_, ?_, fun a ↦ ?_⟩
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posDef_amgCoarseMatrix hA (coarseDispProlongMat_mulVec_injective hnH hm)
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posDef_amgCoarseMatrix hA (kernelTransferMat2D_mulVec_injective hnH hm hh.ne')
  · rw [Matrix.amgCoarseMatrix_def]
    exact Matrix.posDef_galerkinLocalMatrix hA
      (patchRestrictMat_transpose_mulVec_injective (P.patchCells a))

/-- Positive definiteness of the coarse displacement, coarse kernel, and vertex-patch Galerkin
matrices for `globalReducedMat` in 3D (`1 ≤ nH`, `1 ≤ m`, `0 < h`, `0 < μ`, `0 ≤ lam`). -/
theorem galerkin_posDef_3D {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    (P : ColoredVertexPatches 3 (nH * m)) {h μ lam : ℝ} (hh : 0 < h) (hμ : 0 < μ)
    (hlam : 0 ≤ lam) :
    let A := globalReducedMat (d := 3) (Nat.mul_pos hnH hm) h μ lam
    (Matrix.amgCoarseMatrix (coarseDispProlongMat 3 nH m)ᵀ A
        (coarseDispProlongMat 3 nH m)).PosDef ∧
      (Matrix.amgCoarseMatrix (kernelTransferMat3D nH m h)ᵀ A
        (kernelTransferMat3D nH m h)).PosDef ∧
      ∀ a : Vertex 3 (nH * m),
        (Matrix.amgCoarseMatrix (patchRestrictMat (P.patchCells a)) A
          (patchRestrictMat (P.patchCells a))ᵀ).PosDef := by
  intro A
  have hA : A.PosDef := posDef_globalReducedMat (by omega) (Nat.mul_pos hnH hm) hh hμ hlam
  refine ⟨?_, ?_, fun a ↦ ?_⟩
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posDef_amgCoarseMatrix hA (coarseDispProlongMat_mulVec_injective hnH hm)
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posDef_amgCoarseMatrix hA (kernelTransferMat3D_mulVec_injective hnH hm hh.ne')
  · rw [Matrix.amgCoarseMatrix_def]
    exact Matrix.posDef_galerkinLocalMatrix hA
      (patchRestrictMat_transpose_mulVec_injective (P.patchCells a))

/-- Patch-support orthogonality adapter bridging `ColoredVertexPatches` overlap neighborhoods to
`vertexReducedMat`: if `incidentCells b ∩ P.patchCells i` is empty, then
`vertexReducedMat hn h μ lam b * (patchRestrictMat (P.patchCells i))ᵀ = 0`. -/
theorem vertexReducedMat_patch_supp {d n : ℕ} (hn : 0 < n) (h μ lam : ℝ)
    (P : ColoredVertexPatches d n) (i b : Vertex d n)
    (hdisj : ¬ (incidentCells b ∩ P.patchCells i).Nonempty) :
    vertexReducedMat hn h μ lam b * (patchRestrictMat (P.patchCells i))ᵀ = 0 :=
  vertexReducedMat_mul_patchRestrictMat_transpose_eq_zero hn h μ lam b (P.patchCells i)
    (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hdisj))

end GalerkinAndSupport

/-! ### 2. Auxiliary Inf-Sup `β_h`, Divergence Control, and Complement Control -/

section AuxiliaryInfSup

/-- Auxiliary discrete divergence inf-sup constant associated with a symmetric positive definite
matrix `S` on `GlobalDispDof d n`:
`inf_{0 ≠ q ∈ range(D_h)} sup_{0 ≠ x} (q ⬝ᵥ D_h x) / (√(x ⬝ᵥ S x) * √(q ⬝ᵥ q))`. -/
noncomputable def auxDivInfSupForMat {d n : ℕ} (h : ℝ)
    (S : Matrix (GlobalDispDof d n) (GlobalDispDof d n) ℝ) : ℝ :=
  sInf { r : ℝ | ∃ q : VertexScalar d n,
    q ∈ LinearMap.range (discreteDivLin (d := d) (n := n) h) ∧ q ≠ 0 ∧
    r = sSup { s : ℝ | ∃ x : GlobalDispDof d n → ℝ, x ≠ 0 ∧
      s = (q ⬝ᵥ discreteDiv h (Function.curry x)) /
        (Real.sqrt (x ⬝ᵥ (S *ᵥ x)) * Real.sqrt (q ⬝ᵥ q)) } }

/-- Definitional expansion of `auxDivInfSupForMat`. -/
theorem auxDivInfSupForMat_def {d n : ℕ} (h : ℝ)
    (S : Matrix (GlobalDispDof d n) (GlobalDispDof d n) ℝ) :
    auxDivInfSupForMat h S =
      sInf { r : ℝ | ∃ q : VertexScalar d n,
        q ∈ LinearMap.range (discreteDivLin (d := d) (n := n) h) ∧ q ≠ 0 ∧
        r = sSup { s : ℝ | ∃ x : GlobalDispDof d n → ℝ, x ≠ 0 ∧
          s = (q ⬝ᵥ discreteDiv h (Function.curry x)) /
            (Real.sqrt (x ⬝ᵥ (S *ᵥ x)) * Real.sqrt (q ⬝ᵥ q)) } } := by rfl

/-- Fixed-grid auxiliary inf-sup constant `β_h` (`\eqref{eq:auxiliaryinfsup}`) with respect to the
unperturbed shear stiffness `shearMat d n hn h`. -/
noncomputable def auxDivInfSupConst (d n : ℕ) (hn : 0 < n) (h : ℝ) : ℝ :=
  auxDivInfSupForMat h (shearMat d n hn h)

/-- Definitional expansion of `auxDivInfSupConst`. -/
theorem auxDivInfSupConst_def (d n : ℕ) (hn : 0 < n) (h : ℝ) :
    auxDivInfSupConst d n hn h = auxDivInfSupForMat h (shearMat d n hn h) := by rfl

/-- Parameter-dependent auxiliary inf-sup constant `β_{λ,h}` with respect to the scaled shear
stiffness `shearParamMat d n hn h μ lam`. -/
noncomputable def auxDivParamInfSupConst (d n : ℕ) (hn : 0 < n) (h μ lam : ℝ) : ℝ :=
  auxDivInfSupForMat h (shearParamMat d n hn h μ lam)

/-- Definitional expansion of `auxDivParamInfSupConst`. -/
theorem auxDivParamInfSupConst_def (d n : ℕ) (hn : 0 < n) (h μ lam : ℝ) :
    auxDivParamInfSupConst d n hn h μ lam =
      auxDivInfSupForMat h (shearParamMat d n hn h μ lam) := by rfl

/-- Nontriviality of the range of `discreteDivLin h` for `1 ≤ d`, `1 ≤ n`, and `0 < h`. -/
theorem exists_nonzero_discreteDiv {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) :
    LinearMap.range (discreteDivLin (d := d) (n := n) h) ≠ ⊥ := by
  let c₀ : Cell d n := fun _ ↦ ⟨0, hn⟩
  let j₀ : Fin d := ⟨0, hd⟩
  let a₀ : Vertex d n := fun _ ↦ ⟨0, Nat.succ_pos n⟩
  let v : DispSpace d n := fun c j ↦ if c = c₀ ∧ j = j₀ then 1 else 0
  have hc₀_inc : c₀ ∈ incidentCells a₀ := by
    rw [mem_incidentCells, incident_iff]; exact fun _ ↦ .inl rfl
  have hunw : unweightedDiv v a₀ = -1 := by
    rw [unweightedDiv_def, Finset.sum_eq_single c₀, Finset.sum_eq_single j₀]
    · simp [v, sideSign_def, c₀, a₀]
    · exact fun j _ hj ↦ by simp [v, hj]
    · exact fun hj ↦ absurd (Finset.mem_univ j₀) hj
    · intro c hc hne
      rw [mem_incidentCells, incident_iff] at hc
      exact absurd (funext fun k ↦ Fin.ext <| (hc k).resolve_right (by simp [a₀])) hne
    · exact fun hnot ↦ absurd hc₀_inc hnot
  intro hbot
  have hmem : discreteDivLin h v ∈ (⊥ : Submodule ℝ (VertexScalar d n)) := hbot ▸ ⟨v, rfl⟩
  rw [Submodule.mem_bot] at hmem
  have ha0 : discreteDivLin h v a₀ = 0 := congrFun hmem a₀
  rw [discreteDivLin_apply, discreteDiv_def, hunw] at ha0
  exact (divWeight_pos hn hh a₀).ne' (by linarith)

private lemma dot_self_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dot_self_pos {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  have ⟨i, hi⟩ := Function.ne_iff.mp hv
  lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i))

private noncomputable def auxRayleighSet {d n : ℕ} (h : ℝ)
    (S : Matrix (GlobalDispDof d n) (GlobalDispDof d n) ℝ) (q : VertexScalar d n) : Set ℝ :=
  { s : ℝ | ∃ x : GlobalDispDof d n → ℝ, x ≠ 0 ∧
    s = (q ⬝ᵥ discreteDiv h (Function.curry x)) /
      (Real.sqrt (x ⬝ᵥ (S *ᵥ x)) * Real.sqrt (q ⬝ᵥ q)) }

private lemma discreteDiv_range_eq_comp {d n : ℕ} (h : ℝ) :
    LinearMap.range ((discreteDivLin (d := d) (n := n) h).comp (curryDispLin d n)) =
      LinearMap.range (discreteDivLin (d := d) (n := n) h) := by
  ext q
  simp only [LinearMap.mem_range, LinearMap.comp_apply]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨Function.curry x, hx⟩, fun ⟨v, hv⟩ ↦ ⟨dispVec v, ?_⟩⟩
  change discreteDivLin (d := d) (n := n) h (Function.curry (dispVec v)) = q
  rwa [curry_dispVec]

private lemma discreteDiv_quad_eq_volumetricMat {d n : ℕ} (h : ℝ)
    (x : GlobalDispDof d n → ℝ) :
    discreteDiv h (Function.curry x) ⬝ᵥ discreteDiv h (Function.curry x) =
      x ⬝ᵥ (volumetricMat d n h *ᵥ x) := by
  have h1 := dotProduct_volumetricMat_mulVec_dispVec h (Function.curry x)
  rw [dispVec_curry] at h1; rw [h1, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

private lemma inner_sSup_bddAbove {d n : ℕ} (h : ℝ)
    {S : Matrix (GlobalDispDof d n) (GlobalDispDof d n) ℝ} (hS : S.PosDef)
    (q : VertexScalar d n) : BddAbove (auxRayleighSet h S q) := by
  obtain ⟨Λ, hΛ_nn, hΛ⟩ := rayleigh_quotient_bdd_of_posDef (J := volumetricMat d n h) hS
  refine ⟨Real.sqrt Λ, fun s ⟨x, hx, hs⟩ ↦ hs ▸ ?_⟩
  have hSx_pos : 0 < x ⬝ᵥ (S *ᵥ x) := posDef_quad_pos_real hS hx
  by_cases hq0 : q = 0
  · simp [hq0, Real.sqrt_nonneg]
  · have hqq_pos := dot_self_pos hq0
    rw [div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr hSx_pos) (Real.sqrt_pos.mpr hqq_pos))]
    have hcs : (q ⬝ᵥ discreteDiv h (Function.curry x)) ^ 2 ≤
        (q ⬝ᵥ q) * (x ⬝ᵥ (volumetricMat d n h *ᵥ x)) := by
      rw [← discreteDiv_quad_eq_volumetricMat]
      simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset (Vertex d n)) q (discreteDiv h (Function.curry x))
    have hbd : (q ⬝ᵥ discreteDiv h (Function.curry x)) ^ 2 ≤
        (Real.sqrt Λ * (Real.sqrt (x ⬝ᵥ (S *ᵥ x)) * Real.sqrt (q ⬝ᵥ q))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hΛ_nn, Real.sq_sqrt hSx_pos.le, Real.sq_sqrt hqq_pos.le]
      linarith [hcs.trans (mul_le_mul_of_nonneg_left (hΛ x) (dot_self_nonneg q))]
    exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le
      ((Real.sqrt_le_sqrt hbd).trans_eq (Real.sqrt_sq (by positivity))))

private lemma inner_sSup_nonneg {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (h : ℝ)
    {S : Matrix (GlobalDispDof d n) (GlobalDispDof d n) ℝ} (hS : S.PosDef)
    (q : VertexScalar d n) : 0 ≤ sSup (auxRayleighSet h S q) := by
  let x₀ : GlobalDispDof d n → ℝ := Pi.single (fun _ ↦ ⟨0, hn⟩, ⟨0, hd⟩) 1
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by simpa [x₀] using congrFun h0 (fun _ ↦ ⟨0, hn⟩, ⟨0, hd⟩)
  by_cases hpos : 0 ≤ q ⬝ᵥ discreteDiv h (Function.curry x₀)
  · exact le_trans (div_nonneg hpos (by positivity))
      (le_csSup (inner_sSup_bddAbove h hS q) ⟨x₀, hx₀_ne, rfl⟩)
  · have hq_neg : 0 ≤ q ⬝ᵥ discreteDiv h (Function.curry (-x₀)) := by
      rw [show discreteDiv h (Function.curry (-x₀)) = -discreteDiv h (Function.curry x₀) from
        (discreteDivLin (d := d) (n := n) h).map_neg (Function.curry x₀), dotProduct_neg]
      linarith
    exact le_trans (div_nonneg hq_neg (by positivity))
      (le_csSup (inner_sSup_bddAbove h hS q) ⟨-x₀, neg_ne_zero.mpr hx₀_ne, rfl⟩)

/-- Strict positivity `0 < auxDivInfSupForMat h S` for any symmetric positive definite matrix `S`
on every fixed grid (`1 ≤ d`, `1 ≤ n`, `0 < h`). -/
theorem auxDivInfSupForMat_pos {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h)
    {S : Matrix (GlobalDispDof d n) (GlobalDispDof d n) ℝ} (hS : S.PosDef) :
    0 < auxDivInfSupForMat h S := by
  classical
  let Dlin := (discreteDivLin (d := d) (n := n) h).comp (curryDispLin d n)
  let Rsub : Submodule ℝ (VertexScalar d n) := LinearMap.range Dlin
  have hR_ne : Rsub ≠ ⊥ := by
    rw [show Rsub = LinearMap.range (discreteDivLin (d := d) (n := n) h) from
      discreteDiv_range_eq_comp h]
    exact exists_nonzero_discreteDiv hd hn hh
  obtain ⟨q₀, hq₀_mem, hq₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hR_ne
  let b := Module.finBasis ℝ Rsub
  have hlift : ∀ i, ∃ v : GlobalDispDof d n → ℝ, Dlin v = (b i).1 := fun i ↦ (b i).2
  let L : Rsub →ₗ[ℝ] (GlobalDispDof d n → ℝ) := b.constr ℝ fun i ↦ Classical.choose (hlift i)
  have hDL : ∀ q : Rsub, Dlin (L q) = q.1 := fun q ↦ by
    have hsum := b.sum_repr q
    conv_lhs => rw [← hsum]
    simp only [L, map_sum, map_smul, Module.Basis.constr_basis]
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [Classical.choose_spec (hlift i)]]
    simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val hsum
  obtain ⟨M, _, hM_bd⟩ := homogeneous_quad_le
    (f := fun u : Rsub ↦ (L u) ⬝ᵥ (S *ᵥ L u)) (g := fun u : Rsub ↦ u.1 ⬝ᵥ u.1)
    ((continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).comp
      L.continuous_of_finiteDimensional)
    ((continuous_id.dotProduct continuous_id).comp continuous_subtype_val)
    (fun c u ↦ by
      simp [map_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, sq, mul_assoc])
    (fun c u ↦ by simp [SetLike.val_smul, smul_dotProduct, dotProduct_smul, sq, mul_assoc])
    (by simp) (fun u hu ↦ dot_self_pos fun h0 ↦ hu (Subtype.ext h0))
    ⟨⟨q₀, hq₀_mem⟩, fun h0 ↦ hq₀_ne (congrArg Subtype.val h0)⟩
  have hLq₀_ne : L ⟨q₀, hq₀_mem⟩ ≠ 0 := fun h0 ↦
    hq₀_ne (by have h1 := hDL ⟨q₀, hq₀_mem⟩; rw [h0, map_zero] at h1; exact h1.symm)
  have hM_pos : 0 < M := by
    have hpos_L := posDef_quad_pos_real hS hLq₀_ne
    have hqq₀_nn := dot_self_nonneg q₀
    nlinarith [hM_bd ⟨q₀, hq₀_mem⟩]
  rw [auxDivInfSupForMat_def]
  have hq₀_r : q₀ ∈ LinearMap.range (discreteDivLin (d := d) (n := n) h) := by
    rwa [← discreteDiv_range_eq_comp h]
  refine lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr hM_pos))
    (le_csInf ⟨_, q₀, hq₀_r, hq₀_ne, rfl⟩ fun _ ⟨q, hq, hq_ne, hr⟩ ↦ hr ▸ ?_)
  have hqR : q ∈ Rsub := by dsimp only [Rsub]; rwa [discreteDiv_range_eq_comp h]
  let x := L ⟨q, hqR⟩
  have hx_div : discreteDiv h (Function.curry x) = q := hDL ⟨q, hqR⟩
  have hx_ne : x ≠ 0 := fun h0 ↦
    hq_ne (by have h1 : Dlin x = q := hx_div; rw [h0, map_zero] at h1; exact h1.symm)
  have hqq_pos := dot_self_pos hq_ne
  have hsqrt_x : Real.sqrt (x ⬝ᵥ (S *ᵥ x)) ≤ Real.sqrt M * Real.sqrt (q ⬝ᵥ q) := by
    rw [← Real.sqrt_mul hM_pos.le]; exact Real.sqrt_le_sqrt (hM_bd ⟨q, hqR⟩)
  have hinv_le : (Real.sqrt M)⁻¹ ≤
      (q ⬝ᵥ q) / (Real.sqrt (x ⬝ᵥ (S *ᵥ x)) * Real.sqrt (q ⬝ᵥ q)) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hM_pos)
      (mul_pos (Real.sqrt_pos.mpr <| posDef_quad_pos_real hS hx_ne)
        (Real.sqrt_pos.mpr hqq_pos)), one_mul]
    have h1 := mul_le_mul_of_nonneg_right hsqrt_x (Real.sqrt_nonneg (q ⬝ᵥ q))
    rw [mul_assoc, Real.mul_self_sqrt hqq_pos.le] at h1
    exact h1.trans_eq (mul_comm _ _)
  exact hinv_le.trans (le_csSup (inner_sSup_bddAbove h hS q) ⟨x, hx_ne, by rw [hx_div]⟩)

/-- Strict positivity `0 < β_h` of `auxDivInfSupConst d n hn h` on every fixed grid. -/
theorem auxDivInfSupConst_pos {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) :
    0 < auxDivInfSupConst d n hn h :=
  auxDivInfSupForMat_pos hd hn hh (posDef_shearMat hd hn hh)

/-- Uniform volumetric-by-shear energy bound `\eqref{eq:div-bounded-by-shear}`: under
`IsDiscreteShearStable d n hn h β_d`, `q_h(x, x) ≤ (d / β_d^2) * s_h(x, x)`. -/
theorem volumetric_le_const_mul_shear {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {h β_d : ℝ} (hh : 0 < h) (hstab : IsDiscreteShearStable d n hn h β_d)
    (x : GlobalDispDof d n → ℝ) :
    x ⬝ᵥ (volumetricMat d n h *ᵥ x) ≤
      ((d : ℝ) / β_d ^ 2) * (x ⬝ᵥ (shearMat d n hn h *ᵥ x)) := by
  obtain ⟨_, _, hred⟩ := reduced_operator_equivalence (by omega : 0 < d)
  have hvol : x ⬝ᵥ (volumetricMat d n h *ᵥ x) =
      ∑ a : Vertex d n, (discreteDiv h (Function.curry x) a) ^ 2 := by
    simpa only [dispVec_curry] using dotProduct_volumetricMat_mulVec_dispVec h (Function.curry x)
  have hdiv := discreteDiv_norm_sq_le_jumpSqNorm hn hh (Function.curry x)
  have hshear := (hred hn hh one_pos le_rfl hstab (Function.curry x)).2.1
  rw [dispVec_curry, ← shearMat_def, mul_one] at hshear
  have hβ2_pos : 0 < β_d ^ 2 := pow_pos hstab.1 2
  calc x ⬝ᵥ (volumetricMat d n h *ᵥ x)
      ≤ (2 * (d : ℝ)) * jumpSqNorm h (Function.curry x) := hvol ▸ hdiv
    _ = ((d : ℝ) / β_d ^ 2) * (2 * β_d ^ 2 * jumpSqNorm h (Function.curry x)) := by
        rw [show ((d : ℝ) / β_d ^ 2) * (2 * β_d ^ 2 * jumpSqNorm h (Function.curry x)) =
          (2 * (d : ℝ) * jumpSqNorm h (Function.curry x)) * (β_d ^ 2 / β_d ^ 2) by ring,
          div_self hβ2_pos.ne', mul_one]
    _ ≤ ((d : ℝ) / β_d ^ 2) * (x ⬝ᵥ (shearMat d n hn h *ᵥ x)) :=
        mul_le_mul_of_nonneg_left hshear (by positivity)

private lemma auxDivInfSupForMat_mono {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h)
    {S₁ S₂ : Matrix (GlobalDispDof d n) (GlobalDispDof d n) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {C : ℝ} (hC_pos : 0 < C)
    (hC : ∀ x : GlobalDispDof d n → ℝ, x ⬝ᵥ (S₂ *ᵥ x) ≤ C * (x ⬝ᵥ (S₁ *ᵥ x))) :
    (Real.sqrt C)⁻¹ * auxDivInfSupForMat h S₁ ≤ auxDivInfSupForMat h S₂ := by
  obtain ⟨q₀, hq₀_mem, hq₀_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (exists_nonzero_discreteDiv (d := d) (n := n) hd hn hh)
  let x₀ : GlobalDispDof d n → ℝ := Pi.single (fun _ ↦ ⟨0, hn⟩, ⟨0, hd⟩) 1
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by simpa [x₀] using congrFun h0 (fun _ ↦ ⟨0, hn⟩, ⟨0, hd⟩)
  have hinner_le : ∀ q : VertexScalar d n,
      (Real.sqrt C)⁻¹ * sSup (auxRayleighSet h S₁ q) ≤ sSup (auxRayleighSet h S₂ q) := fun q ↦ by
    have hsqrtC_pos := Real.sqrt_pos.mpr hC_pos
    rw [inv_mul_le_iff₀ hsqrtC_pos]
    refine csSup_le ⟨_, x₀, hx₀_ne, rfl⟩ fun s ⟨x, hx, hs⟩ ↦ hs ▸ ?_
    by_cases hq_nonpos : q ⬝ᵥ discreteDiv h (Function.curry x) ≤ 0
    · exact (div_nonpos_of_nonpos_of_nonneg hq_nonpos (by positivity)).trans
        (mul_nonneg hsqrtC_pos.le (inner_sSup_nonneg hd hn h hS₂ q))
    · have hq_pos := lt_of_not_ge hq_nonpos
      have hq_ne : q ≠ 0 := fun h0 ↦ by rw [h0, zero_dotProduct] at hq_pos; exact hq_pos.false
      have hqq_pos := dot_self_pos hq_ne
      have hsqrt_le : Real.sqrt (x ⬝ᵥ (S₂ *ᵥ x)) ≤ Real.sqrt C * Real.sqrt (x ⬝ᵥ (S₁ *ᵥ x)) := by
        rw [← Real.sqrt_mul hC_pos.le]; exact Real.sqrt_le_sqrt (hC x)
      have hrat_le : (q ⬝ᵥ discreteDiv h (Function.curry x)) /
            (Real.sqrt (x ⬝ᵥ (S₁ *ᵥ x)) * Real.sqrt (q ⬝ᵥ q)) ≤
          Real.sqrt C * ((q ⬝ᵥ discreteDiv h (Function.curry x)) /
            (Real.sqrt (x ⬝ᵥ (S₂ *ᵥ x)) * Real.sqrt (q ⬝ᵥ q))) := by
        rw [mul_div_assoc', div_le_div_iff₀
          (mul_pos (Real.sqrt_pos.mpr <| posDef_quad_pos_real hS₁ hx) (Real.sqrt_pos.mpr hqq_pos))
          (mul_pos (Real.sqrt_pos.mpr <| posDef_quad_pos_real hS₂ hx) (Real.sqrt_pos.mpr hqq_pos))]
        have hmul := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg (q ⬝ᵥ q))) hq_pos.le
        linarith
      exact hrat_le.trans (mul_le_mul_of_nonneg_left
        (le_csSup (inner_sSup_bddAbove h hS₂ q) ⟨x, hx, rfl⟩) hsqrtC_pos.le)
  rw [auxDivInfSupForMat_def, auxDivInfSupForMat_def]
  refine le_csInf ⟨_, q₀, hq₀_mem, hq₀_ne, rfl⟩ fun _ ⟨q, hq, hq_ne, hr⟩ ↦ hr ▸ ?_
  have hbd : BddBelow { r : ℝ | ∃ q ∈ LinearMap.range (discreteDivLin (d := d) (n := n) h),
      q ≠ 0 ∧ r = sSup (auxRayleighSet h S₁ q) } :=
    ⟨0, fun _ ⟨q', _, _, r⟩ ↦ r ▸ inner_sSup_nonneg hd hn h hS₁ q'⟩
  exact (mul_le_mul_of_nonneg_left (csInf_le hbd ⟨q, hq, hq_ne, rfl⟩)
    (by positivity)).trans (hinner_le q)

/-- Parameter-uniform lower bound `\eqref{eq:betalambda-lower}`:
`(Real.sqrt C_star)⁻¹ * β_h ≤ β_{λ,h}` and `0 < β_{λ,h}`. -/
theorem auxDivParamInfSupConst_ge {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {h μ lam C_star : ℝ} (hh : 0 < h) (hμ : 0 < μ) (hlam : 0 ≤ lam) (hC_pos : 0 < C_star)
    (hC_hi : ∀ x : GlobalDispDof d n → ℝ,
      x ⬝ᵥ (shearParamMat d n hn h μ lam *ᵥ x) ≤
        C_star * (x ⬝ᵥ (shearMat d n hn h *ᵥ x))) :
    (Real.sqrt C_star)⁻¹ * auxDivInfSupConst d n hn h ≤
        auxDivParamInfSupConst d n hn h μ lam ∧
      0 < auxDivParamInfSupConst d n hn h μ lam :=
  ⟨auxDivInfSupForMat_mono hd hn hh (posDef_shearMat hd hn hh)
      (posDef_shearParamMat hd hn hh hμ hlam) hC_pos hC_hi,
    auxDivInfSupForMat_pos hd hn hh (posDef_shearParamMat hd hn hh hμ hlam)⟩

/-- The `s_{λ,h}`-orthogonal complement `W_{λ,h}` of the discrete volumetric kernel `Z_h`. -/
noncomputable def shearOrthComplement {d n : ℕ} (hn : 0 < n) (h μ lam : ℝ) :
    Submodule ℝ (GlobalDispDof d n → ℝ) where
  carrier := { w | ∀ z : GlobalDispDof d n → ℝ,
    Function.curry z ∈ volumetricKernel h →
      z ⬝ᵥ (shearParamMat d n hn h μ lam *ᵥ w) = 0 }
  zero_mem' z _ := by simp
  add_mem' {w₁ w₂} hw₁ hw₂ z hz := by
    rw [Matrix.mulVec_add, dotProduct_add, hw₁ z hz, hw₂ z hz, add_zero]
  smul_mem' c {w} hw z hz := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hw z hz, mul_zero]

/-- Membership characterization for `shearOrthComplement`. -/
@[simp]
theorem mem_shearOrthComplement_iff {d n : ℕ} (hn : 0 < n) (h μ lam : ℝ)
    (w : GlobalDispDof d n → ℝ) :
    w ∈ shearOrthComplement hn h μ lam ↔
      ∀ z : GlobalDispDof d n → ℝ,
        Function.curry z ∈ volumetricKernel h →
          z ⬝ᵥ (shearParamMat d n hn h μ lam *ᵥ w) = 0 := by rfl

/-- Exact `s_{λ,h}`-orthogonal splitting `x = z + w` with `z ∈ Z_h` and `w ∈ W_{λ,h}`. -/
theorem shearOrthComplement_splitting {d n : ℕ} (hd : 1 ≤ d) (hn : 0 < n)
    {h μ lam : ℝ} (hh : 0 < h) (hμ : 0 < μ) (hlam : 0 ≤ lam)
    (x : GlobalDispDof d n → ℝ) :
    ∃ z w : GlobalDispDof d n → ℝ,
      x = z + w ∧ Function.curry z ∈ volumetricKernel h ∧
        w ∈ shearOrthComplement hn h μ lam ∧
        z ⬝ᵥ (shearParamMat d n hn h μ lam *ᵥ w) = 0 := by
  classical
  let S := shearParamMat d n hn h μ lam
  have hS : S.PosDef := posDef_shearParamMat hd hn hh hμ hlam
  let R := CFC.sqrt S
  have hsq : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have htr : Rᵀ = R := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  have hdet : IsUnit R.det :=
    (Matrix.isUnit_iff_isUnit_det R).mp (hS.isStrictlyPositive.isUnit_cfcSqrt S)
  let Z_vec : Submodule ℝ (EuclideanSpace ℝ (GlobalDispDof d n)) :=
    { carrier := { u | Function.curry (WithLp.ofLp u) ∈ volumetricKernel h }
      zero_mem' := Submodule.zero_mem (volumetricKernel h)
      add_mem' := fun hu hv ↦ Submodule.add_mem (volumetricKernel h) hu hv
      smul_mem' := fun c _ hu ↦ Submodule.smul_mem (volumetricKernel h) c hu }
  let Z_E : Submodule ℝ (EuclideanSpace ℝ (GlobalDispDof d n)) := Z_vec.map R.toEuclideanLin
  have : Z_E.HasOrthogonalProjection := inferInstance
  obtain ⟨uZ, huZ_mem, uW, huW_mem, hu_eq⟩ :=
    Z_E.exists_add_mem_mem_orthogonal (WithLp.toLp 2 (R *ᵥ x))
  obtain ⟨z_e, hz_e_mem, hz_e_eq⟩ := Submodule.mem_map.mp huZ_mem
  let z : GlobalDispDof d n → ℝ := WithLp.ofLp z_e
  let w : GlobalDispDof d n → ℝ := R⁻¹ *ᵥ WithLp.ofLp uW
  have hRz : R *ᵥ z = WithLp.ofLp uZ := by rw [← toEuclideanLin_apply_ofLp, hz_e_eq]
  have hRw : R *ᵥ w = WithLp.ofLp uW := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R hdet, Matrix.one_mulVec]
  have hx_eq : x = z + w := by
    have hRzw : R *ᵥ (z + w) = R *ᵥ x := by
      rw [Matrix.mulVec_add, hRz, hRw]
      exact (congrArg WithLp.ofLp hu_eq.symm).trans (WithLp.ofLp_toLp 2 (R *ᵥ x))
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R hdet, Matrix.one_mulVec] using
      (congrArg (R⁻¹ *ᵥ ·) hRzw).symm
  have hw_orth : w ∈ shearOrthComplement hn h μ lam := by
    rw [mem_shearOrthComplement_iff]
    intro z' hz'
    have hinner : ⟪R.toEuclideanLin (WithLp.toLp 2 z'), uW⟫ = 0 :=
      (Submodule.mem_orthogonal Z_E uW).mp huW_mem _
        (Submodule.mem_map.mpr ⟨WithLp.toLp 2 z', hz', rfl⟩)
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, toEuclideanLin_apply_ofLp,
      WithLp.ofLp_toLp, ← hRw, dotProduct_mulVec_left, htr, Matrix.mulVec_mulVec, hsq,
      hS.isHermitian.isSymm.dotProduct_mulVec_comm] at hinner
  exact ⟨z, w, hx_eq, hz_e_mem, hw_orth,
    (mem_shearOrthComplement_iff hn h μ lam w).mp hw_orth z hz_e_mem⟩

/-- Complement control `\eqref{eq:complement-control}`: for every `w ∈ W_{λ,h}`,
`s_{λ,h}(w, w) ≤ β_{λ,h}⁻² * q_h(w, w)`. -/
theorem complement_shearParam_le_volumetric {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {h μ lam : ℝ} (hh : 0 < h) (hμ : 0 < μ) (hlam : 0 ≤ lam)
    {w : GlobalDispDof d n → ℝ} (hw : w ∈ shearOrthComplement hn h μ lam) :
    w ⬝ᵥ (shearParamMat d n hn h μ lam *ᵥ w) ≤
      (auxDivParamInfSupConst d n hn h μ lam)⁻¹ ^ 2 * (w ⬝ᵥ (volumetricMat d n h *ᵥ w)) := by
  classical
  let S := shearParamMat d n hn h μ lam
  have hS : S.PosDef := posDef_shearParamMat hd hn hh hμ hlam
  by_cases hw0 : w = 0
  · simp [hw0]
  · let Dmat := discreteDivMat d n h
    have hw_orth_ker : WithLp.toLp 2 (S *ᵥ w) ∈ (LinearMap.ker Dmat.toEuclideanLin)ᗮ := by
      rw [Submodule.mem_orthogonal']
      intro z_e hz_e
      have hz_div : discreteDiv h (Function.curry (WithLp.ofLp z_e)) = 0 := by
        rw [← discreteDivMat_mulVec_eq, ← toEuclideanLin_apply_ofLp, LinearMap.mem_ker.mp hz_e]; rfl
      have hsw := (mem_shearOrthComplement_iff hn h μ lam w).mp hw (WithLp.ofLp z_e)
        ((mem_volumetricKernel_iff _).mpr hz_div)
      rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp]
    rw [LinearMap.orthogonal_ker, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hw_orth_ker
    obtain ⟨q_raw, hq_raw_eq⟩ := hw_orth_ker
    let K_R := LinearMap.range Dmat.toEuclideanLin
    have : K_R.HasOrthogonalProjection := inferInstance
    obtain ⟨q_e, hq_e_mem, q_perp, hqp_mem, hq_split⟩ := K_R.exists_add_mem_mem_orthogonal q_raw
    have hD_perp : Dmatᵀ.toEuclideanLin q_perp = 0 := ext_inner_left ℝ fun y ↦ by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
        inner_zero_right]
      exact (Submodule.mem_orthogonal K_R q_perp).mp hqp_mem _ ⟨y, rfl⟩
    have hDq_eq : Dmatᵀ *ᵥ WithLp.ofLp q_e = S *ᵥ w := by
      have h1 : Dmatᵀ.toEuclideanLin q_e = WithLp.toLp 2 (S *ᵥ w) := by
        have hadd := congrArg Dmatᵀ.toEuclideanLin hq_split
        rw [map_add, hD_perp, add_zero] at hadd; exact hadd.symm.trans hq_raw_eq
      rw [← toEuclideanLin_apply_ofLp, h1, WithLp.ofLp_toLp]
    let q : VertexScalar d n := WithLp.ofLp q_e
    have hq_range : q ∈ LinearMap.range (discreteDivLin (d := d) (n := n) h) :=
      let ⟨y_e, hy_e⟩ := hq_e_mem
      ⟨Function.curry (WithLp.ofLp y_e), by
        change discreteDiv h (Function.curry (WithLp.ofLp y_e)) = q
        rw [← discreteDivMat_mulVec_eq, ← toEuclideanLin_apply_ofLp, hy_e]⟩
    have hSw_pos : 0 < w ⬝ᵥ (S *ᵥ w) := posDef_quad_pos_real hS hw0
    have hSw_eq_Dq : w ⬝ᵥ (S *ᵥ w) = discreteDiv h (Function.curry w) ⬝ᵥ q := by
      rw [← hDq_eq, ← dotProduct_mulVec_left, discreteDivMat_mulVec_eq]
    have hq_ne : q ≠ 0 := fun h0 ↦ by rw [h0, dotProduct_zero] at hSw_eq_Dq; linarith
    have hqq_pos := dot_self_pos hq_ne
    have hinner_bd : sSup (auxRayleighSet h S q) ≤
        Real.sqrt (w ⬝ᵥ (S *ᵥ w)) / Real.sqrt (q ⬝ᵥ q) := by
      refine csSup_le ⟨_, w, hw0, rfl⟩ fun s ⟨x, hx, hs⟩ ↦ hs ▸ ?_
      have hnum_eq : q ⬝ᵥ discreteDiv h (Function.curry x) = w ⬝ᵥ (S *ᵥ x) := by
        rw [dotProduct_comm, ← discreteDivMat_mulVec_eq, dotProduct_mulVec_left, hDq_eq,
          hS.isHermitian.isSymm.dotProduct_mulVec_comm]
      have hcs : w ⬝ᵥ (S *ᵥ x) ≤ Real.sqrt (w ⬝ᵥ (S *ᵥ w)) * Real.sqrt (x ⬝ᵥ (S *ᵥ x)) := by
        rw [← Real.sqrt_mul hSw_pos.le]
        exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le
          (Real.sqrt_le_sqrt (cauchy_schwarz_posDef_real hS w x)))
      rw [hnum_eq, div_le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr <| posDef_quad_pos_real hS hx)
        (Real.sqrt_pos.mpr hqq_pos)) (Real.sqrt_pos.mpr hqq_pos)]
      linarith [mul_le_mul_of_nonneg_right hcs (Real.sqrt_nonneg (q ⬝ᵥ q))]
    have hβ_pos : 0 < auxDivParamInfSupConst d n hn h μ lam := auxDivInfSupForMat_pos hd hn hh hS
    have hβq_le : auxDivParamInfSupConst d n hn h μ lam * Real.sqrt (q ⬝ᵥ q) ≤
        Real.sqrt (w ⬝ᵥ (S *ᵥ w)) := by
      refine (le_div_iff₀ (Real.sqrt_pos.mpr hqq_pos)).mp (le_trans ?_ hinner_bd)
      rw [auxDivParamInfSupConst_def, auxDivInfSupForMat_def]
      exact csInf_le ⟨0, fun _ ⟨q', _, _, r⟩ ↦ r ▸ inner_sSup_nonneg hd hn h hS q'⟩
        ⟨q, hq_range, hq_ne, rfl⟩
    have hQw_nn : 0 ≤ w ⬝ᵥ (volumetricMat d n h *ᵥ w) := by
      rw [← discreteDiv_quad_eq_volumetricMat]; exact dot_self_nonneg _
    have hSw_cs : w ⬝ᵥ (S *ᵥ w) ≤
        Real.sqrt (w ⬝ᵥ (volumetricMat d n h *ᵥ w)) * Real.sqrt (q ⬝ᵥ q) := by
      rw [hSw_eq_Dq, ← discreteDiv_quad_eq_volumetricMat h w,
        ← Real.sqrt_mul (dot_self_nonneg (discreteDiv h (Function.curry w)))]
      have hcs : (discreteDiv h (Function.curry w) ⬝ᵥ q) ^ 2 ≤
          (discreteDiv h (Function.curry w) ⬝ᵥ discreteDiv h (Function.curry w)) * (q ⬝ᵥ q) := by
        simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq
          (Finset.univ : Finset (Vertex d n)) (discreteDiv h (Function.curry w)) q
      exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hcs))
    have hsqrt_sw : auxDivParamInfSupConst d n hn h μ lam * Real.sqrt (w ⬝ᵥ (S *ᵥ w)) ≤
        Real.sqrt (w ⬝ᵥ (volumetricMat d n h *ᵥ w)) := by
      have hcomb : auxDivParamInfSupConst d n hn h μ lam * (w ⬝ᵥ (S *ᵥ w)) ≤
          Real.sqrt (w ⬝ᵥ (volumetricMat d n h *ᵥ w)) * Real.sqrt (w ⬝ᵥ (S *ᵥ w)) :=
        (mul_le_mul_of_nonneg_left hSw_cs hβ_pos.le).trans
          (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hβq_le (Real.sqrt_nonneg _))
      conv_lhs at hcomb => rw [(Real.mul_self_sqrt hSw_pos.le).symm, ← mul_assoc]
      exact le_of_mul_le_mul_right hcomb (Real.sqrt_pos.mpr hSw_pos)
    have hsq := pow_le_pow_left₀ (mul_nonneg hβ_pos.le (Real.sqrt_nonneg _)) hsqrt_sw 2
    rw [mul_pow, Real.sq_sqrt hSw_pos.le, Real.sq_sqrt hQw_nn] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg (auxDivParamInfSupConst d n hn h μ lam)⁻¹)
    rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hβ_pos.ne', one_pow, one_mul] at hmul

end AuxiliaryInfSup

/-! ### 3. Uniform Full-Energy Decomposition, Additive Bound, and Theorem 4.12 -/

section UniformSpectralBounds

/-- Uniform full-energy stable decomposition `\eqref{eq:full-energy-stable-decomposition}`:
for any kernel-compatible transfer `PZ` satisfying `range(PZ) ⊆ Z_h` and kernel decomposition
bound `CZ > 0`, there exists `C₀ > 0` independent of `μ > 0` and `lam ≥ 0` such that every
displacement `x` decomposes as `P_U w_U + P_Z w_Z + ∑ a R_aᵀ w_a` with total `A_{λ,h}`-energy
at most `C₀ * (x ⬝ᵥ (A_{λ,h} *ᵥ x))`. -/
theorem fullEnergyStableDecomp {d nH m : ℕ} {NZ : Type*} [Fintype NZ]
    (hd : 1 ≤ d) (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    (PZ : Matrix (GlobalDispDof d (nH * m)) NZ ℝ)
    (P : ColoredVertexPatches d (nH * m)) {h β_d : ℝ} (hh : 0 < h)
    (hstab : IsDiscreteShearStable d (nH * m) (Nat.mul_pos hnH hm) h β_d)
    (hPZ_ker : ∀ wZ : NZ → ℝ, Function.curry (PZ *ᵥ wZ) ∈ volumetricKernel h)
    {CZ : ℝ} (hCZ_pos : 0 < CZ)
    (hPZ_decomp : ∀ z : GlobalDispDof d (nH * m) → ℝ,
      Function.curry z ∈ volumetricKernel h →
      ∃ (wZ : NZ → ℝ)
        (zi : ∀ a : Vertex d (nH * m),
          { c : Cell d (nH * m) // c ∈ P.patchCells a } × Fin d → ℝ),
        z = PZ *ᵥ wZ +
            ∑ a : Vertex d (nH * m), (patchRestrictMat (P.patchCells a))ᵀ *ᵥ zi a ∧
          (∀ a : Vertex d (nH * m),
            Function.curry ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ zi a) ∈
              volumetricKernel h) ∧
          (PZ *ᵥ wZ) ⬝ᵥ (shearMat d (nH * m) (Nat.mul_pos hnH hm) h *ᵥ (PZ *ᵥ wZ)) +
            ∑ a : Vertex d (nH * m),
              ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ zi a) ⬝ᵥ
                (shearMat d (nH * m) (Nat.mul_pos hnH hm) h *ᵥ
                  ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ zi a)) ≤
            CZ * (z ⬝ᵥ (shearMat d (nH * m) (Nat.mul_pos hnH hm) h *ᵥ z))) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {μ lam : ℝ}, 0 < μ → 0 ≤ lam →
        let A := globalReducedMat (d := d) (Nat.mul_pos hnH hm) h μ lam
        ∀ x : GlobalDispDof d (nH * m) → ℝ,
          ∃ (wU : Cell d nH × Fin d → ℝ) (wZ : NZ → ℝ)
            (wi : ∀ a : Vertex d (nH * m),
              { c : Cell d (nH * m) // c ∈ P.patchCells a } × Fin d → ℝ),
            x = coarseDispProlongMat d nH m *ᵥ wU + PZ *ᵥ wZ +
                ∑ a : Vertex d (nH * m), (patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a ∧
              (coarseDispProlongMat d nH m *ᵥ wU) ⬝ᵥ
                  (A *ᵥ (coarseDispProlongMat d nH m *ᵥ wU)) +
                (PZ *ᵥ wZ) ⬝ᵥ (A *ᵥ (PZ *ᵥ wZ)) +
                ∑ a : Vertex d (nH * m),
                  ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a) ⬝ᵥ
                    (A *ᵥ ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a)) ≤
                C₀ * (x ⬝ᵥ (A *ᵥ x)) := by
  have hfine : 1 ≤ nH * m := Nat.mul_pos hnH hm
  obtain ⟨CU, hCU_pos, hshearU⟩ := shear_twoGrid_decomposition hd hm hstab.1
  obtain ⟨Cs, hCs_ge, hs_eq⟩ := shearParamMat_equiv (d := d) (by omega)
  have hCs_pos : 0 < Cs := by linarith
  let CD : ℝ := (d : ℝ) / β_d ^ 2
  have hCD_nn : 0 ≤ CD := by dsimp only [CD]; positivity
  let βh : ℝ := auxDivInfSupConst d (nH * m) hfine h
  have hβh_pos : 0 < βh := auxDivInfSupConst_pos hd hfine hh
  let C₀ : ℝ := 2 * Cs * CZ + 2 * Cs * CU + CD * CU * Cs * βh⁻¹ ^ 2
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨C₀, hC₀_pos, fun {μ lam} hμ hlam ↦ ?_⟩
  intro A x
  let S := shearMat d (nH * m) hfine h
  let S_lam := shearParamMat d (nH * m) hfine h μ lam
  let Q := volumetricMat d (nH * m) h
  have hS_pd : S.PosDef := posDef_shearMat hd hfine hh
  have hS_lam_pd : S_lam.PosDef := posDef_shearParamMat hd hfine hh hμ hlam
  have hQ_nn : ∀ u, 0 ≤ u ⬝ᵥ (Q *ᵥ u) := fun u ↦ by
    rw [← discreteDiv_quad_eq_volumetricMat h u]; exact dot_self_nonneg _
  have hQ_ker : ∀ u, Function.curry u ∈ volumetricKernel h → Q *ᵥ u = 0 :=
    fun _ hu ↦ volumetricMat_mulVec_eq_zero_of_mem_volumetricKernel hu
  have hQ_symm : Q.IsSymm := by
    dsimp only [Q]; rw [volumetricMat_eq_transpose_mul_discreteDivMat, Matrix.IsSymm,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  have hA_eval : ∀ u, u ⬝ᵥ (A *ᵥ u) = μ * (u ⬝ᵥ (S_lam *ᵥ u)) + lam * (u ⬝ᵥ (Q *ᵥ u)) :=
    fun u ↦ globalReducedMat_eq_shearParam_add_volumetric (by omega) hfine hh hμ hlam u
  obtain ⟨z, w, hzw, hz_ker, hw_comp, hzw_orth⟩ :=
    shearOrthComplement_splitting hd hfine hh hμ hlam x
  obtain ⟨wZ, zi, hz_dec, hzi_ker, hz_en⟩ := hPZ_decomp z hz_ker
  obtain ⟨wU, wi, hw_dec, hw_en⟩ := hshearU hnH P hh hstab w
  refine ⟨wU, wZ, fun a ↦ zi a + wi a, ?_, ?_⟩
  · simp_rw [Matrix.mulVec_add, Finset.sum_add_distrib]
    rw [hzw, hz_dec, hw_dec]; abel
  · have hx_Q : x ⬝ᵥ (Q *ᵥ x) = w ⬝ᵥ (Q *ᵥ w) := by
      have hQz := hQ_ker z hz_ker
      have hzQ : z ⬝ᵥ (Q *ᵥ w) = 0 := by rw [hQ_symm.dotProduct_mulVec_comm, hQz, dotProduct_zero]
      rw [hzw, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hQz,
        dotProduct_zero, dotProduct_zero, hzQ]; ring
    have hx_S_lam : x ⬝ᵥ (S_lam *ᵥ x) = z ⬝ᵥ (S_lam *ᵥ z) + w ⬝ᵥ (S_lam *ᵥ w) := by
      have hwz : w ⬝ᵥ (S_lam *ᵥ z) = 0 := by
        rw [hS_lam_pd.isHermitian.isSymm.dotProduct_mulVec_comm]; exact hzw_orth
      rw [hzw, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
        (hzw_orth : z ⬝ᵥ (S_lam *ᵥ w) = 0), hwz, add_zero, zero_add]
    have hU_en : (coarseDispProlongMat d nH m *ᵥ wU) ⬝ᵥ
          (A *ᵥ (coarseDispProlongMat d nH m *ᵥ wU)) ≤
        (2 * μ * Cs + lam * CD) * ((coarseDispProlongMat d nH m *ᵥ wU) ⬝ᵥ
          (S *ᵥ (coarseDispProlongMat d nH m *ᵥ wU))) := by
      have := (hs_eq hfine hh hμ hlam (coarseDispProlongMat d nH m *ᵥ wU)).2
      have := volumetric_le_const_mul_shear hd hfine hh hstab (coarseDispProlongMat d nH m *ᵥ wU)
      have hS_nn := psd_nonneg_real hS_pd.posSemidef (coarseDispProlongMat d nH m *ᵥ wU)
      rw [hA_eval]; nlinarith [mul_nonneg hμ.le (mul_nonneg hCs_pos.le hS_nn)]
    have hZ_en : (PZ *ᵥ wZ) ⬝ᵥ (A *ᵥ (PZ *ᵥ wZ)) ≤
        2 * μ * Cs * ((PZ *ᵥ wZ) ⬝ᵥ (S *ᵥ (PZ *ᵥ wZ))) := by
      have hQZ := hQ_ker (PZ *ᵥ wZ) (hPZ_ker wZ)
      have := (hs_eq hfine hh hμ hlam (PZ *ᵥ wZ)).2
      have hS_nn := psd_nonneg_real hS_pd.posSemidef (PZ *ᵥ wZ)
      rw [hA_eval, hQZ, dotProduct_zero, mul_zero, add_zero]
      nlinarith [mul_nonneg hμ.le (mul_nonneg hCs_pos.le hS_nn)]
    have hpatch_sum : ∑ a : Vertex d (nH * m),
          ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ (zi a + wi a)) ⬝ᵥ
            (A *ᵥ ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ (zi a + wi a))) ≤
        2 * μ * Cs * ∑ a : Vertex d (nH * m),
            ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ zi a) ⬝ᵥ
              (S *ᵥ ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ zi a)) +
          (2 * μ * Cs + lam * CD) * ∑ a : Vertex d (nH * m),
            ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a) ⬝ᵥ
              (S *ᵥ ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      let u := (patchRestrictMat (P.patchCells a))ᵀ *ᵥ zi a
      let v := (patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a
      have hQu := hQ_ker u (hzi_ker a)
      have huQv : u ⬝ᵥ (Q *ᵥ v) = 0 := by rw [hQ_symm.dotProduct_mulVec_comm, hQu, dotProduct_zero]
      have hQ_uv : (u + v) ⬝ᵥ (Q *ᵥ (u + v)) = v ⬝ᵥ (Q *ᵥ v) := by
        rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hQu,
          dotProduct_zero, dotProduct_zero, huQv]; ring
      have := quad_add_le_two_mul hS_lam_pd u v
      have := (hs_eq hfine hh hμ hlam u).2; have := (hs_eq hfine hh hμ hlam v).2
      have := volumetric_le_const_mul_shear hd hfine hh hstab v
      rw [Matrix.mulVec_add, hA_eval, hQ_uv]; nlinarith
    have hβ_lower := auxDivParamInfSupConst_ge hd hfine hh hμ hlam hCs_pos
      (fun u ↦ (hs_eq hfine hh hμ hlam u).2)
    have hβ_inv_sq : (auxDivParamInfSupConst d (nH * m) hfine h μ lam)⁻¹ ^ 2 ≤ Cs * βh⁻¹ ^ 2 := by
      have hpos1 : 0 < (Real.sqrt Cs)⁻¹ * βh :=
        mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hCs_pos)) hβh_pos
      have hsq := pow_le_pow_left₀ (inv_pos.mpr hβ_lower.2).le (inv_anti₀ hpos1 hβ_lower.1) 2
      rwa [mul_inv, inv_inv, mul_pow, Real.sq_sqrt hCs_pos.le] at hsq
    have hw_S_le_S_lam := (hs_eq hfine hh hμ hlam w).1
    have hz_S_le_S_lam := (hs_eq hfine hh hμ hlam z).1
    have hw_S_le_Q : w ⬝ᵥ (S *ᵥ w) ≤ Cs * βh⁻¹ ^ 2 * (w ⬝ᵥ (Q *ᵥ w)) :=
      hw_S_le_S_lam.trans ((complement_shearParam_le_volumetric hd hfine hh hμ hlam hw_comp).trans
        (mul_le_mul_of_nonneg_right hβ_inv_sq (hQ_nn w)))
    rw [hA_eval x, hx_S_lam, hx_Q]
    trans 2 * μ * Cs * CZ * (z ⬝ᵥ (S_lam *ᵥ z)) +
        2 * μ * Cs * CU * (w ⬝ᵥ (S_lam *ᵥ w)) +
        lam * CD * CU * (Cs * βh⁻¹ ^ 2 * (w ⬝ᵥ (Q *ᵥ w)))
    · have h1 := mul_le_mul_of_nonneg_left hz_en (by positivity : 0 ≤ 2 * μ * Cs)
      have h2 := mul_le_mul_of_nonneg_left hw_en (by positivity : 0 ≤ 2 * μ * Cs + lam * CD)
      have hZ := mul_le_mul_of_nonneg_left hz_S_le_S_lam (by positivity : 0 ≤ 2 * μ * Cs * CZ)
      have hW1 := mul_le_mul_of_nonneg_left hw_S_le_S_lam (by positivity : 0 ≤ 2 * μ * Cs * CU)
      have hW2 := mul_le_mul_of_nonneg_left hw_S_le_Q (by positivity : 0 ≤ lam * CD * CU)
      have hW : (2 * μ * Cs + lam * CD) * CU * (w ⬝ᵥ (S *ᵥ w)) =
          2 * μ * Cs * CU * (w ⬝ᵥ (S *ᵥ w)) + lam * CD * CU * (w ⬝ᵥ (S *ᵥ w)) := by ring
      dsimp only [S] at *; linarith
    · have hz_nn := mul_nonneg hμ.le (psd_nonneg_real hS_lam_pd.posSemidef z)
      have hw_nn := mul_nonneg hμ.le (psd_nonneg_real hS_lam_pd.posSemidef w)
      have hq_nn := mul_nonneg hlam (hQ_nn w)
      rw [show 2 * μ * Cs * CZ * (z ⬝ᵥ (S_lam *ᵥ z)) + 2 * μ * Cs * CU * (w ⬝ᵥ (S_lam *ᵥ w)) +
          lam * CD * CU * (Cs * βh⁻¹ ^ 2 * (w ⬝ᵥ (Q *ᵥ w))) =
          (2 * Cs * CZ) * (μ * (z ⬝ᵥ (S_lam *ᵥ z))) + (2 * Cs * CU) * (μ * (w ⬝ᵥ (S_lam *ᵥ w))) +
          (CD * CU * Cs * βh⁻¹ ^ 2) * (lam * (w ⬝ᵥ (Q *ᵥ w))) by ring]
      dsimp only [C₀]; nlinarith [show 0 ≤ 2 * Cs * CZ by positivity,
        show 0 ≤ 2 * Cs * CU by positivity, show 0 ≤ CD * CU * Cs * βh⁻¹ ^ 2 by positivity]

/-- Uniform full-energy stable decomposition in two dimensions with `C_Z_eff := max 1 C_Z(h, H)`
ensuring `C₀ > 0` for all `1 ≤ nH`, `1 ≤ m`, strictly independent of `μ > 0` and `lam ≥ 0`. -/
theorem fullEnergyStableDecomp_2D {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    (P : ColoredVertexPatches 2 (nH * m)) {h β_2 : ℝ} (hh : 0 < h)
    (hstab : IsDiscreteShearStable 2 (nH * m) (Nat.mul_pos hnH hm) h β_2) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {μ lam : ℝ}, 0 < μ → 0 ≤ lam →
        let A := globalReducedMat (d := 2) (Nat.mul_pos hnH hm) h μ lam
        ∀ x : GlobalDispDof 2 (nH * m) → ℝ,
          ∃ (wU : Cell 2 nH × Fin 2 → ℝ) (wZ : Potential2D nH)
            (wi : ∀ a : Vertex 2 (nH * m),
              { c : Cell 2 (nH * m) // c ∈ P.patchCells a } × Fin 2 → ℝ),
            x = coarseDispProlongMat 2 nH m *ᵥ wU + kernelTransferMat2D nH m h *ᵥ wZ +
                ∑ a : Vertex 2 (nH * m), (patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a ∧
              (coarseDispProlongMat 2 nH m *ᵥ wU) ⬝ᵥ
                  (A *ᵥ (coarseDispProlongMat 2 nH m *ᵥ wU)) +
                (kernelTransferMat2D nH m h *ᵥ wZ) ⬝ᵥ
                  (A *ᵥ (kernelTransferMat2D nH m h *ᵥ wZ)) +
                ∑ a : Vertex 2 (nH * m),
                  ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a) ⬝ᵥ
                    (A *ᵥ ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a)) ≤
                C₀ * (x ⬝ᵥ (A *ᵥ x)) := by
  have hfine : 1 ≤ nH * m := Nat.mul_pos hnH hm
  refine fullEnergyStableDecomp (by omega) hnH hm (kernelTransferMat2D nH m h) P hh hstab
    (curry_kernelTransferMat2D_mulVec_mem hnH hm hh)
    (CZ := max 1 (kernelDecompConst hfine (kernelTransferMat2D nH m h) P h))
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) fun z hz ↦ ?_
  obtain ⟨wZ, zi, hsum, hker, hen⟩ := kernel_twoGrid_decomposition_2D hnH hm P hh z hz
  exact ⟨wZ, zi, hsum, hker, hen.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (psd_nonneg_real (posDef_shearMat (by omega) hfine hh).posSemidef z))⟩

/-- Uniform full-energy stable decomposition in three dimensions with `C_Z_eff := max 1 C_Z(h, H)`
ensuring `C₀ > 0` for all `1 ≤ nH`, `1 ≤ m`, strictly independent of `μ > 0` and `lam ≥ 0`. -/
theorem fullEnergyStableDecomp_3D {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    (P : ColoredVertexPatches 3 (nH * m)) {h β_3 : ℝ} (hh : 0 < h)
    (hstab : IsDiscreteShearStable 3 (nH * m) (Nat.mul_pos hnH hm) h β_3) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {μ lam : ℝ}, 0 < μ → 0 ≤ lam →
        let A := globalReducedMat (d := 3) (Nat.mul_pos hnH hm) h μ lam
        ∀ x : GlobalDispDof 3 (nH * m) → ℝ,
          ∃ (wU : Cell 3 nH × Fin 3 → ℝ) (wZ : CotreeDof3D nH → ℝ)
            (wi : ∀ a : Vertex 3 (nH * m),
              { c : Cell 3 (nH * m) // c ∈ P.patchCells a } × Fin 3 → ℝ),
            x = coarseDispProlongMat 3 nH m *ᵥ wU + kernelTransferMat3D nH m h *ᵥ wZ +
                ∑ a : Vertex 3 (nH * m), (patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a ∧
              (coarseDispProlongMat 3 nH m *ᵥ wU) ⬝ᵥ
                  (A *ᵥ (coarseDispProlongMat 3 nH m *ᵥ wU)) +
                (kernelTransferMat3D nH m h *ᵥ wZ) ⬝ᵥ
                  (A *ᵥ (kernelTransferMat3D nH m h *ᵥ wZ)) +
                ∑ a : Vertex 3 (nH * m),
                  ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a) ⬝ᵥ
                    (A *ᵥ ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a)) ≤
                C₀ * (x ⬝ᵥ (A *ᵥ x)) := by
  have hfine : 1 ≤ nH * m := Nat.mul_pos hnH hm
  refine fullEnergyStableDecomp (by omega) hnH hm (kernelTransferMat3D nH m h) P hh hstab
    (curry_kernelTransferMat3D_mulVec_mem hnH hm hh)
    (CZ := max 1 (kernelDecompConst hfine (kernelTransferMat3D nH m h) P h))
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) fun z hz ↦ ?_
  obtain ⟨wZ, zi, hsum, hker, hen⟩ := kernel_twoGrid_decomposition_3D hnH hm P hh z hz
  exact ⟨wZ, zi, hsum, hker, hen.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (psd_nonneg_real (posDef_shearMat (by omega) hfine hh).posSemidef z))⟩

/-- Uniform split additive Schwarz spectral bounds `\eqref{eq:additivebound}`:
`C₀⁻¹ * (x ⬝ᵥ A x) ≤ (x ⬝ᵥ A P_AS x) ≤ (2 + P.Nc * P.cCol) * (x ⬝ᵥ A x)` with `C₀ > 0`
independent of `μ > 0` and `lam ≥ 0`. -/
theorem additiveSchwarz_spectral_bounds {d nH m : ℕ} {NZ : Type*} [Fintype NZ] [DecidableEq NZ]
    (hd : 1 ≤ d) (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    (PZ : Matrix (GlobalDispDof d (nH * m)) NZ ℝ) (hPZ : Function.Injective PZ.mulVec)
    (P : ColoredVertexPatches d (nH * m)) {h β_d : ℝ} (hh : 0 < h)
    (hstab : IsDiscreteShearStable d (nH * m) (Nat.mul_pos hnH hm) h β_d)
    (hPZ_ker : ∀ wZ : NZ → ℝ, Function.curry (PZ *ᵥ wZ) ∈ volumetricKernel h)
    {CZ : ℝ} (hCZ_pos : 0 < CZ)
    (hPZ_decomp : ∀ z : GlobalDispDof d (nH * m) → ℝ,
      Function.curry z ∈ volumetricKernel h →
      ∃ (wZ : NZ → ℝ)
        (zi : ∀ a : Vertex d (nH * m),
          { c : Cell d (nH * m) // c ∈ P.patchCells a } × Fin d → ℝ),
        z = PZ *ᵥ wZ +
            ∑ a : Vertex d (nH * m), (patchRestrictMat (P.patchCells a))ᵀ *ᵥ zi a ∧
          (∀ a : Vertex d (nH * m),
            Function.curry ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ zi a) ∈
              volumetricKernel h) ∧
          (PZ *ᵥ wZ) ⬝ᵥ (shearMat d (nH * m) (Nat.mul_pos hnH hm) h *ᵥ (PZ *ᵥ wZ)) +
            ∑ a : Vertex d (nH * m),
              ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ zi a) ⬝ᵥ
                (shearMat d (nH * m) (Nat.mul_pos hnH hm) h *ᵥ
                  ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ zi a)) ≤
            CZ * (z ⬝ᵥ (shearMat d (nH * m) (Nat.mul_pos hnH hm) h *ᵥ z))) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {μ lam : ℝ}, 0 < μ → 0 ≤ lam →
        let A := globalReducedMat (d := d) (Nat.mul_pos hnH hm) h μ lam
        let Rt := twoLevelSchwarzRestrict (coarseDispProlongMat d nH m) PZ
          (fun a ↦ patchRestrictMat (P.patchCells a))
        let P_AS := Matrix.additiveSchwarzMatrix Rt
          (fun k ↦ Matrix.amgCoarseMatrix (Rt k) A (Rt k)ᵀ) A
        ∀ x : GlobalDispDof d (nH * m) → ℝ,
          C₀⁻¹ * (x ⬝ᵥ (A *ᵥ x)) ≤ x ⬝ᵥ (A *ᵥ (P_AS *ᵥ x)) ∧
            x ⬝ᵥ (A *ᵥ (P_AS *ᵥ x)) ≤ (2 + (P.Nc : ℝ) * P.cCol) * (x ⬝ᵥ (A *ᵥ x)) := by
  have hfine : 0 < nH * m := Nat.mul_pos hnH hm
  obtain ⟨C₀, hC₀, hdecomp⟩ :=
    fullEnergyStableDecomp hd hnH hm PZ P hh hstab hPZ_ker hCZ_pos hPZ_decomp
  refine ⟨C₀, hC₀, fun {μ lam} hμ hlam ↦ ?_⟩
  intro A Rt P_AS x
  have hA := posDef_globalReducedMat (by omega : 0 < d) hfine hh hμ hlam
  have hPU := coarseDispProlongMat_mulVec_injective (d := d) hnH hm
  have hR : ∀ a, Function.Injective (patchRestrictMat (P.patchCells a))ᵀ.mulVec :=
    fun a ↦ patchRestrictMat_transpose_mulVec_injective (P.patchCells a)
  exact ⟨twoLevelSchwarzMatrix_lower_of_decomp hA hPU hPZ hR hC₀ (hdecomp hμ hlam) x,
    twoLevelSchwarzMatrix_energy_le hA hPU hPZ hR (globalReducedMat_def hfine h μ lam)
      (fun a ↦ posSemidef_vertexReducedMat hfine (by omega) hh hμ hlam a) P.color
      (fun i b ↦ (incidentCells b ∩ P.patchCells i).Nonempty)
      (fun i b hdisj ↦ vertexReducedMat_patch_supp hfine h μ lam P i b hdisj) P.hcol x⟩

/-- **Theorem 4.12 (general form, `\eqref{eq:uniformcondition}`)**:
for any kernel-compatible transfer `PZ` and admissible colored patches `P` (`0 < ω_s`,
`ω_s * P.cCol < 2`), there exists `C_TL > 0` independent of `μ > 0` and `lam ≥ 0` such that
`B_TL` is positive definite, `A_h^{1/2} B_TL A_h^{1/2}` is positive definite with spectral condition
number `≤ C_TL` and similar to `B_TL * A_h`, and `twoLevelAlgApply` coincides with `B_TL *ᵥ`. -/
theorem uniform_twoLevel_condition_bound_general {d nH m : ℕ} {NZ : Type*}
    [Fintype NZ] [DecidableEq NZ] (hd : 1 ≤ d) (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    (PZ : Matrix (GlobalDispDof d (nH * m)) NZ ℝ) (hPZ : Function.Injective PZ.mulVec)
    (P : ColoredVertexPatches d (nH * m)) {h β_d ω_s : ℝ} (hh : 0 < h)
    (hstab : IsDiscreteShearStable d (nH * m) (Nat.mul_pos hnH hm) h β_d)
    (hω_pos : 0 < ω_s) (hω_lt : ω_s * P.cCol < 2)
    (hPZ_ker : ∀ wZ : NZ → ℝ, Function.curry (PZ *ᵥ wZ) ∈ volumetricKernel h)
    {CZ : ℝ} (hCZ_pos : 0 < CZ)
    (hPZ_decomp : ∀ z : GlobalDispDof d (nH * m) → ℝ,
      Function.curry z ∈ volumetricKernel h →
      ∃ (wZ : NZ → ℝ)
        (zi : ∀ a : Vertex d (nH * m),
          { c : Cell d (nH * m) // c ∈ P.patchCells a } × Fin d → ℝ),
        z = PZ *ᵥ wZ +
            ∑ a : Vertex d (nH * m), (patchRestrictMat (P.patchCells a))ᵀ *ᵥ zi a ∧
          (∀ a : Vertex d (nH * m),
            Function.curry ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ zi a) ∈
              volumetricKernel h) ∧
          (PZ *ᵥ wZ) ⬝ᵥ (shearMat d (nH * m) (Nat.mul_pos hnH hm) h *ᵥ (PZ *ᵥ wZ)) +
            ∑ a : Vertex d (nH * m),
              ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ zi a) ⬝ᵥ
                (shearMat d (nH * m) (Nat.mul_pos hnH hm) h *ᵥ
                  ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ zi a)) ≤
            CZ * (z ⬝ᵥ (shearMat d (nH * m) (Nat.mul_pos hnH hm) h *ᵥ z))) :
    ∃ C_TL : ℝ, 0 < C_TL ∧
      ∀ {μ lam : ℝ}, 0 < μ → 0 ≤ lam →
        let A_h := globalReducedMat (d := d) (Nat.mul_pos hnH hm) h μ lam
        let PU := coarseDispProlongMat d nH m
        let R := fun a : Vertex d (nH * m) ↦ patchRestrictMat (P.patchCells a)
        let B_TL := twoLevelPrecond A_h (forwardSmoother A_h (colorOp A_h R P.color) ω_s)
          (splitCoarsePrecond A_h (coarseDispProlongMat d nH m) PZ)
        B_TL.PosDef ∧
          (∃ hSymm : (CFC.sqrt A_h * B_TL * CFC.sqrt A_h).PosDef, hSymm.spectralCond ≤ C_TL) ∧
          CFC.sqrt A_h * (B_TL * A_h) * (CFC.sqrt A_h)⁻¹ = CFC.sqrt A_h * B_TL * CFC.sqrt A_h ∧
          ∀ r, twoLevelAlgApply A_h PU PZ R P.color ω_s r = B_TL *ᵥ r := by
  have hfine : 0 < nH * m := Nat.mul_pos hnH hm
  have : Nonempty (GlobalDispDof d (nH * m)) := ⟨(fun _ ↦ ⟨0, hfine⟩, ⟨0, hd⟩)⟩
  obtain ⟨C₀, hC₀, hdecomp⟩ :=
    fullEnergyStableDecomp hd hnH hm PZ P hh hstab hPZ_ker hCZ_pos hPZ_decomp
  refine ⟨(hybridUpperConst P.Nc P.cCol ω_s * (2 + (P.Nc : ℝ) * P.cCol)) /
      (hybridLowerConst P.Nc P.cCol ω_s * C₀⁻¹),
    div_pos (mul_pos (hybridUpperConst_pos P.Nc P.cCol ω_s) (by have := P.hC_pos; positivity))
      (mul_pos (hybridLowerConst_pos P.Nc P.hC_pos hω_pos hω_lt) (inv_pos.mpr hC₀)),
    fun {μ lam} hμ hlam ↦ ?_⟩
  intro A_h PU R B_TL
  have hA := posDef_globalReducedMat (by omega : 0 < d) hfine hh hμ hlam
  have hPU := coarseDispProlongMat_mulVec_injective (d := d) hnH hm
  have hR : ∀ a, Function.Injective (R a)ᵀ.mulVec :=
    fun a ↦ patchRestrictMat_transpose_mulVec_injective (P.patchCells a)
  have hPAS_lo : ∀ v : GlobalDispDof d (nH * m) → ℝ,
      C₀⁻¹ * (v ⬝ᵥ (A_h *ᵥ v)) ≤
        v ⬝ᵥ (A_h *ᵥ (Matrix.additiveSchwarzMatrix (twoLevelSchwarzRestrict PU PZ R)
          (fun k ↦ Matrix.amgCoarseMatrix (twoLevelSchwarzRestrict PU PZ R k) A_h
            (twoLevelSchwarzRestrict PU PZ R k)ᵀ) A_h *ᵥ v)) := fun v ↦
    twoLevelSchwarzMatrix_lower_of_decomp hA hPU hPZ hR hC₀ (hdecomp hμ hlam) v
  let inNbr : Vertex d (nH * m) → Vertex d (nH * m) → Prop :=
    fun i b ↦ (incidentCells b ∩ P.patchCells i).Nonempty
  have hsupp : ∀ i b, ¬ inNbr i b → vertexReducedMat hfine h μ lam b * (R i)ᵀ = 0 :=
    fun i b hdisj ↦ vertexReducedMat_patch_supp hfine h μ lam P i b hdisj
  have hloc_psd := fun a ↦
    posSemidef_vertexReducedMat (d := d) hfine (Nat.ne_of_gt hd) hh hμ hlam a
  have hBTL_pd := posDef_twoLevelPrecond hA hPU hPZ hR (globalReducedMat_def hfine h μ lam)
    hloc_psd P.color inNbr hsupp P.hC_pos P.hcol hω_pos hω_lt (inv_pos.mpr hC₀) hPAS_lo
  have hBTL_det : IsUnit B_TL.det := (Matrix.isUnit_iff_isUnit_det B_TL).mp hBTL_pd.isUnit
  have hconj : CFC.sqrt A_h * (B_TL * A_h) * (CFC.sqrt A_h)⁻¹ =
      CFC.sqrt A_h * B_TL * CFC.sqrt A_h := by
    have hcs := Matrix.conj_sqrt_additiveSchwarzMatrix
      (fun _ : Unit ↦ (1 : Matrix (GlobalDispDof d (nH * m)) (GlobalDispDof d (nH * m)) ℝ))
      (fun _ ↦ B_TL⁻¹) hA
    simpa [Matrix.additiveSchwarzMatrix_def, Matrix.additiveSchwarzSymmMatrix_def,
      Matrix.additiveSchwarzPrecondInv_def, Matrix.nonsing_inv_nonsing_inv B_TL hBTL_det]
      using hcs
  exact ⟨hBTL_pd,
    spectralCond_sqrt_twoLevelPrecond_le_of_decomp hA hPU hPZ hR
      (globalReducedMat_def hfine h μ lam) hloc_psd P.color inNbr hsupp
      P.hC_pos P.hcol hω_pos hω_lt hC₀ (hdecomp hμ hlam),
    hconj,
    fun r ↦ twoLevelAlgApply_eq hA PU PZ R P.color ω_s r⟩

/-- **Theorem 4.12 in 2D (`\label{thm:uniformcondition}`, `\eqref{eq:uniformcondition}`)**:
uniform condition-number bound `κ(B_TL A_h) ≤ C_TL` independent of `μ > 0` and `lam ≥ 0` on
nested 2D Cartesian meshes with arbitrary admissible colored vertex patches `P`. -/
theorem uniform_twoLevel_condition_bound_2D {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    (P : ColoredVertexPatches 2 (nH * m)) {h β_2 ω_s : ℝ} (hh : 0 < h)
    (hstab : IsDiscreteShearStable 2 (nH * m) (Nat.mul_pos hnH hm) h β_2)
    (hω_pos : 0 < ω_s) (hω_lt : ω_s * P.cCol < 2) :
    ∃ C_TL : ℝ, 0 < C_TL ∧
      ∀ {μ lam : ℝ}, 0 < μ → 0 ≤ lam →
        let A_h := globalReducedMat (d := 2) (Nat.mul_pos hnH hm) h μ lam
        let PU := coarseDispProlongMat 2 nH m
        let PZ := kernelTransferMat2D nH m h
        let R := fun a : Vertex 2 (nH * m) ↦ patchRestrictMat (P.patchCells a)
        let B_TL := twoLevelPrecond A_h (forwardSmoother A_h (colorOp A_h R P.color) ω_s)
          (splitCoarsePrecond A_h (coarseDispProlongMat 2 nH m) (kernelTransferMat2D nH m h))
        B_TL.PosDef ∧
          (∃ hSymm : (CFC.sqrt A_h * B_TL * CFC.sqrt A_h).PosDef, hSymm.spectralCond ≤ C_TL) ∧
          CFC.sqrt A_h * (B_TL * A_h) * (CFC.sqrt A_h)⁻¹ = CFC.sqrt A_h * B_TL * CFC.sqrt A_h ∧
          ∀ r, twoLevelAlgApply A_h PU PZ R P.color ω_s r = B_TL *ᵥ r := by
  have hfine : 1 ≤ nH * m := Nat.mul_pos hnH hm
  refine uniform_twoLevel_condition_bound_general (by omega) hnH hm (kernelTransferMat2D nH m h)
    (kernelTransferMat2D_mulVec_injective hnH hm hh.ne') P hh hstab hω_pos hω_lt
    (curry_kernelTransferMat2D_mulVec_mem hnH hm hh)
    (CZ := max 1 (kernelDecompConst hfine (kernelTransferMat2D nH m h) P h))
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) fun z hz ↦ ?_
  obtain ⟨wZ, zi, hsum, hker, hen⟩ := kernel_twoGrid_decomposition_2D hnH hm P hh z hz
  exact ⟨wZ, zi, hsum, hker, hen.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (psd_nonneg_real (posDef_shearMat (by omega) hfine hh).posSemidef z))⟩

/-- **Theorem 4.12 in 3D (`\label{thm:uniformcondition}`, `\eqref{eq:uniformcondition}`)**:
uniform condition-number bound `κ(B_TL A_h) ≤ C_TL` independent of `μ > 0` and `lam ≥ 0` on
nested 3D Cartesian meshes with arbitrary admissible colored vertex patches `P`. -/
theorem uniform_twoLevel_condition_bound_3D {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    (P : ColoredVertexPatches 3 (nH * m)) {h β_3 ω_s : ℝ} (hh : 0 < h)
    (hstab : IsDiscreteShearStable 3 (nH * m) (Nat.mul_pos hnH hm) h β_3)
    (hω_pos : 0 < ω_s) (hω_lt : ω_s * P.cCol < 2) :
    ∃ C_TL : ℝ, 0 < C_TL ∧
      ∀ {μ lam : ℝ}, 0 < μ → 0 ≤ lam →
        let A_h := globalReducedMat (d := 3) (Nat.mul_pos hnH hm) h μ lam
        let PU := coarseDispProlongMat 3 nH m
        let PZ := kernelTransferMat3D nH m h
        let R := fun a : Vertex 3 (nH * m) ↦ patchRestrictMat (P.patchCells a)
        let B_TL := twoLevelPrecond A_h (forwardSmoother A_h (colorOp A_h R P.color) ω_s)
          (splitCoarsePrecond A_h (coarseDispProlongMat 3 nH m) (kernelTransferMat3D nH m h))
        B_TL.PosDef ∧
          (∃ hSymm : (CFC.sqrt A_h * B_TL * CFC.sqrt A_h).PosDef, hSymm.spectralCond ≤ C_TL) ∧
          CFC.sqrt A_h * (B_TL * A_h) * (CFC.sqrt A_h)⁻¹ = CFC.sqrt A_h * B_TL * CFC.sqrt A_h ∧
          ∀ r, twoLevelAlgApply A_h PU PZ R P.color ω_s r = B_TL *ᵥ r := by
  have hfine : 1 ≤ nH * m := Nat.mul_pos hnH hm
  refine uniform_twoLevel_condition_bound_general (by omega) hnH hm (kernelTransferMat3D nH m h)
    (kernelTransferMat3D_mulVec_injective hnH hm hh.ne') P hh hstab hω_pos hω_lt
    (curry_kernelTransferMat3D_mulVec_mem hnH hm hh)
    (CZ := max 1 (kernelDecompConst hfine (kernelTransferMat3D nH m h) P h))
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) fun z hz ↦ ?_
  obtain ⟨wZ, zi, hsum, hker, hen⟩ := kernel_twoGrid_decomposition_3D hnH hm P hh z hz
  exact ⟨wZ, zi, hsum, hker, hen.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (psd_nonneg_real (posDef_shearMat (by omega) hfine hh).posSemidef z))⟩

/-- Specialization of Theorem 4.12 to the paper's 2D symmetric enlarged vertex patches
`symm2DVertexPatches (nH * m)` with `25` colors, overlap constant `1`, and damping `ω_s = 1`. -/
theorem uniform_twoLevel_condition_bound_symm2D {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    {h β_2 : ℝ} (hh : 0 < h)
    (hstab : IsDiscreteShearStable 2 (nH * m) (Nat.mul_pos hnH hm) h β_2) :
    ∃ C_TL : ℝ, 0 < C_TL ∧
      ∀ {μ lam : ℝ}, 0 < μ → 0 ≤ lam →
        let P := symm2DVertexPatches (nH * m)
        let A_h := globalReducedMat (d := 2) (Nat.mul_pos hnH hm) h μ lam
        let PU := coarseDispProlongMat 2 nH m
        let PZ := kernelTransferMat2D nH m h
        let R := fun a : Vertex 2 (nH * m) ↦ patchRestrictMat (P.patchCells a)
        let B_TL := twoLevelPrecond A_h (forwardSmoother A_h (colorOp A_h R P.color) 1)
          (splitCoarsePrecond A_h (coarseDispProlongMat 2 nH m) (kernelTransferMat2D nH m h))
        B_TL.PosDef ∧
          (∃ hSymm : (CFC.sqrt A_h * B_TL * CFC.sqrt A_h).PosDef, hSymm.spectralCond ≤ C_TL) ∧
          CFC.sqrt A_h * (B_TL * A_h) * (CFC.sqrt A_h)⁻¹ = CFC.sqrt A_h * B_TL * CFC.sqrt A_h ∧
          ∀ r, twoLevelAlgApply A_h PU PZ R P.color 1 r = B_TL *ᵥ r :=
  uniform_twoLevel_condition_bound_2D hnH hm (symm2DVertexPatches (nH * m)) hh hstab one_pos
    (symm2DVertexPatches_damping_admissible (nH * m))

/-- Specialization of Theorem 4.12 to the paper's 3D positive-direction enlarged vertex patches
`pos3DVertexPatches (nH * m)` with `27` colors, overlap constant `8`, and damping `ω_s = 0.24`. -/
theorem uniform_twoLevel_condition_bound_pos3D {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    {h β_3 : ℝ} (hh : 0 < h)
    (hstab : IsDiscreteShearStable 3 (nH * m) (Nat.mul_pos hnH hm) h β_3) :
    ∃ C_TL : ℝ, 0 < C_TL ∧
      ∀ {μ lam : ℝ}, 0 < μ → 0 ≤ lam →
        let P := pos3DVertexPatches (nH * m)
        let A_h := globalReducedMat (d := 3) (Nat.mul_pos hnH hm) h μ lam
        let PU := coarseDispProlongMat 3 nH m
        let PZ := kernelTransferMat3D nH m h
        let R := fun a : Vertex 3 (nH * m) ↦ patchRestrictMat (P.patchCells a)
        let B_TL := twoLevelPrecond A_h (forwardSmoother A_h (colorOp A_h R P.color) 0.24)
          (splitCoarsePrecond A_h (coarseDispProlongMat 3 nH m) (kernelTransferMat3D nH m h))
        B_TL.PosDef ∧
          (∃ hSymm : (CFC.sqrt A_h * B_TL * CFC.sqrt A_h).PosDef, hSymm.spectralCond ≤ C_TL) ∧
          CFC.sqrt A_h * (B_TL * A_h) * (CFC.sqrt A_h)⁻¹ = CFC.sqrt A_h * B_TL * CFC.sqrt A_h ∧
          ∀ r, twoLevelAlgApply A_h PU PZ R P.color 0.24 r = B_TL *ᵥ r :=
  uniform_twoLevel_condition_bound_3D hnH hm (pos3DVertexPatches (nH * m)) hh hstab (by norm_num)
    (pos3DVertexPatches_damping_admissible (nH * m))

/-- Non-vacuous 2D domain witness: on the concrete `4 × 4` fine mesh (`nH = 2`, `m = 2`,
`h = 1 / 4`, `symm2DVertexPatches 4`, `ω_s = 1`), discrete shear stability holds unconditionally and
Theorem 4.12 yields a Lamé-parameter-uniform two-grid condition-number bound `C_TL > 0`. -/
theorem twoLevel_witness_2D :
    ∃ (β_2 C_TL : ℝ), 0 < β_2 ∧ 0 < C_TL ∧
      IsDiscreteShearStable 2 (2 * 2) (by omega) (1 / 4) β_2 ∧
      ∀ {μ lam : ℝ}, 0 < μ → 0 ≤ lam →
        let P := symm2DVertexPatches (2 * 2)
        let A_h := globalReducedMat (d := 2) (by omega : 0 < 2 * 2) (1 / 4) μ lam
        let PU := coarseDispProlongMat 2 2 2
        let PZ := kernelTransferMat2D 2 2 (1 / 4)
        let R := fun a : Vertex 2 (2 * 2) ↦ patchRestrictMat (P.patchCells a)
        let B_TL := twoLevelPrecond A_h (forwardSmoother A_h (colorOp A_h R P.color) 1)
          (splitCoarsePrecond A_h (coarseDispProlongMat 2 2 2) (kernelTransferMat2D 2 2 (1 / 4)))
        B_TL.PosDef ∧
          (∃ hSymm : (CFC.sqrt A_h * B_TL * CFC.sqrt A_h).PosDef, hSymm.spectralCond ≤ C_TL) ∧
          CFC.sqrt A_h * (B_TL * A_h) * (CFC.sqrt A_h)⁻¹ = CFC.sqrt A_h * B_TL * CFC.sqrt A_h ∧
          ∀ r, twoLevelAlgApply A_h PU PZ R P.color 1 r = B_TL *ᵥ r := by
  obtain ⟨β_2, hβ2_pos, hstab_all⟩ :=
    exists_discreteShearStable_grid (d := 2) (n := 2 * 2) (by omega) (by omega)
  obtain ⟨C_TL, hCTL_pos, hbound⟩ := uniform_twoLevel_condition_bound_symm2D (nH := 2) (m := 2)
    (by omega) (by omega) (by norm_num) (hstab_all (h := 1 / 4) (by norm_num))
  exact ⟨β_2, C_TL, hβ2_pos, hCTL_pos, hstab_all (h := 1 / 4) (by norm_num), hbound⟩

/-- Non-vacuous 3D domain witness: on the concrete `4 × 4 × 4` fine mesh (`nH = 2`, `m = 2`,
`h = 1 / 4`, `pos3DVertexPatches 4`, `ω_s = 0.24`), discrete shear stability holds unconditionally
and Theorem 4.12 yields a Lamé-parameter-uniform two-grid condition-number bound `C_TL > 0`. -/
theorem twoLevel_witness_3D :
    ∃ (β_3 C_TL : ℝ), 0 < β_3 ∧ 0 < C_TL ∧
      IsDiscreteShearStable 3 (2 * 2) (by omega) (1 / 4) β_3 ∧
      ∀ {μ lam : ℝ}, 0 < μ → 0 ≤ lam →
        let P := pos3DVertexPatches (2 * 2)
        let A_h := globalReducedMat (d := 3) (by omega : 0 < 2 * 2) (1 / 4) μ lam
        let PU := coarseDispProlongMat 3 2 2
        let PZ := kernelTransferMat3D 2 2 (1 / 4)
        let R := fun a : Vertex 3 (2 * 2) ↦ patchRestrictMat (P.patchCells a)
        let B_TL := twoLevelPrecond A_h (forwardSmoother A_h (colorOp A_h R P.color) 0.24)
          (splitCoarsePrecond A_h (coarseDispProlongMat 3 2 2) (kernelTransferMat3D 2 2 (1 / 4)))
        B_TL.PosDef ∧
          (∃ hSymm : (CFC.sqrt A_h * B_TL * CFC.sqrt A_h).PosDef, hSymm.spectralCond ≤ C_TL) ∧
          CFC.sqrt A_h * (B_TL * A_h) * (CFC.sqrt A_h)⁻¹ = CFC.sqrt A_h * B_TL * CFC.sqrt A_h ∧
          ∀ r, twoLevelAlgApply A_h PU PZ R P.color 0.24 r = B_TL *ᵥ r := by
  obtain ⟨β_3, hβ3_pos, hstab_all⟩ :=
    exists_discreteShearStable_grid (d := 3) (n := 2 * 2) (by omega) (by omega)
  obtain ⟨C_TL, hCTL_pos, hbound⟩ := uniform_twoLevel_condition_bound_pos3D (nH := 2) (m := 2)
    (by omega) (by omega) (by norm_num) (hstab_all (h := 1 / 4) (by norm_num))
  exact ⟨β_3, C_TL, hβ3_pos, hCTL_pos, hstab_all (h := 1 / 4) (by norm_num), hbound⟩

end UniformSpectralBounds

end Papers.arxiv_2609_38871
