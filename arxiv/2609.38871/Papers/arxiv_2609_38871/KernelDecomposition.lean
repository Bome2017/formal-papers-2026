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

public import Papers.arxiv_2609_38871.GlobalAssembly
public import Papers.arxiv_2609_38871.KernelTransfer
public import Papers.arxiv_2609_38871.QuasiInterpolation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Kernel Transfer Energy Equivalence and Two-Grid Space Decompositions

Matrix-level kernel transfer properties, uniform coarse-kernel energy equivalence (Corollary 4.8),
shear-stable two-grid displacement decomposition (Lemma 4.9), and exact local decomposition of the
incompressible kernel with finite stability constant `C_Z(h, H)` and infimum attainment (Lemma 4.10)
from Shubin Fu and Xiang Zhong, *A Kernel-Aware Two-Grid Preconditioner for Cell-Centered Nearly
Incompressible Elasticity* (`arXiv:2609.38871`,
`nearly-2g-arxiv.tex`, proved under standard Lean axioms).

## Main declarations

* **Section 3.2 & Corollary 4.8**: `posDef_shearMat`, `globalReducedMat_zero_lam_eq_smul_shearMat`,
  `kernelTransferMat2D_mulVec_injective`, `kernelTransferMat3D_mulVec_injective`,
  `discreteDiv_kernelTransferMat2D_mulVec`, `discreteDiv_kernelTransferMat3D_mulVec`,
  `volumetricMat_mulVec_eq_zero_of_mem_volumetricKernel`,
  `volumetricMat_mulVec_kernelTransferMat2D`, `volumetricMat_mulVec_kernelTransferMat3D`,
  `reducedMat_volumetricKernel_energy_equiv`, `cor_kerneltransfer_energy_equiv_2D`, and
  `cor_kerneltransfer_energy_equiv_3D`.
* **Lemma 4.9**: `shear_twoGrid_decomposition`.
* **Lemma 4.10**: `IsKernelDecomp`, `kernelDecompInf`, `kernelDecompConst`,
  `kernelDecompLocalConst`, `exists_local_kernel_decomp_2D`, `exists_local_kernel_decomp_3D`,
  `kernelDecompConst_bddAbove`, `kernelDecompConst_nonneg`, `kernelDecompConst_pos_of_exists`,
  `kernelDecompConst_pos_2D`, `kernelDecompConst_pos_3D`, `kernelDecompConst_anti_of_range_le`,
  `kernelDecompConst_le_local`, `kernelDecompConst_le_local_2D`, `kernelDecompConst_le_local_3D`,
  `kernel_twoGrid_decomposition`, `kernel_twoGrid_decomposition_2D`, and
  `kernel_twoGrid_decomposition_3D`.

## Source correspondence

`nearly-2g-arxiv.tex` (`arXiv:2609.38871`):

* Section 3.2 & Section 4.2:
  `kernelTransferMat2D_mulVec_injective`, `kernelTransferMat3D_mulVec_injective`,
  `discreteDiv_kernelTransferMat2D_mulVec`, `discreteDiv_kernelTransferMat3D_mulVec`,
  `volumetricMat_mulVec_kernelTransferMat2D`, `volumetricMat_mulVec_kernelTransferMat3D`,
  `reducedMat_volumetricKernel_energy_equiv`, `cor_kerneltransfer_energy_equiv_2D`,
  `cor_kerneltransfer_energy_equiv_3D`.
* Section 4.3:
  `shear_twoGrid_decomposition`.
* Section 4.3: `IsKernelDecomp`, `kernelDecompInf`, `kernelDecompConst`,
  `kernelDecompLocalConst`, `exists_local_kernel_decomp_2D`, `exists_local_kernel_decomp_3D`,
  `kernelDecompConst_bddAbove`, `kernelDecompConst_nonneg`, `kernelDecompConst_pos_2D`,
  `kernelDecompConst_pos_3D`, `kernelDecompConst_anti_of_range_le`, `kernelDecompConst_le_local`,
  `kernel_twoGrid_decomposition`, `kernel_twoGrid_decomposition_2D`,
  `kernel_twoGrid_decomposition_3D`.
-/

public section

namespace Papers.arxiv_2609_38871

open Matrix

/-! ### 1. Matrix-Level Kernel Transfer and Uniform Kernel Energy Equivalence (Corollary 4.8) -/

section KernelTransferEnergy

private lemma inv_smul_of_posDef {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.PosDef) {c : ℝ} (hc : c ≠ 0) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul, Matrix.mul_smul,
    Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM.isUnit),
    smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Positive definiteness of the fixed shear stiffness matrix `shearMat d n hn h`. -/
theorem posDef_shearMat {d n : ℕ} (hd : 0 < d) (hn : 0 < n) {h : ℝ} (hh : 0 < h) :
    (shearMat d n hn h).PosDef := by
  rw [shearMat_def]
  exact posDef_globalReducedMat hd hn hh one_pos le_rfl

/-- Exact scaling relation `globalReducedMat hn h μ 0 = μ • shearMat d n hn h`. -/
theorem globalReducedMat_zero_lam_eq_smul_shearMat {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {h μ : ℝ} (hh : 0 < h) (hμ : 0 < μ) :
    globalReducedMat (d := d) hn h μ 0 = μ • shearMat d n hn h := by
  rw [shearMat_def, globalReducedMat_eq_reducedMat hn hd.ne' hh hμ le_rfl,
    globalReducedMat_eq_reducedMat hn hd.ne' hh one_pos le_rfl,
    globalMσ_zero_lam hn hd.ne' h μ, globalMσ_zero_lam hn hd.ne' h 1]
  let M1 := (1 / (2 * (1 : ℝ))) • globalML2 (d := d) hn h
  have hM1 : M1.PosDef := (posDef_globalML2 d n hn hh).smul (by norm_num)
  have hC := globalC_transpose_mulVec_injective d n hn hh
  have hMμ : (1 / (2 * μ)) • globalML2 (d := d) hn h = μ⁻¹ • M1 := by
    dsimp only [M1]; rw [smul_smul]; congr 1; field_simp [hμ.ne']
  rw [hMμ]
  have hMinv : (μ⁻¹ • M1)⁻¹ = μ • M1⁻¹ := by
    rw [inv_smul_of_posDef hM1 (inv_ne_zero hμ.ne'), inv_inv]
  have hSγγ : (Matrix.schurComplement1 (μ⁻¹ • M1) (globalC hn h))⁻¹ =
      μ⁻¹ • (Matrix.schurComplement1 M1 (globalC hn h))⁻¹ := by
    rw [show Matrix.schurComplement1 (μ⁻¹ • M1) (globalC hn h) =
        μ • Matrix.schurComplement1 M1 (globalC hn h) by
      rw [Matrix.schurComplement1_def, Matrix.schurComplement1_def, hMinv]
      simp only [Matrix.mul_smul, Matrix.smul_mul]]
    exact inv_smul_of_posDef
      (hM1.posDef_schurComplement1 (Matrix.hasFullRowRank_iff_transpose_mulVec_injective.mpr hC))
      hμ.ne'
  rw [reducedMat_def, reducedMat_def, hSγγ]
  simp only [Matrix.schurComplement1_def, hMinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    smul_sub]
  dsimp only [M1]
  congr 1; congr 1; field_simp [hμ.ne']

/-- Full column rank (injectivity) of the 2D kernel transfer matrix `kernelTransferMat2D`. -/
theorem kernelTransferMat2D_mulVec_injective {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    {h : ℝ} (hh : h ≠ 0) :
    Function.Injective (kernelTransferMat2D nH m h).mulVec := by
  intro ψ₁ ψ₂ hEq
  refine kernelTransfer2D_injective hnH hm hh ?_
  ext c j
  have hp := congrFun hEq (c, j)
  rwa [kernelTransferMat2D_mulVec, kernelTransferMat2D_mulVec] at hp

/-- Full column rank (injectivity) of the 3D kernel transfer matrix `kernelTransferMat3D`. -/
theorem kernelTransferMat3D_mulVec_injective {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    {h : ℝ} (hh : h ≠ 0) :
    Function.Injective (kernelTransferMat3D nH m h).mulVec := by
  intro x₁ x₂ hEq
  apply (cotreeEdge3DEquiv nH).symm.injective
  refine kernelTransfer3D_injective hnH hm hh ?_
  ext c j
  have hp := congrFun hEq (c, j)
  rwa [kernelTransferMat3D_mulVec, kernelTransferMat3D_mulVec] at hp

/-- Kernel preservation `D_h (P_Z w_Z) = 0` for the 2D kernel transfer matrix. -/
theorem discreteDiv_kernelTransferMat2D_mulVec {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    {h : ℝ} (hh : 0 < h) (wZ : Potential2D nH) :
    discreteDiv h (Function.curry (kernelTransferMat2D nH m h *ᵥ wZ)) = 0 := by
  have hcur : Function.curry (kernelTransferMat2D nH m h *ᵥ wZ) = kernelTransfer2D nH m h wZ := by
    ext c j; exact kernelTransferMat2D_mulVec nH m h wZ c j
  rw [hcur, ← mem_volumetricKernel_iff]
  exact range_kernelTransfer2D_le_volumetricKernel hnH hm hh ⟨wZ, rfl⟩

/-- Range inclusion `Function.curry (P_Z w_Z) ∈ volumetricKernel h` in 2D. -/
theorem curry_kernelTransferMat2D_mulVec_mem {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    {h : ℝ} (hh : 0 < h) (wZ : Potential2D nH) :
    Function.curry (kernelTransferMat2D nH m h *ᵥ wZ) ∈ volumetricKernel h :=
  (mem_volumetricKernel_iff _).mpr (discreteDiv_kernelTransferMat2D_mulVec hnH hm hh wZ)

/-- Kernel preservation `D_h (P_Z w_Z) = 0` for the 3D kernel transfer matrix. -/
theorem discreteDiv_kernelTransferMat3D_mulVec {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    {h : ℝ} (hh : 0 < h) (wZ : CotreeDof3D nH → ℝ) :
    discreteDiv h (Function.curry (kernelTransferMat3D nH m h *ᵥ wZ)) = 0 := by
  have hcur : Function.curry (kernelTransferMat3D nH m h *ᵥ wZ) =
      kernelTransfer3D nH m h ((cotreeEdge3DEquiv nH).symm wZ) := by
    ext c j; exact kernelTransferMat3D_mulVec nH m h wZ c j
  rw [hcur, ← mem_volumetricKernel_iff]
  exact range_kernelTransfer3D_le_volumetricKernel hnH hm hh ⟨(cotreeEdge3DEquiv nH).symm wZ, rfl⟩

/-- Range inclusion `Function.curry (P_Z w_Z) ∈ volumetricKernel h` in 3D. -/
theorem curry_kernelTransferMat3D_mulVec_mem {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    {h : ℝ} (hh : 0 < h) (wZ : CotreeDof3D nH → ℝ) :
    Function.curry (kernelTransferMat3D nH m h *ᵥ wZ) ∈ volumetricKernel h :=
  (mem_volumetricKernel_iff _).mpr (discreteDiv_kernelTransferMat3D_mulVec hnH hm hh wZ)

/-- Any displacement vector in the volumetric kernel satisfies `volumetricMat d n h *ᵥ x = 0`. -/
theorem volumetricMat_mulVec_eq_zero_of_mem_volumetricKernel {d n : ℕ} {h : ℝ}
    {x : GlobalDispDof d n → ℝ} (hx : Function.curry x ∈ volumetricKernel h) :
    volumetricMat d n h *ᵥ x = 0 := by
  have hdiv : discreteDiv h (Function.curry x) = 0 := (mem_volumetricKernel_iff _).mp hx
  ext p
  simp only [mulVec, dotProduct, volumetricMat_def, Matrix.of_apply, Pi.zero_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have hinner : ∑ q : GlobalDispDof d n,
      (if p.1 ∈ incidentCells a then divWeight h a * sideSign a p.1 p.2 else 0) *
        (if q.1 ∈ incidentCells a then divWeight h a * sideSign a q.1 q.2 else 0) * x q =
      (if p.1 ∈ incidentCells a then divWeight h a * sideSign a p.1 p.2 else 0) *
        discreteDiv h (Function.curry x) a := by
    rw [discreteDiv_def, unweightedDiv_def, Finset.mul_sum, Finset.mul_sum, Fintype.sum_prod_type]
    refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦
      Finset.sum_eq_zero fun j _ ↦ by simp [hc]).symm.trans (Finset.sum_congr rfl fun c hc ↦ ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hc, ↓reduceIte, Function.curry_apply]
    ring
  rw [hinner, hdiv, Pi.zero_apply, mul_zero]

/-- Vanishing of the volumetric matrix action on the 2D kernel transfer image. -/
theorem volumetricMat_mulVec_kernelTransferMat2D {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    {h : ℝ} (hh : 0 < h) (wZ : Potential2D nH) :
    volumetricMat 2 (nH * m) h *ᵥ (kernelTransferMat2D nH m h *ᵥ wZ) = 0 :=
  volumetricMat_mulVec_eq_zero_of_mem_volumetricKernel
    (curry_kernelTransferMat2D_mulVec_mem hnH hm hh wZ)

/-- Vanishing of the volumetric quadratic form on the 2D kernel transfer image. -/
theorem dotProduct_volumetricMat_mulVec_kernelTransferMat2D {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    {h : ℝ} (hh : 0 < h) (wZ : Potential2D nH) :
    (kernelTransferMat2D nH m h *ᵥ wZ) ⬝ᵥ
      (volumetricMat 2 (nH * m) h *ᵥ (kernelTransferMat2D nH m h *ᵥ wZ)) = 0 := by
  rw [volumetricMat_mulVec_kernelTransferMat2D hnH hm hh wZ, dotProduct_zero]

/-- Vanishing of the volumetric matrix action on the 3D kernel transfer image. -/
theorem volumetricMat_mulVec_kernelTransferMat3D {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    {h : ℝ} (hh : 0 < h) (wZ : CotreeDof3D nH → ℝ) :
    volumetricMat 3 (nH * m) h *ᵥ (kernelTransferMat3D nH m h *ᵥ wZ) = 0 :=
  volumetricMat_mulVec_eq_zero_of_mem_volumetricKernel
    (curry_kernelTransferMat3D_mulVec_mem hnH hm hh wZ)

/-- Vanishing of the volumetric quadratic form on the 3D kernel transfer image. -/
theorem dotProduct_volumetricMat_mulVec_kernelTransferMat3D {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    {h : ℝ} (hh : 0 < h) (wZ : CotreeDof3D nH → ℝ) :
    (kernelTransferMat3D nH m h *ᵥ wZ) ⬝ᵥ
      (volumetricMat 3 (nH * m) h *ᵥ (kernelTransferMat3D nH m h *ᵥ wZ)) = 0 := by
  rw [volumetricMat_mulVec_kernelTransferMat3D hnH hm hh wZ, dotProduct_zero]

/-- Parameter-uniform energy equivalence `a_{0,h}(x, x) ≤ a_{λ,h}(x, x) ≤ C_* a_{0,h}(x, x)` on
any displacement vector `x` lying in the discrete volumetric kernel `volumetricKernel h`. -/
theorem reducedMat_volumetricKernel_energy_equiv {d : ℕ} (hd : 0 < d) :
    ∃ C_star : ℝ, 1 ≤ C_star ∧
      ∀ {n : ℕ} (hn : 0 < n) {h μ lam : ℝ}, 0 < h → 0 < μ → 0 ≤ lam →
        ∀ x : GlobalDispDof d n → ℝ, Function.curry x ∈ volumetricKernel h →
          x ⬝ᵥ (globalReducedMat hn h μ 0 *ᵥ x) ≤ x ⬝ᵥ (globalReducedMat hn h μ lam *ᵥ x) ∧
          x ⬝ᵥ (globalReducedMat hn h μ lam *ᵥ x) ≤
            C_star * (x ⬝ᵥ (globalReducedMat hn h μ 0 *ᵥ x)) := by
  obtain ⟨C_star, hC_ge, hs_eq⟩ := shearParamMat_equiv hd
  refine ⟨C_star, hC_ge, fun {n} hn {h μ lam} hh hμ hlam x hx ↦ ?_⟩
  have h0_eq : x ⬝ᵥ (globalReducedMat hn h μ 0 *ᵥ x) =
      μ * (x ⬝ᵥ (shearMat d n hn h *ᵥ x)) := by
    rw [globalReducedMat_zero_lam_eq_smul_shearMat hd hn hh hμ, smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  have hlam_eq : x ⬝ᵥ (globalReducedMat hn h μ lam *ᵥ x) =
      μ * (x ⬝ᵥ (shearParamMat d n hn h μ lam *ᵥ x)) := by
    have hex := congrArg (fun M ↦ μ * (x ⬝ᵥ (M *ᵥ x)))
      (exact_nearly_singular_form hd hn hh hμ hlam)
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul, add_mulVec, dotProduct_add,
      volumetricMat_mulVec_eq_zero_of_mem_volumetricKernel hx, dotProduct_zero, mul_zero,
      add_zero] at hex
    field_simp [hμ.ne'] at hex
    linarith
  obtain ⟨hlo, hhi⟩ := hs_eq hn hh hμ hlam x
  rw [h0_eq, hlam_eq]
  exact ⟨mul_le_mul_of_nonneg_left hlo hμ.le,
    (mul_le_mul_of_nonneg_left hhi hμ.le).trans_eq (by ring)⟩

/-- **Corollary 4.8 (`\label{cor:kerneltransfer}`, `\eqref{eq:coarsekernelenergy}`)**: uniform
coarse-kernel energy equivalence `a_{λ,h}(P_Z z_H, P_Z z_H) ≃ a_{0,h}(P_Z z_H, P_Z z_H)` in two
dimensions, uniformly in `h`, `μ`, and `lam`. -/
theorem cor_kerneltransfer_energy_equiv_2D :
    ∃ C_star : ℝ, 1 ≤ C_star ∧
      ∀ {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m) {h μ lam : ℝ},
        0 < h → 0 < μ → 0 ≤ lam → ∀ zH : Potential2D nH,
          (kernelTransferMat2D nH m h *ᵥ zH) ⬝ᵥ
              (globalReducedMat (Nat.mul_pos hnH hm) h μ 0 *ᵥ
                (kernelTransferMat2D nH m h *ᵥ zH)) ≤
            (kernelTransferMat2D nH m h *ᵥ zH) ⬝ᵥ
              (globalReducedMat (Nat.mul_pos hnH hm) h μ lam *ᵥ
                (kernelTransferMat2D nH m h *ᵥ zH)) ∧
          (kernelTransferMat2D nH m h *ᵥ zH) ⬝ᵥ
              (globalReducedMat (Nat.mul_pos hnH hm) h μ lam *ᵥ
                (kernelTransferMat2D nH m h *ᵥ zH)) ≤
            C_star * ((kernelTransferMat2D nH m h *ᵥ zH) ⬝ᵥ
              (globalReducedMat (Nat.mul_pos hnH hm) h μ 0 *ᵥ
                (kernelTransferMat2D nH m h *ᵥ zH))) := by
  obtain ⟨C_star, hC_ge, heq⟩ := reducedMat_volumetricKernel_energy_equiv (d := 2) (by omega)
  exact ⟨C_star, hC_ge, fun {nH m} hnH hm {h μ lam} hh hμ hlam zH ↦
    heq (Nat.mul_pos hnH hm) hh hμ hlam (kernelTransferMat2D nH m h *ᵥ zH)
      (curry_kernelTransferMat2D_mulVec_mem hnH hm hh zH)⟩

/-- **Corollary 4.8 (`\label{cor:kerneltransfer}`, `\eqref{eq:coarsekernelenergy}`)**: uniform
coarse-kernel energy equivalence `a_{λ,h}(P_Z z_H, P_Z z_H) ≃ a_{0,h}(P_Z z_H, P_Z z_H)` in three
dimensions, uniformly in `h`, `μ`, and `lam`. -/
theorem cor_kerneltransfer_energy_equiv_3D :
    ∃ C_star : ℝ, 1 ≤ C_star ∧
      ∀ {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m) {h μ lam : ℝ},
        0 < h → 0 < μ → 0 ≤ lam → ∀ zH : CotreeDof3D nH → ℝ,
          (kernelTransferMat3D nH m h *ᵥ zH) ⬝ᵥ
              (globalReducedMat (Nat.mul_pos hnH hm) h μ 0 *ᵥ
                (kernelTransferMat3D nH m h *ᵥ zH)) ≤
            (kernelTransferMat3D nH m h *ᵥ zH) ⬝ᵥ
              (globalReducedMat (Nat.mul_pos hnH hm) h μ lam *ᵥ
                (kernelTransferMat3D nH m h *ᵥ zH)) ∧
          (kernelTransferMat3D nH m h *ᵥ zH) ⬝ᵥ
              (globalReducedMat (Nat.mul_pos hnH hm) h μ lam *ᵥ
                (kernelTransferMat3D nH m h *ᵥ zH)) ≤
            C_star * ((kernelTransferMat3D nH m h *ᵥ zH) ⬝ᵥ
              (globalReducedMat (Nat.mul_pos hnH hm) h μ 0 *ᵥ
                (kernelTransferMat3D nH m h *ᵥ zH))) := by
  obtain ⟨C_star, hC_ge, heq⟩ := reducedMat_volumetricKernel_energy_equiv (d := 3) (by omega)
  exact ⟨C_star, hC_ge, fun {nH m} hnH hm {h μ lam} hh hμ hlam zH ↦
    heq (Nat.mul_pos hnH hm) hh hμ hlam (kernelTransferMat3D nH m h *ᵥ zH)
      (curry_kernelTransferMat3D_mulVec_mem hnH hm hh zH)⟩

end KernelTransferEnergy

/-! ### 2. Shear-Stable Two-Grid Decomposition (Lemma 4.9) -/

section ShearDecomposition

/-- **Lemma 4.9 (`\label{lem:shear-decomposition}`, `\eqref{eq:shear-stable-decomposition}`)**:
shear-stable two-grid decomposition of `GlobalDispDof d (nH * m) → ℝ` onto the coarse geometric
prolongation space and enlarged vertex-patch spaces, with stability constant `C_U > 0` depending
only on `d`, `m`, and `β_d`. -/
theorem shear_twoGrid_decomposition {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {β_d : ℝ}
    (hβ : 0 < β_d) :
    ∃ C_U : ℝ, 0 < C_U ∧
      ∀ {nH : ℕ} (hnH : 1 ≤ nH) (P : ColoredVertexPatches d (nH * m)) {h : ℝ},
        0 < h → IsDiscreteShearStable d (nH * m) (Nat.mul_pos hnH hm) h β_d →
        ∀ x : GlobalDispDof d (nH * m) → ℝ,
          ∃ (wU : Cell d nH × Fin d → ℝ)
            (wi : ∀ a : Vertex d (nH * m),
              { c : Cell d (nH * m) // c ∈ P.patchCells a } × Fin d → ℝ),
            x = coarseDispProlongMat d nH m *ᵥ wU +
              ∑ a : Vertex d (nH * m), (patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a ∧
            (coarseDispProlongMat d nH m *ᵥ wU) ⬝ᵥ
                (shearMat d (nH * m) (Nat.mul_pos hnH hm) h *ᵥ
                  (coarseDispProlongMat d nH m *ᵥ wU)) +
              ∑ a : Vertex d (nH * m),
                ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a) ⬝ᵥ
                  (shearMat d (nH * m) (Nat.mul_pos hnH hm) h *ᵥ
                    ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a)) ≤
              C_U * (x ⬝ᵥ (shearMat d (nH * m) (Nat.mul_pos hnH hm) h *ᵥ x)) := by
  obtain ⟨C_J, hCJ_pos, hjump⟩ := twoGridJumpDecomp hd hm
  obtain ⟨_, _, hred⟩ := reduced_operator_equivalence (by omega : 0 < d)
  refine ⟨2 * C_J / β_d ^ 2, by positivity, fun {nH} hnH P {h} hh hstab x ↦ ?_⟩
  have hfine : 0 < nH * m := Nat.mul_pos hnH hm
  obtain ⟨wU, wi, hdecomp, hJbound⟩ := hjump hnH P hh (Function.curry x)
  refine ⟨wU, wi, ?_, ?_⟩
  · simpa only [Function.uncurry_curry] using hdecomp
  · have hshear_eq : ∀ y : GlobalDispDof d (nH * m) → ℝ,
        2 * β_d ^ 2 * jumpSqNorm h (Function.curry y) ≤
          y ⬝ᵥ (shearMat d (nH * m) hfine h *ᵥ y) ∧
        y ⬝ᵥ (shearMat d (nH * m) hfine h *ᵥ y) ≤
          4 * jumpSqNorm h (Function.curry y) := fun y ↦ by
      have h1 := (hred hfine hh one_pos le_rfl hstab (Function.curry y)).2
      simpa only [dispVec_curry, shearMat_def, mul_one] using h1
    have hhi_U := (hshear_eq (coarseDispProlongMat d nH m *ᵥ wU)).2
    have hhi_i : ∑ a : Vertex d (nH * m),
        ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a) ⬝ᵥ
          (shearMat d (nH * m) hfine h *ᵥ
            ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a)) ≤
        4 * ∑ a : Vertex d (nH * m),
          jumpSqNorm h (Function.curry ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ ↦ (hshear_eq _).2
    have hlo_x := (hshear_eq x).1
    have hβ2_ne : β_d ^ 2 ≠ 0 := pow_ne_zero 2 hβ.ne'
    calc (coarseDispProlongMat d nH m *ᵥ wU) ⬝ᵥ
            (shearMat d (nH * m) hfine h *ᵥ (coarseDispProlongMat d nH m *ᵥ wU)) +
          ∑ a : Vertex d (nH * m),
            ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a) ⬝ᵥ
              (shearMat d (nH * m) hfine h *ᵥ
                ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a))
        ≤ 4 * (jumpSqNorm h (Function.curry (coarseDispProlongMat d nH m *ᵥ wU)) +
            ∑ a : Vertex d (nH * m),
              jumpSqNorm h (Function.curry ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a))) := by
          linarith
      _ ≤ 4 * (C_J * jumpSqNorm h (Function.curry x)) :=
          mul_le_mul_of_nonneg_left hJbound (by norm_num)
      _ = (2 * C_J / β_d ^ 2) * (2 * β_d ^ 2 * jumpSqNorm h (Function.curry x)) := by
          field_simp [hβ2_ne]; ring
      _ ≤ (2 * C_J / β_d ^ 2) * (x ⬝ᵥ (shearMat d (nH * m) hfine h *ᵥ x)) :=
          mul_le_mul_of_nonneg_left hlo_x (by positivity)

end ShearDecomposition

/-! ### 3. Exact Local Decomposition of the Incompressible Kernel (Lemma 4.10) -/

section KernelDecomposition

/-- **Lemma 4.10 (`\label{lem:kernel-decomposition}`, `\eqref{eq:kernel-decomposition-constant}`)**:
predicate characterizing an exact kernel-compatible decomposition `z = zZ + ∑ a, zPatch a` with
`zZ ∈ range(PZ)` and `zPatch a ∈ V_a ∩ Z_h`. -/
def IsKernelDecomp {d n : ℕ} {NZ : Type*} [Fintype NZ]
    (PZ : Matrix (GlobalDispDof d n) NZ ℝ) (P : ColoredVertexPatches d n) (h : ℝ)
    (z zZ : GlobalDispDof d n → ℝ) (zPatch : Vertex d n → GlobalDispDof d n → ℝ) : Prop :=
  z = zZ + ∑ a : Vertex d n, zPatch a ∧
    (∃ wZ : NZ → ℝ, zZ = PZ *ᵥ wZ) ∧
    ∀ a : Vertex d n,
      (∃ wa : { c : Cell d n // c ∈ P.patchCells a } × Fin d → ℝ,
        zPatch a = (patchRestrictMat (P.patchCells a))ᵀ *ᵥ wa) ∧
      Function.curry (zPatch a) ∈ volumetricKernel h

/-- Definitional expansion of `IsKernelDecomp`. -/
theorem IsKernelDecomp_def {d n : ℕ} {NZ : Type*} [Fintype NZ]
    (PZ : Matrix (GlobalDispDof d n) NZ ℝ) (P : ColoredVertexPatches d n) (h : ℝ)
    (z zZ : GlobalDispDof d n → ℝ) (zPatch : Vertex d n → GlobalDispDof d n → ℝ) :
    IsKernelDecomp PZ P h z zZ zPatch ↔
      z = zZ + ∑ a : Vertex d n, zPatch a ∧
        (∃ wZ : NZ → ℝ, zZ = PZ *ᵥ wZ) ∧
        ∀ a : Vertex d n,
          (∃ wa : { c : Cell d n // c ∈ P.patchCells a } × Fin d → ℝ,
            zPatch a = (patchRestrictMat (P.patchCells a))ᵀ *ᵥ wa) ∧
          Function.curry (zPatch a) ∈ volumetricKernel h := Iff.rfl

/-- **Lemma 4.10 (`\label{lem:kernel-decomposition}`, `\eqref{eq:kernel-decomposition-constant}`)**:
infimum of the shear-energy ratio over all kernel-compatible decompositions of `z`. -/
noncomputable def kernelDecompInf {d n : ℕ} {NZ : Type*} [Fintype NZ] (hn : 0 < n)
    (PZ : Matrix (GlobalDispDof d n) NZ ℝ) (P : ColoredVertexPatches d n) (h : ℝ)
    (z : GlobalDispDof d n → ℝ) : ℝ :=
  sInf { r : ℝ | ∃ (zZ : GlobalDispDof d n → ℝ) (zPatch : Vertex d n → GlobalDispDof d n → ℝ),
    IsKernelDecomp PZ P h z zZ zPatch ∧
    r = (zZ ⬝ᵥ (shearMat d n hn h *ᵥ zZ) +
          ∑ a : Vertex d n, zPatch a ⬝ᵥ (shearMat d n hn h *ᵥ zPatch a)) /
        (z ⬝ᵥ (shearMat d n hn h *ᵥ z)) }

/-- Definitional expansion of `kernelDecompInf`. -/
theorem kernelDecompInf_def {d n : ℕ} {NZ : Type*} [Fintype NZ] (hn : 0 < n)
    (PZ : Matrix (GlobalDispDof d n) NZ ℝ) (P : ColoredVertexPatches d n) (h : ℝ)
    (z : GlobalDispDof d n → ℝ) :
    kernelDecompInf hn PZ P h z =
      sInf { r : ℝ | ∃ (zZ : GlobalDispDof d n → ℝ) (zPatch : Vertex d n → GlobalDispDof d n → ℝ),
        IsKernelDecomp PZ P h z zZ zPatch ∧
        r = (zZ ⬝ᵥ (shearMat d n hn h *ᵥ zZ) +
              ∑ a : Vertex d n, zPatch a ⬝ᵥ (shearMat d n hn h *ᵥ zPatch a)) /
            (z ⬝ᵥ (shearMat d n hn h *ᵥ z)) } := by rfl

/-- **Lemma 4.10 (`\label{lem:kernel-decomposition}`, `\eqref{eq:kernel-decomposition-constant}`)**:
kernel decomposition stability constant `C_Z(h, H)` over nonzero volumetric-kernel vectors. -/
noncomputable def kernelDecompConst {d n : ℕ} {NZ : Type*} [Fintype NZ] (hn : 0 < n)
    (PZ : Matrix (GlobalDispDof d n) NZ ℝ) (P : ColoredVertexPatches d n) (h : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ z : GlobalDispDof d n → ℝ,
    z ≠ 0 ∧ Function.curry z ∈ volumetricKernel h ∧ r = kernelDecompInf hn PZ P h z }

/-- Definitional expansion of `kernelDecompConst`. -/
theorem kernelDecompConst_def {d n : ℕ} {NZ : Type*} [Fintype NZ] (hn : 0 < n)
    (PZ : Matrix (GlobalDispDof d n) NZ ℝ) (P : ColoredVertexPatches d n) (h : ℝ) :
    kernelDecompConst hn PZ P h =
      sSup { r : ℝ | ∃ z : GlobalDispDof d n → ℝ,
        z ≠ 0 ∧ Function.curry z ∈ volumetricKernel h ∧
        r = kernelDecompInf hn PZ P h z } := by rfl

/-- **Lemma 4.10 (`\label{lem:kernel-decomposition}`, `\eqref{eq:kernel-decomposition-constant}`)**:
purely local (`w_Z = 0`) kernel decomposition stability constant. -/
noncomputable def kernelDecompLocalConst {d n : ℕ} (hn : 0 < n)
    (P : ColoredVertexPatches d n) (h : ℝ) : ℝ :=
  kernelDecompConst hn (0 : Matrix (GlobalDispDof d n) (Fin 0) ℝ) P h

/-- Definitional expansion of `kernelDecompLocalConst`. -/
theorem kernelDecompLocalConst_def {d n : ℕ} (hn : 0 < n)
    (P : ColoredVertexPatches d n) (h : ℝ) :
    kernelDecompLocalConst hn P h =
      kernelDecompConst hn (0 : Matrix (GlobalDispDof d n) (Fin 0) ℝ) P h := by rfl

private lemma isKernelDecomp_add {d n : ℕ} {NZ : Type*} [Fintype NZ]
    {PZ : Matrix (GlobalDispDof d n) NZ ℝ} {P : ColoredVertexPatches d n} {h : ℝ}
    {z₁ z₂ zZ₁ zZ₂ : GlobalDispDof d n → ℝ}
    {zPatch₁ zPatch₂ : Vertex d n → GlobalDispDof d n → ℝ}
    (h₁ : IsKernelDecomp PZ P h z₁ zZ₁ zPatch₁)
    (h₂ : IsKernelDecomp PZ P h z₂ zZ₂ zPatch₂) :
    IsKernelDecomp PZ P h (z₁ + z₂) (zZ₁ + zZ₂) (zPatch₁ + zPatch₂) := by
  rcases h₁ with ⟨hsum₁, ⟨w₁, hw₁⟩, hp₁⟩
  rcases h₂ with ⟨hsum₂, ⟨w₂, hw₂⟩, hp₂⟩
  refine ⟨?_, ⟨w₁ + w₂, by rw [mulVec_add, ← hw₁, ← hw₂]⟩, fun a ↦ ?_⟩
  · simp only [Pi.add_apply, Finset.sum_add_distrib]
    rw [hsum₁, hsum₂]; abel
  · rcases hp₁ a with ⟨⟨wa₁, hwa₁⟩, hk₁⟩
    rcases hp₂ a with ⟨⟨wa₂, hwa₂⟩, hk₂⟩
    refine ⟨⟨wa₁ + wa₂, by rw [mulVec_add, ← hwa₁, ← hwa₂]; rfl⟩, ?_⟩
    have hcur : Function.curry ((zPatch₁ + zPatch₂) a) =
        Function.curry (zPatch₁ a) + Function.curry (zPatch₂ a) := rfl
    rw [hcur]
    exact Submodule.add_mem _ hk₁ hk₂

private lemma isKernelDecomp_smul {d n : ℕ} {NZ : Type*} [Fintype NZ]
    {PZ : Matrix (GlobalDispDof d n) NZ ℝ} {P : ColoredVertexPatches d n} {h : ℝ}
    (c : ℝ) {z zZ : GlobalDispDof d n → ℝ}
    {zPatch : Vertex d n → GlobalDispDof d n → ℝ}
    (h₁ : IsKernelDecomp PZ P h z zZ zPatch) :
    IsKernelDecomp PZ P h (c • z) (c • zZ) (c • zPatch) := by
  rcases h₁ with ⟨hsum, ⟨w, hw⟩, hp⟩
  refine ⟨?_, ⟨c • w, by rw [mulVec_smul, ← hw]⟩, fun a ↦ ?_⟩
  · rw [hsum, smul_add, Finset.smul_sum]; rfl
  · rcases hp a with ⟨⟨wa, hwa⟩, hk⟩
    refine ⟨⟨c • wa, by rw [mulVec_smul, ← hwa]; rfl⟩, ?_⟩
    have hcur : Function.curry ((c • zPatch) a) = c • Function.curry (zPatch a) := rfl
    rw [hcur]
    exact Submodule.smul_mem _ c hk

private lemma isKernelDecomp_zero {d n : ℕ} {NZ : Type*} [Fintype NZ]
    (PZ : Matrix (GlobalDispDof d n) NZ ℝ) (P : ColoredVertexPatches d n) (h : ℝ) :
    IsKernelDecomp PZ P h 0 0 0 := by
  refine ⟨by simp, ⟨0, by simp⟩, fun a ↦ ⟨⟨0, by simp⟩, ?_⟩⟩
  change (0 : DispSpace d n) ∈ volumetricKernel h
  exact Submodule.zero_mem _

private lemma isKernelDecomp_sum {d n : ℕ} {NZ ι : Type*} [Fintype NZ]
    {PZ : Matrix (GlobalDispDof d n) NZ ℝ} {P : ColoredVertexPatches d n} {h : ℝ}
    (s : Finset ι) (z zZ : ι → GlobalDispDof d n → ℝ)
    (zPatch : ι → Vertex d n → GlobalDispDof d n → ℝ)
    (hs : ∀ i ∈ s, IsKernelDecomp PZ P h (z i) (zZ i) (zPatch i)) :
    IsKernelDecomp PZ P h (∑ i ∈ s, z i) (∑ i ∈ s, zZ i) (∑ i ∈ s, zPatch i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isKernelDecomp_zero PZ P h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact isKernelDecomp_add (hs a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))

private lemma exists_local_kernel_decomp_of_basis {d n : ℕ} {ι : Type*} [Fintype ι]
    (P : ColoredVertexPatches d n) (h : ℝ) (basisVec : ι → DispSpace d n)
    (hmem : ∀ i, basisVec i ∈ volumetricKernel h)
    (hsupp : ∀ i, ∃ a : Vertex d n, ∀ c : Cell d n, c ∉ incidentCells a → basisVec i c = 0)
    (hspan : ∀ v ∈ volumetricKernel h, ∃ coeff : ι → ℝ, ∑ i, coeff i • basisVec i = v)
    (z : GlobalDispDof d n → ℝ) (hz : Function.curry z ∈ volumetricKernel h) :
    ∃ zPatch : Vertex d n → GlobalDispDof d n → ℝ,
      IsKernelDecomp (0 : Matrix (GlobalDispDof d n) (Fin 0) ℝ) P h z 0 zPatch := by
  classical
  obtain ⟨coeff, hcoeff⟩ := hspan (Function.curry z) hz
  let assign : ι → Vertex d n := fun i ↦ Classical.choose (hsupp i)
  have hassign : ∀ i c, c ∉ incidentCells (assign i) → basisVec i c = 0 :=
    fun i ↦ Classical.choose_spec (hsupp i)
  let zPatch : Vertex d n → GlobalDispDof d n → ℝ := fun a ↦
    ∑ i ∈ Finset.univ.filter (fun i ↦ assign i = a), coeff i • dispVec (basisVec i)
  refine ⟨zPatch, ?_, ⟨Fin.elim0, by simp⟩, fun a ↦ ⟨?_, ?_⟩⟩
  · rw [zero_add]
    have hfib : ∑ a : Vertex d n, zPatch a = ∑ i : ι, coeff i • dispVec (basisVec i) := by
      dsimp only [zPatch]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    rw [hfib]
    ext ⟨c, j⟩
    have hval := congrFun (congrFun hcoeff c) j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dispVec_apply,
      Function.curry_apply] using hval.symm
  · refine ⟨patchRestrictMat (P.patchCells a) *ᵥ zPatch a, ?_⟩
    ext ⟨c, j⟩
    rw [patchRestrictMat_transpose_mulVec_apply]
    by_cases hc : c ∈ P.patchCells a
    · simp [hc]
    · simp only [hc, ↓reduceDIte]
      dsimp only [zPatch]
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have ha : assign i = a := (Finset.mem_filter.mp hi).2
      have hnotinc : c ∉ incidentCells (assign i) := fun hinc ↦
        hc (P.enlarges a (ha ▸ hinc))
      have hzero : basisVec i c = 0 := hassign i c hnotinc
      simp [Pi.smul_apply, dispVec_apply, hzero]
  · have hcur : Function.curry (zPatch a) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ assign i = a), coeff i • basisVec i := by
      ext c j
      simp [zPatch, Finset.sum_apply, Pi.smul_apply, dispVec_apply]
    rw [hcur]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hmem i)

/-- **Lemma 4.10 (`\label{lem:kernel-decomposition}`, `\eqref{eq:kernel-decomposition-constant}`)**:
exact purely local (`z_Z = 0`) kernel decomposition in 2D using nodal basis curls. -/
theorem exists_local_kernel_decomp_2D {n : ℕ} (hn : 1 ≤ n) (P : ColoredVertexPatches 2 n)
    {h : ℝ} (hh : 0 < h) (z : GlobalDispDof 2 n → ℝ)
    (hz : Function.curry z ∈ volumetricKernel h) :
    ∃ zPatch : Vertex 2 n → GlobalDispDof 2 n → ℝ,
      IsKernelDecomp (0 : Matrix (GlobalDispDof 2 n) (Fin 0) ℝ) P h z 0 zPatch := by
  refine exists_local_kernel_decomp_of_basis P h
    (fun p : Fin (n - 1) × Fin (n - 1) ↦ curlDisp2D n h (Pi.single p 1))
    (fun p ↦ by rw [← range_curlDisp2D_eq_volumetricKernel hn hh]; exact ⟨Pi.single p 1, rfl⟩)
    (fun p ↦ curlDisp2D_basis_support n h p)
    (fun v hv ↦ ?_) z hz
  rw [← range_curlDisp2D_eq_volumetricKernel hn hh] at hv
  obtain ⟨ψ, rfl⟩ := hv
  refine ⟨ψ, ?_⟩
  have hrepr : ∑ p : Fin (n - 1) × Fin (n - 1), ψ p • Pi.single p (1 : ℝ) = ψ := by
    ext q; simp [Finset.sum_apply, Pi.single_apply]
  calc ∑ p : Fin (n - 1) × Fin (n - 1), ψ p • curlDisp2D n h (Pi.single p 1)
      = ∑ p : Fin (n - 1) × Fin (n - 1), curlDisp2D n h (ψ p • Pi.single p 1) :=
        Finset.sum_congr rfl fun p _ ↦ (map_smul _ _ _).symm
    _ = curlDisp2D n h (∑ p : Fin (n - 1) × Fin (n - 1), ψ p • Pi.single p 1) :=
        (map_sum _ _ _).symm
    _ = curlDisp2D n h ψ := congrArg _ hrepr

/-- **Lemma 4.10 (`\label{lem:kernel-decomposition}`, `\eqref{eq:kernel-decomposition-constant}`)**:
exact purely local (`z_Z = 0`) kernel decomposition in 3D using tree-cotree basis curls. -/
theorem exists_local_kernel_decomp_3D {n : ℕ} (hn : 1 ≤ n) (P : ColoredVertexPatches 3 n)
    {h : ℝ} (hh : 0 < h) (z : GlobalDispDof 3 n → ℝ)
    (hz : Function.curry z ∈ volumetricKernel h) :
    ∃ zPatch : Vertex 3 n → GlobalDispDof 3 n → ℝ,
      IsKernelDecomp (0 : Matrix (GlobalDispDof 3 n) (Fin 0) ℝ) P h z 0 zPatch := by
  refine exists_local_kernel_decomp_of_basis P h
    (fun idx : CotreeDof3D n ↦ curlDisp3D n h (gaugeInject3D n (cotreeBasis n idx)))
    (fun idx ↦ by
      rw [← range_curlDisp3D_comp_gaugeInject3D_eq_volumetricKernel hn hh]
      exact ⟨cotreeBasis n idx, rfl⟩)
    (fun idx ↦ curlDisp3D_cotreeBasis_support hn h idx)
    (fun v hv ↦ ?_) z hz
  rw [← range_curlDisp3D_comp_gaugeInject3D_eq_volumetricKernel hn hh] at hv
  obtain ⟨e, rfl⟩ := hv
  refine ⟨cotreeEdge3DEquiv n e, ?_⟩
  have hrepr := cotreeBasis_sum_repr n e
  let K3 := (curlDisp3D n h).comp (gaugeInject3D n)
  calc ∑ idx : CotreeDof3D n, cotreeEdge3DEquiv n e idx • K3 (cotreeBasis n idx)
      = ∑ idx : CotreeDof3D n, K3 (cotreeEdge3DEquiv n e idx • cotreeBasis n idx) :=
        Finset.sum_congr rfl fun idx _ ↦ (map_smul _ _ _).symm
    _ = K3 (∑ idx : CotreeDof3D n, cotreeEdge3DEquiv n e idx • cotreeBasis n idx) :=
        (map_sum _ _ _).symm
    _ = K3 e := congrArg _ hrepr

private lemma sum_quad_le_card_mul_sum_quad {α β : Type*} [Fintype α] [Fintype β]
    {S : Matrix α α ℝ} (hS : S.PosSemidef) (f : β → α → ℝ) :
    (∑ i : β, f i) ⬝ᵥ (S *ᵥ ∑ i : β, f i) ≤
      (Fintype.card β : ℝ) * ∑ i : β, f i ⬝ᵥ (S *ᵥ f i) := by
  have hsymm := hS.isHermitian.isSymm
  have hnn : 0 ≤ ∑ i : β, ∑ j : β, (f i - f j) ⬝ᵥ (S *ᵥ (f i - f j)) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
      simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg (f i - f j)
  have hexp : ∑ i : β, ∑ j : β, (f i - f j) ⬝ᵥ (S *ᵥ (f i - f j)) =
      2 * (Fintype.card β : ℝ) * (∑ i : β, f i ⬝ᵥ (S *ᵥ f i)) -
        2 * ((∑ i : β, f i) ⬝ᵥ (S *ᵥ ∑ j : β, f j)) := by
    have hpt : ∀ i j : β, (f i - f j) ⬝ᵥ (S *ᵥ (f i - f j)) =
        f i ⬝ᵥ (S *ᵥ f i) + f j ⬝ᵥ (S *ᵥ f j) - 2 * (f i ⬝ᵥ (S *ᵥ f j)) := fun i j ↦ by
      have hcomm : f j ⬝ᵥ (S *ᵥ f i) = f i ⬝ᵥ (S *ᵥ f j) := hsymm.dotProduct_mulVec_comm
      rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcomm]
      ring
    have hcross : (∑ i : β, f i) ⬝ᵥ (S *ᵥ ∑ j : β, f j) =
        ∑ i : β, ∑ j : β, f i ⬝ᵥ (S *ᵥ f j) := by
      rw [sum_dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Matrix.mulVecLin_apply, map_sum, dotProduct_sum]
      exact Finset.sum_congr rfl fun j _ ↦ rfl
    have hsum1 : ∑ i : β, ∑ _j : β, f i ⬝ᵥ (S *ᵥ f i) =
        (Fintype.card β : ℝ) * ∑ i : β, f i ⬝ᵥ (S *ᵥ f i) := by
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    have hsum2 : ∑ _i : β, ∑ j : β, f j ⬝ᵥ (S *ᵥ f j) =
        (Fintype.card β : ℝ) * ∑ j : β, f j ⬝ᵥ (S *ᵥ f j) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum1, hsum2, hcross]
    ring
  have h2 : 2 * ((Fintype.card β : ℝ) * ∑ i : β, f i ⬝ᵥ (S *ᵥ f i)) =
      2 * (Fintype.card β : ℝ) * ∑ i : β, f i ⬝ᵥ (S *ᵥ f i) := by ring
  linarith

private lemma posDef_quad_coercive {α : Type*} [Fintype α]
    {S : Matrix α α ℝ} (hS : S.PosDef) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : α → ℝ, m * ‖x‖ ^ 2 ≤ x ⬝ᵥ (S *ᵥ x) := by
  by_cases hne : Nonempty α
  · obtain ⟨a₀⟩ := hne
    let sp : Set (α → ℝ) := Metric.sphere (0 : α → ℝ) 1
    let u₀ : α → ℝ := fun _ ↦ 1
    have hu₀_norm : ‖u₀‖ = 1 := by
      rw [Pi.norm_def]
      have hsup : Finset.univ.sup (fun i : α ↦ ‖u₀ i‖₊) = 1 := by
        apply le_antisymm
        · exact Finset.sup_le fun _ _ ↦ by simp [u₀]
        · simpa [u₀] using Finset.le_sup (f := fun i : α ↦ ‖u₀ i‖₊) (Finset.mem_univ a₀)
      simp [hsup]
    have hsp_ne : sp.Nonempty := ⟨u₀, by simp [sp, hu₀_norm]⟩
    have hcont : Continuous fun x : α → ℝ ↦ x ⬝ᵥ (S *ᵥ x) :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    obtain ⟨u_min, hu_mem, hmin⟩ := (isCompact_sphere (0 : α → ℝ) 1).exists_isMinOn
      hsp_ne hcont.continuousOn
    have hu_ne : u_min ≠ 0 := fun h0 ↦ by simp [h0] at hu_mem
    have hm_pos : 0 < u_min ⬝ᵥ (S *ᵥ u_min) := by
      simpa only [star_trivial] using hS.dotProduct_mulVec_pos hu_ne
    refine ⟨u_min ⬝ᵥ (S *ᵥ u_min), hm_pos, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u := ‖x‖⁻¹ • x
      have hu : u ∈ sp := by simp [sp, u, norm_smul, inv_mul_cancel₀ hnx.ne']
      have hle : u_min ⬝ᵥ (S *ᵥ u_min) ≤ u ⬝ᵥ (S *ᵥ u) := hmin hu
      simp only [u, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hle
      have hle' := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖x‖)
      have hcancel : ‖x‖ ^ 2 * (‖x‖⁻¹ * (‖x‖⁻¹ * (x ⬝ᵥ (S *ᵥ x)))) = x ⬝ᵥ (S *ᵥ x) := by
        field_simp [hnx.ne']
      linarith
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have hx : x = 0 := funext fun a ↦ (hne ⟨a⟩).elim
    simp [hx]

private lemma rayleigh_quotient_bdd_of_posDef {ι : Type*} [Fintype ι]
    {G J : Matrix ι ι ℝ} (hG : G.PosDef) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ x : ι → ℝ, x ⬝ᵥ (J *ᵥ x) ≤ Λ * (x ⬝ᵥ (G *ᵥ x)) := by
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    let sp : Set (ι → ℝ) := Metric.sphere (0 : ι → ℝ) 1
    let u₀ : ι → ℝ := fun _ ↦ 1
    have hu₀_norm : ‖u₀‖ = 1 := by
      rw [Pi.norm_def]
      have hsup : Finset.univ.sup (fun i : ι ↦ ‖u₀ i‖₊) = 1 := by
        apply le_antisymm
        · exact Finset.sup_le fun _ _ ↦ by simp [u₀]
        · simpa [u₀] using Finset.le_sup (f := fun i : ι ↦ ‖u₀ i‖₊) (Finset.mem_univ i₀)
      simp [hsup]
    have hsp_ne : sp.Nonempty := ⟨u₀, by simp [sp, hu₀_norm]⟩
    have hG_cont : Continuous fun x : ι → ℝ ↦ x ⬝ᵥ (G *ᵥ x) :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    have hJ_cont : Continuous fun x : ι → ℝ ↦ x ⬝ᵥ (J *ᵥ x) :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    have hrat_cont : ContinuousOn (fun x : ι → ℝ ↦ (x ⬝ᵥ (J *ᵥ x)) / (x ⬝ᵥ (G *ᵥ x))) sp :=
      hJ_cont.continuousOn.div hG_cont.continuousOn fun u hu ↦ by
        have hu_ne : u ≠ 0 := fun h0 ↦ by simp [sp, h0] at hu
        exact ne_of_gt (by simpa only [star_trivial] using hG.dotProduct_mulVec_pos hu_ne)
    obtain ⟨u_max, _, hmax⟩ := (isCompact_sphere (0 : ι → ℝ) 1).exists_isMaxOn hsp_ne hrat_cont
    let Λ := max 0 ((u_max ⬝ᵥ (J *ᵥ u_max)) / (u_max ⬝ᵥ (G *ᵥ u_max)))
    refine ⟨Λ, le_max_left _ _, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u := ‖x‖⁻¹ • x
      have hu : u ∈ sp := by simp [sp, u, norm_smul, inv_mul_cancel₀ hnx.ne']
      have hu_ne : u ≠ 0 := fun h0 ↦ by simp [sp, h0] at hu
      have hGu_pos : 0 < u ⬝ᵥ (G *ᵥ u) := by
        simpa only [star_trivial] using hG.dotProduct_mulVec_pos hu_ne
      have hle : (u ⬝ᵥ (J *ᵥ u)) / (u ⬝ᵥ (G *ᵥ u)) ≤ Λ :=
        (hmax hu).trans (le_max_right _ _)
      have hmul : u ⬝ᵥ (J *ᵥ u) ≤ Λ * (u ⬝ᵥ (G *ᵥ u)) := (div_le_iff₀ hGu_pos).mp hle
      simp only [u, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hmul
      have hmul' := mul_le_mul_of_nonneg_left hmul (sq_nonneg ‖x‖)
      have hcJ : ‖x‖ ^ 2 * (‖x‖⁻¹ * (‖x‖⁻¹ * (x ⬝ᵥ (J *ᵥ x)))) = x ⬝ᵥ (J *ᵥ x) := by
        field_simp [hnx.ne']
      have hcG : ‖x‖ ^ 2 * (Λ * (‖x‖⁻¹ * (‖x‖⁻¹ * (x ⬝ᵥ (G *ᵥ x))))) =
          Λ * (x ⬝ᵥ (G *ᵥ x)) := by
        field_simp [hnx.ne']
      linarith
  · refine ⟨0, le_rfl, fun x ↦ ?_⟩
    have hx : x = 0 := funext fun i ↦ (hne ⟨i⟩).elim
    simp [hx]

/-- Nonnegativity of `kernelDecompInf` for all `0 < d`, `0 < n`, `0 < h`. -/
theorem kernelDecompInf_nonneg {d n : ℕ} {NZ : Type*} [Fintype NZ]
    (hd : 0 < d) (hn : 0 < n) (PZ : Matrix (GlobalDispDof d n) NZ ℝ)
    (P : ColoredVertexPatches d n) {h : ℝ} (hh : 0 < h) (z : GlobalDispDof d n → ℝ) :
    0 ≤ kernelDecompInf hn PZ P h z := by
  rw [kernelDecompInf_def]
  have hS := (posDef_shearMat hd hn hh).posSemidef
  refine Real.sInf_nonneg ?_
  rintro r ⟨zZ, zPatch, _, rfl⟩
  refine div_nonneg (add_nonneg ?_ (Finset.sum_nonneg fun a _ ↦ ?_)) ?_
  · simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg zZ
  · simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg (zPatch a)
  · simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg z

/-- **Lemma 4.10 (`\label{lem:kernel-decomposition}`, `\eqref{eq:kernel-decomposition-constant}`)**:
nonnegativity of `kernelDecompConst` for all `0 < d`, `0 < n`, `0 < h`. -/
theorem kernelDecompConst_nonneg {d n : ℕ} {NZ : Type*} [Fintype NZ]
    (hd : 0 < d) (hn : 0 < n) (PZ : Matrix (GlobalDispDof d n) NZ ℝ)
    (P : ColoredVertexPatches d n) {h : ℝ} (hh : 0 < h) :
    0 ≤ kernelDecompConst hn PZ P h := by
  rw [kernelDecompConst_def]
  refine Real.sSup_nonneg ?_
  rintro r ⟨z, _, _, rfl⟩
  exact kernelDecompInf_nonneg hd hn PZ P hh z

private def curryDispLin (d n : ℕ) : (GlobalDispDof d n → ℝ) →ₗ[ℝ] DispSpace d n where
  toFun := Function.curry
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Lemma 4.10 (`\label{lem:kernel-decomposition}`, `\eqref{eq:kernel-decomposition-constant}`)**:
finiteness (`BddAbove`) of the supremum defining `kernelDecompConst` via the Gram and
local-decomposition Rayleigh quotient (`G_h` and `J_{Z,h}`). -/
theorem kernelDecompConst_bddAbove {d n : ℕ} {NZ : Type*} [Fintype NZ]
    (hd : 0 < d) (hn : 0 < n) (PZ : Matrix (GlobalDispDof d n) NZ ℝ)
    (P : ColoredVertexPatches d n) {h : ℝ} (hh : 0 < h)
    (hdecomp : ∀ z : GlobalDispDof d n → ℝ, Function.curry z ∈ volumetricKernel h →
      ∃ zZ zPatch, IsKernelDecomp PZ P h z zZ zPatch) :
    BddAbove { r : ℝ | ∃ z : GlobalDispDof d n → ℝ,
      z ≠ 0 ∧ Function.curry z ∈ volumetricKernel h ∧ r = kernelDecompInf hn PZ P h z } := by
  classical
  let Zsub : Submodule ℝ (GlobalDispDof d n → ℝ) :=
    (volumetricKernel (d := d) (n := n) h).comap (curryDispLin d n)
  obtain ⟨k, ⟨b⟩⟩ : ∃ k : ℕ, Nonempty (Module.Basis (Fin k) ℝ Zsub) :=
    ⟨_, ⟨Module.finBasis ℝ Zsub⟩⟩
  have hchoice : ∀ j : Fin k, ∃ zZ zPatch, IsKernelDecomp PZ P h (b j).1 zZ zPatch :=
    fun j ↦ hdecomp (b j).1 (b j).2
  let zZb : Fin k → GlobalDispDof d n → ℝ := fun j ↦ Classical.choose (hchoice j)
  let zPb : Fin k → Vertex d n → GlobalDispDof d n → ℝ :=
    fun j ↦ Classical.choose (Classical.choose_spec (hchoice j))
  have hdecb : ∀ j : Fin k, IsKernelDecomp PZ P h (b j).1 (zZb j) (zPb j) :=
    fun j ↦ Classical.choose_spec (Classical.choose_spec (hchoice j))
  let Kmat : Matrix (GlobalDispDof d n) (Fin k) ℝ := Matrix.of fun p j ↦ (b j).1 p
  let Zmat : Matrix (GlobalDispDof d n) (Fin k) ℝ := Matrix.of fun p j ↦ zZb j p
  let Pmat : Vertex d n → Matrix (GlobalDispDof d n) (Fin k) ℝ :=
    fun a ↦ Matrix.of fun p j ↦ zPb j a p
  have hK_mulVec : ∀ x : Fin k → ℝ, Kmat *ᵥ x = ∑ j : Fin k, x j • (b j).1 := fun x ↦ by
    ext p; simp [Kmat, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hZ_mulVec : ∀ x : Fin k → ℝ, Zmat *ᵥ x = ∑ j : Fin k, x j • zZb j := fun x ↦ by
    ext p; simp [Zmat, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hP_mulVec : ∀ (a : Vertex d n) (x : Fin k → ℝ),
      Pmat a *ᵥ x = ∑ j : Fin k, x j • zPb j a := fun a x ↦ by
    ext p; simp [Pmat, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hK_inj : Function.Injective Kmat.mulVec := by
    intro x₁ x₂ hEq
    have hlin : ∑ j : Fin k, x₁ j • b j = ∑ j : Fin k, x₂ j • b j := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum, SetLike.val_smul, ← hK_mulVec] using hEq
    funext j
    have hrepr := congrArg (fun v ↦ b.repr v j) hlin
    simpa [Finsupp.single_apply] using hrepr
  let S := shearMat d n hn h
  have hS : S.PosDef := posDef_shearMat hd hn hh
  let Gh : Matrix (Fin k) (Fin k) ℝ := Kmatᵀ * S * Kmat
  let Jh : Matrix (Fin k) (Fin k) ℝ :=
    Zmatᵀ * S * Zmat + ∑ a : Vertex d n, (Pmat a)ᵀ * S * Pmat a
  have hG_quad : ∀ x : Fin k → ℝ, x ⬝ᵥ (Gh *ᵥ x) = (Kmat *ᵥ x) ⬝ᵥ (S *ᵥ (Kmat *ᵥ x)) :=
    fun x ↦ by
      dsimp only [Gh]
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
        transpose_transpose]
  have hJ_quad : ∀ x : Fin k → ℝ,
      x ⬝ᵥ (Jh *ᵥ x) = (Zmat *ᵥ x) ⬝ᵥ (S *ᵥ (Zmat *ᵥ x)) +
        ∑ a : Vertex d n, (Pmat a *ᵥ x) ⬝ᵥ (S *ᵥ (Pmat a *ᵥ x)) := fun x ↦ by
    dsimp only [Jh]
    rw [Matrix.add_mulVec, dotProduct_add, sum_mulVec, dotProduct_sum]
    congr 1
    · rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
        transpose_transpose]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
        transpose_transpose]
  have hGh_pd : Gh.PosDef := by
    have hsymm : Gh.IsSymm := by
      rw [Matrix.IsSymm]; dsimp only [Gh]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose,
        hS.isHermitian.isSymm.eq, Matrix.mul_assoc]
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsymm) fun x hx ↦ ?_
    rw [star_trivial, hG_quad]
    have hKx : Kmat *ᵥ x ≠ 0 := fun h0 ↦ hx (hK_inj (by rw [h0, mulVec_zero]))
    simpa only [star_trivial] using hS.dotProduct_mulVec_pos hKx
  obtain ⟨Λ, _, hΛ⟩ := rayleigh_quotient_bdd_of_posDef (J := Jh) hGh_pd
  refine ⟨Λ, ?_⟩
  rintro r ⟨z, hz_ne, hz_mem, rfl⟩
  let x : Fin k → ℝ := fun j ↦ b.repr ⟨z, hz_mem⟩ j
  have hKx : Kmat *ᵥ x = z := by
    rw [hK_mulVec]
    have hsum := b.sum_repr ⟨z, hz_mem⟩
    simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val hsum
  have hdec_x : IsKernelDecomp PZ P h z (Zmat *ᵥ x) (fun a ↦ Pmat a *ᵥ x) := by
    have hsum_dec := isKernelDecomp_sum Finset.univ
      (fun j ↦ x j • (b j).1) (fun j ↦ x j • zZb j) (fun j ↦ x j • zPb j)
      (fun j _ ↦ isKernelDecomp_smul (x j) (hdecb j))
    have h1 : ∑ j : Fin k, x j • (b j).1 = z := by rw [← hK_mulVec, hKx]
    have h2 : ∑ j : Fin k, x j • zZb j = Zmat *ᵥ x := (hZ_mulVec x).symm
    have h3 : ∑ j : Fin k, x j • zPb j = fun a ↦ Pmat a *ᵥ x := by
      ext a p; rw [hP_mulVec]; simp [Finset.sum_apply]
    rwa [h1, h2, h3] at hsum_dec
  have hGz_pos : 0 < z ⬝ᵥ (S *ᵥ z) := by
    simpa only [star_trivial] using hS.dotProduct_mulVec_pos hz_ne
  rw [kernelDecompInf_def]
  have hcsInf : sInf { r : ℝ | ∃ (zZ : GlobalDispDof d n → ℝ)
      (zPatch : Vertex d n → GlobalDispDof d n → ℝ), IsKernelDecomp PZ P h z zZ zPatch ∧
      r = (zZ ⬝ᵥ (shearMat d n hn h *ᵥ zZ) +
            ∑ a : Vertex d n, zPatch a ⬝ᵥ (shearMat d n hn h *ᵥ zPatch a)) /
          (z ⬝ᵥ (shearMat d n hn h *ᵥ z)) } ≤
      ((Zmat *ᵥ x) ⬝ᵥ (shearMat d n hn h *ᵥ (Zmat *ᵥ x)) +
        ∑ a : Vertex d n, (Pmat a *ᵥ x) ⬝ᵥ (shearMat d n hn h *ᵥ (Pmat a *ᵥ x))) /
      (z ⬝ᵥ (shearMat d n hn h *ᵥ z)) := by
    refine csInf_le ⟨0, ?_⟩ ⟨Zmat *ᵥ x, fun a ↦ Pmat a *ᵥ x, hdec_x, rfl⟩
    rintro r' ⟨zZ', zPatch', _, rfl⟩
    refine div_nonneg (add_nonneg ?_ (Finset.sum_nonneg fun a _ ↦ ?_)) hGz_pos.le
    · simpa only [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg zZ'
    · simpa only [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg (zPatch' a)
  refine hcsInf.trans ?_
  rw [div_le_iff₀ hGz_pos]
  change ((Zmat *ᵥ x) ⬝ᵥ (S *ᵥ (Zmat *ᵥ x)) +
      ∑ a : Vertex d n, (Pmat a *ᵥ x) ⬝ᵥ (S *ᵥ (Pmat a *ᵥ x))) ≤ Λ * (z ⬝ᵥ (S *ᵥ z))
  rw [← hJ_quad x, ← hKx, ← hG_quad x]
  exact hΛ x

/-- **Lemma 4.10 (`\label{lem:kernel-decomposition}`, `\eqref{eq:kernel-decomposition-constant}`)**:
strict positivity of `kernelDecompConst` whenever the volumetric kernel is nontrivial. -/
theorem kernelDecompConst_pos_of_exists {d n : ℕ} {NZ : Type*} [Fintype NZ]
    (hd : 0 < d) (hn : 0 < n) (PZ : Matrix (GlobalDispDof d n) NZ ℝ)
    (P : ColoredVertexPatches d n) {h : ℝ} (hh : 0 < h)
    (hdecomp : ∀ z : GlobalDispDof d n → ℝ, Function.curry z ∈ volumetricKernel h →
      ∃ zZ zPatch, IsKernelDecomp PZ P h z zZ zPatch)
    (hnt : ∃ z : GlobalDispDof d n → ℝ, z ≠ 0 ∧ Function.curry z ∈ volumetricKernel h) :
    0 < kernelDecompConst hn PZ P h := by
  obtain ⟨z, hz_ne, hz_mem⟩ := hnt
  have hS := posDef_shearMat hd hn hh
  have hSz_pos : 0 < z ⬝ᵥ (shearMat d n hn h *ᵥ z) := by
    simpa only [star_trivial] using hS.dotProduct_mulVec_pos hz_ne
  have hN_pos : (0 : ℝ) < (Fintype.card (Vertex d n) + 1 : ℝ) := by positivity
  have hinf_ge : (1 : ℝ) / (Fintype.card (Vertex d n) + 1 : ℝ) ≤ kernelDecompInf hn PZ P h z := by
    obtain ⟨zZ₀, zP₀, hdec₀⟩ := hdecomp z hz_mem
    rw [kernelDecompInf_def]
    refine le_csInf ⟨_, zZ₀, zP₀, hdec₀, rfl⟩ ?_
    rintro r ⟨zZ, zPatch, hdec, rfl⟩
    rw [div_le_div_iff₀ hN_pos hSz_pos, one_mul]
    let f : Option (Vertex d n) → GlobalDispDof d n → ℝ := fun o ↦
      match o with
      | none => zZ
      | some a => zPatch a
    have hcs := sum_quad_le_card_mul_sum_quad hS.posSemidef f
    have hsum_f : ∑ o : Option (Vertex d n), f o = z := by
      rw [Fintype.sum_option]; exact hdec.1.symm
    have hsum_q : ∑ o : Option (Vertex d n), f o ⬝ᵥ (shearMat d n hn h *ᵥ f o) =
        zZ ⬝ᵥ (shearMat d n hn h *ᵥ zZ) +
          ∑ a : Vertex d n, zPatch a ⬝ᵥ (shearMat d n hn h *ᵥ zPatch a) := by
      rw [Fintype.sum_option]
    rw [hsum_f, hsum_q, Fintype.card_option, Nat.cast_add, Nat.cast_one] at hcs
    linarith
  have hle : kernelDecompInf hn PZ P h z ≤ kernelDecompConst hn PZ P h := by
    rw [kernelDecompConst_def]
    exact le_csSup (kernelDecompConst_bddAbove hd hn PZ P hh hdecomp) ⟨z, hz_ne, hz_mem, rfl⟩
  exact lt_of_lt_of_le (div_pos one_pos hN_pos) (hinf_ge.trans hle)

/-- **Lemma 4.10 (`\label{lem:kernel-decomposition}`, `\eqref{eq:kernel-decomposition-constant}`)**:
strict positivity `0 < kernelDecompConst` in 2D whenever `2 ≤ n`. -/
theorem kernelDecompConst_pos_2D {n : ℕ} {NZ : Type*} [Fintype NZ] (hn : 2 ≤ n)
    (PZ : Matrix (GlobalDispDof 2 n) NZ ℝ) (P : ColoredVertexPatches 2 n)
    {h : ℝ} (hh : 0 < h) :
    0 < kernelDecompConst (by omega : 0 < n) PZ P h := by
  have hdecomp : ∀ z : GlobalDispDof 2 n → ℝ, Function.curry z ∈ volumetricKernel h →
      ∃ zZ zPatch, IsKernelDecomp PZ P h z zZ zPatch := fun z hz ↦ by
    obtain ⟨zPatch, hsum, _, hp⟩ := exists_local_kernel_decomp_2D (by omega) P hh z hz
    exact ⟨0, zPatch, hsum, ⟨0, by simp⟩, hp⟩
  refine kernelDecompConst_pos_of_exists (by omega) (by omega) PZ P hh hdecomp ?_
  have hfr : 0 < Module.finrank ℝ (volumetricKernel (d := 2) (n := n) h) := by
    rw [finrank_volumetricKernel_two (by omega) hh]; exact pow_pos (by omega) 2
  have hne : volumetricKernel (d := 2) (n := n) h ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hfr; exact lt_irrefl 0 hfr
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨dispVec v, fun h0 ↦ hv_ne (dispVec_injective (h0.trans (by ext ⟨c, j⟩; rfl))),
    by simpa using hv_mem⟩

/-- **Lemma 4.10 (`\label{lem:kernel-decomposition}`, `\eqref{eq:kernel-decomposition-constant}`)**:
strict positivity `0 < kernelDecompConst` in 3D whenever `2 ≤ n`. -/
theorem kernelDecompConst_pos_3D {n : ℕ} {NZ : Type*} [Fintype NZ] (hn : 2 ≤ n)
    (PZ : Matrix (GlobalDispDof 3 n) NZ ℝ) (P : ColoredVertexPatches 3 n)
    {h : ℝ} (hh : 0 < h) :
    0 < kernelDecompConst (by omega : 0 < n) PZ P h := by
  have hdecomp : ∀ z : GlobalDispDof 3 n → ℝ, Function.curry z ∈ volumetricKernel h →
      ∃ zZ zPatch, IsKernelDecomp PZ P h z zZ zPatch := fun z hz ↦ by
    obtain ⟨zPatch, hsum, _, hp⟩ := exists_local_kernel_decomp_3D (by omega) P hh z hz
    exact ⟨0, zPatch, hsum, ⟨0, by simp⟩, hp⟩
  refine kernelDecompConst_pos_of_exists (by omega) (by omega) PZ P hh hdecomp ?_
  have hfr : 0 < Module.finrank ℝ (volumetricKernel (d := 3) (n := n) h) := by
    rw [finrank_volumetricKernel_three (by omega) hh]
    exact Nat.mul_pos (pow_pos (by omega) 2) (by omega)
  have hne : volumetricKernel (d := 3) (n := n) h ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hfr; exact lt_irrefl 0 hfr
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨dispVec v, fun h0 ↦ hv_ne (dispVec_injective (h0.trans (by ext ⟨c, j⟩; rfl))),
    by simpa using hv_mem⟩

/-- **Lemma 4.10 (`\label{lem:kernel-decomposition}`, `\eqref{eq:kernel-decomposition-constant}`)**:
monotonicity of `kernelDecompConst`: enlarging the coarse kernel space cannot increase
`C_Z(h, H)`. -/
theorem kernelDecompConst_anti_of_range_le {d n : ℕ} {NZ₁ NZ₂ : Type*}
    [Fintype NZ₁] [Fintype NZ₂] (hd : 0 < d) (hn : 0 < n)
    (PZ₁ : Matrix (GlobalDispDof d n) NZ₁ ℝ) (PZ₂ : Matrix (GlobalDispDof d n) NZ₂ ℝ)
    (P : ColoredVertexPatches d n) {h : ℝ} (hh : 0 < h)
    (hrange : ∀ w₁ : NZ₁ → ℝ, ∃ w₂ : NZ₂ → ℝ, PZ₁ *ᵥ w₁ = PZ₂ *ᵥ w₂)
    (hdecomp₁ : ∀ z : GlobalDispDof d n → ℝ, Function.curry z ∈ volumetricKernel h →
      ∃ zZ zPatch, IsKernelDecomp PZ₁ P h z zZ zPatch) :
    kernelDecompConst hn PZ₂ P h ≤ kernelDecompConst hn PZ₁ P h := by
  let T₁ := { r : ℝ | ∃ z : GlobalDispDof d n → ℝ,
    z ≠ 0 ∧ Function.curry z ∈ volumetricKernel h ∧ r = kernelDecompInf hn PZ₁ P h z }
  let T₂ := { r : ℝ | ∃ z : GlobalDispDof d n → ℝ,
    z ≠ 0 ∧ Function.curry z ∈ volumetricKernel h ∧ r = kernelDecompInf hn PZ₂ P h z }
  change sSup T₂ ≤ sSup T₁
  by_cases hne : T₂.Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨z, hz_ne, hz_mem, rfl⟩
    have hinf_le : kernelDecompInf hn PZ₂ P h z ≤ kernelDecompInf hn PZ₁ P h z := by
      obtain ⟨zZ₁, zP₁, hdec₁⟩ := hdecomp₁ z hz_mem
      have hS := (posDef_shearMat hd hn hh).posSemidef
      rw [kernelDecompInf_def, kernelDecompInf_def]
      refine csInf_le_csInf ⟨0, ?_⟩ ⟨_, zZ₁, zP₁, hdec₁, rfl⟩ ?_
      · rintro r' ⟨zZ', zP', _, rfl⟩
        refine div_nonneg (add_nonneg ?_ (Finset.sum_nonneg fun a _ ↦ ?_)) ?_
        · simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg zZ'
        · simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg (zP' a)
        · simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg z
      · rintro r' ⟨zZ', zP', ⟨hsum, ⟨w₁, hw₁⟩, hp⟩, rfl⟩
        obtain ⟨w₂, hw₂⟩ := hrange w₁
        exact ⟨zZ', zP', ⟨hsum, ⟨w₂, hw₁.trans hw₂⟩, hp⟩, rfl⟩
    exact hinf_le.trans (le_csSup (kernelDecompConst_bddAbove hd hn PZ₁ P hh hdecomp₁)
      ⟨z, hz_ne, hz_mem, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact kernelDecompConst_nonneg hd hn PZ₁ P hh

/-- **Lemma 4.10 (`\label{lem:kernel-decomposition}`, `\eqref{eq:kernel-decomposition-constant}`,
`\eqref{eq:nullspace-condition}`)**: adding any coarse kernel space `V_H^Z = range(PZ)`
cannot increase `C_Z(h, H)` beyond the purely local constant `kernelDecompLocalConst`. -/
theorem kernelDecompConst_le_local {d n : ℕ} {NZ : Type*} [Fintype NZ]
    (hd : 0 < d) (hn : 0 < n) (PZ : Matrix (GlobalDispDof d n) NZ ℝ)
    (P : ColoredVertexPatches d n) {h : ℝ} (hh : 0 < h)
    (hlocal : ∀ z : GlobalDispDof d n → ℝ, Function.curry z ∈ volumetricKernel h →
      ∃ zPatch, IsKernelDecomp (0 : Matrix (GlobalDispDof d n) (Fin 0) ℝ) P h z 0 zPatch) :
    kernelDecompConst hn PZ P h ≤ kernelDecompLocalConst hn P h :=
  kernelDecompConst_anti_of_range_le hd hn (0 : Matrix (GlobalDispDof d n) (Fin 0) ℝ) PZ P hh
    (fun _ ↦ ⟨0, by simp⟩) (fun z hz ↦ by obtain ⟨zP, hdec⟩ := hlocal z hz; exact ⟨0, zP, hdec⟩)

/-- **Lemma 4.10 (`\label{lem:kernel-decomposition}`, `\eqref{eq:kernel-decomposition-constant}`,
`\eqref{eq:nullspace-condition}`)**: adding any coarse kernel space in 2D cannot increase
`C_Z(h, H)` beyond the local constant. -/
theorem kernelDecompConst_le_local_2D {n : ℕ} {NZ : Type*} [Fintype NZ] (hn : 1 ≤ n)
    (PZ : Matrix (GlobalDispDof 2 n) NZ ℝ) (P : ColoredVertexPatches 2 n)
    {h : ℝ} (hh : 0 < h) :
    kernelDecompConst hn PZ P h ≤ kernelDecompLocalConst hn P h :=
  kernelDecompConst_le_local (by omega) hn PZ P hh (exists_local_kernel_decomp_2D hn P hh)

/-- **Lemma 4.10 (`\label{lem:kernel-decomposition}`, `\eqref{eq:kernel-decomposition-constant}`,
`\eqref{eq:nullspace-condition}`)**: adding any coarse kernel space in 3D cannot increase
`C_Z(h, H)` beyond the local constant. -/
theorem kernelDecompConst_le_local_3D {n : ℕ} {NZ : Type*} [Fintype NZ] (hn : 1 ≤ n)
    (PZ : Matrix (GlobalDispDof 3 n) NZ ℝ) (P : ColoredVertexPatches 3 n)
    {h : ℝ} (hh : 0 < h) :
    kernelDecompConst hn PZ P h ≤ kernelDecompLocalConst hn P h :=
  kernelDecompConst_le_local (by omega) hn PZ P hh (exists_local_kernel_decomp_3D hn P hh)

private lemma continuous_sum_finset {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_min_kernelDecomp {d n : ℕ} {NZ : Type*} [Fintype NZ]
    (hd : 0 < d) (hn : 0 < n) (PZ : Matrix (GlobalDispDof d n) NZ ℝ)
    (P : ColoredVertexPatches d n) {h : ℝ} (hh : 0 < h)
    (z : GlobalDispDof d n → ℝ)
    (hex : ∃ zZ zPatch, IsKernelDecomp PZ P h z zZ zPatch) :
    ∃ (zZ : GlobalDispDof d n → ℝ) (zPatch : Vertex d n → GlobalDispDof d n → ℝ),
      IsKernelDecomp PZ P h z zZ zPatch ∧
      ∀ zZ' zPatch', IsKernelDecomp PZ P h z zZ' zPatch' →
        zZ ⬝ᵥ (shearMat d n hn h *ᵥ zZ) +
          ∑ a : Vertex d n, zPatch a ⬝ᵥ (shearMat d n hn h *ᵥ zPatch a) ≤
        zZ' ⬝ᵥ (shearMat d n hn h *ᵥ zZ') +
          ∑ a : Vertex d n, zPatch' a ⬝ᵥ (shearMat d n hn h *ᵥ zPatch' a) := by
  let V := GlobalDispDof d n → ℝ
  let S := shearMat d n hn h
  have hS := posDef_shearMat hd hn hh
  let E : V × (Vertex d n → V) → ℝ :=
    fun q ↦ q.1 ⬝ᵥ (S *ᵥ q.1) + ∑ a : Vertex d n, q.2 a ⬝ᵥ (S *ᵥ q.2 a)
  have hquad_cont : Continuous fun v : V ↦ v ⬝ᵥ (S *ᵥ v) :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hE_cont : Continuous E :=
    (hquad_cont.comp continuous_fst).add
      (continuous_sum_finset Finset.univ
        (fun a (q : V × (Vertex d n → V)) ↦ q.2 a ⬝ᵥ (S *ᵥ q.2 a)) fun a _ ↦
        hquad_cont.comp ((continuous_apply a).comp continuous_snd))
  let F : Set (V × (Vertex d n → V)) := { q | IsKernelDecomp PZ P h z q.1 q.2 }
  have hF_closed : IsClosed F := by
    let F₁ : Set (V × (Vertex d n → V)) := { q | q.1 + ∑ a : Vertex d n, q.2 a = z }
    let F₂ : Set (V × (Vertex d n → V)) := { q | q.1 ∈ LinearMap.range (Matrix.mulVecLin PZ) }
    let F₃ : Vertex d n → Set (V × (Vertex d n → V)) := fun a ↦
      { q | q.2 a ∈ LinearMap.range (Matrix.mulVecLin (patchRestrictMat (P.patchCells a))ᵀ) }
    let divLin : V →ₗ[ℝ] VertexScalar d n := (discreteDivLin h).comp (curryDispLin d n)
    let F₄ : Vertex d n → Set (V × (Vertex d n → V)) := fun a ↦ { q | q.2 a ∈ LinearMap.ker divLin }
    have hF_eq : F = F₁ ∩ F₂ ∩ (⋂ a : Vertex d n, F₃ a ∩ F₄ a) := by
      ext ⟨zZ, zPatch⟩
      dsimp only [F, F₁, F₂, F₃, F₄]
      simp only [Set.mem_inter_iff, Set.mem_iInter, IsKernelDecomp_def, LinearMap.mem_range,
        LinearMap.mem_ker, mem_volumetricKernel_iff, divLin]
      exact ⟨fun ⟨h1, ⟨wZ, hwZ⟩, hp⟩ ↦ ⟨⟨h1.symm, ⟨wZ, hwZ.symm⟩⟩, fun a ↦
          let ⟨⟨wa, hwa⟩, hk⟩ := hp a
          ⟨⟨wa, hwa.symm⟩, funext fun b ↦ by
            rw [LinearMap.comp_apply, discreteDivLin_apply]
            exact congrFun hk b⟩⟩,
        fun ⟨⟨h1, ⟨wZ, hwZ⟩⟩, hp⟩ ↦ ⟨h1.symm, ⟨wZ, hwZ.symm⟩, fun a ↦
          let ⟨⟨wa, hwa⟩, hk⟩ := hp a
          ⟨⟨wa, hwa.symm⟩, funext fun b ↦ by
            have hb := congrFun hk b
            rwa [LinearMap.comp_apply, discreteDivLin_apply] at hb⟩⟩⟩
    rw [hF_eq]
    have h1 : IsClosed F₁ := isClosed_eq
      (continuous_fst.add (continuous_sum_finset Finset.univ
        (fun a (q : V × (Vertex d n → V)) ↦ q.2 a) fun a _ ↦
        (continuous_apply a).comp continuous_snd)) continuous_const
    have h2 : IsClosed F₂ :=
      (LinearMap.range (Matrix.mulVecLin PZ)).isClosed_of_finiteDimensional.preimage continuous_fst
    have h34 : IsClosed (⋂ a : Vertex d n, F₃ a ∩ F₄ a) := isClosed_iInter fun a ↦
      ((LinearMap.range (Matrix.mulVecLin (patchRestrictMat (P.patchCells a))ᵀ))
        |>.isClosed_of_finiteDimensional.preimage ((continuous_apply a).comp continuous_snd)).inter
      ((LinearMap.ker divLin).isClosed_of_finiteDimensional.preimage
        ((continuous_apply a).comp continuous_snd))
    exact (h1.inter h2).inter h34
  obtain ⟨zZ₀, zP₀, hdec₀⟩ := hex
  let q₀ : V × (Vertex d n → V) := (zZ₀, zP₀)
  let K : Set (V × (Vertex d n → V)) := F ∩ { q | E q ≤ E q₀ }
  have hK_closed : IsClosed K := hF_closed.inter (isClosed_le hE_cont continuous_const)
  obtain ⟨m, hm_pos, hm_coerc⟩ := posDef_quad_coercive hS
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : V × (Vertex d n → V))]
    refine ⟨1 + E q₀ / m, fun q hq ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hEq_le : E q ≤ E q₀ := hq.2
    have hq1_le : m * ‖q.1‖ ^ 2 ≤ E q :=
      (hm_coerc q.1).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun a _ ↦ by
        simpa only [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg (q.2 a)))
    have hq2_le : ∀ a : Vertex d n, m * ‖q.2 a‖ ^ 2 ≤ E q := fun a ↦
      (hm_coerc (q.2 a)).trans ((Finset.single_le_sum (fun b _ ↦ by
        simpa only [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg (q.2 b))
        (Finset.mem_univ a)).trans (le_add_of_nonneg_left (by
        simpa only [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg q.1)))
    have hnorm_sq : m * ‖q‖ ^ 2 ≤ E q := by
      rw [Prod.norm_def]
      rcases le_total ‖q.1‖ ‖q.2‖ with hle | hle
      · rw [max_eq_right hle]
        by_cases hq20 : ‖q.2‖ = 0
        · rw [hq20]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
          refine add_nonneg ?_ (Finset.sum_nonneg fun a _ ↦ ?_)
          · simpa only [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg q.1
          · simpa only [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg (q.2 a)
        · have hne_v : Nonempty (Vertex d n) := ⟨fun _ ↦ ⟨0, Nat.succ_pos n⟩⟩
          obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
            (fun a : Vertex d n ↦ ‖q.2 a‖₊)
          have hnorm_eq : ‖q.2‖ = ‖q.2 a‖ := by
            rw [Pi.norm_def, ha]; rfl
          rw [hnorm_eq]; exact hq2_le a
      · rw [max_eq_left hle]; exact hq1_le
    have hsq_le : ‖q‖ ^ 2 ≤ E q₀ / m := (le_div_iff₀ hm_pos).mpr (by linarith)
    nlinarith [sq_nonneg (‖q‖ - 1)]
  have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hK_ne : K.Nonempty := ⟨q₀, hdec₀, show E q₀ ≤ E q₀ from le_rfl⟩
  obtain ⟨q_min, hq_min_mem, hq_min⟩ := hK_comp.exists_isMinOn hK_ne hE_cont.continuousOn
  refine ⟨q_min.1, q_min.2, hq_min_mem.1, fun zZ' zP' hdec' ↦ ?_⟩
  by_cases hle : E (zZ', zP') ≤ E q₀
  · exact hq_min ⟨hdec', hle⟩
  · exact hq_min_mem.2.trans (le_of_not_ge hle)

/-- **Lemma 4.10 (`\label{lem:kernel-decomposition}`, `\eqref{eq:kernel-decomposition-constant}`,
`\eqref{eq:nullspace-condition}`)**: general exact nullspace decomposition theorem with
attainment of the stability constant `kernelDecompConst hn PZ P h`. -/
theorem kernel_twoGrid_decomposition {d n : ℕ} {NZ : Type*} [Fintype NZ]
    (hd : 0 < d) (hn : 0 < n) (PZ : Matrix (GlobalDispDof d n) NZ ℝ)
    (P : ColoredVertexPatches d n) {h : ℝ} (hh : 0 < h)
    (hdecomp : ∀ z : GlobalDispDof d n → ℝ, Function.curry z ∈ volumetricKernel h →
      ∃ zZ zPatch, IsKernelDecomp PZ P h z zZ zPatch)
    (z : GlobalDispDof d n → ℝ) (hz : Function.curry z ∈ volumetricKernel h) :
    ∃ (wZ : NZ → ℝ)
      (wi : ∀ a : Vertex d n, { c : Cell d n // c ∈ P.patchCells a } × Fin d → ℝ),
      z = PZ *ᵥ wZ + ∑ a : Vertex d n, (patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a ∧
      (∀ a : Vertex d n,
        Function.curry ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a) ∈
          volumetricKernel h) ∧
      (PZ *ᵥ wZ) ⬝ᵥ (shearMat d n hn h *ᵥ (PZ *ᵥ wZ)) +
        ∑ a : Vertex d n,
          ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a) ⬝ᵥ
            (shearMat d n hn h *ᵥ ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a)) ≤
        kernelDecompConst hn PZ P h * (z ⬝ᵥ (shearMat d n hn h *ᵥ z)) := by
  by_cases hz0 : z = 0
  · subst hz0
    refine ⟨0, fun _ ↦ 0, by simp, fun a ↦ ?_, by simp⟩
    have h0 : Function.curry ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ
        (0 : { c : Cell d n // c ∈ P.patchCells a } × Fin d → ℝ)) = 0 := by
      ext c j; simp
    rw [h0]
    exact Submodule.zero_mem _
  · obtain ⟨zZ, zPatch, hdec, hmin⟩ := exists_min_kernelDecomp hd hn PZ P hh z (hdecomp z hz)
    rcases hdec with ⟨hsum, ⟨wZ, hwZ⟩, hp⟩
    let wi : ∀ a : Vertex d n, { c : Cell d n // c ∈ P.patchCells a } × Fin d → ℝ :=
      fun a ↦ Classical.choose (hp a).1
    have hwi : ∀ a : Vertex d n, zPatch a = (patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a :=
      fun a ↦ Classical.choose_spec (hp a).1
    refine ⟨wZ, wi, ?_, fun a ↦ hwi a ▸ (hp a).2, ?_⟩
    · rw [hsum, hwZ]; congr 1; exact Finset.sum_congr rfl fun a _ ↦ hwi a
    · have hS := posDef_shearMat hd hn hh
      have hSz_pos : 0 < z ⬝ᵥ (shearMat d n hn h *ᵥ z) := by
        simpa only [star_trivial] using hS.dotProduct_mulVec_pos hz0
      have hinf_eq :
          (zZ ⬝ᵥ (shearMat d n hn h *ᵥ zZ) +
            ∑ a : Vertex d n, zPatch a ⬝ᵥ (shearMat d n hn h *ᵥ zPatch a)) /
          (z ⬝ᵥ (shearMat d n hn h *ᵥ z)) = kernelDecompInf hn PZ P h z := by
        apply le_antisymm
        · rw [kernelDecompInf_def]
          refine le_csInf ⟨_, zZ, zPatch, ⟨hsum, ⟨wZ, hwZ⟩, hp⟩, rfl⟩ ?_
          rintro r ⟨zZ', zP', hdec', rfl⟩
          exact div_le_div_of_nonneg_right (hmin zZ' zP' hdec') hSz_pos.le
        · rw [kernelDecompInf_def]
          refine csInf_le ⟨0, ?_⟩ ⟨zZ, zPatch, ⟨hsum, ⟨wZ, hwZ⟩, hp⟩, rfl⟩
          rintro r ⟨zZ', zP', _, rfl⟩
          refine div_nonneg (add_nonneg ?_ (Finset.sum_nonneg fun a _ ↦ ?_)) hSz_pos.le
          · simpa only [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg zZ'
          · simpa only [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg (zP' a)
      have hinf_le : kernelDecompInf hn PZ P h z ≤ kernelDecompConst hn PZ P h := by
        rw [kernelDecompConst_def]
        exact le_csSup (kernelDecompConst_bddAbove hd hn PZ P hh hdecomp) ⟨z, hz0, hz, rfl⟩
      have hbound : zZ ⬝ᵥ (shearMat d n hn h *ᵥ zZ) +
          ∑ a : Vertex d n, zPatch a ⬝ᵥ (shearMat d n hn h *ᵥ zPatch a) ≤
          kernelDecompConst hn PZ P h * (z ⬝ᵥ (shearMat d n hn h *ᵥ z)) := by
        rw [← div_le_iff₀ hSz_pos, hinf_eq]; exact hinf_le
      simpa only [hwZ, hwi] using hbound

/-- **Lemma 4.10 (`\label{lem:kernel-decomposition}`, `\eqref{eq:kernel-decomposition-constant}`,
`\eqref{eq:nullspace-condition}`)**: exact two-grid kernel decomposition in 2D with stability
constant `kernelDecompConst (Nat.mul_pos hnH hm) (kernelTransferMat2D nH m h) P h`. -/
theorem kernel_twoGrid_decomposition_2D {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    (P : ColoredVertexPatches 2 (nH * m)) {h : ℝ} (hh : 0 < h)
    (z : GlobalDispDof 2 (nH * m) → ℝ) (hz : Function.curry z ∈ volumetricKernel h) :
    ∃ (wZ : Potential2D nH)
      (wi : ∀ a : Vertex 2 (nH * m),
        { c : Cell 2 (nH * m) // c ∈ P.patchCells a } × Fin 2 → ℝ),
      z = kernelTransferMat2D nH m h *ᵥ wZ +
        ∑ a : Vertex 2 (nH * m), (patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a ∧
      (∀ a : Vertex 2 (nH * m),
        Function.curry ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a) ∈
          volumetricKernel h) ∧
      (kernelTransferMat2D nH m h *ᵥ wZ) ⬝ᵥ
          (shearMat 2 (nH * m) (Nat.mul_pos hnH hm) h *ᵥ
            (kernelTransferMat2D nH m h *ᵥ wZ)) +
        ∑ a : Vertex 2 (nH * m),
          ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a) ⬝ᵥ
            (shearMat 2 (nH * m) (Nat.mul_pos hnH hm) h *ᵥ
              ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a)) ≤
        kernelDecompConst (Nat.mul_pos hnH hm) (kernelTransferMat2D nH m h) P h *
          (z ⬝ᵥ (shearMat 2 (nH * m) (Nat.mul_pos hnH hm) h *ᵥ z)) := by
  have hfine : 1 ≤ nH * m := Nat.mul_pos hnH hm
  refine kernel_twoGrid_decomposition (by omega) hfine (kernelTransferMat2D nH m h) P hh
    (fun z' hz' ↦ ?_) z hz
  obtain ⟨zPatch, hsum, _, hp⟩ := exists_local_kernel_decomp_2D hfine P hh z' hz'
  exact ⟨0, zPatch, hsum, ⟨0, by simp⟩, hp⟩

/-- **Lemma 4.10 (`\label{lem:kernel-decomposition}`, `\eqref{eq:kernel-decomposition-constant}`,
`\eqref{eq:nullspace-condition}`)**: exact two-grid kernel decomposition in 3D with stability
constant `kernelDecompConst (Nat.mul_pos hnH hm) (kernelTransferMat3D nH m h) P h`. -/
theorem kernel_twoGrid_decomposition_3D {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    (P : ColoredVertexPatches 3 (nH * m)) {h : ℝ} (hh : 0 < h)
    (z : GlobalDispDof 3 (nH * m) → ℝ) (hz : Function.curry z ∈ volumetricKernel h) :
    ∃ (wZ : CotreeDof3D nH → ℝ)
      (wi : ∀ a : Vertex 3 (nH * m),
        { c : Cell 3 (nH * m) // c ∈ P.patchCells a } × Fin 3 → ℝ),
      z = kernelTransferMat3D nH m h *ᵥ wZ +
        ∑ a : Vertex 3 (nH * m), (patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a ∧
      (∀ a : Vertex 3 (nH * m),
        Function.curry ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a) ∈
          volumetricKernel h) ∧
      (kernelTransferMat3D nH m h *ᵥ wZ) ⬝ᵥ
          (shearMat 3 (nH * m) (Nat.mul_pos hnH hm) h *ᵥ
            (kernelTransferMat3D nH m h *ᵥ wZ)) +
        ∑ a : Vertex 3 (nH * m),
          ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a) ⬝ᵥ
            (shearMat 3 (nH * m) (Nat.mul_pos hnH hm) h *ᵥ
              ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a)) ≤
        kernelDecompConst (Nat.mul_pos hnH hm) (kernelTransferMat3D nH m h) P h *
          (z ⬝ᵥ (shearMat 3 (nH * m) (Nat.mul_pos hnH hm) h *ᵥ z)) := by
  have hfine : 1 ≤ nH * m := Nat.mul_pos hnH hm
  refine kernel_twoGrid_decomposition (by omega) hfine (kernelTransferMat3D nH m h) P hh
    (fun z' hz' ↦ ?_) z hz
  obtain ⟨zPatch, hsum, _, hp⟩ := exists_local_kernel_decomp_3D hfine P hh z' hz'
  exact ⟨0, zPatch, hsum, ⟨0, by simp⟩, hp⟩

end KernelDecomposition

end Papers.arxiv_2609_38871
