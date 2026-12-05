module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanming Su, Yukuan Hu, Xin Liu, Guanghui
   Hu, "A Damped Subspace Splitting Algorithm for Constrained Density Functional Theory",
   arXiv:2608.05682v1, https://arxiv.org/abs/2608.05682v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05682.ConstraintQualification

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Discretized RKS-DFT Energy Functional, Quadratic Constraints, and Witness

Formalization in Lean 4 under standard Lean axioms of the discretized restricted Kohn–Sham DFT
energy functional and its exact Fréchet gradient and global $L$-smoothness, localized-orbital
charge-transfer population matrices, thresholded Hirshfeld weights, and a concrete joint
charge-transfer benchmark witness from `arXiv:2608.05682`.

## Main declarations

- **RKS-DFT energy functional**: `coulombOp`, `coulombOpCLM`, `inner_coulombOp_comm`,
  `rksEnergyFunctional`, `hasGradientAt_rksEnergyFunctional`, `gradient_rksEnergyFunctional`,
  `hasLipschitzGrad_rksEnergyFunctional`, `separableTwoBodyKernel`.
- **Charge-transfer & Hirshfeld constraints**: `fragmentPopulationMatrix`,
  `posSemidef_fragmentPopulationMatrix`, `fragmentPopulationMatrix_mul_self`,
  `fragmentPopulationMatrix_mul_eq_zero`, `norm_sq_fragmentPopulationMatrix`,
  `linearIndependent_fragmentPopulationMatrix_pair`, `chargeTransferTarget`,
  `trace_add_eq_of_isCDFTFeasible_chargeTransferTarget`, `hirshfeldWeight`,
  `abs_hirshfeldWeight_le_one`.
- **Formulation witness**: `cdftFormulation_witness_fin3_fin1`.

## Source correspondence

`main.tex` (`arXiv:2608.05682`): `\label{appsec:UKS functional}`,
`\label{appsec:nonconvex quadratic constraints}`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Papers.arxiv_2608_05682

/-! ### 1. RKS-DFT Energy Functional, Charge Transfer, and Hirshfeld Weights -/

section Appendices

variable {n : ℕ}

/-- Discretized Coulomb operator $J : \mathbb{S}^n \to \mathbb{S}^n$. -/
def coulombOp (g : Fin n → Fin n → Fin n → Fin n → ℝ) (Y : Matrix.SymmFrobenius (Fin n)) :
    Matrix.SymmFrobenius (Fin n) := Matrix.SymmFrobenius.ofIsSymm
  (Matrix.of fun μ ν ↦ ∑ σ, ∑ τ, ((1 / 2 : ℝ) * (g μ ν σ τ + g ν μ σ τ)) * Y.toMatrix σ τ)
  (by ext μ ν; simp only [Matrix.transpose_apply, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Definitional expansion of `coulombOp`. -/
theorem coulombOp_def (g : Fin n → Fin n → Fin n → Fin n → ℝ) (Y : Matrix.SymmFrobenius (Fin n)) :
    (coulombOp g Y).toMatrix = Matrix.of fun μ ν ↦
      ∑ σ, ∑ τ, ((1 / 2 : ℝ) * (g μ ν σ τ + g ν μ σ τ)) * Y.toMatrix σ τ := rfl

/-- Entrywise formula for `coulombOp` under `g μ ν σ τ = g ν μ σ τ`. -/
theorem toMatrix_coulombOp_apply {g : Fin n → Fin n → Fin n → Fin n → ℝ}
    (hg_left : ∀ μ ν σ τ, g μ ν σ τ = g ν μ σ τ) (Y : Matrix.SymmFrobenius (Fin n)) (μ ν : Fin n) :
    (coulombOp g Y).toMatrix μ ν = ∑ σ, ∑ τ, g μ ν σ τ * Y.toMatrix σ τ := by
  rw [coulombOp_def, Matrix.of_apply]
  exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by rw [hg_left μ ν σ τ]; ring

/-- Continuous linear map packaging `coulombOp g` on `Matrix.SymmFrobenius (Fin n)`. -/
def coulombOpCLM (g : Fin n → Fin n → Fin n → Fin n → ℝ) :
    Matrix.SymmFrobenius (Fin n) →L[ℝ] Matrix.SymmFrobenius (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := coulombOp g
      map_add' := fun _ _ ↦ by
        ext μ ν; simp only [coulombOp_def, Matrix.of_apply, map_add, Matrix.add_apply, mul_add,
          Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        ext μ ν; simp only [coulombOp_def, Matrix.of_apply, map_smul, Matrix.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring }

/-- Evaluation formula for `coulombOpCLM`. -/
@[simp, grind =] theorem coulombOpCLM_apply (g : Fin n → Fin n → Fin n → Fin n → ℝ)
    (Y : Matrix.SymmFrobenius (Fin n)) : coulombOpCLM g Y = coulombOp g Y := rfl

/-- Self-adjointness of `coulombOp g` under first-pair and pair-swap symmetries. -/
theorem inner_coulombOp_comm {g : Fin n → Fin n → Fin n → Fin n → ℝ}
    (hg_left : ∀ μ ν σ τ, g μ ν σ τ = g ν μ σ τ)
    (hg_pair : ∀ μ ν σ τ, g μ ν σ τ = g σ τ μ ν) (Y₁ Y₂ : Matrix.SymmFrobenius (Fin n)) :
    inner ℝ (coulombOp g Y₁) Y₂ = inner ℝ Y₁ (coulombOp g Y₂) := by
  rw [Matrix.SymmFrobenius.inner_eq_sum, Matrix.SymmFrobenius.inner_eq_sum]
  simp_rw [toMatrix_coulombOp_apply hg_left]
  calc ∑ μ, ∑ ν, (∑ σ, ∑ τ, g μ ν σ τ * Y₁.toMatrix σ τ) * Y₂.toMatrix μ ν
      = ∑ a : Fin n × Fin n, ∑ b : Fin n × Fin n, g a.1 a.2 b.1 b.2 * Y₁.toMatrix b.1 b.2 *
          Y₂.toMatrix a.1 a.2 := by simp_rw [Fintype.sum_prod_type, Finset.sum_mul]
    _ = ∑ b : Fin n × Fin n, ∑ a : Fin n × Fin n, Y₁.toMatrix b.1 b.2 * (g b.1 b.2 a.1 a.2 *
          Y₂.toMatrix a.1 a.2) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦
          by rw [hg_pair a.1 a.2 b.1 b.2]; ring
    _ = ∑ σ, ∑ τ, Y₁.toMatrix σ τ * ∑ μ, ∑ ν, g σ τ μ ν * Y₂.toMatrix μ ν := by
        simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum]

/-- Discretized RKS-DFT energy functional. -/
def rksEnergyFunctional (h : Matrix.SymmFrobenius (Fin n))
    (g : Fin n → Fin n → Fin n → Fin n → ℝ) (E_xc : Matrix.SymmFrobenius (Fin n) → ℝ)
    (E_nn : ℝ) (Y : Matrix.SymmFrobenius (Fin n)) : ℝ := 2 * (h.toMatrix * Y.toMatrix).trace +
  2 * ((coulombOp g Y).toMatrix * Y.toMatrix).trace + E_xc Y + E_nn

/-- Definitional expansion of `rksEnergyFunctional`. -/
theorem rksEnergyFunctional_def (h : Matrix.SymmFrobenius (Fin n))
    (g : Fin n → Fin n → Fin n → Fin n → ℝ) (E_xc : Matrix.SymmFrobenius (Fin n) → ℝ)
    (E_nn : ℝ) : rksEnergyFunctional h g E_xc E_nn = fun Y ↦ 2 * (h.toMatrix * Y.toMatrix).trace +
    2 * ((coulombOp g Y).toMatrix * Y.toMatrix).trace + E_xc Y + E_nn := rfl

/-- Evaluation formula for `rksEnergyFunctional`. -/
@[simp, grind =] theorem rksEnergyFunctional_apply (h : Matrix.SymmFrobenius (Fin n))
    (g : Fin n → Fin n → Fin n → Fin n → ℝ) (E_xc : Matrix.SymmFrobenius (Fin n) → ℝ)
    (E_nn : ℝ) (Y : Matrix.SymmFrobenius (Fin n)) : rksEnergyFunctional h g E_xc E_nn Y = 2 *
    (h.toMatrix * Y.toMatrix).trace + 2 * ((coulombOp g Y).toMatrix * Y.toMatrix).trace +
      E_xc Y + E_nn := rfl

/-- Exact Fréchet gradient of `rksEnergyFunctional` at `Y`. -/
theorem hasGradientAt_rksEnergyFunctional {h : Matrix.SymmFrobenius (Fin n)}
    {g : Fin n → Fin n → Fin n → Fin n → ℝ} (hg_left : ∀ μ ν σ τ, g μ ν σ τ = g ν μ σ τ)
    (hg_pair : ∀ μ ν σ τ, g μ ν σ τ = g σ τ μ ν) {E_xc : Matrix.SymmFrobenius (Fin n) → ℝ}
    (E_nn : ℝ) {Y : Matrix.SymmFrobenius (Fin n)} (hExc : DifferentiableAt ℝ E_xc Y) :
    HasGradientAt (rksEnergyFunctional h g E_xc E_nn)
      ((2 : ℝ) • h + (4 : ℝ) • coulombOp g Y + gradient E_xc Y) Y := by
  let toD := InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius (Fin n))
  let B := (innerSL ℝ : Matrix.SymmFrobenius (Fin n) →L[ℝ] Matrix.SymmFrobenius (Fin n) →L[ℝ] ℝ)
  have h1 : HasFDerivAt (fun Z : Matrix.SymmFrobenius (Fin n) ↦ 2 * (h.toMatrix * Z.toMatrix).trace)
      (toD ((2 : ℝ) • h)) Y := by
    rw [show (fun Z : Matrix.SymmFrobenius (Fin n) ↦ 2 * (h.toMatrix * Z.toMatrix).trace) =
      fun Z ↦ inner ℝ ((2 : ℝ) • h) Z from funext fun Z ↦ by
        rw [real_inner_smul_left, Matrix.SymmFrobenius.inner_eq_trace_mul]]
    exact (toD ((2 : ℝ) • h)).hasFDerivAt
  have h2 : HasFDerivAt (fun Z ↦ 2 * ((coulombOp g Z).toMatrix * Z.toMatrix).trace)
      (toD ((4 : ℝ) • coulombOp g Y)) Y := by
    have hb := B.hasFDerivAt_of_bilinear ((2 : ℝ) • coulombOpCLM g).hasFDerivAt (hasFDerivAt_id Y)
    rw [show (fun y ↦ B (((2 : ℝ) • coulombOpCLM g) y) (id y)) =
        fun Z ↦ 2 * ((coulombOp g Z).toMatrix * Z.toMatrix).trace from funext fun Z ↦ by
      dsimp only [B]; simp only [id_eq, smul_apply, coulombOpCLM_apply, innerSL_apply_apply,
        real_inner_smul_left, Matrix.SymmFrobenius.inner_eq_trace_mul],
      show B.precompR (Matrix.SymmFrobenius (Fin n)) (((2 : ℝ) • coulombOpCLM g) Y)
        (ContinuousLinearMap.id ℝ _) + B.precompL (Matrix.SymmFrobenius (Fin n))
        ((2 : ℝ) • coulombOpCLM g) (id Y) = toD ((4 : ℝ) • coulombOp g Y) from
        ContinuousLinearMap.ext fun D ↦ by
          dsimp only [B, toD]; simp only [add_apply, ContinuousLinearMap.precompR_apply,
            ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, id_eq, smul_apply,
            coulombOpCLM_apply, InnerProductSpace.toDual_apply_apply]
          change inner ℝ ((2 : ℝ) • coulombOp g Y) D + inner ℝ ((2 : ℝ) • coulombOp g D) Y =
            inner ℝ ((4 : ℝ) • coulombOp g Y) D
          rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
            inner_coulombOp_comm hg_left hg_pair D Y, real_inner_comm D (coulombOp g Y)]
          ring] at hb
    exact hb
  have hs := ((h1.add h2).add hExc.hasGradientAt.hasFDerivAt).add (hasFDerivAt_const E_nn Y)
  rw [show toD ((2 : ℝ) • h) + toD ((4 : ℝ) • coulombOp g Y) + toD (gradient E_xc Y) + 0 =
      toD ((2 : ℝ) • h + (4 : ℝ) • coulombOp g Y + gradient E_xc Y) from
    ContinuousLinearMap.ext fun D ↦ by simp] at hs
  exact hasGradientAt_iff_hasFDerivAt.mpr hs

/-- Exact gradient formula for `rksEnergyFunctional`. -/
theorem gradient_rksEnergyFunctional {h : Matrix.SymmFrobenius (Fin n)}
    {g : Fin n → Fin n → Fin n → Fin n → ℝ} (hg_left : ∀ μ ν σ τ, g μ ν σ τ = g ν μ σ τ)
    (hg_pair : ∀ μ ν σ τ, g μ ν σ τ = g σ τ μ ν) {E_xc : Matrix.SymmFrobenius (Fin n) → ℝ}
    (E_nn : ℝ) {Y : Matrix.SymmFrobenius (Fin n)} (hExc : DifferentiableAt ℝ E_xc Y) :
    gradient (rksEnergyFunctional h g E_xc E_nn) Y =
      (2 : ℝ) • h + (4 : ℝ) • coulombOp g Y + gradient E_xc Y :=
  (hasGradientAt_rksEnergyFunctional hg_left hg_pair E_nn hExc).gradient

/-- Global `L`-smoothness of `rksEnergyFunctional`. -/
theorem hasLipschitzGrad_rksEnergyFunctional {h : Matrix.SymmFrobenius (Fin n)}
    {g : Fin n → Fin n → Fin n → Fin n → ℝ} (hg_left : ∀ μ ν σ τ, g μ ν σ τ = g ν μ σ τ)
    (hg_pair : ∀ μ ν σ τ, g μ ν σ τ = g σ τ μ ν) {E_xc : Matrix.SymmFrobenius (Fin n) → ℝ}
    {L_xc : ℝ} (hLip : TauCeti.HasLipschitzGrad L_xc E_xc (gradient E_xc)) (E_nn : ℝ) :
    TauCeti.HasLipschitzGrad (4 * ‖coulombOpCLM g‖ + L_xc) (rksEnergyFunctional h g E_xc E_nn)
      (gradient (rksEnergyFunctional h g E_xc E_nn)) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by linarith [norm_nonneg (coulombOpCLM g), hLip.nonneg], fun Y ↦ ?_, fun Y₁ Y₂ ↦ ?_⟩
  · have hg := (hasGradientAt_rksEnergyFunctional (h := h) hg_left hg_pair E_nn
      (hLip.hasFDerivAt Y).differentiableAt).differentiableAt.hasGradientAt.hasFDerivAt
    convert hg using 1; ext D
    simp only [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  rw [gradient_rksEnergyFunctional hg_left hg_pair E_nn (hLip.hasFDerivAt Y₁).differentiableAt,
    gradient_rksEnergyFunctional hg_left hg_pair E_nn (hLip.hasFDerivAt Y₂).differentiableAt, show
    ((2 : ℝ) • h + (4 : ℝ) • coulombOp g Y₁ + gradient E_xc Y₁) - ((2 : ℝ) • h + (4 : ℝ) •
      coulombOp g Y₂ + gradient E_xc Y₂) = (4 : ℝ) • coulombOpCLM g (Y₁ - Y₂) + (gradient E_xc Y₁ -
        gradient E_xc Y₂) by rw [map_sub, coulombOpCLM_apply, coulombOpCLM_apply, smul_sub]; abel]
  calc ‖(4 : ℝ) • coulombOpCLM g (Y₁ - Y₂) + (gradient E_xc Y₁ - gradient E_xc Y₂)‖
      ≤ ‖(4 : ℝ) • coulombOpCLM g (Y₁ - Y₂)‖ + ‖gradient E_xc Y₁ - gradient E_xc Y₂‖ :=
        norm_add_le _ _
    _ ≤ (4 * ‖coulombOpCLM g‖ + L_xc) * ‖Y₁ - Y₂‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith [(coulombOpCLM g).le_opNorm (Y₁ - Y₂), hLip.lipschitz Y₁ Y₂]

/-- Concrete positive symmetric two-body kernel `∑ k, A_k μ ν * A_k σ τ`. -/
def separableTwoBodyKernel {r : ℕ} (A : Fin r → Matrix.SymmFrobenius (Fin n)) :
    Fin n → Fin n → Fin n → Fin n → ℝ := fun μ ν σ τ ↦ ∑ k, (A k).toMatrix μ ν * (A k).toMatrix σ τ

/-- Left-pair symmetry of `separableTwoBodyKernel`. -/
theorem separableTwoBodyKernel_symm_left {r : ℕ} (A : Fin r → Matrix.SymmFrobenius (Fin n))
    (μ ν σ τ : Fin n) : separableTwoBodyKernel A μ ν σ τ = separableTwoBodyKernel A ν μ σ τ :=
  Finset.sum_congr rfl fun k _ ↦ by rw [(A k).toMatrix_apply_comm μ ν]

/-- Pair-swap symmetry of `separableTwoBodyKernel`. -/
theorem separableTwoBodyKernel_symm_pair {r : ℕ} (A : Fin r → Matrix.SymmFrobenius (Fin n))
    (μ ν σ τ : Fin n) : separableTwoBodyKernel A μ ν σ τ = separableTwoBodyKernel A σ τ μ ν :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Fragment population matrix $W_F = \sum_{\ell \in \mathcal{I}_F} c_\ell c_\ell^\top$. -/
def fragmentPopulationMatrix (C_loc : Matrix (Fin n) (Fin n) ℝ) (I_F : Finset (Fin n)) :
    Matrix.SymmFrobenius (Fin n) :=
  ∑ ℓ ∈ I_F, Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 (C_loc.col ℓ))

/-- Definitional expansion of `fragmentPopulationMatrix`. -/
theorem fragmentPopulationMatrix_def (C_loc : Matrix (Fin n) (Fin n) ℝ) (I_F : Finset (Fin n)) :
    fragmentPopulationMatrix C_loc I_F =
      ∑ ℓ ∈ I_F, Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 (C_loc.col ℓ)) := rfl

/-- Matrix expansion of `fragmentPopulationMatrix`. -/
@[simp, grind =] theorem toMatrix_fragmentPopulationMatrix (C_loc : Matrix (Fin n) (Fin n) ℝ)
    (I_F : Finset (Fin n)) : (fragmentPopulationMatrix C_loc I_F).toMatrix =
    ∑ ℓ ∈ I_F, Matrix.vecMulVec (C_loc.col ℓ) (C_loc.col ℓ) := by
  rw [fragmentPopulationMatrix_def, map_sum]; simp [Matrix.SymmFrobenius.toMatrix_outerSelf]

/-- Entrywise expansion of `fragmentPopulationMatrix`. -/
@[simp, grind =] theorem toMatrix_fragmentPopulationMatrix_apply (C_loc : Matrix (Fin n) (Fin n) ℝ)
    (I_F : Finset (Fin n)) (i j : Fin n) :
    (fragmentPopulationMatrix C_loc I_F).toMatrix i j = ∑ ℓ ∈ I_F, C_loc i ℓ * C_loc j ℓ := by
  rw [toMatrix_fragmentPopulationMatrix, Matrix.sum_apply]; rfl

/-- Every fragment population matrix is positive semidefinite. -/
theorem posSemidef_fragmentPopulationMatrix (C_loc : Matrix (Fin n) (Fin n) ℝ)
    (I_F : Finset (Fin n)) : (fragmentPopulationMatrix C_loc I_F).toMatrix.PosSemidef := by
  rw [fragmentPopulationMatrix_def, map_sum]
  exact Matrix.posSemidef_sum I_F fun _ _ ↦ Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf _

private lemma outerSelf_col_mul_of_stiefel {C_loc : Matrix (Fin n) (Fin n) ℝ}
    (hC : C_loc ∈ Matrix.stiefelMatrixSet (Fin n) (Fin n)) (ℓ₁ ℓ₂ : Fin n) :
    (Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 (C_loc.col ℓ₁))).toMatrix *
        (Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 (C_loc.col ℓ₂))).toMatrix = if ℓ₁ = ℓ₂ then
      (Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 (C_loc.col ℓ₁))).toMatrix else 0 := by
  have hdot : (∑ k : Fin n, C_loc k ℓ₁ * C_loc k ℓ₂) = if ℓ₁ = ℓ₂ then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hC) ℓ₁) ℓ₂
  ext i j; rw [Matrix.mul_apply, show (∑ k, (Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2
      (C_loc.col ℓ₁))).toMatrix i k * (Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2
      (C_loc.col ℓ₂))).toMatrix k j) = (C_loc i ℓ₁ * C_loc j ℓ₂) * ∑ k, C_loc k ℓ₁ * C_loc k ℓ₂ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (C_loc i ℓ₁ * C_loc k ℓ₁) * (C_loc k ℓ₂ * C_loc j ℓ₂) = _; ring, hdot]
  split_ifs with h <;> simp [h]

/-- For orthogonal `C_loc`, `fragmentPopulationMatrix C_loc I_F` is idempotent. -/
theorem fragmentPopulationMatrix_mul_self {C_loc : Matrix (Fin n) (Fin n) ℝ}
    (hC : C_loc ∈ Matrix.stiefelMatrixSet (Fin n) (Fin n)) (I_F : Finset (Fin n)) :
    (fragmentPopulationMatrix C_loc I_F).toMatrix * (fragmentPopulationMatrix C_loc I_F).toMatrix =
      (fragmentPopulationMatrix C_loc I_F).toMatrix := by
  simp only [fragmentPopulationMatrix_def, map_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ₁ hℓ₁ ↦ ?_
  simp_rw [outerSelf_col_mul_of_stiefel hC]; simp [hℓ₁]

/-- For orthogonal `C_loc` and disjoint `I_A`, `I_B`, `W_A * W_B = 0`. -/
theorem fragmentPopulationMatrix_mul_eq_zero {C_loc : Matrix (Fin n) (Fin n) ℝ}
    (hC : C_loc ∈ Matrix.stiefelMatrixSet (Fin n) (Fin n)) {I_A I_B : Finset (Fin n)}
    (hDisj : Disjoint I_A I_B) : (fragmentPopulationMatrix C_loc I_A).toMatrix *
      (fragmentPopulationMatrix C_loc I_B).toMatrix = 0 := by
  simp only [fragmentPopulationMatrix_def, map_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_eq_zero fun ℓ₂ hℓ₂ ↦ Finset.sum_eq_zero fun ℓ₁ hℓ₁ ↦ ?_
  rw [outerSelf_col_mul_of_stiefel hC ℓ₁ ℓ₂]
  exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hℓ₁) (Finset.disjoint_right.mp hDisj hℓ₂)

/-- For orthogonal `C_loc` and disjoint `I_A`, `I_B`, `inner ℝ W_A W_B = 0`. -/
theorem inner_fragmentPopulationMatrix_eq_zero {C_loc : Matrix (Fin n) (Fin n) ℝ}
    (hC : C_loc ∈ Matrix.stiefelMatrixSet (Fin n) (Fin n)) {I_A I_B : Finset (Fin n)}
    (hDisj : Disjoint I_A I_B) : inner ℝ (fragmentPopulationMatrix C_loc I_A)
      (fragmentPopulationMatrix C_loc I_B) = 0 := by
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul, fragmentPopulationMatrix_mul_eq_zero hC hDisj,
    Matrix.trace_zero]

/-- Squared Frobenius norm of `fragmentPopulationMatrix C_loc I_F` equals `I_F.card`. -/
theorem norm_sq_fragmentPopulationMatrix {C_loc : Matrix (Fin n) (Fin n) ℝ}
    (hC : C_loc ∈ Matrix.stiefelMatrixSet (Fin n) (Fin n)) (I_F : Finset (Fin n)) :
    ‖fragmentPopulationMatrix C_loc I_F‖ ^ 2 = (I_F.card : ℝ) := by
  rw [Matrix.SymmFrobenius.norm_sq_eq_trace_sq, fragmentPopulationMatrix_mul_self hC I_F,
    toMatrix_fragmentPopulationMatrix, Matrix.trace_sum]
  have htr : ∀ ℓ, (Matrix.vecMulVec (C_loc.col ℓ) (C_loc.col ℓ)).trace = 1 := fun ℓ ↦ by
    simpa only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Matrix.col_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte] using
      congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hC) ℓ) ℓ
  simp [htr]

/-- Linear independence of disjoint nonempty fragment population matrices. -/
theorem linearIndependent_fragmentPopulationMatrix_pair {C_loc : Matrix (Fin n) (Fin n) ℝ}
    (hC : C_loc ∈ Matrix.stiefelMatrixSet (Fin n) (Fin n)) {I_A I_B : Finset (Fin n)}
    (hDisj : Disjoint I_A I_B) (hA : I_A.Nonempty) (hB : I_B.Nonempty) : LinearIndependent ℝ
    ![fragmentPopulationMatrix C_loc I_A, fragmentPopulationMatrix C_loc I_B] := by
  let W_A := fragmentPopulationMatrix C_loc I_A
  let W_B := fragmentPopulationMatrix C_loc I_B
  have hAB : inner ℝ W_A W_B = 0 := inner_fragmentPopulationMatrix_eq_zero hC hDisj
  have hBA : inner ℝ W_B W_A = 0 := by rw [real_inner_comm, hAB]
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hc' : c 0 • W_A + c 1 • W_B = 0 := by simpa [Fin.sum_univ_two] using hc
  have h0 : c 0 * ‖W_A‖ ^ 2 = 0 := by
    simpa only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hBA, mul_zero,
      add_zero, inner_zero_left] using congrArg (fun Z ↦ inner ℝ Z W_A) hc'
  have h1 : c 1 * ‖W_B‖ ^ 2 = 0 := by
    simpa only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hAB, mul_zero,
      zero_add, inner_zero_left] using congrArg (fun Z ↦ inner ℝ Z W_B) hc'
  intro i; fin_cases i
  · exact (mul_eq_zero.mp h0).resolve_right
      (by rw [norm_sq_fragmentPopulationMatrix hC I_A]; exact (Nat.cast_pos.mpr hA.card_pos).ne')
  · exact (mul_eq_zero.mp h1).resolve_right
      (by rw [norm_sq_fragmentPopulationMatrix hC I_B]; exact (Nat.cast_pos.mpr hB.card_pos).ne')

/-- Charge-transfer target `(Tr(X_refᵀ W_A X_ref) + s, Tr(X_refᵀ W_B X_ref) - s)`. -/
def chargeTransferTarget {p : ℕ} (W_A W_B : Matrix.SymmFrobenius (Fin n))
    (X_ref : Matrix (Fin n) (Fin p) ℝ) (s : ℝ) : Fin 2 → ℝ :=
  ![(X_refᵀ * W_A.toMatrix * X_ref).trace + s, (X_refᵀ * W_B.toMatrix * X_ref).trace - s]

/-- Definitional expansion of `chargeTransferTarget`. -/
theorem chargeTransferTarget_def {p : ℕ} (W_A W_B : Matrix.SymmFrobenius (Fin n))
    (X_ref : Matrix (Fin n) (Fin p) ℝ) (s : ℝ) : chargeTransferTarget W_A W_B X_ref s =
    ![(X_refᵀ * W_A.toMatrix * X_ref).trace + s, (X_refᵀ * W_B.toMatrix * X_ref).trace - s] := rfl

/-- First entry of `chargeTransferTarget`. -/
@[simp, grind =] theorem chargeTransferTarget_zero {p : ℕ} (W_A W_B : Matrix.SymmFrobenius (Fin n))
    (X_ref : Matrix (Fin n) (Fin p) ℝ) (s : ℝ) :
    chargeTransferTarget W_A W_B X_ref s 0 = (X_refᵀ * W_A.toMatrix * X_ref).trace + s := rfl

/-- Second entry of `chargeTransferTarget`. -/
@[simp, grind =] theorem chargeTransferTarget_one {p : ℕ} (W_A W_B : Matrix.SymmFrobenius (Fin n))
    (X_ref : Matrix (Fin n) (Fin p) ℝ) (s : ℝ) :
    chargeTransferTarget W_A W_B X_ref s 1 = (X_refᵀ * W_B.toMatrix * X_ref).trace - s := rfl

/-- Total fragment-pair charge conservation under `chargeTransferTarget`. -/
theorem trace_add_eq_of_isCDFTFeasible_chargeTransferTarget {p : ℕ}
    (W_A W_B : Matrix.SymmFrobenius (Fin n)) (X_ref : Matrix (Fin n) (Fin p) ℝ) (s : ℝ)
    {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : IsCDFTFeasible ![W_A, W_B] (chargeTransferTarget W_A W_B X_ref s) X) :
    (Xᵀ * (W_A + W_B).toMatrix * X).trace = (X_refᵀ * (W_A + W_B).toMatrix * X_ref).trace := by
  have h0 := hX.2 0; have h1 := hX.2 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, chargeTransferTarget_zero,
    chargeTransferTarget_one] at h0 h1
  simp only [map_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]; linarith

/-- Thresholded Hirshfeld weight function with `10⁻¹²` numerical denominator cutoff. -/
def hirshfeldWeight {ι : Type*} [Fintype ι] (ρ₀ : ι → (Fin 3 → ℝ) → ℝ)
    (R_pos : ι → (Fin 3 → ℝ)) (L_frag R_frag : Finset ι) (r : Fin 3 → ℝ) : ℝ :=
  let d := ∑ a, ρ₀ a (r - R_pos a)
  if d < (10 : ℝ) ^ (-12 : ℤ) then 0
  else (∑ a ∈ L_frag, ρ₀ a (r - R_pos a) - ∑ a ∈ R_frag, ρ₀ a (r - R_pos a)) / d

/-- Definitional expansion of `hirshfeldWeight`. -/
theorem hirshfeldWeight_def {ι : Type*} [Fintype ι] (ρ₀ : ι → (Fin 3 → ℝ) → ℝ)
    (R_pos : ι → (Fin 3 → ℝ)) (L_frag R_frag : Finset ι) (r : Fin 3 → ℝ) :
    hirshfeldWeight ρ₀ R_pos L_frag R_frag r = (let d := ∑ a, ρ₀ a (r - R_pos a)
      if d < (10 : ℝ) ^ (-12 : ℤ) then 0 else (∑ a ∈ L_frag, ρ₀ a (r - R_pos a) -
        ∑ a ∈ R_frag, ρ₀ a (r - R_pos a)) / d) := rfl

/-- Below `10⁻¹²`, `hirshfeldWeight` evaluates to `0`. -/
theorem hirshfeldWeight_eq_zero_of_lt {ι : Type*} [Fintype ι] (ρ₀ : ι → (Fin 3 → ℝ) → ℝ)
    (R_pos : ι → (Fin 3 → ℝ)) (L_frag R_frag : Finset ι) (r : Fin 3 → ℝ)
    (hlt : ∑ a, ρ₀ a (r - R_pos a) < (10 : ℝ) ^ (-12 : ℤ)) :
    hirshfeldWeight ρ₀ R_pos L_frag R_frag r = 0 := by
  rw [hirshfeldWeight_def]; dsimp; split_ifs; rfl

/-- At or above `10⁻¹²`, `hirshfeldWeight` equals fragment density difference over total. -/
theorem hirshfeldWeight_eq_div_of_le {ι : Type*} [Fintype ι] (ρ₀ : ι → (Fin 3 → ℝ) → ℝ)
    (R_pos : ι → (Fin 3 → ℝ)) (L_frag R_frag : Finset ι) (r : Fin 3 → ℝ)
    (hle : (10 : ℝ) ^ (-12 : ℤ) ≤ ∑ a, ρ₀ a (r - R_pos a)) :
    hirshfeldWeight ρ₀ R_pos L_frag R_frag r = (∑ a ∈ L_frag, ρ₀ a (r - R_pos a) -
      ∑ a ∈ R_frag, ρ₀ a (r - R_pos a)) / ∑ a, ρ₀ a (r - R_pos a) := by
  rw [hirshfeldWeight_def]; dsimp
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hle)

/-- Boundedness `|hirshfeldWeight ... r| ≤ 1` for nonnegative densities and disjoint fragments. -/
theorem abs_hirshfeldWeight_le_one {ι : Type*} [Fintype ι] {ρ₀ : ι → (Fin 3 → ℝ) → ℝ}
    (hnn : ∀ a x, 0 ≤ ρ₀ a x) (R_pos : ι → (Fin 3 → ℝ)) {L_frag R_frag : Finset ι}
    (hDisj : Disjoint L_frag R_frag) (r : Fin 3 → ℝ) :
    |hirshfeldWeight ρ₀ R_pos L_frag R_frag r| ≤ 1 := by
  classical
  by_cases hlt : ∑ a, ρ₀ a (r - R_pos a) < (10 : ℝ) ^ (-12 : ℤ)
  · rw [hirshfeldWeight_eq_zero_of_lt ρ₀ R_pos L_frag R_frag r hlt, abs_zero]; exact zero_le_one
  · have hle := not_lt.mp hlt
    have hd : 0 < ∑ a : ι, ρ₀ a (r - R_pos a) := lt_of_lt_of_le (by positivity) hle
    rw [hirshfeldWeight_eq_div_of_le ρ₀ R_pos L_frag R_frag r hle, abs_div, abs_of_pos hd,
      div_le_one hd, abs_le]
    have hsu : ∑ a ∈ L_frag, ρ₀ a (r - R_pos a) + ∑ a ∈ R_frag, ρ₀ a (r - R_pos a) ≤
        ∑ a : ι, ρ₀ a (r - R_pos a) := (Finset.sum_union hDisj).symm.trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun a _ _ ↦ hnn a (r - R_pos a))
    have hL := Finset.sum_nonneg (s := L_frag) fun a _ ↦ hnn a (r - R_pos a)
    have hR := Finset.sum_nonneg (s := R_frag) fun a _ ↦ hnn a (r - R_pos a)
    constructor <;> linarith

end Appendices

/-! ### 2. Concrete Charge-Transfer Benchmark Example -/

section Witnesses

/-- Concrete `n = 3, p = 1, m = 2` charge-transfer example jointly satisfying
`IsCDFTFeasible W b X₀`, `IsRiemannianLICQAt W X₀`, `IsUnit (constraintGramMatrix W)`,
`TauCeti.HasLipschitzGrad (4 * ‖coulombOpCLM g‖ + 0) f (gradient f)`, and exact KKT stationarity
`IsCDFTKKTPoint f W b X₀` for a nontrivial `rksEnergyFunctional` `f`. -/
theorem cdftFormulation_witness_fin3_fin1 :
    let W₀ := fragmentPopulationMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ) {0}
    let W₁ := fragmentPopulationMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ) {1}
    let W : Fin 2 → Matrix.SymmFrobenius (Fin 3) := ![W₀, W₁]
    let X_ref : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![(1 / 3 : ℝ), 2 / 3, 2 / 3] i
    let X₀ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![(2 / 3 : ℝ), 1 / 3, 2 / 3] i
    let b := chargeTransferTarget W₀ W₁ X_ref (1 / 3)
    let g := separableTwoBodyKernel ![W₀]
    let f := rksEnergyFunctional W₀ g (fun _ ↦ 0) 0
    IsCDFTFeasible W b X₀ ∧ IsRiemannianLICQAt W X₀ ∧ IsUnit (constraintGramMatrix W) ∧
      TauCeti.HasLipschitzGrad (4 * ‖coulombOpCLM g‖ + 0) f (gradient f) ∧
      IsCDFTKKTPoint f W b X₀ := by
  intro W₀ W₁ W X_ref X₀ b g f
  have hW₀ : W₀.toMatrix = Matrix.diagonal ![(1 : ℝ), 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W₀, Matrix.one_apply]
  have hW₁ : W₁.toMatrix = Matrix.diagonal ![(0 : ℝ), 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W₁, Matrix.one_apply]
  have hSt : X₀ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i
    fin_cases j; simp [X₀, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]; norm_num
  have hfeas : IsCDFTFeasible W b X₀ := by
    refine ⟨hSt, fun j ↦ ?_⟩; fin_cases j
    · change (X₀ᵀ * W₀.toMatrix * X₀).trace = chargeTransferTarget W₀ W₁ X_ref (1 / 3) 0
      rw [chargeTransferTarget_zero, hW₀]
      simp [X₀, X_ref, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]
      norm_num
    · change (X₀ᵀ * W₁.toMatrix * X₀).trace = chargeTransferTarget W₀ W₁ X_ref (1 / 3) 1
      rw [chargeTransferTarget_one, hW₁]
      simp [X₀, X_ref, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]
      norm_num
  have hlicq : IsRiemannianLICQAt W X₀ := by
    rw [isRiemannianLICQAt_iff, Fintype.linearIndependent_iff]; intro c hc
    have hc' : c 0 • (Matrix.orthonormalComplProjMat X₀ * W₀.toMatrix * X₀) + c 1 •
        (Matrix.orthonormalComplProjMat X₀ * W₁.toMatrix * X₀) = 0 := by
      simpa [Fin.sum_univ_two, W] using hc
    have h0 := congr_fun (congr_fun hc' 0) 0; have h1 := congr_fun (congr_fun hc' 1) 0
    simp [Matrix.orthonormalComplProjMat_def, Matrix.sub_mul, hW₀, hW₁, X₀, Matrix.mul_apply,
      Fin.sum_univ_three, Function.swap] at h0 h1
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    intro j; fin_cases j <;> assumption
  have hLip0 : TauCeti.HasLipschitzGrad (0 : ℝ) (fun _ : Matrix.SymmFrobenius (Fin 3) ↦ (0 : ℝ))
      (gradient (fun _ : Matrix.SymmFrobenius (Fin 3) ↦ (0 : ℝ))) := by
    have hgrad_c : ∀ x : Matrix.SymmFrobenius (Fin 3),
        gradient (fun _ : Matrix.SymmFrobenius (Fin 3) ↦ (0 : ℝ)) x = 0 := fun x ↦
      HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr (by
        simpa using hasFDerivAt_const (0 : ℝ) x))
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨le_rfl, fun x ↦ ?_, fun x y ↦ by simp [hgrad_c]⟩
    rw [hgrad_c]
    simpa using hasFDerivAt_const (0 : ℝ) x
  have hgrad0 : gradient (fun _ : Matrix.SymmFrobenius (Fin 3) ↦ (0 : ℝ)) (symmProjector X₀) =
      0 := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt, map_zero]
    exact hasFDerivAt_const (0 : ℝ) (symmProjector X₀)
  have hcoul : coulombOp g (symmProjector X₀) = (4 / 9 : ℝ) • W₀ := by
    apply Matrix.SymmFrobenius.toMatrix_injective
    ext μ ν
    rw [toMatrix_coulombOp_apply (separableTwoBodyKernel_symm_left ![W₀]), map_smul, hW₀]
    fin_cases μ <;> fin_cases ν <;>
      simp [separableTwoBodyKernel, Fin.sum_univ_three, hW₀, X₀, Matrix.mul_apply,
        Function.swap]; norm_num
  have hkkt : IsCDFTKKTPoint f W b X₀ := by
    rw [isCDFTKKTPoint_iff]
    refine ⟨hfeas, 0, ![-34 / 9, 0], ?_⟩
    have hH : effectiveHamiltonian f W X₀ ![-34 / 9, 0] = 0 := by
      rw [effectiveHamiltonian_apply,
        gradient_rksEnergyFunctional (separableTwoBodyKernel_symm_left ![W₀])
          (separableTwoBodyKernel_symm_pair ![W₀]) 0 (differentiableAt_const 0),
        hcoul, hgrad0, add_zero, Fin.sum_univ_two]
      dsimp [W]
      rw [zero_smul, add_zero, smul_smul, ← add_smul, ← add_smul]
      norm_num
    rw [hH]; simp
  exact ⟨hfeas, hlicq, isUnit_constraintGramMatrix_of_isRiemannianLICQAt hlicq,
    hasLipschitzGrad_rksEnergyFunctional (h := W₀) (separableTwoBodyKernel_symm_left ![W₀])
      (separableTwoBodyKernel_symm_pair ![W₀]) hLip0 0, hkkt⟩

end Witnesses

end Papers.arxiv_2608_05682
