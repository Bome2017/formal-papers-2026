

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph-Uwe Börner, Stefan Güttel, Thomas
   Günther, "Scalable parallel 3-D TEM inversion via rational approximation of the matrix
   exponential", arXiv:2605.19951, https://arxiv.org/abs/2605.19951v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19951.NedelecDiscretization
public import Papers.arxiv_2605_19951.RationalExponential

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Jacobian Computation, Adjoint Consistency, and Taylor Remainder Tests

Formalization of Section 3 (*The Inverse Problem*) and Section 3.1 (*Jacobian computation*,
`main.tex` lines 260–476) of Ralph-Uwe Börner, Stefan Güttel,
and Thomas Günther, *Scalable Parallel 3-D TEM Inversion via Rational Approximation of the Matrix
Exponential* (`arXiv:2605.19951v1`).

## Main declarations

- **Forward data & mass derivative**: `rbaDataChannel`, `rbaData`, `massDerivTensor`,
  `massDerivContract`, `massDerivContract_mulVec_ofReal`.
- **Global smoothness & Fréchet Jacobian**: `massDerivCLM`, `shiftedInvDerivCLM`,
  `hasFDerivAt_shiftedInv`, `contDiff_rbaShiftedSol`, `contDiff_rbaDataChannel`,
  `contDiff_rbaData`, `channelJacobian`, `hasFDerivAt_rbaDataChannel`, `stackedJacobian`,
  `stackedJacobian_apply`, `hasFDerivAt_rbaData`, `stackedJacobian_mulVec_eq_kronecker`.
- **Adjoint Jacobian, adjoint test & Taylor remainders**: `channelAdjointJacobian`,
  `transpose_inv_shiftedSystemMatrix`, `channelAdjointJacobian_eq_transpose`,
  `stackedAdjointJacobian_mulVec_eq_sum`, `adjoint_consistency_dotProduct`,
  `adjoint_consistency_inner`, `adjointRelativeMismatch`, `adjointRelativeMismatch_eq_zero`,
  `taylorRemainder0`, `taylorRemainder1`, `isBigO_taylorRemainder0`, `isBigO_taylorRemainder1`.
- **Source discrepancy counterexamples**: `verbatimStackedJacobian`, `verbatimChannelAdjoint`,
  `verbatimChannelAdjointBlockSum`, `twoTetErrataObs`, `erratum1_verbatimStackedJacobian_ne`,
  `erratum2_verbatimChannelAdjoint_dim_and_adjoint`.

## Source correspondence

- `main.tex`: Section 3 (`lines 266–277`, `rbaDataChannel`,
  `rbaData`); Section 3.1 (`lines 291–352`, `massDerivTensor`, `massDerivContract`,
  `massDerivContract_mulVec_ofReal`, `hasFDerivAt_shiftedInv`, `channelJacobian`,
  `hasFDerivAt_rbaDataChannel`, `stackedJacobian`, `hasFDerivAt_rbaData`,
  `stackedJacobian_mulVec_eq_kronecker`; `lines 353–455`, `channelAdjointJacobian`,
  `channelAdjointJacobian_eq_transpose`, `stackedAdjointJacobian_mulVec_eq_sum`,
  `taylorRemainder0`, `taylorRemainder1`, `isBigO_taylorRemainder0`, `isBigO_taylorRemainder1`,
  `adjoint_consistency_dotProduct`, `adjointRelativeMismatch_eq_zero`).

## Formalization Notes

1. Section 3.1 (`lines 317, 334`): vertical block vectors for `J` and `J v` print `J_1` and
   `J_1 v` in row 2 instead of `J_2` and `J_2 v`, contradicting the Kronecker RHS and Fréchet
   derivative when `K >= 2` (`erratum1_verbatimStackedJacobian_ne`).
2. Section 3.1 (`lines 355–360`): the channel adjoint formula for `J_j^T` tensors with the full
   `1 x K` row `(alpha_i^[1], ..., alpha_i^[K])` (`P x (K * M)` and independent of `j`) instead
   of the scalar residue `alpha_i^[j]` (`erratum2_verbatimChannelAdjoint_dim_and_adjoint`).
-/

@[expose] public section

noncomputable section

open Filter
open scoped ContDiff InnerProductSpace Matrix RealInnerProductSpace Topology

namespace TEMInversion

/-! ### 1. Forward Data Map, Mode-3 Mass Derivative Tensor, and Mode-2 Contraction -/

section ForwardDataAndMassTensor

variable {P N M m K_t : ℕ} (A : NedelecMeshAssembly P N) (Q : Matrix (Fin M) (Fin N) ℝ)
  (f : Fin N → ℝ)

section DataMaps
variable (ξ : Fin m → ℂ) (α : Fin K_t → Fin m → ℂ)

/-- Predicted data channel `d_j(m) = Q u(t_j, m)` at observation time `j`. -/
def rbaDataChannel (j : Fin K_t) (m_p : Fin P → ℝ) : Fin M → ℝ :=
  Q *ᵥ rbaFieldApprox A.globalStiffness (A.globalMass m_p) f ξ α j
theorem rbaDataChannel_def (j : Fin K_t) (m_p : Fin P → ℝ) : rbaDataChannel A Q f ξ α j m_p =
    Q *ᵥ rbaFieldApprox A.globalStiffness (A.globalMass m_p) f ξ α j := rfl
@[simp, grind =] theorem rbaDataChannel_apply (j : Fin K_t) (m_p : Fin P → ℝ) (r : Fin M) :
    rbaDataChannel A Q f ξ α j m_p r =
      (Q *ᵥ rbaFieldApprox A.globalStiffness (A.globalMass m_p) f ξ α j) r := rfl

/-- Stacked predicted data vector `d(m) ∈ ℝ^(K_t × M)` across all observation times. -/
def rbaData (m_p : Fin P → ℝ) : Fin K_t × Fin M → ℝ :=
  fun jm ↦ rbaDataChannel A Q f ξ α jm.1 m_p jm.2
theorem rbaData_def (m_p : Fin P → ℝ) :
    rbaData A Q f ξ α m_p = fun jm ↦ rbaDataChannel A Q f ξ α jm.1 m_p jm.2 := rfl
@[simp, grind =] theorem rbaData_apply (m_p : Fin P → ℝ) (j : Fin K_t) (r : Fin M) :
    rbaData A Q f ξ α m_p (j, r) = rbaDataChannel A Q f ξ α j m_p r := rfl
end DataMaps

/-- Third-order mass derivative tensor `∂_m M(m) ∈ ℝ^(N × N × P)` with `p`-th slice
`exp(m_p) M_p^(1)`. -/
def massDerivTensor (m_p : Fin P → ℝ) : Fin N → Fin N → Fin P → ℝ :=
  fun r s p ↦ Real.exp (m_p p) * A.elemUnitMass p r s
theorem massDerivTensor_def (m_p : Fin P → ℝ) :
    massDerivTensor A m_p = fun r s p ↦ Real.exp (m_p p) * A.elemUnitMass p r s := rfl
@[simp, grind =] theorem massDerivTensor_apply (m_p : Fin P → ℝ) (r s : Fin N) (p : Fin P) :
    massDerivTensor A m_p r s p = Real.exp (m_p p) * A.elemUnitMass p r s := rfl

/-- Mode-2 contraction `(∂_m M(m)) g ∈ ℂ^(N × P)` with entries
`∑ s, (∂_m M(m))_{r,s,p} g_s`. -/
def massDerivContract (m_p : Fin P → ℝ) (g : Fin N → ℂ) : Matrix (Fin N) (Fin P) ℂ :=
  Matrix.of fun r p ↦ ∑ s : Fin N, (massDerivTensor A m_p r s p : ℂ) * g s
theorem massDerivContract_def (m_p : Fin P → ℝ) (g : Fin N → ℂ) : massDerivContract A m_p g =
    Matrix.of fun r p ↦ ∑ s : Fin N, (massDerivTensor A m_p r s p : ℂ) * g s := rfl
@[simp, grind =] theorem massDerivContract_apply (m_p : Fin P → ℝ) (g : Fin N → ℂ)
    (r : Fin N) (p : Fin P) : massDerivContract A m_p g r p =
      ∑ s : Fin N, (massDerivTensor A m_p r s p : ℂ) * g s := rfl

/-- Applying the mode-2 contraction `(∂_m M(m)) g` to a real perturbation vector `v` equals the
directional mass derivative action `(D_m M(m)[v]) g`. -/
theorem massDerivContract_mulVec_ofReal (m_p : Fin P → ℝ) (g : Fin N → ℂ) (v : Fin P → ℝ) :
    massDerivContract A m_p g *ᵥ (Complex.ofReal ∘ v) =
      (∑ p : Fin P, (v p * Real.exp (m_p p) : ℂ) •
        (A.elemUnitMass p).map Complex.ofReal) *ᵥ g := by
  ext r; simp only [Matrix.mulVec, dotProduct, massDerivContract_apply, massDerivTensor_apply,
    Function.comp_apply, Complex.ofReal_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

end ForwardDataAndMassTensor

/-! ### 2. Global Smoothness and Exact Fréchet Jacobian -/

section SmoothnessAndJacobian

variable {P N M m K_t : ℕ} (A : NedelecMeshAssembly P N) (Q : Matrix (Fin M) (Fin N) ℝ)
  (f : Fin N → ℝ)

/-- Directional derivative `D_m M(m)[v]` of the complexified mass matrix as a continuous
`ℝ`-linear map into operators on `EuclideanSpace ℂ (Fin N)`. -/
def massDerivCLM (m_p : Fin P → ℝ) : EuclideanSpace ℝ (Fin P) →L[ℝ]
    (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) :=
  ∑ p : Fin P, ((ContinuousLinearMap.proj p).comp
    (EuclideanSpace.equiv (Fin P) ℝ).toContinuousLinearMap).smulRight ((Real.exp (m_p p) : ℂ) •
      Matrix.toEuclideanCLM (𝕜 := ℂ) ((A.elemUnitMass p).map Complex.ofReal))
theorem massDerivCLM_def (m_p : Fin P → ℝ) : massDerivCLM A m_p = ∑ p : Fin P,
    ((ContinuousLinearMap.proj p).comp
      (EuclideanSpace.equiv (Fin P) ℝ).toContinuousLinearMap).smulRight ((Real.exp (m_p p) : ℂ) •
        Matrix.toEuclideanCLM (𝕜 := ℂ) ((A.elemUnitMass p).map Complex.ofReal)) := rfl
@[simp, grind =] theorem massDerivCLM_apply (m_p : Fin P → ℝ) (v : EuclideanSpace ℝ (Fin P)) :
    massDerivCLM A m_p v = Matrix.toEuclideanCLM (𝕜 := ℂ) (∑ p : Fin P,
      (v.ofLp p * Real.exp (m_p p) : ℂ) • (A.elemUnitMass p).map Complex.ofReal) := by
  simp only [massDerivCLM_def, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.proj_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change v.ofLp p • ((Real.exp (m_p p) : ℂ) •
      Matrix.toEuclideanCLM (𝕜 := ℂ) ((A.elemUnitMass p).map Complex.ofReal)) = _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]; congr 1

/-- Fréchet derivative of `m ↦ (K - z M(m))⁻¹` on `EuclideanSpace ℝ (Fin P)` as an operator on
`EuclideanSpace ℂ (Fin N)`. -/
def shiftedInvDerivCLM (z : ℂ) (m_p : Fin P → ℝ) : EuclideanSpace ℝ (Fin P) →L[ℝ]
    (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) :=
  let invOp := Matrix.toEuclideanCLM (𝕜 := ℂ)
    (shiftedSystemMatrix A.globalStiffness (A.globalMass m_p) z)⁻¹
  let dA : EuclideanSpace ℝ (Fin P) →L[ℝ] (EuclideanSpace ℂ (Fin N) →L[ℂ]
    EuclideanSpace ℂ (Fin N)) :=
    -((ContinuousLinearMap.lsmul ℂ _ z).restrictScalars ℝ).comp (massDerivCLM A m_p)
  let compB := (ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (Fin N))
    (EuclideanSpace ℂ (Fin N)) (EuclideanSpace ℂ (Fin N))).bilinearRestrictScalars ℝ
  (-((compB invOp).comp ((compB.flip invOp).comp dA)))
theorem shiftedInvDerivCLM_def (z : ℂ) (m_p : Fin P → ℝ) : shiftedInvDerivCLM A z m_p =
    let invOp := Matrix.toEuclideanCLM (𝕜 := ℂ)
      (shiftedSystemMatrix A.globalStiffness (A.globalMass m_p) z)⁻¹
    let dA : EuclideanSpace ℝ (Fin P) →L[ℝ] (EuclideanSpace ℂ (Fin N) →L[ℂ]
      EuclideanSpace ℂ (Fin N)) :=
      -((ContinuousLinearMap.lsmul ℂ _ z).restrictScalars ℝ).comp (massDerivCLM A m_p)
    let compB := (ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (Fin N))
      (EuclideanSpace ℂ (Fin N)) (EuclideanSpace ℂ (Fin N))).bilinearRestrictScalars ℝ
    (-((compB invOp).comp ((compB.flip invOp).comp dA))) := rfl

/-- First-principles inverse-derivative identity `∂_m (A_i⁻¹)[v] = -A_i⁻¹ (∂_m A_i[v]) A_i⁻¹`
(`line 299`). -/
theorem shiftedInvDerivCLM_apply_eq_neg (z : ℂ) (m_p : Fin P → ℝ) (v : EuclideanSpace ℝ (Fin P)) :
    let invOp := Matrix.toEuclideanCLM (𝕜 := ℂ)
      (shiftedSystemMatrix A.globalStiffness (A.globalMass m_p) z)⁻¹
    let dAv := -(z • massDerivCLM A m_p v)
    shiftedInvDerivCLM A z m_p v = -(invOp.comp (dAv.comp invOp)) := by
  simp only [shiftedInvDerivCLM_def, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.bilinearRestrictScalars_apply_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.lsmul_apply]

/-- Simplified inverse-derivative formula `∂_m (A_i⁻¹)[v] = +ξ_i A_i⁻¹ (∂_m M(m)[v]) A_i⁻¹`
(`line 303`). -/
@[simp, grind =] theorem shiftedInvDerivCLM_apply (z : ℂ) (m_p : Fin P → ℝ)
    (v : EuclideanSpace ℝ (Fin P)) : shiftedInvDerivCLM A z m_p v =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (z •
        ((shiftedSystemMatrix A.globalStiffness (A.globalMass m_p) z)⁻¹ *
          (∑ p : Fin P, (v.ofLp p * Real.exp (m_p p) : ℂ) •
            (A.elemUnitMass p).map Complex.ofReal) *
          (shiftedSystemMatrix A.globalStiffness (A.globalMass m_p) z)⁻¹)) := by
  rw [shiftedInvDerivCLM_apply_eq_neg, ContinuousLinearMap.neg_comp,
    ContinuousLinearMap.comp_neg, neg_neg, massDerivCLM_apply,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
    ← map_mul, ← map_mul, ← map_smul, Matrix.mul_assoc]

private def shiftedSystemCLM (z : ℂ) (x : EuclideanSpace ℝ (Fin P)) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (shiftedSystemMatrix A.globalStiffness (A.globalMass x.ofLp) z)

private lemma shiftedSystemCLM_eq_sub_sum (z : ℂ) (x : EuclideanSpace ℝ (Fin P)) :
    shiftedSystemCLM A z x = Matrix.toEuclideanCLM (𝕜 := ℂ) (A.globalStiffness.map Complex.ofReal) -
      ∑ p : Fin P, (z * (Real.exp (x.ofLp p) : ℂ)) •
        Matrix.toEuclideanCLM (𝕜 := ℂ) ((A.elemUnitMass p).map Complex.ofReal) := by
  have hmat : shiftedSystemMatrix A.globalStiffness (A.globalMass x.ofLp) z =
      A.globalStiffness.map Complex.ofReal -
        ∑ p : Fin P, (z * (Real.exp (x.ofLp p) : ℂ)) • (A.elemUnitMass p).map Complex.ofReal := by
    rw [shiftedSystemMatrix_def, NedelecMeshAssembly.globalMass_def]
    ext r s; simp [Matrix.sum_apply, Finset.mul_sum, mul_assoc]
  rw [shiftedSystemCLM, hmat, map_sub, map_sum]; congr 1
  exact Finset.sum_congr rfl fun p _ ↦ map_smul _ _ _

private lemma isInvertible_shiftedSystemCLM {z : ℂ} (hz : ¬ (0 ≤ z.re ∧ z.im = 0))
    (x : EuclideanSpace ℝ (Fin P)) : (shiftedSystemCLM A z x).IsInvertible := by
  have hdet := (isUnit_det_shiftedSystemMatrix A.posSemidef_globalStiffness
    (A.posDef_globalMass x.ofLp) hz).ne_zero
  exact ⟨Matrix.toEuclideanCLE _ hdet, Matrix.coe_toEuclideanCLE _ hdet⟩

private lemma inverse_shiftedSystemCLM {z : ℂ} (hz : ¬ (0 ≤ z.re ∧ z.im = 0))
    (x : EuclideanSpace ℝ (Fin P)) : (shiftedSystemCLM A z x).inverse =
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        (shiftedSystemMatrix A.globalStiffness (A.globalMass x.ofLp) z)⁻¹ := by
  have hdet := (isUnit_det_shiftedSystemMatrix A.posSemidef_globalStiffness
    (A.posDef_globalMass x.ofLp) hz).ne_zero
  rw [shiftedSystemCLM, ← Matrix.coe_toEuclideanCLE _ hdet, ContinuousLinearMap.inverse_equiv]
  ext y; simp [Matrix.toEuclideanCLE_symm_apply]

private lemma contDiff_shiftedSystemCLM (z : ℂ) : ContDiff ℝ ⊤ (shiftedSystemCLM A z) := by
  rw [show shiftedSystemCLM A z = fun x ↦
      Matrix.toEuclideanCLM (𝕜 := ℂ) (A.globalStiffness.map Complex.ofReal) -
        ∑ p : Fin P, (z * (Real.exp (x.ofLp p) : ℂ)) •
          Matrix.toEuclideanCLM (𝕜 := ℂ) ((A.elemUnitMass p).map Complex.ofReal) from
    funext (shiftedSystemCLM_eq_sub_sum A z)]
  refine contDiff_const.sub (ContDiff.sum fun p _ ↦ ?_)
  have hcoord : ContDiff ℝ ⊤ fun x : EuclideanSpace ℝ (Fin P) ↦ x.ofLp p :=
    ((ContinuousLinearMap.proj p).comp
      (EuclideanSpace.equiv (Fin P) ℝ).toContinuousLinearMap).contDiff
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (Real.contDiff_exp.comp hcoord))).smul contDiff_const

private lemma hasFDerivAt_shiftedSystemCLM (z : ℂ) (m_0 : EuclideanSpace ℝ (Fin P)) :
    HasFDerivAt (shiftedSystemCLM A z)
      (-((ContinuousLinearMap.lsmul ℂ _ z).restrictScalars ℝ).comp (massDerivCLM A m_0.ofLp))
      m_0 := by
  let coordCLM (p : Fin P) : EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj p).comp (EuclideanSpace.equiv (Fin P) ℝ).toContinuousLinearMap
  have hterm (p : Fin P) :=
    ((((ContinuousLinearMap.lsmul ℂ ℂ z).restrictScalars ℝ).hasFDerivAt.comp m_0
      (Complex.ofRealCLM.hasFDerivAt.comp m_0 ((Real.hasDerivAt_exp (m_0.ofLp p)).comp_hasFDerivAt
        m_0 (coordCLM p).hasFDerivAt))).smul_const
      (Matrix.toEuclideanCLM (𝕜 := ℂ) ((A.elemUnitMass p).map Complex.ofReal))).congr_fderiv
      (show _ = ((ContinuousLinearMap.lsmul ℂ _ z).restrictScalars ℝ).comp
        ((coordCLM p).smulRight ((Real.exp (m_0.ofLp p) : ℂ) •
          Matrix.toEuclideanCLM (𝕜 := ℂ) ((A.elemUnitMass p).map Complex.ofReal))) from by
        ext1 v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.smulRight_apply,
          Complex.ofRealCLM_apply, smul_apply, smul_eq_mul, coordCLM,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.proj_apply]
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, smul_smul, Complex.ofReal_mul]
        congr 1; rw [mul_comm (Real.exp (m_0.ofLp p) : ℂ), ← mul_assoc]; rfl)
  have hsum := (hasFDerivAt_const
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (A.globalStiffness.map Complex.ofReal)) m_0).sub
    (HasFDerivAt.fun_sum (u := Finset.univ) fun p _ ↦ hterm p)
  refine (hsum.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ shiftedSystemCLM_eq_sub_sum A z x)).congr_fderiv ?_
  ext1 v; rw [zero_sub, neg_apply, neg_apply]; congr 1
  rw [sum_apply, ContinuousLinearMap.comp_apply, massDerivCLM_def, sum_apply, map_sum]; rfl

/-- **Derivative of the shifted inverse operator**:
`∂_m (A_i(m)⁻¹)[v] = -A_i(m)⁻¹ (∂_m A_i(m)[v]) A_i(m)⁻¹ = +ξ_i A_i(m)⁻¹ (∂_m M(m)[v]) A_i(m)⁻¹`
(`lines 299, 303`). -/
theorem hasFDerivAt_shiftedInv {z : ℂ} (hz : ¬ (0 ≤ z.re ∧ z.im = 0))
    (m_0 : EuclideanSpace ℝ (Fin P)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin P) ↦ Matrix.toEuclideanCLM (𝕜 := ℂ)
      (shiftedSystemMatrix A.globalStiffness (A.globalMass x.ofLp) z)⁻¹)
      (shiftedInvDerivCLM A z m_0.ofLp) m_0 := by
  have hinv := (hasFDerivAt_shiftedSystemCLM A z m_0).clm_inverse_of_completeSpace
    (isInvertible_shiftedSystemCLM A hz m_0)
  refine hinv.congr_of_eventuallyEq (Eventually.of_forall fun x ↦
    (inverse_shiftedSystemCLM A hz x).symm) |>.congr_fderiv ?_
  rw [inverse_shiftedSystemCLM A hz m_0, shiftedInvDerivCLM_def]

private def evalCLM (v : EuclideanSpace ℂ (Fin N)) :
    (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) →L[ℝ]
      EuclideanSpace ℂ (Fin N) where
  toFun L := L v; map_add' _ _ := rfl; map_smul' _ _ := rfl; cont := by fun_prop

private lemma toLp_rbaShiftedSol_eq (z : ℂ) (x : EuclideanSpace ℝ (Fin P)) :
    WithLp.toLp 2 (rbaShiftedSol A.globalStiffness (A.globalMass x.ofLp) f z) =
      evalCLM (WithLp.toLp 2 (Complex.ofReal ∘ f)) (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (shiftedSystemMatrix A.globalStiffness (A.globalMass x.ofLp) z)⁻¹) := by
  rw [rbaShiftedSol_def]; exact (Matrix.toEuclideanCLM_toLp _ _).symm

/-- **Global `C^∞` smoothness of shifted solutions** `m ↦ rbaShiftedSol K M(m) f z` whenever
`¬ (0 ≤ z.re ∧ z.im = 0)`. -/
theorem contDiff_rbaShiftedSol {z : ℂ} (hz : ¬ (0 ≤ z.re ∧ z.im = 0)) :
    ContDiff ℝ ⊤ fun x : EuclideanSpace ℝ (Fin P) ↦
      WithLp.toLp 2 (rbaShiftedSol A.globalStiffness (A.globalMass x.ofLp) f z) := by
  have hinv : ContDiff ℝ ⊤ fun x : EuclideanSpace ℝ (Fin P) ↦ (shiftedSystemCLM A z x).inverse :=
    contDiff_iff_contDiffAt.2 fun x ↦
      (contDiff_shiftedSystemCLM A z).contDiffAt.clm_inverse (isInvertible_shiftedSystemCLM A hz x)
  have hfun : (fun x : EuclideanSpace ℝ (Fin P) ↦
        WithLp.toLp 2 (rbaShiftedSol A.globalStiffness (A.globalMass x.ofLp) f z)) =
      fun x ↦ evalCLM (WithLp.toLp 2 (Complex.ofReal ∘ f)) (shiftedSystemCLM A z x).inverse := by
    ext1 x; rw [toLp_rbaShiftedSol_eq, inverse_shiftedSystemCLM A hz x]
  rw [hfun]; exact (evalCLM _).contDiff.comp hinv

private def dataChannelCoordCLM (α : Fin m → ℂ) (r : Fin M) :
    (Fin m → EuclideanSpace ℂ (Fin N)) →L[ℝ] ℝ :=
  ∑ i : Fin m, ∑ s : Fin N, (2 * Q r s) •
    (Complex.reCLM.comp (((ContinuousLinearMap.lsmul ℂ ℂ (α i)).restrictScalars ℝ).comp
      (((ContinuousLinearMap.proj s).comp
        ((EuclideanSpace.equiv (Fin N) ℂ).toContinuousLinearMap.restrictScalars ℝ)).comp
        (ContinuousLinearMap.proj (R := ℝ) i))))

private lemma dataChannelCoordCLM_apply (α : Fin m → ℂ) (r : Fin M) (g : Fin m → Fin N → ℂ) :
    dataChannelCoordCLM Q α r (fun i ↦ WithLp.toLp 2 (g i)) =
      ∑ i : Fin m, ∑ s : Fin N, 2 * Q r s * (α i * g i s).re := by
  simp [dataChannelCoordCLM, smul_eq_mul, mul_assoc]

private lemma rbaDataChannel_eq_coordCLM (ξ : Fin m → ℂ) (α : Fin K_t → Fin m → ℂ)
    (j : Fin K_t) (m_p : Fin P → ℝ) (r : Fin M) :
    rbaDataChannel A Q f ξ α j m_p r = dataChannelCoordCLM Q (α j) r
      (fun i ↦ WithLp.toLp 2 (rbaShiftedSol A.globalStiffness (A.globalMass m_p) f (ξ i))) := by
  rw [dataChannelCoordCLM_apply, rbaDataChannel_apply, Matrix.mulVec, dotProduct]
  simp_rw [rbaFieldApprox_apply, Complex.re_sum, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

/-- **Global `C^∞` smoothness of each data channel** `m ↦ d_j(m)`. -/
theorem contDiff_rbaDataChannel {ξ : Fin m → ℂ} (hξ : ∀ i, ¬ (0 ≤ (ξ i).re ∧ (ξ i).im = 0))
    (α : Fin K_t → Fin m → ℂ) (j : Fin K_t) : ContDiff ℝ ⊤ fun x : EuclideanSpace ℝ (Fin P) ↦
      WithLp.toLp 2 (rbaDataChannel A Q f ξ α j x.ofLp) := by
  refine (EuclideanSpace.equiv (Fin M) ℝ).symm.toContinuousLinearMap.contDiff.comp
    (contDiff_pi' fun r ↦ ?_)
  simp_rw [rbaDataChannel_eq_coordCLM]
  exact (dataChannelCoordCLM Q (α j) r).contDiff.comp
    (contDiff_pi' fun i ↦ contDiff_rbaShiftedSol A f (hξ i))

/-- **Global `C^∞` smoothness of the stacked data map** `m ↦ d(m)`. -/
theorem contDiff_rbaData {ξ : Fin m → ℂ} (hξ : ∀ i, ¬ (0 ≤ (ξ i).re ∧ (ξ i).im = 0))
    (α : Fin K_t → Fin m → ℂ) : ContDiff ℝ ⊤ fun x : EuclideanSpace ℝ (Fin P) ↦
      WithLp.toLp 2 (rbaData A Q f ξ α x.ofLp) := by
  refine (EuclideanSpace.equiv (Fin K_t × Fin M) ℝ).symm.toContinuousLinearMap.contDiff.comp
    (contDiff_pi' fun ⟨j, r⟩ ↦ ?_)
  simp_rw [rbaData_apply]
  exact ((ContinuousLinearMap.proj r).comp
    (EuclideanSpace.equiv (Fin M) ℝ).toContinuousLinearMap).contDiff.comp
    (contDiff_rbaDataChannel A Q f hξ α j)

section ChannelJac
variable (ξ : Fin m → ℂ) (α : Fin K_t → Fin m → ℂ)

/-- Channel Jacobian matrix `J_j(m) ∈ ℝ^(M × P)` (`lines 307–309`). -/
def channelJacobian (j : Fin K_t) (m_p : Fin P → ℝ) : Matrix (Fin M) (Fin P) ℝ :=
  Matrix.of fun r p ↦ 2 * (∑ i : Fin m, α j i * ξ i * (Q.map Complex.ofReal *
    (shiftedSystemMatrix A.globalStiffness (A.globalMass m_p) (ξ i))⁻¹ *
    massDerivContract A m_p
      (rbaShiftedSol A.globalStiffness (A.globalMass m_p) f (ξ i))) r p).re
theorem channelJacobian_def (j : Fin K_t) (m_p : Fin P → ℝ) : channelJacobian A Q f ξ α j m_p =
    Matrix.of fun r p ↦ 2 * (∑ i : Fin m, α j i * ξ i * (Q.map Complex.ofReal *
      (shiftedSystemMatrix A.globalStiffness (A.globalMass m_p) (ξ i))⁻¹ *
      massDerivContract A m_p
        (rbaShiftedSol A.globalStiffness (A.globalMass m_p) f (ξ i))) r p).re := rfl
@[simp, grind =] theorem channelJacobian_apply (j : Fin K_t) (m_p : Fin P → ℝ) (r : Fin M)
    (p : Fin P) : channelJacobian A Q f ξ α j m_p r p = 2 * (∑ i : Fin m, α j i * ξ i *
      (Q.map Complex.ofReal * (shiftedSystemMatrix A.globalStiffness (A.globalMass m_p) (ξ i))⁻¹ *
        massDerivContract A m_p
          (rbaShiftedSol A.globalStiffness (A.globalMass m_p) f (ξ i))) r p).re := rfl

private lemma channelJacobian_mulVec_apply (j : Fin K_t) (m_p v : Fin P → ℝ) (r : Fin M) :
    (channelJacobian A Q f ξ α j m_p *ᵥ v) r = 2 * (∑ i : Fin m, α j i * ξ i * (Q.map Complex.ofReal
      *ᵥ ((shiftedSystemMatrix A.globalStiffness (A.globalMass m_p) (ξ i))⁻¹ *ᵥ
        (massDerivContract A m_p (rbaShiftedSol A.globalStiffness (A.globalMass m_p) f (ξ i)) *ᵥ
          (Complex.ofReal ∘ v)))) r).re := by
  conv_lhs =>
    simp only [Matrix.mulVec, dotProduct, channelJacobian_apply, Finset.sum_mul, Finset.mul_sum,
      Complex.re_sum]; rw [Finset.sum_comm]
  rw [Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul : (Q.map Complex.ofReal *ᵥ
      ((shiftedSystemMatrix A.globalStiffness (A.globalMass m_p) (ξ i))⁻¹ *ᵥ
        (massDerivContract A m_p (rbaShiftedSol A.globalStiffness (A.globalMass m_p) f (ξ i)) *ᵥ
          (Complex.ofReal ∘ v)))) r = ∑ p : Fin P, (Q.map Complex.ofReal *
        (shiftedSystemMatrix A.globalStiffness (A.globalMass m_p) (ξ i))⁻¹ *
        massDerivContract A m_p
          (rbaShiftedSol A.globalStiffness (A.globalMass m_p) f (ξ i))) r p * (v p : ℂ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; rfl
  rw [hmul, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [mul_assoc 2, mul_comm _ (v p), ← Complex.re_ofReal_mul]; congr 2; ring
end ChannelJac

/-- **Exact Channel Jacobian Theorem**: the Fréchet derivative of `m ↦ d_j(m)` at `m_0` is the
Euclidean linear operator of `channelJacobian A Q f ξ α j m_0.ofLp` (`lines 307–309`). -/
theorem hasFDerivAt_rbaDataChannel {ξ : Fin m → ℂ} (hξ : ∀ i, ¬ (0 ≤ (ξ i).re ∧ (ξ i).im = 0))
    (α : Fin K_t → Fin m → ℂ) (j : Fin K_t) (m_0 : EuclideanSpace ℝ (Fin P)) :
    HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin P) ↦ WithLp.toLp 2 (rbaDataChannel A Q f ξ α j x.ofLp))
      (channelJacobian A Q f ξ α j m_0.ofLp).toEuclideanLin.toContinuousLinearMap m_0 := by
  have hsol (i : Fin m) := ((evalCLM (WithLp.toLp 2 (Complex.ofReal ∘ f))).hasFDerivAt.comp m_0
    (hasFDerivAt_shiftedInv A (hξ i) m_0)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ toLp_rbaShiftedSol_eq A f (ξ i) x)
  have hcoord (r : Fin M) := ((dataChannelCoordCLM Q (α j) r).hasFDerivAt.comp m_0
    (hasFDerivAt_pi.2 hsol)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ rbaDataChannel_eq_coordCLM A Q f ξ α j x.ofLp r)
  refine ((EuclideanSpace.equiv (Fin M) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp m_0
    (hasFDerivAt_pi.2 hcoord)).congr_fderiv ?_; ext1 v; refine PiLp.ext fun r ↦ ?_
  have hsolv (i : Fin m) : ((evalCLM (WithLp.toLp 2 (Complex.ofReal ∘ f))).comp
      (shiftedInvDerivCLM A (ξ i) m_0.ofLp)) v = WithLp.toLp 2 (ξ i •
        ((shiftedSystemMatrix A.globalStiffness (A.globalMass m_0.ofLp) (ξ i))⁻¹ *ᵥ
          (massDerivContract A m_0.ofLp (rbaShiftedSol A.globalStiffness (A.globalMass m_0.ofLp)
            f (ξ i)) *ᵥ (Complex.ofReal ∘ v.ofLp)))) := by
    change (shiftedInvDerivCLM A (ξ i) m_0.ofLp v) (WithLp.toLp 2 (Complex.ofReal ∘ f)) = _
    simp only [shiftedInvDerivCLM_apply, Matrix.toEuclideanCLM_toLp, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, massDerivContract_mulVec_ofReal, rbaShiftedSol_def]
  change (dataChannelCoordCLM Q (α j) r fun i ↦ ((evalCLM (WithLp.toLp 2 (Complex.ofReal ∘ f))).comp
    (shiftedInvDerivCLM A (ξ i) m_0.ofLp)) v) = (channelJacobian A Q f ξ α j m_0.ofLp *ᵥ v.ofLp) r
  simp_rw [hsolv, dataChannelCoordCLM_apply, channelJacobian_mulVec_apply]
  rw [Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ∑ s : Fin N, 2 * Q r s * (α j i * (ξ i * _)).re =
    2 * (α j i * ξ i * ∑ s : Fin N, (Q r s : ℂ) * _).re
  rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_assoc 2 (Q r s), ← Complex.re_ofReal_mul (Q r s)]; congr 2; ring

section StackedJac
variable (ξ : Fin m → ℂ) (α : Fin K_t → Fin m → ℂ)

/-- Full stacked Jacobian `J(m) ∈ ℝ^((K_t × M) × P)` built via `Matrix.kroneckerMap (*)`
(`lines 319–325`). -/
def stackedJacobian (m_p : Fin P → ℝ) : Matrix (Fin K_t × Fin M) (Fin P) ℝ :=
  ((2 : ℝ) • ((∑ i : Fin m, Matrix.kroneckerMap (· * ·)
    (Matrix.of fun (j : Fin K_t) (_ : Fin 1) ↦ α j i)
    (ξ i • (Q.map Complex.ofReal *
      (shiftedSystemMatrix A.globalStiffness (A.globalMass m_p) (ξ i))⁻¹ *
      massDerivContract A m_p
        (rbaShiftedSol A.globalStiffness (A.globalMass m_p) f (ξ i)))))).map
    Complex.re).submatrix id (fun p : Fin P ↦ ((0 : Fin 1), p))
theorem stackedJacobian_def (m_p : Fin P → ℝ) : stackedJacobian A Q f ξ α m_p =
    ((2 : ℝ) • ((∑ i : Fin m, Matrix.kroneckerMap (· * ·)
      (Matrix.of fun (j : Fin K_t) (_ : Fin 1) ↦ α j i) (ξ i • (Q.map Complex.ofReal *
        (shiftedSystemMatrix A.globalStiffness (A.globalMass m_p) (ξ i))⁻¹ *
        massDerivContract A m_p
          (rbaShiftedSol A.globalStiffness (A.globalMass m_p) f (ξ i)))))).map
      Complex.re).submatrix id (fun p : Fin P ↦ ((0 : Fin 1), p)) := rfl
@[simp, grind =] theorem stackedJacobian_apply (m_p : Fin P → ℝ) (j : Fin K_t) (r : Fin M)
    (p : Fin P) : stackedJacobian A Q f ξ α m_p (j, r) p = channelJacobian A Q f ξ α j m_p r p := by
  simp [stackedJacobian_def, channelJacobian_apply, Matrix.sum_apply, Complex.re_sum, mul_assoc]
end StackedJac

/-- **Full Stacked Jacobian Theorem**: the Fréchet derivative of the stacked forward data map
`m ↦ d(m)` at `m_0` equals
`(stackedJacobian A Q f ξ α m_0.ofLp).toEuclideanLin.toContinuousLinearMap`. -/
theorem hasFDerivAt_rbaData {ξ : Fin m → ℂ} (hξ : ∀ i, ¬ (0 ≤ (ξ i).re ∧ (ξ i).im = 0))
    (α : Fin K_t → Fin m → ℂ) (m_0 : EuclideanSpace ℝ (Fin P)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin P) ↦ WithLp.toLp 2 (rbaData A Q f ξ α x.ofLp))
      (stackedJacobian A Q f ξ α m_0.ofLp).toEuclideanLin.toContinuousLinearMap m_0 := by
  have hcoord (jm : Fin K_t × Fin M) := (((ContinuousLinearMap.proj jm.2).comp
    (EuclideanSpace.equiv (Fin M) ℝ).toContinuousLinearMap).hasFDerivAt.comp m_0
    (hasFDerivAt_rbaDataChannel A Q f hξ α jm.1 m_0)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)
  refine (((EuclideanSpace.equiv (Fin K_t × Fin M) ℝ).symm.toContinuousLinearMap).hasFDerivAt.comp
    m_0 (hasFDerivAt_pi.2 hcoord)).congr_fderiv ?_
  ext1 v; refine PiLp.ext fun ⟨j, r⟩ ↦ ?_; simp [Matrix.mulVec, dotProduct]

/-- Kronecker action formula for `J v` (`lines 332–343`). -/
theorem stackedJacobian_mulVec_eq_kronecker (ξ : Fin m → ℂ) (α : Fin K_t → Fin m → ℂ)
    (m_p v : Fin P → ℝ) (j : Fin K_t) (r : Fin M) :
    (stackedJacobian A Q f ξ α m_p *ᵥ v) (j, r) =
      2 * ((∑ i : Fin m, Matrix.kroneckerMap (· * ·)
        (Matrix.of fun (k : Fin K_t) (_ : Fin 1) ↦ α k i)
        (Matrix.of fun (s : Fin M) (_ : Fin 1) ↦
          ξ i * (Q.map Complex.ofReal *ᵥ
            ((shiftedSystemMatrix A.globalStiffness (A.globalMass m_p) (ξ i))⁻¹ *ᵥ
              (massDerivContract A m_p
                (rbaShiftedSol A.globalStiffness (A.globalMass m_p) f (ξ i)) *ᵥ
                (Complex.ofReal ∘ v)))) s)) (j, r) ((0 : Fin 1), (0 : Fin 1))).re := by
  have hrow : (stackedJacobian A Q f ξ α m_p *ᵥ v) (j, r) =
      (channelJacobian A Q f ξ α j m_p *ᵥ v) r := by simp [Matrix.mulVec, dotProduct]
  rw [hrow, channelJacobian_mulVec_apply]; simp [Matrix.sum_apply, mul_assoc]

end SmoothnessAndJacobian

/-! ### 3. Adjoint Jacobian, Euclidean Adjoint Test, and Taylor Remainders -/

section AdjointAndTaylor

variable {P N M m K_t : ℕ} (A : NedelecMeshAssembly P N) (Q : Matrix (Fin M) (Fin N) ℝ)
  (f : Fin N → ℝ)

/-- Symmetry of `(K - z M(m))⁻¹` inherited from the symmetry of `K` and `M(m)`. -/
theorem transpose_inv_shiftedSystemMatrix (m_p : Fin P → ℝ) (z : ℂ) :
    ((shiftedSystemMatrix A.globalStiffness (A.globalMass m_p) z)⁻¹)ᵀ =
      (shiftedSystemMatrix A.globalStiffness (A.globalMass m_p) z)⁻¹ := by
  have hsym : (shiftedSystemMatrix A.globalStiffness (A.globalMass m_p) z)ᵀ =
      shiftedSystemMatrix A.globalStiffness (A.globalMass m_p) z := by
    ext r s; simp only [Matrix.transpose_apply, shiftedSystemMatrix_apply]
    rw [A.isSymm_globalStiffness.apply, (A.isSymm_globalMass m_p).apply]
  rw [Matrix.transpose_nonsing_inv, hsym]

section AdjointOps
variable (ξ : Fin m → ℂ) (α : Fin K_t → Fin m → ℂ)

/-- Channel adjoint Jacobian `J_j^T ∈ ℝ^(P × M)` (`lines 355–360`, corrected to use the scalar
residue `α j i`). -/
def channelAdjointJacobian (j : Fin K_t) (m_p : Fin P → ℝ) : Matrix (Fin P) (Fin M) ℝ :=
  Matrix.of fun p r ↦ 2 * (∑ i : Fin m, α j i * ξ i *
    ((massDerivContract A m_p (rbaShiftedSol A.globalStiffness (A.globalMass m_p) f (ξ i)))ᵀ *
      (shiftedSystemMatrix A.globalStiffness (A.globalMass m_p) (ξ i))⁻¹ *
      (Q.map Complex.ofReal)ᵀ) p r).re
theorem channelAdjointJacobian_def (j : Fin K_t) (m_p : Fin P → ℝ) :
    channelAdjointJacobian A Q f ξ α j m_p = Matrix.of fun p r ↦ 2 * (∑ i : Fin m, α j i * ξ i *
      ((massDerivContract A m_p (rbaShiftedSol A.globalStiffness (A.globalMass m_p) f (ξ i)))ᵀ *
        (shiftedSystemMatrix A.globalStiffness (A.globalMass m_p) (ξ i))⁻¹ *
        (Q.map Complex.ofReal)ᵀ) p r).re := rfl
@[simp, grind =] theorem channelAdjointJacobian_apply (j : Fin K_t) (m_p : Fin P → ℝ) (p : Fin P)
    (r : Fin M) : channelAdjointJacobian A Q f ξ α j m_p p r = 2 * (∑ i : Fin m, α j i * ξ i *
      ((massDerivContract A m_p (rbaShiftedSol A.globalStiffness (A.globalMass m_p) f (ξ i)))ᵀ *
        (shiftedSystemMatrix A.globalStiffness (A.globalMass m_p) (ξ i))⁻¹ *
        (Q.map Complex.ofReal)ᵀ) p r).re := rfl

/-- The channel adjoint matrix `channelAdjointJacobian` equals the transpose of
`channelJacobian`. -/
theorem channelAdjointJacobian_eq_transpose (j : Fin K_t) (m_p : Fin P → ℝ) :
    channelAdjointJacobian A Q f ξ α j m_p = (channelJacobian A Q f ξ α j m_p)ᵀ := by
  ext p r; simp only [channelAdjointJacobian_apply, Matrix.transpose_apply, channelJacobian_apply]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hT : (Q.map Complex.ofReal * (shiftedSystemMatrix A.globalStiffness (A.globalMass m_p)
      (ξ i))⁻¹ * massDerivContract A m_p
      (rbaShiftedSol A.globalStiffness (A.globalMass m_p) f (ξ i)))ᵀ =
      (massDerivContract A m_p (rbaShiftedSol A.globalStiffness (A.globalMass m_p) f (ξ i)))ᵀ *
      (shiftedSystemMatrix A.globalStiffness (A.globalMass m_p) (ξ i))⁻¹ *
      (Q.map Complex.ofReal)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc,
      transpose_inv_shiftedSystemMatrix]
  rw [← hT, Matrix.transpose_apply]

/-- Stacked adjoint action `J^T w = ∑ j, J_j^T w_j` (`line 372`). -/
theorem stackedAdjointJacobian_mulVec_eq_sum (m_p : Fin P → ℝ) (w : Fin K_t × Fin M → ℝ) :
    (stackedJacobian A Q f ξ α m_p)ᵀ *ᵥ w =
      ∑ j : Fin K_t, channelAdjointJacobian A Q f ξ α j m_p *ᵥ fun r ↦ w (j, r) := by
  ext p; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type,
    stackedJacobian_apply, Finset.sum_apply, channelAdjointJacobian_eq_transpose]

/-- **Adjoint consistency identity** (`line 430`) in dot-product form:
`(J δm) ⬝ᵥ δd = δm ⬝ᵥ (J^T δd)`. -/
theorem adjoint_consistency_dotProduct (m_p : Fin P → ℝ) (δm : Fin P → ℝ)
    (δd : Fin K_t × Fin M → ℝ) : (stackedJacobian A Q f ξ α m_p *ᵥ δm) ⬝ᵥ δd =
      δm ⬝ᵥ ((stackedJacobian A Q f ξ α m_p)ᵀ *ᵥ δd) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, dotProduct_comm]

/-- **Euclidean adjoint consistency identity** (`lines 430, 372`) on `EuclideanSpace ℝ`:
`⟪J δm, δd⟫ = ⟪δm, ∑ j, J_j^T δd_j⟫`. -/
theorem adjoint_consistency_inner (m_p : Fin P → ℝ) (δm : Fin P → ℝ) (δd : Fin K_t × Fin M → ℝ) :
    ⟪WithLp.toLp 2 (stackedJacobian A Q f ξ α m_p *ᵥ δm), WithLp.toLp 2 δd⟫_ℝ =
      ⟪WithLp.toLp 2 δm, WithLp.toLp 2
        (∑ j : Fin K_t, channelAdjointJacobian A Q f ξ α j m_p *ᵥ fun r ↦ δd (j, r))⟫_ℝ := by
  rw [← stackedAdjointJacobian_mulVec_eq_sum]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simpa only [dotProduct, mul_comm] using adjoint_consistency_dotProduct A Q f ξ α m_p δm δd

/-- Relative mismatch in the standard adjoint test (`lines 436–450`). -/
def adjointRelativeMismatch (m_p : Fin P → ℝ) (δm : Fin P → ℝ) (δd : Fin K_t × Fin M → ℝ) : ℝ :=
  |(stackedJacobian A Q f ξ α m_p *ᵥ δm) ⬝ᵥ δd -
      δm ⬝ᵥ ((stackedJacobian A Q f ξ α m_p)ᵀ *ᵥ δd)| /
    max |(stackedJacobian A Q f ξ α m_p *ᵥ δm) ⬝ᵥ δd|
      |δm ⬝ᵥ ((stackedJacobian A Q f ξ α m_p)ᵀ *ᵥ δd)|
theorem adjointRelativeMismatch_def (m_p : Fin P → ℝ) (δm : Fin P → ℝ)
    (δd : Fin K_t × Fin M → ℝ) : adjointRelativeMismatch A Q f ξ α m_p δm δd =
      |(stackedJacobian A Q f ξ α m_p *ᵥ δm) ⬝ᵥ δd -
          δm ⬝ᵥ ((stackedJacobian A Q f ξ α m_p)ᵀ *ᵥ δd)| /
        max |(stackedJacobian A Q f ξ α m_p *ᵥ δm) ⬝ᵥ δd|
          |δm ⬝ᵥ ((stackedJacobian A Q f ξ α m_p)ᵀ *ᵥ δd)| := rfl
/-- The exact discrete adjoint exhibits zero relative mismatch (`lines 436–450`). -/
@[simp] theorem adjointRelativeMismatch_eq_zero (m_p : Fin P → ℝ) (δm : Fin P → ℝ)
    (δd : Fin K_t × Fin M → ℝ) : adjointRelativeMismatch A Q f ξ α m_p δm δd = 0 := by
  rw [adjointRelativeMismatch_def, adjoint_consistency_dotProduct, sub_self, abs_zero, zero_div]

/-- Zeroth-order Taylor remainder `r₀(h) = d(m + h δm) - d(m)` (`eq:e0`, `lines 404–409`). -/
def taylorRemainder0 (m_p δm : Fin P → ℝ) (h : ℝ) : Fin K_t × Fin M → ℝ :=
  rbaData A Q f ξ α (m_p + h • δm) - rbaData A Q f ξ α m_p
theorem taylorRemainder0_def (m_p δm : Fin P → ℝ) (h : ℝ) : taylorRemainder0 A Q f ξ α m_p δm h =
    rbaData A Q f ξ α (m_p + h • δm) - rbaData A Q f ξ α m_p := rfl
@[simp, grind =] theorem taylorRemainder0_apply (m_p δm : Fin P → ℝ) (h : ℝ)
    (jm : Fin K_t × Fin M) : taylorRemainder0 A Q f ξ α m_p δm h jm =
      rbaData A Q f ξ α (m_p + h • δm) jm - rbaData A Q f ξ α m_p jm := rfl

/-- First-order Taylor remainder `r₁(h) = d(m + h δm) - d(m) - h J(m) δm`
(`eq:e1`, `lines 391–394`). -/
def taylorRemainder1 (m_p δm : Fin P → ℝ) (h : ℝ) : Fin K_t × Fin M → ℝ :=
  rbaData A Q f ξ α (m_p + h • δm) - rbaData A Q f ξ α m_p -
    h • (stackedJacobian A Q f ξ α m_p *ᵥ δm)
theorem taylorRemainder1_def (m_p δm : Fin P → ℝ) (h : ℝ) : taylorRemainder1 A Q f ξ α m_p δm h =
    rbaData A Q f ξ α (m_p + h • δm) - rbaData A Q f ξ α m_p -
      h • (stackedJacobian A Q f ξ α m_p *ᵥ δm) := rfl
@[simp, grind =] theorem taylorRemainder1_apply (m_p δm : Fin P → ℝ) (h : ℝ)
    (jm : Fin K_t × Fin M) : taylorRemainder1 A Q f ξ α m_p δm h jm =
      rbaData A Q f ξ α (m_p + h • δm) jm - rbaData A Q f ξ α m_p jm -
        h * (stackedJacobian A Q f ξ α m_p *ᵥ δm) jm := rfl
end AdjointOps

/-- **First-order difference asymptotic** (`eq:e0`, `lines 410–413`):
`‖d(m + h δm) - d(m)‖₂ = O(h)` as `h → 0`. -/
theorem isBigO_taylorRemainder0 {ξ : Fin m → ℂ} (hξ : ∀ i, ¬ (0 ≤ (ξ i).re ∧ (ξ i).im = 0))
    (α : Fin K_t → Fin m → ℂ) (m_p δm : Fin P → ℝ) :
    (fun h : ℝ ↦ ‖WithLp.toLp 2 (taylorRemainder0 A Q f ξ α m_p δm h)‖) =O[𝓝 0]
      fun h : ℝ ↦ h := by
  let mE : EuclideanSpace ℝ (Fin P) := WithLp.toLp 2 m_p
  let δmE : EuclideanSpace ℝ (Fin P) := WithLp.toLp 2 δm
  let hline := ((hasDerivAt_id (0 : ℝ)).smul_const δmE).const_add mE
  have hd := ((hasFDerivAt_rbaData A Q f hξ α
    (mE + id (0 : ℝ) • δmE)).comp_hasDerivAt 0 hline).differentiableAt.isBigO_sub
  have hsub (h : ℝ) : (WithLp.toLp 2 (taylorRemainder0 A Q f ξ α m_p δm h) :
      EuclideanSpace ℝ (Fin K_t × Fin M)) =
      (WithLp.toLp 2 (rbaData A Q f ξ α (mE + id h • δmE).ofLp) : EuclideanSpace ℝ _) -
      WithLp.toLp 2 (rbaData A Q f ξ α (mE + id (0 : ℝ) • δmE).ofLp) := by
    refine PiLp.ext fun jm ↦ ?_; simp [taylorRemainder0_apply, mE, δmE]
  simpa [hsub, sub_zero] using hd.norm_left

/-- **Second-order Taylor remainder asymptotic** (`eq:e1`, `lines 379–398`):
`‖d(m + h δm) - d(m) - h J(m) δm‖₂ = O(h²)` as `h → 0`. -/
theorem isBigO_taylorRemainder1 {ξ : Fin m → ℂ} (hξ : ∀ i, ¬ (0 ≤ (ξ i).re ∧ (ξ i).im = 0))
    (α : Fin K_t → Fin m → ℂ) (m_p δm : Fin P → ℝ) :
    (fun h : ℝ ↦ ‖WithLp.toLp 2 (taylorRemainder1 A Q f ξ α m_p δm h)‖) =O[𝓝 0]
      fun h : ℝ ↦ h ^ 2 := by
  let mE : EuclideanSpace ℝ (Fin P) := WithLp.toLp 2 m_p
  let δmE : EuclideanSpace ℝ (Fin P) := WithLp.toLp 2 δm
  let γ : ℝ → EuclideanSpace ℝ (Fin K_t × Fin M) :=
    fun h ↦ WithLp.toLp 2 (rbaData A Q f ξ α (mE + id h • δmE).ofLp)
  have hγ_cd : ContDiff ℝ 2 γ := ((contDiff_rbaData A Q f hξ α).of_le (by simp)).comp
    (contDiff_const.add (contDiff_id.smul contDiff_const))
  have htay := (taylor_isLittleO_univ (x₀ := (0 : ℝ)) hγ_cd).isBigO
  have hquad : (fun h : ℝ ↦ ((1 / 2 : ℝ) * h ^ 2) • iteratedDeriv 2 γ 0) =O[𝓝 0]
      fun h : ℝ ↦ h ^ 2 := by
    refine Asymptotics.IsBigO.of_bound ((1 / 2 : ℝ) * ‖iteratedDeriv 2 γ 0‖)
      (Eventually.of_forall fun h ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (sq_nonneg h), Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]; ring_nf; rfl
  let hline := ((hasDerivAt_id (0 : ℝ)).smul_const δmE).const_add mE
  have hcomp := (hasFDerivAt_rbaData A Q f hξ α (mE + id (0 : ℝ) • δmE)).comp_hasDerivAt 0 hline
  have hderiv : deriv γ 0 = WithLp.toLp 2 (stackedJacobian A Q f ξ α m_p *ᵥ δm) := by
    rw [show γ = ((fun x ↦ WithLp.toLp 2 (rbaData A Q f ξ α x.ofLp)) ∘ fun x ↦ mE + id x • δmE)
      from rfl, hcomp.deriv]; simp [mE, δmE, Matrix.toLpLin_apply]
  have hsplit (h : ℝ) : (WithLp.toLp 2 (taylorRemainder1 A Q f ξ α m_p δm h) :
      EuclideanSpace ℝ (Fin K_t × Fin M)) = (γ h - taylorWithinEval γ 2 Set.univ 0 h) +
        ((1 / 2 : ℝ) * h ^ 2) • iteratedDeriv 2 γ 0 := by
    have ht : taylorWithinEval γ 2 Set.univ 0 h =
        γ 0 + h • deriv γ 0 + ((1 / 2 : ℝ) * h ^ 2) • iteratedDeriv 2 γ 0 := by
      simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
        iteratedDeriv_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, Nat.cast_zero,
        zero_add, one_mul, inv_one, pow_one, sub_zero, show (1 + 1 : ℕ) = 2 by rfl, add_assoc]
      norm_num
    rw [ht, hderiv]; refine PiLp.ext fun jm ↦ ?_
    simp [γ, mE, δmE, taylorRemainder1_apply, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  simpa only [hsplit] using ((htay.congr_right fun h ↦ by simp).add hquad).norm_left

end AdjointAndTaylor

/-! ### 4. Source Discrepancy Counterexamples on `twoTetAssembly` -/

section ErrataCounterexamples

variable {P N M m K_t : ℕ} (A : NedelecMeshAssembly P N) (Q : Matrix (Fin M) (Fin N) ℝ)
  (f : Fin N → ℝ) (ξ : Fin m → ℂ)

/-- Verbatim stacked Jacobian from `main.tex` (`lines 317, 334`),
which repeats `J_0` in channel `1` when `K_t = 2`. -/
def verbatimStackedJacobian (α : Fin 2 → Fin m → ℂ) (m_p : Fin P → ℝ) :
    Matrix (Fin 2 × Fin M) (Fin P) ℝ :=
  Matrix.of fun jr p ↦ channelJacobian A Q f ξ α 0 m_p jr.2 p
theorem verbatimStackedJacobian_def (α : Fin 2 → Fin m → ℂ) (m_p : Fin P → ℝ) :
    verbatimStackedJacobian A Q f ξ α m_p =
      Matrix.of fun jr p ↦ channelJacobian A Q f ξ α 0 m_p jr.2 p := rfl
@[simp, grind =] theorem verbatimStackedJacobian_apply (α : Fin 2 → Fin m → ℂ) (m_p : Fin P → ℝ)
    (j : Fin 2) (r : Fin M) (p : Fin P) :
    verbatimStackedJacobian A Q f ξ α m_p (j, r) p = channelJacobian A Q f ξ α 0 m_p r p := rfl

section VerbatimAdjoint
variable (α : Fin K_t → Fin m → ℂ)

/-- Verbatim channel adjoint formula from `main.tex`
(`lines 355–360`), which uses the full `1 × K_t` row `(α_i^[1], …, α_i^[K_t])` and thus
produces a `P × (K_t * M)` matrix independent of `j`. -/
def verbatimChannelAdjoint (m_p : Fin P → ℝ) : Matrix (Fin P) (Fin K_t × Fin M) ℝ :=
  ((2 : ℝ) • ((∑ i : Fin m, Matrix.kroneckerMap (· * ·)
    (Matrix.of fun (_ : Fin 1) (k : Fin K_t) ↦ α k i)
    (ξ i • ((massDerivContract A m_p
        (rbaShiftedSol A.globalStiffness (A.globalMass m_p) f (ξ i)))ᵀ *
      (shiftedSystemMatrix A.globalStiffness (A.globalMass m_p) (ξ i))⁻¹ *
      (Q.map Complex.ofReal)ᵀ)))).map Complex.re).submatrix (fun p ↦ ((0 : Fin 1), p)) id
theorem verbatimChannelAdjoint_def (m_p : Fin P → ℝ) : verbatimChannelAdjoint A Q f ξ α m_p =
    ((2 : ℝ) • ((∑ i : Fin m, Matrix.kroneckerMap (· * ·)
      (Matrix.of fun (_ : Fin 1) (k : Fin K_t) ↦ α k i) (ξ i • ((massDerivContract A m_p
        (rbaShiftedSol A.globalStiffness (A.globalMass m_p) f (ξ i)))ᵀ *
        (shiftedSystemMatrix A.globalStiffness (A.globalMass m_p) (ξ i))⁻¹ *
        (Q.map Complex.ofReal)ᵀ)))).map Complex.re).submatrix (fun p ↦ ((0 : Fin 1), p)) id := rfl
@[simp, grind =] theorem verbatimChannelAdjoint_apply (m_p : Fin P → ℝ) (p : Fin P) (k : Fin K_t)
    (r : Fin M) : verbatimChannelAdjoint A Q f ξ α m_p p (k, r) =
      channelAdjointJacobian A Q f ξ α k m_p p r := by
  simp [verbatimChannelAdjoint_def, channelAdjointJacobian_apply, Matrix.sum_apply,
    Complex.re_sum, mul_assoc]

/-- The `P × M` block-sum over `k` of `verbatimChannelAdjoint`, giving a `j`-independent
`P × M` matrix from the verbatim expression (`lines 355–360`). -/
def verbatimChannelAdjointBlockSum (m_p : Fin P → ℝ) : Matrix (Fin P) (Fin M) ℝ :=
  Matrix.of fun p r ↦ ∑ k : Fin K_t, verbatimChannelAdjoint A Q f ξ α m_p p (k, r)
theorem verbatimChannelAdjointBlockSum_def (m_p : Fin P → ℝ) :
    verbatimChannelAdjointBlockSum A Q f ξ α m_p =
      Matrix.of fun p r ↦ ∑ k : Fin K_t, verbatimChannelAdjoint A Q f ξ α m_p p (k, r) := rfl
@[simp, grind =] theorem verbatimChannelAdjointBlockSum_apply (m_p : Fin P → ℝ) (p : Fin P)
    (r : Fin M) : verbatimChannelAdjointBlockSum A Q f ξ α m_p p r =
      ∑ k : Fin K_t, verbatimChannelAdjoint A Q f ξ α m_p p (k, r) := rfl
end VerbatimAdjoint

private lemma re_xi_inv_mass_inv_ne_zero {K M_mat : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) (hM : M_mat.PosDef) {f : Fin N → ℝ} (hf : f ≠ 0) :
    let z : ℂ := -1 + Complex.I; let A0 := shiftedSystemMatrix K M_mat z
    let v := A0⁻¹ *ᵥ (Complex.ofReal ∘ f); let w := z • (A0⁻¹ *ᵥ (M_mat.map Complex.ofReal *ᵥ v))
    (fun s ↦ (w s).re) ≠ 0 := by
  intro z A0 v w hzero
  have hA0 : IsUnit A0.det := isUnit_det_shiftedSystemMatrix hK hM (by simp [z])
  have hv_eq : A0 *ᵥ v = Complex.ofReal ∘ f := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA0, Matrix.one_mulVec]
  have hw_eq : A0 *ᵥ w = z • (M_mat.map Complex.ofReal *ᵥ v) := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA0, Matrix.one_mulVec]
  let a : Fin N → ℝ := fun s ↦ (v s).re; let b : Fin N → ℝ := fun s ↦ (v s).im
  let y : Fin N → ℝ := fun s ↦ (w s).im
  have hw_im : w = fun s ↦ Complex.I * (y s : ℂ) := by
    ext s; apply Complex.ext <;> [simpa using congrFun hzero s; simp [y]]
  have hA0_ri (u q : Fin N → ℝ) (r : Fin N) :
      ((A0 *ᵥ fun s ↦ (u s : ℂ) + Complex.I * (q s : ℂ)) r).re =
        ((K + M_mat) *ᵥ u + M_mat *ᵥ q) r ∧
      ((A0 *ᵥ fun s ↦ (u s : ℂ) + Complex.I * (q s : ℂ)) r).im =
        ((K + M_mat) *ᵥ q - M_mat *ᵥ u) r := by
    simp only [A0, Matrix.mulVec, dotProduct, shiftedSystemMatrix_apply, z, Complex.re_sum,
      Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
      Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Pi.add_apply, Pi.sub_apply, Matrix.add_apply]
    exact ⟨by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by ring,
      by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by ring⟩
  have hv_split : v = fun s ↦ (a s : ℂ) + Complex.I * (b s : ℂ) := by
    ext s; apply Complex.ext <;> simp [a, b]
  have hMa : M_mat *ᵥ a = (K + M_mat) *ᵥ b := by
    ext r; have hr := congrArg Complex.im (congrFun hv_eq r)
    rw [hv_split, (hA0_ri a b r).2] at hr; exact (sub_eq_zero.mp (by simpa using hr)).symm
  have hf_eq : (K + M_mat) *ᵥ a + M_mat *ᵥ b = f := by
    ext r; have hr := congrArg Complex.re (congrFun hv_eq r)
    rw [hv_split, (hA0_ri a b r).1] at hr; simpa using hr
  have hw_rhs_re (r : Fin N) : ((z • (M_mat.map Complex.ofReal *ᵥ v)) r).re =
      (-(M_mat *ᵥ a) - M_mat *ᵥ b) r := by
    rw [hv_split]; simp [z, Matrix.mulVec, dotProduct, Complex.re_sum]
  have hw_rhs_im (r : Fin N) : ((z • (M_mat.map Complex.ofReal *ᵥ v)) r).im =
      (M_mat *ᵥ a - M_mat *ᵥ b) r := by
    rw [hv_split]; simp only [z, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.map_apply, Complex.im_sum, Complex.re_sum, Complex.mul_im, Complex.mul_re,
      Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
      Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Pi.sub_apply, zero_add, add_zero, zero_mul, mul_zero, one_mul, neg_zero, sub_zero,
      neg_one_mul]; rw [add_comm, ← sub_eq_add_neg]
  have hw_re_eq : M_mat *ᵥ y = -(M_mat *ᵥ (a + b)) := by
    ext r; have hr := congrArg Complex.re (congrFun hw_eq r)
    rw [show ((A0 *ᵥ w) r).re = (M_mat *ᵥ y) r by simpa [hw_im] using (hA0_ri 0 y r).1,
      hw_rhs_re] at hr; simpa [Matrix.mulVec_add, sub_eq_add_neg, add_comm] using hr
  have hy_eq : y = -(a + b) := by
    simpa only [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (Ne.isUnit hM.det_pos.ne'), Matrix.one_mulVec] using
      congrArg (M_mat⁻¹ *ᵥ ·) hw_re_eq
  have hw_im_eq : (K + M_mat) *ᵥ y = M_mat *ᵥ a - M_mat *ᵥ b := by
    ext r; have hr := congrArg Complex.im (congrFun hw_eq r)
    rw [show ((A0 *ᵥ w) r).im = ((K + M_mat) *ᵥ y) r by simpa [hw_im] using (hA0_ri 0 y r).2,
      hw_rhs_im] at hr; exact hr
  have hrel : -((K + M_mat) *ᵥ a) = (2 : ℝ) • (K *ᵥ b) + M_mat *ᵥ b := by
    rw [hy_eq, Matrix.mulVec_neg, Matrix.mulVec_add, hMa] at hw_im_eq
    ext r; have hr := congrFun hw_im_eq r
    simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.add_mulVec] at hr ⊢; linarith
  have hdot : a ⬝ᵥ (M_mat *ᵥ a) + 2 * (b ⬝ᵥ (K *ᵥ b)) + b ⬝ᵥ (M_mat *ᵥ b) = 0 := by
    have hsym := Matrix.isHermitian_iff_isSymm.mp (hK.isHermitian.add hM.posSemidef.isHermitian)
    have hba : b ⬝ᵥ ((K + M_mat) *ᵥ a) = a ⬝ᵥ (M_mat *ᵥ a) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym.eq, hMa, dotProduct_comm]
    have hbd := congrArg (b ⬝ᵥ ·) hrel
    rw [dotProduct_neg, hba, dotProduct_add, dotProduct_smul, smul_eq_mul] at hbd; linarith
  have haM : 0 ≤ a ⬝ᵥ (M_mat *ᵥ a) := by simpa using hM.posSemidef.dotProduct_mulVec_nonneg a
  have hbK : 0 ≤ b ⬝ᵥ (K *ᵥ b) := by simpa using hK.dotProduct_mulVec_nonneg b
  have hbM : 0 ≤ b ⬝ᵥ (M_mat *ᵥ b) := by simpa using hM.posSemidef.dotProduct_mulVec_nonneg b
  have hzv (x : Fin N → ℝ) (hx : x ⬝ᵥ (M_mat *ᵥ x) ≤ 0) : x = 0 := by
    by_contra hne; have hp := hM.dotProduct_mulVec_pos hne; simp only [star_trivial] at hp; linarith
  have ha0 : a = 0 := hzv a (by linarith); have hb0 : b = 0 := hzv b (by linarith)
  apply hf; rw [← hf_eq, ha0, hb0, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]

/-- Concrete `1 × 9` observation matrix on `twoTetAssembly` witnessing both source discrepancies. -/
def twoTetErrataObs : Matrix (Fin 1) (Fin 9) ℝ :=
  let A := twoTetAssembly (fun _ ↦ 1) (fun _ ↦ zero_le_one); let z : ℂ := -1 + Complex.I
  let g := rbaShiftedSol A.globalStiffness (A.globalMass 0) (Pi.single 3 1) z
  let w := z • ((shiftedSystemMatrix A.globalStiffness (A.globalMass 0) z)⁻¹ *ᵥ
    ((A.globalMass 0).map Complex.ofReal *ᵥ g))
  Matrix.of fun _ s ↦ (w s).re
theorem twoTetErrataObs_def : twoTetErrataObs =
    let A := twoTetAssembly (fun _ ↦ 1) (fun _ ↦ zero_le_one); let z : ℂ := -1 + Complex.I
    let g := rbaShiftedSol A.globalStiffness (A.globalMass 0) (Pi.single 3 1) z
    let w := z • ((shiftedSystemMatrix A.globalStiffness (A.globalMass 0) z)⁻¹ *ᵥ
      ((A.globalMass 0).map Complex.ofReal *ᵥ g))
    Matrix.of fun _ s ↦ (w s).re := rfl

private lemma twoTetErrataObs_mulVec_pos :
    let A := twoTetAssembly (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    let f : Fin 9 → ℝ := Pi.single 3 1; let ξ : Fin 1 → ℂ := fun _ ↦ -1 + Complex.I
    let α : Fin 2 → Fin 1 → ℂ := ![fun _ ↦ 1, fun _ ↦ 2]; let δm : Fin 2 → ℝ := fun _ ↦ 1
    0 < (channelJacobian A twoTetErrataObs f ξ α 0 0 *ᵥ δm) 0 := by
  intro A f ξ α δm; let z : ℂ := -1 + Complex.I
  let g := rbaShiftedSol A.globalStiffness (A.globalMass 0) f z
  let w := z • ((shiftedSystemMatrix A.globalStiffness (A.globalMass 0) z)⁻¹ *ᵥ
    ((A.globalMass 0).map Complex.ofReal *ᵥ g))
  have hf_ne : f ≠ 0 := fun h0 ↦ by have h3 := congrFun h0 3; simp [f] at h3
  have hre_ne :=
    re_xi_inv_mass_inv_ne_zero A.posSemidef_globalStiffness (A.posDef_globalMass 0) hf_ne
  have hval : (channelJacobian A twoTetErrataObs f ξ α 0 0 *ᵥ δm) 0 =
      2 * ∑ s : Fin 9, (w s).re ^ 2 := by
    rw [channelJacobian_mulVec_apply, Fin.sum_univ_one]
    have hM0 : massDerivContract A 0 g *ᵥ (Complex.ofReal ∘ δm) =
        (A.globalMass 0).map Complex.ofReal *ᵥ g := by
      rw [massDerivContract_mulVec_ofReal, NedelecMeshAssembly.globalMass_def]
      congr 1; ext r s; simp [δm, Matrix.sum_apply]
    have hvec : ξ 0 * (twoTetErrataObs.map Complex.ofReal *ᵥ
        ((shiftedSystemMatrix A.globalStiffness (A.globalMass 0) (ξ 0))⁻¹ *ᵥ
          (massDerivContract A 0 g *ᵥ (Complex.ofReal ∘ δm)))) 0 =
        (twoTetErrataObs.map Complex.ofReal *ᵥ w) 0 := by
      rw [hM0]; change z * (twoTetErrataObs.map Complex.ofReal *ᵥ _) 0 = _
      rw [← smul_eq_mul, ← Pi.smul_apply, ← Matrix.mulVec_smul]
    change 2 * (α 0 0 * ξ 0 * (twoTetErrataObs.map Complex.ofReal *ᵥ
      ((shiftedSystemMatrix A.globalStiffness (A.globalMass 0) (ξ 0))⁻¹ *ᵥ
        (massDerivContract A 0 g *ᵥ (Complex.ofReal ∘ δm)))) 0).re = _
    rw [mul_assoc (α 0 0), hvec]
    simp only [α, Matrix.cons_val_zero, one_mul, Matrix.mulVec, dotProduct, Matrix.map_apply,
      twoTetErrataObs_def, Matrix.of_apply, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
    change ((w s).re * (w s : ℂ)).re = (w s).re ^ 2; rw [Complex.re_ofReal_mul, sq]
  rw [hval]; obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hre_ne
  exact mul_pos zero_lt_two
    (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨s₀, Finset.mem_univ s₀, sq_pos_iff.mpr hs₀⟩)

/-- **Erratum 1 counterexample (`lines 317, 334`)**: on `twoTetAssembly` (`K_t = 2, M = 1, P = 2,
m = 1, ξ 0 = -1 + I, α 0 0 = 1, α 1 0 = 2`), `verbatimStackedJacobian` disagrees with
`stackedJacobian` (and hence with `hasFDerivAt_rbaData` and the Kronecker RHS). -/
theorem erratum1_verbatimStackedJacobian_ne :
    let A := twoTetAssembly (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    let f : Fin 9 → ℝ := Pi.single 3 1; let ξ : Fin 1 → ℂ := fun _ ↦ -1 + Complex.I
    let α : Fin 2 → Fin 1 → ℂ := ![fun _ ↦ 1, fun _ ↦ 2]; let m_p : Fin 2 → ℝ := 0
    let δm : Fin 2 → ℝ := fun _ ↦ 1
    verbatimStackedJacobian A twoTetErrataObs f ξ α m_p ≠
        stackedJacobian A twoTetErrataObs f ξ α m_p ∧
      (verbatimStackedJacobian A twoTetErrataObs f ξ α m_p *ᵥ δm) (1, 0) ≠
        (stackedJacobian A twoTetErrataObs f ξ α m_p *ᵥ δm) (1, 0) ∧
      (stackedJacobian A twoTetErrataObs f ξ α m_p *ᵥ δm) (1, 0) = fderiv ℝ
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 (rbaData A twoTetErrataObs f ξ α x.ofLp))
        (WithLp.toLp 2 m_p) (WithLp.toLp 2 δm) (1, 0) := by
  intro A f ξ α m_p δm; have hpos := twoTetErrataObs_mulVec_pos
  have hJ1 : (stackedJacobian A twoTetErrataObs f ξ α m_p *ᵥ δm) (1, 0) =
      2 * (channelJacobian A twoTetErrataObs f ξ α 0 m_p *ᵥ δm) 0 := by
    have hcol (p : Fin 2) : channelJacobian A twoTetErrataObs f ξ α 1 m_p 0 p =
        2 * channelJacobian A twoTetErrataObs f ξ α 0 m_p 0 p := by
      simp [channelJacobian_apply, α, mul_assoc]
    simp only [Matrix.mulVec, dotProduct, stackedJacobian_apply, hcol, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hJ0 : (verbatimStackedJacobian A twoTetErrataObs f ξ α m_p *ᵥ δm) (1, 0) =
      (channelJacobian A twoTetErrataObs f ξ α 0 m_p *ᵥ δm) 0 := by simp [Matrix.mulVec, dotProduct]
  have hne_vec : (verbatimStackedJacobian A twoTetErrataObs f ξ α m_p *ᵥ δm) (1, 0) ≠
      (stackedJacobian A twoTetErrataObs f ξ α m_p *ᵥ δm) (1, 0) := by rw [hJ0, hJ1]; linarith
  have hne_mat : verbatimStackedJacobian A twoTetErrataObs f ξ α m_p ≠
      stackedJacobian A twoTetErrataObs f ξ α m_p := fun heq ↦ hne_vec (by rw [heq])
  have hξ : ∀ i : Fin 1, ¬ (0 ≤ (ξ i).re ∧ (ξ i).im = 0) := fun _ ⟨_, h⟩ ↦ by simp [ξ] at h
  have hfderiv : (stackedJacobian A twoTetErrataObs f ξ α m_p *ᵥ δm) (1, 0) = fderiv ℝ
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 (rbaData A twoTetErrataObs f ξ α x.ofLp))
      (WithLp.toLp 2 m_p) (WithLp.toLp 2 δm) (1, 0) := by
    rw [(hasFDerivAt_rbaData A twoTetErrataObs f hξ α (WithLp.toLp 2 m_p)).fderiv]
    simp [Matrix.toLpLin_apply]
  exact ⟨hne_mat, hne_vec, hfderiv⟩

/-- **Erratum 2 counterexample (`lines 355–360`)**: on `twoTetAssembly` (`K_t = 2, M = 1, P = 2,
m = 1, ξ 0 = -1 + I, α 0 0 = 1, α 1 0 = 2`), `verbatimChannelAdjoint` has column count
`2 ≠ 1` (mismatching `P × M` at line 360), and both its `j`-independent block-sum and its
`j`-independent full action violate the adjoint identity, while `channelAdjointJacobian` satisfies
it. -/
theorem erratum2_verbatimChannelAdjoint_dim_and_adjoint :
    let A := twoTetAssembly (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    let f : Fin 9 → ℝ := Pi.single 3 1; let ξ : Fin 1 → ℂ := fun _ ↦ -1 + Complex.I
    let α : Fin 2 → Fin 1 → ℂ := ![fun _ ↦ 1, fun _ ↦ 2]; let m_p : Fin 2 → ℝ := 0
    let δm : Fin 2 → ℝ := fun _ ↦ 1
    let δd : Fin 2 × Fin 1 → ℝ := fun jr ↦ if jr.1 = 0 then 1 else 0
    Fintype.card (Fin 2 × Fin 1) ≠ Fintype.card (Fin 1) ∧
      (stackedJacobian A twoTetErrataObs f ξ α m_p *ᵥ δm) ⬝ᵥ δd ≠ δm ⬝ᵥ (∑ _j : Fin 2,
        verbatimChannelAdjointBlockSum A twoTetErrataObs f ξ α m_p *ᵥ fun r ↦ δd (_j, r)) ∧
      (stackedJacobian A twoTetErrataObs f ξ α m_p *ᵥ δm) ⬝ᵥ δd ≠
        δm ⬝ᵥ (∑ _j : Fin 2, verbatimChannelAdjoint A twoTetErrataObs f ξ α m_p *ᵥ δd) ∧
      (stackedJacobian A twoTetErrataObs f ξ α m_p *ᵥ δm) ⬝ᵥ δd = δm ⬝ᵥ (∑ j : Fin 2,
        channelAdjointJacobian A twoTetErrataObs f ξ α j m_p *ᵥ fun r ↦ δd (j, r)) := by
  intro A f ξ α m_p δm δd; have hdim : Fintype.card (Fin 2 × Fin 1) ≠ Fintype.card (Fin 1) := by
    decide
  have hpos := twoTetErrataObs_mulVec_pos
  have hadj := adjoint_consistency_dotProduct A twoTetErrataObs f ξ α m_p δm δd
  rw [stackedAdjointJacobian_mulVec_eq_sum] at hadj
  have hLHS : (stackedJacobian A twoTetErrataObs f ξ α m_p *ᵥ δm) ⬝ᵥ δd =
      (channelJacobian A twoTetErrataObs f ξ α 0 m_p *ᵥ δm) 0 := by
    simp [dotProduct, Fintype.sum_prod_type, Matrix.mulVec, δd]
  have hJ1 : channelAdjointJacobian A twoTetErrataObs f ξ α 1 m_p =
      (2 : ℝ) • channelAdjointJacobian A twoTetErrataObs f ξ α 0 m_p := by
    ext p r; simp only [channelAdjointJacobian_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_one]
    have hα : α 1 0 = ((2 : ℝ) : ℂ) * α 0 0 := by simp [α]
    rw [hα, mul_assoc ((2 : ℝ) : ℂ), mul_assoc ((2 : ℝ) : ℂ), Complex.re_ofReal_mul]
  have hJ0_dot : δm ⬝ᵥ (channelAdjointJacobian A twoTetErrataObs f ξ α 0 m_p *ᵥ (fun _ ↦ 1)) =
      (channelJacobian A twoTetErrataObs f ξ α 0 m_p *ᵥ δm) 0 := by
    have h0 := hadj; simp only [Fin.sum_univ_two, Fin.isValue, δd, ↓reduceIte, one_ne_zero] at h0
    rw [show (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 from rfl, Matrix.mulVec_zero, add_zero] at h0
    rw [← hLHS, h0]
  have hblock : δm ⬝ᵥ (∑ _j : Fin 2,
      verbatimChannelAdjointBlockSum A twoTetErrataObs f ξ α m_p *ᵥ fun r ↦ δd (_j, r)) =
      3 * (channelJacobian A twoTetErrataObs f ξ α 0 m_p *ᵥ δm) 0 := by
    have hbs : verbatimChannelAdjointBlockSum A twoTetErrataObs f ξ α m_p =
        (3 : ℝ) • channelAdjointJacobian A twoTetErrataObs f ξ α 0 m_p := by
      ext p r; simp only [verbatimChannelAdjointBlockSum_apply, Fin.sum_univ_two, Fin.isValue,
        verbatimChannelAdjoint_apply]
      rw [hJ1, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]; ring
    simp only [Fin.sum_univ_two, Fin.isValue, δd, ↓reduceIte, one_ne_zero, hbs, Matrix.smul_mulVec]
    rw [show (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 from rfl, Matrix.mulVec_zero, smul_zero, add_zero,
      dotProduct_smul, smul_eq_mul, show (fun _ : Fin 1 ↦ (1 : ℝ)) = fun _ ↦ 1 from rfl, hJ0_dot]
  have hfull : δm ⬝ᵥ (∑ _j : Fin 2, verbatimChannelAdjoint A twoTetErrataObs f ξ α m_p *ᵥ δd) =
      2 * (channelJacobian A twoTetErrataObs f ξ α 0 m_p *ᵥ δm) 0 := by
    have hv : verbatimChannelAdjoint A twoTetErrataObs f ξ α m_p *ᵥ δd =
        channelAdjointJacobian A twoTetErrataObs f ξ α 0 m_p *ᵥ (fun _ ↦ 1) := by
      ext p; simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, δd]
    simp only [Fin.sum_univ_two, hv, dotProduct_add, hJ0_dot]; ring
  refine ⟨hdim, ?_, ?_, hadj⟩ <;> [rw [hLHS, hblock]; rw [hLHS, hfull]] <;> linarith

end ErrataCounterexamples

end TEMInversion
