module

/- Source paper attribution (adapted work):
   Authors: Ding Lu, Tom Werner, and Zhaojun Bai
   Title: Anderson Acceleration of SCF Iteration and Newton's Method for Solving Nonlinear
     Eigenvector Problems
   Source: arXiv:2611.22819 (v1), https://arxiv.org/abs/2611.22819
   Copyright © 2026 Ding Lu, Tom Werner, and Zhaojun Bai
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
   Legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer: Provided without warranties (CC BY 4.0 Section 5).
   Modifications: This Lean 4 file is an AI-generated formalization adapted from the source.
   Non-endorsement: Neither the authors nor the licensor endorse this formalization. -/

public import Papers.arxiv_2611_22819.Basic
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Overlap
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Polar
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Basis-Aligned Newton Acceleration for Unitarily Invariant NEPv

This module formalizes polar orthonormalization, the aligned basis correction characterization,
the basis-aligned and standard Newton operators, self-adjointness for gradient-type NEPv,
the Sylvester preconditioner splitting, and Assumption QSPD over `[RCLike 𝕜]` (`ℝ` or `ℂ`).

## Main declarations

* `Matrix.orth`, `Matrix.orth_mem_stiefelSet'`, `Matrix.orth_eq_self`, `Matrix.orth_mul_posDef`,
  `Matrix.contDiffOn_orth`, `Matrix.differentiableAt_orth`,
  `Matrix.posDef_conjTranspose_mul_iff_existsUnique_orth`: polar orthonormalization and the
  unique aligned basis correction characterization.
* `Matrix.nepvResidualMat`, `Matrix.newtonOp`, `Matrix.newtonLinearMap`, `Matrix.nepvNewtonRHS`,
  `Matrix.stdNewtonOp`, `Matrix.fderiv_mul_skew_eq_zero_of_isRightUnitaryInvariant`,
  `Matrix.stdNewtonOp_apply_skew_eq_zero`, `Matrix.not_injective_stdNewtonOp_complex`,
  `Matrix.not_injective_stdNewtonOp_real`, `Matrix.isSelfAdjoint_newtonOp_of_gradient`,
  `Matrix.sylvesterPrecondOp`, `Matrix.newtonOp_eq_sylvesterPrecondOp_add`,
  `Matrix.isSelfAdjoint_sylvesterPrecondOp`: basis-aligned and standard Newton operators,
  kernel of the standard Newton operator, self-adjointness in the gradient case, and the
  Sylvester preconditioner splitting.
* `Matrix.qspdOp`, `Matrix.IsQSPD`, `Matrix.IsQSPD.mul_unitary`, `Matrix.isQSPD_const`,
  `Matrix.exists_isQSPD_finTwo`: Assumption QSPD, its unitary equivariance, and concrete
  instantiations.

## Source correspondence

`local_acceleration_uiNEPv.tex` (`arXiv:2611.22819v1`):
* Section 3.1 (`\label{eq:polarorth}`, `\label{prop:aligned_correction}`, `\label{eq:nepvroot}`,
  `\label{eq:grassnt}`, `\label{eq:stnt}`, `\label{rmk:stdnt}`, `\label{rmk:symnt}`):
  polar orthonormalization, aligned basis correction, basis-aligned and standard Newton
  operators, singularity of standard Newton, and self-adjointness for gradient-type NEPv.
* Section 3.2 (`\label{ass:qspd}`, `\label{eq:fulleig}`, `\label{eq:rlinearq}`, `\label{eq:qspd}`):
  `Matrix.qspdOp`, `Matrix.IsQSPD`, `Matrix.IsQSPD.mul_unitary`, `Matrix.isQSPD_const`,
  `Matrix.exists_isQSPD_finTwo`.
* Section 3.3 (`\label{rmk:ntls}`, `\label{eq:split}`, `\label{eq:precondll}`):
  `Matrix.sylvesterPrecondOp`, `Matrix.newtonOp_eq_sylvesterPrecondOp_add`, and
  `Matrix.isSelfAdjoint_sylvesterPrecondOp`.

-/

@[expose] public section

noncomputable section

open scoped ComplexOrder ContDiff InnerProductSpace MatrixOrder Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2611_22819

open Matrix

/-! ### Polar Orthonormalization and Aligned Basis Correction -/

section PolarOrth

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Polar orthonormalization `A * (Aᴴ * A) ^ (-1 / 2)` (`eq:polarorth`). -/
def orth {n k : ℕ} (A : Matrix (Fin n) (Fin k) 𝕜) : Matrix (Fin n) (Fin k) 𝕜 :=
  A * (Aᴴ * A) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding of `Matrix.orth`. -/
theorem orth_def {n k : ℕ} (A : Matrix (Fin n) (Fin k) 𝕜) :
    orth A = A * (Aᴴ * A) ^ (-(1 / 2 : ℝ)) :=
  rfl

/-- Polar orthonormalization of a full-column-rank matrix lies in `stiefelSet 𝕜 n k`. -/
theorem orth_mem_stiefelSet' {n k : ℕ} {A : Matrix (Fin n) (Fin k) 𝕜}
    (hA : (Aᴴ * A).PosDef) : orth A ∈ stiefelSet 𝕜 n k :=
  orth_mem_stiefelSet hA

/-- Polar orthonormalization fixes every matrix in `stiefelSet 𝕜 n k`. -/
@[simp]
theorem orth_eq_self {n k : ℕ} {X : Matrix (Fin n) (Fin k) 𝕜}
    (hX : X ∈ stiefelSet 𝕜 n k) : orth X = X := by
  rw [orth_def, conjTranspose_mul_self_of_mem_stiefelSet hX, CFC.one_rpow, Matrix.mul_one]

private lemma mul_rpow_sq_neg_half_eq_one {k : ℕ} {P : Matrix (Fin k) (Fin k) 𝕜} (hP : P.PosDef) :
    P * (P * P) ^ (-(1 / 2 : ℝ)) = 1 := by
  have hP_pos : IsStrictlyPositive P := isStrictlyPositive_iff_posDef.2 hP
  have hsq : P * P = P ^ (2 : ℝ) := by
    calc P * P = P ^ (1 : ℝ) * P ^ (1 : ℝ) := by
          rw [CFC.rpow_one P hP.posSemidef.nonneg]
      _ = P ^ ((1 : ℝ) + 1) := (CFC.rpow_add hP_pos.isUnit).symm
      _ = P ^ (2 : ℝ) := by norm_num
  rw [hsq, CFC.rpow_rpow P 2 (-(1 / 2 : ℝ)) hP_pos]
  have hmul : (2 : ℝ) * -(1 / 2 : ℝ) = -1 := by ring
  rw [hmul]
  calc P * P ^ (-1 : ℝ) = P ^ (1 : ℝ) * P ^ (-1 : ℝ) := by
        rw [CFC.rpow_one P hP.posSemidef.nonneg]
    _ = P ^ ((1 : ℝ) + -1) := (CFC.rpow_add hP_pos.isUnit).symm
    _ = 1 := by simp [CFC.rpow_zero P hP.posSemidef.nonneg]

/-- Polar orthonormalization absorbs right multiplication by any positive definite matrix. -/
theorem orth_mul_posDef {n k : ℕ} {Y : Matrix (Fin n) (Fin k) 𝕜}
    {P : Matrix (Fin k) (Fin k) 𝕜} (hY : Y ∈ stiefelSet 𝕜 n k) (hP : P.PosDef) :
    orth (Y * P) = Y := by
  have hgram : (Y * P)ᴴ * (Y * P) = P * P := by
    calc (Y * P)ᴴ * (Y * P) = Pᴴ * (Yᴴ * Y) * P := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = P * P := by
          rw [conjTranspose_mul_self_of_mem_stiefelSet hY, Matrix.mul_one, hP.isHermitian.eq]
  rw [orth_def, hgram, Matrix.mul_assoc, mul_rpow_sq_neg_half_eq_one hP, Matrix.mul_one]

/-- Polar orthonormalization is equivariant under right multiplication by a unitary matrix. -/
theorem orth_mul_unitary {n k : ℕ} {A : Matrix (Fin n) (Fin k) 𝕜}
    (hA : (Aᴴ * A).PosDef) {Q : Matrix (Fin k) (Fin k) 𝕜}
    (hQ : Q ∈ unitaryGroup (Fin k) 𝕜) :
    orth (A * Q) = orth A * Q := by
  have hQmul : Q * Qᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
  have hgram : (A * Q)ᴴ * (A * Q) = Qᴴ * (Aᴴ * A) * Q := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  have hconj : (Qᴴ * (Aᴴ * A) * Q) ^ (-(1 / 2 : ℝ)) =
      Qᴴ * (Aᴴ * A) ^ (-(1 / 2 : ℝ)) * Q := by
    let e : Matrix (Fin k) (Fin k) 𝕜 →⋆ₐ[𝕜] Matrix (Fin k) (Fin k) 𝕜 :=
      (Unitary.conjStarAlgAut 𝕜 (Matrix (Fin k) (Fin k) 𝕜) (star ⟨Q, hQ⟩)).toStarAlgHom
    have he_apply (M : Matrix (Fin k) (Fin k) 𝕜) : e M = Qᴴ * M * Q := by
      simp [e, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Matrix.mul_assoc]
    have hc : Continuous e := by
      let L : Matrix (Fin k) (Fin k) 𝕜 →ₗ[ℝ] Matrix (Fin k) (Fin k) 𝕜 :=
        { toFun := e
          map_add' := map_add e
          map_smul' := fun r M ↦ by
            rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul e (r : 𝕜) M,
              ← RCLike.real_smul_eq_coe_smul (K := 𝕜)] }
      exact LinearMap.continuous_of_finiteDimensional L
    have hspec_pos : ∀ r ∈ spectrum ℝ (Aᴴ * A), 0 < r :=
      fun r hr ↦ (isStrictlyPositive_iff_posDef.2 hA).spectrum_pos hr
    have hcont_rpow : ContinuousOn (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ))) (spectrum ℝ (Aᴴ * A)) :=
      fun r hr ↦ (ContinuousAt.rpow continuousAt_id continuousAt_const
        (Or.inl (hspec_pos r hr).ne')).continuousWithinAt
    have hAA_herm : IsSelfAdjoint (Aᴴ * A) := hA.isHermitian
    have hQAA_herm : IsSelfAdjoint (Qᴴ * (Aᴴ * A) * Q) := by
      rw [← hgram]
      exact (isHermitian_conjTranspose_mul_self (A * Q))
    have hmap := (e.restrictScalars ℝ).map_cfc (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ))) (Aᴴ * A)
      (hf := hcont_rpow) (hφ := hc) (ha := hAA_herm)
    have hAA_nn : (0 : Matrix (Fin k) (Fin k) 𝕜) ≤ Aᴴ * A := hA.posSemidef.nonneg
    have hQAA_nn : (0 : Matrix (Fin k) (Fin k) 𝕜) ≤ Qᴴ * (Aᴴ * A) * Q := by
      have : Qᴴ * (Aᴴ * A) * Q = (A * Q)ᴴ * (A * Q) := hgram.symm
      rw [this]
      exact (posSemidef_conjTranspose_mul_self (A * Q)).nonneg
    rw [CFC.rpow_eq_cfc_real hAA_nn, CFC.rpow_eq_cfc_real hQAA_nn, ← he_apply,
      ← StarAlgHom.restrictScalars_apply ℝ e (Aᴴ * A), ← hmap,
      StarAlgHom.restrictScalars_apply, he_apply]
  rw [orth_def, hgram, hconj]
  calc (A * Q) * (Qᴴ * (Aᴴ * A) ^ (-(1 / 2 : ℝ)) * Q)
      = A * (Q * Qᴴ) * (Aᴴ * A) ^ (-(1 / 2 : ℝ)) * Q := by simp only [Matrix.mul_assoc]
    _ = orth A * Q := by rw [hQmul, Matrix.mul_one, orth_def]

private def conjTransposeCLM' (n k : ℕ) :
    Matrix (Fin n) (Fin k) 𝕜 →L[ℝ] Matrix (Fin k) (Fin n) 𝕜 :=
  let L : Matrix (Fin n) (Fin k) 𝕜 →ₗ[ℝ] Matrix (Fin k) (Fin n) 𝕜 :=
    { toFun := conjTranspose
      map_add' := conjTranspose_add
      map_smul' := fun r A ↦ by rw [RingHom.id_apply, conjTranspose_smul, star_trivial] }
  { L with cont := LinearMap.continuous_of_finiteDimensional L }

private def mulCLM' (l m r : ℕ) :
    Matrix (Fin l) (Fin m) 𝕜 →L[ℝ] Matrix (Fin m) (Fin r) 𝕜 →L[ℝ] Matrix (Fin l) (Fin r) 𝕜 :=
  let L : Matrix (Fin l) (Fin m) 𝕜 →ₗ[ℝ] Matrix (Fin m) (Fin r) 𝕜 →L[ℝ] Matrix (Fin l) (Fin r) 𝕜 :=
    { toFun := fun A ↦
        let LA : Matrix (Fin m) (Fin r) 𝕜 →ₗ[ℝ] Matrix (Fin l) (Fin r) 𝕜 :=
          { toFun := fun B ↦ A * B
            map_add' := fun B C ↦ Matrix.mul_add A B C
            map_smul' := fun c B ↦ by simp [Matrix.mul_smul] }
        { LA with cont := LinearMap.continuous_of_finiteDimensional LA }
      map_add' := fun A₁ A₂ ↦ by ext B i j; simp [Matrix.add_mul]
      map_smul' := fun c A ↦ by ext B i j; simp [Matrix.smul_mul] }
  { L with cont := LinearMap.continuous_of_finiteDimensional L }

/-- The set of full-column-rank matrices `{A | (Aᴴ * A).PosDef}` is open. -/
theorem isOpen_posDef_conjTranspose_mul {n k : ℕ} :
    IsOpen {A : Matrix (Fin n) (Fin k) 𝕜 | (Aᴴ * A).PosDef} := by
  let G : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin k) (Fin k) 𝕜 := fun A ↦ Aᴴ * A
  have hG_cont : Continuous G :=
    (mulCLM' (𝕜 := 𝕜) k n k).isBoundedBilinearMap.continuous.comp
      ((conjTransposeCLM' (𝕜 := 𝕜) n k).continuous.prodMk continuous_id)
  have hset : {A : Matrix (Fin n) (Fin k) 𝕜 | (Aᴴ * A).PosDef} =
      G ⁻¹' {P : Matrix (Fin k) (Fin k) 𝕜 | (symPart P).PosDef} := by
    ext A
    have hGherm : (Aᴴ * A).IsHermitian := by
      rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, G, IsHermitian.symPart_eq hGherm]
  rw [hset]
  exact isOpen_posDef_symPart.preimage hG_cont

/-- Polar orthonormalization `Matrix.orth` is `C^∞` on `{A | (Aᴴ * A).PosDef}` in the Frobenius
norm. -/
theorem contDiffOn_orth {n k : ℕ} :
    ContDiffOn ℝ ⊤ (orth : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin k) 𝕜)
      {A | (Aᴴ * A).PosDef} := by
  let G : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin k) (Fin k) 𝕜 := fun A ↦ Aᴴ * A
  have hG : ContDiff ℝ ⊤ G :=
    (mulCLM' (𝕜 := 𝕜) k n k).isBoundedBilinearMap.contDiff.comp
      ((conjTransposeCLM' (𝕜 := 𝕜) n k).contDiff.prodMk contDiff_id)
  have hrpow : ContDiffOn ℝ ⊤ (fun A : Matrix (Fin n) (Fin k) 𝕜 ↦
      (Aᴴ * A) ^ (-(1 / 2 : ℝ))) {A | (Aᴴ * A).PosDef} :=
    (contDiffOn_rpow_frobenius (-(1 / 2 : ℝ))).comp hG.contDiffOn fun _ hA ↦ hA
  exact (mulCLM' (𝕜 := 𝕜) n k k).isBoundedBilinearMap.contDiff.comp_contDiffOn
    (contDiffOn_id.prodMk hrpow)

/-- Polar orthonormalization `Matrix.orth` is `ℝ`-differentiable at every `A` with
`(Aᴴ * A).PosDef`. -/
theorem differentiableAt_orth {n k : ℕ} {A : Matrix (Fin n) (Fin k) 𝕜}
    (hA : (Aᴴ * A).PosDef) :
    DifferentiableAt ℝ (orth : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin k) 𝕜) A :=
  (contDiffOn_orth.contDiffAt (isOpen_posDef_conjTranspose_mul.mem_nhds hA)).differentiableAt
    (by simp)

/-- **Aligned basis correction characterization** (`prop:aligned_correction`): for `X, Y ∈
stiefelSet 𝕜 n k`, `Xᴴ * Y` is positive definite if and only if there exists a unique correction
`E` satisfying `Xᴴ * E = 0` and `Y = orth (X + E)`. -/
theorem posDef_conjTranspose_mul_iff_existsUnique_orth {n k : ℕ}
    {X Y : Matrix (Fin n) (Fin k) 𝕜} (hX : X ∈ stiefelSet 𝕜 n k) (hY : Y ∈ stiefelSet 𝕜 n k) :
    (Xᴴ * Y).PosDef ↔
      ∃! E : Matrix (Fin n) (Fin k) 𝕜, Xᴴ * E = 0 ∧ Y = orth (X + E) := by
  have hgram_of_orth : ∀ E : Matrix (Fin n) (Fin k) 𝕜, Xᴴ * E = 0 →
      (X + E)ᴴ * (X + E) = 1 + Eᴴ * E ∧ (1 + Eᴴ * E).PosDef := by
    intro E hXE
    have hEX : Eᴴ * X = 0 := by
      have := congrArg conjTranspose hXE
      simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] using this
    have hgram : (X + E)ᴴ * (X + E) = 1 + Eᴴ * E := by
      rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        conjTranspose_mul_self_of_mem_stiefelSet hX, hXE, hEX, add_zero, zero_add]
    have hpos : (1 + Eᴴ * E).PosDef :=
      PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self E)
    exact ⟨hgram, hpos⟩
  have hXY_of_orth : ∀ E : Matrix (Fin n) (Fin k) 𝕜, Xᴴ * E = 0 → Y = orth (X + E) →
      Xᴴ * Y = (1 + Eᴴ * E) ^ (-(1 / 2 : ℝ)) := by
    intro E hXE hYE
    obtain ⟨hgram, _⟩ := hgram_of_orth E hXE
    calc Xᴴ * Y = Xᴴ * ((X + E) * ((X + E)ᴴ * (X + E)) ^ (-(1 / 2 : ℝ))) := by
          rw [hYE, orth_def]
      _ = (Xᴴ * X + Xᴴ * E) * (1 + Eᴴ * E) ^ (-(1 / 2 : ℝ)) := by
          rw [← Matrix.mul_assoc, Matrix.mul_add, hgram]
      _ = (1 + Eᴴ * E) ^ (-(1 / 2 : ℝ)) := by
          rw [conjTranspose_mul_self_of_mem_stiefelSet hX, hXE, add_zero, Matrix.one_mul]
  constructor
  · intro hC
    set C : Matrix (Fin k) (Fin k) 𝕜 := Xᴴ * Y
    let E : Matrix (Fin n) (Fin k) 𝕜 := Y * C⁻¹ - X
    have hCu : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit
    have hXE : Xᴴ * E = 0 := by
      dsimp [E]
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, mul_nonsing_inv C hCu,
        conjTranspose_mul_self_of_mem_stiefelSet hX, sub_self]
    have hXE_add : X + E = Y * C⁻¹ := by
      dsimp [E]
      abel
    have hY_orth : Y = orth (X + E) := by
      rw [hXE_add, orth_mul_posDef hY hC.inv]
    refine ⟨E, ⟨hXE, hY_orth⟩, ?_⟩
    rintro E' ⟨hXE', hY_orth'⟩
    have hC_eq : C = (1 + E'ᴴ * E') ^ (-(1 / 2 : ℝ)) := hXY_of_orth E' hXE' hY_orth'
    obtain ⟨hgram', _⟩ := hgram_of_orth E' hXE'
    have hY_eq : Y = (X + E') * C := by
      calc Y = orth (X + E') := hY_orth'
        _ = (X + E') * (1 + E'ᴴ * E') ^ (-(1 / 2 : ℝ)) := by rw [orth_def, hgram']
        _ = (X + E') * C := by rw [← hC_eq]
    have hmul : Y * C⁻¹ = X + E' := by
      calc Y * C⁻¹ = ((X + E') * C) * C⁻¹ := by rw [hY_eq]
        _ = (X + E') * (C * C⁻¹) := Matrix.mul_assoc _ _ _
        _ = X + E' := by rw [mul_nonsing_inv C hCu, Matrix.mul_one]
    dsimp [E]
    rw [hmul]
    abel
  · rintro ⟨E, ⟨hXE, hY_orth⟩, _⟩
    obtain ⟨_, hpos⟩ := hgram_of_orth E hXE
    rw [hXY_of_orth E hXE hY_orth]
    have hstrict : IsStrictlyPositive (1 + Eᴴ * E) := isStrictlyPositive_iff_posDef.2 hpos
    have hnn : (0 : Matrix (Fin k) (Fin k) 𝕜) ≤ (1 + Eᴴ * E) ^ (-(1 / 2 : ℝ)) :=
      CFC.rpow_nonneg
    have hmul_one : (1 + Eᴴ * E) ^ (-(1 / 2 : ℝ)) * (1 + Eᴴ * E) ^ (1 / 2 : ℝ) = 1 := by
      rw [← CFC.rpow_add hstrict.isUnit, neg_add_cancel,
        CFC.rpow_zero (1 + Eᴴ * E) hpos.posSemidef.nonneg]
    exact isStrictlyPositive_iff_posDef.1 ⟨hnn, IsUnit.of_mul_eq_one _ hmul_one⟩

end PolarOrth

/-! ### Basis-Aligned and Standard Newton Operators -/

section NewtonOperators

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The NEPv residual matrix `H X * X - X * Λ` (`eq:nepvroot`). -/
def nepvResidualMat {n k : ℕ} (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (X : Matrix (Fin n) (Fin k) 𝕜) (Λ : Matrix (Fin k) (Fin k) 𝕜) :
    Matrix (Fin n) (Fin k) 𝕜 :=
  H X * X - X * Λ

/-- Definitional unfolding of `Matrix.nepvResidualMat`. -/
theorem nepvResidualMat_def {n k : ℕ}
    (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (X : Matrix (Fin n) (Fin k) 𝕜) (Λ : Matrix (Fin k) (Fin k) 𝕜) :
    nepvResidualMat H X Λ = H X * X - X * Λ :=
  rfl

/-- The basis-aligned Newton correction operator `L(X, Λ)[dX, dL]` (`eq:grassnt:operator`). -/
def newtonOp {n k : ℕ} (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (X : Matrix (Fin n) (Fin k) 𝕜) (Λ : Matrix (Fin k) (Fin k) 𝕜)
    (p : Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin k) (Fin k) 𝕜) :
    Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin k) (Fin k) 𝕜 :=
  (fderiv ℝ H X p.1 * X + H X * p.1 - p.1 * Λ - X * p.2, -(Xᴴ * p.1))

/-- Definitional unfolding of `Matrix.newtonOp`. -/
theorem newtonOp_def {n k : ℕ} (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (X : Matrix (Fin n) (Fin k) 𝕜) (Λ : Matrix (Fin k) (Fin k) 𝕜)
    (dX : Matrix (Fin n) (Fin k) 𝕜) (dL : Matrix (Fin k) (Fin k) 𝕜) :
    newtonOp H X Λ (dX, dL) =
      (fderiv ℝ H X dX * X + H X * dX - dX * Λ - X * dL, -(Xᴴ * dX)) :=
  rfl

/-- The basis-aligned Newton correction operator `Matrix.newtonOp` as an `ℝ`-linear map. -/
def newtonLinearMap {n k : ℕ} (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (X : Matrix (Fin n) (Fin k) 𝕜) (Λ : Matrix (Fin k) (Fin k) 𝕜) :
    (Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin k) (Fin k) 𝕜) →ₗ[ℝ]
      (Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin k) (Fin k) 𝕜) where
  toFun := newtonOp H X Λ
  map_add' p q := by
    ext i j <;> simp [newtonOp, map_add, Matrix.add_mul, Matrix.mul_add] <;> ring
  map_smul' := by
    rintro r ⟨dX, dL⟩
    ext1 <;> simp [newtonOp, map_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add]

/-- Evaluation of `Matrix.newtonLinearMap`. -/
@[simp]
theorem newtonLinearMap_apply {n k : ℕ}
    (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (X : Matrix (Fin n) (Fin k) 𝕜) (Λ : Matrix (Fin k) (Fin k) 𝕜)
    (p : Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin k) (Fin k) 𝕜) :
    newtonLinearMap H X Λ p = newtonOp H X Λ p :=
  rfl

/-- The right-hand side `-R(X, Λ)` of the basis-aligned Newton system (`eq:grassnt:system`). -/
def nepvNewtonRHS {n k : ℕ} (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (X : Matrix (Fin n) (Fin k) 𝕜) (Λ : Matrix (Fin k) (Fin k) 𝕜) :
    Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin k) (Fin k) 𝕜 :=
  (-nepvResidualMat H X Λ, 0)

/-- Definitional unfolding of `Matrix.nepvNewtonRHS`. -/
theorem nepvNewtonRHS_def {n k : ℕ}
    (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (X : Matrix (Fin n) (Fin k) 𝕜) (Λ : Matrix (Fin k) (Fin k) 𝕜) :
    nepvNewtonRHS H X Λ = (-nepvResidualMat H X Λ, 0) :=
  rfl

/-- The standard Newton operator `L̂(X, Λ)[dX, dL]` (`eq:stnt:operator`). -/
def stdNewtonOp {n k : ℕ} (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (X : Matrix (Fin n) (Fin k) 𝕜) (Λ : Matrix (Fin k) (Fin k) 𝕜)
    (p : Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin k) (Fin k) 𝕜) :
    Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin k) (Fin k) 𝕜 :=
  (fderiv ℝ H X p.1 * X + H X * p.1 - p.1 * Λ - X * p.2, -(Xᴴ * p.1 + p.1ᴴ * X))

/-- Definitional unfolding of `Matrix.stdNewtonOp`. -/
theorem stdNewtonOp_def {n k : ℕ} (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (X : Matrix (Fin n) (Fin k) 𝕜) (Λ : Matrix (Fin k) (Fin k) 𝕜)
    (dX : Matrix (Fin n) (Fin k) 𝕜) (dL : Matrix (Fin k) (Fin k) 𝕜) :
    stdNewtonOp H X Λ (dX, dL) =
      (fderiv ℝ H X dX * X + H X * dX - dX * Λ - X * dL, -(Xᴴ * dX + dXᴴ * X)) :=
  rfl

private lemma exp_skew_hasDerivAt_and_unitary {k : ℕ} (K : Matrix (Fin k) (Fin k) 𝕜)
    (hK : Kᴴ = -K) :
    ∃ γ : ℝ → Matrix (Fin k) (Fin k) 𝕜,
      (∀ t, γ t ∈ unitaryGroup (Fin k) 𝕜) ∧
      γ 0 = 1 ∧
      HasDerivAt γ K 0 := by
  let : NormedAlgebra ℚ (Matrix (Fin k) (Fin k) 𝕜) := TauCeti.normedAlgebraRatOfReal
  let γ : ℝ → Matrix (Fin k) (Fin k) 𝕜 := fun t ↦ NormedSpace.exp (t • K)
  refine ⟨γ, ?_, ?_, ?_⟩
  · intro t
    have hK_skew : (t • K : Matrix (Fin k) (Fin k) 𝕜) ∈ skewAdjoint (Matrix (Fin k) (Fin k) 𝕜) := by
      rw [skewAdjoint.mem_iff]
      change (t • K)ᴴ = -(t • K)
      rw [conjTranspose_smul, star_trivial, hK, smul_neg]
    have hmem : γ t ∈ unitary (Matrix (Fin k) (Fin k) 𝕜) :=
      NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hK_skew
    simpa [γ, Unitary.mem_iff, star_eq_conjTranspose, mem_unitaryGroup_iff'] using hmem
  · simp [γ]
  · have hderiv_norm := hasDerivAt_exp_smul_const K (0 : ℝ)
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at hderiv_norm
    have hcomp : ∀ i j : Fin k, HasDerivAt (fun t ↦ γ t i j) (K i j) 0 := fun i j ↦ by
      let LM : Matrix (Fin k) (Fin k) 𝕜 →ₗ[ℝ] 𝕜 :=
        { toFun := fun M ↦ M i j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let L : Matrix (Fin k) (Fin k) 𝕜 →L[ℝ] 𝕜 :=
        LM.mkContinuous 1 fun M ↦
          (Matrix.norm_apply_le_frobenius_norm M i j).trans_eq (one_mul _).symm
      exact L.hasFDerivAt.comp_hasDerivAt 0 hderiv_norm
    change HasDerivAt (fun t (i : Fin k) (j : Fin k) ↦ γ t i j) (fun i j ↦ K i j) 0
    rw [hasDerivAt_pi]
    intro i
    rw [hasDerivAt_pi]
    exact fun j ↦ hcomp i j

/-- For a right unitarily invariant `H` that is `ℝ`-differentiable at `X`, the directional
derivative along `X * K` vanishes whenever `Kᴴ = -K` (`rmk:stdnt`). -/
theorem fderiv_mul_skew_eq_zero_of_isRightUnitaryInvariant {n k : ℕ}
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    (hInv : IsRightUnitaryInvariant H) {X : Matrix (Fin n) (Fin k) 𝕜}
    (hH : DifferentiableAt ℝ H X) {K : Matrix (Fin k) (Fin k) 𝕜} (hK : Kᴴ = -K) :
    fderiv ℝ H X (X * K) = 0 := by
  obtain ⟨γ, hγ_mem, hγ0, hγ_deriv⟩ := exp_skew_hasDerivAt_and_unitary K hK
  let φ : ℝ → Matrix (Fin n) (Fin k) 𝕜 := fun t ↦ X * γ t
  have hφ_deriv : HasDerivAt φ (X * K) 0 :=
    (mulCLM' (𝕜 := 𝕜) n k k X).hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
  have hφ0 : φ 0 = X := by simp [φ, hγ0]
  have hcomp : HasDerivAt (fun t ↦ H (φ t)) (fderiv ℝ H X (X * K)) 0 := by
    have hH' : HasFDerivAt H (fderiv ℝ H X) (φ 0) := by simpa [hφ0] using hH.hasFDerivAt
    exact hH'.comp_hasDerivAt 0 hφ_deriv
  have hconst : (fun t ↦ H (φ t)) = fun _ ↦ H X := by
    ext1 t
    exact hInv X (γ t) (hγ_mem t)
  rw [hconst] at hcomp
  exact hcomp.unique (hasDerivAt_const 0 (H X))

/-- Every skew-Hermitian matrix `K` yields a kernel vector `(X * K, Λ * K - K * Λ)` of the
standard Newton operator `Matrix.stdNewtonOp H X Λ` at an NEPv solution `(X, Λ)` (`rmk:stdnt`). -/
theorem stdNewtonOp_apply_skew_eq_zero {n k : ℕ}
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    (hInv : IsRightUnitaryInvariant H) {X : Matrix (Fin n) (Fin k) 𝕜}
    {Λ : Matrix (Fin k) (Fin k) 𝕜} (hH : DifferentiableAt ℝ H X)
    (hsol : IsNEPvSol H X Λ) {K : Matrix (Fin k) (Fin k) 𝕜} (hK : Kᴴ = -K) :
    stdNewtonOp H X Λ (X * K, Λ * K - K * Λ) = 0 := by
  rw [isNEPvSol_def] at hsol
  rw [stdNewtonOp_def, fderiv_mul_skew_eq_zero_of_isRightUnitaryInvariant hInv hH hK,
    Matrix.zero_mul, zero_add]
  ext1
  · calc H X * (X * K) - (X * K) * Λ - X * (Λ * K - K * Λ)
        = (H X * X) * K - X * (K * Λ) - X * (Λ * K - K * Λ) := by
          simp only [Matrix.mul_assoc]
      _ = (X * Λ) * K - X * (K * Λ) - X * (Λ * K - K * Λ) := by rw [hsol.2]
      _ = 0 := by
          simp only [Matrix.mul_assoc, Matrix.mul_sub, sub_sub]
          abel
  · change -(Xᴴ * (X * K) + (X * K)ᴴ * X) = 0
    have hsum : Xᴴ * (X * K) + (X * K)ᴴ * X = 0 := calc
      Xᴴ * (X * K) + (X * K)ᴴ * X
          = (Xᴴ * X) * K + (-K) * (Xᴴ * X) := by
            rw [conjTranspose_mul, hK, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc K Xᴴ X,
              Matrix.mul_assoc Xᴴ X K, Matrix.neg_mul K (Xᴴ * X)]
      _ = 1 * K + (-K) * 1 := by rw [conjTranspose_mul_self_of_mem_stiefelSet hsol.1]
      _ = 0 := by simp
    rw [hsum, neg_zero]

/-- If `Kᴴ = -K` with `K ≠ 0`, then `stdNewtonOp H X Λ` is not injective at an NEPv solution
`(X, Λ)` (`rmk:stdnt`). -/
theorem not_injective_stdNewtonOp_of_skew {n k : ℕ}
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    (hInv : IsRightUnitaryInvariant H) {X : Matrix (Fin n) (Fin k) 𝕜}
    {Λ : Matrix (Fin k) (Fin k) 𝕜} (hH : DifferentiableAt ℝ H X)
    (hsol : IsNEPvSol H X Λ) {K : Matrix (Fin k) (Fin k) 𝕜} (hK : Kᴴ = -K) (hK0 : K ≠ 0) :
    ¬ Function.Injective (stdNewtonOp H X Λ) := by
  intro hinj
  have hzero := stdNewtonOp_apply_skew_eq_zero hInv hH hsol hK
  have h00 : stdNewtonOp H X Λ (0, 0) = 0 := by
    simp [stdNewtonOp_def]
  have heq := hinj (hzero.trans h00.symm)
  have hXK : X * K = 0 := congrArg Prod.fst heq
  have hXst : X ∈ stiefelSet 𝕜 n k := (isNEPvSol_def H X Λ).mp hsol |>.1
  have hK_eq : K = 0 := calc
    K = 1 * K := (Matrix.one_mul K).symm
    _ = (Xᴴ * X) * K := by rw [conjTranspose_mul_self_of_mem_stiefelSet hXst]
    _ = Xᴴ * (X * K) := Matrix.mul_assoc Xᴴ X K
    _ = 0 := by rw [hXK, Matrix.mul_zero]
  exact hK0 hK_eq

/-- Over `ℂ` with `0 < k`, the standard Newton operator `Matrix.stdNewtonOp H X Λ` is never
injective at an NEPv solution (`rmk:stdnt`). -/
theorem not_injective_stdNewtonOp_complex {n k : ℕ} (hk₀ : 0 < k)
    {H : Matrix (Fin n) (Fin k) ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hInv : IsRightUnitaryInvariant H) {X : Matrix (Fin n) (Fin k) ℂ}
    {Λ : Matrix (Fin k) (Fin k) ℂ} (hH : DifferentiableAt ℝ H X)
    (hsol : IsNEPvSol H X Λ) :
    ¬ Function.Injective (stdNewtonOp H X Λ) := by
  let K : Matrix (Fin k) (Fin k) ℂ := Complex.I • 1
  have hK : Kᴴ = -K := by
    simp [K, conjTranspose_smul, neg_smul]
  have hK0 : K ≠ 0 := by
    intro h
    have := congrArg (fun M : Matrix (Fin k) (Fin k) ℂ ↦ M ⟨0, hk₀⟩ ⟨0, hk₀⟩) h
    simp [K] at this
  exact not_injective_stdNewtonOp_of_skew hInv hH hsol hK hK0

/-- Over `ℝ` with `1 < k`, the standard Newton operator `Matrix.stdNewtonOp H X Λ` is never
injective at an NEPv solution (`rmk:stdnt`). -/
theorem not_injective_stdNewtonOp_real {n k : ℕ} (hk₁ : 1 < k)
    {H : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hInv : IsRightUnitaryInvariant H) {X : Matrix (Fin n) (Fin k) ℝ}
    {Λ : Matrix (Fin k) (Fin k) ℝ} (hH : DifferentiableAt ℝ H X)
    (hsol : IsNEPvSol H X Λ) :
    ¬ Function.Injective (stdNewtonOp H X Λ) := by
  have hk₀ : 0 < k := by omega
  let i0 : Fin k := ⟨0, hk₀⟩
  let i1 : Fin k := ⟨1, hk₁⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h
    exact Nat.zero_ne_one hval
  let K : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a b ↦
    if a = i0 ∧ b = i1 then 1 else if a = i1 ∧ b = i0 then -1 else 0
  have hK : Kᴴ = -K := by
    ext a b
    simp only [conjTranspose_apply, star_trivial, Matrix.neg_apply, K, Matrix.of_apply]
    by_cases ha0 : a = i0 <;> by_cases ha1 : a = i1 <;>
      by_cases hb0 : b = i0 <;> by_cases hb1 : b = i1 <;>
      simp [ha0, ha1, hb0, hb1, h01, h01.symm]
  have hK0 : K ≠ 0 := by
    intro h
    have := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M i0 i1) h
    simp [K] at this
  exact not_injective_stdNewtonOp_of_skew hInv hH hsol hK hK0

/-- Over `ℂ` with `0 < k`, `Matrix.stdNewtonOp H X Λ` is not bijective at an NEPv solution
(`rmk:stdnt`). -/
theorem not_bijective_stdNewtonOp_complex {n k : ℕ} (hk₀ : 0 < k)
    {H : Matrix (Fin n) (Fin k) ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hInv : IsRightUnitaryInvariant H) {X : Matrix (Fin n) (Fin k) ℂ}
    {Λ : Matrix (Fin k) (Fin k) ℂ} (hH : DifferentiableAt ℝ H X)
    (hsol : IsNEPvSol H X Λ) :
    ¬ Function.Bijective (stdNewtonOp H X Λ) :=
  fun h ↦ not_injective_stdNewtonOp_complex hk₀ hInv hH hsol h.1

/-- Over `ℝ` with `1 < k`, `Matrix.stdNewtonOp H X Λ` is not bijective at an NEPv solution
(`rmk:stdnt`). -/
theorem not_bijective_stdNewtonOp_real {n k : ℕ} (hk₁ : 1 < k)
    {H : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hInv : IsRightUnitaryInvariant H) {X : Matrix (Fin n) (Fin k) ℝ}
    {Λ : Matrix (Fin k) (Fin k) ℝ} (hH : DifferentiableAt ℝ H X)
    (hsol : IsNEPvSol H X Λ) :
    ¬ Function.Bijective (stdNewtonOp H X Λ) :=
  fun h ↦ not_injective_stdNewtonOp_real hk₁ hInv hH hsol h.1

/-- For `1 < k` over any `[RCLike 𝕜]`, `Matrix.stdNewtonOp H X Λ` is not bijective at an NEPv
solution (`rmk:stdnt`). -/
theorem not_bijective_stdNewtonOp {n k : ℕ} (hk₁ : 1 < k)
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    (hInv : IsRightUnitaryInvariant H) {X : Matrix (Fin n) (Fin k) 𝕜}
    {Λ : Matrix (Fin k) (Fin k) 𝕜} (hH : DifferentiableAt ℝ H X)
    (hsol : IsNEPvSol H X Λ) :
    ¬ Function.Bijective (stdNewtonOp H X Λ) := by
  have hk₀ : 0 < k := by omega
  let i0 : Fin k := ⟨0, hk₀⟩
  let i1 : Fin k := ⟨1, hk₁⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h
    exact Nat.zero_ne_one hval
  let K : Matrix (Fin k) (Fin k) 𝕜 := Matrix.of fun a b ↦
    if a = i0 ∧ b = i1 then 1 else if a = i1 ∧ b = i0 then -1 else 0
  have hK : Kᴴ = -K := by
    ext a b
    simp only [conjTranspose_apply, Matrix.neg_apply, K, Matrix.of_apply]
    by_cases ha0 : a = i0 <;> by_cases ha1 : a = i1 <;>
      by_cases hb0 : b = i0 <;> by_cases hb1 : b = i1 <;>
      simp [ha0, ha1, hb0, hb1, h01, h01.symm]
  have hK0 : K ≠ 0 := by
    intro h
    have := congrArg (fun M : Matrix (Fin k) (Fin k) 𝕜 ↦ M i0 i1) h
    simp [K] at this
  exact fun h ↦ not_injective_stdNewtonOp_of_skew hInv hH hsol hK hK0 h.1

private lemma re_frobenius_inner_symm {a b : ℕ} (A B : Matrix (Fin a) (Fin b) 𝕜) :
    RCLike.re ⟪A, B⟫_𝕜 = RCLike.re ⟪B, A⟫_𝕜 := by
  rw [← inner_conj_symm, RCLike.conj_re]

private lemma re_frobenius_inner_mul_right_herm {a b : ℕ} (A B : Matrix (Fin a) (Fin b) 𝕜)
    {Λ : Matrix (Fin b) (Fin b) 𝕜} (hΛ : Λ.IsHermitian) :
    RCLike.re ⟪A * Λ, B⟫_𝕜 = RCLike.re ⟪A, B * Λ⟫_𝕜 := by
  have htr : (A * Λ)ᴴ * B = Λ * (Aᴴ * B) := by
    rw [conjTranspose_mul, hΛ.eq, Matrix.mul_assoc]
  have hEq : (⟪A * Λ, B⟫_𝕜 : 𝕜) = ⟪A, B * Λ⟫_𝕜 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
      htr, trace_mul_comm, Matrix.mul_assoc]
  exact congrArg RCLike.re hEq

private lemma re_frobenius_inner_mul_left_herm {a b : ℕ} (A B : Matrix (Fin a) (Fin b) 𝕜)
    {H₀ : Matrix (Fin a) (Fin a) 𝕜} (hH₀ : H₀.IsHermitian) :
    RCLike.re ⟪H₀ * A, B⟫_𝕜 = RCLike.re ⟪A, H₀ * B⟫_𝕜 := by
  have hEq : (⟪H₀ * A, B⟫_𝕜 : 𝕜) = ⟪A, H₀ * B⟫_𝕜 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_mul, hH₀.eq, Matrix.mul_assoc]
  exact congrArg RCLike.re hEq

private lemma re_frobenius_inner_mul_left_adj {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) 𝕜) (D : Matrix (Fin k) (Fin k) 𝕜)
    (E : Matrix (Fin n) (Fin k) 𝕜) :
    RCLike.re ⟪X * D, E⟫_𝕜 = RCLike.re ⟪D, Xᴴ * E⟫_𝕜 := by
  have hEq : (⟪X * D, E⟫_𝕜 : 𝕜) = ⟪D, Xᴴ * E⟫_𝕜 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_mul, Matrix.mul_assoc]
  exact congrArg RCLike.re hEq

private lemma re_frobenius_inner_conjTranspose_mul_left {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) 𝕜) (E : Matrix (Fin n) (Fin k) 𝕜)
    (D : Matrix (Fin k) (Fin k) 𝕜) :
    RCLike.re ⟪Xᴴ * E, D⟫_𝕜 = RCLike.re ⟪E, X * D⟫_𝕜 := by
  have hEq : (⟪Xᴴ * E, D⟫_𝕜 : 𝕜) = ⟪E, X * D⟫_𝕜 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  exact congrArg RCLike.re hEq

/-- **Self-adjointness of `newtonOp` for gradient-type NEPv** (`rmk:symnt`): if `f` is `C^2` at
`X`, `H` is `ℝ`-differentiable at `X`, `Λ` is Hermitian, and `H(Y) * Y = ∇f(Y)` near `X` with
respect to the real Frobenius inner product, then `newtonOp H X Λ` is self-adjoint with respect to
the product real Frobenius inner product. -/
theorem isSelfAdjoint_newtonOp_of_gradient {n k : ℕ}
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    {f : Matrix (Fin n) (Fin k) 𝕜 → ℝ} {X : Matrix (Fin n) (Fin k) 𝕜}
    {Λ : Matrix (Fin k) (Fin k) 𝕜} (hf : ContDiffAt ℝ 2 f X) (hH : DifferentiableAt ℝ H X)
    (hΛ : Λ.IsHermitian)
    (hgrad : ∀ᶠ Y in 𝓝 X, ∀ E, RCLike.re ⟪H Y * Y, E⟫_𝕜 = fderiv ℝ f Y E)
    (E₁ E₂ : Matrix (Fin n) (Fin k) 𝕜) (D₁ D₂ : Matrix (Fin k) (Fin k) 𝕜) :
    RCLike.re ⟪(newtonOp H X Λ (E₁, D₁)).1, E₂⟫_𝕜 +
        RCLike.re ⟪(newtonOp H X Λ (E₁, D₁)).2, D₂⟫_𝕜 =
      RCLike.re ⟪E₁, (newtonOp H X Λ (E₂, D₂)).1⟫_𝕜 +
        RCLike.re ⟪D₁, (newtonOp H X Λ (E₂, D₂)).2⟫_𝕜 := by
  let pair : Matrix (Fin n) (Fin k) 𝕜 →L[ℝ] Matrix (Fin n) (Fin k) 𝕜 →L[ℝ] ℝ :=
    let L : Matrix (Fin n) (Fin k) 𝕜 →ₗ[ℝ] Matrix (Fin n) (Fin k) 𝕜 →L[ℝ] ℝ :=
      { toFun := fun A ↦
          let LA : Matrix (Fin n) (Fin k) 𝕜 →ₗ[ℝ] ℝ :=
            { toFun := fun B ↦ RCLike.re ⟪A, B⟫_𝕜
              map_add' := fun B₁ B₂ ↦ by simp [inner_add_right]
              map_smul' := fun r B ↦ by
                simp only [RingHom.id_apply, frobenius_inner_eq_sum_conj_mul, Matrix.smul_apply,
                  smul_eq_mul, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
                have hsum : ∑ i : Fin n, ∑ j : Fin k, (starRingEnd 𝕜) (A i j) * ((r : 𝕜) * B i j) =
                    (r : 𝕜) * ∑ i : Fin n, ∑ j : Fin k, (starRingEnd 𝕜) (A i j) * B i j := by
                  simp only [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                  ring
                rw [hsum, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero] }
          { LA with cont := LinearMap.continuous_of_finiteDimensional LA }
        map_add' := fun A₁ A₂ ↦ by
          ext B
          simp [inner_add_left]
        map_smul' := fun r A ↦ by
          ext B
          change RCLike.re ⟪r • A, B⟫_𝕜 = r * RCLike.re ⟪A, B⟫_𝕜
          simp only [frobenius_inner_eq_sum_conj_mul, Matrix.smul_apply, smul_eq_mul,
            RCLike.real_smul_eq_coe_smul (K := 𝕜), map_mul, RCLike.conj_ofReal]
          have hsum : ∑ i : Fin n, ∑ j : Fin k, (r : 𝕜) * (starRingEnd 𝕜) (A i j) * B i j =
              (r : 𝕜) * ∑ i : Fin n, ∑ j : Fin k, (starRingEnd 𝕜) (A i j) * B i j := by
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          rw [hsum, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero] }
    { L with cont := LinearMap.continuous_of_finiteDimensional L }
  let G : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin k) 𝕜 := fun Y ↦ H Y * Y
  have hG_deriv :=
    ((mulCLM' (𝕜 := 𝕜) n n k).hasFDerivAt.comp X hH.hasFDerivAt).clm_apply (hasFDerivAt_id X)
  change HasFDerivAt G _ X at hG_deriv
  have hG_eval : ∀ E, fderiv ℝ G X E = fderiv ℝ H X E * X + H X * E := by
    intro E
    rw [hG_deriv.fderiv]
    simp only [mulCLM', ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, id_eq]
    exact add_comm _ _
  have hgrad_eq : ∀ᶠ Y in 𝓝 X, fderiv ℝ f Y = pair (G Y) := by
    refine hgrad.mono fun Y hY ↦ ?_
    ext E
    exact (hY E).symm
  have hpair_deriv : HasFDerivAt (fun Y ↦ pair (G Y))
      (pair.comp (fderiv ℝ G X)) X := by
    have hG' : HasFDerivAt G (fderiv ℝ G X) X := by rw [hG_deriv.fderiv]; exact hG_deriv
    exact pair.hasFDerivAt.comp X hG'
  have hf_snd : HasFDerivAt (fderiv ℝ f) (pair.comp (fderiv ℝ G X)) X :=
    hpair_deriv.congr_of_eventuallyEq hgrad_eq
  have hsym := hf.isSymmSndFDerivAt (by norm_num)
  have hhess : RCLike.re ⟪fderiv ℝ G X E₁, E₂⟫_𝕜 = RCLike.re ⟪fderiv ℝ G X E₂, E₁⟫_𝕜 := by
    have heq := hsym.eq E₁ E₂
    erw [hf_snd.fderiv] at heq
    change pair (fderiv ℝ G X E₁) E₂ = pair (fderiv ℝ G X E₂) E₁ at heq
    exact heq
  have hhess' : RCLike.re ⟪fderiv ℝ H X E₁ * X + H X * E₁, E₂⟫_𝕜 =
      RCLike.re ⟪E₁, fderiv ℝ H X E₂ * X + H X * E₂⟫_𝕜 := by
    rw [← hG_eval E₁, ← hG_eval E₂, hhess, re_frobenius_inner_symm]
  simp only [newtonOp_def]
  simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right, map_sub, map_neg]
  rw [hhess', re_frobenius_inner_mul_right_herm E₁ E₂ hΛ, re_frobenius_inner_mul_left_adj X D₁ E₂,
    re_frobenius_inner_conjTranspose_mul_left X E₁ D₂]
  ring

/-- The Hermitian Sylvester preconditioner `S(X, Λ)[dX, dL]` (`eq:precondll`):
`(H X * dX - X * dL - dX * Λ, -(Xᴴ * dX) - dL * Λ)`. -/
def sylvesterPrecondOp {n k : ℕ}
    (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (X : Matrix (Fin n) (Fin k) 𝕜) (Λ : Matrix (Fin k) (Fin k) 𝕜)
    (p : Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin k) (Fin k) 𝕜) :
    Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin k) (Fin k) 𝕜 :=
  (H X * p.1 - X * p.2 - p.1 * Λ, -(Xᴴ * p.1) - p.2 * Λ)

/-- Definitional unfolding of `Matrix.sylvesterPrecondOp`. -/
theorem sylvesterPrecondOp_def {n k : ℕ}
    (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (X : Matrix (Fin n) (Fin k) 𝕜) (Λ : Matrix (Fin k) (Fin k) 𝕜)
    (dX : Matrix (Fin n) (Fin k) 𝕜) (dL : Matrix (Fin k) (Fin k) 𝕜) :
    sylvesterPrecondOp H X Λ (dX, dL) =
      (H X * dX - X * dL - dX * Λ, -(Xᴴ * dX) - dL * Λ) :=
  rfl

/-- **Operator splitting identity** (`eq:split`): `newtonOp H X Λ (dX, dL)` equals the Sylvester
preconditioner `sylvesterPrecondOp H X Λ (dX, dL)` plus `(fderiv ℝ H X dX * X, dL * Λ)`. -/
theorem newtonOp_eq_sylvesterPrecondOp_add {n k : ℕ}
    (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (X : Matrix (Fin n) (Fin k) 𝕜) (Λ : Matrix (Fin k) (Fin k) 𝕜)
    (dX : Matrix (Fin n) (Fin k) 𝕜) (dL : Matrix (Fin k) (Fin k) 𝕜) :
    newtonOp H X Λ (dX, dL) =
      sylvesterPrecondOp H X Λ (dX, dL) + (fderiv ℝ H X dX * X, dL * Λ) := by
  ext1
  · simp only [newtonOp_def, sylvesterPrecondOp_def, Prod.fst_add]
    abel
  · simp only [newtonOp_def, sylvesterPrecondOp_def, Prod.snd_add]
    abel

/-- **Self-adjointness of the Sylvester preconditioner** (`rmk:ntls`, `eq:precondll`): when
`H X` and `Λ` are Hermitian, `sylvesterPrecondOp H X Λ` is self-adjoint with respect to the
product real Frobenius inner product. -/
theorem isSelfAdjoint_sylvesterPrecondOp {n k : ℕ}
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    {X : Matrix (Fin n) (Fin k) 𝕜} {Λ : Matrix (Fin k) (Fin k) 𝕜}
    (hHX : (H X).IsHermitian) (hΛ : Λ.IsHermitian)
    (E₁ E₂ : Matrix (Fin n) (Fin k) 𝕜) (D₁ D₂ : Matrix (Fin k) (Fin k) 𝕜) :
    RCLike.re ⟪(sylvesterPrecondOp H X Λ (E₁, D₁)).1, E₂⟫_𝕜 +
        RCLike.re ⟪(sylvesterPrecondOp H X Λ (E₁, D₁)).2, D₂⟫_𝕜 =
      RCLike.re ⟪E₁, (sylvesterPrecondOp H X Λ (E₂, D₂)).1⟫_𝕜 +
        RCLike.re ⟪D₁, (sylvesterPrecondOp H X Λ (E₂, D₂)).2⟫_𝕜 := by
  simp only [sylvesterPrecondOp_def]
  simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right, map_sub, map_neg]
  rw [re_frobenius_inner_mul_left_herm E₁ E₂ hHX, re_frobenius_inner_mul_left_adj X D₁ E₂,
    re_frobenius_inner_mul_right_herm E₁ E₂ hΛ,
    re_frobenius_inner_conjTranspose_mul_left X E₁ D₂,
    re_frobenius_inner_mul_right_herm D₁ D₂ hΛ]
  ring

end NewtonOperators

/-! ### Assumption QSPD -/

section AssumptionQSPD

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The reduced `ℝ`-linear operator `Q^*(Z)` appearing in Assumption QSPD (`eq:rlinearq`). -/
def qspdOp {n k : ℕ} (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (X_star : Matrix (Fin n) (Fin k) 𝕜) (X_perp : Matrix (Fin n) (Fin (n - k)) 𝕜)
    (Λ_star : Matrix (Fin k) (Fin k) 𝕜) (Z : Matrix (Fin (n - k)) (Fin k) 𝕜) :
    Matrix (Fin (n - k)) (Fin k) 𝕜 :=
  X_perpᴴ * (fderiv ℝ H X_star (X_perp * Z)) * X_star +
    (X_perpᴴ * H X_star * X_perp) * Z - Z * Λ_star

/-- Definitional unfolding of `Matrix.qspdOp`. -/
theorem qspdOp_def {n k : ℕ} (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (X_star : Matrix (Fin n) (Fin k) 𝕜) (X_perp : Matrix (Fin n) (Fin (n - k)) 𝕜)
    (Λ_star : Matrix (Fin k) (Fin k) 𝕜) (Z : Matrix (Fin (n - k)) (Fin k) 𝕜) :
    qspdOp H X_star X_perp Λ_star Z =
      X_perpᴴ * (fderiv ℝ H X_star (X_perp * Z)) * X_star +
        (X_perpᴴ * H X_star * X_perp) * Z - Z * Λ_star :=
  rfl

/-- **Assumption QSPD** (`ass:qspd`): at a lowest-`k` NEPv solution `(X_star, Λ_star)` with
orthonormal complement `X_perp`, `H(X_star)` has an eigengap, `H` is differentiable with Lipschitz
derivative near `X_star`, and `qspdOp H X_star X_perp Λ_star` is symmetric and positive definite
with respect to the real Frobenius inner product. -/
class IsQSPD {n k : ℕ} (hk₀ : 0 < k) (hk : k < n)
    (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (hH : IsHermitianValued H) (X_star : Matrix (Fin n) (Fin k) 𝕜)
    (X_perp : Matrix (Fin n) (Fin (n - k)) 𝕜) (Λ_star : Matrix (Fin k) (Fin k) 𝕜) : Prop where
  /-- `(X_star, Λ_star)` is a lowest-`k` NEPv solution. -/
  isLowest : IsLowestNEPvSol H hH X_star Λ_star
  /-- `X_perp` has orthonormal columns. -/
  perp_mem : X_perp ∈ stiefelSet 𝕜 n (n - k)
  /-- `X_perp` is orthogonal to `X_star`. -/
  perp_orth : X_starᴴ * X_perp = 0
  /-- `X_star` and `X_perp` span complementary orthogonal subspaces of `𝕜^n`. -/
  proj_add : X_star * X_starᴴ + X_perp * X_perpᴴ = 1
  /-- `H(X_star)` has a positive eigengap between `λ_k` and `λ_{k+1}`. -/
  eigengap : IsHermitian.eigengap (hH X_star) hk₀ hk
  /-- `H` is `ℝ`-differentiable with Lipschitz derivative in an open neighborhood of `X_star`. -/
  smooth_nhd : ∃ U : Set (Matrix (Fin n) (Fin k) 𝕜), IsOpen U ∧ X_star ∈ U ∧
    DifferentiableOn ℝ H U ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ X ∈ U, ∀ Y ∈ U, ∀ E : Matrix (Fin n) (Fin k) 𝕜,
        ‖fderiv ℝ H X E - fderiv ℝ H Y E‖ ≤ K * ‖X - Y‖ * ‖E‖
  /-- `qspdOp` is symmetric for the real Frobenius inner product. -/
  qspd_symm : ∀ T Z : Matrix (Fin (n - k)) (Fin k) 𝕜,
    RCLike.re ⟪T, qspdOp H X_star X_perp Λ_star Z⟫_𝕜 =
      RCLike.re ⟪qspdOp H X_star X_perp Λ_star T, Z⟫_𝕜
  /-- `qspdOp` is positive definite for the real Frobenius inner product. -/
  qspd_pos : ∀ Z : Matrix (Fin (n - k)) (Fin k) 𝕜, Z ≠ 0 →
    0 < RCLike.re ⟪Z, qspdOp H X_star X_perp Λ_star Z⟫_𝕜

private lemma fderiv_mul_unitary_right {n k : ℕ}
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    (hInv : IsRightUnitaryInvariant H) {X : Matrix (Fin n) (Fin k) 𝕜}
    (hH : DifferentiableAt ℝ H X) {Q : Matrix (Fin k) (Fin k) 𝕜}
    (hQ : Q ∈ unitaryGroup (Fin k) 𝕜) (E : Matrix (Fin n) (Fin k) 𝕜) :
    fderiv ℝ H (X * Q) E = fderiv ℝ H X (E * Qᴴ) := by
  have hQmul : Q * Qᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
  have hQinv_mem : Qᴴ ∈ unitaryGroup (Fin k) 𝕜 := by
    rw [mem_unitaryGroup_iff']
    simpa [star_eq_conjTranspose] using hQmul
  let R_Q : Matrix (Fin n) (Fin k) 𝕜 →L[ℝ] Matrix (Fin n) (Fin k) 𝕜 :=
    let L : Matrix (Fin n) (Fin k) 𝕜 →ₗ[ℝ] Matrix (Fin n) (Fin k) 𝕜 :=
      { toFun := fun Y ↦ Y * Qᴴ
        map_add' := fun Y₁ Y₂ ↦ Matrix.add_mul Y₁ Y₂ Qᴴ
        map_smul' := fun r Y ↦ by simp [Matrix.smul_mul] }
    { L with cont := LinearMap.continuous_of_finiteDimensional L }
  have heq : H = fun Y ↦ H (R_Q Y) := by
    ext1 Y
    exact (hInv Y Qᴴ hQinv_mem).symm
  have hR_at : R_Q (X * Q) = X := by
    simp [R_Q, Matrix.mul_assoc, hQmul]
  have hcomp : HasFDerivAt (fun Y ↦ H (R_Q Y)) ((fderiv ℝ H X).comp R_Q) (X * Q) := by
    have hHX : HasFDerivAt H (fderiv ℝ H X) (R_Q (X * Q)) := by simpa [hR_at] using hH.hasFDerivAt
    exact hHX.comp (X * Q) R_Q.hasFDerivAt
  have hcomp' : HasFDerivAt H ((fderiv ℝ H X).comp R_Q) (X * Q) := by
    convert hcomp using 1
  simpa [R_Q] using congrArg (fun L : Matrix (Fin n) (Fin k) 𝕜 →L[ℝ] _ ↦ L E) hcomp'.fderiv

/-- Right unitary invariance of `H` transports `IsQSPD` along `(X_star * Q, X_perp, Qᴴ * Λ_star
* Q)`. -/
theorem IsQSPD.mul_unitary {n k : ℕ} {hk₀ : 0 < k} {hk : k < n}
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    {hH : IsHermitianValued H} (hInv : IsRightUnitaryInvariant H)
    {X_star : Matrix (Fin n) (Fin k) 𝕜} {X_perp : Matrix (Fin n) (Fin (n - k)) 𝕜}
    {Λ_star Q : Matrix (Fin k) (Fin k) 𝕜} (hQ : Q ∈ unitaryGroup (Fin k) 𝕜)
    (hq : IsQSPD hk₀ hk H hH X_star X_perp Λ_star) :
    IsQSPD hk₀ hk H hH (X_star * Q) X_perp (Qᴴ * Λ_star * Q) := by
  have hQmul : Q * Qᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
  have hQmul' : Qᴴ * Q = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQ
  have hQinv_mem : Qᴴ ∈ unitaryGroup (Fin k) 𝕜 := by
    rw [mem_unitaryGroup_iff']
    simpa [star_eq_conjTranspose] using hQmul
  obtain ⟨U, hU_open, hX_U, hH_diff, K, hK_nn, hK_lip⟩ := hq.smooth_nhd
  let R_Q : Matrix (Fin n) (Fin k) 𝕜 →L[ℝ] Matrix (Fin n) (Fin k) 𝕜 :=
    let L : Matrix (Fin n) (Fin k) 𝕜 →ₗ[ℝ] Matrix (Fin n) (Fin k) 𝕜 :=
      { toFun := fun Y ↦ Y * Qᴴ
        map_add' := fun Y₁ Y₂ ↦ Matrix.add_mul Y₁ Y₂ Qᴴ
        map_smul' := fun r Y ↦ by simp [Matrix.smul_mul] }
    { L with cont := LinearMap.continuous_of_finiteDimensional L }
  have hR_iso : ∀ Y, ‖R_Q Y‖ = ‖Y‖ := fun Y ↦ by
    have hinner : (⟪Y * Qᴴ, Y * Qᴴ⟫_𝕜 : 𝕜) = (⟪Y, Y⟫_𝕜 : 𝕜) := by
      rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
        conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc Q Yᴴ (Y * Qᴴ),
        trace_mul_comm Q _, Matrix.mul_assoc Yᴴ (Y * Qᴴ) Q, Matrix.mul_assoc Y Qᴴ Q, hQmul',
        Matrix.mul_one]
    have hsq : ((‖Y * Qᴴ‖ ^ 2 : ℝ) : 𝕜) = ((‖Y‖ ^ 2 : ℝ) : 𝕜) := by
      simpa [← inner_self_eq_norm_sq_to_K] using hinner
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (RCLike.ofReal_injective hsq)
  let U' : Set (Matrix (Fin n) (Fin k) 𝕜) := R_Q ⁻¹' U
  have hU'_open : IsOpen U' := hU_open.preimage R_Q.continuous
  have hXQ_U' : X_star * Q ∈ U' := by
    simpa [U', R_Q, Matrix.mul_assoc, hQmul] using hX_U
  have heq_H : H = fun Y ↦ H (R_Q Y) := by
    ext1 Y
    exact (hInv Y Qᴴ hQinv_mem).symm
  have hH_diff' : DifferentiableOn ℝ H U' := by
    rw [heq_H]
    exact hH_diff.comp R_Q.differentiable.differentiableOn fun _ hy ↦ hy
  have hfderiv_eq : ∀ Y ∈ U', fderiv ℝ H Y = (fderiv ℝ H (R_Q Y)).comp R_Q := by
    intro Y hY
    have hdiff_R : DifferentiableAt ℝ H (R_Q Y) := hH_diff.differentiableAt (hU_open.mem_nhds hY)
    have hcomp : HasFDerivAt (fun Z ↦ H (R_Q Z)) ((fderiv ℝ H (R_Q Y)).comp R_Q) Y :=
      hdiff_R.hasFDerivAt.comp Y R_Q.hasFDerivAt
    rw [← heq_H] at hcomp
    exact hcomp.fderiv
  have hK_lip' : ∀ Y₁ ∈ U', ∀ Y₂ ∈ U', ∀ E : Matrix (Fin n) (Fin k) 𝕜,
      ‖fderiv ℝ H Y₁ E - fderiv ℝ H Y₂ E‖ ≤ K * ‖Y₁ - Y₂‖ * ‖E‖ := by
    intro Y₁ hY₁ Y₂ hY₂ E
    rw [hfderiv_eq Y₁ hY₁, hfderiv_eq Y₂ hY₂]
    simp only [ContinuousLinearMap.comp_apply]
    calc ‖fderiv ℝ H (R_Q Y₁) (R_Q E) - fderiv ℝ H (R_Q Y₂) (R_Q E)‖
        ≤ K * ‖R_Q Y₁ - R_Q Y₂‖ * ‖R_Q E‖ := hK_lip (R_Q Y₁) hY₁ (R_Q Y₂) hY₂ (R_Q E)
      _ = K * ‖Y₁ - Y₂‖ * ‖E‖ := by rw [← map_sub, hR_iso, hR_iso]
  have hX_diff : DifferentiableAt ℝ H X_star := hH_diff.differentiableAt (hU_open.mem_nhds hX_U)
  have hqspd_conj : ∀ Z : Matrix (Fin (n - k)) (Fin k) 𝕜,
      qspdOp H (X_star * Q) X_perp (Qᴴ * Λ_star * Q) Z =
        qspdOp H X_star X_perp Λ_star (Z * Qᴴ) * Q := by
    intro Z
    rw [qspdOp_def, qspdOp_def, hInv X_star Q hQ,
      fderiv_mul_unitary_right hInv hX_diff hQ (X_perp * Z)]
    simp only [Matrix.mul_assoc, Matrix.add_mul, Matrix.sub_mul]
    rw [hQmul', Matrix.mul_one]
  have hinner_Q : ∀ A B : Matrix (Fin (n - k)) (Fin k) 𝕜,
      (⟪A, B * Q⟫_𝕜 : 𝕜) = ⟪A * Qᴴ, B⟫_𝕜 := fun A B ↦ by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc Aᴴ B Q,
      trace_mul_comm (Aᴴ * B) Q, (Matrix.mul_assoc Q Aᴴ B).symm]
  refine ⟨isLowestNEPvSol_mul_unitary hInv hQ hq.isLowest, hq.perp_mem,
    by rw [conjTranspose_mul, Matrix.mul_assoc, hq.perp_orth, Matrix.mul_zero],
    by
      calc (X_star * Q) * (X_star * Q)ᴴ + X_perp * X_perpᴴ
          = X_star * (Q * Qᴴ) * X_starᴴ + X_perp * X_perpᴴ := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hQmul, Matrix.mul_one, hq.proj_add],
    by
      have heq : H (X_star * Q) = H X_star := hInv X_star Q hQ
      have hgap := hq.eigengap
      rw [IsHermitian.eigengap_def] at hgap ⊢
      simpa only [heq] using hgap,
    ⟨U', hU'_open, hXQ_U', hH_diff', K, hK_nn, hK_lip'⟩,
    fun T Z ↦ by
      rw [hqspd_conj Z, hqspd_conj T]
      have h1 : RCLike.re ⟪T, qspdOp H X_star X_perp Λ_star (Z * Qᴴ) * Q⟫_𝕜 =
          RCLike.re ⟪T * Qᴴ, qspdOp H X_star X_perp Λ_star (Z * Qᴴ)⟫_𝕜 :=
        congrArg RCLike.re (hinner_Q T _)
      have h2 : RCLike.re ⟪qspdOp H X_star X_perp Λ_star (T * Qᴴ) * Q, Z⟫_𝕜 =
          RCLike.re ⟪qspdOp H X_star X_perp Λ_star (T * Qᴴ), Z * Qᴴ⟫_𝕜 := by
        rw [re_frobenius_inner_symm (qspdOp _ _ _ _ _ * Q) Z,
          congrArg RCLike.re (hinner_Q Z _), re_frobenius_inner_symm]
      rw [h1, h2, hq.qspd_symm],
    fun Z hZ ↦ by
      rw [hqspd_conj Z]
      have hZQ : Z * Qᴴ ≠ 0 := fun h ↦ hZ (by
        calc Z = (Z * Qᴴ) * Q := by rw [Matrix.mul_assoc, hQmul', Matrix.mul_one]
          _ = 0 := by rw [h, Matrix.zero_mul])
      rw [congrArg RCLike.re (hinner_Q Z _)]
      exact hq.qspd_pos (Z * Qᴴ) hZQ⟩

/-- **General instantiation of `Matrix.IsQSPD`**: every constant Hermitian matrix map `H _ = A`
with an eigengap `λ_{k-1}(A) < λ_k(A)` admits `(X_star, X_perp, Λ_star)` satisfying `IsQSPD`. -/
theorem isQSPD_const {n k : ℕ} (hk₀ : 0 < k) (hk : k < n) {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (hgap : IsHermitian.eigengap hA hk₀ hk) :
    ∃ (X_star : Matrix (Fin n) (Fin k) 𝕜) (X_perp : Matrix (Fin n) (Fin (n - k)) 𝕜)
      (Λ_star : Matrix (Fin k) (Fin k) 𝕜),
      IsQSPD hk₀ hk (fun _ ↦ A) (fun _ ↦ hA) X_star X_perp Λ_star := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  let φ₁ : Fin k → Fin (Fintype.card (Fin n)) := fun j ↦
    (⟨j.1, by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin n))).rev
  let φ₂ : Fin (n - k) → Fin (Fintype.card (Fin n)) := fun j ↦
    (⟨k + j.1, by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin n))).rev
  have hφ₁ : Function.Injective φ₁ := fun a b hab ↦
    Fin.ext (by
      simpa only [φ₁, Fin.val_rev, Fin.val_mk] using congrArg Fin.val (Fin.rev_inj.mp hab))
  have hφ₂ : Function.Injective φ₂ := fun a b hab ↦
    Fin.ext (by
      have := congrArg Fin.val (Fin.rev_inj.mp hab)
      dsimp only [φ₂] at this
      omega)
  have hφ_disj : ∀ (j₁ : Fin k) (j₂ : Fin (n - k)), φ₁ j₁ ≠ φ₂ j₂ := fun j₁ j₂ h ↦ by
    have := congrArg Fin.val (Fin.rev_inj.mp h)
    dsimp only [φ₁, φ₂] at this
    omega
  let X_star : Matrix (Fin n) (Fin k) 𝕜 := Matrix.of fun r j ↦ b (φ₁ j) r
  let X_perp : Matrix (Fin n) (Fin (n - k)) 𝕜 := Matrix.of fun r j ↦ b (φ₂ j) r
  have hX_st : X_star ∈ stiefelSet 𝕜 n k := by
    rw [mem_stiefelSet_iff]
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, X_star, Matrix.of_apply]
    have hinner : ∑ r : Fin n, star (b (φ₁ i) r) * b (φ₁ j) r = ⟪b (φ₁ i), b (φ₁ j)⟫_𝕜 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hinner, orthonormal_iff_ite.mp b.orthonormal (φ₁ i) (φ₁ j)]
    simp [hφ₁.eq_iff, Matrix.one_apply]
  have hXp_st : X_perp ∈ stiefelSet 𝕜 n (n - k) := by
    rw [mem_stiefelSet_iff]
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, X_perp, Matrix.of_apply]
    have hinner : ∑ r : Fin n, star (b (φ₂ i) r) * b (φ₂ j) r = ⟪b (φ₂ i), b (φ₂ j)⟫_𝕜 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hinner, orthonormal_iff_ite.mp b.orthonormal (φ₂ i) (φ₂ j)]
    simp [hφ₂.eq_iff, Matrix.one_apply]
  have h_orth : X_starᴴ * X_perp = 0 := by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, X_star, X_perp, Matrix.of_apply,
      Matrix.zero_apply]
    have hinner : ∑ r : Fin n, star (b (φ₁ i) r) * b (φ₂ j) r = ⟪b (φ₁ i), b (φ₂ j)⟫_𝕜 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hinner, orthonormal_iff_ite.mp b.orthonormal (φ₁ i) (φ₂ j)]
    simp [hφ_disj i j]
  have h_proj : X_star * X_starᴴ + X_perp * X_perpᴴ = 1 := by
    apply Matrix.toEuclideanLin.injective
    refine b.toBasis.ext fun m ↦ ?_
    rw [OrthonormalBasis.coe_toBasis]
    have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
    have hsplit : m.rev.1 < k ∨ k ≤ m.rev.1 := lt_or_ge _ _
    have hX_col : ∀ j : Fin k, (toEuclideanLin X_star) (EuclideanSpace.single j 1) = b (φ₁ j) := by
      intro j
      ext r
      change (X_star *ᵥ (EuclideanSpace.single j (1 : 𝕜)).ofLp) r = _
      simp [X_star, Matrix.mulVec, dotProduct, EuclideanSpace.single]
    have hXp_col : ∀ j : Fin (n - k),
        (toEuclideanLin X_perp) (EuclideanSpace.single j 1) = b (φ₂ j) := by
      intro j
      ext r
      change (X_perp *ᵥ (EuclideanSpace.single j (1 : 𝕜)).ofLp) r = _
      simp [X_perp, Matrix.mulVec, dotProduct, EuclideanSpace.single]
    have hXh_b : ∀ i : Fin (Fintype.card (Fin n)),
        toEuclideanLin X_starᴴ (b i) =
          if h : i.rev.1 < k then EuclideanSpace.single ⟨i.rev.1, h⟩ 1 else 0 := by
      intro i
      ext j
      change (X_starᴴ *ᵥ (b i).ofLp) j = _
      simp only [Matrix.mulVec, dotProduct, conjTranspose_apply, X_star, Matrix.of_apply]
      have hinner : ∑ r : Fin n, star (b (φ₁ j) r) * b i r = ⟪b (φ₁ j), b i⟫_𝕜 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rw [hinner, orthonormal_iff_ite.mp b.orthonormal (φ₁ j) i]
      split_ifs with h1 h2 h2
      · have hrev := congrArg Fin.val (Fin.rev_inj.mp (h1.trans (Fin.rev_rev i).symm))
        dsimp only [φ₁] at hrev
        have : j = ⟨i.rev.1, h2⟩ := Fin.ext hrev
        subst this
        simp
      · exfalso
        have hrev := congrArg Fin.val (Fin.rev_inj.mp (h1.trans (Fin.rev_rev i).symm))
        dsimp only [φ₁] at hrev
        exact h2 (hrev ▸ j.2)
      · have hne : j ≠ ⟨i.rev.1, h2⟩ := fun heq ↦ h1 (Fin.rev_inj.mp (by
          have heq' : j.1 = i.rev.1 := congrArg Fin.val heq
          simpa [φ₁, Fin.ext_iff] using heq'))
        dsimp only [EuclideanSpace.single]
        rw [PiLp.single_apply, ite_eq_right]
        exact fun h ↦ absurd h hne
      · simp
    have hXph_b : ∀ i : Fin (Fintype.card (Fin n)),
        toEuclideanLin X_perpᴴ (b i) =
          if h : k ≤ i.rev.1 then
            EuclideanSpace.single ⟨i.rev.1 - k, by
              have hirev : i.rev.1 < n := by simpa using i.rev.2
              omega⟩ 1
          else 0 := by
      intro i
      ext j
      change (X_perpᴴ *ᵥ (b i).ofLp) j = _
      simp only [Matrix.mulVec, dotProduct, conjTranspose_apply, X_perp, Matrix.of_apply]
      have hinner : ∑ r : Fin n, star (b (φ₂ j) r) * b i r = ⟪b (φ₂ j), b i⟫_𝕜 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rw [hinner, orthonormal_iff_ite.mp b.orthonormal (φ₂ j) i]
      split_ifs with h1 h2 h2
      · have hrev := congrArg Fin.val (Fin.rev_inj.mp (h1.trans (Fin.rev_rev i).symm))
        dsimp only [φ₂] at hrev
        have hirev : i.rev.1 < n := by simpa using i.rev.2
        have hj : j = ⟨i.rev.1 - k, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hj]
        simp
      · exfalso
        have hrev := congrArg Fin.val (Fin.rev_inj.mp (h1.trans (Fin.rev_rev i).symm))
        dsimp only [φ₂] at hrev
        omega
      · have hirev : i.rev.1 < n := by simpa using i.rev.2
        have hirev_lt : i.rev.1 < Fintype.card (Fin n) := i.rev.2
        have hne : j ≠ ⟨i.rev.1 - k, by omega⟩ := fun heq ↦ h1 (by
          have heq' : j.1 = i.rev.1 - k := congrArg Fin.val heq
          have hj_lt : j.1 < n - k := j.2
          have hidx : (⟨k + j.1, by omega⟩ :
              Fin (Fintype.card (Fin n))) = i.rev := Fin.ext (by dsimp only; omega)
          exact (congrArg Fin.rev hidx).trans (Fin.rev_rev i))
        dsimp only [EuclideanSpace.single]
        rw [PiLp.single_apply, ite_eq_right]
        exact fun h ↦ absurd h hne
      · simp
    have hcomp_mul : ∀ {a b c : ℕ} (M₁ : Matrix (Fin a) (Fin b) 𝕜)
        (M₂ : Matrix (Fin b) (Fin c) 𝕜) (v : EuclideanSpace 𝕜 (Fin c)),
        toEuclideanLin (M₁ * M₂) v = toEuclideanLin M₁ (toEuclideanLin M₂ v) := fun M₁ M₂ v ↦ by
      ext r
      change ((M₁ * M₂) *ᵥ v.ofLp) r = (M₁ *ᵥ (M₂ *ᵥ v.ofLp)) r
      rw [Matrix.mulVec_mulVec]
    simp only [map_add, toEuclideanLin, toLpLin_one, LinearMap.add_apply, LinearMap.id_apply]
    rw [show (toLpLin 2 2) (X_star * X_starᴴ) (b m) =
        toEuclideanLin X_star (toEuclideanLin X_starᴴ (b m)) from hcomp_mul _ _ _,
      show (toLpLin 2 2) (X_perp * X_perpᴴ) (b m) =
        toEuclideanLin X_perp (toEuclideanLin X_perpᴴ (b m)) from hcomp_mul _ _ _]
    rw [hXh_b m, hXph_b m]
    rcases hsplit with hlt | hge
    · have hnot : ¬ k ≤ m.rev.1 := not_le.mpr hlt
      simp only [hlt, ↓reduceDIte, hnot, map_zero, add_zero, hX_col]
      rw [show φ₁ ⟨m.rev.1, hlt⟩ = m from Fin.rev_rev m]
    · have hnot : ¬ m.rev.1 < k := not_lt.mpr hge
      simp only [hnot, ↓reduceDIte, hge, map_zero, zero_add, hXp_col]
      have hm_rev_lt : m.rev.1 < Fintype.card (Fin n) := m.rev.2
      have hm_rev : m.rev.1 < n := by simpa using m.rev.2
      have hidx : (⟨k + (m.rev.1 - k), by omega⟩ :
          Fin (Fintype.card (Fin n))) = m.rev := Fin.ext (by dsimp only; omega)
      rw [show φ₂ ⟨m.rev.1 - k, by omega⟩ = m from (congrArg Fin.rev hidx).trans (Fin.rev_rev m)]
  let d₁ : Fin k → ℝ := fun j ↦
    hA.eigenvaluesInc ⟨j.1, by rw [Fintype.card_fin]; exact lt_of_lt_of_le j.2 hk.le⟩
  let d₂ : Fin (n - k) → ℝ := fun j ↦
    hA.eigenvaluesInc ⟨k + j.1, by rw [Fintype.card_fin]; omega⟩
  let Λ_star : Matrix (Fin k) (Fin k) 𝕜 := diagonal fun j ↦ (d₁ j : 𝕜)
  let Λ_perp : Matrix (Fin (n - k)) (Fin (n - k)) 𝕜 := diagonal fun j ↦ (d₂ j : 𝕜)
  have hAX : A * X_star = X_star * Λ_star := by
    have hcol : ∀ j : Fin k, A.toEuclideanLin (b (φ₁ j)) = (d₁ j : 𝕜) • b (φ₁ j) := fun j ↦ by
      simpa only [d₁, IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvalues₀, φ₁,
        Fin.rev_rev] using hT.apply_eigenvectorBasis finrank_euclideanSpace (φ₁ j)
    ext r j
    have hr := congrArg (fun v : EuclideanSpace 𝕜 (Fin n) ↦ v r) (hcol j)
    have hmulVec : (A * X_star) r j = (A.toEuclideanLin (b (φ₁ j))) r := by
      change _ = (A *ᵥ (b (φ₁ j)).ofLp) r
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, X_star]
    rw [hmulVec, hr]
    simp [Λ_star, X_star, mul_comm, Algebra.smul_def]
  have hAXp : A * X_perp = X_perp * Λ_perp := by
    have hcol : ∀ j : Fin (n - k),
        A.toEuclideanLin (b (φ₂ j)) = (d₂ j : 𝕜) • b (φ₂ j) := fun j ↦ by
      simpa only [d₂, IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvalues₀, φ₂,
        Fin.rev_rev] using hT.apply_eigenvectorBasis finrank_euclideanSpace (φ₂ j)
    ext r j
    have hr := congrArg (fun v : EuclideanSpace 𝕜 (Fin n) ↦ v r) (hcol j)
    have hmulVec : (A * X_perp) r j = (A.toEuclideanLin (b (φ₂ j))) r := by
      change _ = (A *ᵥ (b (φ₂ j)).ofLp) r
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, X_perp]
    rw [hmulVec, hr]
    simp [Λ_perp, X_perp, mul_comm, Algebra.smul_def]
  have hXAX : X_starᴴ * A * X_star = Λ_star := by
    rw [Matrix.mul_assoc, hAX, ← Matrix.mul_assoc, conjTranspose_mul_self_of_mem_stiefelSet hX_st,
      Matrix.one_mul]
  have hXpAXp : X_perpᴴ * A * X_perp = Λ_perp := by
    rw [Matrix.mul_assoc, hAXp, ← Matrix.mul_assoc, conjTranspose_mul_self_of_mem_stiefelSet hXp_st,
      Matrix.one_mul]
  have hΛ_herm : Λ_star.IsHermitian := by
    rw [isHermitian_diagonal_iff]
    intro i
    simp [IsSelfAdjoint, RCLike.star_def]
  have hd₁_mono : Monotone d₁ := fun a b hab ↦ hA.eigenvaluesInc_mono (Fin.le_def.mpr hab)
  have h_low : IsLowestNEPvSol (fun _ ↦ A) (fun _ ↦ hA) X_star Λ_star := by
    change IsEigenbasisLowestK A hA X_star ∧ Λ_star = X_starᴴ * A * X_star
    refine ⟨⟨hX_st, by rw [hXAX, hAX], hk.le, isHermitian_conjTranspose_mul_mul X_star hA,
      fun i ↦ ?_⟩, hXAX.symm⟩
    have hcongr := IsHermitian.eigenvaluesInc_congr hXAX
      (isHermitian_conjTranspose_mul_mul X_star hA) hΛ_herm
    rw [congrFun hcongr (Fin.cast (Fintype.card_fin k).symm i),
      hΛ_herm.eigenvaluesInc_diagonal hd₁_mono]
    rfl
  have hqspd_eq : ∀ Z : Matrix (Fin (n - k)) (Fin k) 𝕜,
      qspdOp (fun _ ↦ A) X_star X_perp Λ_star Z = Λ_perp * Z - Z * Λ_star := fun Z ↦ by
    rw [qspdOp_def]
    change X_perpᴴ * fderiv ℝ (Function.const _ A) X_star (X_perp * Z) * X_star +
      X_perpᴴ * A * X_perp * Z - Z * Λ_star = Λ_perp * Z - Z * Λ_star
    simp only [fderiv_const, Pi.zero_apply, zero_apply, Matrix.mul_zero, Matrix.zero_mul,
      zero_add, hXpAXp]
  have hqspd_entry : ∀ (Z : Matrix (Fin (n - k)) (Fin k) 𝕜) (i : Fin (n - k)) (j : Fin k),
      (Λ_perp * Z - Z * Λ_star) i j = ((d₂ i - d₁ j : ℝ) : 𝕜) * Z i j := fun Z i j ↦ by
    simp only [Λ_perp, Λ_star, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    push_cast
    ring
  refine ⟨X_star, X_perp, Λ_star,
    { isLowest := h_low
      perp_mem := hXp_st
      perp_orth := h_orth
      proj_add := h_proj
      eigengap := hgap
      smooth_nhd := ⟨Set.univ, isOpen_univ, Set.mem_univ _, differentiableOn_const _,
        0, le_rfl, fun _ _ _ _ _ ↦ by simp⟩
      qspd_symm := fun T Z ↦ by
        rw [hqspd_eq Z, hqspd_eq T]
        simp only [frobenius_inner_eq_sum_conj_mul, hqspd_entry]
        have heq : ∑ i : Fin (n - k), ∑ j : Fin k,
            (starRingEnd 𝕜) (T i j) * (((d₂ i - d₁ j : ℝ) : 𝕜) * Z i j) =
          ∑ i : Fin (n - k), ∑ j : Fin k,
            (starRingEnd 𝕜) (((d₂ i - d₁ j : ℝ) : 𝕜) * T i j) * Z i j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [map_mul, RCLike.conj_ofReal]
          ring
        rw [heq]
      qspd_pos := fun Z hZ ↦ by
        rw [hqspd_eq Z]
        simp only [frobenius_inner_eq_sum_conj_mul, hqspd_entry]
        have hre : RCLike.re (∑ i : Fin (n - k), ∑ j : Fin k,
            (starRingEnd 𝕜) (Z i j) * (((d₂ i - d₁ j : ℝ) : 𝕜) * Z i j)) =
          ∑ i : Fin (n - k), ∑ j : Fin k, (d₂ i - d₁ j) * ‖Z i j‖ ^ 2 := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hmul : (starRingEnd 𝕜) (Z i j) * (((d₂ i - d₁ j : ℝ) : 𝕜) * Z i j) =
              ((d₂ i - d₁ j : ℝ) : 𝕜) * ((starRingEnd 𝕜) (Z i j) * Z i j) := by ring
          rw [hmul, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]
        rw [hre]
        have hdiff_pos : ∀ i j, 0 < d₂ i - d₁ j := fun i j ↦ by
          have h1 : d₁ j ≤ hA.eigenvaluesInc ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ :=
            hA.eigenvaluesInc_mono (Fin.le_def.mpr (by dsimp; omega))
          have h2 : hA.eigenvaluesInc ⟨k, by rw [Fintype.card_fin]; exact hk⟩ ≤ d₂ i :=
            hA.eigenvaluesInc_mono (Fin.le_def.mpr (by dsimp; omega))
          have hgap' : hA.eigenvaluesInc ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ <
              hA.eigenvaluesInc ⟨k, by rw [Fintype.card_fin]; exact hk⟩ := hgap
          linarith
        have hnz : ∃ i j, Z i j ≠ 0 := by
          by_contra! hzero
          apply hZ
          ext i j
          exact hzero i j
        obtain ⟨i₀, j₀, hij₀⟩ := hnz
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i : Fin (n - k) ↦
          ∑ j : Fin k, (d₂ i - d₁ j) * ‖Z i j‖ ^ 2)
          (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hdiff_pos i j).le (sq_nonneg _))
          (Finset.mem_univ i₀))
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j : Fin k ↦
          (d₂ i₀ - d₁ j) * ‖Z i₀ j‖ ^ 2)
          (fun j _ ↦ mul_nonneg (hdiff_pos i₀ j).le (sq_nonneg _))
          (Finset.mem_univ j₀))
        exact mul_pos (hdiff_pos i₀ j₀) (sq_pos_of_pos (norm_pos_iff.mpr hij₀)) }⟩

/-- Concrete non-degenerate `2 × 2`, `k = 1` instantiation of `Matrix.IsQSPD` on
`diagonal ![1, 3]`. -/
theorem exists_isQSPD_finTwo :
    ∃ (X_star : Matrix (Fin 2) (Fin 1) 𝕜) (X_perp : Matrix (Fin 2) (Fin 1) 𝕜)
      (Λ_star : Matrix (Fin 1) (Fin 1) 𝕜),
      IsQSPD (by decide : 0 < 1) (by decide : 1 < 2)
        (fun _ ↦ diagonal (![1, 3] : Fin 2 → 𝕜))
        (fun _ ↦ by
          rw [isHermitian_diagonal_iff]
          intro i
          fin_cases i <;> simp [IsSelfAdjoint])
        X_star X_perp Λ_star := by
  let A : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal (![1, 3] : Fin 2 → 𝕜)
  have hA : A.IsHermitian := by
    rw [isHermitian_diagonal_iff]
    intro i
    fin_cases i <;> simp [IsSelfAdjoint]
  have hgap : IsHermitian.eigengap hA (by decide : 0 < 1) (by decide : 1 < 2) := by
    rw [IsHermitian.eigengap_def]
    have hd : A = diagonal (fun i : Fin 2 ↦ ((![(1 : ℝ), 3] i : ℝ) : 𝕜)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A]; norm_cast
    have hD : (diagonal (fun i : Fin 2 ↦ ((![(1 : ℝ), 3] i : ℝ) : 𝕜))).IsHermitian := by
      rw [isHermitian_diagonal_iff]
      intro i
      simp [IsSelfAdjoint, RCLike.star_def]
    have hmono : Monotone (![(1 : ℝ), 3]) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp only [Fin.le_def] at hab ⊢
      all_goals first | (norm_num; done) | omega
    have hcongr := IsHermitian.eigenvaluesInc_congr hd hA hD
    rw [congrFun hcongr ⟨0, by decide⟩, congrFun hcongr ⟨1, by decide⟩,
      hD.eigenvaluesInc_diagonal hmono, hD.eigenvaluesInc_diagonal hmono]
    norm_num
  exact isQSPD_const (by decide : 0 < 1) (by decide : 1 < 2) hA hgap

end AssumptionQSPD

end Papers.arxiv_2611_22819

end
