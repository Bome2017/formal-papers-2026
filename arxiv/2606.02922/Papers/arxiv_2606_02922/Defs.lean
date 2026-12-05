/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Hartz, John E. McCarthy, "From
   Clouatre-Ostermann-Ransford to Okubo-Ando", arXiv:2606.02922,
   https://arxiv.org/abs/2606.02922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorDilation.RhoDilation
public import PaperLib.Analysis.OperatorDilation.VonNeumannInequality
public import PaperLib.Analysis.OperatorSpace.ClouatreOstermannRansford
public import PaperLib.Analysis.OperatorSpace.PaulsenSimilarity
public import PaperLib.Analysis.OperatorSpace.PotapovMobius
public import PaperLib.Analysis.OperatorSpace.SubalgebraClosure

/-!
# Definitions and Canonical Bridges for *From Clouâtre–Ostermann–Ransford to Okubo–Ando*

This module establishes the shared definitions, notation bridges, and Section 2 objects of
Michael Hartz and John E. McCarthy, *From Clouâtre–Ostermann–Ransford to Okubo–Ando*
(`arXiv:2606.02922v1`), strictly inside `namespace Papers.arxiv_2606_02922` on top of canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Clouâtre–Ostermann–Ransford Conjecture (`[COR23]`, Conjecture 1)**:
   `ClouatreOstermannRansfordPartOne`, `ClouatreOstermannRansfordPartTwo`, and
   `ClouatreOstermannRansfordConjecture`, linked to
   `OperatorSpace.ClouatreOstermannRansford*`.
2. **Operator algebras, matrix ampliations, and completely bounded maps (Section 2,
   `\label{defbc}`)**:
   For an operator algebra `A : Subalgebra ℂ (K →L[ℂ] K)` on a complex Hilbert space `K`,
   `n × n` matrices `Matrix (Fin n) (Fin n) A` inherit their canonical norm via identification
   with `B(K^n)` (`ContinuousLinearMap.blockCLM`, `Subalgebra.instOperatorSpace`,
   `matrixNorm_subalgebra_eq_opNorm_blockCLM`). We define
   `ampliation n θ`, `cbNorm θ`, `IsCompletelyBounded`, `IsCompleteContraction`, and the
   functional-shifted map `twistedLinearShift θ β` (`a ↦ θ a + β a • 1`), together with exact
   bridge lemmas for `blockCLM`, `scalarAmplifyCLM`, and Hilbert-space compressions.
3. **Unitary `ρ`-dilations and class `C_ρ` (Section 2, `\label{def_crho}`,
   `\label{eqn:rho_dilation}`)**:
   `IsUnitaryRhoDilation`, `IsClassCRho`, the polynomial dilation identity `(1)`, and
   Sz.-Nagy's characterization `C_1 = {T : ‖T‖ ≤ 1}`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2606_02922

universe u v

/-! ### 1. The Clouâtre–Ostermann–Ransford Conjecture (`[COR23]`, Conjecture 1) -/

section ConjectureOne

/-- Part (i) of the Clouâtre–Ostermann–Ransford Conjecture (`[COR23]`, Conjecture 1(i)):
if `A` is a uniform algebra, `α : A →SL[starRingEnd ℂ] A` is a unital conjugate-linear
contraction, `θ : A →ₐ[ℂ] M_n(ℂ)` is a continuous unital homomorphism, and
`Λ(f) = θ(f) + θ(α(f))^*` satisfies `‖Λ‖ ≤ 2`, then `‖θ‖ ≤ 2`. -/
@[expose] def ClouatreOstermannRansfordPartOne : Prop :=
  OperatorSpace.ClouatreOstermannRansfordPartOne.{u}

/-- Unfolding characterization of `ClouatreOstermannRansfordPartOne`. -/
theorem clouatreOstermannRansfordPartOne_def :
    ClouatreOstermannRansfordPartOne.{u} =
      OperatorSpace.ClouatreOstermannRansfordPartOne.{u} := rfl

/-- Equivalence characterization of `ClouatreOstermannRansfordPartOne`. -/
@[simp] theorem clouatreOstermannRansfordPartOne_iff :
    ClouatreOstermannRansfordPartOne.{u} ↔
      OperatorSpace.ClouatreOstermannRansfordPartOne.{u} := Iff.rfl

/-- Part (ii) of the Clouâtre–Ostermann–Ransford Conjecture (`[COR23]`, Conjecture 1(ii)):
if `α` is a complete contraction, `θ` is completely bounded, and `‖Λ‖_cb ≤ 2`, then
`‖θ‖_cb ≤ 2`. -/
@[expose] def ClouatreOstermannRansfordPartTwo : Prop :=
  OperatorSpace.ClouatreOstermannRansfordPartTwo.{u}

/-- Unfolding characterization of `ClouatreOstermannRansfordPartTwo`. -/
theorem clouatreOstermannRansfordPartTwo_def :
    ClouatreOstermannRansfordPartTwo.{u} =
      OperatorSpace.ClouatreOstermannRansfordPartTwo.{u} := rfl

/-- Equivalence characterization of `ClouatreOstermannRansfordPartTwo`. -/
@[simp] theorem clouatreOstermannRansfordPartTwo_iff :
    ClouatreOstermannRansfordPartTwo.{u} ↔
      OperatorSpace.ClouatreOstermannRansfordPartTwo.{u} := Iff.rfl

/-- Full Clouâtre–Ostermann–Ransford Conjecture (`[COR23]`, Conjecture 1): both parts (i) and (ii).
-/
@[expose] def ClouatreOstermannRansfordConjecture : Prop :=
  OperatorSpace.ClouatreOstermannRansfordConjecture.{u}

/-- Unfolding characterization of `ClouatreOstermannRansfordConjecture`. -/
theorem clouatreOstermannRansfordConjecture_def :
    ClouatreOstermannRansfordConjecture.{u} =
      OperatorSpace.ClouatreOstermannRansfordConjecture.{u} := rfl

/-- Equivalence characterization of `ClouatreOstermannRansfordConjecture`. -/
@[simp] theorem clouatreOstermannRansfordConjecture_iff :
    ClouatreOstermannRansfordConjecture.{u} ↔
      OperatorSpace.ClouatreOstermannRansfordConjecture.{u} := Iff.rfl

end ConjectureOne

/-! ### 2. Operator Algebras, Matrix Ampliations, and Twisted Shifts (`\label{defbc}`) -/

section OperatorAlgebrasAndAmpliations

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [OperatorSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [OperatorSpace ℂ F]

/-- The `n`-th matrix ampliation `θ^{(n)} : M_n(E) →L[ℂ] M_n(F)` (`\label{defbc}`), acting
entrywise on `OpMatrix ℂ n n E`. -/
@[expose] def ampliation (n : ℕ) (θ : E →L[ℂ] F) :
    OpMatrix ℂ n n E →L[ℂ] OpMatrix ℂ n n F :=
  θ.opAmplify n n

/-- Definitional unfolding of `ampliation`. -/
theorem ampliation_def (n : ℕ) (θ : E →L[ℂ] F) : ampliation n θ = θ.opAmplify n n := rfl

/-- Entrywise evaluation of `ampliation n θ` on `y : OpMatrix ℂ n n E`. -/
@[simp] theorem ampliation_apply (n : ℕ) (θ : E →L[ℂ] F) (y : OpMatrix ℂ n n E) :
    ampliation n θ y = OpMatrix.ofMatrix (y.toMatrix.map θ) := rfl

/-- The completely bounded norm `‖θ‖_cb = ⨆ n : ℕ, ‖θ^{(n)}‖` in `[0, ∞]` (`\label{defbc}`). -/
@[expose] def cbNorm (θ : E →L[ℂ] F) : ℝ≥0∞ := θ.ecbNorm

/-- Definitional unfolding of `cbNorm`. -/
theorem cbNorm_def (θ : E →L[ℂ] F) : cbNorm θ = θ.ecbNorm := rfl

/-- Supremum formula `cbNorm θ = ⨆ n : ℕ, (‖ampliation n θ‖₊ : ℝ≥0∞)`. -/
theorem cbNorm_eq_iSup (θ : E →L[ℂ] F) :
    cbNorm θ = ⨆ n : ℕ, (‖ampliation n θ‖₊ : ℝ≥0∞) :=
  ContinuousLinearMap.ecbNorm_def θ

/-- Predicate stating that `θ : E →L[ℂ] F` is completely bounded (`‖θ‖_cb < ∞`, `\label{defbc}`).
-/
@[expose] def IsCompletelyBounded (θ : E →L[ℂ] F) : Prop :=
  θ.IsCompletelyBounded ℂ

/-- Definitional unfolding of `IsCompletelyBounded`. -/
theorem isCompletelyBounded_def (θ : E →L[ℂ] F) :
    IsCompletelyBounded θ = θ.IsCompletelyBounded ℂ := rfl

/-- Characterization of `IsCompletelyBounded θ` via `cbNorm θ < ⊤`. -/
@[simp] theorem isCompletelyBounded_iff (θ : E →L[ℂ] F) :
    IsCompletelyBounded θ ↔ cbNorm θ < ⊤ :=
  ContinuousLinearMap.isCompletelyBounded_iff_ecbNorm_lt_top θ

/-- Predicate stating that `θ : E →L[ℂ] F` is a complete contraction (`‖θ‖_cb ≤ 1`,
`\label{defbc}`). -/
@[expose] def IsCompleteContraction (θ : E →L[ℂ] F) : Prop :=
  θ.IsCompleteContraction ℂ

/-- Definitional unfolding of `IsCompleteContraction`. -/
theorem isCompleteContraction_def (θ : E →L[ℂ] F) :
    IsCompleteContraction θ = θ.IsCompleteContraction ℂ := rfl

/-- Characterization of `IsCompleteContraction θ` via `cbNorm θ ≤ 1`. -/
@[simp] theorem isCompleteContraction_iff (θ : E →L[ℂ] F) :
    IsCompleteContraction θ ↔ cbNorm θ ≤ 1 :=
  ContinuousLinearMap.isCompleteContraction_iff θ

/-- Canonical identification of the `n × n` matrix norm on an operator algebra
`A : Subalgebra ℂ (K →L[ℂ] K)` with the operator norm on `B(K^n)`. -/
theorem matrixNorm_subalgebra_eq_opNorm_blockCLM {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (A : Subalgebra ℂ (K →L[ℂ] K)) (m n : ℕ)
    (a : Matrix (Fin m) (Fin n) A) :
    (Subalgebra.instOperatorSpace A).matrixNorm m n a =
      ‖ContinuousLinearMap.blockCLM (a.map A.val)‖ :=
  rfl

end OperatorAlgebrasAndAmpliations

section TwistedLinearShift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Given `θ : E →L[ℂ] (H →L[ℂ] H)` and a continuous linear functional `β : E →L[ℂ] ℂ`,
`twistedLinearShift θ β` is the continuous linear map `(θ + β I)(a) = θ(a) + β(a) I`. -/
@[expose] def twistedLinearShift {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (θ : E →L[ℂ] (H →L[ℂ] H)) (β : E →L[ℂ] ℂ) : E →L[ℂ] (H →L[ℂ] H) :=
  θ + β.smulRight (1 : H →L[ℂ] H)

/-- Definitional unfolding of `twistedLinearShift`. -/
theorem twistedLinearShift_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (θ : E →L[ℂ] (H →L[ℂ] H)) (β : E →L[ℂ] ℂ) :
    twistedLinearShift θ β = θ + β.smulRight (1 : H →L[ℂ] H) := rfl

/-- Pointwise evaluation `(θ + β I)(a) = θ(a) + β(a) I`. -/
@[simp] theorem twistedLinearShift_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (θ : E →L[ℂ] (H →L[ℂ] H)) (β : E →L[ℂ] ℂ) (a : E) :
    twistedLinearShift θ β a = θ a + β a • (1 : H →L[ℂ] H) := rfl

/-- Block-operator formula `(θ + β I)^{(n)}(a) = blockCLM (a.map θ) + (a.map β) ⊗ I_H`
on `PiLp 2 (fun _ : Fin n ↦ H)`. -/
theorem blockCLM_map_twistedLinearShift {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (θ : E →L[ℂ] (H →L[ℂ] H)) (β : E →L[ℂ] ℂ) {m n : ℕ} (a : Matrix (Fin m) (Fin n) E) :
    ContinuousLinearMap.blockCLM (a.map (twistedLinearShift θ β)) =
      ContinuousLinearMap.blockCLM (a.map θ) +
        ContinuousLinearMap.scalarAmplifyCLM H (a.map β) := by
  ext ξ i
  simp only [ContinuousLinearMap.blockCLM_apply, ContinuousLinearMap.scalarAmplifyCLM_apply,
    Matrix.map_apply, twistedLinearShift_apply, add_apply, smul_apply, one_apply_eq_self,
    PiLp.add_apply, Finset.sum_add_distrib]

/-- Entrywise norm of `(twistedLinearShift θ β).opAmplify m n` applied to `OpMatrix.ofMatrix a`. -/
theorem norm_opAmplify_twistedLinearShift_apply [OperatorSpace ℂ E] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (θ : E →L[ℂ] (H →L[ℂ] H)) (β : E →L[ℂ] ℂ)
    {m n : ℕ} (a : Matrix (Fin m) (Fin n) E) :
    ‖(twistedLinearShift θ β).opAmplify m n (OpMatrix.ofMatrix a)‖ =
      ‖ContinuousLinearMap.blockCLM (a.map θ) +
        ContinuousLinearMap.scalarAmplifyCLM H (a.map β)‖ := by
  change OperatorSpace.matrixNorm ℂ m n (a.map (twistedLinearShift θ β)) = _
  rw [ContinuousLinearMap.matrixNorm_apply, blockCLM_map_twistedLinearShift]

/-- Topological closure invariance for `(twistedLinearShift θ β).extendTopologicalClosure A`. -/
theorem extendTopologicalClosure_twistedLinearShift {K : Type u} {H : Type v}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Subalgebra ℂ (K →L[ℂ] K)) (θ : A →ₐ[ℂ] (H →L[ℂ] H)) (hθ : Continuous θ)
    (β : A →L[ℂ] ℂ) :
    (twistedLinearShift (ContinuousLinearMap.mk θ.toLinearMap hθ) β).extendTopologicalClosure A =
      twistedLinearShift
        (ContinuousLinearMap.mk (θ.extendTopologicalClosure A hθ).toLinearMap
          (θ.continuous_extendTopologicalClosure A hθ))
        (β.extendTopologicalClosure A) := by
  let lhs :=
    (twistedLinearShift (ContinuousLinearMap.mk θ.toLinearMap hθ) β).extendTopologicalClosure A
  let rhs :=
    twistedLinearShift
      (ContinuousLinearMap.mk (θ.extendTopologicalClosure A hθ).toLinearMap
        (θ.continuous_extendTopologicalClosure A hθ))
      (β.extendTopologicalClosure A)
  refine DFunLike.coe_injective <|
    A.denseRange_inclusionTopClosureCLM.equalizer lhs.continuous rhs.continuous ?_
  funext x
  dsimp only [Function.comp_apply, lhs, rhs]
  rw [Subalgebra.inclusionTopClosureCLM_apply,
    ContinuousLinearMap.extendTopologicalClosure_apply_coe,
    AlgHom.toContinuousLinearMap_extendTopologicalClosure, twistedLinearShift_apply,
    twistedLinearShift_apply, ContinuousLinearMap.extendTopologicalClosure_apply_coe,
    ContinuousLinearMap.extendTopologicalClosure_apply_coe]

end TwistedLinearShift

section CompressionBridge

/-- Diagonal linear isometry `I^{(n)} : H^n →ₗᵢ[ℂ] K^n` induced by `I : H →ₗᵢ[ℂ] K`. -/
@[expose] def diagLinearIsometry {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (I : H →ₗᵢ[ℂ] K) (n : ℕ) :
    PiLp 2 (fun _ : Fin n ↦ H) →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin n ↦ K) where
  toLinearMap :=
    { toFun := fun ξ ↦ WithLp.toLp 2 fun j ↦ I (ξ j)
      map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp }
  norm_map' ξ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp [PiLp.norm_sq_eq_of_L2, I.norm_map]

/-- Pointwise evaluation of `diagLinearIsometry I n`. -/
@[simp] theorem diagLinearIsometry_apply {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (I : H →ₗᵢ[ℂ] K) (n : ℕ) (ξ : PiLp 2 (fun _ : Fin n ↦ H)) (j : Fin n) :
    diagLinearIsometry I n ξ j = I (ξ j) := rfl

/-- The adjoint of `(diagLinearIsometry I n).toContinuousLinearMap` acts entrywise by
`I.toContinuousLinearMap.adjoint`. -/
theorem adjoint_diagLinearIsometry_apply {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (I : H →ₗᵢ[ℂ] K) (n : ℕ) (η : PiLp 2 (fun _ : Fin n ↦ K)) (j : Fin n) :
    (diagLinearIsometry I n).toContinuousLinearMap.adjoint η j =
      I.toContinuousLinearMap.adjoint (η j) := by
  let L : PiLp 2 (fun _ : Fin n ↦ K) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ H)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i ↦
        I.toContinuousLinearMap.adjoint.comp (PiLp.proj 2 (fun _ : Fin n ↦ K) i))
  have hL : (diagLinearIsometry I n).toContinuousLinearMap.adjoint = L := by
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro ξ η'
    simp only [PiLp.inner_apply, L, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, diagLinearIsometry_apply]
    change ∑ i : Fin n, ⟪I.toContinuousLinearMap.adjoint (ξ i), η' i⟫_ℂ =
      ∑ i : Fin n, ⟪ξ i, I.toContinuousLinearMap (η' i)⟫_ℂ
    exact Finset.sum_congr rfl fun i _ ↦ ContinuousLinearMap.adjoint_inner_left _ _ _
  rw [hL]
  rfl

/-- Compression by an isometry `I : H →ₗᵢ[ℂ] K` is completely contractive:
`OperatorSpace.matrixNorm ℂ m n (M.map fun X ↦ X.compression I.toContinuousLinearMap) ≤
  OperatorSpace.matrixNorm ℂ m n M`. -/
theorem matrixNorm_map_compression_le {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (I : H →ₗᵢ[ℂ] K) (m n : ℕ) (M : Matrix (Fin m) (Fin n) (K →L[ℂ] K)) :
    OperatorSpace.matrixNorm ℂ m n (M.map fun X ↦ X.compression I.toContinuousLinearMap) ≤
      OperatorSpace.matrixNorm ℂ m n M := by
  have hcomp : ContinuousLinearMap.blockCLM (M.map fun X ↦ X.compression I.toContinuousLinearMap) =
      (diagLinearIsometry I m).toContinuousLinearMap.adjoint.comp
        ((ContinuousLinearMap.blockCLM M).comp (diagLinearIsometry I n).toContinuousLinearMap) := by
    ext ξ i
    simp only [ContinuousLinearMap.blockCLM_apply, ContinuousLinearMap.comp_apply,
      Matrix.map_apply, ContinuousLinearMap.compression_apply, adjoint_diagLinearIsometry_apply]
    change ∑ j : Fin n, I.toContinuousLinearMap.adjoint (M i j (I (ξ j))) =
      I.toContinuousLinearMap.adjoint (∑ j : Fin n, M i j (I (ξ j)))
    rw [map_sum]
  have hdm : ‖(diagLinearIsometry I m).toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      change ‖diagLinearIsometry I m v‖ ≤ 1 * ‖v‖
      rw [one_mul, (diagLinearIsometry I m).norm_map]
  have hdn : ‖(diagLinearIsometry I n).toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      change ‖diagLinearIsometry I n v‖ ≤ 1 * ‖v‖
      rw [one_mul, (diagLinearIsometry I n).norm_map]
  change ‖ContinuousLinearMap.blockCLM (M.map fun X ↦ X.compression I.toContinuousLinearMap)‖ ≤
    ‖ContinuousLinearMap.blockCLM M‖
  rw [hcomp]
  calc ‖(diagLinearIsometry I m).toContinuousLinearMap.adjoint.comp
        ((ContinuousLinearMap.blockCLM M).comp (diagLinearIsometry I n).toContinuousLinearMap)‖
      ≤ ‖(diagLinearIsometry I m).toContinuousLinearMap.adjoint‖ *
          ‖(ContinuousLinearMap.blockCLM M).comp
            (diagLinearIsometry I n).toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖(ContinuousLinearMap.blockCLM M).comp
          (diagLinearIsometry I n).toContinuousLinearMap‖ :=
        mul_le_mul_of_nonneg_right hdm
          (norm_nonneg ((ContinuousLinearMap.blockCLM M).comp
            (diagLinearIsometry I n).toContinuousLinearMap))
    _ = ‖(ContinuousLinearMap.blockCLM M).comp (diagLinearIsometry I n).toContinuousLinearMap‖ :=
        one_mul _
    _ ≤ ‖ContinuousLinearMap.blockCLM M‖ * ‖(diagLinearIsometry I n).toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖ContinuousLinearMap.blockCLM M‖ * 1 :=
        mul_le_mul_of_nonneg_left hdn (norm_nonneg (ContinuousLinearMap.blockCLM M))
    _ = ‖ContinuousLinearMap.blockCLM M‖ := mul_one _

end CompressionBridge

/-! ### 3. Unitary `ρ`-Dilations and Class `C_ρ` (`\label{def_crho}`, `\label{eqn:rho_dilation}`) -/

section ClassCRho

/-- A unitary operator `U : K ≃ₗᵢ[ℂ] K` with linear isometry `I : H →ₗᵢ[ℂ] K` is a unitary
`ρ`-dilation of `T : H →L[ℂ] H` when `T ^ n = ρ • ((U ^ n).compression I)` for all `n ≥ 1`
(`\label{def_crho}`). -/
@[expose] def IsUnitaryRhoDilation (ρ : ℝ) {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (T : H →L[ℂ] H) (I : H →ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] K) : Prop :=
  OperatorDilation.IsUnitaryRhoDilation ρ T I U

/-- Definitional unfolding of `IsUnitaryRhoDilation`. -/
theorem isUnitaryRhoDilation_def (ρ : ℝ) {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (T : H →L[ℂ] H) (I : H →ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] K) :
    IsUnitaryRhoDilation ρ T I U = OperatorDilation.IsUnitaryRhoDilation ρ T I U := rfl

/-- Characterization of `IsUnitaryRhoDilation` by positive powers (`n ≥ 1`). -/
@[simp] theorem isUnitaryRhoDilation_iff {ρ : ℝ} {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {T : H →L[ℂ] H} {I : H →ₗᵢ[ℂ] K} {U : K ≃ₗᵢ[ℂ] K} :
    IsUnitaryRhoDilation ρ T I U ↔
      ∀ n : ℕ, 1 ≤ n →
        T ^ n = ρ • ((U.toLinearIsometry.toContinuousLinearMap ^ n).compression
          I.toContinuousLinearMap) :=
  OperatorDilation.isUnitaryRhoDilation_iff

/-- Polynomial identity `(1)` (`\label{eqn:rho_dilation}`): if `(I, U)` is a unitary `ρ`-dilation
of `T`, then `f(T) + (ρ - 1) f(0) I_H = ρ P_H f(U)|_H` for every `f ∈ ℂ[z]`. -/
theorem poly_dilation_eq {ρ : ℝ} {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {T : H →L[ℂ] H} {I : H →ₗᵢ[ℂ] K} {U : K ≃ₗᵢ[ℂ] K}
    (h : IsUnitaryRhoDilation ρ T I U) (f : Polynomial ℂ) :
    Polynomial.aeval T f + (((ρ - 1 : ℝ) : ℂ) * f.eval 0) • (1 : H →L[ℂ] H) =
      ρ • ((Polynomial.aeval U.toLinearIsometry.toContinuousLinearMap f).compression
        I.toContinuousLinearMap) :=
  OperatorDilation.IsUnitaryRhoDilation.poly_dilation h f

/-- Polynomial equivalence in Definition 2.2 (`\label{def_crho}`, `\label{eqn:rho_dilation}`):
`(I, U)` is a unitary `ρ`-dilation of `T` iff `(1)` holds for all `f ∈ ℂ[z]`. -/
theorem isUnitaryRhoDilation_iff_poly_dilation {ρ : ℝ} {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {T : H →L[ℂ] H} {I : H →ₗᵢ[ℂ] K} {U : K ≃ₗᵢ[ℂ] K} :
    IsUnitaryRhoDilation ρ T I U ↔
      ∀ f : Polynomial ℂ,
        Polynomial.aeval T f + (((ρ - 1 : ℝ) : ℂ) * f.eval 0) • (1 : H →L[ℂ] H) =
          ρ • ((Polynomial.aeval U.toLinearIsometry.toContinuousLinearMap f).compression
            I.toContinuousLinearMap) :=
  OperatorDilation.isUnitaryRhoDilation_iff_poly_dilation

/-- Operator `T : H →L[ℂ] H` of Sz.-Nagy–Foiaș class `C_ρ` (`\label{def_crho}`): `0 < ρ` and `T`
admits a unitary `ρ`-dilation. -/
@[expose] def IsClassCRho {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : ℝ) (T : H →L[ℂ] H) : Prop :=
  OperatorDilation.IsClassCRho ρ T

/-- Definitional unfolding of `IsClassCRho`. -/
theorem isClassCRho_def {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : ℝ) (T : H →L[ℂ] H) :
    IsClassCRho ρ T = OperatorDilation.IsClassCRho ρ T := rfl

/-- Simplification characterization of `IsClassCRho`. -/
@[simp] theorem isClassCRho_iff {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : ℝ) (T : H →L[ℂ] H) :
    IsClassCRho ρ T ↔ OperatorDilation.IsClassCRho ρ T := Iff.rfl

/-- Polynomial characterization of class `C_ρ` (`\label{eqn:rho_dilation}`). -/
theorem isClassCRho_iff_poly_dilation {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ρ : ℝ} {T : H →L[ℂ] H} :
    IsClassCRho ρ T ↔
      0 < ρ ∧
        ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
          (I : H →ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] K),
          ∀ f : Polynomial ℂ,
            Polynomial.aeval T f + (((ρ - 1 : ℝ) : ℂ) * f.eval 0) • (1 : H →L[ℂ] H) =
              ρ • ((Polynomial.aeval U.toLinearIsometry.toContinuousLinearMap f).compression
                I.toContinuousLinearMap) :=
  OperatorDilation.isClassCRho_iff_poly_dilation

/-- Sz.-Nagy unitary dilation theorem (Section 1): class `C_1` coincides with contractions
`‖T‖ ≤ 1`. -/
theorem isClassCRho_one_iff_contraction {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} :
    IsClassCRho 1 T ↔ ‖T‖ ≤ 1 :=
  OperatorDilation.isClassCRho_one_iff

end ClassCRho

end Papers.arxiv_2606_02922
