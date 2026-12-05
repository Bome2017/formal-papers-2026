module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongru Li, Zeyan Zhuang, Zixin Wang,
   Hengtao He, Shenghui Song, Jun Zhang, Khaled B. Letaief, "Task-Oriented Precoding for Edge
   Inference over Large-Scale MIMO Systems", arXiv:2607.17877 (v1),
   https://arxiv.org/abs/2607.17877. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17877.OptimizationSCA
public import Papers.arxiv_2607_17877.FixedPointSensitivity
public import PaperLib.Analysis.Matrix.Wirtinger
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Envelope Gradient, Fixed-Point Smoothness, and BCA-SCA Algorithm 2

Formalization of §5 (`rmt_mcr_chapters/05-optimization.tex`, `\eqref{eq:envelope-p-gradient}`,
`\eqref{eq:fp-v-gradient}`, `\eqref{eq: derivative iter Vk}`, `alg:statistical-rmt-mcr2`) of
Hongru Li et al., `arXiv:2607.17877v1`, using standard Lean axioms only.

## Main declarations

* `hasFDerivAt_det_l2`, `hasFDerivAt_re_log_det_l2`: Jacobi log-det derivative (`L2Operator`).
* `mcrStepReceive`, `mcrStepTransmit`, `mcrImplicitMap`, `contDiffAt_mcrImplicitMap`,
  `hasFDerivAt_mcrImplicitMap_snd`, `isInvertible_mcrImplicitMap_snd`,
  `continuousAt_mcrDeltaPair_of_posSemidef_nhds`, `contDiffAt_mcrDeltaPair_of_posSemidef_nhds`,
  `blockDiagPrecoderCLM`, `contDiff_precodedCov`, `continuousAt_mcrDeltaPair_precodedCov`,
  `contDiffAt_mcrDeltaPair_precodedCov`: implicit `C^∞` smoothness without `CFC.sqrt P`.
* `detEquivRateAt`, `detEquivUtilityAt`, `detEquivRateGradMatrix`, `detEquivUtilityGradMatrix`,
  `detEquivUtilityBlockGrad`, `mcrThetaTransmit_mul_blockDeltaMat_isHermitian`,
  `hasFDerivAt_detEquivRateRepaired`, `hasFDerivAt_detEquivRateRepaired_at_fixedPoint`,
  `hasFDerivAt_detEquivRateRepaired_delta`, `hasFDerivAt_detEquivRateRepaired_deltaTilde`,
  `hasFDerivAt_detEquivRateAt`, `conjWirtingerGrad_detEquivRateAt`,
  `conjWirtingerGrad_detEquivRateAt_block`, `hasFDerivAt_detEquivUtilityAt`,
  `conjWirtingerGrad_detEquivUtilityAt`, `conjWirtingerGrad_detEquivUtilityAt_block`:
  envelope theorem and Wirtinger gradients.
* `mcrAlg2Sweep`, `mcrAlg2Iterate`, `mcrAlg2Stop`, `mcrAlg2Iterate_isFeasiblePrecoder`,
  `mcrAlg2Iterate_monotone`, `mcrAlg2Iterate_tendsto_of_bddAbove`,
  `mcrAlg2Iterate_tendsto_of_bddAbove_feasible`, `mcrAlg2Iterate_exists_stop_of_bddAbove`.

## Source correspondence & errata

`rmt_mcr_chapters/05-optimization.tex` (§5, `arXiv:2607.17877v1`). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2607_17877

noncomputable section

open Filter Real Set
open scoped BigOperators ComplexOrder ContDiff Matrix MatrixOrder Topology

/-! ### 1. Determinant and Log-Determinant Derivatives under `L2Operator` -/

section DetBridge
open scoped Matrix.Norms.Operator

private def OpNormMatrix (n : Type*) : Type _ := Matrix n n ℂ

private instance (n : Type*) [Fintype n] : NormedAddCommGroup (OpNormMatrix n) :=
  inferInstanceAs (NormedAddCommGroup (Matrix n n ℂ))

private instance (n : Type*) [Fintype n] : NormedSpace ℝ (OpNormMatrix n) :=
  inferInstanceAs (NormedSpace ℝ (Matrix n n ℂ))

private instance (n : Type*) [Fintype n] : FiniteDimensional ℝ (OpNormMatrix n) :=
  inferInstanceAs (FiniteDimensional ℝ (Matrix n n ℂ))

private lemma hasFDerivAt_det_opNormMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsUnit A.det) :
    HasFDerivAt (Matrix.det : OpNormMatrix n → ℂ)
      (((A.det • ((⟨Matrix.traceLinearMap n ℂ ℂ, continuous_id.matrix_trace⟩ :
        Matrix n n ℂ →L[ℂ] ℂ).comp (ContinuousLinearMap.mul ℂ (Matrix n n ℂ) A⁻¹))).restrictScalars
        ℝ) : Matrix n n ℂ →L[ℝ] ℂ) A :=
  (Matrix.hasFDerivAt_det hA).restrictScalars ℝ

end DetBridge

open scoped Matrix.Norms.L2Operator

/-- Local real normed-algebra instance on square complex matrices under the `ℓ²` operator norm. -/
local instance instOptMatrixNormedAlgebraReal (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

/-- Jacobi's inverse formula for `Matrix.det` under `Matrix.Norms.L2Operator`. -/
theorem hasFDerivAt_det_l2 {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsUnit A.det) :
    HasFDerivAt (Matrix.det : Matrix n n ℂ → ℂ)
      (A.det • ((Matrix.traceCLM n).comp (Matrix.mulLeftCLM A⁻¹))) A := by
  let toOpLin : Matrix n n ℂ →ₗ[ℝ] OpNormMatrix n :=
    { toFun := fun X ↦ X, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let toOp : Matrix n n ℂ →L[ℝ] OpNormMatrix n := ⟨toOpLin, toOpLin.continuous_of_finiteDimensional⟩
  refine ((hasFDerivAt_det_opNormMatrix hA).comp A toOp.hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl)

/-- Real Fréchet derivative of `X ↦ Real.log X.det.re` under `Matrix.Norms.L2Operator`. -/
theorem hasFDerivAt_re_log_det_l2 {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (him : A.det.im = 0) (hre : 0 < A.det.re) :
    HasFDerivAt (fun X : Matrix n n ℂ ↦ Real.log X.det.re)
      (Complex.reCLM.comp ((Matrix.traceCLM n).comp (Matrix.mulLeftCLM A⁻¹))) A := by
  have hdet_ne : A.det ≠ 0 := fun h0 ↦ by rw [h0] at hre; exact absurd hre (by norm_num)
  have hre_det := Complex.reCLM.hasFDerivAt.comp A (hasFDerivAt_det_l2 hdet_ne.isUnit)
  refine ((Real.hasDerivAt_log hre.ne').comp_hasFDerivAt A hre_det).congr_fderiv
    (ContinuousLinearMap.ext fun H ↦ ?_)
  have hA_coe : A.det = (A.det.re : ℂ) := Complex.ext rfl (by simpa using him)
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    Matrix.traceCLM_apply, Matrix.mulLeftCLM_apply, smul_eq_mul]
  have hre_mul : (A.det * (A⁻¹ * H).trace).re = A.det.re * (A⁻¹ * H).trace.re := by
    conv_lhs => rw [hA_coe, Complex.re_ofReal_mul]
  rw [hre_mul, ← mul_assoc, inv_mul_cancel₀ hre.ne', one_mul]

/-! ### 2. Implicit Fixed-Point Residual Map and Smoothness of `(mcrDelta, mcrDeltaTilde)` -/

/-- Receive-side MCR² fixed-point update map sending `δtilde` to `δ`. -/
def mcrStepReceive {K N_r : ℕ} (B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ)
    (N_t : Fin K → ℕ) (σsq : ℝ) (δtilde : Fin K → ℝ) (k : Fin K) : ℝ :=
  (σsq * (N_t k : ℝ))⁻¹ * (B k * mcrThetaReceive B δtilde).trace.re

@[simp]
theorem mcrStepReceive_apply {K N_r : ℕ} (B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ)
    (N_t : Fin K → ℕ) (σsq : ℝ) (δtilde : Fin K → ℝ) (k : Fin K) :
    mcrStepReceive B N_t σsq δtilde k =
      (σsq * (N_t k : ℝ))⁻¹ * (B k * mcrThetaReceive B δtilde).trace.re := by rfl

/-- Transmit-side MCR² fixed-point update map sending `(P, δ)` to `δtilde`. -/
def mcrStepTransmit {K : ℕ} {N_t : Fin K → ℕ}
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ) (σsq : ℝ)
    (P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ) (δ : Fin K → ℝ) (k : Fin K) : ℝ :=
  (σsq * (N_t k : ℝ))⁻¹ * (blockTxCorr T k * P * mcrThetaTransmit T P δ).trace.re

@[simp]
theorem mcrStepTransmit_apply {K : ℕ} {N_t : Fin K → ℕ}
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ) (σsq : ℝ)
    (P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ) (δ : Fin K → ℝ) (k : Fin K) :
    mcrStepTransmit T σsq P δ k =
      (σsq * (N_t k : ℝ))⁻¹ * (blockTxCorr T k * P * mcrThetaTransmit T P δ).trace.re := by rfl

/-- Implicit fixed-point residual map
`F(P, (δ, δtilde)) = (δ - mcrStepReceive B N_t σsq δtilde, δtilde - mcrStepTransmit T σsq P δ)`
directly in `P` without differentiating `CFC.sqrt P`. -/
def mcrImplicitMap {K N_r : ℕ} {N_t : Fin K → ℕ}
    (B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ)
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ) (σsq : ℝ) :
    Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ × ((Fin K → ℝ) × (Fin K → ℝ)) →
      (Fin K → ℝ) × (Fin K → ℝ) :=
  fun q ↦ (q.2.1 - mcrStepReceive B N_t σsq q.2.2, q.2.2 - mcrStepTransmit T σsq q.1 q.2.1)

@[simp]
theorem mcrImplicitMap_apply {K N_r : ℕ} {N_t : Fin K → ℕ}
    (B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ)
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ) (σsq : ℝ)
    (q : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ × ((Fin K → ℝ) × (Fin K → ℝ))) :
    mcrImplicitMap B T σsq q =
      (q.2.1 - mcrStepReceive B N_t σsq q.2.2, q.2.2 - mcrStepTransmit T σsq q.1 q.2.1) := by rfl

/-- Equivalence between `IsMcrFixedPoint` and positive zeros of `mcrImplicitMap`. -/
theorem isMcrFixedPoint_iff_mcrImplicitMap {K N_r : ℕ} {N_t : Fin K → ℕ}
    (B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ)
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)
    (P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ) (σsq : ℝ) (δ δtilde : Fin K → ℝ) :
    IsMcrFixedPoint B T P σsq δ δtilde ↔
      (∀ k, 0 < δ k ∧ 0 < δtilde k) ∧ mcrImplicitMap B T σsq (P, (δ, δtilde)) = 0 := by
  rw [isMcrFixedPoint_iff, mcrImplicitMap_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
    sub_eq_zero, sub_eq_zero]
  simp only [funext_iff]; exact Iff.rfl

private def sumMatrixCLM {K : ℕ} {ι : Type*}
    (Ω : Fin K → Matrix ι ι ℂ) : (Fin K → ℝ) →L[ℝ] Matrix ι ι ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ∑ k : Fin K, (v k : ℂ) • Ω k
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
          Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ext _ _; simp [Complex.real_smul]; ring }

private lemma sumMatrixCLM_apply {K : ℕ} {ι : Type*}
    (Ω : Fin K → Matrix ι ι ℂ) (v : Fin K → ℝ) :
    sumMatrixCLM Ω v = ∑ k : Fin K, (v k : ℂ) • Ω k := rfl

private lemma posDef_one_add_sumMatrix {K : ℕ} {ι : Type*} [DecidableEq ι]
    {Ω : Fin K → Matrix ι ι ℂ} (hΩ : ∀ k, (Ω k).PosSemidef)
    {δ : Fin K → ℝ} (hδ : ∀ k, 0 ≤ δ k) : (1 + ∑ k : Fin K, (δ k : ℂ) • Ω k).PosDef :=
  Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_sum Finset.univ fun k _ ↦ by
    rw [show (δ k : ℂ) • Ω k = δ k • Ω k by ext _ _; simp [Complex.real_smul]]
    exact (hΩ k).smul (hδ k))

private lemma contDiffAt_matrix_inv {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hX : IsUnit X) : ContDiffAt ℝ ⊤ (fun Y : Matrix n n ℂ ↦ Y⁻¹) X := by
  obtain ⟨u, rfl⟩ := hX
  rw [show (fun Y : Matrix n n ℂ ↦ Y⁻¹) = Ring.inverse from
    funext Matrix.nonsing_inv_eq_ringInverse]
  exact contDiffAt_ringInverse ℝ u

private lemma contDiffAt_mcrThetaReceive {K N_r : ℕ}
    {B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ} (hB : ∀ k, (B k).PosSemidef)
    {δtilde₀ : Fin K → ℝ} (hδt : ∀ k, 0 ≤ δtilde₀ k) :
    ContDiffAt ℝ ⊤ (mcrThetaReceive B) δtilde₀ := by
  rw [show mcrThetaReceive B = fun v ↦ (1 + sumMatrixCLM B v)⁻¹ from
    funext fun v ↦ by simp [mcrThetaReceive_def, sumMatrixCLM_apply]]
  exact (contDiffAt_matrix_inv (by
    rw [sumMatrixCLM_apply]; exact (posDef_one_add_sumMatrix hB hδt).isUnit)).comp δtilde₀
    (contDiffAt_const.add (sumMatrixCLM B).contDiff.contDiffAt)

private lemma hasFDerivAt_mcrThetaReceive {K N_r : ℕ}
    {B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ} (hB : ∀ k, (B k).PosSemidef)
    {δtilde₀ : Fin K → ℝ} (hδt : ∀ k, 0 ≤ δtilde₀ k) :
    HasFDerivAt (mcrThetaReceive B)
      ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin N_r) (Fin N_r) ℂ)
        (mcrThetaReceive B δtilde₀) (mcrThetaReceive B δtilde₀)).comp (sumMatrixCLM B))
      δtilde₀ := by
  have hunit : IsUnit (1 + sumMatrixCLM B δtilde₀) := by
    rw [sumMatrixCLM_apply]; exact (posDef_one_add_sumMatrix hB hδt).isUnit
  rw [show mcrThetaReceive B = fun v ↦ (1 + sumMatrixCLM B v)⁻¹ from
    funext fun v ↦ by simp [mcrThetaReceive_def, sumMatrixCLM_apply]]
  simpa only [← mcrThetaReceive_def, sumMatrixCLM_apply] using
    ((sumMatrixCLM B).hasFDerivAt.const_add 1).matrix_inv hunit

private lemma contDiffAt_mcrThetaTransmit {K : ℕ} {N_t : Fin K → ℕ}
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {P₀ : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (hP₀ : P₀.PosSemidef)
    {δ₀ : Fin K → ℝ} (hδ₀ : ∀ k, 0 ≤ δ₀ k) :
    ContDiffAt ℝ ⊤ (fun q : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ × (Fin K → ℝ) ↦
      mcrThetaTransmit T q.1 q.2) (P₀, δ₀) := by
  have hD : ContDiffAt ℝ ⊤ (fun q : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ × (Fin K → ℝ) ↦
      blockDeltaMat T q.2) (P₀, δ₀) := by
    rw [show (fun q : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ × (Fin K → ℝ) ↦
        blockDeltaMat T q.2) = fun q ↦ sumMatrixCLM (blockTxCorr T) q.2 from
      funext fun q ↦ by simp [blockDeltaMat_eq_sum_blockTxCorr, sumMatrixCLM_apply]]
    exact (sumMatrixCLM (blockTxCorr T)).contDiff.contDiffAt.comp (P₀, δ₀) contDiffAt_snd
  have hmul : ContDiffAt ℝ ⊤ (fun q : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ × (Fin K → ℝ) ↦
      1 + blockDeltaMat T q.2 * q.1) (P₀, δ₀) :=
    contDiffAt_const.add
      (Matrix.isBoundedBilinearMap_matrix_mul.contDiff.contDiffAt.comp (P₀, δ₀)
        (hD.prodMk contDiffAt_fst))
  rw [show (fun q : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ × (Fin K → ℝ) ↦
      mcrThetaTransmit T q.1 q.2) = (fun Y ↦ Y⁻¹) ∘ fun q ↦ 1 + blockDeltaMat T q.2 * q.1 from
    funext fun q ↦ by rw [mcrThetaTransmit_def]; rfl]
  exact (contDiffAt_matrix_inv (isUnit_one_add_blockDelta_mul hT hP₀ hδ₀)).comp (P₀, δ₀) hmul

private lemma hasFDerivAt_mcrThetaTransmit_delta {K : ℕ} {N_t : Fin K → ℕ}
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {P₀ : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (hP₀ : P₀.PosSemidef)
    {δ₀ : Fin K → ℝ} (hδ₀ : ∀ k, 0 ≤ δ₀ k) :
    HasFDerivAt (mcrThetaTransmit T P₀)
      ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ)
        (mcrThetaTransmit T P₀ δ₀) (mcrThetaTransmit T P₀ δ₀)).comp
        ((Matrix.mulRightCLM P₀).comp (sumMatrixCLM (blockTxCorr T)))) δ₀ := by
  have hlin : HasFDerivAt (fun v : Fin K → ℝ ↦ 1 + blockDeltaMat T v * P₀)
      ((Matrix.mulRightCLM P₀).comp (sumMatrixCLM (blockTxCorr T))) δ₀ := by
    rw [show (fun v : Fin K → ℝ ↦ 1 + blockDeltaMat T v * P₀) =
        fun v ↦ 1 + (Matrix.mulRightCLM P₀) (sumMatrixCLM (blockTxCorr T) v) from by
      ext v i j
      rw [Matrix.mulRightCLM_apply, sumMatrixCLM_apply, blockDeltaMat_eq_sum_blockTxCorr]]
    exact ((Matrix.mulRightCLM P₀).comp (sumMatrixCLM (blockTxCorr T))).hasFDerivAt.const_add 1
  rw [show mcrThetaTransmit T P₀ = fun v ↦ (1 + blockDeltaMat T v * P₀)⁻¹ from
    funext fun v ↦ by rw [mcrThetaTransmit_def]]
  simpa only [← mcrThetaTransmit_def] using
    hlin.matrix_inv (isUnit_one_add_blockDelta_mul hT hP₀ hδ₀)

/-- Joint `C^∞` smoothness of `mcrImplicitMap` at `(P₀, (δ₀, δtilde₀))` with `P₀.PosSemidef` and
`0 ≤ δ₀, δtilde₀`, without differentiating `CFC.sqrt P`. -/
theorem contDiffAt_mcrImplicitMap {K N_r : ℕ} {N_t : Fin K → ℕ}
    {B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ} (hB : ∀ k, (B k).PosSemidef)
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    (σsq : ℝ) {P₀ : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (hP₀ : P₀.PosSemidef)
    {δ₀ δtilde₀ : Fin K → ℝ} (hδ₀ : ∀ k, 0 ≤ δ₀ k) (hδt₀ : ∀ k, 0 ≤ δtilde₀ k) :
    ContDiffAt ℝ ⊤ (mcrImplicitMap B T σsq) (P₀, (δ₀, δtilde₀)) := by
  let u₀ := (P₀, (δ₀, δtilde₀))
  have hr : ContDiffAt ℝ ⊤ (mcrStepReceive B N_t σsq) δtilde₀ := by
    rw [contDiffAt_pi]; intro k
    let L : Matrix (Fin N_r) (Fin N_r) ℂ →L[ℝ] ℝ :=
      Complex.reCLM.comp ((Matrix.traceCLM (Fin N_r)).comp (Matrix.mulLeftCLM (B k)))
    exact contDiffAt_const.mul
      (L.contDiff.contDiffAt.comp δtilde₀ (contDiffAt_mcrThetaReceive hB hδt₀))
  have ht : ContDiffAt ℝ ⊤ (fun q : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ × (Fin K → ℝ) ↦
      mcrStepTransmit T σsq q.1 q.2) (P₀, δ₀) := by
    rw [contDiffAt_pi]; intro k
    have h1 := ((Matrix.mulLeftCLM (blockTxCorr T k)).contDiff.contDiffAt.comp (P₀, δ₀)
      contDiffAt_fst).prodMk (contDiffAt_mcrThetaTransmit hT hP₀ hδ₀)
    exact contDiffAt_const.mul ((Complex.reCLM.comp (Matrix.traceCLM
      (TxIdx K N_t))).contDiff.contDiffAt.comp (P₀, δ₀)
      (Matrix.isBoundedBilinearMap_matrix_mul.contDiff.contDiffAt.comp (P₀, δ₀) h1))
  exact ((contDiffAt_fst.comp u₀ contDiffAt_snd).sub
    (hr.comp u₀ (contDiffAt_snd.comp u₀ contDiffAt_snd))).prodMk
    ((contDiffAt_snd.comp u₀ contDiffAt_snd).sub
      (ht.comp u₀ (contDiffAt_fst.prodMk (contDiffAt_fst.comp u₀ contDiffAt_snd))))

private lemma trace_mcrOmegaTilde_coupling_eq {K : ℕ} {N_t : Fin K → ℕ}
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (hP : P.PosSemidef)
    {δ : Fin K → ℝ} (hδ : ∀ k, 0 ≤ δ k) (k l : Fin K) :
    (mcrOmegaTilde T P k * (1 + ∑ m : Fin K, (δ m : ℂ) • mcrOmegaTilde T P m)⁻¹ *
      mcrOmegaTilde T P l * (1 + ∑ m : Fin K, (δ m : ℂ) • mcrOmegaTilde T P m)⁻¹).trace =
      (blockTxCorr T k * P * mcrThetaTransmit T P δ *
        blockTxCorr T l * P * mcrThetaTransmit T P δ).trace := by
  let S := CFC.sqrt P
  have hSsq : S * S = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  let A := 1 + blockDeltaMat T δ * P
  let Bmat := 1 + ∑ m : Fin K, (δ m : ℂ) • mcrOmegaTilde T P m
  have hX : ∑ m : Fin K, (δ m : ℂ) • mcrOmegaTilde T P m = S * blockDeltaMat T δ * S := by
    simp only [S, mcrOmegaTilde_def, blockDeltaMat_eq_sum_blockTxCorr, Finset.mul_sum,
      Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hSAB : S * A = Bmat * S := by
    simp only [A, Bmat, hX, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hSsq,
      Matrix.mul_assoc]
  have hAu := (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_one_add_blockDelta_mul hT hP hδ)
  have hBu := (Matrix.isUnit_iff_isUnit_det Bmat).mp
    (posDef_one_add_sumMatrix (fun m ↦ mcrOmegaTilde_posSemidef hT hP m) hδ).isUnit
  have hinvS : Bmat⁻¹ * S = S * A⁻¹ := calc
    Bmat⁻¹ * S = Bmat⁻¹ * (S * A) * A⁻¹ := by
      simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv A hAu, Matrix.mul_one]
    _ = (Bmat⁻¹ * Bmat) * S * A⁻¹ := by rw [hSAB]; simp only [Matrix.mul_assoc]
    _ = S * A⁻¹ := by rw [Matrix.nonsing_inv_mul Bmat hBu, Matrix.one_mul]
  calc (mcrOmegaTilde T P k * Bmat⁻¹ * mcrOmegaTilde T P l * Bmat⁻¹).trace
      = (S * (blockTxCorr T k * S * Bmat⁻¹ * S * blockTxCorr T l * S * Bmat⁻¹)).trace := by
          simp only [mcrOmegaTilde_def, S, Matrix.mul_assoc]
    _ = ((blockTxCorr T k * S * Bmat⁻¹ * S * blockTxCorr T l * S * Bmat⁻¹) * S).trace :=
          Matrix.trace_mul_comm _ _
    _ = ((blockTxCorr T k * S) * (Bmat⁻¹ * S) * (blockTxCorr T l * S) * (Bmat⁻¹ * S)).trace := by
          simp only [Matrix.mul_assoc]
    _ = (blockTxCorr T k * P * mcrThetaTransmit T P δ *
          blockTxCorr T l * P * mcrThetaTransmit T P δ).trace := by
          rw [hinvS]; simp only [Matrix.mul_assoc, mcrThetaTransmit_def]
          rw [← Matrix.mul_assoc S S, hSsq, ← Matrix.mul_assoc S S, hSsq]

private lemma neg_smul_resolventCoupling_mulVec {K : ℕ} {ι : Type*} [Fintype ι]
    (Ω : Fin K → Matrix ι ι ℂ) (N_t : Fin K → ℕ) (Θ Θ_unit : Matrix ι ι ℂ)
    {σsq : ℝ} (hσ : 0 < σsq) (hΘ : Θ = ((σsq⁻¹ : ℝ) : ℂ) • Θ_unit) (u : Fin K → ℝ) (k : Fin K) :
    ((-σsq) • (resolventCoupling Ω N_t Θ Θ *ᵥ u)) k =
      -((σsq * (N_t k : ℝ))⁻¹ * ∑ l : Fin K, u l * (Ω k * Θ_unit * Ω l * Θ_unit).trace.re) := by
  classical
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, resolventCoupling_apply, hΘ,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.re_ofReal_mul]
  have hterm : ∀ l : Fin K,
      (N_t k : ℝ)⁻¹ * (σsq⁻¹ * (σsq⁻¹ * (Ω k * Θ_unit * Ω l * Θ_unit).trace.re)) * u l =
        σsq⁻¹ * ((σsq * (N_t k : ℝ))⁻¹ * (u l * (Ω k * Θ_unit * Ω l * Θ_unit).trace.re)) :=
    fun l ↦ by rw [mul_inv]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← mul_assoc, neg_mul, mul_inv_cancel₀ hσ.ne', neg_one_mul]

/-- Exact identification of the partial Fréchet derivative of `mcrImplicitMap` wrt `(δ, δtilde)`
with `resolventBlockJacobianCLM (-σsq) Γ Γtilde` via cyclic `CFC.sqrt P₀` similarity. -/
theorem hasFDerivAt_mcrImplicitMap_snd {K N_r : ℕ} {N_t : Fin K → ℕ}
    {B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ} (hB : ∀ k, (B k).PosSemidef)
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {P₀ : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (hP₀ : P₀.PosSemidef)
    {σsq : ℝ} (hσ : 0 < σsq) {δ₀ δtilde₀ : Fin K → ℝ}
    (hδ₀ : ∀ k, 0 ≤ δ₀ k) (hδt₀ : ∀ k, 0 ≤ δtilde₀ k) :
    let Θ := thetaReceive B (-σsq) δtilde₀
    let Θtilde := thetaTransmit (mcrOmegaTilde T P₀) (-σsq) δ₀
    let Γ := resolventCoupling B N_t Θ Θ
    let Γtilde := resolventCoupling (mcrOmegaTilde T P₀) N_t Θtilde Θtilde
    HasFDerivAt (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ mcrImplicitMap B T σsq (P₀, p))
      (resolventBlockJacobianCLM (-σsq) Γ Γtilde) (δ₀, δtilde₀) := by
  intro Θ Θtilde Γ Γtilde
  let Lr (k : Fin K) : Matrix (Fin N_r) (Fin N_r) ℂ →L[ℝ] ℝ :=
    ((σsq * (N_t k : ℝ))⁻¹ • Complex.reCLM).comp
      ((Matrix.traceCLM (Fin N_r)).comp (Matrix.mulLeftCLM (B k)))
  let Dr := (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin N_r) (Fin N_r) ℂ)
    (mcrThetaReceive B δtilde₀) (mcrThetaReceive B δtilde₀)).comp (sumMatrixCLM B)
  let Lt (k : Fin K) : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ →L[ℝ] ℝ :=
    ((σsq * (N_t k : ℝ))⁻¹ • Complex.reCLM).comp
      ((Matrix.traceCLM (TxIdx K N_t)).comp (Matrix.mulLeftCLM (blockTxCorr T k * P₀)))
  let Dt := (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ)
    (mcrThetaTransmit T P₀ δ₀) (mcrThetaTransmit T P₀ δ₀)).comp
      ((Matrix.mulRightCLM P₀).comp (sumMatrixCLM (blockTxCorr T)))
  have hr_pi : HasFDerivAt (mcrStepReceive B N_t σsq)
      (ContinuousLinearMap.pi fun k ↦ (Lr k).comp Dr) δtilde₀ := by
    rw [hasFDerivAt_pi]; intro k
    rw [show (fun v ↦ mcrStepReceive B N_t σsq v k) = fun v ↦ Lr k (mcrThetaReceive B v) from
      funext fun v ↦ by simp [Lr, smul_eq_mul]]
    exact (Lr k).hasFDerivAt.comp δtilde₀ (hasFDerivAt_mcrThetaReceive hB hδt₀)
  have ht_pi : HasFDerivAt (mcrStepTransmit T σsq P₀)
      (ContinuousLinearMap.pi fun k ↦ (Lt k).comp Dt) δ₀ := by
    rw [hasFDerivAt_pi]; intro k
    rw [show (fun v ↦ mcrStepTransmit T σsq P₀ v k) = fun v ↦ Lt k (mcrThetaTransmit T P₀ v) from
      funext fun v ↦ by simp [Lt, smul_eq_mul, Matrix.mul_assoc]]
    exact (Lt k).hasFDerivAt.comp δ₀ (hasFDerivAt_mcrThetaTransmit_delta hT hP₀ hδ₀)
  have h1 := (ContinuousLinearMap.fst ℝ (Fin K → ℝ) (Fin K → ℝ)).hasFDerivAt.sub
    (hr_pi.comp (δ₀, δtilde₀) (ContinuousLinearMap.snd ℝ (Fin K → ℝ) (Fin K → ℝ)).hasFDerivAt)
  have h2 := (ContinuousLinearMap.snd ℝ (Fin K → ℝ) (Fin K → ℝ)).hasFDerivAt.sub
    (ht_pi.comp (δ₀, δtilde₀) (ContinuousLinearMap.fst ℝ (Fin K → ℝ) (Fin K → ℝ)).hasFDerivAt)
  refine (h1.prodMk h2).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨u, utilde⟩ ↦ Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_))
  · have hΓ := neg_smul_resolventCoupling_mulVec B N_t Θ (mcrThetaReceive B δtilde₀) hσ
      (by simp only [Θ, thetaReceive_def, mcrThetaReceive_def]; congr 1; push_cast; ring) utilde k
    simp only [Finset.mul_sum, Matrix.mul_assoc] at hΓ
    simp only [resolventBlockJacobianCLM_apply, ContinuousLinearMap.prod_apply, sub_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Pi.sub_apply]
    congr 1
    simp only [Lr, Dr, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply, smul_apply,
      Complex.reCLM_apply, Matrix.traceCLM_apply, Matrix.mulLeftCLM_apply, neg_apply,
      ContinuousLinearMap.mulLeftRight_apply, sumMatrixCLM_apply, ContinuousLinearMap.coe_snd',
      smul_eq_mul, Matrix.trace_neg, Complex.neg_re, mul_neg, Finset.mul_sum, Finset.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum,
      Complex.re_ofReal_mul, Matrix.mul_assoc]
    rw [← hΓ, Pi.smul_apply, smul_eq_mul]
  · have hΓt := neg_smul_resolventCoupling_mulVec (mcrOmegaTilde T P₀) N_t Θtilde
      (1 + ∑ m : Fin K, (δ₀ m : ℂ) • mcrOmegaTilde T P₀ m)⁻¹ hσ
      (by simp only [Θtilde, thetaTransmit_def]; congr 1; push_cast; ring) u k
    simp_rw [trace_mcrOmegaTilde_coupling_eq hT hP₀ hδ₀ k] at hΓt
    simp only [Finset.mul_sum, Matrix.mul_assoc] at hΓt
    simp only [resolventBlockJacobianCLM_apply, ContinuousLinearMap.prod_apply, sub_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Pi.sub_apply]
    congr 1
    simp only [Lt, Dt, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply, smul_apply,
      Complex.reCLM_apply, Matrix.traceCLM_apply, Matrix.mulLeftCLM_apply,
      Matrix.mulRightCLM_apply, neg_apply, ContinuousLinearMap.mulLeftRight_apply,
      sumMatrixCLM_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, Matrix.trace_neg,
      Complex.neg_re, mul_neg, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, Complex.re_ofReal_mul, Matrix.mul_assoc]
    rw [← hΓt, Pi.smul_apply, smul_eq_mul]

/-- Invertibility of the partial Jacobian `fderiv ℝ (mcrImplicitMap B T σsq) u₀ ∘L inr` at any
fixed-point solution `(P₀, (δ₀, δtilde₀))`. -/
theorem isInvertible_mcrImplicitMap_snd {K N_r : ℕ} {N_t : Fin K → ℕ}
    {B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ}
    (hB : ∀ k, (B k).PosSemidef) (hB_tr : ∀ k, 0 < (B k).trace.re)
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {P₀ : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (hP₀ : P₀.PosSemidef)
    (hTP_tr : ∀ k, 0 < (blockTxCorr T k * P₀).trace.re)
    (hNt : ∀ k, 0 < N_t k) {σsq : ℝ} (hσ : 0 < σsq) {δ₀ δtilde₀ : Fin K → ℝ}
    (hfp : IsMcrFixedPoint B T P₀ σsq δ₀ δtilde₀) :
    (fderiv ℝ (mcrImplicitMap B T σsq) (P₀, (δ₀, δtilde₀)) ∘L
      ContinuousLinearMap.inr ℝ (Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ)
        ((Fin K → ℝ) × (Fin K → ℝ))).IsInvertible := by
  have hpos := ((isMcrFixedPoint_iff B T P₀ σsq δ₀ δtilde₀).mp hfp).1
  have hdiff := (contDiffAt_mcrImplicitMap hB hT σsq hP₀
    (fun k ↦ (hpos k).1.le) (fun k ↦ (hpos k).2.le)).differentiableAt (by simp)
  have hin : HasFDerivAt (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ (P₀, p))
      (ContinuousLinearMap.inr ℝ (Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ)
        ((Fin K → ℝ) × (Fin K → ℝ))) (δ₀, δtilde₀) :=
    (hasFDerivAt_const P₀ (δ₀, δtilde₀)).prodMk (hasFDerivAt_id (δ₀, δtilde₀))
  rw [(hdiff.hasFDerivAt.comp (δ₀, δtilde₀) hin).unique (hasFDerivAt_mcrImplicitMap_snd hB hT hP₀ hσ
    (fun k ↦ (hpos k).1.le) (fun k ↦ (hpos k).2.le))]
  exact isInvertible_resolventBlockJacobian hB hB_tr (fun k ↦ mcrOmegaTilde_posSemidef hT hP₀ k)
    (fun k ↦ (trace_mcrOmegaTilde_re T hP₀ k).symm ▸ hTP_tr k) hNt (neg_lt_zero.mpr hσ)
    ((isMcrFixedPoint_iff_isResolventFixedPoint B hT hP₀ hσ δ₀ δtilde₀).mp hfp)

private lemma norm_selectionMatrix_le_one {K : ℕ} (N_t : Fin K → ℕ) (k : Fin K) :
    ‖selectionMatrix N_t k‖ ≤ 1 := by
  have hsq : ‖selectionMatrix N_t k‖ * ‖selectionMatrix N_t k‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose (selectionMatrix N_t k),
      ← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_conjTranspose,
      selectionMatrix_mul_conjTranspose_self]
    exact Matrix.l2_opNorm_one_le
  by_contra! hgt; nlinarith [norm_nonneg (selectionMatrix N_t k)]

private lemma norm_mcrOmegaTilde_le {K : ℕ} {N_t : Fin K → ℕ}
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)
    {P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (hP : P.PosSemidef) (k : Fin K) :
    ‖mcrOmegaTilde T P k‖ ≤ ‖T k‖ * ‖P‖ := by
  have h1 := norm_selectionMatrix_le_one N_t k
  have h2 : ‖(selectionMatrix N_t k)ᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hbk : ‖blockTxCorr T k‖ ≤ ‖T k‖ := by
    rw [blockTxCorr_def]
    calc ‖(selectionMatrix N_t k)ᴴ * T k * selectionMatrix N_t k‖
        ≤ ‖(selectionMatrix N_t k)ᴴ‖ * ‖T k‖ * ‖selectionMatrix N_t k‖ :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ 1 * ‖T k‖ * 1 := mul_le_mul (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) h1
          (norm_nonneg _) (by positivity)
      _ = ‖T k‖ := by ring
  have hS : ‖CFC.sqrt P‖ * ‖CFC.sqrt P‖ = ‖P‖ := by
    have hSh : (CFC.sqrt P)ᴴ = CFC.sqrt P :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hSh, CFC.sqrt_mul_sqrt_self P hP.nonneg]
  rw [mcrOmegaTilde_def]
  calc ‖CFC.sqrt P * blockTxCorr T k * CFC.sqrt P‖
      ≤ ‖CFC.sqrt P‖ * ‖blockTxCorr T k‖ * ‖CFC.sqrt P‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ = ‖blockTxCorr T k‖ * (‖CFC.sqrt P‖ * ‖CFC.sqrt P‖) := by ring
    _ ≤ ‖T k‖ * ‖P‖ := by rw [hS]; exact mul_le_mul_of_nonneg_right hbk (norm_nonneg _)

private lemma exists_unif_box_mcrDeltaPair {K N_r : ℕ} [NeZero K] {N_t : Fin K → ℕ}
    {B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ}
    (hB : ∀ k, (B k).PosSemidef) (hB_tr : ∀ k, 0 < (B k).trace.re)
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    (hNt : ∀ k, 0 < N_t k) {σsq : ℝ} (hσ : 0 < σsq)
    {m₀ M₀ R₀ : ℝ} (hm₀ : 0 < m₀) (hR₀ : 0 ≤ R₀) :
    ∃ L₀ U₀ : ℝ, 0 < L₀ ∧ ∀ {P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ},
      P.PosSemidef → ‖P‖ ≤ R₀ →
      (∀ k, m₀ ≤ (blockTxCorr T k * P).trace.re ∧ (blockTxCorr T k * P).trace.re ≤ M₀) →
      ∀ k, mcrDelta B T P σsq k ∈ Icc L₀ U₀ ∧ mcrDeltaTilde B T P σsq k ∈ Icc L₀ U₀ := by
  let U₀ : ℝ := max
    (Finset.univ.sup' Finset.univ_nonempty fun k ↦ (σsq * (N_t k : ℝ))⁻¹ * (B k).trace.re)
    (Finset.univ.sup' Finset.univ_nonempty fun k ↦ (σsq * (N_t k : ℝ))⁻¹ * M₀)
  let αr₀ : ℝ := 1 + U₀ * ∑ l : Fin K, ‖B l‖
  let αt₀ : ℝ := 1 + U₀ * ∑ l : Fin K, ‖T l‖ * R₀
  let L₀ : ℝ := min
    (Finset.univ.inf' Finset.univ_nonempty fun k ↦ (σsq * αr₀ * (N_t k : ℝ))⁻¹ * (B k).trace.re)
    (Finset.univ.inf' Finset.univ_nonempty fun k ↦ (σsq * αt₀ * (N_t k : ℝ))⁻¹ * m₀)
  have hU₀ : 0 < U₀ := lt_of_lt_of_le ((mul_pos (inv_pos.mpr (mul_pos hσ
    (Nat.cast_pos.mpr (hNt 0)))) (hB_tr 0)).trans_le (Finset.le_sup'
      (f := fun k ↦ (σsq * (N_t k : ℝ))⁻¹ * (B k).trace.re) (Finset.mem_univ 0)))
    (le_max_left _ _)
  have hsumB : 0 ≤ ∑ l : Fin K, ‖B l‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hsumT : 0 ≤ ∑ l : Fin K, ‖T l‖ * R₀ :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) hR₀
  have hαr₀ : 0 < αr₀ := by dsimp only [αr₀]; linarith [mul_nonneg hU₀.le hsumB]
  have hαt₀ : 0 < αt₀ := by dsimp only [αt₀]; linarith [mul_nonneg hU₀.le hsumT]
  refine ⟨L₀, U₀, lt_min ((Finset.lt_inf'_iff _).mpr fun k _ ↦ mul_pos (inv_pos.mpr
    (mul_pos (mul_pos hσ hαr₀) (Nat.cast_pos.mpr (hNt k)))) (hB_tr k))
    ((Finset.lt_inf'_iff _).mpr fun k _ ↦ mul_pos (inv_pos.mpr
      (mul_pos (mul_pos hσ hαt₀) (Nat.cast_pos.mpr (hNt k)))) hm₀), fun {P} hP hPR hPtr k ↦ ?_⟩
  have hxb := resolventDelta_mem_box hB hB_tr (fun l ↦ mcrOmegaTilde_posSemidef hT hP l)
    (fun l ↦ by rw [trace_mcrOmegaTilde_re T hP l]; exact lt_of_lt_of_le hm₀ (hPtr l).1)
    hNt (neg_lt_zero.mpr hσ) k
  set Ub := resolventUpperBound B (mcrOmegaTilde T P) N_t (-σsq)
  have hU_le : Ub ≤ U₀ := by
    dsimp only [Ub]; rw [resolventUpperBound_def]
    refine max_le (le_trans (Finset.sup'_le _ _ fun l _ ↦ ?_) (le_max_left _ _))
        (le_trans (Finset.sup'_le _ _ fun l _ ↦ ?_) (le_max_right _ _))
    · rw [neg_neg]; exact Finset.le_sup' (f := fun j ↦ (σsq * (N_t j : ℝ))⁻¹ * (B j).trace.re)
        (Finset.mem_univ l)
    · rw [neg_neg, trace_mcrOmegaTilde_re T hP l]
      exact (mul_le_mul_of_nonneg_left (hPtr l).2 (inv_nonneg.mpr (mul_nonneg hσ.le
        (Nat.cast_nonneg _)))).trans (Finset.le_sup' (f := fun j ↦ (σsq * (N_t j : ℝ))⁻¹ * M₀)
        (Finset.mem_univ l))
  have hL_le : L₀ ≤ resolventLowerBound B (mcrOmegaTilde T P) N_t (-σsq) := by
    have hUb_pos : 0 < Ub := resolventUpperBound_pos hB_tr hNt (neg_lt_zero.mpr hσ)
    have hαr_le : 1 + Ub * ∑ l : Fin K, ‖B l‖ ≤ αr₀ :=
      add_le_add_right (mul_le_mul_of_nonneg_right hU_le hsumB) 1
    have hαt_le : 1 + Ub * ∑ l : Fin K, ‖mcrOmegaTilde T P l‖ ≤ αt₀ := add_le_add_right
      (mul_le_mul hU_le (Finset.sum_le_sum fun l _ ↦ (norm_mcrOmegaTilde_le T hP l).trans
        (mul_le_mul_of_nonneg_left hPR (norm_nonneg _)))
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hU₀.le) 1
    have hαr_pos : 0 < 1 + Ub * ∑ l : Fin K, ‖B l‖ := by linarith [mul_nonneg hUb_pos.le hsumB]
    have hαt_pos : 0 < 1 + Ub * ∑ l : Fin K, ‖mcrOmegaTilde T P l‖ := by
      have hsum_nn : 0 ≤ ∑ l : Fin K, ‖mcrOmegaTilde T P l‖ :=
        Finset.sum_nonneg fun l _ ↦ norm_nonneg (mcrOmegaTilde T P l)
      linarith [mul_nonneg hUb_pos.le hsum_nn]
    rw [resolventLowerBound_def]
    refine le_min ?_ ?_ <;> rw [Finset.le_inf'_iff] <;> intro l _
    · refine (min_le_left _ _).trans ((Finset.inf'_le _ (Finset.mem_univ l)).trans ?_)
      rw [neg_neg]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos (mul_pos hσ hαr_pos)
        (Nat.cast_pos.mpr (hNt l))) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        hαr_le hσ.le) (Nat.cast_nonneg _))) (hB_tr l).le
    · refine (min_le_right _ _).trans ((Finset.inf'_le _ (Finset.mem_univ l)).trans ?_)
      rw [neg_neg, trace_mcrOmegaTilde_re T hP l]
      exact mul_le_mul (inv_anti₀ (mul_pos (mul_pos hσ hαt_pos) (Nat.cast_pos.mpr (hNt l)))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hαt_le hσ.le)
        (Nat.cast_nonneg _))) (hPtr l).1 hm₀.le (inv_nonneg.mpr (by positivity))
  rw [mcrDelta_def, mcrDeltaTilde_def]
  exact ⟨⟨hL_le.trans hxb.1.1, hxb.1.2.trans hU_le⟩, ⟨hL_le.trans hxb.2.1, hxb.2.2.trans hU_le⟩⟩

/-- Continuity of `x ↦ (mcrDelta B T (P x) σsq, mcrDeltaTilde B T (P x) σsq)` at `x₀` whenever
`P` is continuous at `x₀`, locally PSD around `x₀`, and `0 < Re Tr(𝒯_k P(x₀))`. -/
theorem continuousAt_mcrDeltaPair_of_posSemidef_nhds {E : Type*}
    [NormedAddCommGroup E] {K N_r : ℕ} [NeZero K] {N_t : Fin K → ℕ}
    {B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ}
    (hB : ∀ k, (B k).PosSemidef) (hB_tr : ∀ k, 0 < (B k).trace.re)
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    (hNt : ∀ k, 0 < N_t k) {σsq : ℝ} (hσ : 0 < σsq)
    {P : E → Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} {x₀ : E}
    (hP_cont : ContinuousAt P x₀) (hP_psd : ∀ᶠ x in 𝓝 x₀, (P x).PosSemidef)
    (hTP_tr : ∀ k, 0 < (blockTxCorr T k * P x₀).trace.re) :
    ContinuousAt (fun x ↦ (mcrDelta B T (P x) σsq, mcrDeltaTilde B T (P x) σsq)) x₀ := by
  let q : E → (Fin K → ℝ) × (Fin K → ℝ) :=
    fun x ↦ (mcrDelta B T (P x) σsq, mcrDeltaTilde B T (P x) σsq)
  let tr0 : Fin K → ℝ := fun k ↦ (blockTxCorr T k * P x₀).trace.re
  let m₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty tr0
  let M₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty tr0 + 1
  let R₀ : ℝ := ‖P x₀‖ + 1
  have hm₀ : 0 < m₀ := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hTP_tr k
  let s : Set E := {x | (P x).PosSemidef ∧ ‖P x‖ ≤ R₀ ∧
    ∀ k, m₀ / 2 ≤ (blockTxCorr T k * P x).trace.re ∧ (blockTxCorr T k * P x).trace.re ≤ M₀}
  have hs_nhds : s ∈ 𝓝 x₀ := by
    refine hP_psd.and ((hP_cont.norm.eventually (Iic_mem_nhds (by dsimp [R₀]; linarith))).and
      (Filter.eventually_all.mpr fun k ↦ ?_))
    let L : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ →L[ℝ] ℝ := Complex.reCLM.comp
      ((Matrix.traceCLM (TxIdx K N_t)).comp (Matrix.mulLeftCLM (blockTxCorr T k)))
    exact (L.continuous.continuousAt.comp hP_cont).eventually (Icc_mem_nhds
      (lt_of_lt_of_le (by linarith) (Finset.inf'_le tr0 (Finset.mem_univ k)))
      (lt_of_le_of_lt (Finset.le_sup' tr0 (Finset.mem_univ k)) (lt_add_one _)))
  obtain ⟨L₀, U₀, hL₀_pos, hbox⟩ := exists_unif_box_mcrDeltaPair hB hB_tr hT hNt hσ
    (half_pos hm₀) (by dsimp [R₀]; positivity : 0 ≤ R₀)
  let Kbox : Set ((Fin K → ℝ) × (Fin K → ℝ)) :=
    (Set.pi Set.univ fun _ ↦ Icc L₀ U₀) ×ˢ (Set.pi Set.univ fun _ ↦ Icc L₀ U₀)
  have hK_cpt : IsCompact Kbox :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  rw [ContinuousAt, Metric.tendsto_nhds]
  by_contra! hnc
  rcases hnc with ⟨ε, hε, hfreq⟩
  have hex : ∀ n : ℕ, ∃ x ∈ s, dist x x₀ < ((n + 1 : ℝ))⁻¹ ∧ ε ≤ dist (q x) (q x₀) := fun n ↦ by
    have hnb : Metric.ball x₀ ((n + 1 : ℝ)⁻¹) ∩ s ∈ 𝓝 x₀ :=
      Filter.inter_mem (Metric.ball_mem_nhds x₀ (by positivity)) hs_nhds
    obtain ⟨x, hx_far, hx_mem⟩ := (hfreq.and_eventually hnb).exists
    exact ⟨x, hx_mem.2, hx_mem.1, hx_far⟩
  choose seq hseq_mem hseq_dist hseq_far using hex
  have hseq_K : ∀ n, q (seq n) ∈ Kbox := fun n ↦
    ⟨fun k _ ↦ (hbox (hseq_mem n).1 (hseq_mem n).2.1 (hseq_mem n).2.2 k).1,
     fun k _ ↦ (hbox (hseq_mem n).1 (hseq_mem n).2.1 (hseq_mem n).2.2 k).2⟩
  obtain ⟨qstar, hq_mem, φ, hφ, htend_q⟩ := hK_cpt.tendsto_subseq hseq_K
  have htend_seq : Tendsto (seq ∘ φ) atTop (𝓝 x₀) := by
    rw [Metric.tendsto_nhds]; intro δ hδ; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    rw [eventually_atTop]
    refine ⟨N, fun n hn ↦ (hseq_dist (φ n)).trans (lt_of_le_of_lt ?_ hN)⟩
    rw [one_div]
    exact inv_anti₀ (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (hn.trans (hφ.id_le n)) 1)
  have hcont_F : ContinuousAt (mcrImplicitMap B T σsq) (P x₀, qstar) :=
    (contDiffAt_mcrImplicitMap hB hT σsq hP_psd.self_of_nhds
      (fun k ↦ hL₀_pos.le.trans (hq_mem.1 k trivial).1)
      (fun k ↦ hL₀_pos.le.trans (hq_mem.2 k trivial).1)).continuousAt
  have hF_zero : ∀ n, mcrImplicitMap B T σsq (P (seq (φ n)), q (seq (φ n))) = 0 := fun n ↦
    ((isMcrFixedPoint_iff_mcrImplicitMap B T _ σsq _ _).mp (isMcrFixedPoint_mcrDelta hB hB_tr hT
      (hseq_mem (φ n)).1 (fun k ↦ by linarith [((hseq_mem (φ n)).2.2 k).1]) hNt hσ)).2
  have hlim_F : mcrImplicitMap B T σsq (P x₀, qstar) = 0 := (tendsto_nhds_unique
    ((tendsto_const_nhds (x := (0 : (Fin K → ℝ) × (Fin K → ℝ)))).congr fun n ↦ (hF_zero n).symm)
    (hcont_F.tendsto.comp ((hP_cont.tendsto.comp htend_seq).prodMk_nhds htend_q))).symm
  have hq_fp : IsMcrFixedPoint B T (P x₀) σsq qstar.1 qstar.2 :=
    (isMcrFixedPoint_iff_mcrImplicitMap B T (P x₀) σsq qstar.1 qstar.2).mpr
      ⟨fun k ↦ ⟨lt_of_lt_of_le hL₀_pos (hq_mem.1 k trivial).1,
        lt_of_lt_of_le hL₀_pos (hq_mem.2 k trivial).1⟩, hlim_F⟩
  obtain ⟨hq1, hq2⟩ := eq_mcrDelta_of_isMcrFixedPoint hB hB_tr hT hP_psd.self_of_nhds hTP_tr
    hNt hσ hq_fp
  have hq_eq : qstar = q x₀ := Prod.ext hq1 hq2
  rw [hq_eq] at htend_q
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_iff_dist_tendsto_zero.mp htend_q).eventually (Iio_mem_nhds hε))
  exact absurd (hN N le_rfl) (not_lt.mpr (hseq_far (φ N)))

/-- Real-analytic (`ContDiffAt ℝ ⊤`) smoothness of
`x ↦ (mcrDelta B T (P x) σsq, mcrDeltaTilde B T (P x) σsq)` at `x₀` whenever `P` is `C^∞` at
`x₀`, locally PSD around `x₀`, and satisfies `0 < Re Tr(𝒯_k P(x₀))`, without differentiating
`CFC.sqrt P`. -/
theorem contDiffAt_mcrDeltaPair_of_posSemidef_nhds {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K N_r : ℕ} [NeZero K] {N_t : Fin K → ℕ}
    {B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ}
    (hB : ∀ k, (B k).PosSemidef) (hB_tr : ∀ k, 0 < (B k).trace.re)
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    (hNt : ∀ k, 0 < N_t k) {σsq : ℝ} (hσ : 0 < σsq)
    {P : E → Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} {x₀ : E}
    (hP_cd : ContDiffAt ℝ ⊤ P x₀) (hP_psd : ∀ᶠ x in 𝓝 x₀, (P x).PosSemidef)
    (hTP_tr : ∀ k, 0 < (blockTxCorr T k * P x₀).trace.re) :
    ContDiffAt ℝ ⊤ (fun x ↦ (mcrDelta B T (P x) σsq, mcrDeltaTilde B T (P x) σsq)) x₀ := by
  let q : E → (Fin K → ℝ) × (Fin K → ℝ) :=
    fun x ↦ (mcrDelta B T (P x) σsq, mcrDeltaTilde B T (P x) σsq)
  have hP₀ : (P x₀).PosSemidef := hP_psd.self_of_nhds
  have hfp₀ := isMcrFixedPoint_mcrDelta hB hB_tr hT hP₀ hTP_tr hNt hσ
  have hpos₀ := ((isMcrFixedPoint_iff B T (P x₀) σsq _ _).mp hfp₀).1
  have hcd_F := contDiffAt_mcrImplicitMap hB hT σsq hP₀
    (fun k ↦ (hpos₀ k).1.le) (fun k ↦ (hpos₀ k).2.le)
  have hinv := isInvertible_mcrImplicitMap_snd hB hB_tr hT hP₀ hTP_tr hNt hσ hfp₀
  have htop : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  let ψ := hcd_F.implicitFunction htop hinv
  have htr_nhds : ∀ᶠ x in 𝓝 x₀, ∀ k, 0 < (blockTxCorr T k * P x).trace.re :=
    Filter.eventually_all.mpr fun k ↦ ((Complex.reCLM.comp ((Matrix.traceCLM
      (TxIdx K N_t)).comp (Matrix.mulLeftCLM (blockTxCorr T k)))).continuous.continuousAt.comp
        hP_cd.continuousAt).eventually (Ioi_mem_nhds (hTP_tr k))
  have hev_graph : ∀ᶠ x in 𝓝 x₀,
      mcrImplicitMap B T σsq (P x, q x) = mcrImplicitMap B T σsq (P x₀, q x₀) := by
    filter_upwards [hP_psd, htr_nhds] with x hx_psd hx_tr
    exact ((isMcrFixedPoint_iff_mcrImplicitMap B T (P x) σsq _ _).mp
      (isMcrFixedPoint_mcrDelta hB hB_tr hT hx_psd hx_tr hNt hσ)).2.trans
      ((isMcrFixedPoint_iff_mcrImplicitMap B T (P x₀) σsq _ _).mp hfp₀).2.symm
  have htend : Tendsto (fun x ↦ (P x, q x)) (𝓝 x₀) (𝓝 (P x₀, q x₀)) :=
    hP_cd.continuousAt.tendsto.prodMk_nhds (continuousAt_mcrDeltaPair_of_posSemidef_nhds hB hB_tr
      hT hNt hσ hP_cd.continuousAt hP_psd hTP_tr).tendsto
  have hev_eq : (fun x ↦ ψ (P x)) =ᶠ[𝓝 x₀] q := by
    filter_upwards [htend.eventually (hcd_F.eventually_apply_eq_iff_implicitFunction htop hinv),
      hev_graph] with x hx_iff hx_F
    exact hx_iff.mp hx_F
  exact ((hcd_F.contDiffAt_implicitFunction htop hinv).comp x₀ hP_cd).congr_of_eventuallyEq
    hev_eq.symm

/-- Block-diagonal precoder embedding `V ↦ blockDiagPrecoder V` as a continuous `ℝ`-linear map. -/
def blockDiagPrecoderCLM {K : ℕ} (N_t d : Fin K → ℕ) :
    (∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) →L[ℝ] Matrix (TxIdx K N_t) (FeatIdx K d) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := blockDiagPrecoder, map_add' := blockDiagPrecoder_add
      map_smul' := fun r V ↦ by
        ext ⟨a, i⟩ ⟨b, j⟩; by_cases hab : a = b
        · subst hab; simp [Complex.real_smul]
        · simp [hab] }

@[simp]
theorem blockDiagPrecoderCLM_apply {K : ℕ} (N_t d : Fin K → ℕ)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) :
    blockDiagPrecoderCLM N_t d V = blockDiagPrecoder V := by
  simp [blockDiagPrecoderCLM]

/-- Real-analytic (`ContDiff ℝ ⊤`) smoothness of `V ↦ precodedCov C V`. -/
theorem contDiff_precodedCov {K : ℕ} {N_t d : Fin K → ℕ}
    (C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ) : ContDiff ℝ ⊤ (precodedCov (N_t := N_t) C) := by
  rw [show precodedCov (N_t := N_t) C = fun V ↦ (blockDiagPrecoderCLM N_t d V * C) *
      (Matrix.conjTransposeCLM (TxIdx K N_t) (FeatIdx K d) (blockDiagPrecoderCLM N_t d V)) from
    funext fun V ↦ by simp [precodedCov_def, Matrix.mul_assoc]]
  exact Matrix.isBoundedBilinearMap_matrix_mul.contDiff.comp
    (((Matrix.mulRightCLM C).comp (blockDiagPrecoderCLM N_t d)).contDiff.prodMk
      ((Matrix.conjTransposeCLM (TxIdx K N_t) (FeatIdx K d)).comp
        (blockDiagPrecoderCLM N_t d)).contDiff)

/-- Continuity of `(mcrDelta B T (precodedCov C V) σsq, mcrDeltaTilde B T (precodedCov C V) σsq)`
at any `V₀` with `∀ k, 0 < Re Tr(𝒯_k P_C(V₀))` and `C.PosSemidef`. -/
theorem continuousAt_mcrDeltaPair_precodedCov {K N_r : ℕ} [NeZero K] {N_t d : Fin K → ℕ}
    {B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ}
    (hB : ∀ k, (B k).PosSemidef) (hB_tr : ∀ k, 0 < (B k).trace.re)
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ} (hC : C.PosSemidef)
    (hNt : ∀ k, 0 < N_t k) {σsq : ℝ} (hσ : 0 < σsq)
    {V₀ : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ}
    (hTP_tr : ∀ k, 0 < (blockTxCorr T k * precodedCov C V₀).trace.re) :
    ContinuousAt (fun V ↦ (mcrDelta B T (precodedCov C V) σsq,
      mcrDeltaTilde B T (precodedCov C V) σsq)) V₀ :=
  continuousAt_mcrDeltaPair_of_posSemidef_nhds hB hB_tr hT hNt hσ
    (contDiff_precodedCov C).continuous.continuousAt
    (Eventually.of_forall fun V ↦ precodedCov_posSemidef hC V) hTP_tr

/-- Real-analytic (`ContDiffAt ℝ ⊤`) smoothness of
`V ↦ (mcrDelta B T (precodedCov C V) σsq, mcrDeltaTilde B T (precodedCov C V) σsq)` at `V₀`. -/
theorem contDiffAt_mcrDeltaPair_precodedCov {K N_r : ℕ} [NeZero K] {N_t d : Fin K → ℕ}
    {B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ}
    (hB : ∀ k, (B k).PosSemidef) (hB_tr : ∀ k, 0 < (B k).trace.re)
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ} (hC : C.PosSemidef)
    (hNt : ∀ k, 0 < N_t k) {σsq : ℝ} (hσ : 0 < σsq)
    {V₀ : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ}
    (hTP_tr : ∀ k, 0 < (blockTxCorr T k * precodedCov C V₀).trace.re) :
    ContDiffAt ℝ ⊤ (fun V ↦ (mcrDelta B T (precodedCov C V) σsq,
      mcrDeltaTilde B T (precodedCov C V) σsq)) V₀ :=
  contDiffAt_mcrDeltaPair_of_posSemidef_nhds hB hB_tr hT hNt hσ (contDiff_precodedCov C).contDiffAt
    (Eventually.of_forall fun V ↦ precodedCov_posSemidef hC V) hTP_tr

/-! ### 3. Envelope Theorem, Wirtinger Gradients, and Matrix Differentials -/

section DetEquivEval

variable {K N_r J : ℕ} {N_t d : Fin K → ℕ}
  (B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ)
  (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)

private def detEquivRateMatrix (C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ) (σsq : ℝ)
    (W : Matrix (TxIdx K N_t) (FeatIdx K d) ℂ) : ℝ :=
  detEquivRateRepaired B T (W * C * Wᴴ) σsq
    (mcrDelta B T (W * C * Wᴴ) σsq) (mcrDeltaTilde B T (W * C * Wᴴ) σsq)

/-- Deterministic-equivalent coding-rate functional `\overline{I}_{\mathcal{C}}(V; σ²)` at
block-diagonal precoder `V`. -/
def detEquivRateAt (C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ) (σsq : ℝ)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) : ℝ :=
  detEquivRateRepaired B T (precodedCov C V) σsq
    (mcrDelta B T (precodedCov C V) σsq) (mcrDeltaTilde B T (precodedCov C V) σsq)

/-- Deterministic-equivalent MCR² utility `\overline{\Delta}(V; σ²)` at block precoder `V`. -/
def detEquivUtilityAt (SigmaTot : Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (SigmaCls : Fin J → Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (p : Fin J → ℝ) (σsq : ℝ) (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) : ℝ :=
  detEquivUtilityRepaired B T (precodedCov SigmaTot V) (fun j ↦ precodedCov (SigmaCls j) V)
    p σsq (mcrDelta B T (precodedCov SigmaTot V) σsq)
    (mcrDeltaTilde B T (precodedCov SigmaTot V) σsq)
    (fun j ↦ mcrDelta B T (precodedCov (SigmaCls j) V) σsq)
    (fun j ↦ mcrDeltaTilde B T (precodedCov (SigmaCls j) V) σsq)

/-- Decomposition of `detEquivUtilityAt` into `detEquivRateAt` terms. -/
theorem detEquivUtilityAt_eq (SigmaTot : Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (SigmaCls : Fin J → Matrix (FeatIdx K d) (FeatIdx K d) ℂ) (p : Fin J → ℝ) (σsq : ℝ)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) :
    detEquivUtilityAt B T SigmaTot SigmaCls p σsq V =
      detEquivRateAt B T SigmaTot σsq V -
        ∑ j : Fin J, p j * detEquivRateAt B T (SigmaCls j) σsq V := by
  change detEquivUtilityRepaired _ _ _ _ _ _ _ _ _ _ = _
  rw [detEquivUtilityRepaired_def]; rfl

private def detEquivRateMatrixGrad (C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ) (σsq : ℝ)
    (W : Matrix (TxIdx K N_t) (FeatIdx K d) ℂ) : Matrix (TxIdx K N_t) (FeatIdx K d) ℂ :=
  mcrThetaTransmit T (W * C * Wᴴ) (mcrDelta B T (W * C * Wᴴ) σsq) *
    blockDeltaMat T (mcrDelta B T (W * C * Wᴴ) σsq) * W * C

/-- Closed-form rate envelope gradient `\nabla_{V^*}\overline{I}_{\mathcal{C}}`
(`\eqref{eq:envelope-p-gradient}`) at block-diagonal precoder `V`. -/
def detEquivRateGradMatrix (C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ) (σsq : ℝ)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) : Matrix (TxIdx K N_t) (FeatIdx K d) ℂ :=
  mcrThetaTransmit T (precodedCov C V) (mcrDelta B T (precodedCov C V) σsq) *
    blockDeltaMat T (mcrDelta B T (precodedCov C V) σsq) * blockDiagPrecoder V * C

/-- Full utility gradient `\nabla_{V^*}\overline{\Delta}` (`\eqref{eq:fp-v-gradient}`) at `V`. -/
def detEquivUtilityGradMatrix (SigmaTot : Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (SigmaCls : Fin J → Matrix (FeatIdx K d) (FeatIdx K d) ℂ) (p : Fin J → ℝ) (σsq : ℝ)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) : Matrix (TxIdx K N_t) (FeatIdx K d) ℂ :=
  detEquivRateGradMatrix B T SigmaTot σsq V -
    ∑ j : Fin J, (p j : ℂ) • detEquivRateGradMatrix B T (SigmaCls j) σsq V

/-- `k`-th diagonal block `G_k(V) = [\nabla_{V^*}\overline{\Delta}]_{[\tau_k,\beta_k]}` from
`\eqref{eq: derivative iter Vk}`. -/
def detEquivUtilityBlockGrad (SigmaTot : Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (SigmaCls : Fin J → Matrix (FeatIdx K d) (FeatIdx K d) ℂ) (p : Fin J → ℝ) (σsq : ℝ)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) (k : Fin K) :
    Matrix (Fin (N_t k)) (Fin (d k)) ℂ :=
  Matrix.of fun i j ↦ detEquivUtilityGradMatrix B T SigmaTot SigmaCls p σsq V ⟨k, i⟩ ⟨k, j⟩

@[simp]
theorem detEquivUtilityBlockGrad_apply (SigmaTot : Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
    (SigmaCls : Fin J → Matrix (FeatIdx K d) (FeatIdx K d) ℂ) (p : Fin J → ℝ) (σsq : ℝ)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) (k : Fin K) (i : Fin (N_t k)) (j : Fin (d k)) :
    detEquivUtilityBlockGrad B T SigmaTot SigmaCls p σsq V k i j =
      detEquivUtilityGradMatrix B T SigmaTot SigmaCls p σsq V ⟨k, i⟩ ⟨k, j⟩ := by
  simp [detEquivUtilityBlockGrad]

end DetEquivEval

/-- Hermiticity of `mcrThetaTransmit T P δ * blockDeltaMat T δ` for PSD `T_k, P` and `δ ≥ 0`. -/
theorem mcrThetaTransmit_mul_blockDeltaMat_isHermitian {K : ℕ} {N_t : Fin K → ℕ}
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (hP : P.PosSemidef)
    {δ : Fin K → ℝ} (hδ : ∀ k, 0 ≤ δ k) :
    (mcrThetaTransmit T P δ * blockDeltaMat T δ).IsHermitian := by
  let D := blockDeltaMat T δ
  let A := 1 + D * P
  have hD : D.IsHermitian := blockDeltaMat_isHermitian (fun k ↦ (hT k).isHermitian) δ
  have hA_unit : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_one_add_blockDelta_mul hT hP hδ)
  have hAH : Aᴴ = 1 + P * D := by
    simp only [A, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      hP.isHermitian.eq, hD.eq]
  have hAH_unit : IsUnit Aᴴ.det := by rw [Matrix.det_conjTranspose]; exact hA_unit.star
  have hAD : A * D = D * Aᴴ := by
    simp only [A, hAH, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_assoc]
  have hswap : A⁻¹ * D = D * (Aᴴ)⁻¹ := calc
    A⁻¹ * D = A⁻¹ * D * (Aᴴ * (Aᴴ)⁻¹) := by rw [Matrix.mul_nonsing_inv Aᴴ hAH_unit, Matrix.mul_one]
    _ = A⁻¹ * (A * D) * (Aᴴ)⁻¹ := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc A⁻¹ D Aᴴ, ← hAD]
    _ = D * (Aᴴ)⁻¹ := by
      rw [← Matrix.mul_assoc A⁻¹ A D, Matrix.nonsing_inv_mul A hA_unit, Matrix.one_mul]
  rw [Matrix.IsHermitian, mcrThetaTransmit_def]
  change (A⁻¹ * D)ᴴ = A⁻¹ * D
  rw [Matrix.conjTranspose_mul, hD.eq, Matrix.conjTranspose_nonsing_inv, ← hswap]

private lemma isMcrFixedPoint_cancel_coeffs {K N_r : ℕ} {N_t : Fin K → ℕ}
    {B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ}
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ}
    {P₀ : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} {σsq : ℝ} {δ₀ δtilde₀ : Fin K → ℝ}
    (hfp : IsMcrFixedPoint B T P₀ σsq δ₀ δtilde₀) (k : Fin K) :
    σsq * (N_t k : ℝ) * δ₀ k = (B k * mcrThetaReceive B δtilde₀).trace.re ∧
      σsq * (N_t k : ℝ) * δtilde₀ k =
        (blockTxCorr T k * P₀ * mcrThetaTransmit T P₀ δ₀).trace.re := by
  obtain ⟨hpos, hδ, hδt⟩ := (isMcrFixedPoint_iff B T P₀ σsq δ₀ δtilde₀).mp hfp
  have hne : σsq * (N_t k : ℝ) ≠ 0 := fun h0 ↦ by
    have hδ0 := hδ k; rw [h0, inv_zero, zero_mul] at hδ0; linarith [(hpos k).1]
  exact ⟨by rw [hδ k, ← mul_assoc, mul_inv_cancel₀ hne, one_mul],
    by rw [hδt k, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]⟩

section EnvelopeTheorems

variable {K N_r : ℕ} {N_t : Fin K → ℕ}
  {B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ}
  {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ}

private lemma hasFDerivAt_detEquivRateRepaired_joint
    (hB : ∀ k, (B k).PosSemidef) (hT : ∀ k, (T k).PosSemidef)
    {P₀ : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (hP₀ : P₀.PosSemidef) (σsq : ℝ)
    {δ₀ δtilde₀ : Fin K → ℝ} (hδ₀ : ∀ k, 0 ≤ δ₀ k) (hδt₀ : ∀ k, 0 ≤ δtilde₀ k) :
    let X := Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ × ((Fin K → ℝ) × (Fin K → ℝ))
    let fstX := ContinuousLinearMap.fst ℝ (Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ)
      ((Fin K → ℝ) × (Fin K → ℝ))
    let sndX := ContinuousLinearMap.snd ℝ (Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ)
      ((Fin K → ℝ) × (Fin K → ℝ))
    let dCLM := (ContinuousLinearMap.fst ℝ (Fin K → ℝ) (Fin K → ℝ)).comp sndX
    let dtCLM := (ContinuousLinearMap.snd ℝ (Fin K → ℝ) (Fin K → ℝ)).comp sndX
    HasFDerivAt (fun q : X ↦ detEquivRateRepaired B T q.1 σsq q.2.1 q.2.2)
      (Complex.reCLM.comp ((Matrix.traceCLM (Fin N_r)).comp
          ((Matrix.mulLeftCLM (mcrThetaReceive B δtilde₀)).comp ((sumMatrixCLM B).comp dtCLM))) +
        Complex.reCLM.comp ((Matrix.traceCLM (TxIdx K N_t)).comp
          ((Matrix.mulLeftCLM (mcrThetaTransmit T P₀ δ₀)).comp
            ((Matrix.mulLeftCLM (blockDeltaMat T δ₀)).comp fstX +
              (Matrix.mulRightCLM P₀).comp ((sumMatrixCLM (blockTxCorr T)).comp dCLM)))) -
        ∑ k : Fin K,
          ((σsq * (N_t k : ℝ) * δ₀ k) • ((ContinuousLinearMap.proj (R := ℝ) k).comp dtCLM) +
            (σsq * (N_t k : ℝ) * δtilde₀ k) •
              ((ContinuousLinearMap.proj (R := ℝ) k).comp dCLM)))
      (P₀, (δ₀, δtilde₀)) := by
  intro X fstX sndX dCLM dtCLM
  let u₀ : X := (P₀, (δ₀, δtilde₀))
  have hS₀_pos := Complex.pos_iff.mp (posDef_one_add_sumMatrix hB hδt₀).det_pos
  have hL1 := (hasFDerivAt_re_log_det_l2 hS₀_pos.2.symm hS₀_pos.1).comp u₀
    (((sumMatrixCLM B).comp dtCLM).hasFDerivAt.const_add 1)
  have hD_fd : HasFDerivAt (fun q : X ↦ blockDeltaMat T q.2.1)
      ((sumMatrixCLM (blockTxCorr T)).comp dCLM) u₀ := by
    rw [show (fun q : X ↦ blockDeltaMat T q.2.1) = (sumMatrixCLM (blockTxCorr T)).comp dCLM from
      funext fun q ↦ by simp [dCLM, sndX, sumMatrixCLM_apply, blockDeltaMat_eq_sum_blockTxCorr]]
    exact ((sumMatrixCLM (blockTxCorr T)).comp dCLM).hasFDerivAt
  have hdet_pos := lt_of_lt_of_le zero_lt_one (one_le_re_det_one_add_blockDelta_mul hT hP₀ hδ₀)
  have hL2 := (hasFDerivAt_re_log_det_l2 (det_one_add_blockDelta_mul_im_eq_zero hT hP₀ hδ₀)
    hdet_pos).comp u₀ ((hD_fd.matrix_mul fstX.hasFDerivAt).const_add 1)
  have hL3 := HasFDerivAt.fun_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin K))) ↦
    (((σsq * (N_t k : ℝ)) • ((ContinuousLinearMap.proj (R := ℝ) k).comp dCLM)).hasFDerivAt
      (x := u₀)).mul
      (((ContinuousLinearMap.proj (R := ℝ) k).comp dtCLM).hasFDerivAt (x := u₀))
  rw [show (fun q : X ↦ detEquivRateRepaired B T q.1 σsq q.2.1 q.2.2) =
      (fun q : X ↦ Real.log (1 + sumMatrixCLM B (dtCLM q)).det.re) +
        (fun q : X ↦ Real.log (1 + blockDeltaMat T q.2.1 * fstX q).det.re) -
        fun q : X ↦ ∑ k : Fin K, (σsq * (N_t k : ℝ) * dCLM q k) * dtCLM q k from
    funext fun q ↦ by
      simp [detEquivRateRepaired_apply, sumMatrixCLM_apply, dCLM, dtCLM, fstX, sndX, mul_assoc]]
  refine ((hL1.add hL2).sub hL3).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  simp only [sub_apply, add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply, Matrix.traceCLM_apply, Matrix.mulLeftCLM_apply, Matrix.mulRightCLM_apply,
    ContinuousLinearMap.proj_apply, sumMatrixCLM_apply, smul_eq_mul, mcrThetaReceive_def,
    mcrThetaTransmit_def, u₀, fstX, sndX, dCLM, dtCLM, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Partial Fréchet derivative of `P ↦ detEquivRateRepaired B T P σsq δ₀ δtilde₀`. -/
theorem hasFDerivAt_detEquivRateRepaired
    (hB : ∀ k, (B k).PosSemidef) (hT : ∀ k, (T k).PosSemidef)
    {P₀ : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (hP₀ : P₀.PosSemidef) (σsq : ℝ)
    {δ₀ δtilde₀ : Fin K → ℝ} (hδ₀ : ∀ k, 0 ≤ δ₀ k) (hδt₀ : ∀ k, 0 ≤ δtilde₀ k) :
    HasFDerivAt (fun P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ ↦
        detEquivRateRepaired B T P σsq δ₀ δtilde₀)
      (Complex.reCLM.comp ((Matrix.traceCLM (TxIdx K N_t)).comp
        (Matrix.mulLeftCLM (mcrThetaTransmit T P₀ δ₀ * blockDeltaMat T δ₀)))) P₀ := by
  have h_in : HasFDerivAt (fun P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ ↦ (P, (δ₀, δtilde₀)))
      (ContinuousLinearMap.inl ℝ _ _) P₀ :=
    (hasFDerivAt_id P₀).prodMk (hasFDerivAt_const (δ₀, δtilde₀) P₀)
  refine ((hasFDerivAt_detEquivRateRepaired_joint hB hT hP₀ σsq hδ₀ hδt₀).comp P₀ h_in).congr_fderiv
    (ContinuousLinearMap.ext fun H ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, sub_apply, add_apply,
    sum_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Complex.reCLM_apply, Matrix.traceCLM_apply,
    Matrix.mulLeftCLM_apply, smul_eq_mul,
    map_zero, mul_zero, add_zero, zero_add, sub_zero, Finset.sum_const_zero, Matrix.mul_assoc]

/-- Joint envelope theorem: at `IsMcrFixedPoint`, the joint Fréchet derivative of
`(P, (δ, δtilde)) ↦ detEquivRateRepaired B T P σsq δ δtilde` depends only on `dP`. -/
theorem hasFDerivAt_detEquivRateRepaired_at_fixedPoint
    (hB : ∀ k, (B k).PosSemidef) (hT : ∀ k, (T k).PosSemidef)
    {P₀ : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (hP₀ : P₀.PosSemidef) {σsq : ℝ}
    {δ₀ δtilde₀ : Fin K → ℝ} (hfp : IsMcrFixedPoint B T P₀ σsq δ₀ δtilde₀) :
    HasFDerivAt (fun q : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ × ((Fin K → ℝ) × (Fin K → ℝ)) ↦
        detEquivRateRepaired B T q.1 σsq q.2.1 q.2.2)
      (Complex.reCLM.comp ((Matrix.traceCLM (TxIdx K N_t)).comp
        ((Matrix.mulLeftCLM (mcrThetaTransmit T P₀ δ₀ * blockDeltaMat T δ₀)).comp
          (ContinuousLinearMap.fst ℝ _ _))))
      (P₀, (δ₀, δtilde₀)) := by
  have hpos := ((isMcrFixedPoint_iff B T P₀ σsq δ₀ δtilde₀).mp hfp).1
  refine (hasFDerivAt_detEquivRateRepaired_joint hB hT hP₀ σsq
    (fun k ↦ (hpos k).1.le) (fun k ↦ (hpos k).2.le)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dP, u, utilde⟩ ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    Complex.reCLM_apply, Matrix.traceCLM_apply, Matrix.mulLeftCLM_apply, Matrix.mulRightCLM_apply,
    sumMatrixCLM_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_add,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul,
    Complex.add_re, Complex.re_sum, Complex.re_ofReal_mul, Matrix.mul_assoc]
  have h1 : (∑ k : Fin K, utilde k * (mcrThetaReceive B δtilde₀ * B k).trace.re) =
      ∑ k : Fin K, σsq * (N_t k : ℝ) * δ₀ k * utilde k := Finset.sum_congr rfl fun k _ ↦ by
    rw [(isMcrFixedPoint_cancel_coeffs hfp k).1, mul_comm (utilde k), Matrix.trace_mul_comm]
  have h2 : (∑ k : Fin K, u k * (mcrThetaTransmit T P₀ δ₀ * (blockTxCorr T k * P₀)).trace.re) =
      ∑ k : Fin K, σsq * (N_t k : ℝ) * δtilde₀ k * u k := Finset.sum_congr rfl fun k _ ↦ by
    rw [(isMcrFixedPoint_cancel_coeffs hfp k).2, mul_comm (u k), Matrix.trace_mul_comm]
  rw [Finset.sum_add_distrib, h1, h2]; ring

/-- Envelope theorem in `δ`: at `IsMcrFixedPoint`, `∂f_C/∂δ_k = 0`. -/
theorem hasFDerivAt_detEquivRateRepaired_delta
    (hB : ∀ k, (B k).PosSemidef) (hT : ∀ k, (T k).PosSemidef)
    {P₀ : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (hP₀ : P₀.PosSemidef) {σsq : ℝ}
    {δ₀ δtilde₀ : Fin K → ℝ} (hfp : IsMcrFixedPoint B T P₀ σsq δ₀ δtilde₀) :
    HasFDerivAt (fun δ : Fin K → ℝ ↦ detEquivRateRepaired B T P₀ σsq δ δtilde₀)
      (0 : (Fin K → ℝ) →L[ℝ] ℝ) δ₀ := by
  refine ((hasFDerivAt_detEquivRateRepaired_at_fixedPoint hB hT hP₀ hfp).comp δ₀
    ((hasFDerivAt_const (𝕜 := ℝ) P₀ δ₀).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) δ₀).prodMk (hasFDerivAt_const (𝕜 := ℝ) δtilde₀ δ₀)))).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.coe_fst',
    Matrix.mulLeftCLM_apply, mul_zero, Matrix.traceCLM_apply, Matrix.trace_zero,
    Complex.reCLM_apply, Complex.zero_re]

/-- Envelope theorem in `δtilde`: at `IsMcrFixedPoint`, `∂f_C/∂δtilde_k = 0`. -/
theorem hasFDerivAt_detEquivRateRepaired_deltaTilde
    (hB : ∀ k, (B k).PosSemidef) (hT : ∀ k, (T k).PosSemidef)
    {P₀ : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (hP₀ : P₀.PosSemidef) {σsq : ℝ}
    {δ₀ δtilde₀ : Fin K → ℝ} (hfp : IsMcrFixedPoint B T P₀ σsq δ₀ δtilde₀) :
    HasFDerivAt (fun δtilde : Fin K → ℝ ↦ detEquivRateRepaired B T P₀ σsq δ₀ δtilde)
      (0 : (Fin K → ℝ) →L[ℝ] ℝ) δtilde₀ := by
  refine ((hasFDerivAt_detEquivRateRepaired_at_fixedPoint hB hT hP₀ hfp).comp δtilde₀
    ((hasFDerivAt_const (𝕜 := ℝ) P₀ δtilde₀).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) δ₀ δtilde₀).prodMk
        (hasFDerivAt_id (𝕜 := ℝ) δtilde₀)))).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.coe_fst',
    Matrix.mulLeftCLM_apply, mul_zero, Matrix.traceCLM_apply, Matrix.trace_zero,
    Complex.reCLM_apply, Complex.zero_re]

end EnvelopeTheorems

private lemma re_trace_hermitian_mul_quad_fderiv {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m m ℂ} (hM : M.IsHermitian) {C : Matrix n n ℂ} (hC : C.IsHermitian)
    (W₀ H : Matrix m n ℂ) :
    (M * (H * C * W₀ᴴ + W₀ * C * Hᴴ)).trace.re = 2 * ((M * W₀ * C)ᴴ * H).trace.re := by
  have h1 : (M * (H * C * W₀ᴴ)).trace = ((M * W₀ * C)ᴴ * H).trace := by
    rw [Matrix.mul_assoc H C W₀ᴴ, ← Matrix.mul_assoc M H (C * W₀ᴴ), Matrix.trace_mul_comm]
    simp only [Matrix.conjTranspose_mul, hM.eq, hC.eq, Matrix.mul_assoc]
  have h2 : (M * (W₀ * C * Hᴴ)).trace = star ((M * W₀ * C)ᴴ * H).trace := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc M W₀ C, Matrix.trace_mul_comm,
      ← Matrix.trace_conjTranspose]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.mul_add, Matrix.trace_add, h1, h2, Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

private lemma trace_conjTranspose_mul_blockDiagPrecoder {K : ℕ} {N_t d : Fin K → ℕ}
    (G : Matrix (TxIdx K N_t) (FeatIdx K d) ℂ) (H : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) :
    (Gᴴ * blockDiagPrecoder H).trace =
      ∑ k : Fin K, ((Matrix.of fun i j ↦ G ⟨k, i⟩ ⟨k, j⟩)ᴴ * H k).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply]
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma,
    Finset.sum_eq_single k (fun l _ hlk ↦ Finset.sum_eq_zero fun i _ ↦ by
      simp [blockDiagPrecoder_apply_ne H i j hlk]) (fun hk ↦ absurd (Finset.mem_univ _) hk)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private def unflattenCLM (m n : Type*) [Fintype m] [Fintype n] :
    (m × n → ℂ) →L[ℝ] Matrix m n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ Matrix.of fun i j ↦ z (i, j), map_add' := fun _ _ ↦ by ext i j; rfl
      map_smul' := fun _ _ ↦ by ext i j; simp [Complex.real_smul] }

private def blockUnflattenCLM {K : ℕ} (N_t d : Fin K → ℕ) :
    ((Σ k : Fin K, Fin (N_t k) × Fin (d k)) → ℂ) →L[ℝ]
      (∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z k ↦ unflattenCLM (Fin (N_t k)) (Fin (d k)) fun p ↦ z ⟨k, p⟩
      map_add' := fun _ _ ↦ by ext k i j; rfl
      map_smul' := fun _ _ ↦ by ext k i j; simp [unflattenCLM, Complex.real_smul] }

private lemma trace_conjTranspose_mul_unflattenCLM {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (h : m × n → ℂ) :
    (Aᴴ * unflattenCLM m n h).trace = ∑ p : m × n, star (A p.1 p.2) * h p := by
  rw [Fintype.sum_prod_type_right]; rfl

private lemma conjWirtingerGrad_eq_of_hasFDerivAt_two_re_sum {ι : Type*}
    [Fintype ι] [DecidableEq ι] {f : (ι → ℂ) → ℝ} {θ G : ι → ℂ} {L : (ι → ℂ) →L[ℝ] ℝ}
    (hL : HasFDerivAt f L θ) (hL_eq : ∀ h : ι → ℂ, L h = 2 * (∑ i : ι, star (G i) * h i).re) :
    Matrix.conjWirtingerGrad f θ = G := by
  ext i; rw [Matrix.conjWirtingerGrad_of_hasFDerivAt_real hL i]
  have h1 : L (Pi.single i 1) = 2 * (G i).re := by
    rw [hL_eq, Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp
  have hI : L (Complex.I • Pi.single i 1) = 2 * (G i).im := by
    rw [hL_eq, Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [Complex.mul_re]
  rw [h1, hI]; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

private lemma replaceBlockPrecoder_self_of_fun {K : ℕ} {N_t d : Fin K → ℕ}
    (V₀ : ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ) (k : Fin K) :
    replaceBlockPrecoder V₀ k (Matrix.of fun i j ↦ V₀ k i j) = V₀ := by
  ext l i j; by_cases hlk : l = k
  · subst hlk; simp
  · simp [hlk]

private lemma hasFDerivAt_replaceBlockPrecoder_unflatten {K : ℕ} {N_t d : Fin K → ℕ}
    (V₀ : ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ) (k : Fin K) :
    let S : Matrix (Fin (N_t k)) (Fin (d k)) ℂ →L[ℝ]
        (∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ) :=
      LinearMap.toContinuousLinearMap
        (LinearMap.single ℝ (fun l ↦ Matrix (Fin (N_t l)) (Fin (d l)) ℂ) k)
    HasFDerivAt (fun z : Fin (N_t k) × Fin (d k) → ℂ ↦
        replaceBlockPrecoder V₀ k (Matrix.of fun i j ↦ z (i, j)))
      (S.comp (unflattenCLM (Fin (N_t k)) (Fin (d k))))
      (fun q : Fin (N_t k) × Fin (d k) ↦ V₀ k q.1 q.2) := by
  intro S
  rw [show (fun z : Fin (N_t k) × Fin (d k) → ℂ ↦
      replaceBlockPrecoder V₀ k (Matrix.of fun i j ↦ z (i, j))) =
      fun z ↦ V₀ + S (unflattenCLM (Fin (N_t k)) (Fin (d k)) z - V₀ k) from by
    ext z l i j; by_cases hlk : l = k
    · subst hlk; simp [S, unflattenCLM]
    · simp [hlk, S]]
  let z₀ : Fin (N_t k) × Fin (d k) → ℂ := fun q ↦ V₀ k q.1 q.2
  exact ((hasFDerivAt_const V₀ z₀).add
    (S.hasFDerivAt.comp z₀ ((unflattenCLM (Fin (N_t k)) (Fin (d k))).hasFDerivAt.sub_const
      (V₀ k)))).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)

section RateGradients

variable {K N_r : ℕ} [NeZero K] {N_t d : Fin K → ℕ}
  {B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ}
  {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ}
  {C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ} {σsq : ℝ}

private lemma hasFDerivAt_detEquivRateMatrix
    (hB : ∀ k, (B k).PosSemidef) (hB_tr : ∀ k, 0 < (B k).trace.re)
    (hT : ∀ k, (T k).PosSemidef) (hC : C.PosSemidef) (hNt : ∀ k, 0 < N_t k) (hσ : 0 < σsq)
    {W₀ : Matrix (TxIdx K N_t) (FeatIdx K d) ℂ}
    (hTP_tr : ∀ k, 0 < (blockTxCorr T k * (W₀ * C * W₀ᴴ)).trace.re) :
    HasFDerivAt (detEquivRateMatrix B T C σsq)
      ((2 : ℝ) • Complex.reCLM.comp ((Matrix.traceCLM (FeatIdx K d)).comp
        (Matrix.mulLeftCLM (detEquivRateMatrixGrad B T C σsq W₀)ᴴ))) W₀ := by
  let P : Matrix (TxIdx K N_t) (FeatIdx K d) ℂ → Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ :=
    fun W ↦ W * C * Wᴴ
  have hP_cd : ContDiff ℝ ⊤ P := Matrix.isBoundedBilinearMap_matrix_mul.contDiff.comp
    ((Matrix.mulRightCLM (m := TxIdx K N_t) C).contDiff.prodMk
      (Matrix.conjTransposeCLM (TxIdx K N_t) (FeatIdx K d)).contDiff)
  have hP_fd : HasFDerivAt P
      ((Matrix.mulRightCLM (C * W₀ᴴ)).comp (ContinuousLinearMap.id ℝ _) +
        (Matrix.mulLeftCLM (W₀ * C)).comp (Matrix.conjTransposeCLM _ _)) W₀ :=
    (((Matrix.mulRightCLM C).hasFDerivAt).matrix_mul
      (Matrix.hasFDerivAt_conjTranspose W₀)).congr_fderiv
      (ContinuousLinearMap.ext fun H ↦ by simp [Matrix.mul_assoc, add_comm])
  have hcd_pair := contDiffAt_mcrDeltaPair_of_posSemidef_nhds hB hB_tr hT hNt hσ
    hP_cd.contDiffAt (Eventually.of_forall fun W ↦ hC.mul_mul_conjTranspose_same W) hTP_tr
  have hP₀_psd : (P W₀).PosSemidef := hC.mul_mul_conjTranspose_same W₀
  have hfp := isMcrFixedPoint_mcrDelta hB hB_tr hT hP₀_psd hTP_tr hNt hσ
  have hpos := ((isMcrFixedPoint_iff B T (P W₀) σsq _ _).mp hfp).1
  refine ((hasFDerivAt_detEquivRateRepaired_at_fixedPoint hB hT hP₀_psd hfp).comp W₀
    (hP_fd.prodMk (hcd_pair.differentiableAt (by simp)).hasFDerivAt)).congr_fderiv
    (ContinuousLinearMap.ext fun H ↦ ?_)
  have hM := mcrThetaTransmit_mul_blockDeltaMat_isHermitian hT hP₀_psd (fun k ↦ (hpos k).1.le)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.id_apply, smul_apply,
    Complex.reCLM_apply, Matrix.traceCLM_apply, Matrix.mulLeftCLM_apply, Matrix.mulRightCLM_apply,
    Matrix.conjTransposeCLM_apply, smul_eq_mul, detEquivRateMatrixGrad, P]
  rw [← Matrix.mul_assoc H C W₀ᴴ, re_trace_hermitian_mul_quad_fderiv hM hC.isHermitian W₀ H]

/-- Real Fréchet derivative of `V ↦ detEquivRateAt B T C σsq V`
(`\eqref{eq:envelope-p-gradient}`). -/
theorem hasFDerivAt_detEquivRateAt
    (hB : ∀ k, (B k).PosSemidef) (hB_tr : ∀ k, 0 < (B k).trace.re)
    (hT : ∀ k, (T k).PosSemidef) (hC : C.PosSemidef) (hNt : ∀ k, 0 < N_t k) (hσ : 0 < σsq)
    {V₀ : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ}
    (hTP_tr : ∀ k, 0 < (blockTxCorr T k * precodedCov C V₀).trace.re) :
    HasFDerivAt (detEquivRateAt B T C σsq)
      ((2 : ℝ) • Complex.reCLM.comp ((Matrix.traceCLM (FeatIdx K d)).comp
        ((Matrix.mulLeftCLM (detEquivRateGradMatrix B T C σsq V₀)ᴴ).comp
          (blockDiagPrecoderCLM N_t d)))) V₀ := by
  have htr : ∀ k, 0 < (blockTxCorr T k *
      (blockDiagPrecoder V₀ * C * (blockDiagPrecoder V₀)ᴴ)).trace.re := fun k ↦ by
    simpa only [← precodedCov_def] using hTP_tr k
  rw [show detEquivRateAt B T C σsq =
      fun V ↦ detEquivRateMatrix B T C σsq (blockDiagPrecoderCLM N_t d V) from funext fun V ↦ by
    simp [detEquivRateAt, detEquivRateMatrix, precodedCov_def]]
  exact ((hasFDerivAt_detEquivRateMatrix hB hB_tr hT hC hNt hσ htr).comp V₀
    (blockDiagPrecoderCLM N_t d).hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun H ↦ by
      simp [detEquivRateGradMatrix, detEquivRateMatrixGrad, precodedCov_def])

/-- Conjugate Wirtinger gradient of `detEquivRateAt` wrt the full block precoder tuple `V`. -/
theorem conjWirtingerGrad_detEquivRateAt
    (hB : ∀ k, (B k).PosSemidef) (hB_tr : ∀ k, 0 < (B k).trace.re)
    (hT : ∀ k, (T k).PosSemidef) (hC : C.PosSemidef) (hNt : ∀ k, 0 < N_t k) (hσ : 0 < σsq)
    {V₀ : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ}
    (hTP_tr : ∀ k, 0 < (blockTxCorr T k * precodedCov C V₀).trace.re) :
    Matrix.conjWirtingerGrad
        (fun z : (Σ k : Fin K, Fin (N_t k) × Fin (d k)) → ℂ ↦
          detEquivRateAt B T C σsq fun k ↦ Matrix.of fun i j ↦ z ⟨k, (i, j)⟩)
        (fun q ↦ V₀ q.1 q.2.1 q.2.2) =
      fun q ↦ detEquivRateGradMatrix B T C σsq V₀ ⟨q.1, q.2.1⟩ ⟨q.1, q.2.2⟩ := by
  have hcomp := (hasFDerivAt_detEquivRateAt hB hB_tr hT hC hNt hσ hTP_tr).comp
    (fun q ↦ V₀ q.1 q.2.1 q.2.2) (blockUnflattenCLM N_t d).hasFDerivAt
  refine conjWirtingerGrad_eq_of_hasFDerivAt_two_re_sum hcomp fun h ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, smul_apply, Complex.reCLM_apply,
    Matrix.traceCLM_apply, Matrix.mulLeftCLM_apply, blockDiagPrecoderCLM_apply, smul_eq_mul]
  rw [trace_conjTranspose_mul_blockDiagPrecoder, Fintype.sum_sigma, Complex.re_sum]
  congr 1; simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show blockUnflattenCLM N_t d h k =
      unflattenCLM (Fin (N_t k)) (Fin (d k)) (fun p ↦ h ⟨k, p⟩) from rfl,
    trace_conjTranspose_mul_unflattenCLM, Complex.re_sum]
  simp only [Matrix.of_apply]

/-- Blockwise conjugate Wirtinger gradient of
`F_k ↦ detEquivRateAt B T C σsq (replaceBlockPrecoder V₀ k F_k)`. -/
theorem conjWirtingerGrad_detEquivRateAt_block
    (hB : ∀ k, (B k).PosSemidef) (hB_tr : ∀ k, 0 < (B k).trace.re)
    (hT : ∀ k, (T k).PosSemidef) (hC : C.PosSemidef) (hNt : ∀ k, 0 < N_t k) (hσ : 0 < σsq)
    {V₀ : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ}
    (hTP_tr : ∀ k, 0 < (blockTxCorr T k * precodedCov C V₀).trace.re) (k : Fin K) :
    Matrix.conjWirtingerGrad
        (fun z : Fin (N_t k) × Fin (d k) → ℂ ↦
          detEquivRateAt B T C σsq (replaceBlockPrecoder V₀ k (Matrix.of fun i j ↦ z (i, j))))
        (fun q ↦ V₀ k q.1 q.2) =
      fun q ↦ detEquivRateGradMatrix B T C σsq V₀ ⟨k, q.1⟩ ⟨k, q.2⟩ := by
  have hfd := hasFDerivAt_detEquivRateAt hB hB_tr hT hC hNt hσ hTP_tr
  conv at hfd => arg 3; rw [← replaceBlockPrecoder_self_of_fun V₀ k]
  have hcomp := hfd.comp (fun q : Fin (N_t k) × Fin (d k) ↦ V₀ k q.1 q.2)
    (hasFDerivAt_replaceBlockPrecoder_unflatten V₀ k)
  refine conjWirtingerGrad_eq_of_hasFDerivAt_two_re_sum hcomp fun h ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, smul_apply, Complex.reCLM_apply,
    Matrix.traceCLM_apply, Matrix.mulLeftCLM_apply, blockDiagPrecoderCLM_apply, smul_eq_mul]
  rw [trace_conjTranspose_mul_blockDiagPrecoder, Finset.sum_eq_single k
    (fun l _ hlk ↦ by simp [Pi.single_eq_of_ne hlk]) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  simp [trace_conjTranspose_mul_unflattenCLM]

end RateGradients

section UtilityGradients

variable {K N_r J : ℕ} [NeZero K] {N_t d : Fin K → ℕ}
  {B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ}
  {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ}
  {SigmaTot : Matrix (FeatIdx K d) (FeatIdx K d) ℂ}
  {SigmaCls : Fin J → Matrix (FeatIdx K d) (FeatIdx K d) ℂ}
  {p : Fin J → ℝ} {σsq : ℝ}

/-- Real Fréchet derivative of `V ↦ detEquivUtilityAt ... V` in block-wise form
`H ↦ 2 ∑_k Re Tr(G_k(V)ᴴ H_k)`. -/
theorem hasFDerivAt_detEquivUtilityAt
    (hB : ∀ k, (B k).PosSemidef) (hB_tr : ∀ k, 0 < (B k).trace.re)
    (hT : ∀ k, (T k).PosSemidef) (hStot : SigmaTot.PosSemidef)
    (hScls : ∀ j, (SigmaCls j).PosSemidef) (hNt : ∀ k, 0 < N_t k) (hσ : 0 < σsq)
    {V₀ : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ}
    (hTP_tot : ∀ k, 0 < (blockTxCorr T k * precodedCov SigmaTot V₀).trace.re)
    (hTP_cls : ∀ j k, 0 < (blockTxCorr T k * precodedCov (SigmaCls j) V₀).trace.re) :
    HasFDerivAt (detEquivUtilityAt B T SigmaTot SigmaCls p σsq)
      ((2 : ℝ) • ∑ k : Fin K, Complex.reCLM.comp ((Matrix.traceCLM (Fin (d k))).comp
        ((Matrix.mulLeftCLM (detEquivUtilityBlockGrad B T SigmaTot SigmaCls p σsq V₀ k)ᴴ).comp
          (ContinuousLinearMap.proj (R := ℝ) k)))) V₀ := by
  have htot := hasFDerivAt_detEquivRateAt hB hB_tr hT hStot hNt hσ hTP_tot
  have hcls := HasFDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin J))) ↦
    (hasFDerivAt_detEquivRateAt hB hB_tr hT (hScls j) hNt hσ (hTP_cls j)).const_smul (p j)
  rw [show detEquivUtilityAt B T SigmaTot SigmaCls p σsq = fun V ↦
      detEquivRateAt B T SigmaTot σsq V - ∑ j : Fin J, p j * detEquivRateAt B T (SigmaCls j) σsq V
    from funext fun V ↦ detEquivUtilityAt_eq B T SigmaTot SigmaCls p σsq V]
  refine (htot.sub hcls).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  have hblk : ((detEquivUtilityGradMatrix B T SigmaTot SigmaCls p σsq V₀)ᴴ *
      blockDiagPrecoder H).trace.re =
      ∑ k : Fin K,
        ((detEquivUtilityBlockGrad B T SigmaTot SigmaCls p σsq V₀ k)ᴴ * H k).trace.re := by
    rw [trace_conjTranspose_mul_blockDiagPrecoder, Complex.re_sum]; rfl
  simp only [sub_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    Matrix.traceCLM_apply, Matrix.mulLeftCLM_apply, blockDiagPrecoderCLM_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [← hblk]
  simp only [detEquivUtilityGradMatrix, Matrix.conjTranspose_sub, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.sub_mul,
    Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, Complex.sub_re, Complex.re_sum, Complex.re_ofReal_mul]
  simp_rw [mul_left_comm _ (2 : ℝ), ← Finset.mul_sum]; ring

/-- Full conjugate Wirtinger gradient of `detEquivUtilityAt` across all precoder blocks. -/
theorem conjWirtingerGrad_detEquivUtilityAt
    (hB : ∀ k, (B k).PosSemidef) (hB_tr : ∀ k, 0 < (B k).trace.re)
    (hT : ∀ k, (T k).PosSemidef) (hStot : SigmaTot.PosSemidef)
    (hScls : ∀ j, (SigmaCls j).PosSemidef) (hNt : ∀ k, 0 < N_t k) (hσ : 0 < σsq)
    {V₀ : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ}
    (hTP_tot : ∀ k, 0 < (blockTxCorr T k * precodedCov SigmaTot V₀).trace.re)
    (hTP_cls : ∀ j k, 0 < (blockTxCorr T k * precodedCov (SigmaCls j) V₀).trace.re) :
    Matrix.conjWirtingerGrad
        (fun z : (Σ k : Fin K, Fin (N_t k) × Fin (d k)) → ℂ ↦
          detEquivUtilityAt B T SigmaTot SigmaCls p σsq
            fun k ↦ Matrix.of fun i j ↦ z ⟨k, (i, j)⟩)
        (fun q ↦ V₀ q.1 q.2.1 q.2.2) =
      fun q ↦ detEquivUtilityBlockGrad B T SigmaTot SigmaCls p σsq V₀ q.1 q.2.1 q.2.2 := by
  have hcomp := (hasFDerivAt_detEquivUtilityAt (p := p) hB hB_tr hT hStot hScls hNt hσ
    hTP_tot hTP_cls).comp (fun q ↦ V₀ q.1 q.2.1 q.2.2) (blockUnflattenCLM N_t d).hasFDerivAt
  refine conjWirtingerGrad_eq_of_hasFDerivAt_two_re_sum hcomp fun h ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, smul_apply, sum_apply, Complex.reCLM_apply,
    Matrix.traceCLM_apply, Matrix.mulLeftCLM_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Fintype.sum_sigma, Complex.re_sum]; congr 1; simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show blockUnflattenCLM N_t d h k =
      unflattenCLM (Fin (N_t k)) (Fin (d k)) (fun q ↦ h ⟨k, q⟩) from rfl,
    trace_conjTranspose_mul_unflattenCLM, Complex.re_sum]

/-- Blockwise conjugate Wirtinger gradient `\mathbf{G}_k(\mathbf{V}) = \nabla_{\mathbf{V}_k^*}
\overline{\Delta}(\mathbf{V}; \sigma^2)` (`\eqref{eq: derivative iter Vk}`). -/
theorem conjWirtingerGrad_detEquivUtilityAt_block
    (hB : ∀ k, (B k).PosSemidef) (hB_tr : ∀ k, 0 < (B k).trace.re)
    (hT : ∀ k, (T k).PosSemidef) (hStot : SigmaTot.PosSemidef)
    (hScls : ∀ j, (SigmaCls j).PosSemidef) (hNt : ∀ k, 0 < N_t k) (hσ : 0 < σsq)
    {V₀ : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ}
    (hTP_tot : ∀ k, 0 < (blockTxCorr T k * precodedCov SigmaTot V₀).trace.re)
    (hTP_cls : ∀ j k, 0 < (blockTxCorr T k * precodedCov (SigmaCls j) V₀).trace.re) (k : Fin K) :
    Matrix.conjWirtingerGrad
        (fun z : Fin (N_t k) × Fin (d k) → ℂ ↦
          detEquivUtilityAt B T SigmaTot SigmaCls p σsq
            (replaceBlockPrecoder V₀ k (Matrix.of fun i j ↦ z (i, j))))
        (fun q ↦ V₀ k q.1 q.2) =
      fun q ↦ detEquivUtilityBlockGrad B T SigmaTot SigmaCls p σsq V₀ k q.1 q.2 := by
  have hfd := hasFDerivAt_detEquivUtilityAt (p := p) hB hB_tr hT hStot hScls hNt hσ hTP_tot hTP_cls
  conv at hfd => arg 3; rw [← replaceBlockPrecoder_self_of_fun V₀ k]
  have hcomp := hfd.comp (fun q : Fin (N_t k) × Fin (d k) ↦ V₀ k q.1 q.2)
    (hasFDerivAt_replaceBlockPrecoder_unflatten V₀ k)
  refine conjWirtingerGrad_eq_of_hasFDerivAt_two_re_sum hcomp fun h ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, smul_apply, sum_apply, Complex.reCLM_apply,
    Matrix.traceCLM_apply, Matrix.mulLeftCLM_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [Pi.single_eq_of_ne hlk])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  simp [trace_conjTranspose_mul_unflattenCLM]

end UtilityGradients

/-! ### 4. BCA-SCA Algorithm 2 on `detEquivUtilityAt` (`alg:statistical-rmt-mcr2`) -/

section McrAlg2

variable {K N_r J : ℕ} {N_t d : Fin K → ℕ}
  (B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ) (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)
  (Pbud : Fin K → ℝ) (SigmaTot : Matrix (FeatIdx K d) (FeatIdx K d) ℂ)
  (SigmaCls : Fin J → Matrix (FeatIdx K d) (FeatIdx K d) ℂ) (p : Fin J → ℝ) (σsq : ℝ)
  (hS : SigmaTot.PosSemidef) (hN : ∀ k, 0 < N_t k) (hP : ∀ k, 0 < Pbud k)
  (μ₀ μ_m τ c_ls : ℝ) (hμ₀ : 0 < μ₀) (hμ_m : 0 < μ_m) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)

/-- Single Gauss–Seidel BCA-SCA sweep of Algorithm 2 (`alg:statistical-rmt-mcr2`) applied to
`detEquivUtilityAt` and `detEquivUtilityBlockGrad`. -/
def mcrAlg2Sweep (V : ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ) :
    ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ :=
  alg2Sweep Pbud SigmaTot hS hN hP (detEquivUtilityAt B T SigmaTot SigmaCls p σsq)
    (detEquivUtilityBlockGrad B T SigmaTot SigmaCls p σsq) μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁ V

/-- `t`-th outer iterate of Algorithm 2 (`alg:statistical-rmt-mcr2`) on `detEquivUtilityAt`. -/
def mcrAlg2Iterate (V₀ : ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ) (t : ℕ) :
    ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ :=
  alg2Iterate Pbud SigmaTot hS hN hP (detEquivUtilityAt B T SigmaTot SigmaCls p σsq)
    (detEquivUtilityBlockGrad B T SigmaTot SigmaCls p σsq) μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁ V₀ t

/-- Outer stopping criterion `|a_new - a_old| ≤ ε_opt * (1 + |a_old|)` of Algorithm 2. -/
def mcrAlg2Stop (ε_opt : ℝ) (V₀ : ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ) (t : ℕ) : Prop :=
  let obj := detEquivUtilityAt B T SigmaTot SigmaCls p σsq
  let it := mcrAlg2Iterate B T Pbud SigmaTot SigmaCls p σsq hS hN hP μ₀ μ_m τ c_ls
    hμ₀ hμ_m hτ₀ hτ₁ V₀
  |obj (it (t + 1)) - obj (it t)| ≤ ε_opt * (1 + |obj (it t)|)

@[simp]
theorem mcrAlg2Stop_iff (ε_opt : ℝ) (V₀ : ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ) (t : ℕ) :
    mcrAlg2Stop B T Pbud SigmaTot SigmaCls p σsq hS hN hP μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁
        ε_opt V₀ t ↔
      |detEquivUtilityAt B T SigmaTot SigmaCls p σsq (mcrAlg2Iterate B T Pbud SigmaTot SigmaCls
          p σsq hS hN hP μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁ V₀ (t + 1)) -
        detEquivUtilityAt B T SigmaTot SigmaCls p σsq (mcrAlg2Iterate B T Pbud SigmaTot SigmaCls
          p σsq hS hN hP μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁ V₀ t)| ≤
        ε_opt * (1 + |detEquivUtilityAt B T SigmaTot SigmaCls p σsq (mcrAlg2Iterate B T Pbud
          SigmaTot SigmaCls p σsq hS hN hP μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁ V₀ t)|) := by rfl

/-- Every iterate of Algorithm 2 on `detEquivUtilityAt` stays feasible (`IsFeasiblePrecoder`). -/
theorem mcrAlg2Iterate_isFeasiblePrecoder {V₀ : ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ}
    (hV₀ : IsFeasiblePrecoder N_t Pbud SigmaTot V₀) (t : ℕ) :
    IsFeasiblePrecoder N_t Pbud SigmaTot (mcrAlg2Iterate B T Pbud SigmaTot SigmaCls p σsq
      hS hN hP μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁ V₀ t) :=
  alg2Iterate_isFeasiblePrecoder Pbud SigmaTot hS hN hP
    (detEquivUtilityAt B T SigmaTot SigmaCls p σsq)
    (detEquivUtilityBlockGrad B T SigmaTot SigmaCls p σsq) μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁ hV₀ t

/-- Algorithm 2 monotonically increases `detEquivUtilityAt` when `c_ls ≥ 0`. -/
theorem mcrAlg2Iterate_monotone (hc : 0 ≤ c_ls)
    (V₀ : ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ) (t : ℕ) :
    detEquivUtilityAt B T SigmaTot SigmaCls p σsq (mcrAlg2Iterate B T Pbud SigmaTot SigmaCls
      p σsq hS hN hP μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁ V₀ t) ≤
      detEquivUtilityAt B T SigmaTot SigmaCls p σsq (mcrAlg2Iterate B T Pbud SigmaTot SigmaCls
        p σsq hS hN hP μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁ V₀ (t + 1)) :=
  alg2Iterate_monotone Pbud SigmaTot hS hN hP (detEquivUtilityAt B T SigmaTot SigmaCls p σsq)
    (detEquivUtilityBlockGrad B T SigmaTot SigmaCls p σsq) μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁ hc V₀ t

/-- If the generated objective sequence is bounded above, then Algorithm 2's objective values
converge to their supremum. -/
theorem mcrAlg2Iterate_tendsto_of_bddAbove (hc : 0 ≤ c_ls)
    (V₀ : ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ)
    (hbdd : BddAbove (Set.range fun t ↦ detEquivUtilityAt B T SigmaTot SigmaCls p σsq
      (mcrAlg2Iterate B T Pbud SigmaTot SigmaCls p σsq hS hN hP
        μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁ V₀ t))) :
    Tendsto (fun t ↦ detEquivUtilityAt B T SigmaTot SigmaCls p σsq (mcrAlg2Iterate B T Pbud
      SigmaTot SigmaCls p σsq hS hN hP μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁ V₀ t)) atTop
      (𝓝 (⨆ t : ℕ, detEquivUtilityAt B T SigmaTot SigmaCls p σsq (mcrAlg2Iterate B T Pbud
        SigmaTot SigmaCls p σsq hS hN hP μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁ V₀ t))) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ fun t ↦ mcrAlg2Iterate_monotone B T Pbud SigmaTot
    SigmaCls p σsq hS hN hP μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁ hc V₀ t) hbdd

/-- From any feasible `V₀`, if `detEquivUtilityAt` is bounded above on the feasible set, the
Algorithm 2 objective sequence converges. -/
theorem mcrAlg2Iterate_tendsto_of_bddAbove_feasible (hc : 0 ≤ c_ls)
    {V₀ : ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ}
    (hV₀ : IsFeasiblePrecoder N_t Pbud SigmaTot V₀)
    (hbdd : BddAbove (detEquivUtilityAt B T SigmaTot SigmaCls p σsq ''
      {V | IsFeasiblePrecoder N_t Pbud SigmaTot V})) :
    Tendsto (fun t ↦ detEquivUtilityAt B T SigmaTot SigmaCls p σsq (mcrAlg2Iterate B T Pbud
      SigmaTot SigmaCls p σsq hS hN hP μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁ V₀ t)) atTop
      (𝓝 (⨆ t : ℕ, detEquivUtilityAt B T SigmaTot SigmaCls p σsq (mcrAlg2Iterate B T Pbud
        SigmaTot SigmaCls p σsq hS hN hP μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁ V₀ t))) := by
  refine mcrAlg2Iterate_tendsto_of_bddAbove B T Pbud SigmaTot SigmaCls p σsq hS hN hP
    μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁ hc V₀ (hbdd.mono ?_)
  rintro _ ⟨t, rfl⟩
  exact ⟨_, mcrAlg2Iterate_isFeasiblePrecoder B T Pbud SigmaTot SigmaCls p σsq hS hN hP
    μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁ hV₀ t, rfl⟩

/-- Under boundedness above and `ε_opt > 0`, Algorithm 2's outer stopping criterion `mcrAlg2Stop`
holds at some finite iteration `t`. -/
theorem mcrAlg2Iterate_exists_stop_of_bddAbove (hc : 0 ≤ c_ls) {ε_opt : ℝ} (hε : 0 < ε_opt)
    (V₀ : ∀ l, Matrix (Fin (N_t l)) (Fin (d l)) ℂ)
    (hbdd : BddAbove (Set.range fun t ↦ detEquivUtilityAt B T SigmaTot SigmaCls p σsq
      (mcrAlg2Iterate B T Pbud SigmaTot SigmaCls p σsq hS hN hP
        μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁ V₀ t))) :
    ∃ t : ℕ, mcrAlg2Stop B T Pbud SigmaTot SigmaCls p σsq hS hN hP
      μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁ ε_opt V₀ t := by
  have htend := mcrAlg2Iterate_tendsto_of_bddAbove B T Pbud SigmaTot SigmaCls p σsq hS hN hP
    μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁ hc V₀ hbdd
  obtain ⟨N, hN_c⟩ := Metric.cauchySeq_iff.mp htend.cauchySeq ε_opt hε
  refine ⟨N, ?_⟩
  rw [mcrAlg2Stop_iff]
  have hle := (hN_c (N + 1) (Nat.le_succ N) N le_rfl).le
  rw [Real.dist_eq] at hle
  exact hle.trans (le_mul_of_one_le_right hε.le (by linarith [abs_nonneg (detEquivUtilityAt B T
    SigmaTot SigmaCls p σsq (mcrAlg2Iterate B T Pbud SigmaTot SigmaCls p σsq hS hN hP
      μ₀ μ_m τ c_ls hμ₀ hμ_m hτ₀ hτ₁ V₀ N))]))

end McrAlg2

end

end Papers.arxiv_2607_17877

end
