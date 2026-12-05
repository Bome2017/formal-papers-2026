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

public import Papers.arxiv_2607_17877.ResolventDefs
public import PaperLib.Probability.RandomMatrix.ComplexGaussianProduct
public import TauCeti.Analysis.Matrix.L2OpNorm
import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import PaperLib.Analysis.Matrix.Wirtinger
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Stochastic Step for the General Resolvent Deterministic Equivalent

Non-asymptotic finite-dimensional stochastic step for Theorem 1 (`appendix-de-proof.tex`,
eqs. (5)–(61) of Hongru Li et al., *Task-Oriented Precoding for Edge Inference over Large-Scale
MIMO Systems*, `arXiv:2607.17877v1`), formalized with standard Lean axioms.

## Main definitions

* `stochGaussianMeasure`, `stochG`, `stochGBar`, `stochPsiTilde`, `stochGTilde`, `stochPsi`,
  `stochH`: intermediate Gaussian resolvent functionals and deterministic approximations.

## Main results

1. Uniform deterministic operator bounds for `resolventMat`, `thetaReceive`, `thetaTransmit`,
   `stochG`, `stochGBar`, `stochPsiTilde`, `stochGTilde`, and `stochPsi`.
2. Smoothness (`ContDiff ℝ 1`) and exact coordinate Wirtinger derivatives of `sumFactorMatrix`,
   `resolventMat`, `stochG`, and `stochH`.
3. Second moment of the Frobenius norm `𝔼[Tr(Zᴴ Z)]` and `MemLp` integrability closure.
4. Gaussian integration by parts decomposition `stoch_trace_sub_psi_eq_sum_cov`.
5. Poincaré variance bounds `variance_stochG_le`, `integral_norm_sub_stochH_sq_le`, and
   the main stochastic step bound `norm_trace_mul_expect_resolvent_sub_psi_le`.
-/

public section

namespace Papers.arxiv_2607_17877

noncomputable section

open Complex MeasureTheory ProbabilityTheory TauCeti
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator NNReal

/-- Local real normed-algebra instance on square complex matrices under the `ℓ²` operator norm. -/
local instance instStochMatrixNormedAlgebraReal (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

/-! ### 0. Intermediate Stochastic Resolvent Definitions -/

/-- Product complex Gaussian matrix ensemble `X_k ~ CN(0, I_{L_k} ⊗ M_k⁻¹ I_{M_k})`. -/
def stochGaussianMeasure {K : ℕ} (L M : Fin K → ℕ) :
    Measure (∀ k : Fin K, Matrix (Fin (L k)) (Fin (M k)) ℂ) :=
  complexGaussianMatrixPi L M fun k ↦ ⟨(M k : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg _)⟩

/-- Definitional unfolding of `stochGaussianMeasure`. -/
theorem stochGaussianMeasure_def {K : ℕ} (L M : Fin K → ℕ) :
    stochGaussianMeasure L M =
      complexGaussianMatrixPi L M fun k ↦ ⟨(M k : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg _)⟩ := by
  rfl

/-- `stochGaussianMeasure L M` is a probability measure. -/
instance isProbabilityMeasure_stochGaussianMeasure {K : ℕ} (L M : Fin K → ℕ) :
    IsProbabilityMeasure (stochGaussianMeasure L M) := by
  rw [stochGaussianMeasure_def]
  exact isProbabilityMeasure_complexGaussianMatrixPi L M _

/-- Random normalized trace functional `g_k(X) = M_k⁻¹ Re Tr(Ω_k Q(X))`. -/
def stochG {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr] [Fintype ιt]
    {L M : Fin K → ℕ} (A : ∀ k, Matrix ιr (Fin (L k)) ℂ)
    (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ) (z : ℝ) (k : Fin K)
    (X : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ) : ℝ :=
  (M k : ℝ)⁻¹ * (A k * (A k)ᴴ * resolventMat (sumFactorMatrix A X Atilde) z).trace.re

/-- Definitional unfolding of `stochG`. -/
theorem stochG_def {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr] [Fintype ιt]
    {L M : Fin K → ℕ} (A : ∀ k, Matrix ιr (Fin (L k)) ℂ)
    (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ) (z : ℝ) (k : Fin K) :
    stochG A Atilde z k = fun X ↦
      (M k : ℝ)⁻¹ * (A k * (A k)ᴴ * resolventMat (sumFactorMatrix A X Atilde) z).trace.re := by
  rfl

/-- Evaluation formula for `stochG`. -/
@[simp]
theorem stochG_apply {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr] [Fintype ιt]
    {L M : Fin K → ℕ} (A : ∀ k, Matrix ιr (Fin (L k)) ℂ)
    (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ) (z : ℝ) (k : Fin K)
    (X : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ) :
    stochG A Atilde z k X =
      (M k : ℝ)⁻¹ * (A k * (A k)ᴴ * resolventMat (sumFactorMatrix A X Atilde) z).trace.re := by
  rfl

/-- Expectation `ḡ_k(z) = 𝔼[g_k(X)]`. -/
def stochGBar {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr] [Fintype ιt]
    {L M : Fin K → ℕ} (A : ∀ k, Matrix ιr (Fin (L k)) ℂ)
    (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ) (z : ℝ) (k : Fin K) : ℝ :=
  ∫ X, stochG A Atilde z k X ∂stochGaussianMeasure L M

/-- Definitional unfolding of `stochGBar`. -/
theorem stochGBar_def {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr] [Fintype ιt]
    {L M : Fin K → ℕ} (A : ∀ k, Matrix ιr (Fin (L k)) ℂ)
    (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ) (z : ℝ) (k : Fin K) :
    stochGBar A Atilde z k = ∫ X, stochG A Atilde z k X ∂stochGaussianMeasure L M := by
  rfl

/-- Intermediate transmit-side matrix `Ψ̃(z) = -z⁻¹ (I + ∑_k ḡ_k Ω̃_k)⁻¹`. -/
def stochPsiTilde {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (z : ℝ) : Matrix ιt ιt ℂ :=
  thetaTransmit (fun k ↦ (Atilde k)ᴴ * Atilde k) z (stochGBar A Atilde z)

/-- Definitional unfolding of `stochPsiTilde`. -/
theorem stochPsiTilde_def {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ) (z : ℝ) :
    stochPsiTilde A Atilde z =
      thetaTransmit (fun k ↦ (Atilde k)ᴴ * Atilde k) z (stochGBar A Atilde z) := by
  rfl

/-- Intermediate transmit-side trace parameter `g̃_k(z) = M_k⁻¹ Re Tr(Ω̃_k Ψ̃(z))`. -/
def stochGTilde {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (z : ℝ) (k : Fin K) : ℝ :=
  (M k : ℝ)⁻¹ * ((Atilde k)ᴴ * Atilde k * stochPsiTilde A Atilde z).trace.re

/-- Definitional unfolding of `stochGTilde`. -/
theorem stochGTilde_def {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (z : ℝ) (k : Fin K) :
    stochGTilde A Atilde z k =
      (M k : ℝ)⁻¹ * ((Atilde k)ᴴ * Atilde k * stochPsiTilde A Atilde z).trace.re := by
  rfl

/-- Intermediate receive-side matrix `Ψ(z) = -z⁻¹ (I + ∑_k g̃_k Ω_k)⁻¹`. -/
def stochPsi {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (z : ℝ) : Matrix ιr ιr ℂ :=
  thetaReceive (fun k ↦ A k * (A k)ᴴ) z (stochGTilde A Atilde z)

/-- Definitional unfolding of `stochPsi`. -/
theorem stochPsi_def {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ) (z : ℝ) :
    stochPsi A Atilde z =
      thetaReceive (fun k ↦ A k * (A k)ᴴ) z (stochGTilde A Atilde z) := by
  rfl

/-- Random trace functional `h_k(X) = Tr(Q(X) Z(X) Ω̃_k Ψ̃(z) Z(X)ᴴ Ψ(z) R)`. -/
def stochH {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (z : ℝ) (R : Matrix ιr ιr ℂ) (k : Fin K)
    (X : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ) : ℂ :=
  (resolventMat (sumFactorMatrix A X Atilde) z * sumFactorMatrix A X Atilde *
    ((Atilde k)ᴴ * Atilde k) * stochPsiTilde A Atilde z * (sumFactorMatrix A X Atilde)ᴴ *
    stochPsi A Atilde z * R).trace

/-- Definitional unfolding of `stochH`. -/
theorem stochH_def {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (z : ℝ) (R : Matrix ιr ιr ℂ) (k : Fin K) :
    stochH A Atilde z R k = fun X ↦
      (resolventMat (sumFactorMatrix A X Atilde) z * sumFactorMatrix A X Atilde *
        ((Atilde k)ᴴ * Atilde k) * stochPsiTilde A Atilde z * (sumFactorMatrix A X Atilde)ᴴ *
        stochPsi A Atilde z * R).trace := by
  rfl

/-- Evaluation formula for `stochH`. -/
@[simp]
theorem stochH_apply {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (z : ℝ) (R : Matrix ιr ιr ℂ) (k : Fin K)
    (X : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ) :
    stochH A Atilde z R k X =
      (resolventMat (sumFactorMatrix A X Atilde) z * sumFactorMatrix A X Atilde *
        ((Atilde k)ᴴ * Atilde k) * stochPsiTilde A Atilde z * (sumFactorMatrix A X Atilde)ᴴ *
        stochPsi A Atilde z * R).trace := by
  rfl

/-! ### 1. Uniform Deterministic Operator Bounds -/

private lemma trace_mul_im_eq_zero_of_isHermitian {ι : Type*} [Fintype ι]
    {S T : Matrix ι ι ℂ} (hS : S.IsHermitian) (hT : T.IsHermitian) :
    (S * T).trace.im = 0 := by
  have hconj : star (S * T).trace = (S * T).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hT.eq, hS.eq,
      Matrix.trace_mul_comm]
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private lemma ofReal_re_trace_mul_of_isHermitian {ι : Type*} [Fintype ι]
    {S T : Matrix ι ι ℂ} (hS : S.IsHermitian) (hT : T.IsHermitian) :
    (((S * T).trace.re : ℝ) : ℂ) = (S * T).trace := by
  apply Complex.ext
  · simp
  · simp [trace_mul_im_eq_zero_of_isHermitian hS hT]

private lemma l2_opNorm_eq_zero_of_isEmpty {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (h : IsEmpty m ∨ IsEmpty n) (A : Matrix m n ℂ) :
    ‖A‖ = 0 := by
  have hA : A = 0 := by
    ext i j
    rcases h with hm | hn
    · exact hm.elim i
    · exact hn.elim j
  rw [hA, norm_zero]

private lemma l2_opNorm_le_of_posSemidef_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hsub : ((c : ℂ) • (1 : Matrix ι ι ℂ) - P).PosSemidef) : ‖P‖ ≤ c := by
  by_cases hι : Nonempty ι
  · rw [hP.l2_opNorm_eq_maxEigenvalue]
    have hneg : (-P).IsHermitian := hP.isHermitian.neg
    have hshift : ((c : ℂ) • (1 : Matrix ι ι ℂ) - P) = (c : ℂ) • (1 : Matrix ι ι ℂ) + (-P) :=
      sub_eq_add_neg _ _
    have hmin : 0 ≤ (hneg.smul_one_add c).minEigenvalue :=
      (hneg.smul_one_add c).posSemidef_iff_minEigenvalue_nonneg.mp (hshift ▸ hsub)
    rw [hneg.minEigenvalue_smul_one_add, hP.isHermitian.minEigenvalue_neg] at hmin
    linarith
  · rw [not_nonempty_iff] at hι
    rw [l2_opNorm_eq_zero_of_isEmpty (Or.inl hι)]
    exact hc

private lemma l2_opNorm_mul_conjTranspose_self_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (B : Matrix m n ℂ) : ‖B * Bᴴ‖ = ‖B‖ * ‖B‖ := by
  simpa [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] using
    Matrix.l2_opNorm_conjTranspose_mul_self Bᴴ

/-- Resolvent identity `Q * (Z * Zᴴ) = 1 + z • Q`. -/
theorem resolventMat_mul_self_conjTranspose {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] (Z : Matrix ιr ιt ℂ) {z : ℝ} (hz : z < 0) :
    resolventMat Z z * (Z * Zᴴ) = 1 + (z : ℂ) • resolventMat Z z := by
  have hu : IsUnit (((-z : ℝ) : ℂ) • (1 : Matrix ιr ιr ℂ) + Z * Zᴴ) :=
    (posDef_neg_smul_add_mul_conjTranspose Z hz).isUnit
  have h1 : resolventMat Z z * (((-z : ℝ) : ℂ) • (1 : Matrix ιr ιr ℂ) + Z * Zᴴ) = 1 := by
    rw [resolventMat_def]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at h1
  have h2 : resolventMat Z z * (Z * Zᴴ) = 1 - ((-z : ℝ) : ℂ) • resolventMat Z z :=
    eq_sub_of_add_eq' h1
  rw [h2, sub_eq_add_neg, ← neg_smul]
  simp

/-- Uniform operator-norm bound `‖resolventMat Z z‖ ≤ (-z)⁻¹` for `z < 0`. -/
theorem l2_opNorm_resolventMat_le {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] (Z : Matrix ιr ιt ℂ) {z : ℝ} (hz : z < 0) :
    ‖resolventMat Z z‖ ≤ (-z)⁻¹ := by
  have ht : 0 < -z := neg_pos.mpr hz
  by_cases hι : Nonempty ιr
  · have hM := posDef_neg_smul_add_mul_conjTranspose Z hz
    rw [resolventMat_def, hM.l2_opNorm_inv_eq_inv_minEigenvalue]
    have hZ := Matrix.posSemidef_self_mul_conjTranspose Z
    have hminZ : 0 ≤ hZ.isHermitian.minEigenvalue :=
      hZ.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hZ
    have hminM : -z ≤ hM.isHermitian.minEigenvalue := by
      have hcongr : hM.isHermitian.minEigenvalue =
          (hZ.isHermitian.smul_one_add (-z)).minEigenvalue := rfl
      rw [hcongr, hZ.isHermitian.minEigenvalue_smul_one_add]
      linarith
    exact inv_anti₀ ht hminM
  · rw [not_nonempty_iff] at hι
    rw [l2_opNorm_eq_zero_of_isEmpty (Or.inl hι)]
    exact inv_nonneg.mpr ht.le

/-- Loewner upper bound `resolventMat Z z ≤ (-z)⁻¹ • 1` for `z < 0`. -/
theorem resolventMat_le_inv_neg_smul_one {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] (Z : Matrix ιr ιt ℂ) {z : ℝ} (hz : z < 0) :
    resolventMat Z z ≤ (((-z)⁻¹ : ℝ) : ℂ) • (1 : Matrix ιr ιr ℂ) := by
  rw [Matrix.le_iff]
  by_cases hι : Nonempty ιr
  · have hQ := (resolventMat_posDef Z hz).posSemidef
    have hnorm : hQ.isHermitian.maxEigenvalue ≤ (-z)⁻¹ := by
      rw [← hQ.l2_opNorm_eq_maxEigenvalue]; exact l2_opNorm_resolventMat_le Z hz
    have hneg : (-resolventMat Z z).IsHermitian := hQ.isHermitian.neg
    have hsub : (((-z)⁻¹ : ℝ) : ℂ) • (1 : Matrix ιr ιr ℂ) - resolventMat Z z =
        (((-z)⁻¹ : ℝ) : ℂ) • (1 : Matrix ιr ιr ℂ) + (-resolventMat Z z) := sub_eq_add_neg _ _
    rw [hsub]
    refine (hneg.smul_one_add (-z)⁻¹).posSemidef_iff_minEigenvalue_nonneg.mpr ?_
    rw [hneg.minEigenvalue_smul_one_add, hQ.isHermitian.minEigenvalue_neg]
    linarith
  · rw [not_nonempty_iff] at hι
    have hzero : (((-z)⁻¹ : ℝ) : ℂ) • (1 : Matrix ιr ιr ℂ) - resolventMat Z z = 0 := by
      ext i; exact hι.elim i
    rw [hzero]; exact Matrix.PosSemidef.zero

/-- Spectral quadratic bound `4 * (-z) • (Q Z * (Q Z)ᴴ) ≤ 1` for `z < 0`. -/
theorem four_neg_mul_resolventMat_mul_le_one {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] (Z : Matrix ιr ιt ℂ) {z : ℝ} (hz : z < 0) :
    (((4 * (-z) : ℝ) : ℂ) • ((resolventMat Z z * Z) * (resolventMat Z z * Z)ᴴ)) ≤ 1 := by
  rw [Matrix.le_iff]
  set Q := resolventMat Z z
  have hQh : Q.IsHermitian := (resolventMat_posDef Z hz).isHermitian
  have hQZZQ : (Q * Z) * (Q * Z)ᴴ = Q - ((-z : ℝ) : ℂ) • (Q * Q) := by
    rw [Matrix.conjTranspose_mul, hQh.eq, ← Matrix.mul_assoc, Matrix.mul_assoc Q Z Zᴴ,
      resolventMat_mul_self_conjTranspose Z hz, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
    simp [Q, sub_eq_add_neg]
  set S : Matrix ιr ιr ℂ := 1 - ((2 * (-z) : ℝ) : ℂ) • Q
  have hSh : S.IsHermitian := by
    have h1 : (1 : Matrix ιr ιr ℂ).IsHermitian := Matrix.isHermitian_one
    have h2 : (((2 * (-z) : ℝ) : ℂ) • Q).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        hQh.eq]
    exact h1.sub h2
  have hid : (1 : Matrix ιr ιr ℂ) - ((4 * (-z) : ℝ) : ℂ) • ((Q * Z) * (Q * Z)ᴴ) = S * Sᴴ := by
    rw [hSh.eq, hQZZQ]
    simp only [S, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    push_cast
    ring
  rw [hid]
  exact Matrix.posSemidef_self_mul_conjTranspose S

/-- Uniform bound `‖resolventMat Z z * Z‖ ≤ (2 * √(-z))⁻¹` for `z < 0`. -/
theorem l2_opNorm_resolventMat_mul_le {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt]
    (Z : Matrix ιr ιt ℂ) {z : ℝ} (hz : z < 0) :
    ‖resolventMat Z z * Z‖ ≤ (2 * Real.sqrt (-z))⁻¹ := by
  have ht : 0 < -z := neg_pos.mpr hz
  have h4t : 0 < 4 * (-z) := by linarith
  have hle := Matrix.le_iff.mp (four_neg_mul_resolventMat_mul_le_one Z hz)
  have hpsd : (resolventMat Z z * Z * (resolventMat Z z * Z)ᴴ).PosSemidef :=
    Matrix.posSemidef_self_mul_conjTranspose _
  have hsub : (((4 * (-z))⁻¹ : ℝ) : ℂ) • (1 : Matrix ιr ιr ℂ) -
      (resolventMat Z z * Z) * (resolventMat Z z * Z)ᴴ =
      (((4 * (-z))⁻¹ : ℝ) : ℂ) •
        (1 - ((4 * (-z) : ℝ) : ℂ) • ((resolventMat Z z * Z) * (resolventMat Z z * Z)ᴴ)) := by
    rw [smul_sub, smul_smul]
    have hmul : (((4 * (-z))⁻¹ : ℝ) : ℂ) * ((4 * (-z) : ℝ) : ℂ) = 1 := by
      exact_mod_cast inv_mul_cancel₀ h4t.ne'
    rw [hmul, one_smul]
  have hsub_psd : ((((4 * (-z))⁻¹ : ℝ) : ℂ) • (1 : Matrix ιr ιr ℂ) -
      (resolventMat Z z * Z) * (resolventMat Z z * Z)ᴴ).PosSemidef := by
    rw [hsub]
    exact hle.smul (Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr h4t.le, rfl⟩)
  have hnorm_sq : ‖resolventMat Z z * Z‖ ^ 2 ≤ (4 * (-z))⁻¹ := by
    rw [sq, ← l2_opNorm_mul_conjTranspose_self_eq]
    exact l2_opNorm_le_of_posSemidef_sub hpsd (inv_nonneg.mpr h4t.le) hsub_psd
  have hrhs_sq : ((2 * Real.sqrt (-z))⁻¹) ^ 2 = (4 * (-z))⁻¹ := by
    rw [inv_pow, mul_pow, Real.sq_sqrt ht.le]; norm_num
  have hrhs_nn : 0 ≤ (2 * Real.sqrt (-z))⁻¹ := by positivity
  nlinarith [norm_nonneg (resolventMat Z z * Z), hnorm_sq, hrhs_sq, hrhs_nn]

/-- Uniform bound `‖Zᴴ * resolventMat Z z * Z‖ ≤ 1` for `z < 0`. -/
theorem l2_opNorm_conjTranspose_mul_resolventMat_mul_le {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt]
    (Z : Matrix ιr ιt ℂ) {z : ℝ} (hz : z < 0) :
    ‖Zᴴ * resolventMat Z z * Z‖ ≤ 1 := by
  have ht : 0 < -z := neg_pos.mpr hz
  set Q := resolventMat Z z
  have hQ : Q.PosDef := resolventMat_posDef Z hz
  set S : Matrix ιr ιr ℂ := CFC.sqrt Q
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)
  have hSh : S.IsHermitian := hS_psd.isHermitian
  have hSS : S * S = Q := CFC.sqrt_mul_sqrt_self Q (Matrix.nonneg_iff_posSemidef.mpr hQ.posSemidef)
  set M := ((-z : ℝ) : ℂ) • (1 : Matrix ιr ιr ℂ) + Z * Zᴴ
  have hM_unit : IsUnit M := (posDef_neg_smul_add_mul_conjTranspose Z hz).isUnit
  have hMQ : M * Q = 1 := by
    rw [show Q = M⁻¹ from resolventMat_def Z z]
    exact Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det _).mp hM_unit)
  have hSMS : S * M * S = 1 := by
    have hleft : (M * S) * S = 1 := by rw [Matrix.mul_assoc, hSS, hMQ]
    rw [Matrix.mul_assoc]
    exact mul_eq_one_comm.mp hleft
  set B : Matrix ιr ιt ℂ := S * Z
  have hBBH : B * Bᴴ = S * (Z * Zᴴ) * S := by
    simp only [B, Matrix.conjTranspose_mul, hSh.eq, Matrix.mul_assoc]
  have hBHB : Bᴴ * B = Zᴴ * Q * Z := by
    simp only [B, Matrix.conjTranspose_mul, hSh.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S S Z, hSS]
  have hsub : (1 : Matrix ιr ιr ℂ) - B * Bᴴ = ((-z : ℝ) : ℂ) • Q := by
    rw [← hSMS, hBBH]
    calc S * M * S - S * (Z * Zᴴ) * S = S * (M - Z * Zᴴ) * S := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = S * (((-z : ℝ) : ℂ) • (1 : Matrix ιr ιr ℂ)) * S := by simp [M]
      _ = ((-z : ℝ) : ℂ) • (S * S) := by rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = ((-z : ℝ) : ℂ) • Q := by rw [hSS]
  have hsub_psd : ((1 : ℂ) • (1 : Matrix ιr ιr ℂ) - B * Bᴴ).PosSemidef := by
    rw [one_smul, hsub]
    exact hQ.posSemidef.smul (Complex.nonneg_iff.mpr ⟨ht.le, rfl⟩)
  have hBBH_le : ‖B * Bᴴ‖ ≤ 1 :=
    l2_opNorm_le_of_posSemidef_sub (Matrix.posSemidef_self_mul_conjTranspose B) zero_le_one hsub_psd
  rw [← hBHB, Matrix.l2_opNorm_conjTranspose_mul_self, ← l2_opNorm_mul_conjTranspose_self_eq]
  exact hBBH_le

/-- Uniform bound `‖1 - Zᴴ * resolventMat Z z * Z‖ ≤ 1` for `z < 0`. -/
theorem l2_opNorm_one_sub_conjTranspose_mul_resolventMat_mul_le {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt]
    (Z : Matrix ιr ιt ℂ) {z : ℝ} (hz : z < 0) :
    ‖(1 : Matrix ιt ιt ℂ) - Zᴴ * resolventMat Z z * Z‖ ≤ 1 := by
  have hP : (Zᴴ * resolventMat Z z * Z).PosSemidef :=
    (resolventMat_posDef Z hz).posSemidef.conjTranspose_mul_mul_same Z
  have hle1 : ‖Zᴴ * resolventMat Z z * Z‖ ≤ 1 :=
    l2_opNorm_conjTranspose_mul_resolventMat_mul_le Z hz
  have hsub_psd : ((1 : Matrix ιt ιt ℂ) - Zᴴ * resolventMat Z z * Z).PosSemidef := by
    by_cases hι : Nonempty ιt
    · have hmax : hP.isHermitian.maxEigenvalue ≤ 1 := by
        rw [← hP.l2_opNorm_eq_maxEigenvalue]; exact hle1
      have hneg := hP.isHermitian.neg
      rw [show (1 : Matrix ιt ιt ℂ) - Zᴴ * resolventMat Z z * Z =
          ((1 : ℝ) : ℂ) • (1 : Matrix ιt ιt ℂ) + -(Zᴴ * resolventMat Z z * Z) by
            simp [sub_eq_add_neg]]
      refine (hneg.smul_one_add 1).posSemidef_iff_minEigenvalue_nonneg.mpr ?_
      rw [hneg.minEigenvalue_smul_one_add, hP.isHermitian.minEigenvalue_neg]
      linarith
    · rw [not_nonempty_iff] at hι
      have h0 : (1 : Matrix ιt ιt ℂ) - Zᴴ * resolventMat Z z * Z = 0 := by ext i; exact hι.elim i
      rw [h0]; exact Matrix.PosSemidef.zero
  have h1sub : ((1 : ℂ) • (1 : Matrix ιt ιt ℂ) -
      ((1 : Matrix ιt ιt ℂ) - Zᴴ * resolventMat Z z * Z)).PosSemidef := by
    simpa [one_smul] using hP
  exact l2_opNorm_le_of_posSemidef_sub hsub_psd zero_le_one h1sub

private lemma l2_opNorm_inv_one_add_sum_le {K : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Fin K → Matrix ι ι ℂ} (hΩ : ∀ k, (Ω k).PosSemidef)
    {δ : Fin K → ℝ} (hδ : ∀ k, 0 ≤ δ k) :
    ‖(1 + ∑ k : Fin K, (δ k : ℂ) • Ω k)⁻¹‖ ≤ 1 := by
  by_cases hι : Nonempty ι
  · have hsum : (∑ k : Fin K, (δ k : ℂ) • Ω k).PosSemidef :=
      Matrix.posSemidef_sum Finset.univ fun k _ ↦
        (hΩ k).smul (Complex.nonneg_iff.mpr ⟨hδ k, rfl⟩)
    have hM : (1 + ∑ k : Fin K, (δ k : ℂ) • Ω k).PosDef := Matrix.PosDef.one.add_posSemidef hsum
    rw [hM.l2_opNorm_inv_eq_inv_minEigenvalue]
    have hmin_sum : 0 ≤ hsum.isHermitian.minEigenvalue :=
      hsum.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hsum
    have hminM : 1 ≤ hM.isHermitian.minEigenvalue := by
      have hcongr : hM.isHermitian.minEigenvalue =
          (hsum.isHermitian.smul_one_add 1).minEigenvalue := by
        apply Matrix.IsHermitian.minEigenvalue_congr; simp
      rw [hcongr, hsum.isHermitian.minEigenvalue_smul_one_add]
      linarith
    simpa using inv_anti₀ zero_lt_one hminM
  · rw [not_nonempty_iff] at hι
    rw [l2_opNorm_eq_zero_of_isEmpty (Or.inl hι)]
    exact zero_le_one

/-- Operator-norm bound `‖thetaReceive Ω z δtilde‖ ≤ (-z)⁻¹`. -/
theorem l2_opNorm_thetaReceive_le {K : ℕ} {ιr : Type*} [Fintype ιr] [DecidableEq ιr]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef)
    {z : ℝ} (hz : z < 0) {δtilde : Fin K → ℝ} (hδ : ∀ k, 0 ≤ δtilde k) :
    ‖thetaReceive Ω z δtilde‖ ≤ (-z)⁻¹ := by
  rw [thetaReceive_def, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hpos : 0 < -z⁻¹ := neg_pos.mpr (inv_neg''.mpr hz)
  rw [abs_of_pos hpos, ← inv_neg]
  simpa using mul_le_mul_of_nonneg_left (l2_opNorm_inv_one_add_sum_le hΩ hδ) hpos.le

/-- Operator-norm bound `‖thetaTransmit Ωtilde z δ‖ ≤ (-z)⁻¹`. -/
theorem l2_opNorm_thetaTransmit_le {K : ℕ} {ιt : Type*} [Fintype ιt] [DecidableEq ιt]
    {Ωtilde : Fin K → Matrix ιt ιt ℂ} (hΩ : ∀ k, (Ωtilde k).PosSemidef)
    {z : ℝ} (hz : z < 0) {δ : Fin K → ℝ} (hδ : ∀ k, 0 ≤ δ k) :
    ‖thetaTransmit Ωtilde z δ‖ ≤ (-z)⁻¹ := by
  rw [thetaTransmit_def, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hpos : 0 < -z⁻¹ := neg_pos.mpr (inv_neg''.mpr hz)
  rw [abs_of_pos hpos, ← inv_neg]
  simpa using mul_le_mul_of_nonneg_left (l2_opNorm_inv_one_add_sum_le hΩ hδ) hpos.le

/-- Nonnegativity of `stochG`. -/
theorem stochG_nonneg {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr] [Fintype ιt]
    {L M : Fin K → ℕ} (A : ∀ k, Matrix ιr (Fin (L k)) ℂ)
    (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ) {z : ℝ} (hz : z < 0) (k : Fin K)
    (X : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ) :
    0 ≤ stochG A Atilde z k X := by
  rw [stochG_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    ((Matrix.posSemidef_self_mul_conjTranspose (A k)).re_trace_mul_nonneg
      (resolventMat_posDef _ hz).posSemidef)

/-- Uniform upper bound on `stochG`. -/
theorem stochG_le {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr] [Fintype ιt]
    {L M : Fin K → ℕ} (A : ∀ k, Matrix ιr (Fin (L k)) ℂ)
    (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ) {z : ℝ} (hz : z < 0) (k : Fin K)
    (X : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ) :
    stochG A Atilde z k X ≤
      (M k : ℝ)⁻¹ * (Fintype.card ιr : ℝ) * ‖A k * (A k)ᴴ‖ * (-z)⁻¹ := by
  rw [stochG_apply]
  have h1 : (A k * (A k)ᴴ * resolventMat (sumFactorMatrix A X Atilde) z).trace.re ≤
      (Fintype.card ιr : ℝ) * ‖A k * (A k)ᴴ‖ * (-z)⁻¹ := by
    calc (A k * (A k)ᴴ * resolventMat (sumFactorMatrix A X Atilde) z).trace.re
        ≤ ‖(A k * (A k)ᴴ * resolventMat (sumFactorMatrix A X Atilde) z).trace‖ :=
          Complex.re_le_norm _
      _ ≤ (Fintype.card ιr : ℝ) * ‖A k * (A k)ᴴ * resolventMat (sumFactorMatrix A X Atilde) z‖ :=
          Matrix.norm_trace_le_card_mul_l2_opNorm _
      _ ≤ (Fintype.card ιr : ℝ) * (‖A k * (A k)ᴴ‖ *
            ‖resolventMat (sumFactorMatrix A X Atilde) z‖) :=
          mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (Nat.cast_nonneg _)
      _ ≤ (Fintype.card ιr : ℝ) * (‖A k * (A k)ᴴ‖ * (-z)⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (l2_opNorm_resolventMat_le _ hz) (norm_nonneg _))
            (Nat.cast_nonneg _)
      _ = (Fintype.card ιr : ℝ) * ‖A k * (A k)ᴴ‖ * (-z)⁻¹ := by ring
  calc (M k : ℝ)⁻¹ * (A k * (A k)ᴴ * resolventMat (sumFactorMatrix A X Atilde) z).trace.re
      ≤ (M k : ℝ)⁻¹ * ((Fintype.card ιr : ℝ) * ‖A k * (A k)ᴴ‖ * (-z)⁻¹) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (M k : ℝ)⁻¹ * (Fintype.card ιr : ℝ) * ‖A k * (A k)ᴴ‖ * (-z)⁻¹ := by ring

/-- Nonnegativity of `stochGBar`. -/
theorem stochGBar_nonneg {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr] [Fintype ιt]
    {L M : Fin K → ℕ} (A : ∀ k, Matrix ιr (Fin (L k)) ℂ)
    (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ) {z : ℝ} (hz : z < 0) (k : Fin K) :
    0 ≤ stochGBar A Atilde z k := by
  rw [stochGBar_def]
  exact integral_nonneg fun X ↦ stochG_nonneg A Atilde hz k X

/-- Positive definiteness of `stochPsiTilde`. -/
theorem stochPsiTilde_posDef {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) :
    (stochPsiTilde A Atilde z).PosDef :=
  thetaTransmit_posDef (fun k ↦ Matrix.posSemidef_conjTranspose_mul_self (Atilde k)) hz
    (stochGBar_nonneg A Atilde hz)

/-- Operator-norm bound `‖stochPsiTilde‖ ≤ (-z)⁻¹`. -/
theorem l2_opNorm_stochPsiTilde_le {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) :
    ‖stochPsiTilde A Atilde z‖ ≤ (-z)⁻¹ :=
  l2_opNorm_thetaTransmit_le (fun k ↦ Matrix.posSemidef_conjTranspose_mul_self (Atilde k)) hz
    (stochGBar_nonneg A Atilde hz)

/-- Nonnegativity of `stochGTilde`. -/
theorem stochGTilde_nonneg {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) (k : Fin K) :
    0 ≤ stochGTilde A Atilde z k := by
  rw [stochGTilde_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    ((Matrix.posSemidef_conjTranspose_mul_self (Atilde k)).re_trace_mul_nonneg
      (stochPsiTilde_posDef A Atilde hz).posSemidef)

/-- Positive definiteness of `stochPsi`. -/
theorem stochPsi_posDef {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) :
    (stochPsi A Atilde z).PosDef :=
  thetaReceive_posDef (fun k ↦ Matrix.posSemidef_self_mul_conjTranspose (A k)) hz
    (stochGTilde_nonneg A Atilde hz)

/-- Operator-norm bound `‖stochPsi‖ ≤ (-z)⁻¹`. -/
theorem l2_opNorm_stochPsi_le {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) :
    ‖stochPsi A Atilde z‖ ≤ (-z)⁻¹ :=
  l2_opNorm_thetaReceive_le (fun k ↦ Matrix.posSemidef_self_mul_conjTranspose (A k)) hz
    (stochGTilde_nonneg A Atilde hz)

/-! ### 2. Smoothness and Exact Wirtinger Derivatives -/

private lemma sumFactorMatrix_single {K : ℕ} {ιr ιt : Type*} {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (l : Fin K) (t : Fin (L l)) (m : Fin (M l)) :
    sumFactorMatrix A (Pi.single l (Matrix.single t m (1 : ℂ))) Atilde =
      A l * Matrix.single t m (1 : ℂ) * Atilde l := by
  rw [sumFactorMatrix_def, Finset.sum_eq_single l]
  · simp
  · intro k _ hkl; simp [Pi.single_eq_of_ne hkl]
  · intro hl; exact (hl (Finset.mem_univ l)).elim

private lemma conjTranspose_matrix_single_one {l m : ℕ} (t : Fin l) (j : Fin m) :
    (Matrix.single t j (1 : ℂ))ᴴ = Matrix.single j t (1 : ℂ) := by
  ext a b
  simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]

private lemma trace_mul_matrix_single_one {l m : ℕ} (B : Matrix (Fin m) (Fin l) ℂ)
    (t : Fin l) (j : Fin m) :
    (B * Matrix.single t j (1 : ℂ)).trace = B j t := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single t]
    · simp
    · intro b _ hbt; simp [hbt.symm]
    · intro ht; exact (ht (Finset.mem_univ t)).elim
  · intro a _ haj
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [haj.symm]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private def sumFactorCLM {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [Fintype ιt] [DecidableEq ιt]
    {L M : Fin K → ℕ} (A : ∀ k, Matrix ιr (Fin (L k)) ℂ)
    (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ) :
    (∀ k : Fin K, Matrix (Fin (L k)) (Fin (M k)) ℂ) →L[ℂ] Matrix ιr ιt ℂ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ sumFactorMatrix A X Atilde
      map_add' := fun X Y ↦ by
        simp [sumFactorMatrix_def, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
      map_smul' := fun c X ↦ by
        simp [sumFactorMatrix_def, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum] }
    (∑ k : Fin K, ‖A k‖ * ‖Atilde k‖) fun X ↦ by
      calc ‖sumFactorMatrix A X Atilde‖
          ≤ ∑ k : Fin K, ‖A k * X k * Atilde k‖ := by
            rw [sumFactorMatrix_def]; exact norm_sum_le _ _
        _ ≤ ∑ k : Fin K, ‖A k‖ * ‖Atilde k‖ * ‖X‖ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have h1 := (Matrix.l2_opNorm_mul (A k * X k) (Atilde k)).trans
              (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul (A k) (X k)) (norm_nonneg _))
            have h2 : ‖A k‖ * ‖X k‖ * ‖Atilde k‖ ≤ ‖A k‖ * ‖X‖ * ‖Atilde k‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (norm_le_pi_norm X k) (norm_nonneg _)) (norm_nonneg _)
            linarith [h1.trans h2]
        _ = (∑ k : Fin K, ‖A k‖ * ‖Atilde k‖) * ‖X‖ := by rw [Finset.sum_mul]

private def matrixEntryCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (i : m) (j : n) : Matrix m n ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun B ↦ B i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun B ↦ by rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm B i j

private def matrixTraceCLM (n : Type*) [Fintype n] [DecidableEq n] : Matrix n n ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := Matrix.trace
      map_add' := Matrix.trace_add
      map_smul' := fun c B ↦ by simp [Matrix.trace_smul] }
    (Fintype.card n : ℝ) Matrix.norm_trace_le_card_mul_l2_opNorm

private def matrixMulLeftCLM {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] (B : Matrix m n ℂ) :
    Matrix n p ℂ →L[ℂ] Matrix m p ℂ :=
  LinearMap.mkContinuous
    { toFun := fun C ↦ B * C
      map_add' := Matrix.mul_add B
      map_smul' := Matrix.mul_smul B }
    ‖B‖ (Matrix.l2_opNorm_mul B)

private def matrixMulRightCLM {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] (C : Matrix n p ℂ) :
    Matrix m n ℂ →L[ℂ] Matrix m p ℂ :=
  LinearMap.mkContinuous
    { toFun := fun B ↦ B * C
      map_add' := fun X Y ↦ Matrix.add_mul X Y C
      map_smul' := fun c X ↦ Matrix.smul_mul c X C }
    ‖C‖ fun B ↦ (Matrix.l2_opNorm_mul B C).trans_eq (mul_comm _ _)

private lemma wirtingerDeriv_comp_clm {E W₁ W₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W₁] [NormedSpace ℂ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℂ W₂]
    (T : W₁ →L[ℂ] W₂) {f : E → W₁} {X : E} (hf : DifferentiableAt ℝ f X) (H : E) :
    wirtingerDeriv (fun Y ↦ T (f Y)) X H = T (wirtingerDeriv f X H) := by
  have hfd : HasFDerivAt (fun Y ↦ T (f Y)) ((T.restrictScalars ℝ).comp (fderiv ℝ f X)) X :=
    (T.restrictScalars ℝ).hasFDerivAt.comp X hf.hasFDerivAt
  rw [wirtingerDeriv_apply, wirtingerDeriv_apply, hfd.fderiv]
  simp [map_sub, map_smul]

private lemma conjWirtingerDeriv_comp_clm {E W₁ W₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W₁] [NormedSpace ℂ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℂ W₂]
    (T : W₁ →L[ℂ] W₂) {f : E → W₁} {X : E} (hf : DifferentiableAt ℝ f X) (H : E) :
    conjWirtingerDeriv (fun Y ↦ T (f Y)) X H = T (conjWirtingerDeriv f X H) := by
  have hfd : HasFDerivAt (fun Y ↦ T (f Y)) ((T.restrictScalars ℝ).comp (fderiv ℝ f X)) X :=
    (T.restrictScalars ℝ).hasFDerivAt.comp X hf.hasFDerivAt
  rw [conjWirtingerDeriv_apply, conjWirtingerDeriv_apply, hfd.fderiv]
  simp [map_add, map_smul]

private lemma wirtingerDeriv_matrix_mul {E m n p : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype m] [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
    {f : E → Matrix m n ℂ} {g : E → Matrix n p ℂ} {X : E}
    (hf : DifferentiableAt ℝ f X) (hg : DifferentiableAt ℝ g X) (H : E) :
    wirtingerDeriv (fun Y ↦ f Y * g Y) X H =
      f X * wirtingerDeriv g X H + wirtingerDeriv f X H * g X := by
  have hfd := hf.hasFDerivAt.matrix_mul hg.hasFDerivAt
  rw [wirtingerDeriv_apply, wirtingerDeriv_apply, wirtingerDeriv_apply, hfd.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, Matrix.mulLeftCLM_apply,
    Matrix.mulRightCLM_apply, smul_add, smul_sub, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  abel

private lemma conjWirtingerDeriv_matrix_mul {E m n p : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype m] [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
    {f : E → Matrix m n ℂ} {g : E → Matrix n p ℂ} {X : E}
    (hf : DifferentiableAt ℝ f X) (hg : DifferentiableAt ℝ g X) (H : E) :
    conjWirtingerDeriv (fun Y ↦ f Y * g Y) X H =
      f X * conjWirtingerDeriv g X H + conjWirtingerDeriv f X H * g X := by
  have hfd := hf.hasFDerivAt.matrix_mul hg.hasFDerivAt
  rw [conjWirtingerDeriv_apply, conjWirtingerDeriv_apply, conjWirtingerDeriv_apply, hfd.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, Matrix.mulLeftCLM_apply,
    Matrix.mulRightCLM_apply, smul_add, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  abel

private lemma wirtingerDeriv_matrix_inv {E n : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype n] [DecidableEq n]
    {f : E → Matrix n n ℂ} {X : E} (hf : DifferentiableAt ℝ f X) (hu : IsUnit (f X)) (H : E) :
    wirtingerDeriv (fun Y ↦ (f Y)⁻¹) X H = -(f X)⁻¹ * wirtingerDeriv f X H * (f X)⁻¹ := by
  have hfd := hf.hasFDerivAt.matrix_inv hu
  rw [wirtingerDeriv_apply, wirtingerDeriv_apply, hfd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    smul_sub, smul_neg, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.neg_mul]

private lemma conjWirtingerDeriv_matrix_inv {E n : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype n] [DecidableEq n]
    {f : E → Matrix n n ℂ} {X : E} (hf : DifferentiableAt ℝ f X) (hu : IsUnit (f X)) (H : E) :
    conjWirtingerDeriv (fun Y ↦ (f Y)⁻¹) X H = -(f X)⁻¹ * conjWirtingerDeriv f X H * (f X)⁻¹ := by
  have hfd := hf.hasFDerivAt.matrix_inv hu
  rw [conjWirtingerDeriv_apply, conjWirtingerDeriv_apply, hfd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    smul_add, smul_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.neg_mul]

private lemma wirtingerDeriv_sumFactorMatrix_apply {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (X H : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ) :
    wirtingerDeriv (fun Y ↦ sumFactorMatrix A Y Atilde) X H = sumFactorMatrix A H Atilde := by
  let T := sumFactorCLM A Atilde
  have hfd : fderiv ℝ (fun Y ↦ sumFactorMatrix A Y Atilde) X = T.restrictScalars ℝ :=
    (T.restrictScalars ℝ).hasFDerivAt.fderiv
  rw [wirtingerDeriv_apply, hfd]
  simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_smul, Complex.I_mul_I]
  change (2 : ℂ)⁻¹ • (T H - (-1 : ℂ) • T H) = T H
  rw [neg_smul, one_smul, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
  norm_num

private lemma conjWirtingerDeriv_sumFactorMatrix_apply {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (X H : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ) :
    conjWirtingerDeriv (fun Y ↦ sumFactorMatrix A Y Atilde) X H = 0 := by
  let T := sumFactorCLM A Atilde
  have hfd : fderiv ℝ (fun Y ↦ sumFactorMatrix A Y Atilde) X = T.restrictScalars ℝ :=
    (T.restrictScalars ℝ).hasFDerivAt.fderiv
  rw [conjWirtingerDeriv_apply, hfd]
  simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_smul, Complex.I_mul_I,
    neg_smul, one_smul, add_neg_cancel, smul_zero]

private lemma wirtingerDeriv_conjTranspose_sumFactorMatrix_apply {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (X H : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ) :
    wirtingerDeriv (fun Y ↦ (sumFactorMatrix A Y Atilde)ᴴ) X H = 0 := by
  classical
  let T := (Matrix.conjTransposeCLM ιr ιt).comp ((sumFactorCLM A Atilde).restrictScalars ℝ)
  have hfd : fderiv ℝ (fun Y ↦ (sumFactorMatrix A Y Atilde)ᴴ) X = T := T.hasFDerivAt.fderiv
  rw [wirtingerDeriv_apply, hfd]
  have hI : T (Complex.I • H) = (-Complex.I) • T H := by
    simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      Matrix.conjTransposeCLM_apply, map_smul, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_I]
  rw [hI, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, sub_self, smul_zero]

private lemma conjWirtingerDeriv_conjTranspose_sumFactorMatrix_apply {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (X H : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ) :
    conjWirtingerDeriv (fun Y ↦ (sumFactorMatrix A Y Atilde)ᴴ) X H =
      (sumFactorMatrix A H Atilde)ᴴ := by
  classical
  let T := (Matrix.conjTransposeCLM ιr ιt).comp ((sumFactorCLM A Atilde).restrictScalars ℝ)
  have hfd : fderiv ℝ (fun Y ↦ (sumFactorMatrix A Y Atilde)ᴴ) X = T := T.hasFDerivAt.fderiv
  rw [conjWirtingerDeriv_apply, hfd]
  have hI : T (Complex.I • H) = (-Complex.I) • T H := by
    simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      Matrix.conjTransposeCLM_apply, map_smul, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_I]
  rw [hI, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, ← two_smul ℂ, smul_smul]
  have h2 : (2 : ℂ)⁻¹ * 2 = 1 := by norm_num
  rw [h2, one_smul]; rfl

/-- `X ↦ sumFactorMatrix A X Atilde` has Wirtinger derivative `A l * E_{t,m} * Atilde l`. -/
theorem wirtingerDeriv_sumFactorMatrix_single {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (X : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ) (l : Fin K) (t : Fin (L l)) (m : Fin (M l)) :
    wirtingerDeriv (fun Y ↦ sumFactorMatrix A Y Atilde) X
        (Pi.single l (Matrix.single t m (1 : ℂ))) =
      A l * Matrix.single t m (1 : ℂ) * Atilde l := by
  rw [wirtingerDeriv_sumFactorMatrix_apply, sumFactorMatrix_single]

/-- `X ↦ sumFactorMatrix A X Atilde` is holomorphic, so its conjugate Wirtinger derivative is 0. -/
theorem conjWirtingerDeriv_sumFactorMatrix_single {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (X : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ) (l : Fin K) (t : Fin (L l)) (m : Fin (M l)) :
    conjWirtingerDeriv (fun Y ↦ sumFactorMatrix A Y Atilde) X
        (Pi.single l (Matrix.single t m (1 : ℂ))) = 0 :=
  conjWirtingerDeriv_sumFactorMatrix_apply A Atilde X _

/-- `X ↦ (sumFactorMatrix A X Atilde)ᴴ` is antiholomorphic, so its Wirtinger derivative is 0. -/
theorem wirtingerDeriv_conjTranspose_sumFactorMatrix_single {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (X : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ) (l : Fin K) (t : Fin (L l)) (m : Fin (M l)) :
    wirtingerDeriv (fun Y ↦ (sumFactorMatrix A Y Atilde)ᴴ) X
        (Pi.single l (Matrix.single t m (1 : ℂ))) = 0 :=
  wirtingerDeriv_conjTranspose_sumFactorMatrix_apply A Atilde X _

/-- `X ↦ (sumFactorMatrix A X Atilde)ᴴ` has conjugate Wirtinger derivative
`(Atilde l)ᴴ * E_{m,t} * (A l)ᴴ`. -/
theorem conjWirtingerDeriv_conjTranspose_sumFactorMatrix_single {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (X : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ) (l : Fin K) (t : Fin (L l)) (m : Fin (M l)) :
    conjWirtingerDeriv (fun Y ↦ (sumFactorMatrix A Y Atilde)ᴴ) X
        (Pi.single l (Matrix.single t m (1 : ℂ))) =
      (Atilde l)ᴴ * Matrix.single m t (1 : ℂ) * (A l)ᴴ := by
  rw [conjWirtingerDeriv_conjTranspose_sumFactorMatrix_apply, sumFactorMatrix_single,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, conjTranspose_matrix_single_one,
    Matrix.mul_assoc]

/-- `X ↦ resolventMat (sumFactorMatrix A X Atilde) z` is `C¹` over `ℝ` for `z < 0`. -/
theorem contDiff_resolventMat_sumFactorMatrix {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) :
    ContDiff ℝ 1 (fun X ↦ resolventMat (sumFactorMatrix A X Atilde) z) := by
  classical
  let Zf := fun X ↦ sumFactorMatrix A X Atilde
  have hZ : ContDiff ℝ 1 Zf := ((sumFactorCLM A Atilde).restrictScalars ℝ).contDiff
  have hZh : ContDiff ℝ 1 (fun X ↦ (Zf X)ᴴ) := (Matrix.conjTransposeCLM ιr ιt).contDiff.comp hZ
  have hM : ContDiff ℝ 1 (fun X ↦ ((-z : ℝ) : ℂ) • (1 : Matrix ιr ιr ℂ) + Zf X * (Zf X)ᴴ) :=
    contDiff_const.add (Matrix.isBoundedBilinearMap_matrix_mul.contDiff.comp (hZ.prodMk hZh))
  rw [contDiff_iff_contDiffAt]
  intro X
  obtain ⟨u, hu⟩ := (posDef_neg_smul_add_mul_conjTranspose (Zf X) hz).isUnit
  have hinv : ContDiffAt ℝ 1 Ring.inverse
      (((-z : ℝ) : ℂ) • (1 : Matrix ιr ιr ℂ) + Zf X * (Zf X)ᴴ) := by
    rw [← hu]; exact contDiffAt_ringInverse ℝ u
  have hfun : (fun Y ↦ resolventMat (sumFactorMatrix A Y Atilde) z) =
      fun Y ↦ Ring.inverse (((-z : ℝ) : ℂ) • (1 : Matrix ιr ιr ℂ) + Zf Y * (Zf Y)ᴴ) := by
    funext Y; rw [resolventMat_def, Matrix.nonsing_inv_eq_ringInverse]
  rw [hfun]
  exact hinv.comp X hM.contDiffAt

private lemma wirtingerDeriv_resolventMat_apply {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) (X H : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ) :
    wirtingerDeriv (fun Y ↦ resolventMat (sumFactorMatrix A Y Atilde) z) X H =
      -(resolventMat (sumFactorMatrix A X Atilde) z * sumFactorMatrix A H Atilde *
        (sumFactorMatrix A X Atilde)ᴴ * resolventMat (sumFactorMatrix A X Atilde) z) := by
  classical
  let Zf := fun Y ↦ sumFactorMatrix A Y Atilde
  let c : Matrix ιr ιr ℂ := ((-z : ℝ) : ℂ) • 1
  have hZ : DifferentiableAt ℝ Zf X := ((sumFactorCLM A Atilde).restrictScalars ℝ).differentiableAt
  have hZh : DifferentiableAt ℝ (fun Y ↦ (Zf Y)ᴴ) X :=
    (Matrix.conjTransposeCLM ιr ιt).differentiableAt.comp X hZ
  have hZZh : DifferentiableAt ℝ (fun Y ↦ Zf Y * (Zf Y)ᴴ) X :=
    (hZ.hasFDerivAt.matrix_mul hZh.hasFDerivAt).differentiableAt
  have hM : DifferentiableAt ℝ (fun Y ↦ c + Zf Y * (Zf Y)ᴴ) X := (differentiableAt_const c).add hZZh
  have hfun : (fun Y ↦ resolventMat (sumFactorMatrix A Y Atilde) z) =
      fun Y ↦ (c + Zf Y * (Zf Y)ᴴ)⁻¹ := funext fun Y ↦ resolventMat_def _ z
  rw [hfun, wirtingerDeriv_matrix_inv hM (posDef_neg_smul_add_mul_conjTranspose (Zf X) hz).isUnit]
  have hadd : wirtingerDeriv (fun Y ↦ c + Zf Y * (Zf Y)ᴴ) X H =
      wirtingerDeriv (fun Y ↦ Zf Y * (Zf Y)ᴴ) X H := by
    have hfun_add : (fun Y ↦ c + Zf Y * (Zf Y)ᴴ) =
        (fun _ ↦ c) + (fun Y ↦ Zf Y * (Zf Y)ᴴ) := rfl
    have h := DFunLike.congr_fun
      (wirtingerDeriv_add (g₁ := fun _ ↦ c) (g₂ := fun Y ↦ Zf Y * (Zf Y)ᴴ)
        (differentiableAt_const c) hZZh) H
    have hc : wirtingerDeriv (fun _ : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ ↦ c) X H = 0 := by
      rw [wirtingerDeriv_apply]; simp [fderiv_const_apply]
    simpa [hfun_add, hc] using h
  rw [hadd, wirtingerDeriv_matrix_mul hZ hZh, wirtingerDeriv_conjTranspose_sumFactorMatrix_apply,
    wirtingerDeriv_sumFactorMatrix_apply, Matrix.mul_zero, zero_add]
  simp only [resolventMat_def, c, Zf, Matrix.neg_mul, Matrix.mul_assoc]

private lemma conjWirtingerDeriv_resolventMat_apply {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) (X H : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ) :
    conjWirtingerDeriv (fun Y ↦ resolventMat (sumFactorMatrix A Y Atilde) z) X H =
      -(resolventMat (sumFactorMatrix A X Atilde) z * sumFactorMatrix A X Atilde *
        (sumFactorMatrix A H Atilde)ᴴ * resolventMat (sumFactorMatrix A X Atilde) z) := by
  classical
  let Zf := fun Y ↦ sumFactorMatrix A Y Atilde
  let c : Matrix ιr ιr ℂ := ((-z : ℝ) : ℂ) • 1
  have hZ : DifferentiableAt ℝ Zf X := ((sumFactorCLM A Atilde).restrictScalars ℝ).differentiableAt
  have hZh : DifferentiableAt ℝ (fun Y ↦ (Zf Y)ᴴ) X :=
    (Matrix.conjTransposeCLM ιr ιt).differentiableAt.comp X hZ
  have hZZh : DifferentiableAt ℝ (fun Y ↦ Zf Y * (Zf Y)ᴴ) X :=
    (hZ.hasFDerivAt.matrix_mul hZh.hasFDerivAt).differentiableAt
  have hM : DifferentiableAt ℝ (fun Y ↦ c + Zf Y * (Zf Y)ᴴ) X := (differentiableAt_const c).add hZZh
  have hfun : (fun Y ↦ resolventMat (sumFactorMatrix A Y Atilde) z) =
      fun Y ↦ (c + Zf Y * (Zf Y)ᴴ)⁻¹ := funext fun Y ↦ resolventMat_def _ z
  rw [hfun,
    conjWirtingerDeriv_matrix_inv hM (posDef_neg_smul_add_mul_conjTranspose (Zf X) hz).isUnit]
  have hadd : conjWirtingerDeriv (fun Y ↦ c + Zf Y * (Zf Y)ᴴ) X H =
      conjWirtingerDeriv (fun Y ↦ Zf Y * (Zf Y)ᴴ) X H := by
    have hfun_add : (fun Y ↦ c + Zf Y * (Zf Y)ᴴ) =
        (fun _ ↦ c) + (fun Y ↦ Zf Y * (Zf Y)ᴴ) := rfl
    have h := DFunLike.congr_fun
      (conjWirtingerDeriv_add (g₁ := fun _ ↦ c) (g₂ := fun Y ↦ Zf Y * (Zf Y)ᴴ)
        (differentiableAt_const c) hZZh) H
    have hc : conjWirtingerDeriv (fun _ : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ ↦ c) X H = 0 := by
      rw [conjWirtingerDeriv_apply]; simp [fderiv_const_apply]
    simpa [hfun_add, hc] using h
  rw [hadd, conjWirtingerDeriv_matrix_mul hZ hZh, conjWirtingerDeriv_sumFactorMatrix_apply,
    conjWirtingerDeriv_conjTranspose_sumFactorMatrix_apply, Matrix.zero_mul, add_zero]
  simp only [resolventMat_def, c, Zf, Matrix.neg_mul, Matrix.mul_assoc]

/-- Coordinate Wirtinger derivative of `X ↦ resolventMat (sumFactorMatrix A X Atilde) z`. -/
theorem wirtingerDeriv_resolventMat_single {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) (X : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ)
    (l : Fin K) (t : Fin (L l)) (m : Fin (M l)) :
    wirtingerDeriv (fun Y ↦ resolventMat (sumFactorMatrix A Y Atilde) z) X
        (Pi.single l (Matrix.single t m (1 : ℂ))) =
      -(resolventMat (sumFactorMatrix A X Atilde) z *
        (A l * Matrix.single t m (1 : ℂ) * Atilde l) *
        (sumFactorMatrix A X Atilde)ᴴ * resolventMat (sumFactorMatrix A X Atilde) z) := by
  rw [wirtingerDeriv_resolventMat_apply A Atilde hz, sumFactorMatrix_single]

/-- Coordinate conjugate Wirtinger derivative of
`X ↦ resolventMat (sumFactorMatrix A X Atilde) z`. -/
theorem conjWirtingerDeriv_resolventMat_single {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) (X : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ)
    (l : Fin K) (t : Fin (L l)) (m : Fin (M l)) :
    conjWirtingerDeriv (fun Y ↦ resolventMat (sumFactorMatrix A Y Atilde) z) X
        (Pi.single l (Matrix.single t m (1 : ℂ))) =
      -(resolventMat (sumFactorMatrix A X Atilde) z * sumFactorMatrix A X Atilde *
        ((Atilde l)ᴴ * Matrix.single m t (1 : ℂ) * (A l)ᴴ) *
        resolventMat (sumFactorMatrix A X Atilde) z) := by
  rw [conjWirtingerDeriv_resolventMat_apply A Atilde hz, sumFactorMatrix_single,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, conjTranspose_matrix_single_one]
  simp only [Matrix.mul_assoc]

/-- `stochG A Atilde z k` is `C¹` over `ℝ` for `z < 0`. -/
theorem contDiff_stochG {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) (k : Fin K) :
    ContDiff ℝ 1 (stochG A Atilde z k) := by
  have hQ := contDiff_resolventMat_sumFactorMatrix A Atilde hz
  have hprod : ContDiff ℝ 1 (fun X ↦ A k * (A k)ᴴ * resolventMat (sumFactorMatrix A X Atilde) z) :=
    Matrix.isBoundedBilinearMap_matrix_mul.contDiff.comp (contDiff_const.prodMk hQ)
  have htr : ContDiff ℝ 1 (fun X ↦
      (A k * (A k)ᴴ * resolventMat (sumFactorMatrix A X Atilde) z).trace.re) :=
    Complex.reCLM.contDiff.comp ((Matrix.traceCLM ιr).contDiff.comp hprod)
  rw [stochG_def]
  exact contDiff_const.mul htr

/-- Exact coordinate Wirtinger derivative of `X ↦ (stochG A Atilde z k X : ℂ)`. -/
theorem wirtingerDeriv_stochG_single {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) (k l : Fin K) (t : Fin (L l)) (m : Fin (M l))
    (X : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ) :
    wirtingerDeriv (fun Y ↦ (stochG A Atilde z k Y : ℂ)) X
        (Pi.single l (Matrix.single t m (1 : ℂ))) =
      -(((M k : ℝ)⁻¹ : ℂ) *
        (Atilde l * (sumFactorMatrix A X Atilde)ᴴ *
          resolventMat (sumFactorMatrix A X Atilde) z * (A k * (A k)ᴴ) *
          resolventMat (sumFactorMatrix A X Atilde) z * A l) m t) := by
  let Lc : Matrix ιr ιr ℂ →L[ℂ] ℂ :=
    (((M k : ℝ)⁻¹ : ℂ) • (matrixTraceCLM ιr).comp (matrixMulLeftCLM (A k * (A k)ᴴ)))
  have hfun : (fun Y ↦ (stochG A Atilde z k Y : ℂ)) =
      fun Y ↦ Lc (resolventMat (sumFactorMatrix A Y Atilde) z) := by
    funext Y
    simp only [stochG_apply, Complex.ofReal_mul, Lc, smul_apply, ContinuousLinearMap.comp_apply,
      matrixTraceCLM, matrixMulLeftCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk, smul_eq_mul]
    rw [ofReal_re_trace_mul_of_isHermitian
      (Matrix.posSemidef_self_mul_conjTranspose (A k)).isHermitian
      (resolventMat_posDef _ hz).isHermitian]
    push_cast; rfl
  have hQdiff : DifferentiableAt ℝ (fun Y ↦ resolventMat (sumFactorMatrix A Y Atilde) z) X :=
    ((contDiff_resolventMat_sumFactorMatrix A Atilde hz).differentiable one_ne_zero) X
  rw [hfun, wirtingerDeriv_comp_clm Lc hQdiff, wirtingerDeriv_resolventMat_single A Atilde hz]
  simp only [Lc, smul_apply, ContinuousLinearMap.comp_apply, matrixTraceCLM, matrixMulLeftCLM,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul,
    Matrix.trace_neg, mul_neg]
  congr 2
  set Q := resolventMat (sumFactorMatrix A X Atilde) z
  set Z := sumFactorMatrix A X Atilde
  set Ωk := A k * (A k)ᴴ
  have hcyc : (Ωk * (Q * (A l * Matrix.single t m (1 : ℂ) * Atilde l) * Zᴴ * Q)).trace =
      (Atilde l * Zᴴ * Q * Ωk * Q * A l * Matrix.single t m (1 : ℂ)).trace := by
    calc (Ωk * (Q * (A l * Matrix.single t m (1 : ℂ) * Atilde l) * Zᴴ * Q)).trace
        = ((Ωk * Q * A l * Matrix.single t m (1 : ℂ)) * (Atilde l * Zᴴ * Q)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((Atilde l * Zᴴ * Q) * (Ωk * Q * A l * Matrix.single t m (1 : ℂ))).trace :=
          Matrix.trace_mul_comm _ _
      _ = (Atilde l * Zᴴ * Q * Ωk * Q * A l * Matrix.single t m (1 : ℂ)).trace := by
          simp only [Matrix.mul_assoc]
  rw [hcyc, trace_mul_matrix_single_one]

/-- `stochH A Atilde z R k` is `C¹` over `ℝ` for `z < 0`. -/
theorem contDiff_stochH {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) (R : Matrix ιr ιr ℂ) (k : Fin K) :
    ContDiff ℝ 1 (stochH A Atilde z R k) := by
  let Zf := fun X ↦ sumFactorMatrix A X Atilde
  let Qf := fun X ↦ resolventMat (Zf X) z
  let U : Matrix ιt ιt ℂ := (Atilde k)ᴴ * Atilde k * stochPsiTilde A Atilde z
  let V : Matrix ιr ιr ℂ := stochPsi A Atilde z * R
  have hZ : ContDiff ℝ 1 Zf := ((sumFactorCLM A Atilde).restrictScalars ℝ).contDiff
  have hZh : ContDiff ℝ 1 (fun X ↦ (Zf X)ᴴ) := (Matrix.conjTransposeCLM ιr ιt).contDiff.comp hZ
  have hQ : ContDiff ℝ 1 Qf := contDiff_resolventMat_sumFactorMatrix A Atilde hz
  have hQZ : ContDiff ℝ 1 (fun X ↦ Qf X * Zf X) :=
    Matrix.isBoundedBilinearMap_matrix_mul.contDiff.comp (hQ.prodMk hZ)
  have hQZU : ContDiff ℝ 1 (fun X ↦ Qf X * Zf X * U) :=
    Matrix.isBoundedBilinearMap_matrix_mul.contDiff.comp (hQZ.prodMk contDiff_const)
  have hQZUZh : ContDiff ℝ 1 (fun X ↦ Qf X * Zf X * U * (Zf X)ᴴ) :=
    Matrix.isBoundedBilinearMap_matrix_mul.contDiff.comp (hQZU.prodMk hZh)
  have hmat : ContDiff ℝ 1 (fun X ↦ Qf X * Zf X * U * (Zf X)ᴴ * V) :=
    Matrix.isBoundedBilinearMap_matrix_mul.contDiff.comp (hQZUZh.prodMk contDiff_const)
  have hfun : stochH A Atilde z R k = fun X ↦ (Qf X * Zf X * U * (Zf X)ᴴ * V).trace := by
    funext X; simp only [stochH_apply, Qf, Zf, U, V, Matrix.mul_assoc]
  rw [hfun]
  exact (Matrix.traceCLM ιr).contDiff.comp hmat

/-- Exact coordinate Wirtinger derivative of `stochH A Atilde z R k`. -/
theorem wirtingerDeriv_stochH_single {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) (R : Matrix ιr ιr ℂ) (k l : Fin K) (t : Fin (L l)) (m : Fin (M l))
    (X : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ) :
    let Z : Matrix ιr ιt ℂ := sumFactorMatrix A X Atilde
    let Q : Matrix ιr ιr ℂ := resolventMat Z z
    let U : Matrix ιt ιt ℂ := (Atilde k)ᴴ * Atilde k * stochPsiTilde A Atilde z
    let V : Matrix ιr ιr ℂ := stochPsi A Atilde z * R
    wirtingerDeriv (stochH A Atilde z R k) X (Pi.single l (Matrix.single t m (1 : ℂ))) =
      ((Atilde l * ((1 : Matrix ιt ιt ℂ) - Zᴴ * Q * Z) * U * Zᴴ * V * Q * A l :
        Matrix (Fin (M l)) (Fin (L l)) ℂ)) m t := by
  intro Z Q U V
  let Zf := fun Y ↦ sumFactorMatrix A Y Atilde
  let Qf := fun Y ↦ resolventMat (Zf Y) z
  let H : ∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ := Pi.single l (Matrix.single t m (1 : ℂ))
  have hZ : DifferentiableAt ℝ Zf X := ((sumFactorCLM A Atilde).restrictScalars ℝ).differentiableAt
  have hZh : DifferentiableAt ℝ (fun Y ↦ (Zf Y)ᴴ) X :=
    (Matrix.conjTransposeCLM ιr ιt).differentiableAt.comp X hZ
  have hQ : DifferentiableAt ℝ Qf X :=
    ((contDiff_resolventMat_sumFactorMatrix A Atilde hz).differentiable one_ne_zero) X
  have hQZ : DifferentiableAt ℝ (fun Y ↦ Qf Y * Zf Y) X :=
    (hQ.hasFDerivAt.matrix_mul hZ.hasFDerivAt).differentiableAt
  have hQZU : DifferentiableAt ℝ (fun Y ↦ Qf Y * Zf Y * U) X :=
    (hQZ.hasFDerivAt.matrix_mul (hasFDerivAt_const U X)).differentiableAt
  have hQZUZh : DifferentiableAt ℝ (fun Y ↦ Qf Y * Zf Y * U * (Zf Y)ᴴ) X :=
    (hQZU.hasFDerivAt.matrix_mul hZh.hasFDerivAt).differentiableAt
  let T : Matrix ιr ιr ℂ →L[ℂ] ℂ := (matrixTraceCLM ιr).comp (matrixMulRightCLM V)
  have hfun : stochH A Atilde z R k = fun Y ↦ T (Qf Y * Zf Y * U * (Zf Y)ᴴ) := by
    funext Y
    simp only [stochH_apply, T, ContinuousLinearMap.comp_apply, matrixTraceCLM, matrixMulRightCLM,
      LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, Qf, Zf, U, V,
      Matrix.mul_assoc]
  have hQZUm : (fun Y ↦ Qf Y * Zf Y * U) = fun Y ↦ matrixMulRightCLM U (Qf Y * Zf Y) := rfl
  rw [hfun, wirtingerDeriv_comp_clm T hQZUZh H, wirtingerDeriv_matrix_mul hQZU hZh H,
    wirtingerDeriv_conjTranspose_sumFactorMatrix_apply, Matrix.mul_zero, zero_add, hQZUm,
    wirtingerDeriv_comp_clm (matrixMulRightCLM U) hQZ H, wirtingerDeriv_matrix_mul hQ hZ H,
    wirtingerDeriv_sumFactorMatrix_apply, wirtingerDeriv_resolventMat_apply A Atilde hz]
  have hmid : (Q * sumFactorMatrix A H Atilde +
      -(Q * sumFactorMatrix A H Atilde * Zᴴ * Q) * Z) =
      Q * sumFactorMatrix A H Atilde * ((1 : Matrix ιt ιt ℂ) - Zᴴ * Q * Z) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.neg_mul, sub_eq_add_neg]
    simp only [Matrix.mul_assoc]
  change ((matrixMulRightCLM U (Q * sumFactorMatrix A H Atilde +
      -(Q * sumFactorMatrix A H Atilde * Zᴴ * Q) * Z) * Zᴴ) * V).trace = _
  rw [hmid]
  change ((Q * sumFactorMatrix A H Atilde * ((1 : Matrix ιt ιt ℂ) - Zᴴ * Q * Z) * U * Zᴴ) *
    V).trace = _
  rw [show H = Pi.single l (Matrix.single t m (1 : ℂ)) from rfl, sumFactorMatrix_single]
  have hcyc : ((Q * (A l * Matrix.single t m (1 : ℂ) * Atilde l) *
      ((1 : Matrix ιt ιt ℂ) - Zᴴ * Q * Z) * U * Zᴴ) * V).trace =
      ((Atilde l * ((1 : Matrix ιt ιt ℂ) - Zᴴ * Q * Z) * U * Zᴴ * V * Q * A l) *
        Matrix.single t m (1 : ℂ)).trace := by
    calc ((Q * (A l * Matrix.single t m (1 : ℂ) * Atilde l) *
            ((1 : Matrix ιt ιt ℂ) - Zᴴ * Q * Z) * U * Zᴴ) * V).trace
        = ((Q * A l * Matrix.single t m (1 : ℂ)) *
            (Atilde l * ((1 : Matrix ιt ιt ℂ) - Zᴴ * Q * Z) * U * Zᴴ * V)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((Atilde l * ((1 : Matrix ιt ιt ℂ) - Zᴴ * Q * Z) * U * Zᴴ * V) *
            (Q * A l * Matrix.single t m (1 : ℂ))).trace := Matrix.trace_mul_comm _ _
      _ = ((Atilde l * ((1 : Matrix ιt ιt ℂ) - Zᴴ * Q * Z) * U * Zᴴ * V * Q * A l) *
            Matrix.single t m (1 : ℂ)).trace := by simp only [Matrix.mul_assoc]
  rw [hcyc, trace_mul_matrix_single_one]

/-- Exact coordinate conjugate Wirtinger derivative of `stochH A Atilde z R k`. -/
theorem conjWirtingerDeriv_stochH_single {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) (R : Matrix ιr ιr ℂ) (k l : Fin K) (t : Fin (L l)) (m : Fin (M l))
    (X : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ) :
    let Z : Matrix ιr ιt ℂ := sumFactorMatrix A X Atilde
    let Q : Matrix ιr ιr ℂ := resolventMat Z z
    let U : Matrix ιt ιt ℂ := (Atilde k)ᴴ * Atilde k * stochPsiTilde A Atilde z
    let V : Matrix ιr ιr ℂ := stochPsi A Atilde z * R
    conjWirtingerDeriv (stochH A Atilde z R k) X (Pi.single l (Matrix.single t m (1 : ℂ))) =
      (((A l)ᴴ * (V * Q * Z * U - Q * Z * U * Zᴴ * V * Q * Z) * (Atilde l)ᴴ :
        Matrix (Fin (L l)) (Fin (M l)) ℂ)) t m := by
  intro Z Q U V
  let Zf := fun Y ↦ sumFactorMatrix A Y Atilde
  let Qf := fun Y ↦ resolventMat (Zf Y) z
  let H : ∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ := Pi.single l (Matrix.single t m (1 : ℂ))
  have hZ : DifferentiableAt ℝ Zf X := ((sumFactorCLM A Atilde).restrictScalars ℝ).differentiableAt
  have hZh : DifferentiableAt ℝ (fun Y ↦ (Zf Y)ᴴ) X :=
    (Matrix.conjTransposeCLM ιr ιt).differentiableAt.comp X hZ
  have hQ : DifferentiableAt ℝ Qf X :=
    ((contDiff_resolventMat_sumFactorMatrix A Atilde hz).differentiable one_ne_zero) X
  have hQZ : DifferentiableAt ℝ (fun Y ↦ Qf Y * Zf Y) X :=
    (hQ.hasFDerivAt.matrix_mul hZ.hasFDerivAt).differentiableAt
  have hQZU : DifferentiableAt ℝ (fun Y ↦ Qf Y * Zf Y * U) X :=
    (hQZ.hasFDerivAt.matrix_mul (hasFDerivAt_const U X)).differentiableAt
  have hQZUZh : DifferentiableAt ℝ (fun Y ↦ Qf Y * Zf Y * U * (Zf Y)ᴴ) X :=
    (hQZU.hasFDerivAt.matrix_mul hZh.hasFDerivAt).differentiableAt
  let T : Matrix ιr ιr ℂ →L[ℂ] ℂ := (matrixTraceCLM ιr).comp (matrixMulRightCLM V)
  have hfun : stochH A Atilde z R k = fun Y ↦ T (Qf Y * Zf Y * U * (Zf Y)ᴴ) := by
    funext Y
    simp only [stochH_apply, T, ContinuousLinearMap.comp_apply, matrixTraceCLM, matrixMulRightCLM,
      LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, Qf, Zf, U, V,
      Matrix.mul_assoc]
  have hQZUm : (fun Y ↦ Qf Y * Zf Y * U) = fun Y ↦ matrixMulRightCLM U (Qf Y * Zf Y) := rfl
  rw [hfun, conjWirtingerDeriv_comp_clm T hQZUZh H, conjWirtingerDeriv_matrix_mul hQZU hZh H,
    conjWirtingerDeriv_conjTranspose_sumFactorMatrix_apply, hQZUm,
    conjWirtingerDeriv_comp_clm (matrixMulRightCLM U) hQZ H, conjWirtingerDeriv_matrix_mul hQ hZ H,
    conjWirtingerDeriv_sumFactorMatrix_apply, Matrix.mul_zero, zero_add,
    conjWirtingerDeriv_resolventMat_apply A Atilde hz]
  set ZH := sumFactorMatrix A H Atilde
  change ((Q * Z * U * ZHᴴ + (-(Q * Z * ZHᴴ * Q) * Z * U) * Zᴴ) * V).trace = _
  have h2 : ((Q * Z * U * ZHᴴ + (-(Q * Z * ZHᴴ * Q) * Z * U) * Zᴴ) * V).trace =
      ((V * Q * Z * U - Q * Z * U * Zᴴ * V * Q * Z) * ZHᴴ).trace := by
    rw [Matrix.add_mul, Matrix.trace_add, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul,
      Matrix.neg_mul, Matrix.trace_neg, ← sub_eq_add_neg]
    have ha : (Q * Z * U * ZHᴴ * V).trace = (V * Q * Z * U * ZHᴴ).trace := by
      calc (Q * Z * U * ZHᴴ * V).trace = (V * (Q * Z * U * ZHᴴ)).trace := Matrix.trace_mul_comm _ _
        _ = (V * Q * Z * U * ZHᴴ).trace := by simp only [Matrix.mul_assoc]
    have hb : (Q * Z * ZHᴴ * Q * Z * U * Zᴴ * V).trace =
        (Q * Z * U * Zᴴ * V * Q * Z * ZHᴴ).trace := by
      calc (Q * Z * ZHᴴ * Q * Z * U * Zᴴ * V).trace
          = ((Q * Z * ZHᴴ) * (Q * Z * U * Zᴴ * V)).trace := by simp only [Matrix.mul_assoc]
        _ = ((Q * Z * U * Zᴴ * V) * (Q * Z * ZHᴴ)).trace := Matrix.trace_mul_comm _ _
        _ = (Q * Z * U * Zᴴ * V * Q * Z * ZHᴴ).trace := by simp only [Matrix.mul_assoc]
    rw [ha, hb, Matrix.sub_mul, Matrix.trace_sub]
  rw [h2]
  have hZHh : ZHᴴ = (Atilde l)ᴴ * Matrix.single m t (1 : ℂ) * (A l)ᴴ := by
    rw [show ZH = A l * Matrix.single t m (1 : ℂ) * Atilde l from
        sumFactorMatrix_single A Atilde l t m,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, conjTranspose_matrix_single_one,
      Matrix.mul_assoc]
  rw [hZHh]
  have hcyc : ((V * Q * Z * U - Q * Z * U * Zᴴ * V * Q * Z) *
      ((Atilde l)ᴴ * Matrix.single m t (1 : ℂ) * (A l)ᴴ)).trace =
      ((A l)ᴴ * (V * Q * Z * U - Q * Z * U * Zᴴ * V * Q * Z) * (Atilde l)ᴴ *
        Matrix.single m t (1 : ℂ)).trace := by
    calc ((V * Q * Z * U - Q * Z * U * Zᴴ * V * Q * Z) *
            ((Atilde l)ᴴ * Matrix.single m t (1 : ℂ) * (A l)ᴴ)).trace
        = (((V * Q * Z * U - Q * Z * U * Zᴴ * V * Q * Z) * (Atilde l)ᴴ *
            Matrix.single m t (1 : ℂ)) * (A l)ᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = ((A l)ᴴ * ((V * Q * Z * U - Q * Z * U * Zᴴ * V * Q * Z) * (Atilde l)ᴴ *
            Matrix.single m t (1 : ℂ))).trace := Matrix.trace_mul_comm _ _
      _ = ((A l)ᴴ * (V * Q * Z * U - Q * Z * U * Zᴴ * V * Q * Z) * (Atilde l)ᴴ *
            Matrix.single m t (1 : ℂ)).trace := by simp only [Matrix.mul_assoc]
  rw [hcyc, trace_mul_matrix_single_one]

end

end Papers.arxiv_2607_17877

end
