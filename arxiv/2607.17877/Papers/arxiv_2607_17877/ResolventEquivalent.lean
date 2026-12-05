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

public import Papers.arxiv_2607_17877.ResolventStochasticPoincare
public import Papers.arxiv_2607_17877.FixedPointSensitivity
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.MeasureTheory.Integral.Bind
import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.Interlacing
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Piecewise

/-!
# General Resolvent Deterministic Equivalent: Theorem 1 and Remarks 1–2

Non-asymptotic deterministic M-matrix error propagation, asymptotic Theorem 1
(`thm: convergence resolvent`), improper-integral integrability (Remark 1), and almost-sure
weak convergence of the empirical spectral distribution via Nash–Poincaré concentration,
Borel–Cantelli, compactification, Stone–Weierstrass, and partial fractions (Remark 2) for
Hongru Li et al., *Task-Oriented Precoding for Edge Inference over Large-Scale MIMO Systems*,
`arXiv:2607.17877v1`, formalized with standard Lean axioms.

## Main declarations

1. **Non-asymptotic deterministic step (`appendix-de-proof.tex` eqs. (68), (82)–(94))**:
   `stochGHat`, `stochError`, `abs_stochError_le`, `thetaReceive_sub_thetaReceive`,
   `stochPsi_sub_thetaReceive`, `stochPsiTilde_sub_thetaTransmit`,
   `one_sub_sq_mul_resolventCoupling_mulVec_stochGBar_sub_delta`,
   `one_sub_sq_mul_resolventCoupling_mulVec_stochGHat`,
   `abs_stochGBar_sub_resolventDelta_le`, `abs_stochGTilde_sub_resolventDeltaTilde_le`,
   `norm_trace_mul_stochPsi_sub_thetaReceive_le`,
   `norm_trace_mul_expect_resolvent_sub_thetaReceive_le`.
2. **Asymptotic Theorem 1 (`thm: convergence resolvent`)**:
   `IsResolventAsymptoticRegime`, `thm_convergence_resolvent`.
3. **Remark 1 (improper integrability)**:
   `integrableOn_Ioi_poly_div_pow_four`, `integrableOn_Ici_poly_div_pow_four`.
4. **Remark 2 (almost-sure ESD convergence)**:
   `expectedEmpiricalSpectralMeasure`, `stieltjes_empiricalSpectralMeasure`,
   `stieltjes_expectedEmpiricalSpectralMeasure`, `variance_inv_card_mul_trace_resolventMat_le`,
   `tightness_prob_measure_Ici`, `as_convergence_empiricalSpectralMeasure`.
-/

public section

namespace Papers.arxiv_2607_17877

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator NNReal
  Polynomial Topology

/-- Local real normed-algebra instance on square complex matrices under the `ℓ²` operator norm. -/
local instance instResEqMatrixNormedAlgebraReal (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

/-! ### 1. Non-Asymptotic Deterministic Error Propagation -/

/-- Auxiliary deterministic trace functional `ĝ_k(z) = M_k⁻¹ Re Tr(Ω_k Ψ(z))`. -/
def stochGHat {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (z : ℝ) (k : Fin K) : ℝ :=
  (M k : ℝ)⁻¹ * (A k * (A k)ᴴ * stochPsi A Atilde z).trace.re

/-- Definitional unfolding of `stochGHat`. -/
theorem stochGHat_def {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (z : ℝ) (k : Fin K) :
    stochGHat A Atilde z k = (M k : ℝ)⁻¹ * (A k * (A k)ᴴ * stochPsi A Atilde z).trace.re := by
  rfl

/-- Evaluation formula for `stochGHat`. -/
@[simp]
theorem stochGHat_apply {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (z : ℝ) (k : Fin K) :
    stochGHat A Atilde z k = (M k : ℝ)⁻¹ * (A k * (A k)ᴴ * stochPsi A Atilde z).trace.re := by
  rfl

/-- `stochGHat` equals one fixed-point receive update evaluated at `stochGTilde`. -/
theorem stochGHat_eq_fpStepReceive {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ) (z : ℝ) :
    stochGHat A Atilde z =
      fpStepReceive (fun k ↦ A k * (A k)ᴴ) M z (stochGTilde A Atilde z) := by
  funext k
  rw [stochGHat_apply, fpStepReceive_apply, stochPsi_def]

/-- Stochastic approximation residual `e_k(z) = ḡ_k(z) - ĝ_k(z)`. -/
def stochError {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (z : ℝ) (k : Fin K) : ℝ :=
  stochGBar A Atilde z k - stochGHat A Atilde z k

/-- Definitional unfolding of `stochError`. -/
theorem stochError_def {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (z : ℝ) (k : Fin K) :
    stochError A Atilde z k = stochGBar A Atilde z k - stochGHat A Atilde z k := by
  rfl

/-- Evaluation formula for `stochError`. -/
@[simp]
theorem stochError_apply {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (z : ℝ) (k : Fin K) :
    stochError A Atilde z k = stochGBar A Atilde z k - stochGHat A Atilde z k := by
  rfl

/-- Non-asymptotic bound on `|stochError A Atilde z k|` from the stochastic Poincaré estimate. -/
theorem abs_stochError_le {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) (k : Fin K) :
    let S := ∑ l : Fin K, (M l : ℝ)⁻¹ * ‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖
    let E := (Fintype.card ιr : ℝ) * ∑ l : Fin K,
      ((Fintype.card ιt : ℝ) / (M l : ℝ)) * ‖A l * (A l)ᴴ‖ * ‖(Atilde l)ᴴ * Atilde l‖
    |stochError A Atilde z k| ≤
      (5 / 2 : ℝ) * (M k : ℝ)⁻¹ * (-z)⁻¹ ^ 4 * ‖A k * (A k)ᴴ‖ * S ^ 2 * E := by
  intro S E
  let μ := stochGaussianMeasure L M
  let Ωk := A k * (A k)ᴴ
  let Q : (∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ) → Matrix ιr ιr ℂ :=
    fun X ↦ resolventMat (sumFactorMatrix A X Atilde) z
  let Ψ := stochPsi A Atilde z
  have hQ_int : Integrable Q μ :=
    (memLp_resolventMat_sumFactorMatrix A Atilde hz 1).integrable le_rfl
  let φ : Matrix ιr ιr ℂ →L[ℝ] ℝ := Complex.reCLM.comp
    (LinearMap.toContinuousLinearMap
      { toFun := fun B ↦ (Ωk * B).trace
        map_add' := fun B₁ B₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun r B ↦ by
          simp only [RingHom.id_apply]
          rw [show r • B = (r : ℂ) • B by ext i j; simp [Complex.real_smul],
            Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
          rfl })
  have hcomm : ∫ X, φ (Q X) ∂μ = φ (∫ X, Q X ∂μ) := φ.integral_comp_comm hQ_int
  have hgbar : stochGBar A Atilde z k = (M k : ℝ)⁻¹ * (Ωk * ∫ X, Q X ∂μ).trace.re := by
    rw [stochGBar_def]
    have hfun : (fun X ↦ stochG A Atilde z k X) = fun X ↦ (M k : ℝ)⁻¹ * φ (Q X) := by
      funext X; rw [stochG_apply]; rfl
    rw [hfun, integral_const_mul, hcomm]
    rfl
  have herr : stochError A Atilde z k =
      (M k : ℝ)⁻¹ * (Ωk * ((∫ X, Q X ∂μ) - Ψ)).trace.re := by
    rw [stochError_apply, hgbar, stochGHat_apply, ← mul_sub, Matrix.mul_sub, Matrix.trace_sub,
      Complex.sub_re]
  have hnorm := norm_trace_mul_expect_resolvent_sub_psi_le A Atilde hz Ωk
  rw [herr, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  calc (M k : ℝ)⁻¹ * |(Ωk * ((∫ X, Q X ∂μ) - Ψ)).trace.re|
      ≤ (M k : ℝ)⁻¹ * ‖(Ωk * ((∫ X, Q X ∂μ) - Ψ)).trace‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ (M k : ℝ)⁻¹ * ((5 / 2 : ℝ) * (-z)⁻¹ ^ 4 * ‖Ωk‖ * S ^ 2 * E) :=
        mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (5 / 2 : ℝ) * (M k : ℝ)⁻¹ * (-z)⁻¹ ^ 4 * ‖Ωk‖ * S ^ 2 * E := by ring

/-- Exact resolvent difference identity between two `thetaReceive` matrices. -/
theorem thetaReceive_sub_thetaReceive {K : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Fin K → Matrix ι ι ℂ} (hΩ : ∀ k, (Ω k).PosSemidef) {z : ℝ} (hz : z < 0)
    {u v : Fin K → ℝ} (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k) :
    thetaReceive Ω z u - thetaReceive Ω z v = (z : ℂ) • ∑ l : Fin K,
      ((u l - v l : ℝ) : ℂ) • (thetaReceive Ω z u * Ω l * thetaReceive Ω z v) := by
  let S₁ : Matrix ι ι ℂ := 1 + ∑ l : Fin K, (u l : ℂ) • Ω l
  let S₂ : Matrix ι ι ℂ := 1 + ∑ l : Fin K, (v l : ℂ) • Ω l
  have hS₁ : IsUnit S₁ := (Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_sum Finset.univ
    fun k _ ↦ (hΩ k).smul (Complex.nonneg_iff.mpr ⟨hu k, rfl⟩))).isUnit
  have hS₂ : IsUnit S₂ := (Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_sum Finset.univ
    fun k _ ↦ (hΩ k).smul (Complex.nonneg_iff.mpr ⟨hv k, rfl⟩))).isUnit
  have hS_diff : S₂ - S₁ = - ∑ l : Fin K, ((u l - v l : ℝ) : ℂ) • Ω l := by
    simp only [S₂, S₁, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← neg_smul, ← sub_smul, Complex.ofReal_sub, neg_sub]
  have hzc : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne
  have hmul_inv : (-z : ℂ) * ((-z⁻¹ : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_neg, Complex.ofReal_inv, neg_mul_neg, mul_inv_cancel₀ hzc]
  have hθ₁ : S₁⁻¹ = (-z : ℂ) • thetaReceive Ω z u := by
    rw [thetaReceive_def, smul_smul, hmul_inv, one_smul]
  have hθ₂ : S₂⁻¹ = (-z : ℂ) • thetaReceive Ω z v := by
    rw [thetaReceive_def, smul_smul, hmul_inv, one_smul]
  calc thetaReceive Ω z u - thetaReceive Ω z v
      = ((-z⁻¹ : ℝ) : ℂ) • (S₁⁻¹ - S₂⁻¹) := by
        rw [thetaReceive_def, thetaReceive_def, smul_sub]
    _ = ((-z⁻¹ : ℝ) : ℂ) • (S₁⁻¹ * (S₂ - S₁) * S₂⁻¹) := by
        rw [Matrix.inv_sub_inv_eq hS₂ hS₁]
    _ = ((-z⁻¹ : ℝ) : ℂ) • (((-z : ℂ) • thetaReceive Ω z u) *
          (- ∑ l : Fin K, ((u l - v l : ℝ) : ℂ) • Ω l) * ((-z : ℂ) • thetaReceive Ω z v)) := by
        rw [hθ₁, hθ₂, hS_diff]
    _ = (z : ℂ) • ∑ l : Fin K,
          ((u l - v l : ℝ) : ℂ) • (thetaReceive Ω z u * Ω l * thetaReceive Ω z v) := by
        simp only [Matrix.smul_mul, Matrix.mul_neg, smul_neg, Matrix.neg_mul, Matrix.mul_smul]
        rw [Matrix.mul_sum, Matrix.sum_mul, ← neg_smul, smul_smul, smul_smul]
        rw [show (-(((-z⁻¹ : ℝ) : ℂ)) * (-z : ℂ) * (-z : ℂ)) = (z : ℂ) by
          rw [Complex.ofReal_neg, Complex.ofReal_inv]; field_simp [hzc]]
        congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Resolvent difference identity `Ψ - Θ = z • ∑ l, (g̃_l - δ̃_l) • (Ψ * Ω_l * Θ)`. -/
theorem stochPsi_sub_thetaReceive {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) {δtilde : Fin K → ℝ} (hδt : ∀ k, 0 ≤ δtilde k) :
    let Ω := fun k ↦ A k * (A k)ᴴ
    let Ψ := stochPsi A Atilde z
    let Θ := thetaReceive Ω z δtilde
    Ψ - Θ = (z : ℂ) • ∑ l : Fin K,
      ((stochGTilde A Atilde z l - δtilde l : ℝ) : ℂ) • (Ψ * Ω l * Θ) := by
  intro Ω Ψ Θ
  dsimp only [Ψ]; rw [stochPsi_def]
  exact thetaReceive_sub_thetaReceive (fun k ↦ Matrix.posSemidef_self_mul_conjTranspose (A k))
    hz (stochGTilde_nonneg A Atilde hz) hδt

/-- Transmit-side resolvent difference identity
`Ψ̃ - Θ̃ = z • ∑ l, (ḡ_l - δ_l) • (Ψ̃ * Ω̃_l * Θ̃)`. -/
theorem stochPsiTilde_sub_thetaTransmit {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) {δ : Fin K → ℝ} (hδ : ∀ k, 0 ≤ δ k) :
    let Ωtilde := fun k ↦ (Atilde k)ᴴ * Atilde k
    let Ψtilde := stochPsiTilde A Atilde z
    let Θtilde := thetaTransmit Ωtilde z δ
    Ψtilde - Θtilde = (z : ℂ) • ∑ l : Fin K,
      ((stochGBar A Atilde z l - δ l : ℝ) : ℂ) • (Ψtilde * Ωtilde l * Θtilde) := by
  intro Ωtilde Ψtilde Θtilde
  simp only [Ψtilde, Θtilde, Ωtilde, stochPsiTilde_def, thetaTransmit_def, ← thetaReceive_def]
  exact thetaReceive_sub_thetaReceive (fun k ↦ Matrix.posSemidef_conjTranspose_mul_self (Atilde k))
    hz (stochGBar_nonneg A Atilde hz) hδ

private lemma trace_re_sub_eq_resolventCoupling_mulVec {K : ℕ} {ι : Type*} [Fintype ι]
    (Ω : Fin K → Matrix ι ι ℂ) (M : Fin K → ℕ) (z : ℝ) (X₁ X₂ : Matrix ι ι ℂ)
    (a b c d : Fin K → ℝ)
    (ha : ∀ k, a k = (M k : ℝ)⁻¹ * (Ω k * X₁).trace.re)
    (hb : ∀ k, b k = (M k : ℝ)⁻¹ * (Ω k * X₂).trace.re)
    (hdiff : X₁ - X₂ = (z : ℂ) • ∑ l : Fin K, ((c l - d l : ℝ) : ℂ) • (X₁ * Ω l * X₂)) :
    a - b = z • (resolventCoupling Ω M X₁ X₂ *ᵥ (c - d)) := by
  ext k
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ha k, hb k,
    ← mul_sub, ← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub, hdiff]
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum,
    Finset.mul_sum, Finset.mul_sum, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, resolventCoupling_apply, Pi.sub_apply]
  have hassoc : Ω k * (X₁ * Ω l * X₂) = Ω k * X₁ * Ω l * X₂ := by simp only [Matrix.mul_assoc]
  rw [hassoc]; ring

/-- Exact difference relation `ĝ - δ = z • (Γ_{g,δ} *ᵥ (g̃ - δ̃))`. -/
theorem stochGHat_sub_resolventDelta {K : ℕ} [NeZero K] {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (hΩ_tr : ∀ k, 0 < (A k * (A k)ᴴ).trace.re)
    (hΩt_tr : ∀ k, 0 < ((Atilde k)ᴴ * Atilde k).trace.re)
    (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0) :
    let Ω := fun k ↦ A k * (A k)ᴴ
    let Ωtilde := fun k ↦ (Atilde k)ᴴ * Atilde k
    let δ := resolventDelta Ω Ωtilde M z
    let δtilde := resolventDeltaTilde Ω Ωtilde M z
    let Ψ := stochPsi A Atilde z
    let Θ := thetaReceive Ω z δtilde
    stochGHat A Atilde z - δ =
      z • (resolventCoupling Ω M Ψ Θ *ᵥ (stochGTilde A Atilde z - δtilde)) := by
  intro Ω Ωtilde δ δtilde Ψ Θ
  have hfp := (isResolventFixedPoint_iff Ω Ωtilde M z δ δtilde).mp
    (isResolventFixedPoint_resolventDelta
      (fun k ↦ Matrix.posSemidef_self_mul_conjTranspose (A k)) hΩ_tr
      (fun k ↦ Matrix.posSemidef_conjTranspose_mul_self (Atilde k)) hΩt_tr hM hz)
  exact trace_re_sub_eq_resolventCoupling_mulVec Ω M z Ψ Θ _ _ _ _
    (stochGHat_apply A Atilde z)
    (fun k ↦ by
      have h1 := congrFun hfp.2.1 k
      dsimp only [δ, Ω, Ωtilde, Θ] at h1 ⊢
      rw [h1, fpStepReceive_apply])
    (stochPsi_sub_thetaReceive A Atilde hz (fun l ↦ (hfp.1 l).2.le))

/-- Exact transmit difference relation `g̃ - δ̃ = z • (Γ̃_{g,δ} *ᵥ (ḡ - δ))`. -/
theorem stochGTilde_sub_resolventDeltaTilde {K : ℕ} [NeZero K] {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (hΩ_tr : ∀ k, 0 < (A k * (A k)ᴴ).trace.re)
    (hΩt_tr : ∀ k, 0 < ((Atilde k)ᴴ * Atilde k).trace.re)
    (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0) :
    let Ω := fun k ↦ A k * (A k)ᴴ
    let Ωtilde := fun k ↦ (Atilde k)ᴴ * Atilde k
    let δ := resolventDelta Ω Ωtilde M z
    let δtilde := resolventDeltaTilde Ω Ωtilde M z
    let Ψtilde := stochPsiTilde A Atilde z
    let Θtilde := thetaTransmit Ωtilde z δ
    stochGTilde A Atilde z - δtilde =
      z • (resolventCoupling Ωtilde M Ψtilde Θtilde *ᵥ (stochGBar A Atilde z - δ)) := by
  intro Ω Ωtilde δ δtilde Ψtilde Θtilde
  have hfp := (isResolventFixedPoint_iff Ω Ωtilde M z δ δtilde).mp
    (isResolventFixedPoint_resolventDelta
      (fun k ↦ Matrix.posSemidef_self_mul_conjTranspose (A k)) hΩ_tr
      (fun k ↦ Matrix.posSemidef_conjTranspose_mul_self (Atilde k)) hΩt_tr hM hz)
  exact trace_re_sub_eq_resolventCoupling_mulVec Ωtilde M z Ψtilde Θtilde _ _ _ _
    (fun k ↦ stochGTilde_def A Atilde z k)
    (fun k ↦ by
      have h1 := congrFun hfp.2.2 k
      dsimp only [δtilde, Ω, Ωtilde, Θtilde] at h1 ⊢
      rw [h1, fpStepTransmit_apply])
    (stochPsiTilde_sub_thetaTransmit A Atilde hz (fun l ↦ (hfp.1 l).1.le))

/-- Exact mixed M-matrix linear system (`appendix-de-proof.tex` eq. (68)):
`(1 - z² Γ_{g,δ} Γ̃_{g,δ}) (ḡ - δ) = e`. -/
theorem one_sub_sq_mul_resolventCoupling_mulVec_stochGBar_sub_delta {K : ℕ} [NeZero K]
    {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt]
    {L M : Fin K → ℕ} (A : ∀ k, Matrix ιr (Fin (L k)) ℂ)
    (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (hΩ_tr : ∀ k, 0 < (A k * (A k)ᴴ).trace.re)
    (hΩt_tr : ∀ k, 0 < ((Atilde k)ᴴ * Atilde k).trace.re)
    (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0) :
    let Ω := fun k ↦ A k * (A k)ᴴ
    let Ωtilde := fun k ↦ (Atilde k)ᴴ * Atilde k
    let δ := resolventDelta Ω Ωtilde M z
    let δtilde := resolventDeltaTilde Ω Ωtilde M z
    let Γgd := resolventCoupling Ω M (stochPsi A Atilde z) (thetaReceive Ω z δtilde)
    let Γtilde_gd :=
      resolventCoupling Ωtilde M (stochPsiTilde A Atilde z) (thetaTransmit Ωtilde z δ)
    (1 - z ^ 2 • (Γgd * Γtilde_gd)) *ᵥ (stochGBar A Atilde z - δ) = stochError A Atilde z := by
  intro Ω Ωtilde δ δtilde Γgd Γtilde_gd
  have h1 := stochGHat_sub_resolventDelta A Atilde hΩ_tr hΩt_tr hM hz
  have h2 := stochGTilde_sub_resolventDeltaTilde A Atilde hΩ_tr hΩt_tr hM hz
  have hcomb : stochGHat A Atilde z - δ =
      (z ^ 2 • (Γgd * Γtilde_gd)) *ᵥ (stochGBar A Atilde z - δ) := by
    dsimp only at h1 h2
    rw [h1, h2, Matrix.mulVec_smul, smul_smul, ← sq, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  ext k
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, ← congrFun hcomb k, stochError_apply]
  simp only [Pi.sub_apply]; ring

private lemma inv_neg_smul_fpStepReceive_eq' {K : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Fin K → Matrix ι ι ℂ} (hA : ∀ k, (A k).PosSemidef) (M : Fin K → ℕ)
    (z : ℝ) {a b : Fin K → ℝ} (hb : ∀ k, 0 ≤ b k) (ha : a = fpStepReceive A M z b) :
    (-z)⁻¹ • a = resolventVec A M (thetaReceive A z b) +
      resolventCoupling A M (thetaReceive A z b) (thetaReceive A z b) *ᵥ b := by
  let S : Matrix ι ι ℂ := 1 + ∑ l : Fin K, (b l : ℂ) • A l
  have hS : S.PosDef := Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_sum Finset.univ
    fun l _ ↦ (hA l).smul (Complex.nonneg_iff.mpr ⟨hb l, rfl⟩))
  have hθS : thetaReceive A z b * S = (((-z)⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [thetaReceive_def, Matrix.smul_mul,
      Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)]
    congr 1; push_cast; ring
  have hθid : thetaReceive A z b * thetaReceive A z b +
      ∑ l : Fin K, (b l : ℂ) • (thetaReceive A z b * A l * thetaReceive A z b) =
      (((-z)⁻¹ : ℝ) : ℂ) • thetaReceive A z b := by
    calc thetaReceive A z b * thetaReceive A z b +
          ∑ l : Fin K, (b l : ℂ) • (thetaReceive A z b * A l * thetaReceive A z b)
        = (thetaReceive A z b * (1 + ∑ l : Fin K, (b l : ℂ) • A l)) * thetaReceive A z b := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Finset.mul_sum,
            Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (((-z)⁻¹ : ℝ) : ℂ) • thetaReceive A z b := by
          rw [hθS, Matrix.smul_mul, Matrix.one_mul]
  ext k
  have hk : a k = (M k : ℝ)⁻¹ * (A k * thetaReceive A z b).trace.re := by
    rw [ha, fpStepReceive_apply]
  have htr := congrArg (fun X : Matrix ι ι ℂ ↦ (M k : ℝ)⁻¹ * (A k * X).trace.re) hθid
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, mul_add, Matrix.mul_sum,
    Matrix.trace_sum, Complex.re_sum, Finset.mul_sum] at htr
  have hterm : ∀ l : Fin K, (M k : ℝ)⁻¹ *
      (A k * ((b l : ℂ) • (thetaReceive A z b * A l * thetaReceive A z b))).trace.re =
      resolventCoupling A M (thetaReceive A z b) (thetaReceive A z b) k l * b l := fun l ↦ by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, resolventCoupling_apply]
    simp only [Matrix.mul_assoc]; ring
  simp_rw [hterm] at htr
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, ← Matrix.mul_assoc] at htr
  rw [Pi.smul_apply, smul_eq_mul, hk, Pi.add_apply, resolventVec_apply, Matrix.mulVec, dotProduct,
    htr]; ring

private lemma psd_le_l2_opNorm_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : A ≤ (‖A‖ : ℂ) • (1 : Matrix ι ι ℂ) := by
  by_cases hne : Nonempty ι
  · rw [Matrix.le_iff]
    have hneg := hA.isHermitian.neg.posSemidef_sub_minEigenvalue_smul_one
    rw [hA.isHermitian.minEigenvalue_neg, ← hA.l2_opNorm_eq_maxEigenvalue] at hneg
    convert hneg using 1; ext i j; simp [sub_eq_add_neg, add_comm]
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    rw [Matrix.le_iff]; convert Matrix.PosSemidef.zero using 1; ext i; exact isEmptyElim i

private lemma loewner_smul_one_le_thetaReceive_of_le' {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef)
    {Ωtilde : Fin K → Matrix ιt ιt ℂ} (hΩt_tr : ∀ k, 0 < (Ωtilde k).trace.re)
    {M : Fin K → ℕ} {z : ℝ} (hz : z < 0)
    {δtilde : Fin K → ℝ} (hδt0 : ∀ k, 0 ≤ δtilde k)
    (hδt_le : ∀ k, δtilde k ≤ (-z * (M k : ℝ))⁻¹ * (Ωtilde k).trace.re) :
    (((|z| + ∑ l : Fin K, ‖Ω l‖ * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re)⁻¹ : ℝ) : ℂ) •
      (1 : Matrix ιr ιr ℂ) ≤ thetaReceive Ω z δtilde := by
  let Cr := ∑ l : Fin K, ‖Ω l‖ * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re
  have hmz : 0 < -z := neg_pos.mpr hz
  have hS : (1 + ∑ l : Fin K, (δtilde l : ℂ) • Ω l).PosDef := Matrix.PosDef.one.add_posSemidef
    (Matrix.posSemidef_sum Finset.univ fun l _ ↦
      (hΩ l).smul (Complex.nonneg_iff.mpr ⟨hδt0 l, rfl⟩))
  have hSle : 1 + ∑ l : Fin K, (δtilde l : ℂ) • Ω l ≤
      (1 + (-z)⁻¹ * Cr) • (1 : Matrix ιr ιr ℂ) := by
    rw [add_smul, one_smul]
    refine add_le_add_right ?_ 1
    calc ∑ l : Fin K, (δtilde l : ℂ) • Ω l
        = ∑ l : Fin K, δtilde l • Ω l :=
            Finset.sum_congr rfl fun l _ ↦ by ext i j; simp [Complex.real_smul]
      _ ≤ ∑ l : Fin K, ((-z)⁻¹ * (‖Ω l‖ * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re)) •
            (1 : Matrix ιr ιr ℂ) := Finset.sum_le_sum fun l _ ↦ by
          have h1 : δtilde l • Ω l ≤ (δtilde l * ‖Ω l‖) • (1 : Matrix ιr ιr ℂ) := by
            rw [Matrix.le_iff, ← smul_smul, ← smul_sub]
            exact (Matrix.le_iff.mp (by
              simpa [Complex.real_smul] using psd_le_l2_opNorm_smul_one (hΩ l))).smul (hδt0 l)
          refine h1.trans ?_
          rw [Matrix.le_iff, ← sub_smul]
          have hcoef : δtilde l * ‖Ω l‖ ≤
              (-z)⁻¹ * (‖Ω l‖ * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re) := by
            calc δtilde l * ‖Ω l‖
                ≤ ((-z * (M l : ℝ))⁻¹ * (Ωtilde l).trace.re) * ‖Ω l‖ :=
                  mul_le_mul_of_nonneg_right (hδt_le l) (norm_nonneg _)
              _ = (-z)⁻¹ * (‖Ω l‖ * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re) := by rw [mul_inv]; ring
          exact Matrix.PosDef.one.posSemidef.smul (sub_nonneg.mpr hcoef)
      _ = ((-z)⁻¹ * Cr) • (1 : Matrix ιr ιr ℂ) := by
          simp only [← Finset.sum_smul, Cr, ← Finset.mul_sum]
  have hCr_nn : 0 ≤ Cr := Finset.sum_nonneg fun l _ ↦
    mul_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _))) (hΩt_tr l).le
  have h1Cr : 0 < 1 + (-z)⁻¹ * Cr := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (inv_nonneg.mpr hmz.le) hCr_nn)
  have hinv_smul : ((1 + (-z)⁻¹ * Cr) • (1 : Matrix ιr ιr ℂ))⁻¹ =
      (1 + (-z)⁻¹ * Cr)⁻¹ • (1 : Matrix ιr ιr ℂ) := by
    have h1Cr_c : (((1 + (-z)⁻¹ * Cr : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr h1Cr.ne'
    have hinv_c : (((1 + (-z)⁻¹ * Cr : ℝ) : ℂ) • (1 : Matrix ιr ιr ℂ))⁻¹ =
        (((1 + (-z)⁻¹ * Cr : ℝ) : ℂ)⁻¹) • (1 : Matrix ιr ιr ℂ) := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ h1Cr_c, one_smul,
        Matrix.mul_one]
    have hsmul1 : (1 + (-z)⁻¹ * Cr) • (1 : Matrix ιr ιr ℂ) =
        (((1 + (-z)⁻¹ * Cr : ℝ) : ℂ) • (1 : Matrix ιr ιr ℂ)) :=
      (algebraMap_smul ℂ (1 + (-z)⁻¹ * Cr) (1 : Matrix ιr ιr ℂ)).symm
    have hsmul2 : (1 + (-z)⁻¹ * Cr)⁻¹ • (1 : Matrix ιr ιr ℂ) =
        (((1 + (-z)⁻¹ * Cr : ℝ) : ℂ)⁻¹) • (1 : Matrix ιr ιr ℂ) := by
      rw [← Complex.ofReal_inv]
      exact (algebraMap_smul ℂ ((1 + (-z)⁻¹ * Cr)⁻¹) (1 : Matrix ιr ιr ℂ)).symm
    rw [hsmul1, hinv_c, hsmul2]
  have hinv : (1 + (-z)⁻¹ * Cr)⁻¹ • (1 : Matrix ιr ιr ℂ) ≤
      (1 + ∑ l : Fin K, (δtilde l : ℂ) • Ω l)⁻¹ := hinv_smul ▸ hS.inv_le_inv hSle
  have hscale : ((-z)⁻¹ * (1 + (-z)⁻¹ * Cr)⁻¹) • (1 : Matrix ιr ιr ℂ) ≤
      thetaReceive Ω z δtilde := by
    rw [thetaReceive_def, show (-z⁻¹ : ℝ) = (-z)⁻¹ by ring,
      show (((-z)⁻¹ : ℝ) : ℂ) • (1 + ∑ l, (δtilde l : ℂ) • Ω l)⁻¹ =
        (-z)⁻¹ • (1 + ∑ l, (δtilde l : ℂ) • Ω l)⁻¹ by ext i j; simp [Complex.real_smul],
      Matrix.le_iff, ← smul_smul, ← smul_sub]
    exact (Matrix.le_iff.mp hinv).smul (inv_nonneg.mpr hmz.le)
  have hscalar : (-z)⁻¹ * (1 + (-z)⁻¹ * Cr)⁻¹ = (|z| + Cr)⁻¹ := by
    rw [abs_of_neg hz, ← mul_inv, mul_add, mul_one, mul_inv_cancel_left₀ hmz.ne']
  rw [hscalar] at hscale
  have hlhs : (((|z| + ∑ l : Fin K, ‖Ω l‖ * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re)⁻¹ : ℝ) : ℂ) •
      (1 : Matrix ιr ιr ℂ) = (|z| + Cr)⁻¹ • (1 : Matrix ιr ιr ℂ) :=
    algebraMap_smul ℂ ((|z| + Cr)⁻¹) (1 : Matrix ιr ιr ℂ)
  rwa [hlhs]

private lemma resolventVec_ge_of_smul_one_le {K : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Fin K → Matrix ι ι ℂ} (hΩ : ∀ k, (Ω k).PosSemidef) (M : Fin K → ℕ)
    {Θ : Matrix ι ι ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hΘ : ((c : ℂ) • (1 : Matrix ι ι ℂ)) ≤ Θ) (j : Fin K) :
    (M j : ℝ)⁻¹ * (Ω j).trace.re * c ^ 2 ≤ resolventVec Ω M Θ j := by
  let P : Matrix ι ι ℂ := Θ - (c : ℂ) • 1
  have hP : P.PosSemidef := Matrix.le_iff.mp hΘ
  have hid : Θ * Θ - ((c ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
      ((2 * c : ℝ) : ℂ) • P + P * Pᴴ := by
    rw [show Θ = (c : ℂ) • (1 : Matrix ι ι ℂ) + P from (add_sub_cancel _ _).symm,
      hP.isHermitian.eq]
    ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_add, Matrix.add_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    push_cast; ring
  have htr : 0 ≤ (Ω j * (Θ * Θ - ((c ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))).trace.re :=
    (hΩ j).re_trace_mul_nonneg (hid ▸ (hP.smul
      (Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; linarith, rfl⟩)).add
        (Matrix.posSemidef_self_mul_conjTranspose P))
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
    smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, ← Matrix.mul_assoc] at htr
  rw [resolventVec_apply]
  exact (by ring : (M j : ℝ)⁻¹ * (Ω j).trace.re * c ^ 2 =
    (M j : ℝ)⁻¹ * (c ^ 2 * (Ω j).trace.re)).trans_le
      (mul_le_mul_of_nonneg_left (sub_nonneg.mp htr) (inv_nonneg.mpr (Nat.cast_nonneg (M j))))

/-- Exact M-matrix identity for `stochGHat`:
`(1 - z² Γ_Ψ Γ̃_Ψ) ĝ = (-z) v_Ψ + z² Γ_Ψ ṽ_Ψ + z² (Γ_Ψ Γ̃_Ψ) e`. -/
theorem one_sub_sq_mul_resolventCoupling_mulVec_stochGHat {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt]
    {L M : Fin K → ℕ} (A : ∀ k, Matrix ιr (Fin (L k)) ℂ)
    (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ) {z : ℝ} (hz : z < 0) :
    let Ω := fun k ↦ A k * (A k)ᴴ
    let Ωtilde := fun k ↦ (Atilde k)ᴴ * Atilde k
    let Ψ := stochPsi A Atilde z
    let Ψtilde := stochPsiTilde A Atilde z
    let Γ := resolventCoupling Ω M Ψ Ψ
    let Γtilde := resolventCoupling Ωtilde M Ψtilde Ψtilde
    let v := resolventVec Ω M Ψ
    let vtilde := resolventVec Ωtilde M Ψtilde
    (1 - z ^ 2 • (Γ * Γtilde)) *ᵥ stochGHat A Atilde z =
      (-z) • v + z ^ 2 • (Γ *ᵥ vtilde) + z ^ 2 • ((Γ * Γtilde) *ᵥ stochError A Atilde z) := by
  intro Ω Ωtilde Ψ Ψtilde Γ Γtilde v vtilde
  have h1 : (-z)⁻¹ • stochGHat A Atilde z = v + Γ *ᵥ stochGTilde A Atilde z := by
    dsimp only [Ψ, Γ, v]; rw [stochPsi_def]
    exact inv_neg_smul_fpStepReceive_eq'
      (fun k ↦ Matrix.posSemidef_self_mul_conjTranspose (A k)) M z
      (stochGTilde_nonneg A Atilde hz) (stochGHat_eq_fpStepReceive A Atilde z)
  have h2 : (-z)⁻¹ • stochGTilde A Atilde z = vtilde + Γtilde *ᵥ stochGBar A Atilde z := by
    have hgt : stochGTilde A Atilde z = fpStepReceive Ωtilde M z (stochGBar A Atilde z) := by
      ext k; rw [stochGTilde_def, fpStepReceive_apply, stochPsiTilde_def, thetaTransmit_def,
        ← thetaReceive_def]
    dsimp only [Ψtilde, Γtilde, vtilde]
    rw [stochPsiTilde_def, thetaTransmit_def, ← thetaReceive_def]
    exact inv_neg_smul_fpStepReceive_eq'
      (fun k ↦ Matrix.posSemidef_conjTranspose_mul_self (Atilde k)) M z
      (stochGBar_nonneg A Atilde hz) hgt
  have hnz : (-z) ≠ 0 := (neg_pos.mpr hz).ne'
  have h1' : stochGHat A Atilde z = (-z) • v + (-z) • (Γ *ᵥ stochGTilde A Atilde z) := by
    have := congrArg ((-z) • ·) h1
    rwa [smul_smul, mul_inv_cancel₀ hnz, one_smul, smul_add] at this
  have h2' : stochGTilde A Atilde z = (-z) • vtilde + (-z) • (Γtilde *ᵥ stochGBar A Atilde z) := by
    have := congrArg ((-z) • ·) h2
    rwa [smul_smul, mul_inv_cancel₀ hnz, one_smul, smul_add] at this
  have hgbar_eq : stochGBar A Atilde z = stochGHat A Atilde z + stochError A Atilde z := by
    ext k; simp [stochError_apply]
  have hsub : stochGHat A Atilde z =
      (-z) • v + z ^ 2 • (Γ *ᵥ vtilde) + z ^ 2 • ((Γ * Γtilde) *ᵥ stochError A Atilde z) +
        (z ^ 2 • (Γ * Γtilde)) *ᵥ stochGHat A Atilde z := by
    conv_lhs => rw [h1', h2', hgbar_eq]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, smul_smul,
      show (-z) * (-z) = z ^ 2 by ring, Matrix.mulVec_mulVec, Matrix.smul_mulVec]
    abel
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  exact sub_eq_of_eq_add hsub

private lemma resolventCoupling_le_of_l2_opNorm_le {K : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {Ω : Fin K → Matrix ι ι ℂ} (hΩ : ∀ k, (Ω k).PosSemidef)
    (M : Fin K → ℕ) {z : ℝ} (hz : z < 0) {Θ : Matrix ι ι ℂ} (hΘ : Θ.PosDef)
    (hΘ_norm : ‖Θ‖ ≤ (-z)⁻¹) (k l : Fin K) :
    resolventCoupling Ω M Θ Θ k l ≤ (M k : ℝ)⁻¹ * (Ω k).trace.re * ‖Ω l‖ * (-z)⁻¹ ^ 2 := by
  have hmz_nn : 0 ≤ (-z)⁻¹ := inv_nonneg.mpr (neg_pos.mpr hz).le
  have hΘ_le : Θ * Θ ≤ (((-z)⁻¹ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
    have hpsd : (Θ * Θ).PosSemidef := by
      simpa only [hΘ.isHermitian.eq] using Matrix.posSemidef_self_mul_conjTranspose Θ
    have hnorm_sq : ‖Θ * Θ‖ ≤ (-z)⁻¹ ^ 2 := (Matrix.l2_opNorm_mul Θ Θ).trans
      ((mul_le_mul hΘ_norm hΘ_norm (norm_nonneg _) hmz_nn).trans_eq (by ring))
    rw [Matrix.le_iff, show (((-z)⁻¹ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - Θ * Θ =
        ((‖Θ * Θ‖ : ℂ) • (1 : Matrix ι ι ℂ) - Θ * Θ) +
          (((-z)⁻¹ ^ 2 - ‖Θ * Θ‖ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) by
      rw [← add_sub_right_comm, ← add_smul]; congr 2; push_cast; ring]
    exact (Matrix.le_iff.mp (psd_le_l2_opNorm_smul_one hpsd)).add
      (Matrix.PosDef.one.posSemidef.smul (Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr hnorm_sq, rfl⟩))
  have hmid : ((‖Ω l‖ * (-z)⁻¹ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - Θ * Ω l * Θ =
      Θ * ((‖Ω l‖ : ℂ) • (1 : Matrix ι ι ℂ) - Ω l) * Θ +
        (‖Ω l‖ : ℂ) • ((((-z)⁻¹ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - Θ * Θ) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      smul_sub, smul_smul]; push_cast; abel
  have hsand_psd : (((‖Ω l‖ * (-z)⁻¹ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
      Θ * Ω l * Θ).PosSemidef := by
    rw [hmid]
    have h1 : (Θ * ((‖Ω l‖ : ℂ) • (1 : Matrix ι ι ℂ) - Ω l) * Θ).PosSemidef := by
      simpa only [hΘ.isHermitian.eq] using
        (Matrix.le_iff.mp (psd_le_l2_opNorm_smul_one (hΩ l))).mul_mul_conjTranspose_same Θ
    exact h1.add ((Matrix.le_iff.mp hΘ_le).smul (Complex.nonneg_iff.mpr ⟨norm_nonneg _, rfl⟩))
  have htr_nn := (hΩ k).re_trace_mul_nonneg hsand_psd
  rw [RCLike.re_to_complex, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at htr_nn
  rw [resolventCoupling_apply]
  have hle : (Ω k * Θ * Ω l * Θ).trace.re ≤ ‖Ω l‖ * (-z)⁻¹ ^ 2 * (Ω k).trace.re := by
    simpa only [Matrix.mul_assoc] using sub_nonneg.mp htr_nn
  exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by ring)

private lemma sqrt_sub_mul_sub_add_sqrt_mul_le {x y α β : ℝ}
    (hxα : 0 ≤ x - α) (hα : 0 ≤ α) (hyβ : 0 ≤ y - β) (hβ : 0 ≤ β) :
    Real.sqrt ((x - α) * (y - β)) + Real.sqrt (α * β) ≤ Real.sqrt (x * y) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [add_sq, Real.sq_sqrt (mul_nonneg hxα hyβ), Real.sq_sqrt (mul_nonneg hα hβ)]
  have h0 := two_mul_le_add_sq (Real.sqrt ((x - α) * β)) (Real.sqrt ((y - β) * α))
  rw [Real.sq_sqrt (mul_nonneg hxα hβ), Real.sq_sqrt (mul_nonneg hyβ hα), mul_assoc,
    ← Real.sqrt_mul (mul_nonneg hxα hβ),
    show (x - α) * β * ((y - β) * α) = (x - α) * (y - β) * (α * β) by ring,
    Real.sqrt_mul (mul_nonneg hxα hyβ)] at h0
  linarith

/-- Small-error regime condition `5 Cr S³ E |z|⁻⁵ (1 + Cr |z|⁻¹)² ≤ 1` ensuring M-matrix
invertibility of `1 - z² Γ_{g,δ} Γ̃_{g,δ}`. -/
def IsResolventSmallError {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ) (z : ℝ) : Prop :=
  let Ω := fun k ↦ A k * (A k)ᴴ
  let Ωtilde := fun k ↦ (Atilde k)ᴴ * Atilde k
  let Cr := ∑ l : Fin K, ‖Ω l‖ * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re
  let S := ∑ l : Fin K, (M l : ℝ)⁻¹ * ‖Ωtilde l‖ * ‖Ω l‖
  let E := (Fintype.card ιr : ℝ) * ∑ l : Fin K,
    ((Fintype.card ιt : ℝ) / (M l : ℝ)) * ‖Ω l‖ * ‖Ωtilde l‖
  5 * Cr * S ^ 3 * E * (-z)⁻¹ ^ 5 * (1 + Cr * (-z)⁻¹) ^ 2 ≤ 1

/-- Definitional unfolding of `IsResolventSmallError`. -/
theorem isResolventSmallError_def {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ) (z : ℝ) :
    IsResolventSmallError A Atilde z =
      (let Ω := fun k ↦ A k * (A k)ᴴ
       let Ωtilde := fun k ↦ (Atilde k)ᴴ * Atilde k
       let Cr := ∑ l : Fin K, ‖Ω l‖ * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re
       let S := ∑ l : Fin K, (M l : ℝ)⁻¹ * ‖Ωtilde l‖ * ‖Ω l‖
       let E := (Fintype.card ιr : ℝ) * ∑ l : Fin K,
         ((Fintype.card ιt : ℝ) / (M l : ℝ)) * ‖Ω l‖ * ‖Ωtilde l‖
       5 * Cr * S ^ 3 * E * (-z)⁻¹ ^ 5 * (1 + Cr * (-z)⁻¹) ^ 2 ≤ 1) := by rfl

/-- Characterization of `IsResolventSmallError`. -/
@[simp]
theorem isResolventSmallError_iff {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ) (z : ℝ) :
    IsResolventSmallError A Atilde z ↔
      5 * (∑ l : Fin K, ‖A l * (A l)ᴴ‖ * (M l : ℝ)⁻¹ * ((Atilde l)ᴴ * Atilde l).trace.re) *
        (∑ l : Fin K, (M l : ℝ)⁻¹ * ‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖) ^ 3 *
        ((Fintype.card ιr : ℝ) * ∑ l : Fin K,
          ((Fintype.card ιt : ℝ) / (M l : ℝ)) * ‖A l * (A l)ᴴ‖ * ‖(Atilde l)ᴴ * Atilde l‖) *
        (-z)⁻¹ ^ 5 *
        (1 + (∑ l : Fin K, ‖A l * (A l)ᴴ‖ * (M l : ℝ)⁻¹ * ((Atilde l)ᴴ * Atilde l).trace.re) *
          (-z)⁻¹) ^ 2 ≤ 1 := by
  rfl

private lemma stochError_mulVec_le {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (hΩ_tr : ∀ k, 0 < (A k * (A k)ᴴ).trace.re)
    (hΩt_tr : ∀ k, 0 < ((Atilde k)ᴴ * Atilde k).trace.re) {z : ℝ} (hz : z < 0)
    (hthresh : IsResolventSmallError A Atilde z)
    (hv_lb : ∀ j,
      let Ω := fun k ↦ A k * (A k)ᴴ
      let Cr := ∑ l : Fin K, ‖Ω l‖ * (M l : ℝ)⁻¹ * ((Atilde l)ᴴ * Atilde l).trace.re
      (M j : ℝ)⁻¹ * (Ω j).trace.re * (-z)⁻¹ ^ 2 / (1 + Cr * (-z)⁻¹) ^ 2 ≤
        resolventVec Ω M (stochPsi A Atilde z) j) :
    let Ω := fun k ↦ A k * (A k)ᴴ
    let Ωtilde := fun k ↦ (Atilde k)ᴴ * Atilde k
    let Ψ := stochPsi A Atilde z
    let Ψtilde := stochPsiTilde A Atilde z
    let ΓΨ := resolventCoupling Ω M Ψ Ψ
    let ΓtildeΨ := resolventCoupling Ωtilde M Ψtilde Ψtilde
    ∀ j : Fin K, z ^ 2 * ((ΓΨ * ΓtildeΨ) *ᵥ fun m ↦ |stochError A Atilde z m|) j ≤
      (1 / 2 : ℝ) * (-z) * resolventVec Ω M Ψ j := by
  intro Ω Ωtilde Ψ Ψtilde ΓΨ ΓtildeΨ j
  let Cr := ∑ l : Fin K, ‖Ω l‖ * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re
  let S := ∑ l : Fin K, (M l : ℝ)⁻¹ * ‖Ωtilde l‖ * ‖Ω l‖
  let E := (Fintype.card ιr : ℝ) * ∑ l : Fin K,
    ((Fintype.card ιt : ℝ) / (M l : ℝ)) * ‖Ω l‖ * ‖Ωtilde l‖
  have hΩ : ∀ l, (Ω l).PosSemidef := fun l ↦ Matrix.posSemidef_self_mul_conjTranspose (A l)
  have hΩt : ∀ l, (Ωtilde l).PosSemidef := fun l ↦
    Matrix.posSemidef_conjTranspose_mul_self (Atilde l)
  have hΨ : Ψ.PosDef := stochPsi_posDef A Atilde hz
  have hΨt : Ψtilde.PosDef := stochPsiTilde_posDef A Atilde hz
  have hmz : 0 < -z := neg_pos.mpr hz
  have hΩ_nn : ∀ l, 0 ≤ (Ω l).trace.re := fun l ↦ (hΩ_tr l).le
  have hΩt_nn : ∀ l, 0 ≤ (Ωtilde l).trace.re := fun l ↦ (hΩt_tr l).le
  have hCr_nn : 0 ≤ Cr := Finset.sum_nonneg fun l _ ↦ by have := hΩt_nn l; positivity
  have h1Cr : 0 < 1 + Cr * (-z)⁻¹ := by positivity
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun l _ ↦ by positivity
  have hE_nn : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun l _ ↦ by positivity)
  have hz2_inv : (-z) * (-z)⁻¹ ^ 2 = (-z)⁻¹ := by
    rw [sq, ← mul_assoc, mul_inv_cancel₀ hmz.ne', one_mul]
  have hinner : ∀ m, (ΓtildeΨ *ᵥ fun l ↦ |stochError A Atilde z l|) m ≤
      (5 / 2 : ℝ) * (M m : ℝ)⁻¹ * (Ωtilde m).trace.re * (-z)⁻¹ ^ 6 * S ^ 3 * E := fun m ↦ by
    have hm_nn := hΩt_nn m
    rw [Matrix.mulVec, dotProduct]
    calc ∑ l, ΓtildeΨ m l * |stochError A Atilde z l|
        ≤ ∑ l, ((M m : ℝ)⁻¹ * (Ωtilde m).trace.re * ‖Ωtilde l‖ * (-z)⁻¹ ^ 2) *
            ((5 / 2 : ℝ) * (M l : ℝ)⁻¹ * (-z)⁻¹ ^ 4 * ‖Ω l‖ * S ^ 2 * E) :=
          Finset.sum_le_sum fun l _ ↦ mul_le_mul
            (resolventCoupling_le_of_l2_opNorm_le hΩt M hz hΨt
              (l2_opNorm_stochPsiTilde_le A Atilde hz) m l)
            (abs_stochError_le A Atilde hz l) (abs_nonneg _) (by positivity)
      _ = ((5 / 2 : ℝ) * (M m : ℝ)⁻¹ * (Ωtilde m).trace.re * (-z)⁻¹ ^ 6 * S ^ 2 * E) * S := by
          dsimp only [S]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
      _ = (5 / 2 : ℝ) * (M m : ℝ)⁻¹ * (Ωtilde m).trace.re * (-z)⁻¹ ^ 6 * S ^ 3 * E := by ring
  have houter : z ^ 2 * ((ΓΨ * ΓtildeΨ) *ᵥ fun l ↦ |stochError A Atilde z l|) j ≤
      (5 / 2 : ℝ) * (M j : ℝ)⁻¹ * (Ω j).trace.re * Cr * S ^ 3 * E * (-z)⁻¹ ^ 6 := by
    have hj_nn := hΩ_nn j
    have hmv_nn : ∀ m, 0 ≤ (ΓtildeΨ *ᵥ fun l ↦ |stochError A Atilde z l|) m := fun m ↦ by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun l _ ↦ mul_nonneg
        (resolventCoupling_nonneg hΩt M hΨt.posSemidef m l) (abs_nonneg _)
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Finset.mul_sum]
    calc ∑ m, z ^ 2 * (ΓΨ j m * (ΓtildeΨ *ᵥ fun l ↦ |stochError A Atilde z l|) m)
        ≤ ∑ m, z ^ 2 * (((M j : ℝ)⁻¹ * (Ω j).trace.re * ‖Ω m‖ * (-z)⁻¹ ^ 2) *
            ((5 / 2 : ℝ) * (M m : ℝ)⁻¹ * (Ωtilde m).trace.re * (-z)⁻¹ ^ 6 * S ^ 3 * E)) :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
            (mul_le_mul (resolventCoupling_le_of_l2_opNorm_le hΩ M hz hΨ
              (l2_opNorm_stochPsi_le A Atilde hz) j m) (hinner m) (hmv_nn m) (by positivity))
            (sq_nonneg z)
      _ = ((5 / 2 : ℝ) * (M j : ℝ)⁻¹ * (Ω j).trace.re * (-z)⁻¹ ^ 6 * S ^ 3 * E) * Cr := by
          have hzsq : z ^ 2 * ((-z)⁻¹ ^ 2 * (-z)⁻¹ ^ 6) = (-z)⁻¹ ^ 6 := by
            rw [← neg_sq z, sq, mul_assoc (-z), ← mul_assoc (-z) ((-z)⁻¹ ^ 2), hz2_inv,
              ← mul_assoc (-z), mul_inv_cancel₀ hmz.ne', one_mul]
          dsimp only [Cr]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          linear_combination ((5 / 2 : ℝ) * (M j : ℝ)⁻¹ * (Ω j).trace.re * ‖Ω m‖ *
            (M m : ℝ)⁻¹ * (Ωtilde m).trace.re * S ^ 3 * E) * hzsq
      _ = (5 / 2 : ℝ) * (M j : ℝ)⁻¹ * (Ω j).trace.re * Cr * S ^ 3 * E * (-z)⁻¹ ^ 6 := by ring
  have hj_nn := hΩ_nn j
  have hstep := mul_le_mul_of_nonneg_right (isResolventSmallError_def A Atilde z ▸ hthresh)
    (show 0 ≤ (1 / 2 : ℝ) * (M j : ℝ)⁻¹ * (Ω j).trace.re * (-z)⁻¹ / (1 + Cr * (-z)⁻¹) ^ 2 by
      positivity)
  have h1 : 5 * Cr * S ^ 3 * E * (-z)⁻¹ ^ 5 * (1 + Cr * (-z)⁻¹) ^ 2 *
      ((1 / 2 : ℝ) * (M j : ℝ)⁻¹ * (Ω j).trace.re * (-z)⁻¹ / (1 + Cr * (-z)⁻¹) ^ 2) =
      (5 / 2 : ℝ) * (M j : ℝ)⁻¹ * (Ω j).trace.re * Cr * S ^ 3 * E * (-z)⁻¹ ^ 6 := by
    have hD : (1 + Cr * (-z)⁻¹) ^ 2 ≠ 0 := (sq_pos_of_pos h1Cr).ne'
    calc 5 * Cr * S ^ 3 * E * (-z)⁻¹ ^ 5 * (1 + Cr * (-z)⁻¹) ^ 2 *
          ((1 / 2 : ℝ) * (M j : ℝ)⁻¹ * (Ω j).trace.re * (-z)⁻¹ / (1 + Cr * (-z)⁻¹) ^ 2)
        = (5 * Cr * S ^ 3 * E * (-z)⁻¹ ^ 5 *
            ((1 / 2 : ℝ) * (M j : ℝ)⁻¹ * (Ω j).trace.re * (-z)⁻¹)) *
            (1 + Cr * (-z)⁻¹) ^ 2 / (1 + Cr * (-z)⁻¹) ^ 2 := by ring
      _ = 5 * Cr * S ^ 3 * E * (-z)⁻¹ ^ 5 *
            ((1 / 2 : ℝ) * (M j : ℝ)⁻¹ * (Ω j).trace.re * (-z)⁻¹) :=
          mul_div_cancel_right₀ _ hD
      _ = (5 / 2 : ℝ) * (M j : ℝ)⁻¹ * (Ω j).trace.re * Cr * S ^ 3 * E * (-z)⁻¹ ^ 6 := by ring
  have h2 : 1 * ((1 / 2 : ℝ) * (M j : ℝ)⁻¹ * (Ω j).trace.re * (-z)⁻¹ / (1 + Cr * (-z)⁻¹) ^ 2) =
      (1 / 2 : ℝ) * (-z) *
        ((M j : ℝ)⁻¹ * (Ω j).trace.re * (-z)⁻¹ ^ 2 / (1 + Cr * (-z)⁻¹) ^ 2) := by
    calc 1 * ((1 / 2 : ℝ) * (M j : ℝ)⁻¹ * (Ω j).trace.re * (-z)⁻¹ / (1 + Cr * (-z)⁻¹) ^ 2)
        = (1 / 2 : ℝ) * (M j : ℝ)⁻¹ * (Ω j).trace.re * ((-z) * (-z)⁻¹ ^ 2) /
            (1 + Cr * (-z)⁻¹) ^ 2 := by rw [one_mul, hz2_inv]
      _ = (1 / 2 : ℝ) * (-z) *
            ((M j : ℝ)⁻¹ * (Ω j).trace.re * (-z)⁻¹ ^ 2 / (1 + Cr * (-z)⁻¹) ^ 2) := by ring
  rw [h1, h2] at hstep
  exact houter.trans (hstep.trans (mul_le_mul_of_nonneg_left (hv_lb j) (by positivity)))

private lemma one_sub_Rabs_mulVec_w_ge {K : ℕ} [NeZero K] {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (hΩ_tr : ∀ k, 0 < (A k * (A k)ᴴ).trace.re)
    (hΩt_tr : ∀ k, 0 < ((Atilde k)ᴴ * Atilde k).trace.re)
    (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0)
    (hv_lb : ∀ j,
      let Ω := fun k ↦ A k * (A k)ᴴ
      let Cr := ∑ l : Fin K, ‖Ω l‖ * (M l : ℝ)⁻¹ * ((Atilde l)ᴴ * Atilde l).trace.re
      (M j : ℝ)⁻¹ * (Ω j).trace.re * (-z)⁻¹ ^ 2 / (1 + Cr * (-z)⁻¹) ^ 2 ≤
        resolventVec Ω M (stochPsi A Atilde z) j)
    (hvδ_lb : ∀ j,
      let Ω := fun k ↦ A k * (A k)ᴴ
      let Ωtilde := fun k ↦ (Atilde k)ᴴ * Atilde k
      let Cr := ∑ l : Fin K, ‖Ω l‖ * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re
      (M j : ℝ)⁻¹ * (Ω j).trace.re * (-z)⁻¹ ^ 2 / (1 + Cr * (-z)⁻¹) ^ 2 ≤
        resolventVec Ω M (thetaReceive Ω z (resolventDeltaTilde Ω Ωtilde M z)) j)
    (herr_sum : ∀ j,
      let Ω := fun k ↦ A k * (A k)ᴴ
      let Ωtilde := fun k ↦ (Atilde k)ᴴ * Atilde k
      let Ψ := stochPsi A Atilde z
      let Ψtilde := stochPsiTilde A Atilde z
      z ^ 2 * ((resolventCoupling Ω M Ψ Ψ * resolventCoupling Ωtilde M Ψtilde Ψtilde) *ᵥ
        fun m ↦ |stochError A Atilde z m|) j ≤ (1 / 2 : ℝ) * (-z) * resolventVec Ω M Ψ j) :
    let Ω := fun k ↦ A k * (A k)ᴴ
    let Ωtilde := fun k ↦ (Atilde k)ᴴ * Atilde k
    let δ := resolventDelta Ω Ωtilde M z
    let δtilde := resolventDeltaTilde Ω Ωtilde M z
    let Ψ := stochPsi A Atilde z
    let Ψtilde := stochPsiTilde A Atilde z
    let Θ := thetaReceive Ω z δtilde
    let Θtilde := thetaTransmit Ωtilde z δ
    let Rabs : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun i j ↦
      |(z ^ 2 • (resolventCoupling Ω M Ψ Θ * resolventCoupling Ωtilde M Ψtilde Θtilde)) i j|
    let w : Fin K → ℝ := fun j ↦ Real.sqrt (stochGHat A Atilde z j * δ j)
    let Cr := ∑ l : Fin K, ‖Ω l‖ * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re
    ∀ j, (Real.sqrt 2)⁻¹ * (M j : ℝ)⁻¹ * (Ω j).trace.re * (-z)⁻¹ / (1 + Cr * (-z)⁻¹) ^ 2 ≤
      ((1 - Rabs) *ᵥ w) j := by
  intro Ω Ωtilde δ δtilde Ψ Ψtilde Θ Θtilde Rabs w Cr j
  have hΩ : ∀ l, (Ω l).PosSemidef := fun l ↦ Matrix.posSemidef_self_mul_conjTranspose (A l)
  have hΩt : ∀ l, (Ωtilde l).PosSemidef := fun l ↦
    Matrix.posSemidef_conjTranspose_mul_self (Atilde l)
  have hfp := isResolventFixedPoint_resolventDelta hΩ hΩ_tr hΩt hΩt_tr hM hz
  have hpos := ((isResolventFixedPoint_iff Ω Ωtilde M z δ δtilde).mp hfp).1
  have hΘ : Θ.PosDef := thetaReceive_posDef hΩ hz (fun l ↦ (hpos l).2.le)
  have hΘt : Θtilde.PosDef := thetaTransmit_posDef hΩt hz (fun l ↦ (hpos l).1.le)
  have hΨ : Ψ.PosDef := stochPsi_posDef A Atilde hz
  have hΨt : Ψtilde.PosDef := stochPsiTilde_posDef A Atilde hz
  have hgh_pos : ∀ l, 0 < stochGHat A Atilde z l := fun l ↦ by
    simpa only [stochGHat_eq_fpStepReceive] using
      (fpStepReceive_pos_and_le hΩ hΩ_tr hM hz (stochGTilde_nonneg A Atilde hz) l).1
  have hmz : 0 < -z := neg_pos.mpr hz
  have hCr_nn : 0 ≤ Cr := Finset.sum_nonneg fun l _ ↦ by
    have := (hΩt_tr l).le; positivity
  let ΓΨ := resolventCoupling Ω M Ψ Ψ
  let ΓtildeΨ := resolventCoupling Ωtilde M Ψtilde Ψtilde
  let Γδ := resolventCoupling Ω M Θ Θ
  let Γtildeδ := resolventCoupling Ωtilde M Θtilde Θtilde
  let P := z ^ 2 • (ΓΨ * ΓtildeΨ)
  let Q := z ^ 2 • (Γδ * Γtildeδ)
  have hΓΨ_nn := resolventCoupling_nonneg hΩ M hΨ.posSemidef
  have hΓtΨ_nn := resolventCoupling_nonneg hΩt M hΨt.posSemidef
  have hΓδ_nn := resolventCoupling_nonneg hΩ M hΘ.posSemidef
  have hΓtδ_nn := resolventCoupling_nonneg hΩt M hΘt.posSemidef
  have hP_nn : ∀ a b, 0 ≤ P a b := fun a b ↦ mul_nonneg (sq_nonneg z) (by
    rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hΓΨ_nn a m) (hΓtΨ_nn m b))
  have hQ_nn : ∀ a b, 0 ≤ Q a b := fun a b ↦ mul_nonneg (sq_nonneg z) (by
    rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hΓδ_nn a m) (hΓtδ_nn m b))
  have hRw_le : (Rabs *ᵥ w) j ≤ Real.sqrt ((P *ᵥ stochGHat A Atilde z) j * (Q *ᵥ δ) j) := by
    rw [Matrix.mulVec, dotProduct]
    calc ∑ l, Rabs j l * w l
        ≤ ∑ l, Real.sqrt (P j l * stochGHat A Atilde z l) * Real.sqrt (Q j l * δ l) :=
          Finset.sum_le_sum fun l _ ↦ by
            have hR_le : Rabs j l ≤ Real.sqrt (P j l * Q j l) := by
              simp only [Rabs, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_sq]
              have hcs := abs_resolventCoupling_mul_le hΩ hΩt M hΨ.posSemidef hΘ.posSemidef
                hΨt.posSemidef hΘt.posSemidef j l
              calc z ^ 2 * |(resolventCoupling Ω M Ψ Θ *
                      resolventCoupling Ωtilde M Ψtilde Θtilde) j l|
                  ≤ z ^ 2 * Real.sqrt ((ΓΨ * ΓtildeΨ) j l * (Γδ * Γtildeδ) j l) :=
                    mul_le_mul_of_nonneg_left hcs (sq_nonneg z)
                _ = Real.sqrt ((z ^ 2) ^ 2 * ((ΓΨ * ΓtildeΨ) j l * (Γδ * Γtildeδ) j l)) := by
                    rw [Real.sqrt_mul (sq_nonneg (z ^ 2)), Real.sqrt_sq (sq_nonneg z)]
                _ = Real.sqrt (P j l * Q j l) := by
                    simp only [P, Q, Matrix.smul_apply, smul_eq_mul]; congr 1; ring
            calc Rabs j l * w l ≤ Real.sqrt (P j l * Q j l) *
                    Real.sqrt (stochGHat A Atilde z l * δ l) :=
                  mul_le_mul_of_nonneg_right hR_le (Real.sqrt_nonneg _)
              _ = Real.sqrt (P j l * stochGHat A Atilde z l) * Real.sqrt (Q j l * δ l) := by
                  rw [← Real.sqrt_mul (mul_nonneg (hP_nn j l) (hQ_nn j l)),
                    ← Real.sqrt_mul (mul_nonneg (hP_nn j l) (hgh_pos l).le),
                    show P j l * Q j l * (stochGHat A Atilde z l * δ l) =
                      P j l * stochGHat A Atilde z l * (Q j l * δ l) by ring]
      _ ≤ Real.sqrt ((∑ l, P j l * stochGHat A Atilde z l) * (∑ l, Q j l * δ l)) := by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun l ↦ Real.sqrt (P j l * stochGHat A Atilde z l)) (fun l ↦ Real.sqrt (Q j l * δ l))
          simp_rw [Real.sq_sqrt (mul_nonneg (hP_nn j _) (hgh_pos _).le),
            Real.sq_sqrt (mul_nonneg (hQ_nn j _) (hpos _).1.le)] at hcs
          exact Real.le_sqrt_of_sq_le hcs
      _ = Real.sqrt ((P *ᵥ stochGHat A Atilde z) j * (Q *ᵥ δ) j) := rfl
  have hP_id := congrFun (one_sub_sq_mul_resolventCoupling_mulVec_stochGHat A Atilde hz) j
  have hQ_id := congrFun (one_sub_sq_mul_resolventCoupling_mulVec_delta hΩ hΩt hz hfp).1 j
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hP_id hQ_id
  have hP_ub : (P *ᵥ stochGHat A Atilde z) j ≤
      stochGHat A Atilde z j - (1 / 2 : ℝ) * (-z) * resolventVec Ω M Ψ j := by
    have hvt_nn : 0 ≤ z ^ 2 * (ΓΨ *ᵥ resolventVec Ωtilde M Ψtilde) j :=
      mul_nonneg (sq_nonneg z) (by
        rw [Matrix.mulVec, dotProduct]
        exact Finset.sum_nonneg fun l _ ↦
          mul_nonneg (hΓΨ_nn j l) (resolventVec_pos (hΩt l) (hΩt_tr l) (hM l) hΨt).le)
    have he_neg : -(z ^ 2 * ((ΓΨ * ΓtildeΨ) *ᵥ fun m ↦ |stochError A Atilde z m|) j) ≤
        z ^ 2 * ((ΓΨ * ΓtildeΨ) *ᵥ stochError A Atilde z) j := by
      have hmul : |((ΓΨ * ΓtildeΨ) *ᵥ stochError A Atilde z) j| ≤
          ((ΓΨ * ΓtildeΨ) *ᵥ fun m ↦ |stochError A Atilde z m|) j := by
        rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (by
          rw [Matrix.mul_apply]
          exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hΓΨ_nn j r) (hΓtΨ_nn r m))]
      nlinarith [(abs_le.mp hmul).1, sq_nonneg z]
    have herr_j := herr_sum j
    simp only [P, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hP_id ⊢; linarith
  have hQ_ub : (Q *ᵥ δ) j ≤ δ j - (-z) * resolventVec Ω M Θ j := by
    have hvt_nn : 0 ≤ z ^ 2 * (Γδ *ᵥ resolventVec Ωtilde M Θtilde) j :=
      mul_nonneg (sq_nonneg z) (by
        rw [Matrix.mulVec, dotProduct]
        exact Finset.sum_nonneg fun l _ ↦
          mul_nonneg (hΓδ_nn j l) (resolventVec_pos (hΩt l) (hΩt_tr l) (hM l) hΘt).le)
    simp only [Q, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hQ_id ⊢; linarith
  have hP_nn_j : 0 ≤ (P *ᵥ stochGHat A Atilde z) j := by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hP_nn j l) (hgh_pos l).le
  have hQ_nn_j : 0 ≤ (Q *ᵥ δ) j := by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hQ_nn j l) (hpos l).1.le
  have hsqrt_le : Real.sqrt ((P *ᵥ stochGHat A Atilde z) j * (Q *ᵥ δ) j) ≤
      Real.sqrt ((stochGHat A Atilde z j - (1 / 2 : ℝ) * (-z) * resolventVec Ω M Ψ j) *
        (δ j - (-z) * resolventVec Ω M Θ j)) :=
    Real.sqrt_le_sqrt (mul_le_mul hP_ub hQ_ub hQ_nn_j (hP_nn_j.trans hP_ub))
  have hα_nn : 0 ≤ (1 / 2 : ℝ) * (-z) * resolventVec Ω M Ψ j :=
    mul_nonneg (mul_nonneg (by norm_num) hmz.le) (resolventVec_pos (hΩ j) (hΩ_tr j) (hM j) hΨ).le
  have hβ_nn : 0 ≤ (-z) * resolventVec Ω M Θ j :=
    mul_nonneg hmz.le (resolventVec_pos (hΩ j) (hΩ_tr j) (hM j) hΘ).le
  have hsplit := sqrt_sub_mul_sub_add_sqrt_mul_le (x := stochGHat A Atilde z j) (y := δ j)
    (by linarith) hα_nn (by linarith) hβ_nn
  have hlb_prod : ((Real.sqrt 2)⁻¹ * (M j : ℝ)⁻¹ * (Ω j).trace.re * (-z)⁻¹ /
      (1 + Cr * (-z)⁻¹) ^ 2) ^ 2 ≤
      ((1 / 2 : ℝ) * (-z) * resolventVec Ω M Ψ j) * ((-z) * resolventVec Ω M Θ j) := by
    have hj_nn := (hΩ_tr j).le
    have hsq2 : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hrhs_eq : (1 / 2 : ℝ) * (-z) *
        ((M j : ℝ)⁻¹ * (Ω j).trace.re * (-z)⁻¹ ^ 2 / (1 + Cr * (-z)⁻¹) ^ 2) *
        ((-z) * ((M j : ℝ)⁻¹ * (Ω j).trace.re * (-z)⁻¹ ^ 2 / (1 + Cr * (-z)⁻¹) ^ 2)) =
        ((Real.sqrt 2)⁻¹ * (M j : ℝ)⁻¹ * (Ω j).trace.re * (-z)⁻¹ /
          (1 + Cr * (-z)⁻¹) ^ 2) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, hsq2]
      have hz2 : (-z) * (-z)⁻¹ ^ 2 = (-z)⁻¹ := by
        rw [sq, ← mul_assoc, mul_inv_cancel₀ hmz.ne', one_mul]
      calc (1 / 2 : ℝ) * (-z) * ((M j : ℝ)⁻¹ * (Ω j).trace.re * (-z)⁻¹ ^ 2 /
              (1 + Cr * (-z)⁻¹) ^ 2) *
            ((-z) * ((M j : ℝ)⁻¹ * (Ω j).trace.re * (-z)⁻¹ ^ 2 / (1 + Cr * (-z)⁻¹) ^ 2))
          = ((1 / 2 : ℝ) * ((M j : ℝ)⁻¹ ^ 2 * (Ω j).trace.re ^ 2 *
              ((-z) * (-z)⁻¹ ^ 2 * ((-z) * (-z)⁻¹ ^ 2)))) /
              ((1 + Cr * (-z)⁻¹) ^ 2) ^ 2 := by
              simp only [mul_div_assoc', div_mul_eq_mul_div, div_div, ← sq]; ring
        _ = (1 / 2 : ℝ) * (M j : ℝ)⁻¹ ^ 2 * (Ω j).trace.re ^ 2 * (-z)⁻¹ ^ 2 /
              ((1 + Cr * (-z)⁻¹) ^ 2) ^ 2 := by rw [hz2, sq]; ring
    rw [← hrhs_eq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hv_lb j) (by positivity))
      (mul_le_mul_of_nonneg_left (hvδ_lb j) hmz.le) (by positivity) hα_nn
  have hsqrt_ab := Real.le_sqrt_of_sq_le hlb_prod
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  linarith [hRw_le, hsqrt_le, hsplit, hsqrt_ab]

/-- Non-asymptotic `|ḡ_k - δ_k|` bound under the small-error regime (`appendix-de-proof.tex`
eq. (85)). -/
theorem abs_stochGBar_sub_resolventDelta_le {K : ℕ} [NeZero K] {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (hΩ_tr : ∀ k, 0 < (A k * (A k)ᴴ).trace.re)
    (hΩt_tr : ∀ k, 0 < ((Atilde k)ᴴ * Atilde k).trace.re)
    (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0) (hthresh : IsResolventSmallError A Atilde z) :
    let Ω := fun k ↦ A k * (A k)ᴴ; let Ωtilde := fun k ↦ (Atilde k)ᴴ * Atilde k
    let δ := resolventDelta Ω Ωtilde M z
    let Cr := ∑ l : Fin K, ‖Ω l‖ * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re
    let S := ∑ l : Fin K, (M l : ℝ)⁻¹ * ‖Ωtilde l‖ * ‖Ω l‖
    let E := (Fintype.card ιr : ℝ) * ∑ l : Fin K,
      ((Fintype.card ιt : ℝ) / (M l : ℝ)) * ‖Ω l‖ * ‖Ωtilde l‖
    let r_max := Finset.univ.sup' Finset.univ_nonempty fun k ↦ ‖Ω k‖ / (Ω k).trace.re
    ∀ k : Fin K, |stochGBar A Atilde z k - δ k| ≤
      (5 * Real.sqrt 2 / 2 : ℝ) * r_max * (M k : ℝ)⁻¹ * (Ω k).trace.re *
        S ^ 2 * E * (-z)⁻¹ ^ 4 * (1 + Cr * (-z)⁻¹) ^ 2 := by
  intro Ω Ωtilde δ Cr S E r_max k
  let δtilde := resolventDeltaTilde Ω Ωtilde M z
  let Ψ := stochPsi A Atilde z; let Ψtilde := stochPsiTilde A Atilde z
  let Θ := thetaReceive Ω z δtilde
  let g_hat := stochGHat A Atilde z; let e := stochError A Atilde z
  have hΩ : ∀ l, (Ω l).PosSemidef := fun l ↦ Matrix.posSemidef_self_mul_conjTranspose (A l)
  have hΩt : ∀ l, (Ωtilde l).PosSemidef := fun l ↦
    Matrix.posSemidef_conjTranspose_mul_self (Atilde l)
  have hfp := isResolventFixedPoint_resolventDelta hΩ hΩ_tr hΩt hΩt_tr hM hz
  have hpos := ((isResolventFixedPoint_iff Ω Ωtilde M z δ δtilde).mp hfp).1
  have hgt_ub : ∀ l, stochGTilde A Atilde z l ≤ (-z * (M l : ℝ))⁻¹ * (Ωtilde l).trace.re :=
    fun l ↦ by simpa only [fpStepTransmit_apply, stochGTilde_def, stochPsiTilde_def] using
      (fpStepTransmit_pos_and_le hΩt hΩt_tr hM hz (stochGBar_nonneg A Atilde hz) l).2
  have hδt_ub : ∀ l, δtilde l ≤ (-z * (M l : ℝ))⁻¹ * (Ωtilde l).trace.re := fun l ↦ by
    have h := (fpStepTransmit_pos_and_le hΩt hΩt_tr hM hz (fun j ↦ (hpos j).1.le) l).2
    rwa [← congrFun ((isResolventFixedPoint_iff Ω Ωtilde M z δ δtilde).mp hfp).2.2 l] at h
  have hgh_pos_le : ∀ l, 0 < g_hat l ∧ g_hat l ≤ (-z * (M l : ℝ))⁻¹ * (Ω l).trace.re :=
    fun l ↦ by simpa only [g_hat, stochGHat_eq_fpStepReceive] using
      fpStepReceive_pos_and_le hΩ hΩ_tr hM hz (stochGTilde_nonneg A Atilde hz) l
  have hδ_pos_le : ∀ l, 0 < δ l ∧ δ l ≤ (-z * (M l : ℝ))⁻¹ * (Ω l).trace.re := fun l ↦ by
    have h := fpStepReceive_pos_and_le hΩ hΩ_tr hM hz (fun j ↦ (hpos j).2.le) l
    rwa [← congrFun ((isResolventFixedPoint_iff Ω Ωtilde M z δ δtilde).mp hfp).2.1 l] at h
  have hmz : 0 < -z := neg_pos.mpr hz
  have hCr_nn : 0 ≤ Cr := Finset.sum_nonneg fun l _ ↦ by have := (hΩt_tr l).le; positivity
  have h1Cr : 0 < 1 + Cr * (-z)⁻¹ := by positivity
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun l _ ↦ by positivity
  have hE_nn : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun l _ ↦ by positivity)
  have hr_nn : 0 ≤ r_max := (div_nonneg (norm_nonneg (Ω 0)) (hΩ_tr 0).le).trans
    (Finset.le_sup' (fun i ↦ ‖Ω i‖ / (Ω i).trace.re) (Finset.mem_univ 0))
  have hsc : (|z| + Cr)⁻¹ ^ 2 = (-z)⁻¹ ^ 2 / (1 + Cr * (-z)⁻¹) ^ 2 := by
    rw [abs_of_neg hz, show -z + Cr = (-z) * (1 + Cr * (-z)⁻¹) by
      rw [mul_add, mul_one, mul_comm Cr, ← mul_assoc, mul_inv_cancel₀ hmz.ne', one_mul],
      mul_inv, mul_pow, div_eq_mul_inv]; simp only [inv_pow]
  have hΨ_lb := (stochPsi_def A Atilde z) ▸ loewner_smul_one_le_thetaReceive_of_le' hΩ hΩt_tr hz
    (stochGTilde_nonneg A Atilde hz) hgt_ub
  have hΘ_lb := loewner_smul_one_le_thetaReceive_of_le' hΩ hΩt_tr hz
    (fun l ↦ (hpos l).2.le) hδt_ub
  have hv_lb : ∀ j, (M j : ℝ)⁻¹ * (Ω j).trace.re * (-z)⁻¹ ^ 2 / (1 + Cr * (-z)⁻¹) ^ 2 ≤
      resolventVec Ω M Ψ j := fun j ↦ by
    have h := resolventVec_ge_of_smul_one_le hΩ M (by positivity) hΨ_lb j
    rwa [hsc, ← mul_div_assoc] at h
  have hvδ_lb : ∀ j, (M j : ℝ)⁻¹ * (Ω j).trace.re * (-z)⁻¹ ^ 2 / (1 + Cr * (-z)⁻¹) ^ 2 ≤
      resolventVec Ω M Θ j := fun j ↦ by
    have h := resolventVec_ge_of_smul_one_le hΩ M (by positivity) hΘ_lb j
    rwa [hsc, ← mul_div_assoc] at h
  have herr_sum := stochError_mulVec_le A Atilde hΩ_tr hΩt_tr hz hthresh hv_lb
  have h1Rw_lb := one_sub_Rabs_mulVec_w_ge A Atilde hΩ_tr hΩt_tr hM hz hv_lb hvδ_lb herr_sum
  let Γgd := resolventCoupling Ω M Ψ Θ
  let Γtildegd := resolventCoupling Ωtilde M Ψtilde (thetaTransmit Ωtilde z δ)
  let Rabs : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun i j ↦ |(z ^ 2 • (Γgd * Γtildegd)) i j|
  let w : Fin K → ℝ := fun j ↦ Real.sqrt (g_hat j * δ j)
  have hw_pos : ∀ j, 0 < w j := fun j ↦ Real.sqrt_pos.mpr (mul_pos (hgh_pos_le j).1 (hδ_pos_le j).1)
  have hRw_lt : ∀ j, (Rabs *ᵥ w) j < w j := fun j ↦ by
    have hMj : (0 : ℝ) < M j := Nat.cast_pos.mpr (hM j); have hΩj := hΩ_tr j
    have h1 := (show 0 < (Real.sqrt 2)⁻¹ * (M j : ℝ)⁻¹ * (Ω j).trace.re * (-z)⁻¹ /
      (1 + Cr * (-z)⁻¹) ^ 2 by positivity).trans_le (h1Rw_lb j)
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at h1; linarith
  have hu : ∀ j, |stochGBar A Atilde z j - δ j| ≤
      (Rabs *ᵥ fun m ↦ |stochGBar A Atilde z m - δ m|) j + |e j| := fun j ↦ by
    have hid := congrFun
      (one_sub_sq_mul_resolventCoupling_mulVec_stochGBar_sub_delta A Atilde hΩ_tr hΩt_tr hM hz) j
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hid
    have hux : stochGBar A Atilde z j - δ j =
        ((z ^ 2 • (Γgd * Γtildegd)) *ᵥ (stochGBar A Atilde z - δ)) j + e j := by
      dsimp only [e, δ, Γgd, Γtildegd, Ω, Ωtilde, δtilde] at hid ⊢
      rw [← hid]; simp only [Pi.sub_apply]; ring
    rw [hux]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ (abs_mul _ _).le)
  let C : ℝ := (5 * Real.sqrt 2 / 2 : ℝ) * r_max * S ^ 2 * E * (-z)⁻¹ ^ 3 * (1 + Cr * (-z)⁻¹) ^ 2
  have hC_nn : 0 ≤ C := by positivity
  have hb : ∀ j, |e j| ≤ C * ((1 - Rabs) *ᵥ w) j := fun j ↦ by
    have hr_j : ‖Ω j‖ ≤ r_max * (Ω j).trace.re :=
      (div_le_iff₀ (hΩ_tr j)).mp (Finset.le_sup' (fun i ↦ ‖Ω i‖ / (Ω i).trace.re)
        (Finset.mem_univ j))
    have heq_rhs : C * ((Real.sqrt 2)⁻¹ * (M j : ℝ)⁻¹ * (Ω j).trace.re * (-z)⁻¹ /
        (1 + Cr * (-z)⁻¹) ^ 2) =
        (5 / 2 : ℝ) * (M j : ℝ)⁻¹ * (-z)⁻¹ ^ 4 * (r_max * (Ω j).trace.re) * S ^ 2 * E := by
      dsimp only [C]
      have h1ne : (1 + Cr * (-z)⁻¹) ^ 2 ≠ 0 := (sq_pos_of_pos h1Cr).ne'
      have hsq2 : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))
      calc (5 * Real.sqrt 2 / 2) * r_max * S ^ 2 * E * (-z)⁻¹ ^ 3 * (1 + Cr * (-z)⁻¹) ^ 2 *
              ((Real.sqrt 2)⁻¹ * (M j : ℝ)⁻¹ * (Ω j).trace.re * (-z)⁻¹ / (1 + Cr * (-z)⁻¹) ^ 2)
          = ((5 / 2 : ℝ) * (Real.sqrt 2 * (Real.sqrt 2)⁻¹) * (M j : ℝ)⁻¹ * (-z)⁻¹ ^ 4 *
              (r_max * (Ω j).trace.re) * S ^ 2 * E) *
              ((1 + Cr * (-z)⁻¹) ^ 2 / (1 + Cr * (-z)⁻¹) ^ 2) := by
              rw [mul_div_assoc']; ring
        _ = (5 / 2 : ℝ) * (M j : ℝ)⁻¹ * (-z)⁻¹ ^ 4 * (r_max * (Ω j).trace.re) * S ^ 2 * E := by
              rw [hsq2, div_self h1ne, mul_one, mul_one]
    have he_bd2 : |e j| ≤ C * ((Real.sqrt 2)⁻¹ * (M j : ℝ)⁻¹ * (Ω j).trace.re * (-z)⁻¹ /
        (1 + Cr * (-z)⁻¹) ^ 2) := by
      rw [heq_rhs]
      exact (abs_stochError_le A Atilde hz j).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_j (by positivity)) (sq_nonneg S))
        hE_nn)
    exact he_bd2.trans (mul_le_mul_of_nonneg_left (h1Rw_lb j) hC_nn)
  have hmain := abs_le_of_le_mulVec_add (fun i j ↦ abs_nonneg _) hw_pos hRw_lt hu hb k
  have hw_ub : w k ≤ (-z)⁻¹ * (M k : ℝ)⁻¹ * (Ω k).trace.re := by
    have hk_nn := (hΩ_tr k).le
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hgh_ub : g_hat k ≤ (-z)⁻¹ * (M k : ℝ)⁻¹ * (Ω k).trace.re := by
      have h := (hgh_pos_le k).2; rwa [mul_inv] at h
    have hδ_ub : δ k ≤ (-z)⁻¹ * (M k : ℝ)⁻¹ * (Ω k).trace.re := by
      have h := (hδ_pos_le k).2; rwa [mul_inv] at h
    exact (mul_le_mul hgh_ub hδ_ub (hδ_pos_le k).1.le (by positivity)).trans_eq (by ring)
  exact hmain.trans ((mul_le_mul_of_nonneg_left hw_ub hC_nn).trans_eq (by dsimp only [C]; ring))

/-- Non-asymptotic `|g̃_l - δ̃_l|` bound under the small-error regime (`appendix-de-proof.tex`
eqs. (82)–(85)). -/
theorem abs_stochGTilde_sub_resolventDeltaTilde_le {K : ℕ} [NeZero K] {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (hΩ_tr : ∀ k, 0 < (A k * (A k)ᴴ).trace.re)
    (hΩt_tr : ∀ k, 0 < ((Atilde k)ᴴ * Atilde k).trace.re)
    (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0) (hthresh : IsResolventSmallError A Atilde z) :
    let Ω := fun k ↦ A k * (A k)ᴴ; let Ωtilde := fun k ↦ (Atilde k)ᴴ * Atilde k
    let δtilde := resolventDeltaTilde Ω Ωtilde M z
    let Cr := ∑ l : Fin K, ‖Ω l‖ * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re
    let Ct := ∑ l : Fin K, ‖Ωtilde l‖ * (M l : ℝ)⁻¹ * (Ω l).trace.re
    let S := ∑ l : Fin K, (M l : ℝ)⁻¹ * ‖Ωtilde l‖ * ‖Ω l‖
    let E := (Fintype.card ιr : ℝ) * ∑ l, (Fintype.card ιt : ℝ) / (M l : ℝ) * ‖Ω l‖ * ‖Ωtilde l‖
    let r_max := Finset.univ.sup' Finset.univ_nonempty fun k ↦ ‖Ω k‖ / (Ω k).trace.re
    ∀ l : Fin K, |stochGTilde A Atilde z l - δtilde l| ≤
      (5 * Real.sqrt 2 / 2 : ℝ) * r_max * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re *
        Ct * S ^ 2 * E * (-z)⁻¹ ^ 5 * (1 + Cr * (-z)⁻¹) ^ 2 := by
  intro Ω Ωtilde δtilde Cr Ct S E r_max l
  let δ := resolventDelta Ω Ωtilde M z
  let Ψtilde := stochPsiTilde A Atilde z; let Θtilde := thetaTransmit Ωtilde z δ
  have hΩ : ∀ k, (Ω k).PosSemidef := fun k ↦ Matrix.posSemidef_self_mul_conjTranspose (A k)
  have hΩt : ∀ k, (Ωtilde k).PosSemidef := fun k ↦
    Matrix.posSemidef_conjTranspose_mul_self (Atilde k)
  have hpos := ((isResolventFixedPoint_iff Ω Ωtilde M z δ δtilde).mp
    (isResolventFixedPoint_resolventDelta hΩ hΩ_tr hΩt hΩt_tr hM hz)).1
  have hΨt : Ψtilde.PosDef := stochPsiTilde_posDef A Atilde hz
  have hΘt : Θtilde.PosDef := thetaTransmit_posDef hΩt hz (fun k ↦ (hpos k).1.le)
  have hdiff := congrFun (stochGTilde_sub_resolventDeltaTilde A Atilde hΩ_tr hΩt_tr hM hz) l
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hdiff
  rw [hdiff, abs_mul, abs_of_neg hz, Matrix.mulVec, dotProduct]
  have hmz : 0 < -z := neg_pos.mpr hz
  have hl_nn := (hΩt_tr l).le
  have hΓ_bd : ∀ k : Fin K, |resolventCoupling Ωtilde M Ψtilde Θtilde l k| ≤
      (M l : ℝ)⁻¹ * (Ωtilde l).trace.re * ‖Ωtilde k‖ * (-z)⁻¹ ^ 2 := fun k ↦ by
    have hbd_nn : 0 ≤ (M l : ℝ)⁻¹ * (Ωtilde l).trace.re * ‖Ωtilde k‖ * (-z)⁻¹ ^ 2 := by positivity
    have h1 := resolventCoupling_le_of_l2_opNorm_le hΩt M hz hΨt
      (l2_opNorm_stochPsiTilde_le A Atilde hz) l k
    have h2 := resolventCoupling_le_of_l2_opNorm_le hΩt M hz hΘt
      (l2_opNorm_thetaTransmit_le hΩt hz (fun j ↦ (hpos j).1.le)) l k
    exact (abs_resolventCoupling_le hΩt M hΨt.posSemidef hΘt.posSemidef l k).trans
      (Real.sqrt_le_iff.mpr ⟨hbd_nn, (mul_le_mul h1 h2
        (resolventCoupling_nonneg hΩt M hΘt.posSemidef l k) hbd_nn).trans_eq (by ring)⟩)
  have hg_bd := abs_stochGBar_sub_resolventDelta_le A Atilde hΩ_tr hΩt_tr hM hz hthresh
  dsimp only at hg_bd
  have hz_cancel : (-z) * ((-z)⁻¹ ^ 2 * (-z)⁻¹ ^ 4) = (-z)⁻¹ ^ 5 := by
    rw [← mul_assoc, show (-z) * (-z)⁻¹ ^ 2 = (-z)⁻¹ by
      rw [sq, ← mul_assoc, mul_inv_cancel₀ hmz.ne', one_mul]]; ring
  calc (-z) * |∑ k, resolventCoupling Ωtilde M Ψtilde Θtilde l k *
          (stochGBar A Atilde z k - δ k)|
      ≤ (-z) * ∑ k, |resolventCoupling Ωtilde M Ψtilde Θtilde l k| *
          |stochGBar A Atilde z k - δ k| :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ ↦ (abs_mul _ _).le)) hmz.le
    _ = ∑ k, (-z) * (|resolventCoupling Ωtilde M Ψtilde Θtilde l k| *
          |stochGBar A Atilde z k - δ k|) := Finset.mul_sum _ _ _
    _ ≤ ∑ k, (-z) * (((M l : ℝ)⁻¹ * (Ωtilde l).trace.re * ‖Ωtilde k‖ * (-z)⁻¹ ^ 2) *
          ((5 * Real.sqrt 2 / 2 : ℝ) * r_max * (M k : ℝ)⁻¹ * (Ω k).trace.re *
            S ^ 2 * E * (-z)⁻¹ ^ 4 * (1 + Cr * (-z)⁻¹) ^ 2)) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (mul_le_mul (hΓ_bd k) (hg_bd k) (abs_nonneg _) (by positivity)) hmz.le
    _ = ((5 * Real.sqrt 2 / 2 : ℝ) * r_max * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re *
          S ^ 2 * E * (-z)⁻¹ ^ 5 * (1 + Cr * (-z)⁻¹) ^ 2) * Ct := by
        dsimp only [Ct]; conv_rhs => rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        linear_combination ((5 * Real.sqrt 2 / 2 : ℝ) * r_max * (M l : ℝ)⁻¹ *
          (Ωtilde l).trace.re * ‖Ωtilde k‖ * (M k : ℝ)⁻¹ * (Ω k).trace.re * S ^ 2 * E *
          (1 + Cr * (-z)⁻¹) ^ 2) * hz_cancel
    _ = (5 * Real.sqrt 2 / 2 : ℝ) * r_max * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re *
          Ct * S ^ 2 * E * (-z)⁻¹ ^ 5 * (1 + Cr * (-z)⁻¹) ^ 2 := by ring

/-- Non-asymptotic deterministic trace bound `‖Tr(R (Ψ - Θ))‖`
(`appendix-de-proof.tex` eq. (89)). -/
theorem norm_trace_mul_stochPsi_sub_thetaReceive_le {K : ℕ} [NeZero K] {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (hΩ_tr : ∀ k, 0 < (A k * (A k)ᴴ).trace.re)
    (hΩt_tr : ∀ k, 0 < ((Atilde k)ᴴ * Atilde k).trace.re)
    (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0) (R : Matrix ιr ιr ℂ)
    (hthresh : IsResolventSmallError A Atilde z) :
    let Ω := fun k ↦ A k * (A k)ᴴ; let Ωtilde := fun k ↦ (Atilde k)ᴴ * Atilde k
    let δtilde := resolventDeltaTilde Ω Ωtilde M z
    let Cr := ∑ l : Fin K, ‖Ω l‖ * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re
    let Ct := ∑ l : Fin K, ‖Ωtilde l‖ * (M l : ℝ)⁻¹ * (Ω l).trace.re
    let S := ∑ l : Fin K, (M l : ℝ)⁻¹ * ‖Ωtilde l‖ * ‖Ω l‖
    let E := (Fintype.card ιr : ℝ) *
      ∑ l : Fin K, ((Fintype.card ιt : ℝ) / (M l : ℝ)) * ‖Ω l‖ * ‖Ωtilde l‖
    let r_max := Finset.univ.sup' Finset.univ_nonempty fun k ↦ ‖Ω k‖ / (Ω k).trace.re
    ‖(R * (stochPsi A Atilde z - thetaReceive Ω z δtilde)).trace‖ ≤
      (5 * Real.sqrt 2 / 2 : ℝ) * (Fintype.card ιr : ℝ) * Cr * Ct * r_max * ‖R‖ *
        S ^ 2 * E * (-z)⁻¹ ^ 6 * (1 + Cr * (-z)⁻¹) ^ 2 := by
  intro Ω Ωtilde δtilde Cr Ct S E r_max
  let Ψ := stochPsi A Atilde z; let Θ := thetaReceive Ω z δtilde
  have hΩ : ∀ k, (Ω k).PosSemidef := fun k ↦ Matrix.posSemidef_self_mul_conjTranspose (A k)
  have hpos := ((isResolventFixedPoint_iff Ω Ωtilde M z (resolventDelta Ω Ωtilde M z) δtilde).mp
    (isResolventFixedPoint_resolventDelta hΩ hΩ_tr
      (fun k ↦ Matrix.posSemidef_conjTranspose_mul_self (Atilde k)) hΩt_tr hM hz)).1
  have hdiff := stochPsi_sub_thetaReceive A Atilde hz (fun l ↦ (hpos l).2.le)
  dsimp only at hdiff
  have hmz : 0 < -z := neg_pos.mpr hz
  have hgt_bd := abs_stochGTilde_sub_resolventDeltaTilde_le A Atilde hΩ_tr hΩt_tr hM hz hthresh
  dsimp only at hgt_bd
  have htr_eq : (R * (Ψ - Θ)).trace =
      (z : ℂ) * ∑ l : Fin K, ((stochGTilde A Atilde z l - δtilde l : ℝ) : ℂ) *
        (R * Ψ * Ω l * Θ).trace := by
    rw [hdiff, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum]
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    congr 1; exact congrArg Matrix.trace (by dsimp only [Ψ, Ω, Θ]; simp only [Matrix.mul_assoc])
  rw [htr_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hz]
  have hnorm_term : ∀ l : Fin K, ‖((stochGTilde A Atilde z l - δtilde l : ℝ) : ℂ) *
      (R * Ψ * Ω l * Θ).trace‖ ≤
      |stochGTilde A Atilde z l - δtilde l| * ((Fintype.card ιr : ℝ) * ‖R‖ * ‖Ω l‖ * (-z)⁻¹ ^ 2) :=
    fun l ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc ‖(R * Ψ * Ω l * Θ).trace‖
          ≤ (Fintype.card ιr : ℝ) * ‖R * Ψ * Ω l * Θ‖ := Matrix.norm_trace_le_card_mul_l2_opNorm _
        _ ≤ (Fintype.card ιr : ℝ) * (‖R‖ * ‖Ψ‖ * ‖Ω l‖ * ‖Θ‖) :=
            mul_le_mul_of_nonneg_left (l2_opNorm_mul4 R Ψ (Ω l) Θ) (Nat.cast_nonneg _)
        _ ≤ (Fintype.card ιr : ℝ) * (‖R‖ * (-z)⁻¹ * ‖Ω l‖ * (-z)⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (l2_opNorm_stochPsi_le A Atilde hz) (norm_nonneg _))
              (norm_nonneg _)) (l2_opNorm_thetaReceive_le hΩ hz (fun j ↦ (hpos j).2.le))
              (norm_nonneg _) (by positivity)) (Nat.cast_nonneg _)
        _ = (Fintype.card ιr : ℝ) * ‖R‖ * ‖Ω l‖ * (-z)⁻¹ ^ 2 := by ring
  have hz_cancel : (-z) * ((-z)⁻¹ ^ 5 * (-z)⁻¹ ^ 2) = (-z)⁻¹ ^ 6 := by
    rw [← mul_assoc, pow_succ' (-z)⁻¹ 4, ← mul_assoc (-z), mul_inv_cancel₀ hmz.ne', one_mul]; ring
  calc (-z) * ‖∑ l, ((stochGTilde A Atilde z l - δtilde l : ℝ) : ℂ) * (R * Ψ * Ω l * Θ).trace‖
      ≤ (-z) * ∑ l, ‖((stochGTilde A Atilde z l - δtilde l : ℝ) : ℂ) *
          (R * Ψ * Ω l * Θ).trace‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hmz.le
    _ = ∑ l, (-z) * ‖((stochGTilde A Atilde z l - δtilde l : ℝ) : ℂ) *
          (R * Ψ * Ω l * Θ).trace‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ l, (-z) * (((5 * Real.sqrt 2 / 2 : ℝ) * r_max * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re *
          Ct * S ^ 2 * E * (-z)⁻¹ ^ 5 * (1 + Cr * (-z)⁻¹) ^ 2) *
          ((Fintype.card ιr : ℝ) * ‖R‖ * ‖Ω l‖ * (-z)⁻¹ ^ 2)) :=
        Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
          ((hnorm_term l).trans (mul_le_mul_of_nonneg_right (hgt_bd l) (by positivity))) hmz.le
    _ = ((5 * Real.sqrt 2 / 2 : ℝ) * (Fintype.card ιr : ℝ) * Ct * r_max * ‖R‖ *
          S ^ 2 * E * (-z)⁻¹ ^ 6 * (1 + Cr * (-z)⁻¹) ^ 2) * Cr := by
        dsimp only [Cr]; conv_rhs => rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        linear_combination ((5 * Real.sqrt 2 / 2 : ℝ) * r_max * (M l : ℝ)⁻¹ *
          (Ωtilde l).trace.re * Ct * S ^ 2 * E * (1 + Cr * (-z)⁻¹) ^ 2 *
          (Fintype.card ιr : ℝ) * ‖R‖ * ‖Ω l‖) * hz_cancel
    _ = (5 * Real.sqrt 2 / 2 : ℝ) * (Fintype.card ιr : ℝ) * Cr * Ct * r_max * ‖R‖ *
          S ^ 2 * E * (-z)⁻¹ ^ 6 * (1 + Cr * (-z)⁻¹) ^ 2 := by ring

/-- Full non-asymptotic deterministic-equivalent error bound combining the stochastic and
deterministic steps (`appendix-de-proof.tex` eq. (93)). -/
theorem norm_trace_mul_expect_resolvent_sub_thetaReceive_le {K : ℕ} [NeZero K] {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    (hΩ_tr : ∀ k, 0 < (A k * (A k)ᴴ).trace.re)
    (hΩt_tr : ∀ k, 0 < ((Atilde k)ᴴ * Atilde k).trace.re)
    (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0) (R : Matrix ιr ιr ℂ)
    (hthresh : IsResolventSmallError A Atilde z) :
    let μ := stochGaussianMeasure L M
    let Ω := fun k ↦ A k * (A k)ᴴ
    let Ωtilde := fun k ↦ (Atilde k)ᴴ * Atilde k
    let Θ := thetaReceive Ω z (resolventDeltaTilde Ω Ωtilde M z)
    let Cr := ∑ l : Fin K, ‖Ω l‖ * (M l : ℝ)⁻¹ * (Ωtilde l).trace.re
    let Ct := ∑ l : Fin K, ‖Ωtilde l‖ * (M l : ℝ)⁻¹ * (Ω l).trace.re
    let S := ∑ l : Fin K, (M l : ℝ)⁻¹ * ‖Ωtilde l‖ * ‖Ω l‖
    let E :=
      (Fintype.card ιr : ℝ) * ∑ l, (Fintype.card ιt : ℝ) / (M l : ℝ) * ‖Ω l‖ * ‖Ωtilde l‖
    let r_max := Finset.univ.sup' Finset.univ_nonempty fun k ↦ ‖Ω k‖ / (Ω k).trace.re
    ‖(R * ((∫ X, resolventMat (sumFactorMatrix A X Atilde) z ∂μ) - Θ)).trace‖ ≤
      ‖R‖ * S ^ 2 * E * (-z)⁻¹ ^ 4 *
        ((5 / 2 : ℝ) + (5 * Real.sqrt 2 / 2 : ℝ) * (Fintype.card ιr : ℝ) * Cr * Ct * r_max *
          (-z)⁻¹ ^ 2 * (1 + Cr * (-z)⁻¹) ^ 2) := by
  intro μ Ω Ωtilde Θ Cr Ct S E r_max
  let Ψ := stochPsi A Atilde z; let Qmean := ∫ X, resolventMat (sumFactorMatrix A X Atilde) z ∂μ
  have h1 := norm_trace_mul_expect_resolvent_sub_psi_le A Atilde hz R
  have h2 := norm_trace_mul_stochPsi_sub_thetaReceive_le A Atilde hΩ_tr hΩt_tr hM hz R hthresh
  calc ‖(R * (Qmean - Θ)).trace‖
      = ‖(R * (Qmean - Ψ)).trace + (R * (Ψ - Θ)).trace‖ := by
        rw [← Matrix.trace_add, ← Matrix.mul_add, sub_add_sub_cancel]
    _ ≤ ‖(R * (Qmean - Ψ)).trace‖ + ‖(R * (Ψ - Θ)).trace‖ := norm_add_le _ _
    _ ≤ (5 / 2 : ℝ) * (-z)⁻¹ ^ 4 * ‖R‖ * S ^ 2 * E +
          (5 * Real.sqrt 2 / 2 : ℝ) * (Fintype.card ιr : ℝ) * Cr * Ct * r_max * ‖R‖ *
            S ^ 2 * E * (-z)⁻¹ ^ 6 * (1 + Cr * (-z)⁻¹) ^ 2 := add_le_add h1 h2
    _ = ‖R‖ * S ^ 2 * E * (-z)⁻¹ ^ 4 *
          ((5 / 2 : ℝ) + (5 * Real.sqrt 2 / 2 : ℝ) * (Fintype.card ιr : ℝ) * Cr * Ct * r_max *
            (-z)⁻¹ ^ 2 * (1 + Cr * (-z)⁻¹) ^ 2) := by ring

end

end Papers.arxiv_2607_17877

end
