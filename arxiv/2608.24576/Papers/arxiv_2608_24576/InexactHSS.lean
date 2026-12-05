module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxi Miao, Changjian Xie, "Efficient
   Hermitian and skew-Hermitian splitting methods for linear systems in micromagnetic
   simulations", arXiv:2608.24576 (v1), https://arxiv.org/abs/2608.24576v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24576.HermitianSkewSplitting
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Inexact Hermitian and Skew-Hermitian Splitting (IHSS) Theory

Formalization of the Section 3.1 auxiliary bridges, the inexact HSS (IHSS) method, the
Bai–Golub–Ng (2003) contraction and convergence theory, and the Section 4.2 IHSS inner
tolerance schedules for Yingxi Miao and Changjian Xie (`arXiv:2608.24576v1`), proved under
standard Lean axioms.

## Source correspondence
`BDF3_Scheme_DE_no_tilde_algebra.tex`:
- Sec. 3.1 (lines 1125, 1165): `isStrictlyAccretive_iff_forall_eigenvalues_hermitianPart_pos`,
  `l2CondNumber_hermitianPart_eq`.
- Sec. 3.1 (eqs. (3.8)–(3.9), lines 1173–1197): `IsIHSSStep`, `isIHSSStep_def`,
  `toLp_sub_mulVec_eq_linearResidual`, `isIHSSStep_iff_linearResidual`, `isIHSSStep_zero_iff`,
  `ihss_error_identity`, `ihss_one_step_norm_le`, `exists_tol_ihss_contraction_and_tendsto`,
  `ihss_nonHermitian_witness`.
- Sec. 4.2 (`\label{sec:ihss}`, eq. (4.1), line 1770): `ihssTolEps`, `ihssTolEps_def`,
  `ihssTolEps_zero`, `ihssTolEps_pos_and_bounds`, `ihssTolEta`, `ihssTolEta_def`,
  `ihssTolEta_zero`, `ihssTolEta_pos_and_bounds`.
-/

public section
open Filter Matrix
open scoped ComplexOrder ENNReal Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2608_24576

/-! ### Section 3.1 Auxiliary Spectral and Condition-Number Bridges -/

/-- Strict accretivity of `B` is equivalent to positivity of `B.hermitianPart` eigenvalues. -/
theorem isStrictlyAccretive_iff_forall_eigenvalues_hermitianPart_pos
    {I : Type*} [Fintype I] [DecidableEq I] {B : Matrix I I ℂ} :
    B.IsStrictlyAccretive ↔ ∀ i : I, 0 < B.isHermitian_hermitianPart.eigenvalues i := by
  rw [isStrictlyAccretive_iff_posDef_hermitianPart,
    B.isHermitian_hermitianPart.posDef_iff_eigenvalues_pos]

/-- For strictly accretive `B` on `[Nonempty I]`, `B.hermitianPart.l2CondNumber` equals
`maxEigenvalue / minEigenvalue`. -/
theorem l2CondNumber_hermitianPart_eq {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {B : Matrix I I ℂ} (hB : B.IsStrictlyAccretive) :
    B.hermitianPart.l2CondNumber =
      B.isHermitian_hermitianPart.maxEigenvalue / B.isHermitian_hermitianPart.minEigenvalue := by
  rw [Matrix.l2CondNumber_def,
    (isStrictlyAccretive_iff_posDef_hermitianPart.mp hB).l2_opNorm_mul_l2_opNorm_inv]

/-! ### Inexact HSS (IHSS) Tolerances and Step Relation -/

private lemma ihssTol_pos_and_bounds {c δ : ℝ} (hc : 0 < c) (hc1 : c ≤ 0.1)
    (hδ : δ ∈ Set.Ioo 0 1) (ℓ : ℕ) :
    0 < max (0.1 * δ ^ ℓ) c ∧ c ≤ max (0.1 * δ ^ ℓ) c ∧ max (0.1 * δ ^ ℓ) c ≤ 0.1 ∧
      max (0.1 * δ ^ (ℓ + 1)) c ≤ max (0.1 * δ ^ ℓ) c :=
  ⟨lt_of_lt_of_le hc (le_max_right _ _), le_max_right _ _,
    max_le (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ hδ.1.le hδ.2.le : δ ^ ℓ ≤ 1)) hc1,
      max_le_max (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hδ.1.le hδ.2.le (Nat.le_succ ℓ)) (by norm_num)) le_rfl⟩

/-- First inner-solve relative residual tolerance schedule `max (0.1 * δ ^ ℓ) 1e-7` for IHSS. -/
noncomputable def ihssTolEps (δ : ℝ) (ℓ : ℕ) : ℝ := max (0.1 * δ ^ ℓ) 1e-7
theorem ihssTolEps_def (δ : ℝ) (ℓ : ℕ) : ihssTolEps δ ℓ = max (0.1 * δ ^ ℓ) 1e-7 := by rfl
@[simp, grind =] theorem ihssTolEps_zero (δ : ℝ) : ihssTolEps δ 0 = 0.1 := by
  rw [ihssTolEps_def, pow_zero, mul_one]; norm_num
theorem ihssTolEps_pos_and_bounds {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (ℓ : ℕ) :
    0 < ihssTolEps δ ℓ ∧ 1e-7 ≤ ihssTolEps δ ℓ ∧ ihssTolEps δ ℓ ≤ 0.1 ∧
      ihssTolEps δ (ℓ + 1) ≤ ihssTolEps δ ℓ :=
  ihssTol_pos_and_bounds (by norm_num) (by norm_num) hδ ℓ

/-- Second inner-solve relative residual tolerance schedule `max (0.1 * δ ^ ℓ) 1e-6` for IHSS. -/
noncomputable def ihssTolEta (δ : ℝ) (ℓ : ℕ) : ℝ := max (0.1 * δ ^ ℓ) 1e-6
theorem ihssTolEta_def (δ : ℝ) (ℓ : ℕ) : ihssTolEta δ ℓ = max (0.1 * δ ^ ℓ) 1e-6 := by rfl
@[simp, grind =] theorem ihssTolEta_zero (δ : ℝ) : ihssTolEta δ 0 = 0.1 := by
  rw [ihssTolEta_def, pow_zero, mul_one]; norm_num
theorem ihssTolEta_pos_and_bounds {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (ℓ : ℕ) :
    0 < ihssTolEta δ ℓ ∧ 1e-6 ≤ ihssTolEta δ ℓ ∧ ihssTolEta δ ℓ ≤ 0.1 ∧
      ihssTolEta δ (ℓ + 1) ≤ ihssTolEta δ ℓ :=
  ihssTol_pos_and_bounds (by norm_num) (by norm_num) hδ ℓ

/-- One step `(x, xHalf, xNext)` of the inexact HSS (IHSS) iteration with shift `β` and inner
relative residual tolerances `(ε, η)` measured in the Euclidean `ℓ₂` norm. -/
noncomputable def IsIHSSStep {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℂ) (β ε η : ℝ) (b x xHalf xNext : I → ℂ) : Prop :=
  ‖WithLp.toLp 2 ((b - B *ᵥ x) - ((β : ℂ) • 1 + B.hermitianPart) *ᵥ (xHalf - x))‖ ≤
      ε * ‖WithLp.toLp 2 (b - B *ᵥ x)‖ ∧
    ‖WithLp.toLp 2 ((b - B *ᵥ xHalf) -
      ((β : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix I I ℂ)) *ᵥ (xNext - xHalf))‖ ≤
      η * ‖WithLp.toLp 2 (b - B *ᵥ xHalf)‖

theorem isIHSSStep_def {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℂ) (β ε η : ℝ) (b x xHalf xNext : I → ℂ) :
    IsIHSSStep B β ε η b x xHalf xNext ↔
      ‖WithLp.toLp 2 ((b - B *ᵥ x) - ((β : ℂ) • 1 + B.hermitianPart) *ᵥ (xHalf - x))‖ ≤
          ε * ‖WithLp.toLp 2 (b - B *ᵥ x)‖ ∧
        ‖WithLp.toLp 2 ((b - B *ᵥ xHalf) -
          ((β : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix I I ℂ)) *ᵥ (xNext - xHalf))‖ ≤
          η * ‖WithLp.toLp 2 (b - B *ᵥ xHalf)‖ := by rfl

/-- Bridge identifying `WithLp.toLp 2 (b - A *ᵥ x)` with `Matrix.linearResidual`. -/
theorem toLp_sub_mulVec_eq_linearResidual {I 𝕜 : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I]
    (A : Matrix I I 𝕜) (b x : I → 𝕜) :
    WithLp.toLp 2 (b - A *ᵥ x) = A.linearResidual (WithLp.toLp 2 b) (WithLp.toLp 2 x) :=
  (A.linearResidual_toLp b x).symm

/-- Characterization of `IsIHSSStep` in terms of `Matrix.linearResidual`. -/
theorem isIHSSStep_iff_linearResidual {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℂ) (β ε η : ℝ) (b x xHalf xNext : I → ℂ) :
    IsIHSSStep B β ε η b x xHalf xNext ↔
      ‖((β : ℂ) • 1 + B.hermitianPart).linearResidual
          (B.linearResidual (WithLp.toLp 2 b) (WithLp.toLp 2 x))
          (WithLp.toLp 2 xHalf - WithLp.toLp 2 x)‖ ≤
          ε * ‖B.linearResidual (WithLp.toLp 2 b) (WithLp.toLp 2 x)‖ ∧
        ‖((β : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix I I ℂ)).linearResidual
          (B.linearResidual (WithLp.toLp 2 b) (WithLp.toLp 2 xHalf))
          (WithLp.toLp 2 xNext - WithLp.toLp 2 xHalf)‖ ≤
          η * ‖B.linearResidual (WithLp.toLp 2 b) (WithLp.toLp 2 xHalf)‖ := by
  rw [isIHSSStep_def, toLp_sub_mulVec_eq_linearResidual B b x,
    toLp_sub_mulVec_eq_linearResidual B b xHalf]
  simp only [Matrix.linearResidual_toLp, ← WithLp.toLp_sub]

private lemma ihss_half_residual_eq {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℂ) (β : ℝ) (b x xHalf : I → ℂ) :
    (b - B *ᵥ x) - ((β : ℂ) • 1 + B.hermitianPart) *ᵥ (xHalf - x) =
      ((β : ℂ) • 1 - (skewAdjointPart ℝ B : Matrix I I ℂ)) *ᵥ x + b -
        ((β : ℂ) • 1 + B.hermitianPart) *ᵥ xHalf := by
  rw [show B *ᵥ x = B.hermitianPart *ᵥ x + (skewAdjointPart ℝ B : Matrix I I ℂ) *ᵥ x by
    rw [← add_mulVec, hermitianPart_add_skewAdjointPart]]
  simp only [add_mulVec, sub_mulVec, mulVec_sub, smul_mulVec, one_mulVec]; abel

private lemma ihss_full_residual_eq {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℂ) (β : ℝ) (b xHalf xNext : I → ℂ) :
    (b - B *ᵥ xHalf) -
        ((β : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix I I ℂ)) *ᵥ (xNext - xHalf) =
      ((β : ℂ) • 1 - B.hermitianPart) *ᵥ xHalf + b -
        ((β : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix I I ℂ)) *ᵥ xNext := by
  rw [show B *ᵥ xHalf = B.hermitianPart *ᵥ xHalf + (skewAdjointPart ℝ B : Matrix I I ℂ) *ᵥ xHalf
    by rw [← add_mulVec, hermitianPart_add_skewAdjointPart]]
  simp only [add_mulVec, sub_mulVec, mulVec_sub, smul_mulVec, one_mulVec]; abel

/-- At zero inner tolerances `(0, 0)`, `IsIHSSStep` reduces exactly to the exact HSS step pair
`(hssHalfStep B β b x, hssStep B β b x)`. -/
theorem isIHSSStep_zero_iff {I : Type*} [Fintype I] [DecidableEq I]
    {B : Matrix I I ℂ} (hB : B.IsStrictlyAccretive) {β : ℝ} (hβ : 0 < β)
    (b x xHalf xNext : I → ℂ) :
    IsIHSSStep B β 0 0 b x xHalf xNext ↔
      xHalf = hssHalfStep B β b x ∧ xNext = hssStep B β b x := by
  rw [isIHSSStep_def, zero_mul, zero_mul, norm_le_zero_iff, norm_le_zero_iff,
    hssStep_eq_iff hB hβ b x xHalf xNext]
  have hzero : ∀ v : I → ℂ, (WithLp.toLp 2 v : EuclideanSpace ℂ I) = 0 ↔ v = 0 := fun v ↦
    ⟨fun h ↦ congrArg (WithLp.ofLp (p := 2)) h, fun h ↦ WithLp.ofLp_injective 2 h⟩
  rw [hzero, hzero, ihss_half_residual_eq, ihss_full_residual_eq, sub_eq_zero, sub_eq_zero,
    eq_comm, eq_comm (b := ((β : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix I I ℂ)) *ᵥ xNext)]

private lemma ihss_half_error_identity {I : Type*} [Fintype I] [DecidableEq I]
    {B : Matrix I I ℂ} (hB : B.IsStrictlyAccretive) {β : ℝ} (hβ : 0 < β)
    {b x xHalf xStar : I → ℂ} (hsol : B *ᵥ xStar = b) :
    let H := B.hermitianPart; let S := (skewAdjointPart ℝ B : Matrix I I ℂ)
    let p := (b - B *ᵥ x) - ((β : ℂ) • 1 + H) *ᵥ (xHalf - x)
    xHalf - xStar =
      (((β : ℂ) • 1 + H)⁻¹ * ((β : ℂ) • 1 - S)) *ᵥ (x - xStar) - ((β : ℂ) • 1 + H)⁻¹ *ᵥ p := by
  intro H S p
  set PH := (β : ℂ) • 1 + H; set QS := (β : ℂ) • 1 - S
  have hdetH := PH.isUnit_iff_isUnit_det.mp (isUnit_smul_one_add_hermitianPart hB hβ)
  have hPH_star : PH *ᵥ xStar = b + QS *ᵥ xStar := by
    have heq := congrArg (· *ᵥ xStar) (show PH - QS = B by
      dsimp only [PH, QS, H, S]; rw [← hermitianPart_add_skewAdjointPart B]; ext i j; simp; ring)
    rw [sub_mulVec, hsol] at heq; exact eq_add_of_sub_eq heq
  have hPH_half : PH *ᵥ xHalf = QS *ᵥ x + b - p := by
    dsimp only [PH, QS, H, S, p]; rw [ihss_half_residual_eq]; abel
  have hPH_err : PH *ᵥ (xHalf - xStar) = QS *ᵥ (x - xStar) - p := by
    rw [mulVec_sub, hPH_half, hPH_star, mulVec_sub]; abel
  calc xHalf - xStar = PH⁻¹ *ᵥ (PH *ᵥ (xHalf - xStar)) := by
        rw [mulVec_mulVec, nonsing_inv_mul PH hdetH, one_mulVec]
    _ = (PH⁻¹ * QS) *ᵥ (x - xStar) - PH⁻¹ *ᵥ p := by rw [hPH_err, mulVec_sub, mulVec_mulVec]

/-- Exact one-step error identity for the IHSS iteration. -/
theorem ihss_error_identity {I : Type*} [Fintype I] [DecidableEq I]
    {B : Matrix I I ℂ} (hB : B.IsStrictlyAccretive) {β : ℝ} (hβ : 0 < β)
    {b x xHalf xNext xStar : I → ℂ} (hsol : B *ᵥ xStar = b) :
    let H := B.hermitianPart; let S := (skewAdjointPart ℝ B : Matrix I I ℂ)
    let p := (b - B *ᵥ x) - ((β : ℂ) • 1 + H) *ᵥ (xHalf - x)
    let q := (b - B *ᵥ xHalf) - ((β : ℂ) • 1 + S) *ᵥ (xNext - xHalf)
    ((β : ℂ) • 1 + S) *ᵥ (xNext - xStar) =
      (((β : ℂ) • 1 - H) * ((β : ℂ) • 1 + H)⁻¹ * ((β : ℂ) • 1 - S)) *ᵥ (x - xStar) -
        (((β : ℂ) • 1 - H) * ((β : ℂ) • 1 + H)⁻¹) *ᵥ p - q := by
  intro H S p q
  set PH := (β : ℂ) • 1 + H; set QH := (β : ℂ) • 1 - H; set PS := (β : ℂ) • 1 + S
  have hPS_star : PS *ᵥ xStar = b + QH *ᵥ xStar := by
    have heq := congrArg (· *ᵥ xStar) (show PS - QH = B by
      dsimp only [PS, QH, H, S]; rw [← hermitianPart_add_skewAdjointPart B]; ext i j; simp; ring)
    rw [sub_mulVec, hsol] at heq; exact eq_add_of_sub_eq heq
  have hPS_next : PS *ᵥ xNext = QH *ᵥ xHalf + b - q := by
    dsimp only [PS, QH, H, S, q]; rw [ihss_full_residual_eq]; abel
  have hPS_err : PS *ᵥ (xNext - xStar) = QH *ᵥ (xHalf - xStar) - q := by
    rw [mulVec_sub, hPS_next, hPS_star, mulVec_sub]; abel
  rw [hPS_err, ihss_half_error_identity hB hβ hsol, mulVec_sub, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc]

/-! ### Bai–Golub–Ng (2003) IHSS Contraction and Convergence Theorems -/

private lemma l2_opNorm_toLp_mulVec_le {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (v : I → ℂ) : ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 v‖ :=
  A.l2_opNorm_mulVec (WithLp.toLp 2 v)

/-- **Bai–Golub–Ng (2003) one-step IHSS contraction estimate**: for strictly accretive `B` and
`β > 0`, the preconditioned error `‖(β I + S)(xNext - xStar)‖₂` satisfies a quadratic tolerance
bound in `(ε, η)` around the exact HSS bound `hssSigma B β`. -/
theorem ihss_one_step_norm_le {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {B : Matrix I I ℂ} (hB : B.IsStrictlyAccretive) {β ε η : ℝ} (hβ : 0 < β)
    (hε : 0 ≤ ε) (hη : 0 ≤ η) {b x xHalf xNext xStar : I → ℂ} (hsol : B *ᵥ xStar = b)
    (hstep : IsIHSSStep B β ε η b x xHalf xNext) :
    let PH := (β : ℂ) • 1 + B.hermitianPart; let QH := (β : ℂ) • 1 - B.hermitianPart
    let PS := (β : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix I I ℂ)
    let c₁ := ‖QH * PH⁻¹‖ * ‖B * PS⁻¹‖; let c₂ := ‖B * PH⁻¹‖
    let c₃ := ‖B * PH⁻¹‖ * ‖B * PS⁻¹‖
    ‖WithLp.toLp 2 (PS *ᵥ (xNext - xStar))‖ ≤
      (hssSigma B β + c₁ * ε + c₂ * η + c₃ * (ε * η)) *
        ‖WithLp.toLp 2 (PS *ᵥ (x - xStar))‖ := by
  intro PH QH PS c₁ c₂ c₃
  set S := (skewAdjointPart ℝ B : Matrix I I ℂ); set QS := (β : ℂ) • 1 - S
  set e := x - xStar; set r := b - B *ᵥ x; set rHalf := b - B *ᵥ xHalf
  set p := r - PH *ᵥ (xHalf - x); set q := rHalf - PS *ᵥ (xNext - xHalf)
  obtain ⟨hp_step, hq_step⟩ := (isIHSSStep_def B β ε η b x xHalf xNext).mp hstep
  have hdetS := PS.isUnit_iff_isUnit_det.mp (isUnit_smul_one_add_skewAdjointPart B hβ)
  have hr_norm : ‖WithLp.toLp 2 r‖ ≤ ‖B * PS⁻¹‖ * ‖WithLp.toLp 2 (PS *ᵥ e)‖ := by
    rw [show r = -((B * PS⁻¹) *ᵥ (PS *ᵥ e)) by dsimp only [r, e]; rw [← hsol, ← mulVec_sub,
      ← neg_sub x xStar, mulVec_neg, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul PS hdetS,
      Matrix.mul_one], WithLp.toLp_neg, norm_neg]
    exact l2_opNorm_toLp_mulVec_le (B * PS⁻¹) (PS *ᵥ e)
  have hp_norm : ‖WithLp.toLp 2 p‖ ≤ (ε * ‖B * PS⁻¹‖) * ‖WithLp.toLp 2 (PS *ᵥ e)‖ :=
    hp_step.trans ((mul_le_mul_of_nonneg_left hr_norm hε).trans_eq (by ring))
  have hrHalf_norm : ‖WithLp.toLp 2 rHalf‖ ≤
      (‖B * PH⁻¹‖ + ‖B * PH⁻¹‖ * ‖B * PS⁻¹‖ * ε) * ‖WithLp.toLp 2 (PS *ᵥ e)‖ := by
    have hrHalf_eq : rHalf = -(((B * PH⁻¹) * (QS * PS⁻¹)) *ᵥ (PS *ᵥ e) - (B * PH⁻¹) *ᵥ p) := by
      dsimp only [rHalf]; rw [← hsol, ← mulVec_sub, ← neg_sub xHalf xStar, mulVec_neg,
        ihss_half_error_identity hB hβ hsol, mulVec_sub, mulVec_mulVec, mulVec_mulVec,
        show (B * PH⁻¹ * (QS * PS⁻¹)) *ᵥ (PS *ᵥ e) = (B * (PH⁻¹ * QS)) *ᵥ e by
          rw [mulVec_mulVec]; congr 1
          simp only [Matrix.mul_assoc, nonsing_inv_mul PS hdetS, Matrix.mul_one]]
    rw [hrHalf_eq, WithLp.toLp_neg, norm_neg, WithLp.toLp_sub]
    have h1 := l2_opNorm_toLp_mulVec_le ((B * PH⁻¹) * (QS * PS⁻¹)) (PS *ᵥ e)
    rw [CStarRing.norm_mul_coe_unitary (B * PH⁻¹) ⟨QS * PS⁻¹,
      cayley_mem_unitaryGroup_of_conjTranspose_eq_neg (conjTranspose_skewAdjointPart B) hβ⟩] at h1
    have h2 := (l2_opNorm_toLp_mulVec_le (B * PH⁻¹) p).trans
      (mul_le_mul_of_nonneg_left hp_norm (norm_nonneg _))
    linarith [norm_sub_le (WithLp.toLp 2 (((B * PH⁻¹) * (QS * PS⁻¹)) *ᵥ (PS *ᵥ e)))
      (WithLp.toLp 2 ((B * PH⁻¹) *ᵥ p))]
  have hq_norm : ‖WithLp.toLp 2 q‖ ≤ (c₂ * η + c₃ * (ε * η)) * ‖WithLp.toLp 2 (PS *ᵥ e)‖ :=
    hq_step.trans ((mul_le_mul_of_nonneg_left hrHalf_norm hη).trans_eq (by
      dsimp only [c₂, c₃]; ring))
  have hconj_eq : (QH * PH⁻¹ * QS) *ᵥ e = (PS * hssIterMatrix B β * PS⁻¹) *ᵥ (PS *ᵥ e) := by
    rw [mulVec_mulVec, hssIterMatrix_def, show PS * (PS⁻¹ * QH * PH⁻¹ * QS) * PS⁻¹ * PS =
      QH * PH⁻¹ * QS by calc PS * (PS⁻¹ * QH * PH⁻¹ * QS) * PS⁻¹ * PS
        = (PS * PS⁻¹) * (QH * PH⁻¹ * QS) * (PS⁻¹ * PS) := by simp only [Matrix.mul_assoc]
        _ = QH * PH⁻¹ * QS := by
          rw [mul_nonsing_inv PS hdetS, nonsing_inv_mul PS hdetS, Matrix.one_mul, Matrix.mul_one]]
  have herr := ihss_error_identity hB hβ (x := x) (xHalf := xHalf) (xNext := xNext) hsol
  change PS *ᵥ (xNext - xStar) = (QH * PH⁻¹ * QS) *ᵥ e - (QH * PH⁻¹) *ᵥ p - q at herr
  rw [herr, hconj_eq, WithLp.toLp_sub, WithLp.toLp_sub]
  have hmain := l2_opNorm_toLp_mulVec_le (PS * hssIterMatrix B β * PS⁻¹) (PS *ᵥ e)
  rw [l2_opNorm_conj_hssIterMatrix hB hβ] at hmain
  have hp_term : ‖WithLp.toLp 2 ((QH * PH⁻¹) *ᵥ p)‖ ≤ (c₁ * ε) * ‖WithLp.toLp 2 (PS *ᵥ e)‖ :=
    (l2_opNorm_toLp_mulVec_le (QH * PH⁻¹) p).trans
      ((mul_le_mul_of_nonneg_left hp_norm (norm_nonneg _)).trans_eq (by dsimp only [c₁]; ring))
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add hmain hp_term)) hq_norm).trans_eq (by dsimp only [c₁, c₂, c₃]; ring))

/-- **Global IHSS convergence under bounded inner tolerances**: for any strictly accretive `B`
and shift `β > 0`, there exist a uniform tolerance threshold `τ > 0` and contraction factor
`ρ ∈ [0, 1)` such that every IHSS trajectory with `ε_ℓ, η_ℓ ∈ [0, τ]` decays geometrically at
rate `ρ` in the `‖(β I + S)(·)‖₂` norm and converges to `B⁻¹ *ᵥ b`. -/
theorem exists_tol_ihss_contraction_and_tendsto {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {B : Matrix I I ℂ} (hB : B.IsStrictlyAccretive) {β : ℝ} (hβ : 0 < β) :
    ∃ τ > 0, ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
      ∀ (b : I → ℂ) (xSeq xHalfSeq : ℕ → I → ℂ) (εSeq ηSeq : ℕ → ℝ),
        (∀ ℓ : ℕ, εSeq ℓ ∈ Set.Icc 0 τ ∧ ηSeq ℓ ∈ Set.Icc 0 τ ∧
          IsIHSSStep B β (εSeq ℓ) (ηSeq ℓ) b (xSeq ℓ) (xHalfSeq ℓ) (xSeq (ℓ + 1))) →
        (∀ ℓ : ℕ, ‖WithLp.toLp 2 (((β : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix I I ℂ)) *ᵥ
              (xSeq ℓ - B⁻¹ *ᵥ b))‖ ≤ ρ ^ ℓ * ‖WithLp.toLp 2 (((β : ℂ) • 1 +
                (skewAdjointPart ℝ B : Matrix I I ℂ)) *ᵥ (xSeq 0 - B⁻¹ *ᵥ b))‖) ∧
          Tendsto (fun ℓ : ℕ ↦ WithLp.toLp 2 (xSeq ℓ)) atTop (nhds (WithLp.toLp 2 (B⁻¹ *ᵥ b))) := by
  set PH := (β : ℂ) • 1 + B.hermitianPart; set QH := (β : ℂ) • 1 - B.hermitianPart
  set PS := (β : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix I I ℂ)
  let c₁ := ‖QH * PH⁻¹‖ * ‖B * PS⁻¹‖; let c₂ := ‖B * PH⁻¹‖; let c₃ := ‖B * PH⁻¹‖ * ‖B * PS⁻¹‖
  have hc₁ : 0 ≤ c₁ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hc₂ : 0 ≤ c₂ := norm_nonneg _; have hc₃ : 0 ≤ c₃ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsig_lt : hssSigma B β < 1 := hssSigma_lt_one hB hβ
  have hsig_nn : 0 ≤ hssSigma B β := by
    obtain ⟨i₀⟩ := ‹Nonempty I›; rw [hssSigma_def]
    exact (div_nonneg (abs_nonneg _) (abs_nonneg _)).trans (Finset.le_sup' (fun i : I ↦
      |β - B.isHermitian_hermitianPart.eigenvalues i| /
        |β + B.isHermitian_hermitianPart.eigenvalues i|) (Finset.mem_univ i₀))
  let τ : ℝ := min 1 ((1 - hssSigma B β) / (2 * (c₁ + c₂ + c₃ + 1)))
  have hτ_pos : 0 < τ := lt_min zero_lt_one (div_pos (sub_pos.mpr hsig_lt) (by linarith))
  let ρ : ℝ := hssSigma B β + (1 - hssSigma B β) / 2
  have hρ_mem : ρ ∈ Set.Ico (0 : ℝ) 1 := by dsimp only [ρ]; exact ⟨by linarith, by linarith⟩
  refine ⟨τ, hτ_pos, ρ, hρ_mem, fun b xSeq xHalfSeq εSeq ηSeq hseq ↦ ?_⟩
  have hsol : B *ᵥ (B⁻¹ *ᵥ b) = b := by
    rw [mulVec_mulVec, mul_nonsing_inv B (B.isUnit_iff_isUnit_det.mp hB.isUnit), one_mulVec]
  have hdecay : ∀ ℓ : ℕ, ‖WithLp.toLp 2 (PS *ᵥ (xSeq ℓ - B⁻¹ *ᵥ b))‖ ≤
      ρ ^ ℓ * ‖WithLp.toLp 2 (PS *ᵥ (xSeq 0 - B⁻¹ *ᵥ b))‖ := fun ℓ ↦ by
    induction ℓ with
    | zero => simp
    | succ ℓ ih =>
      obtain ⟨hε_mem, hη_mem, hstep⟩ := hseq ℓ
      have h1 := ihss_one_step_norm_le hB hβ hε_mem.1 hη_mem.1 hsol hstep
      have hεη_le : εSeq ℓ * ηSeq ℓ ≤ τ := (mul_le_mul hε_mem.2 hη_mem.2 hη_mem.1
        hτ_pos.le).trans (mul_le_of_le_one_right hτ_pos.le (min_le_left _ _))
      have hrate_le : hssSigma B β + c₁ * εSeq ℓ + c₂ * ηSeq ℓ + c₃ * (εSeq ℓ * ηSeq ℓ) ≤ ρ := by
        have h0 : c₁ * εSeq ℓ + c₂ * ηSeq ℓ + c₃ * (εSeq ℓ * ηSeq ℓ) ≤ (c₁ + c₂ + c₃) * τ := by
          linarith [mul_le_mul_of_nonneg_left hε_mem.2 hc₁, mul_le_mul_of_nonneg_left hη_mem.2 hc₂,
            mul_le_mul_of_nonneg_left hεη_le hc₃]
        have hτ_bound : (c₁ + c₂ + c₃ + 1) * τ ≤ (1 - hssSigma B β) / 2 := by
          refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)).trans_eq ?_
          have hne : c₁ + c₂ + c₃ + 1 ≠ 0 := by linarith
          field_simp
        dsimp only [ρ]; nlinarith [hτ_pos.le]
      refine h1.trans ((mul_le_mul_of_nonneg_right hrate_le (norm_nonneg _)).trans ?_)
      rw [pow_succ']; exact (mul_le_mul_of_nonneg_left ih hρ_mem.1).trans_eq (by ring)
  refine ⟨hdecay, ?_⟩
  have hdetS := PS.isUnit_iff_isUnit_det.mp (isUnit_smul_one_add_skewAdjointPart B hβ)
  have hbound_x : ∀ ℓ : ℕ, ‖WithLp.toLp 2 (xSeq ℓ) - WithLp.toLp 2 (B⁻¹ *ᵥ b)‖ ≤
      (‖PS⁻¹‖ * ‖WithLp.toLp 2 (PS *ᵥ (xSeq 0 - B⁻¹ *ᵥ b))‖) * ρ ^ ℓ := fun ℓ ↦ by
    rw [← WithLp.toLp_sub, show xSeq ℓ - B⁻¹ *ᵥ b = PS⁻¹ *ᵥ (PS *ᵥ (xSeq ℓ - B⁻¹ *ᵥ b)) by
      rw [mulVec_mulVec, nonsing_inv_mul PS hdetS, one_mulVec]]
    exact (l2_opNorm_toLp_mulVec_le PS⁻¹ (PS *ᵥ (xSeq ℓ - B⁻¹ *ᵥ b))).trans
      ((mul_le_mul_of_nonneg_left (hdecay ℓ) (norm_nonneg _)).trans_eq (by ring))
  have hrhs : Tendsto (fun ℓ : ℕ ↦
      (‖PS⁻¹‖ * ‖WithLp.toLp 2 (PS *ᵥ (xSeq 0 - B⁻¹ *ᵥ b))‖) * ρ ^ ℓ) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_mem.1 hρ_mem.2).const_mul _
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ norm_nonneg _) hbound_x)

private lemma fin2_vec_ext {u v : Fin 2 → ℂ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption
private lemma fin2_mat_ext {A B : Matrix (Fin 2) (Fin 2) ℂ} (h00 : A 0 0 = B 0 0)
    (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma fin2_l2_opNorm_le_of_entry_le {A : Matrix (Fin 2) (Fin 2) ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (h00 : ‖A 0 0‖ ≤ ε) (h01 : ‖A 0 1‖ ≤ ε) (h10 : ‖A 1 0‖ ≤ ε) (h11 : ‖A 1 1‖ ≤ ε) :
    ‖A‖ ≤ 2 * ε := by
  refine (l2_opNorm_le_card_mul_of_entry_le hε fun i j ↦ ?_).trans (by simp)
  fin_cases i <;> fin_cases j <;> assumption

/-- Explicit `2 × 2` non-Hermitian strictly accretive witness `B = ![![2, 1], ![-1, 3]]`
admitting a genuinely inexact IHSS step (`xHalf ≠ hssHalfStep`, `xNext ≠ hssStep`) with positive
tolerances `ε, η > 0` and strict Bai–Golub–Ng contraction factor `< 1`. -/
theorem ihss_nonHermitian_witness :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℂ) (β ε η : ℝ) (b x xHalf xNext xStar : Fin 2 → ℂ),
      ¬B.IsHermitian ∧ B.IsStrictlyAccretive ∧ 0 < β ∧ 0 < ε ∧ 0 < η ∧ B *ᵥ xStar = b ∧
        IsIHSSStep B β ε η b x xHalf xNext ∧ xHalf ≠ hssHalfStep B β b x ∧
        xNext ≠ hssStep B β b x ∧ hssSigma B β +
          ‖((β : ℂ) • 1 - B.hermitianPart) * ((β : ℂ) • 1 + B.hermitianPart)⁻¹‖ *
            ‖B * ((β : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix (Fin 2) (Fin 2) ℂ))⁻¹‖ * ε +
          ‖B * ((β : ℂ) • 1 + B.hermitianPart)⁻¹‖ * η +
          ‖B * ((β : ℂ) • 1 + B.hermitianPart)⁻¹‖ *
            ‖B * ((β : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix (Fin 2) (Fin 2) ℂ))⁻¹‖ *
            (ε * η) < 1 := by
  let B : Matrix (Fin 2) (Fin 2) ℂ := ![![2, 1], ![-1, 3]]; let xStar : Fin 2 → ℂ := ![1, 0]
  let b : Fin 2 → ℂ := ![2, -1]; let x : Fin 2 → ℂ := ![0, 0]
  let xHalf : Fin 2 → ℂ := ![1 / 2, -19 / 100]; let xNext : Fin 2 → ℂ := ![24 / 25, 7 / 100]
  let Smat : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 1], ![-1, 0]]
  let PSmat : Matrix (Fin 2) (Fin 2) ℂ := ![![2, 1], ![-1, 2]]
  let PSinv : Matrix (Fin 2) (Fin 2) ℂ := ![![2 / 5, -1 / 5], ![1 / 5, 2 / 5]]
  have hnotHerm : ¬B.IsHermitian := fun h ↦ by
    have h01 := congrFun (congrFun h.eq 0) 1
    rw [Matrix.conjTranspose_apply] at h01; dsimp [B] at h01; norm_num at h01
  have hH_eq : B.hermitianPart = diagonal ![(2 : ℂ), 3] := by
    rw [Matrix.hermitianPart_def]; ext i j
    rw [Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> simp [B] <;> norm_num
  have hS_eq : (skewAdjointPart ℝ B : Matrix (Fin 2) (Fin 2) ℂ) = Smat := by
    ext i j; simp only [skewAdjointPart_apply_coe, Matrix.smul_apply, Matrix.sub_apply,
      star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.real_smul, invOf_eq_inv]
    fin_cases i <;> fin_cases j <;> simp [B, Smat] <;> norm_num
  have hB : B.IsStrictlyAccretive := by
    rw [isStrictlyAccretive_iff_posDef_hermitianPart, hH_eq]
    exact PosDef.diagonal fun i ↦ by fin_cases i <;> rw [RCLike.pos_iff] <;> norm_num
  have hsol : B *ᵥ xStar = b := by
    refine fin2_vec_ext ?_ ?_ <;>
      (rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; dsimp [B, xStar, b]; norm_num)
  have hPH_eq : ((2 : ℝ) : ℂ) • 1 + B.hermitianPart = diagonal ![(4 : ℂ), 5] := by
    rw [hH_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hQH_eq : ((2 : ℝ) : ℂ) • 1 - B.hermitianPart = diagonal ![(0 : ℂ), -1] := by
    rw [hH_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hPH_inv : (((2 : ℝ) : ℂ) • 1 + B.hermitianPart)⁻¹ = diagonal ![(1 / 4 : ℂ), 1 / 5] := by
    refine Matrix.inv_eq_right_inv ?_; rw [hPH_eq, diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hPS_eq : ((2 : ℝ) : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix (Fin 2) (Fin 2) ℂ) = PSmat := by
    rw [hS_eq]; refine fin2_mat_ext ?_ ?_ ?_ ?_ <;>
      (simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
       dsimp [Smat, PSmat]; norm_num)
  have hPS_inv : (((2 : ℝ) : ℂ) • 1 +
      (skewAdjointPart ℝ B : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ = PSinv := by
    refine Matrix.inv_eq_right_inv ?_; rw [hPS_eq]; refine fin2_mat_ext ?_ ?_ ?_ ?_ <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_two]; dsimp [PSmat, PSinv]
       simp only [Matrix.one_apply]; norm_num)
  have norm_sq_fin2 (v : Fin 2 → ℝ) :
      ‖(WithLp.toLp 2 (fun i ↦ (v i : ℂ)) : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hp_eq : (b - B *ᵥ x) - (((2 : ℝ) : ℂ) • 1 + B.hermitianPart) *ᵥ (xHalf - x) =
      fun i ↦ ((![(0 : ℝ), -1 / 20] i : ℝ) : ℂ) := by
    rw [hPH_eq]; refine fin2_vec_ext ?_ ?_ <;>
      (simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
       dsimp [B, b, x, xHalf]; norm_num)
  have hstep : IsIHSSStep B 2 (1 / 40) (1 / 50) b x xHalf xNext := by
    have hq_eq : (b - B *ᵥ xHalf) - (((2 : ℝ) : ℂ) • 1 +
        (skewAdjointPart ℝ B : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ (xNext - xHalf) =
        fun i ↦ ((![(1 / 100 : ℝ), 1 / 100] i : ℝ) : ℂ) := by
      rw [hPS_eq]; refine fin2_vec_ext ?_ ?_ <;>
        (simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
         dsimp [B, b, PSmat, xHalf, xNext]; norm_num)
    have hr_eq : b - B *ᵥ x = fun i ↦ ((![(2 : ℝ), -1] i : ℝ) : ℂ) := by
      refine fin2_vec_ext ?_ ?_ <;>
        (simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
         dsimp [B, b, x]; norm_num)
    have hrHalf_eq : b - B *ᵥ xHalf = fun i ↦ ((![(119 / 100 : ℝ), 7 / 100] i : ℝ) : ℂ) := by
      refine fin2_vec_ext ?_ ?_ <;>
        (simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
         dsimp [B, b, xHalf]; norm_num)
    rw [isIHSSStep_def, hp_eq, hq_eq, hr_eq, hrHalf_eq]
    refine ⟨(sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_,
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩ <;>
    · rw [mul_pow, norm_sq_fin2, norm_sq_fin2]; norm_num
  have hxHalf_ne : xHalf ≠ hssHalfStep B 2 b x := fun heq ↦ by
    have hp0 : (b - B *ᵥ x) - (((2 : ℝ) : ℂ) • 1 + B.hermitianPart) *ᵥ (xHalf - x) = 0 := by
      rw [ihss_half_residual_eq, (hssHalfStep_eq_iff hB (by norm_num) b x xHalf).mp heq, sub_self]
    rw [hp_eq] at hp0; have h1 := congrFun hp0 1; dsimp at h1; norm_num at h1
  have hxNext_ne : xNext ≠ hssStep B 2 b x := fun heq ↦ by
    have hhalf_val : hssHalfStep B 2 b x = ![1 / 2, -1 / 5] := by
      rw [hssHalfStep_def, hPH_inv, hS_eq]; refine fin2_vec_ext ?_ ?_ <;>
        (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; dsimp [Smat, b, x]; norm_num)
    have h1 := congrFun heq 1; rw [hssStep_def, hhalf_val, hPS_inv, hQH_eq] at h1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply] at h1
    dsimp [PSinv, b, xNext] at h1; norm_num at h1
  have hsig_eq : hssSigma B 2 = 1 / 5 := by
    have htr : RCLike.re (diagonal ![(2 : ℂ), 3]).trace = 5 := by
      rw [Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
    have hdet : RCLike.re (diagonal ![(2 : ℂ), 3]).det = 6 := by
      rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
    rw [hssSigma_eq_max hB (by norm_num), B.isHermitian_hermitianPart.minEigenvalue_fin_two,
      B.isHermitian_hermitianPart.maxEigenvalue_fin_two, hH_eq, htr, hdet]; norm_num
  have hc1_norm : ‖(((2 : ℝ) : ℂ) • 1 - B.hermitianPart) *
      (((2 : ℝ) : ℂ) • 1 + B.hermitianPart)⁻¹‖ = 1 / 5 := by
    rw [hQH_eq, hPH_inv, diagonal_mul_diagonal, show
      (fun i : Fin 2 ↦ ![(0 : ℂ), -1] i * ![(1 / 4 : ℂ), 1 / 5] i) =
        fun i ↦ ((![(0 : ℝ), -1 / 5] i : ℝ) : ℂ) by refine fin2_vec_ext ?_ ?_ <;> norm_num,
      l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · rw [Complex.norm_real]; fin_cases i <;> norm_num
    · have h1 := norm_le_pi_norm (fun i : Fin 2 ↦ ((![(0 : ℝ), -1 / 5] i : ℝ) : ℂ)) 1
      rw [Complex.norm_real] at h1; simpa using h1
  have hBPS_le :
      ‖B * (((2 : ℝ) : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix (Fin 2) (Fin 2) ℂ))⁻¹‖ ≤ 4 := by
    rw [hPS_inv, show B * PSinv = fun i j ↦ ((![![(1 : ℝ), 0], ![1 / 5, 7 / 5]] i j : ℝ) : ℂ) by
      refine fin2_mat_ext ?_ ?_ ?_ ?_ <;>
        (rw [Matrix.mul_apply, Fin.sum_univ_two]; dsimp [B, PSinv]; norm_num)]
    refine (fin2_l2_opNorm_le_of_entry_le (ε := 2) (by norm_num) ?_ ?_ ?_ ?_).trans_eq
      (by norm_num) <;> (rw [Complex.norm_real]; norm_num)
  have hBPH_le : ‖B * (((2 : ℝ) : ℂ) • 1 + B.hermitianPart)⁻¹‖ ≤ 2 := by
    rw [hPH_inv, show B * diagonal ![(1 / 4 : ℂ), 1 / 5] =
      fun i j ↦ ((![![(1 / 2 : ℝ), 1 / 5], ![-1 / 4, 3 / 5]] i j : ℝ) : ℂ) by
      refine fin2_mat_ext ?_ ?_ ?_ ?_ <;> (rw [Matrix.mul_diagonal]; dsimp [B]; norm_num)]
    refine (fin2_l2_opNorm_le_of_entry_le (ε := 1) (by norm_num) ?_ ?_ ?_ ?_).trans_eq
      (by norm_num) <;> (rw [Complex.norm_real]; norm_num)
  refine ⟨B, 2, 1 / 40, 1 / 50, b, x, xHalf, xNext, xStar,
    hnotHerm, hB, by norm_num, by norm_num, by norm_num, hsol, hstep, hxHalf_ne, hxNext_ne, ?_⟩
  rw [hsig_eq, hc1_norm]
  nlinarith [norm_nonneg (B * (((2 : ℝ) : ℂ) • 1 + B.hermitianPart)⁻¹),
    norm_nonneg (B * (((2 : ℝ) : ℂ) • 1 + (skewAdjointPart ℝ B : Matrix (Fin 2) (Fin 2) ℂ))⁻¹)]

end Papers.arxiv_2608_24576
