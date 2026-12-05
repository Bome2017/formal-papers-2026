module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Bing, Chao Wang, "Adaptive Kernel Ridge
   Regression with Linear Structure: Sharp Oracle Inequalities and Minimax Optimality",
   arXiv:2605.11806, https://arxiv.org/abs/2605.11806. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11806.Basic

import Mathlib.Tactic.Positivity

/-!
# Joint, Two-Step, and Iterative Adaptive KRR Estimators (`arXiv:2605.11806`)

Formalizes Section 2 (`sec_method_krr`), Remark 1 (`rem_twostep`), and Section B (`app_pf_sec_2`
and `app_comp_two`, `\eqref{def_g_two}`) of Bing and Wang (`arXiv:2605.11806`):

* Joint Adaptive KRR objective `akrrObjective` (`\eqref{def_proposed_crit}`), profiled linear
  estimator `akrrProfileAlpha`, Gram coefficients `akrrW` (`\eqref{coeff}`), RKHS component
  `akrrG`, linear component `akrrAlpha`, out-of-sample predictor `akrrPred` (`\eqref{proposed_m}`),
  and closed-form sample fit `akrrPred_apply_sample` (`\eqref{fit}`).
* Proof of invertibility of `Q_X K + λ I_n` (`isUnit_projCompMatrix_mul_kernelMatrix_add_smul`),
  global Gram optimality `isMinOn_akrrWObj`, and joint global optimality
  `isMinOn_akrrObjective`.
* Naive two-step procedure (`twoStepAlpha`, `twoStepW`, `twoStepG`, `twoStepPred`) with explicit
  representer (`\eqref{def_g_two}`) and sample fit vector.
* Iterative alternating OLS/KRR procedure (`iterPair`, `iterAlpha`, `iterG`, `iterPred`),
  identification of `T = 1` with the two-step estimator (`iterAlpha_one`, `iterG_one`,
  `iterPred_one`), fixed-point stationarity (`akrrAlpha_fixedPoint`, `akrrG_fixedPoint`), and
  fixed-point limit convergence as `T → ∞` (`tendsto_iterAlpha_atTop`, `tendsto_iterG_atTop`,
  `tendsto_iterPred_atTop`).
-/

@[expose] public section

namespace Papers.arxiv_2605_11806

open Filter Matrix ProbabilityTheory RKHS Topology
open scoped BigOperators InnerProductSpace

/-! ### Helper identities for scaled kernel linear combinations -/

section Helpers

variable {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H ↥𝒳 ℝ]

private lemma sampleGramMatrix_eq_nsmul_kernelMatrix (hn : 0 < n) (X : Fin n → ↥𝒳) :
    RKHS.sampleGramMatrix H X = (n : ℝ) • kernelMatrix H X := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [kernelMatrix_def, smul_smul, mul_inv_cancel₀ hn0, one_smul]

/-- Evaluating a `√n`-rescaled kernel linear combination at the sample points produces
`√n • (K *ᵥ w)`. -/
theorem kernelLinComb_scaled_apply_sample (hn : 0 < n) (X : Fin n → ↥𝒳)
    (w : Fin n → ℝ) :
    (fun i : Fin n ↦
      RKHS.kernelLinComb H X ((Real.sqrt (n : ℝ))⁻¹ • w) (X i)) =
      Real.sqrt (n : ℝ) • (kernelMatrix H X *ᵥ w) := by
  have hsr_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hn_sr : (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ = Real.sqrt (n : ℝ) := by
    calc (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹
        = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ))⁻¹ := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
      _ = Real.sqrt (n : ℝ) := by rw [mul_assoc, mul_inv_cancel₀ hsr_pos.ne', mul_one]
  ext i
  rw [RKHS.kernelLinComb_apply_sample, sampleGramMatrix_eq_nsmul_kernelMatrix H hn X,
    Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, hn_sr, Pi.smul_apply]

/-- Squared RKHS norm of a `√n`-rescaled kernel linear combination equals `w ⬝ᵥ (K *ᵥ w)`. -/
theorem norm_sq_kernelLinComb_scaled (hn : 0 < n) (X : Fin n → ↥𝒳)
    (w : Fin n → ℝ) :
    ‖RKHS.kernelLinComb H X ((Real.sqrt (n : ℝ))⁻¹ • w)‖ ^ 2 =
      w ⬝ᵥ (kernelMatrix H X *ᵥ w) := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [RKHS.norm_sq_kernelLinComb, sampleGramMatrix_eq_nsmul_kernelMatrix H hn X,
    Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul]
  have hcoef : (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ = 1 := by
    calc (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹
        = (n : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹) := by ring
      _ = (n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))⁻¹ := by rw [← mul_inv]
      _ = (n : ℝ) * (n : ℝ)⁻¹ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
      _ = 1 := mul_inv_cancel₀ hn0
  rw [← mul_assoc, hcoef, one_mul]

end Helpers

/-! ### Joint Adaptive Kernel Ridge Regression (Section 2) -/

section JointAKRR

variable {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}

/-- Joint Adaptive KRR objective (`\eqref{def_proposed_crit}`):
`n⁻¹ ∑ i, (y i - ⟪(X i).1, α⟫_ℝ - g (X i)) ^ 2 + lam * ‖g‖ ^ 2`. -/
noncomputable def akrrObjective (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (lam : ℝ)
    (α : EuclideanSpace ℝ (Fin d)) (g : H) : ℝ :=
  ((n : ℝ)⁻¹ * ∑ i : Fin n,
    (y i - ⟪(X i : EuclideanSpace ℝ (Fin d)), α⟫_ℝ - g (X i)) ^ 2) + lam * ‖g‖ ^ 2

theorem akrrObjective_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (lam : ℝ)
    (α : EuclideanSpace ℝ (Fin d)) (g : H) :
    akrrObjective H X y lam α g =
      ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (y i - ⟪(X i : EuclideanSpace ℝ (Fin d)), α⟫_ℝ - g (X i)) ^ 2) + lam * ‖g‖ ^ 2 :=
  rfl

/-- Profiled OLS linear parameter
$\wh\alpha_g = (\mathbb{X}^\top \mathbb{X})^{-1}\mathbb{X}^\top(\mathbb{Y} - g(\mathbb{X}))$
for a fixed function `g : ↥𝒳 → ℝ`. -/
noncomputable def akrrProfileAlpha (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (g : ↥𝒳 → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (multipleOlsEstimate (designMatrix X) (y - fun i ↦ g (X i)))

theorem akrrProfileAlpha_def (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (g : ↥𝒳 → ℝ) :
    akrrProfileAlpha X y g =
      WithLp.toLp 2 (multipleOlsEstimate (designMatrix X) (y - fun i ↦ g (X i))) :=
  rfl

/-- Profiled objective obtained by substituting `akrrProfileAlpha X y g` into `akrrObjective`:
`n⁻¹ ∑ i, (Q_X *ᵥ (y - g(X))) i ^ 2 + lam * ‖g‖ ^ 2`. -/
noncomputable def akrrReducedObjective (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (lam : ℝ) (g : H) : ℝ :=
  ((n : ℝ)⁻¹ * ∑ i : Fin n,
    (projCompMatrix X *ᵥ (y - fun j ↦ g (X j))) i ^ 2) + lam * ‖g‖ ^ 2

theorem akrrReducedObjective_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (lam : ℝ) (g : H) :
    akrrReducedObjective H X y lam g =
      ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (projCompMatrix X *ᵥ (y - fun j ↦ g (X j))) i ^ 2) + lam * ‖g‖ ^ 2 :=
  rfl

/-- Profiling out `α` in `akrrObjective` leaves `akrrReducedObjective H X y lam g` as the sharp
lower bound, attained at `akrrProfileAlpha X y g`. -/
theorem akrrReducedObjective_le_akrrObjective (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H ↥𝒳 ℝ]
    {X : Fin n → ↥𝒳} (hX : Function.Injective (designMatrix X).mulVec)
    (y : Fin n → ℝ) (lam : ℝ) (α : EuclideanSpace ℝ (Fin d)) (g : H) :
    akrrReducedObjective H X y lam g ≤ akrrObjective H X y lam α g := by
  have hmin := (dotProduct_projCompMatrix_isMin hX y (fun i ↦ g (X i))).1 α
  have heq : ∑ i : Fin n, (y i - (⟪(X i : EuclideanSpace ℝ (Fin d)), α⟫_ℝ + g (X i))) ^ 2 =
      ∑ i : Fin n, (y i - ⟪(X i : EuclideanSpace ℝ (Fin d)), α⟫_ℝ - g (X i)) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq] at hmin
  rw [akrrReducedObjective_def, akrrObjective_def]
  exact add_le_add (mul_le_mul_of_nonneg_left hmin (inv_nonneg.mpr (Nat.cast_nonneg n))) le_rfl

theorem akrrObjective_akrrProfileAlpha (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H ↥𝒳 ℝ]
    {X : Fin n → ↥𝒳} (hX : Function.Injective (designMatrix X).mulVec)
    (y : Fin n → ℝ) (lam : ℝ) (g : H) :
    akrrObjective H X y lam (akrrProfileAlpha X y g) g = akrrReducedObjective H X y lam g := by
  have heq := (dotProduct_projCompMatrix_isMin hX y (fun i ↦ g (X i))).2
  rw [← akrrProfileAlpha_def] at heq
  have heq' : ∑ i : Fin n,
      (y i - ⟪(X i : EuclideanSpace ℝ (Fin d)), akrrProfileAlpha X y g⟫_ℝ - g (X i)) ^ 2 =
      ∑ i : Fin n,
        (y i - (⟪(X i : EuclideanSpace ℝ (Fin d)), akrrProfileAlpha X y g⟫_ℝ + g (X i))) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [akrrObjective_def, akrrReducedObjective_def, heq', heq]

/-- Invertibility of $Q_{\mathbb{X}} \mathbb{K} + \lambda \mathbb{I}_n$ (`app_pf_sec_2`). -/
theorem isUnit_projCompMatrix_mul_kernelMatrix_add_smul
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ↥𝒳 ℝ] {X : Fin n → ↥𝒳} (hX : Function.Injective (designMatrix X).mulVec)
    {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (projCompMatrix X * kernelMatrix H X + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  isUnit_mul_add_smul_of_posSemidef (projCompMatrix_posSemidef hX)
    (kernelMatrix_posSemidef H X) hlam

/-- Gram-coefficient objective (`\eqref{coeff}`):
`n⁻¹ ∑ i, (Q_X *ᵥ (y - √n • (K *ᵥ w))) i ^ 2 + lam * (w ⬝ᵥ (K *ᵥ w))`. -/
noncomputable def akrrWObj (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (lam : ℝ) (w : Fin n → ℝ) : ℝ :=
  ((n : ℝ)⁻¹ * ∑ i : Fin n,
    (projCompMatrix X *ᵥ (y - Real.sqrt (n : ℝ) • (kernelMatrix H X *ᵥ w))) i ^ 2) +
    lam * (w ⬝ᵥ (kernelMatrix H X *ᵥ w))

theorem akrrWObj_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (lam : ℝ) (w : Fin n → ℝ) :
    akrrWObj H X y lam w =
      ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (projCompMatrix X *ᵥ (y - Real.sqrt (n : ℝ) • (kernelMatrix H X *ᵥ w))) i ^ 2) +
        lam * (w ⬝ᵥ (kernelMatrix H X *ᵥ w)) :=
  rfl

/-- Explicit representer coefficient vector (`\eqref{coeff}`):
`w_hat = n⁻¹/² (Q_X K + λ I_n)⁻¹ Q_X Y`. -/
noncomputable def akrrW (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (lam : ℝ) : Fin n → ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ •
    ((projCompMatrix X * kernelMatrix H X + lam • 1)⁻¹ *ᵥ (projCompMatrix X *ᵥ y))

theorem akrrW_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (lam : ℝ) :
    akrrW H X y lam = (Real.sqrt (n : ℝ))⁻¹ •
      ((projCompMatrix X * kernelMatrix H X + lam • 1)⁻¹ *ᵥ (projCompMatrix X *ᵥ y)) :=
  rfl

/-- Explicit RKHS component $\wh g = n^{-1/2} \sum_{i=1}^n \wh w_i K(X_i, \cdot)$. -/
noncomputable def akrrG (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (lam : ℝ) : H :=
  RKHS.kernelLinComb H X ((Real.sqrt (n : ℝ))⁻¹ • akrrW H X y lam)

theorem akrrG_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (lam : ℝ) :
    akrrG H X y lam = RKHS.kernelLinComb H X ((Real.sqrt (n : ℝ))⁻¹ • akrrW H X y lam) :=
  rfl

/-- Explicit linear coefficient estimator
$\wh\alpha = (\mathbb{X}^\top \mathbb{X})^{-1}\mathbb{X}^\top(\mathbb{Y} - \wh g(\mathbb{X}))$. -/
noncomputable def akrrAlpha (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (lam : ℝ) : EuclideanSpace ℝ (Fin d) :=
  akrrProfileAlpha X y (akrrG H X y lam)

theorem akrrAlpha_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (lam : ℝ) :
    akrrAlpha H X y lam = akrrProfileAlpha X y (akrrG H X y lam) :=
  rfl

/-- Joint Adaptive KRR predictor (`\eqref{proposed_m}`):
$\wh f(x) = \langle x, \wh\alpha \rangle + \wh g(x)$. -/
noncomputable def akrrPred (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (lam : ℝ) (x : ↥𝒳) : ℝ :=
  ⟪(x : EuclideanSpace ℝ (Fin d)), akrrAlpha H X y lam⟫_ℝ + akrrG H X y lam x

theorem akrrPred_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (lam : ℝ) (x : ↥𝒳) :
    akrrPred H X y lam x =
      ⟪(x : EuclideanSpace ℝ (Fin d)), akrrAlpha H X y lam⟫_ℝ + akrrG H X y lam x :=
  rfl

/-- Sample evaluation $\wh g(\mathbb{X}) = \sqrt{n} \mathbb{K} \wh w$ (the missing $\sqrt{n}$
factor noted in `README.md#formalization-notes` for line 308 of the paper). -/
theorem akrrG_apply_sample_eq_sqrt_mulVec (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (hn : 0 < n) (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (lam : ℝ) :
    (fun i : Fin n ↦ akrrG H X y lam (X i)) =
      Real.sqrt (n : ℝ) • (kernelMatrix H X *ᵥ akrrW H X y lam) :=
  kernelLinComb_scaled_apply_sample H hn X (akrrW H X y lam)

/-- Closed-form sample vector $\wh g(\mathbb{X}) = \mathbb{K}(Q_{\mathbb{X}}\mathbb{K} +
\lambda \mathbb{I}_n)^{-1} Q_{\mathbb{X}} \mathbb{Y}$. -/
theorem akrrG_apply_sample (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (hn : 0 < n) (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (lam : ℝ) :
    (fun i : Fin n ↦ akrrG H X y lam (X i)) =
      (kernelMatrix H X * (projCompMatrix X * kernelMatrix H X + lam • 1)⁻¹ *
        projCompMatrix X) *ᵥ y := by
  have hsr : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  rw [akrrG_apply_sample_eq_sqrt_mulVec H hn X y lam, akrrW_def, Matrix.mulVec_smul,
    smul_smul, mul_inv_cancel₀ hsr, one_smul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- Exact sample fit vector (`\eqref{fit}`):
$\wh f(\mathbb{X}) = (P_{\mathbb{X}} + Q_{\mathbb{X}}\mathbb{K}(Q_{\mathbb{X}}\mathbb{K} +
\lambda \mathbb{I}_n)^{-1} Q_{\mathbb{X}})\mathbb{Y}$. -/
theorem akrrPred_apply_sample (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (hn : 0 < n) (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (lam : ℝ) :
    (fun i : Fin n ↦ akrrPred H X y lam (X i)) =
      (projMatrix X + projCompMatrix X * kernelMatrix H X *
        (projCompMatrix X * kernelMatrix H X + lam • 1)⁻¹ * projCompMatrix X) *ᵥ y := by
  let gX : Fin n → ℝ := fun i ↦ akrrG H X y lam (X i)
  have hlin : (fun i : Fin n ↦
      ⟪(X i : EuclideanSpace ℝ (Fin d)), akrrAlpha H X y lam⟫_ℝ) =
      projMatrix X *ᵥ (y - gX) := by
    ext i
    rw [akrrAlpha_def, akrrProfileAlpha_def, ← designMatrix_mulVec_apply]
    change (designMatrix X *ᵥ multipleOlsEstimate (designMatrix X) (y - gX)) i =
      (projMatrix X *ᵥ (y - gX)) i
    rw [multipleOlsEstimate_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← projMatrix_def]
  ext i
  rw [akrrPred_def]
  change (fun j ↦ ⟪(X j : EuclideanSpace ℝ (Fin d)), akrrAlpha H X y lam⟫_ℝ) i + gX i = _
  rw [hlin]
  have hfit : projMatrix X *ᵥ (y - gX) + gX = projMatrix X *ᵥ y + projCompMatrix X *ᵥ gX := by
    rw [Matrix.mulVec_sub, projCompMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  have hfit_i := congrFun hfit i
  change (projMatrix X *ᵥ (y - gX)) i + gX i = _ at hfit_i
  rw [hfit_i]
  have hgX : gX = (kernelMatrix H X * (projCompMatrix X * kernelMatrix H X + lam • 1)⁻¹ *
      projCompMatrix X) *ᵥ y := akrrG_apply_sample H hn X y lam
  rw [Matrix.add_mulVec, hgX, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-- Exact RKHS squared norm of `akrrG`: `‖akrrG H X y lam‖ ^ 2 = akrrW ⬝ᵥ (K *ᵥ akrrW)`. -/
theorem norm_sq_akrrG (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (hn : 0 < n) (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (lam : ℝ) :
    ‖akrrG H X y lam‖ ^ 2 = akrrW H X y lam ⬝ᵥ (kernelMatrix H X *ᵥ akrrW H X y lam) :=
  norm_sq_kernelLinComb_scaled H hn X (akrrW H X y lam)

/-- `akrrW` satisfies the linear system `(Q_X K + lam • 1) *ᵥ (√n • akrrW) = Q_X *ᵥ y`, and in
particular `Q_X *ᵥ akrrW = akrrW`. -/
theorem projCompMatrix_mulVec_akrrW (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (hn : 0 < n) {X : Fin n → ↥𝒳} (hX : Function.Injective (designMatrix X).mulVec)
    (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    projCompMatrix X *ᵥ akrrW H X y lam = akrrW H X y lam := by
  have hsr : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  let A := projCompMatrix X * kernelMatrix H X + lam • (1 : Matrix (Fin n) (Fin n) ℝ)
  let _ : Invertible A := (isUnit_projCompMatrix_mul_kernelMatrix_add_smul H hX hlam).invertible
  have hsys : A *ᵥ (Real.sqrt (n : ℝ) • akrrW H X y lam) = projCompMatrix X *ᵥ y := by
    rw [akrrW_def, smul_smul, mul_inv_cancel₀ hsr, one_smul, Matrix.mulVec_mulVec,
      Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hsys
  have hres : lam • (Real.sqrt (n : ℝ) • akrrW H X y lam) =
      projCompMatrix X *ᵥ (y - Real.sqrt (n : ℝ) • (kernelMatrix H X *ᵥ akrrW H X y lam)) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
    exact eq_sub_of_add_eq' hsys
  have hQres := congrArg (fun v ↦ projCompMatrix X *ᵥ v) hres
  rw [Matrix.mulVec_mulVec, projCompMatrix_mul_self hX, ← hres, Matrix.mulVec_smul,
    Matrix.mulVec_smul] at hQres
  exact smul_right_injective (Fin n → ℝ) hsr
    (smul_right_injective (Fin n → ℝ) hlam.ne' hQres)

/-- Exact quadratic excess identity for `akrrWObj` (`\eqref{coeff}`). -/
theorem akrrWObj_add_eq (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (hn : 0 < n) {X : Fin n → ↥𝒳} (hX : Function.Injective (designMatrix X).mulVec)
    (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) (δ : Fin n → ℝ) :
    akrrWObj H X y lam (akrrW H X y lam + δ) = akrrWObj H X y lam (akrrW H X y lam) +
      ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (projCompMatrix X *ᵥ (Real.sqrt (n : ℝ) • (kernelMatrix H X *ᵥ δ))) i ^ 2 +
        lam * (δ ⬝ᵥ (kernelMatrix H X *ᵥ δ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsr : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  set w₀ := akrrW H X y lam
  set K := kernelMatrix H X
  set Q := projCompMatrix X
  let A := Q * K + lam • (1 : Matrix (Fin n) (Fin n) ℝ)
  let _ : Invertible A := (isUnit_projCompMatrix_mul_kernelMatrix_add_smul H hX hlam).invertible
  have hsys : A *ᵥ (Real.sqrt (n : ℝ) • w₀) = Q *ᵥ y := by
    rw [show w₀ = akrrW H X y lam from rfl, akrrW_def, smul_smul, mul_inv_cancel₀ hsr, one_smul,
      Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  let r₀ := Q *ᵥ (y - Real.sqrt (n : ℝ) • (K *ᵥ w₀))
  let u := Q *ᵥ (Real.sqrt (n : ℝ) • (K *ᵥ δ))
  have hr₀_eq : r₀ = (lam * Real.sqrt (n : ℝ)) • w₀ := by
    dsimp only [r₀]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hsys
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mulVec_smul,
      mul_smul]
    exact (eq_sub_of_add_eq' hsys).symm
  have hdiff : Q *ᵥ (y - Real.sqrt (n : ℝ) • (K *ᵥ (w₀ + δ))) = r₀ - u := by
    dsimp only [r₀, u]
    rw [Matrix.mulVec_add, smul_add, sub_add_eq_sub_sub, Matrix.mulVec_sub]
  have hsum_sq : ∑ i : Fin n, (r₀ i - u i) ^ 2 =
      (∑ i : Fin n, r₀ i ^ 2) + (∑ i : Fin n, u i ^ 2) - 2 * (r₀ ⬝ᵥ u) := by
    have hpt : ∀ i : Fin n, (r₀ i - u i) ^ 2 = r₀ i ^ 2 + u i ^ 2 - 2 * (r₀ i * u i) :=
      fun i ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, dotProduct]
  have hcross : (n : ℝ)⁻¹ * (r₀ ⬝ᵥ u) = lam * (w₀ ⬝ᵥ (K *ᵥ δ)) := by
    have hQw : Q *ᵥ w₀ = w₀ := projCompMatrix_mulVec_akrrW H hn hX y hlam
    have hQT : Qᵀ = Q := (projCompMatrix_isSymm X).eq
    calc (n : ℝ)⁻¹ * (r₀ ⬝ᵥ u)
        = (n : ℝ)⁻¹ * (((lam * Real.sqrt (n : ℝ)) • w₀) ⬝ᵥ
            (Q *ᵥ (Real.sqrt (n : ℝ) • (K *ᵥ δ)))) := by rw [hr₀_eq]
      _ = ((n : ℝ)⁻¹ * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * lam) *
            (w₀ ⬝ᵥ (Q *ᵥ (K *ᵥ δ))) := by
          rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          ring
      _ = lam * (w₀ ⬝ᵥ (Q *ᵥ (K *ᵥ δ))) := by
          rw [Real.mul_self_sqrt hn_pos.le, inv_mul_cancel₀ hn_pos.ne', one_mul]
      _ = lam * ((Qᵀ *ᵥ w₀) ⬝ᵥ (K *ᵥ δ)) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = lam * (w₀ ⬝ᵥ (K *ᵥ δ)) := by rw [hQT, hQw]
  have hcross2 : (n : ℝ)⁻¹ * (2 * (r₀ ⬝ᵥ u)) = 2 * lam * (w₀ ⬝ᵥ (K *ᵥ δ)) := by
    linarith [hcross]
  have hKsym : δ ⬝ᵥ (K *ᵥ w₀) = w₀ ⬝ᵥ (K *ᵥ δ) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (kernelMatrix_isSymm H X).eq,
      dotProduct_comm]
  have hquadK : (w₀ + δ) ⬝ᵥ (K *ᵥ (w₀ + δ)) =
      w₀ ⬝ᵥ (K *ᵥ w₀) + 2 * (w₀ ⬝ᵥ (K *ᵥ δ)) + δ ⬝ᵥ (K *ᵥ δ) := by
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hKsym]
    ring
  rw [akrrWObj_def, akrrWObj_def, hdiff]
  change ((n : ℝ)⁻¹ * ∑ i : Fin n, (r₀ i - u i) ^ 2) +
      lam * ((w₀ + δ) ⬝ᵥ (K *ᵥ (w₀ + δ))) = _
  rw [hsum_sq, hquadK, mul_sub, mul_add, hcross2]
  ring

/-- `akrrW H X y lam` is a global minimizer of `akrrWObj H X y lam` (`\eqref{coeff}`). -/
theorem isMinOn_akrrWObj (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (hn : 0 < n) {X : Fin n → ↥𝒳} (hX : Function.Injective (designMatrix X).mulVec)
    (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsMinOn (akrrWObj H X y lam) Set.univ (akrrW H X y lam) := by
  intro w _
  have heq : w = akrrW H X y lam + (w - akrrW H X y lam) := (add_sub_cancel _ _).symm
  change akrrWObj H X y lam (akrrW H X y lam) ≤ akrrWObj H X y lam w
  rw [heq, akrrWObj_add_eq H hn hX y hlam (w - akrrW H X y lam)]
  have h1 : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
      (projCompMatrix X *ᵥ (Real.sqrt (n : ℝ) •
        (kernelMatrix H X *ᵥ (w - akrrW H X y lam)))) i ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 : 0 ≤ lam * ((w - akrrW H X y lam) ⬝ᵥ
      (kernelMatrix H X *ᵥ (w - akrrW H X y lam))) := by
    refine mul_nonneg hlam.le ?_
    simpa only [star_trivial] using
      (kernelMatrix_posSemidef H X).dotProduct_mulVec_nonneg (w - akrrW H X y lam)
  linarith

/-- Bridge between `akrrReducedObjective` and `akrrWObj` for scaled kernel linear combinations. -/
theorem akrrReducedObjective_kernelLinComb_scaled (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (hn : 0 < n) (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (lam : ℝ) (w : Fin n → ℝ) :
    akrrReducedObjective H X y lam (RKHS.kernelLinComb H X ((Real.sqrt (n : ℝ))⁻¹ • w)) =
      akrrWObj H X y lam w := by
  rw [akrrReducedObjective_def, akrrWObj_def,
    kernelLinComb_scaled_apply_sample H hn X w, norm_sq_kernelLinComb_scaled H hn X w]

/-- Joint global optimality (`\eqref{def_proposed_crit}`): `(akrrAlpha, akrrG)` globally
minimizes `akrrObjective H X y lam` over all `(α, g) : EuclideanSpace ℝ (Fin d) × H`. -/
theorem isMinOn_akrrObjective (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (hn : 0 < n) {X : Fin n → ↥𝒳} (hX : Function.Injective (designMatrix X).mulVec)
    (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsMinOn (fun p : EuclideanSpace ℝ (Fin d) × H ↦ akrrObjective H X y lam p.1 p.2)
      Set.univ (akrrAlpha H X y lam, akrrG H X y lam) := by
  rintro ⟨α, g⟩ _
  change akrrObjective H X y lam (akrrAlpha H X y lam) (akrrG H X y lam) ≤
    akrrObjective H X y lam α g
  obtain ⟨c, hc⟩ := RKHS.mem_sampleSubspace_iff_exists_kernelLinComb.mp (RKHS.sampleProj_mem X g)
  let w : Fin n → ℝ := Real.sqrt (n : ℝ) • c
  have hsr : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have hc_eq : (Real.sqrt (n : ℝ))⁻¹ • w = c := by
    simp only [w, smul_smul, inv_mul_cancel₀ hsr, one_smul]
  have hgp_val : akrrReducedObjective H X y lam (RKHS.sampleProj H X g) =
      akrrWObj H X y lam w := by
    rw [← hc, ← hc_eq, akrrReducedObjective_kernelLinComb_scaled H hn X y lam w]
  have hgp_le : akrrReducedObjective H X y lam (RKHS.sampleProj H X g) ≤
      akrrReducedObjective H X y lam g := by
    rw [akrrReducedObjective_def, akrrReducedObjective_def]
    have hsam : (fun j : Fin n ↦ RKHS.sampleProj H X g (X j)) = fun j : Fin n ↦ g (X j) := by
      ext j; exact RKHS.sampleProj_apply_sample X g j
    rw [hsam]
    have hnorm : ‖RKHS.sampleProj H X g‖ ^ 2 ≤ ‖g‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (RKHS.norm_sampleProj_le X g) 2
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm hlam.le)
  calc akrrObjective H X y lam (akrrAlpha H X y lam) (akrrG H X y lam)
      = akrrReducedObjective H X y lam (akrrG H X y lam) :=
        akrrObjective_akrrProfileAlpha H hX y lam (akrrG H X y lam)
    _ = akrrWObj H X y lam (akrrW H X y lam) :=
        akrrReducedObjective_kernelLinComb_scaled H hn X y lam (akrrW H X y lam)
    _ ≤ akrrWObj H X y lam w := isMinOn_akrrWObj H hn hX y hlam (Set.mem_univ w)
    _ = akrrReducedObjective H X y lam (RKHS.sampleProj H X g) := hgp_val.symm
    _ ≤ akrrReducedObjective H X y lam g := hgp_le
    _ ≤ akrrObjective H X y lam α g := akrrReducedObjective_le_akrrObjective H hX y lam α g

end JointAKRR

/-! ### Two-step and iterative procedures (`rem_twostep`, `app_comp_two`) -/

section TwoStepAndIterative

variable {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}

/-- Naive two-step linear OLS estimator
$\wh\alpha_{\mathrm{two}} = (\mathbb{X}^\top \mathbb{X})^{-1}\mathbb{X}^\top \mathbb{Y}$
(`rem_twostep`). -/
noncomputable def twoStepAlpha (X : Fin n → ↥𝒳) (y : Fin n → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (multipleOlsEstimate (designMatrix X) y)

theorem twoStepAlpha_def (X : Fin n → ↥𝒳) (y : Fin n → ℝ) :
    twoStepAlpha X y = WithLp.toLp 2 (multipleOlsEstimate (designMatrix X) y) :=
  rfl

/-- Two-step representer coefficients (`\eqref{def_g_two}`):
$\wt w = n^{-1/2} (\mathbb{K} + \lambda \mathbb{I}_n)^{-1} Q_{\mathbb{X}} \mathbb{Y}$. -/
noncomputable def twoStepW (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (lam : ℝ) : Fin n → ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ • ((kernelMatrix H X + lam • 1)⁻¹ *ᵥ (projCompMatrix X *ᵥ y))

theorem twoStepW_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (lam : ℝ) :
    twoStepW H X y lam =
      (Real.sqrt (n : ℝ))⁻¹ • ((kernelMatrix H X + lam • 1)⁻¹ *ᵥ (projCompMatrix X *ᵥ y)) :=
  rfl

/-- Two-step RKHS component $\wh g_{\mathrm{two}}$ solving standard KRR on the OLS residuals
$Q_{\mathbb{X}} \mathbb{Y}$ (`rem_twostep`). -/
noncomputable def twoStepG (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) : H :=
  RKHS.krrEstimator H X (projCompMatrix X *ᵥ y) hlam

theorem twoStepG_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    twoStepG H X y hlam = RKHS.krrEstimator H X (projCompMatrix X *ᵥ y) hlam :=
  rfl

/-- Explicit representer formula `\eqref{def_g_two}`:
$\wh g_{\mathrm{two}} = n^{-1/2} \sum_{i=1}^n \wt w_i K(X_i, \cdot)$. -/
theorem twoStepG_eq_kernelLinComb (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    twoStepG H X y hlam = RKHS.kernelLinComb H X ((Real.sqrt (n : ℝ))⁻¹ • twoStepW H X y lam) := by
  obtain ⟨α, hrep, hsys⟩ := RKHS.krrEstimator_scalarId_gram_representer H
    (isScalarIdKernel_self H) X (projCompMatrix X *ᵥ y) hlam
  have hrep' : twoStepG H X y hlam = RKHS.kernelLinComb H X α := by
    rw [twoStepG_def, hrep, RKHS.kernelLinComb_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← map_smul, smul_eq_mul, mul_one]
  have hsys' : (kernelMatrix H X + lam • 1) *ᵥ α = ((n : ℝ)⁻¹) • (projCompMatrix X *ᵥ y) := by
    ext i
    have hi := hsys i
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [smul_eq_mul] at hi
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, kernelMatrix_def,
      Matrix.smul_mulVec, Matrix.mulVec, dotProduct, RKHS.sampleGramMatrix_apply] using hi
  let _ : Invertible (kernelMatrix H X + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    (isUnit_kernelMatrix_add_smul H X hlam).invertible
  have hα : α = (Real.sqrt (n : ℝ))⁻¹ • twoStepW H X y lam := by
    have hn_inv : (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
    calc α = ((kernelMatrix H X + lam • 1)⁻¹ * (kernelMatrix H X + lam • 1)) *ᵥ α := by
          rw [Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
      _ = (kernelMatrix H X + lam • 1)⁻¹ *ᵥ (((n : ℝ)⁻¹) • (projCompMatrix X *ᵥ y)) := by
          rw [← Matrix.mulVec_mulVec, hsys']
      _ = (Real.sqrt (n : ℝ))⁻¹ • twoStepW H X y lam := by
          rw [twoStepW_def, smul_smul, hn_inv, Matrix.mulVec_smul]
  rw [hrep', hα]

/-- Two-step predictor $\wh f_{\mathrm{two}}(x) = \langle x, \wh\alpha_{\mathrm{two}} \rangle +
\wh g_{\mathrm{two}}(x)$. -/
noncomputable def twoStepPred (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) (x : ↥𝒳) : ℝ :=
  ⟪(x : EuclideanSpace ℝ (Fin d)), twoStepAlpha X y⟫_ℝ + twoStepG H X y hlam x

theorem twoStepPred_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) (x : ↥𝒳) :
    twoStepPred H X y hlam x =
      ⟪(x : EuclideanSpace ℝ (Fin d)), twoStepAlpha X y⟫_ℝ + twoStepG H X y hlam x :=
  rfl

/-- Sample fit vector of the two-step predictor (`rem_twostep`):
$\wh f_{\mathrm{two}}(\mathbb{X}) = P_{\mathbb{X}} \mathbb{Y} +
\mathbb{K}(\mathbb{K} + \lambda \mathbb{I}_n)^{-1} Q_{\mathbb{X}} \mathbb{Y}$. -/
theorem twoStepPred_apply_sample (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (fun i : Fin n ↦ twoStepPred H X y hlam (X i)) =
      (projMatrix X + kernelMatrix H X * (kernelMatrix H X + lam • 1)⁻¹ *
        projCompMatrix X) *ᵥ y := by
  have hg : (fun i : Fin n ↦ twoStepG H X y hlam (X i)) =
      krrFitVec H X (projCompMatrix X *ᵥ y) lam :=
    krrEstimator_apply_sample_eq_krrFitVec H X (projCompMatrix X *ᵥ y) hlam
  have hlin : (fun i : Fin n ↦ ⟪(X i : EuclideanSpace ℝ (Fin d)), twoStepAlpha X y⟫_ℝ) =
      projMatrix X *ᵥ y := by
    ext i
    rw [twoStepAlpha_def, ← designMatrix_mulVec_apply]
    change (designMatrix X *ᵥ multipleOlsEstimate (designMatrix X) y) i = (projMatrix X *ᵥ y) i
    rw [multipleOlsEstimate_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← projMatrix_def]
  ext i
  rw [twoStepPred_def]
  change (fun j ↦ ⟪(X j : EuclideanSpace ℝ (Fin d)), twoStepAlpha X y⟫_ℝ) i +
      (fun j ↦ twoStepG H X y hlam (X j)) i = _
  rw [hlin, hg, krrFitVec_def, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_mulVec]

/-- Alternating OLS / KRR iteration state `(wh α_t, wh g_t)` from Remark 1 (`rem_twostep`),
initialized at `(0, 0)` at `t = 0`. -/
noncomputable def iterPair (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ℕ → EuclideanSpace ℝ (Fin d) × H
  | 0 => (0, 0)
  | t + 1 =>
      let α_next := akrrProfileAlpha X y (iterPair H X y hlam t).2
      let g_next := RKHS.krrEstimator H X
        (y - designMatrix X *ᵥ α_next.ofLp) hlam
      (α_next, g_next)

/-- Linear iterate $\wh\alpha_t$ at iteration `t` of the alternating OLS/KRR procedure
(`rem_twostep`). -/
noncomputable def iterAlpha (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  (iterPair H X y hlam t).1

/-- RKHS iterate $\wh g_t$ at iteration `t` of the alternating OLS/KRR procedure (`rem_twostep`).
-/
noncomputable def iterG (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) (t : ℕ) : H :=
  (iterPair H X y hlam t).2

/-- Combined predictor $\wh f_t(x) = \langle x, \wh\alpha_t \rangle + \wh g_t(x)$ after `t`
iterations (`rem_twostep`). -/
noncomputable def iterPred (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) (t : ℕ) (x : ↥𝒳) : ℝ :=
  ⟪(x : EuclideanSpace ℝ (Fin d)), iterAlpha H X y hlam t⟫_ℝ + iterG H X y hlam t x

theorem iterPred_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) (t : ℕ) (x : ↥𝒳) :
    iterPred H X y hlam t x =
      ⟪(x : EuclideanSpace ℝ (Fin d)), iterAlpha H X y hlam t⟫_ℝ + iterG H X y hlam t x :=
  rfl

/-- Iteration `T = 1` recovers the two-step procedure (`rem_twostep`). -/
theorem iterAlpha_one (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    iterAlpha H X y hlam 1 = twoStepAlpha X y := by
  have hz : (y - fun i : Fin n ↦ (0 : H) (X i)) = y := by ext i; simp
  rw [iterAlpha, iterPair, akrrProfileAlpha_def, twoStepAlpha_def]
  dsimp only
  change WithLp.toLp 2 (multipleOlsEstimate (designMatrix X) (y - fun i ↦ (0 : H) (X i))) = _
  rw [hz]

theorem iterG_one (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    iterG H X y hlam 1 = twoStepG H X y hlam := by
  have hz : (y - fun i : Fin n ↦ (0 : H) (X i)) = y := by ext i; simp
  have hresid : y - designMatrix X *ᵥ (akrrProfileAlpha X y (0 : H)).ofLp =
      projCompMatrix X *ᵥ y := by
    ext i
    rw [akrrProfileAlpha_def, hz, WithLp.ofLp_toLp, multipleOlsEstimate_def, Matrix.mulVec_mulVec,
      projCompMatrix_def, projMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec]
    simp [Matrix.mul_assoc]
  change RKHS.krrEstimator H X
      (y - designMatrix X *ᵥ (akrrProfileAlpha X y (0 : H)).ofLp) hlam =
    twoStepG H X y hlam
  rw [hresid, twoStepG_def]

/-- At `T = 1`, `iterPred` coincides pointwise with `twoStepPred` (`rem_twostep`). -/
theorem iterPred_one (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) (x : ↥𝒳) :
    iterPred H X y hlam 1 x = twoStepPred H X y hlam x := by
  rw [iterPred_def, twoStepPred_def, iterAlpha_one, iterG_one]

/-- Fixed-point characterization (`rem_twostep`): `(akrrAlpha, akrrG)` is invariant under one
alternating OLS/KRR iteration step. -/
theorem akrrAlpha_fixedPoint (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (lam : ℝ) :
    akrrProfileAlpha X y (akrrG H X y lam) = akrrAlpha H X y lam :=
  rfl

private lemma krrObjective_residual_eq_akrrObjective (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (lam : ℝ) (α : EuclideanSpace ℝ (Fin d)) (f : H) :
    RKHS.krrObjective H X (y - designMatrix X *ᵥ α.ofLp) lam f =
      akrrObjective H X y lam α f := by
  rw [RKHS.krrObjective_def, akrrObjective_def]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, Pi.sub_apply, designMatrix_mulVec_apply]
  ring_nf

theorem akrrG_fixedPoint (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (hn : 0 < n) {X : Fin n → ↥𝒳} (hX : Function.Injective (designMatrix X).mulVec)
    (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    RKHS.krrEstimator H X
        (y - designMatrix X *ᵥ (akrrAlpha H X y lam).ofLp) hlam =
      akrrG H X y lam := by
  symm
  refine RKHS.eq_krrEstimator_of_isMinOn H X (y - designMatrix X *ᵥ (akrrAlpha H X y lam).ofLp)
    hlam fun g _ ↦ ?_
  have hmin := isMinOn_akrrObjective H hn hX y hlam (Set.mem_univ (akrrAlpha H X y lam, g))
  change akrrObjective H X y lam (akrrAlpha H X y lam) (akrrG H X y lam) ≤
    akrrObjective H X y lam (akrrAlpha H X y lam) g at hmin
  change RKHS.krrObjective H X (y - designMatrix X *ᵥ (akrrAlpha H X y lam).ofLp) lam
      (akrrG H X y lam) ≤
    RKHS.krrObjective H X (y - designMatrix X *ᵥ (akrrAlpha H X y lam).ofLp) lam g
  rwa [krrObjective_residual_eq_akrrObjective, krrObjective_residual_eq_akrrObjective]

private lemma resid_akrrProfileAlpha_eq (H : Type*) [FunLike H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) (y : Fin n → ℝ) (g : H) :
    y - designMatrix X *ᵥ (akrrProfileAlpha X y g).ofLp =
      projCompMatrix X *ᵥ y + projMatrix X *ᵥ (fun i : Fin n ↦ g (X i)) := by
  have hmul : designMatrix X *ᵥ (akrrProfileAlpha X y g).ofLp =
      projMatrix X *ᵥ (y - fun i : Fin n ↦ g (X i)) := by
    rw [akrrProfileAlpha_def, WithLp.ofLp_toLp, multipleOlsEstimate_def, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, ← projMatrix_def]
  rw [hmul, Matrix.mulVec_sub, projCompMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec]
  abel

private lemma iterG_sub_akrrG_sample_succ (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (hn : 0 < n) {X : Fin n → ↥𝒳} (hX : Function.Injective (designMatrix X).mulVec)
    (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) (t : ℕ) :
    (fun i : Fin n ↦ iterG H X y hlam (t + 1) (X i) - akrrG H X y lam (X i)) =
      (kernelMatrix H X * (kernelMatrix H X + lam • 1)⁻¹) *ᵥ
        (projMatrix X *ᵥ (fun i : Fin n ↦ iterG H X y hlam t (X i) - akrrG H X y lam (X i))) := by
  have h1 : iterG H X y hlam (t + 1) =
      RKHS.krrEstimator H X
        (projCompMatrix X *ᵥ y + projMatrix X *ᵥ (fun i ↦ iterG H X y hlam t (X i))) hlam := by
    change RKHS.krrEstimator H X
        (y - designMatrix X *ᵥ (akrrProfileAlpha X y (iterG H X y hlam t)).ofLp) hlam = _
    rw [resid_akrrProfileAlpha_eq]
  have h2 : akrrG H X y lam =
      RKHS.krrEstimator H X
        (projCompMatrix X *ᵥ y + projMatrix X *ᵥ (fun i ↦ akrrG H X y lam (X i))) hlam := by
    conv_lhs => rw [← akrrG_fixedPoint H hn hX y hlam]
    rw [← akrrAlpha_fixedPoint, resid_akrrProfileAlpha_eq]
  have hs1 := krrEstimator_apply_sample_eq_krrFitVec H X
    (projCompMatrix X *ᵥ y + projMatrix X *ᵥ (fun i ↦ iterG H X y hlam t (X i))) hlam
  have hs2 := krrEstimator_apply_sample_eq_krrFitVec H X
    (projCompMatrix X *ᵥ y + projMatrix X *ᵥ (fun i ↦ akrrG H X y lam (X i))) hlam
  rw [← h1] at hs1
  rw [← h2] at hs2
  change (fun i ↦ iterG H X y hlam (t + 1) (X i)) - (fun i ↦ akrrG H X y lam (X i)) = _
  rw [hs1, hs2, krrFitVec_def, krrFitVec_def, ← Matrix.mulVec_sub]
  congr 1
  rw [add_sub_add_left_eq_sub, ← Matrix.mulVec_sub]
  rfl

private lemma toLp_projMatrix_mulVec_norm_le {X : Fin n → ↥𝒳}
    (hX : Function.Injective (designMatrix X).mulVec) (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 (projMatrix X *ᵥ v)‖ ≤ ‖WithLp.toLp 2 v‖ := by
  let P := projMatrix X
  have hsq : ‖WithLp.toLp 2 (P *ᵥ v)‖ ^ 2 ≤ ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (P *ᵥ v)‖ := by
    have hn1 : ‖WithLp.toLp 2 (P *ᵥ v)‖ ^ 2 = (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [dotProduct, sq]
    have hidem : (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ v) := by
      calc (P *ᵥ v) ⬝ᵥ (P *ᵥ v)
          = v ⬝ᵥ (Pᵀ *ᵥ (P *ᵥ v)) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
        _ = v ⬝ᵥ ((P * P) *ᵥ v) := by rw [(projMatrix_isSymm X).eq, Matrix.mulVec_mulVec]
        _ = v ⬝ᵥ (P *ᵥ v) := by rw [projMatrix_mul_self hX]
    have hin : v ⬝ᵥ (P *ᵥ v) = ⟪WithLp.toLp 2 v, WithLp.toLp 2 (P *ᵥ v)⟫_ℝ := by
      simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct, mul_comm]
    rw [hn1, hidem, hin]
    exact real_inner_le_norm _ _
  rcases eq_or_lt_of_le (norm_nonneg (WithLp.toLp 2 (P *ᵥ v))) with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · nlinarith

private lemma exists_krrFitMatrix_contraction (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (X : Fin n → ↥𝒳) {lam : ℝ} (hlam : 0 < lam) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ w : Fin n → ℝ,
      ‖WithLp.toLp 2 ((kernelMatrix H X * (kernelMatrix H X + lam • 1)⁻¹) *ᵥ w)‖ ≤
        r * ‖WithLp.toLp 2 w‖ := by
  let K := kernelMatrix H X
  let KL : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    K.toEuclideanLin.toContinuousLinearMap
  let M : ℝ := ‖KL‖ + 1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  let c : ℝ := 1 + (lam / M) ^ 2
  have hc_gt : 1 < c := by
    dsimp only [c]
    have hq : 0 < (lam / M) ^ 2 := sq_pos_of_pos (div_pos hlam hM_pos)
    linarith
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt
  let r : ℝ := (Real.sqrt c)⁻¹
  have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
  have hr_lt : r < 1 := inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt zero_le_one]; linarith)
  refine ⟨r, hr_nn, hr_lt, fun w ↦ ?_⟩
  let _ : Invertible (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    (isUnit_kernelMatrix_add_smul H X hlam).invertible
  let z : Fin n → ℝ := (K + lam • 1)⁻¹ *ᵥ w
  have hBw : (K * (K + lam • 1)⁻¹) *ᵥ w = K *ᵥ z := by rw [← Matrix.mulVec_mulVec]
  have hw_eq : WithLp.toLp 2 w = WithLp.toLp 2 (K *ᵥ z) + lam • WithLp.toLp 2 z := by
    have h1 : (K + lam • 1) *ᵥ z = w := by
      dsimp only [z]
      rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
    rw [← h1, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  have hKz_le : ‖WithLp.toLp 2 (K *ᵥ z)‖ ≤ M * ‖WithLp.toLp 2 z‖ := by
    have hap : KL (WithLp.toLp 2 z) = WithLp.toLp 2 (K *ᵥ z) :=
      Matrix.toLpLin_apply 2 2 K (WithLp.toLp 2 z)
    calc ‖WithLp.toLp 2 (K *ᵥ z)‖ = ‖KL (WithLp.toLp 2 z)‖ := by rw [← hap]
      _ ≤ ‖KL‖ * ‖WithLp.toLp 2 z‖ := KL.le_opNorm _
      _ ≤ M * ‖WithLp.toLp 2 z‖ :=
          mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (norm_nonneg _)
  have hdiv_sq : (‖WithLp.toLp 2 (K *ᵥ z)‖ / M) ^ 2 ≤ ‖WithLp.toLp 2 z‖ ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hM_pos.le)
      ((div_le_iff₀ hM_pos).mpr (by linarith [hKz_le])) 2
  have hpsd : 0 ≤ ⟪WithLp.toLp 2 (K *ᵥ z), WithLp.toLp 2 z⟫_ℝ := by
    have h0 := (kernelMatrix_posSemidef H X).dotProduct_mulVec_nonneg z
    rw [star_trivial] at h0
    have hin : ⟪WithLp.toLp 2 (K *ᵥ z), WithLp.toLp 2 z⟫_ℝ = z ⬝ᵥ (K *ᵥ z) := by
      simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct]
    rwa [hin]
  have hw_sq : c * ‖WithLp.toLp 2 (K *ᵥ z)‖ ^ 2 ≤ ‖WithLp.toLp 2 w‖ ^ 2 := by
    rw [hw_eq, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hlam, mul_pow]
    have hlam_z : (lam / M) ^ 2 * ‖WithLp.toLp 2 (K *ᵥ z)‖ ^ 2 ≤
        lam ^ 2 * ‖WithLp.toLp 2 z‖ ^ 2 := by
      calc (lam / M) ^ 2 * ‖WithLp.toLp 2 (K *ᵥ z)‖ ^ 2
          = lam ^ 2 * (‖WithLp.toLp 2 (K *ᵥ z)‖ / M) ^ 2 := by ring
        _ ≤ lam ^ 2 * ‖WithLp.toLp 2 z‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hdiv_sq (sq_nonneg lam)
    dsimp only [c]
    nlinarith [mul_nonneg hlam.le hpsd]
  have hsq_le : ‖WithLp.toLp 2 (K *ᵥ z)‖ ^ 2 ≤ (r * ‖WithLp.toLp 2 w‖) ^ 2 := by
    dsimp only [r]
    rw [mul_pow, inv_pow, Real.sq_sqrt hc_pos.le, inv_mul_eq_div, le_div_iff₀ hc_pos, mul_comm]
    exact hw_sq
  rw [hBw]
  exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hr_nn (norm_nonneg _))
    (by simpa only [sq] using hsq_le)

private lemma tendsto_iterG_sample_atTop (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (hn : 0 < n) {X : Fin n → ↥𝒳} (hX : Function.Injective (designMatrix X).mulVec)
    (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun t i ↦ iterG H X y hlam t (X i)) atTop
      (𝓝 (fun i : Fin n ↦ akrrG H X y lam (X i))) := by
  let δ : ℕ → Fin n → ℝ := fun t i ↦ iterG H X y hlam t (X i) - akrrG H X y lam (X i)
  obtain ⟨r, hr_nn, hr_lt, hcontr⟩ := exists_krrFitMatrix_contraction H X hlam
  have hstep : ∀ t : ℕ, ‖WithLp.toLp 2 (δ (t + 1))‖ ≤ r * ‖WithLp.toLp 2 (δ t)‖ := fun t ↦ by
    have hrec : δ (t + 1) =
        (kernelMatrix H X * (kernelMatrix H X + lam • 1)⁻¹) *ᵥ (projMatrix X *ᵥ δ t) :=
      iterG_sub_akrrG_sample_succ H hn hX y hlam t
    rw [hrec]
    exact (hcontr _).trans (mul_le_mul_of_nonneg_left (toLp_projMatrix_mulVec_norm_le hX (δ t))
      hr_nn)
  have hpow : ∀ t : ℕ, ‖WithLp.toLp 2 (δ t)‖ ≤ r ^ t * ‖WithLp.toLp 2 (δ 0)‖ := fun t ↦ by
    induction t with
    | zero => simp
    | succ k ih =>
        calc ‖WithLp.toLp 2 (δ (k + 1))‖
            ≤ r * ‖WithLp.toLp 2 (δ k)‖ := hstep k
          _ ≤ r * (r ^ k * ‖WithLp.toLp 2 (δ 0)‖) := mul_le_mul_of_nonneg_left ih hr_nn
          _ = r ^ (k + 1) * ‖WithLp.toLp 2 (δ 0)‖ := by rw [pow_succ']; ring
  have hnorm0 : Tendsto (fun t ↦ ‖WithLp.toLp 2 (δ t)‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).mul_const ‖WithLp.toLp 2 (δ 0)‖)
      (fun t ↦ norm_nonneg _) hpow
  have htoLp0 : Tendsto (fun t ↦ WithLp.toLp 2 (δ t)) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [sub_zero] using hnorm0)
  have hδ0 : Tendsto δ atTop (𝓝 0) :=
    ((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).tendsto 0).comp htoLp0
  rw [tendsto_pi_nhds] at hδ0 ⊢
  intro i
  simpa only [δ, Pi.zero_apply, sub_add_cancel, zero_add] using
    (hδ0 i).add_const (akrrG H X y lam (X i))

/-- **Remark 1 (`rem_twostep`, line 345) — Fixed-point convergence of $\wh\alpha_t$**: starting
from `(0, 0)`, the linear iterates `iterAlpha H X y hlam t` converge as `t → ∞` to the joint AKRR
linear estimator `akrrAlpha H X y lam`. -/
theorem tendsto_iterAlpha_atTop (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (hn : 0 < n) {X : Fin n → ↥𝒳} (hX : Function.Injective (designMatrix X).mulVec)
    (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (iterAlpha H X y hlam) atTop (𝓝 (akrrAlpha H X y lam)) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  let Φ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) :=
    fun u ↦ WithLp.toLp 2 (multipleOlsEstimate (designMatrix X) (y - u))
  have hcont : Continuous Φ := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp ?_
    have hsub : Continuous (fun u : Fin n → ℝ ↦ y - u) := continuous_const.sub continuous_id
    have h1 : Continuous (fun u : Fin n → ℝ ↦ (designMatrix X)ᵀ *ᵥ (y - u)) :=
      continuous_const.matrix_mulVec hsub
    simpa only [multipleOlsEstimate_def] using continuous_const.matrix_mulVec h1
  have heq : (fun t : ℕ ↦ iterAlpha H X y hlam (t + 1)) =
      fun t ↦ Φ (fun i ↦ iterG H X y hlam t (X i)) := funext fun t ↦ rfl
  have hfp : Φ (fun i ↦ akrrG H X y lam (X i)) = akrrAlpha H X y lam := rfl
  rw [heq, ← hfp]
  exact (hcont.tendsto _).comp (tendsto_iterG_sample_atTop H hn hX y hlam)

/-- **Remark 1 (`rem_twostep`, line 345) — Fixed-point convergence of $\wh g_t$ in $H$**: starting
from `(0, 0)`, the RKHS iterates `iterG H X y hlam t` converge in Hilbert norm on `H` as `t → ∞` to
the joint AKRR component `akrrG H X y lam`. -/
theorem tendsto_iterG_atTop (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (hn : 0 < n) {X : Fin n → ↥𝒳} (hX : Function.Injective (designMatrix X).mulVec)
    (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (iterG H X y hlam) atTop (𝓝 (akrrG H X y lam)) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  let Ψ : EuclideanSpace ℝ (Fin d) → H := fun α ↦
    (RKHS.empiricalResolvent H X hlam).symm
      (RKHS.empiricalRHS H X (y - designMatrix X *ᵥ α.ofLp))
  have hcont : Continuous Ψ := by
    refine (RKHS.empiricalResolvent H X hlam).symm.continuous.comp ?_
    have hres : Continuous (fun α : EuclideanSpace ℝ (Fin d) ↦
        y - designMatrix X *ᵥ α.ofLp) :=
      continuous_const.sub
        (continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)))
    have hrhs : Continuous (RKHS.empiricalRHS H X : (Fin n → ℝ) → H) := by
      have hfn : (RKHS.empiricalRHS H X : (Fin n → ℝ) → H) =
          fun z ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, RKHS.kerFun H (X i) (z i) :=
        funext fun z ↦ RKHS.empiricalRHS_def H X z
      rw [hfn]
      exact continuous_const.smul
        (continuous_finsetSum _ fun i _ ↦
          (RKHS.kerFun H (X i)).continuous.comp (continuous_apply i))
    exact hrhs.comp hres
  have heq : (fun t : ℕ ↦ iterG H X y hlam (t + 1)) =
      fun t ↦ Ψ (iterAlpha H X y hlam (t + 1)) := funext fun t ↦ by
    change RKHS.krrEstimator H X
        (y - designMatrix X *ᵥ (iterAlpha H X y hlam (t + 1)).ofLp) hlam = _
    exact RKHS.krrEstimator_eq_empiricalResolvent_symm H X _ hlam
  have hfp : Ψ (akrrAlpha H X y lam) = akrrG H X y lam := by
    dsimp only [Ψ]
    rw [← RKHS.krrEstimator_eq_empiricalResolvent_symm H X _ hlam]
    exact akrrG_fixedPoint H hn hX y hlam
  have ht_alpha : Tendsto (fun t ↦ iterAlpha H X y hlam (t + 1)) atTop
      (𝓝 (akrrAlpha H X y lam)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr (tendsto_iterAlpha_atTop H hn hX y hlam)
  rw [heq, ← hfp]
  exact (hcont.tendsto _).comp ht_alpha

/-- **Remark 1 (`rem_twostep`, line 345) — Pointwise fixed-point convergence of $\wh f_t$**: for
every evaluation point `x : ↥𝒳`, `iterPred H X y hlam t x` converges as `t → ∞` to the joint AKRR
predictor `akrrPred H X y lam x`. -/
theorem tendsto_iterPred_atTop (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (hn : 0 < n) {X : Fin n → ↥𝒳} (hX : Function.Injective (designMatrix X).mulVec)
    (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) (x : ↥𝒳) :
    Tendsto (fun t ↦ iterPred H X y hlam t x) atTop (𝓝 (akrrPred H X y lam x)) := by
  have ht1 : Tendsto (fun t ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), iterAlpha H X y hlam t⟫_ℝ)
      atTop (𝓝 ⟪(x : EuclideanSpace ℝ (Fin d)), akrrAlpha H X y lam⟫_ℝ) :=
    ((continuous_const.inner continuous_id).tendsto _).comp
      (tendsto_iterAlpha_atTop H hn hX y hlam)
  have ht2 : Tendsto (fun t ↦ iterG H X y hlam t x) atTop (𝓝 (akrrG H X y lam x)) := by
    simpa only [Function.comp_def, RKHS.eval_apply] using
      ((RKHS.eval H x).continuous.tendsto (akrrG H X y lam)).comp
        (tendsto_iterG_atTop H hn hX y hlam)
  simpa only [iterPred_def, akrrPred_def] using ht1.add ht2

end TwoStepAndIterative

end Papers.arxiv_2605_11806
