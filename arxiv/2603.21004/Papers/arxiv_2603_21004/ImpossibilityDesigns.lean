module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo J. Moreira, Geert Ridder, Mahrad
   Sharifvaghefi, "Power Bounds and Efficiency Loss for Asymptotically Optimal Tests in IV
   Regression", arXiv:2603.21004 (v1), https://arxiv.org/abs/2603.21004. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuadraticForm.IndefiniteQuadratic
public import Papers.arxiv_2603_21004.StrongInstrumentAsymptotics

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Impossibility Designs, Spectral Characterization, and Bounded LM Drift

This module formalizes the impossibility-design theory from Section 4
of Moreira, Ridder, and Sharifvaghefi (`arXiv:2603.21004v1`) under standard Lean axioms:

1. **Assumption ID and spectral convex-hull characterization**:
   `IsImpossibilityDesign` ($\mu' \Sigma_{11}^{-1} \Sigma_{21} \Sigma_{11}^{-1} \mu = 0$) and
   `exists_impossibilityDesign_iff_zero_mem_convexHull_spectrum` showing a nonzero impossibility
   design exists if and only if $0$ lies in the convex hull of the spectrum of the symmetric
   part $H = \frac{1}{2}(A + A')$ of $A = \Sigma_{11}^{-1}\Sigma_{21}\Sigma_{11}^{-1}$.
2. **Corollary 1 and finite LM drift bound (`\label{cor:LM_ID}`, `\eqref{eq:LM_bound}`)**:
   `lmDriftID`, `lmDrift_eq_lmDriftID_of_isImpossibilityDesign`,
   `tendstoInDistribution_lm1Stat_sivFA_id`, `lmDriftBound` ($\overline{m}$),
   `abs_lmDriftID_le_lmDriftBound`, `tendsto_abs_lmDriftID`, `lmDriftBound_smul`, and
   `tendsto_lmDriftBound_smul_nhds_zero`.
3. **Anti-diagonal impossibility design witness (`\label{fig:power_comparison}`, line 858)**:
   `antiDiagMat2`, `antiDiagCov4`, `antiDiagMu2`, `posDef_antiDiagCov4`,
   `isImpossibilityDesign_antiDiagCov4`, and joint non-vacuity for Corollary 1 and
   `\eqref{eq:LM_bound}`.

## Source correspondence

Corresponds to `Low_Power_arxiv.tex` Section 4
(`\label{sec:LMbounds}`, lines 717–863): Assumption ID, Proposition 3, Corollary 1,
`\eqref{eq:LM_bound}`, and the anti-diagonal covariance witness from Figure 1.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped Kronecker Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2603_21004

section ImpossibilityDesigns

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Assumption ID (Impossibility Design)** from Section 4:
$\mu' \Sigma_{11}^{-1} \Sigma_{21} \Sigma_{11}^{-1} \mu = 0$. -/
def IsImpossibilityDesign (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (μ : EuclideanSpace ℝ ι) : Prop :=
  ⟪μ, ((sigma11 S β₀)⁻¹ * sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ⟫ = 0

lemma isImpossibilityDesign_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (μ : EuclideanSpace ℝ ι) :
    IsImpossibilityDesign S β₀ μ =
      (⟪μ, ((sigma11 S β₀)⁻¹ * sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ⟫ = 0) := by
  unfold IsImpossibilityDesign; rfl

@[simp, grind =]
lemma isImpossibilityDesign_iff (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (μ : EuclideanSpace ℝ ι) :
    IsImpossibilityDesign S β₀ μ ↔
      ⟪μ, ((sigma11 S β₀)⁻¹ * sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ⟫ = 0 := by
  rfl

theorem isImpossibilityDesign_zero (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) :
    IsImpossibilityDesign S β₀ 0 := by simp

theorem isImpossibilityDesign_smul {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} {β₀ : ℝ}
    {μ : EuclideanSpace ℝ ι} (hID : IsImpossibilityDesign S β₀ μ) (η : ℝ) :
    IsImpossibilityDesign S β₀ (η • μ) := by
  rw [isImpossibilityDesign_iff, map_smul, inner_smul_left, inner_smul_right,
    (isImpossibilityDesign_iff S β₀ μ).mp hID, mul_zero, mul_zero]

theorem isImpossibilityDesign_neg {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} {β₀ : ℝ}
    {μ : EuclideanSpace ℝ ι} (hID : IsImpossibilityDesign S β₀ μ) :
    IsImpossibilityDesign S β₀ (-μ) := by
  simpa using isImpossibilityDesign_smul hID (-1)

theorem isImpossibilityDesign_iff_dotProduct (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (μ : EuclideanSpace ℝ ι) :
    IsImpossibilityDesign S β₀ μ ↔
      μ.ofLp ⬝ᵥ (((sigma11 S β₀)⁻¹ * sigma21 S β₀ * (sigma11 S β₀)⁻¹) *ᵥ μ.ofLp) = 0 := by
  rw [isImpossibilityDesign_iff, inner_toEuclideanLin_eq_dotProduct]

/-- **Proposition 3**:
There exists $\mu \neq 0$ satisfying $\mu' \Sigma_{11}^{-1} \Sigma_{21} \Sigma_{11}^{-1} \mu = 0$
if and only if $0$ lies in the convex hull of the spectrum of the symmetric part
$H = \frac{1}{2}(A + A')$ of $A = \Sigma_{11}^{-1}\Sigma_{21}\Sigma_{11}^{-1}$. -/
theorem exists_impossibilityDesign_iff_zero_mem_convexHull_spectrum
    (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) :
    (∃ μ : EuclideanSpace ℝ ι, μ ≠ 0 ∧ IsImpossibilityDesign S β₀ μ) ↔
      (0 : ℝ) ∈ convexHull ℝ (Set.range
        (Matrix.symmPart_isHermitian
          ((sigma11 S β₀)⁻¹ * sigma21 S β₀ * (sigma11 S β₀)⁻¹)).eigenvalues) := by
  let A := (sigma11 S β₀)⁻¹ * sigma21 S β₀ * (sigma11 S β₀)⁻¹
  rw [← Matrix.exists_ne_zero_dotProduct_mulVec_eq_zero_iff_zero_mem_convexHull_spectrum A]
  constructor
  · rintro ⟨μ, hμ_ne, hμ_id⟩
    exact ⟨μ.ofLp, fun h0 ↦ hμ_ne (WithLp.ofLp_injective 2 h0),
      (isImpossibilityDesign_iff_dotProduct S β₀ μ).mp hμ_id⟩
  · rintro ⟨v, hv_ne, hv_eq⟩
    exact ⟨WithLp.toLp 2 v, fun h0 ↦ hv_ne (congrArg WithLp.ofLp h0),
      (isImpossibilityDesign_iff_dotProduct S β₀ (WithLp.toLp 2 v)).mpr hv_eq⟩

theorem eq_zero_of_isImpossibilityDesign_of_zero_notMem_convexHull_spectrum
    (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (h0 : (0 : ℝ) ∉ convexHull ℝ (Set.range
      (Matrix.symmPart_isHermitian
        ((sigma11 S β₀)⁻¹ * sigma21 S β₀ * (sigma11 S β₀)⁻¹)).eigenvalues))
    {μ : EuclideanSpace ℝ ι} (hID : IsImpossibilityDesign S β₀ μ) : μ = 0 := by
  by_contra hne
  exact h0 ((exists_impossibilityDesign_iff_zero_mem_convexHull_spectrum S β₀).mp ⟨μ, hne, hID⟩)

/-- Simplified LM drift $c_{\mathrm{ID}}(\Delta, \mu)$ under Assumption ID from Corollary 1. -/
def lmDriftID (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ Δ : ℝ)
    (μ : EuclideanSpace ℝ ι) : ℝ :=
  (Δ * ⟪μ, (sigma11 S β₀)⁻¹.toEuclideanLin μ⟫) /
    Real.sqrt (⟪μ, (sigma11 S β₀)⁻¹.toEuclideanLin μ⟫ +
      Δ ^ 2 * ⟪μ, ((sigma11 S β₀)⁻¹ * sigma12 S β₀ * (sigma11 S β₀)⁻¹ *
        sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ⟫)

lemma lmDriftID_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ Δ : ℝ)
    (μ : EuclideanSpace ℝ ι) :
    lmDriftID S β₀ Δ μ =
      (Δ * ⟪μ, (sigma11 S β₀)⁻¹.toEuclideanLin μ⟫) /
        Real.sqrt (⟪μ, (sigma11 S β₀)⁻¹.toEuclideanLin μ⟫ +
          Δ ^ 2 * ⟪μ, ((sigma11 S β₀)⁻¹ * sigma12 S β₀ * (sigma11 S β₀)⁻¹ *
            sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ⟫) := by
  unfold lmDriftID; rfl

/-- Finite asymptotic bound $\overline{m}$ on $|c(\Delta, \mu)|$ under Assumption ID
from `\eqref{eq:LM_bound}`. -/
def lmDriftBound (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (μ : EuclideanSpace ℝ ι) : ℝ :=
  ⟪μ, (sigma11 S β₀)⁻¹.toEuclideanLin μ⟫ /
    Real.sqrt ⟪μ, ((sigma11 S β₀)⁻¹ * sigma12 S β₀ * (sigma11 S β₀)⁻¹ *
      sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ⟫

lemma lmDriftBound_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (μ : EuclideanSpace ℝ ι) :
    lmDriftBound S β₀ μ =
      ⟪μ, (sigma11 S β₀)⁻¹.toEuclideanLin μ⟫ /
        Real.sqrt ⟪μ, ((sigma11 S β₀)⁻¹ * sigma12 S β₀ * (sigma11 S β₀)⁻¹ *
          sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ⟫ := by
  unfold lmDriftBound; rfl

private lemma one_sub_smul_mul_inv_mul_one_sub (Δ : ℝ) (A B C : Matrix ι ι ℝ) :
    (1 - Δ • A) * B * (1 - Δ • C) =
      B - Δ • (A * B) - Δ • (B * C) + (Δ ^ 2) • (A * B * C) := by
  rw [sub_mul, one_mul, Matrix.smul_mul, mul_sub, mul_one, sub_mul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← sq]; abel

/-- Under Assumption ID and positive-definite `S`, `lmDrift S β₀ Δ μ = lmDriftID S β₀ Δ μ`. -/
theorem lmDrift_eq_lmDriftID_of_isImpossibilityDesign
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ Δ : ℝ)
    {μ : EuclideanSpace ℝ ι} (hID : IsImpossibilityDesign S β₀ μ) :
    lmDrift S β₀ Δ μ = lmDriftID S β₀ Δ μ := by
  rw [lmDrift_def, lmDriftID_def]
  have h11_invT : ((sigma11 S β₀)⁻¹)ᵀ = (sigma11 S β₀)⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (posDef_sigma11 hS β₀).inv.isHermitian.eq
  have h12T : (sigma12 S β₀)ᵀ = sigma21 S β₀ := (sigma21_eq_transpose hS β₀).symm
  have hcross : ⟪μ, ((sigma11 S β₀)⁻¹ * sigma12 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ⟫ = 0 := by
    have hdot : ∀ (M : Matrix ι ι ℝ) (v w : ι → ℝ), (M *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Mᵀ *ᵥ w) := fun M v w ↦ by
      rw [← Matrix.vecMul_transpose M v, ← Matrix.dotProduct_mulVec]
    have htr : ((sigma11 S β₀)⁻¹ * sigma12 S β₀ * (sigma11 S β₀)⁻¹)ᵀ =
        (sigma11 S β₀)⁻¹ * sigma21 S β₀ * (sigma11 S β₀)⁻¹ := by
      simp only [Matrix.transpose_mul, h11_invT, h12T, Matrix.mul_assoc]
    rw [inner_toEuclideanLin_eq_dotProduct, dotProduct_comm, hdot, htr,
      ← inner_toEuclideanLin_eq_dotProduct]
    exact (isImpossibilityDesign_iff S β₀ μ).mp hID
  have hlin_add : ∀ A B : Matrix ι ι ℝ,
      ⟪μ, (A + B).toEuclideanLin μ⟫ = ⟪μ, A.toEuclideanLin μ⟫ + ⟪μ, B.toEuclideanLin μ⟫ :=
    fun A B ↦ by
      rw [← inner_add_right]; congr 1
      ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hlin_sub : ∀ A B : Matrix ι ι ℝ,
      ⟪μ, (A - B).toEuclideanLin μ⟫ = ⟪μ, A.toEuclideanLin μ⟫ - ⟪μ, B.toEuclideanLin μ⟫ :=
    fun A B ↦ by
      rw [← inner_sub_right]; congr 1
      ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hlin_smul : ∀ (c : ℝ) (A : Matrix ι ι ℝ),
      ⟪μ, (c • A).toEuclideanLin μ⟫ = c * ⟪μ, A.toEuclideanLin μ⟫ :=
    fun c A ↦ by
      rw [← inner_smul_right]; congr 1
      ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hden_eq :
      ⟪μ, ((1 - Δ • ((sigma11 S β₀)⁻¹ * sigma12 S β₀)) * (sigma11 S β₀)⁻¹ *
        (1 - Δ • (sigma21 S β₀ * (sigma11 S β₀)⁻¹))).toEuclideanLin μ⟫ =
      ⟪μ, (sigma11 S β₀)⁻¹.toEuclideanLin μ⟫ +
        Δ ^ 2 * ⟪μ, ((sigma11 S β₀)⁻¹ * sigma12 S β₀ * (sigma11 S β₀)⁻¹ *
          sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ⟫ := by
    rw [one_sub_smul_mul_inv_mul_one_sub, hlin_add, hlin_sub, hlin_sub,
      hlin_smul, hlin_smul, hlin_smul]
    simp only [← Matrix.mul_assoc]
    rw [hcross, (isImpossibilityDesign_iff S β₀ μ).mp hID]; ring
  rw [(isImpossibilityDesign_iff S β₀ μ).mp hID, hden_eq]; ring

/-- **Corollary 1**:
Under Assumptions SIV FA, NA, and ID (`IsImpossibilityDesign S β₀ (μₙ n)`),
$$LM_1 - c_{\mathrm{ID}}(\Delta, \mu_n) \to_d \mathcal{N}(0, \sigma^2_{\mathrm{FA}}).$$ -/
theorem tendstoInDistribution_lm1Stat_sivFA_id
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    {D : Matrix ι ι ℝ} (hD : D.PosDef) (Δ : ℝ) (π : EuclideanSpace ℝ ι)
    (hγ : sivFAGamma S β₀ D Δ π ≠ 0)
    {ZtZ : ℕ → Matrix ι ι ℝ} (hZtZ_psd : ∀ n, (ZtZ n).PosSemidef)
    (hZtZ : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ZtZ n) atTop (𝓝 D))
    (hID : ∀ n, IsImpossibilityDesign S β₀ ((CFC.sqrt (ZtZ n)).toEuclideanLin π))
    {vecR : ℕ → Ω → EuclideanSpace ℝ (Fin 2 × ι)}
    (hvecR_meas : ∀ n, AEMeasurable (vecR n) P)
    {Z_S Z_T : Ω' → EuclideanSpace ℝ ι}
    (hZ : HasLaw (fun ω' ↦ WithLp.toLp 2 (Sum.elim (Z_S ω').ofLp (Z_T ω').ofLp))
      (multivariateGaussian 0 (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) P')
    (hU : TendstoInDistribution
      (fun n ω ↦ (centeredPivotalStat S β₀ Δ ((CFC.sqrt (ZtZ n)).toEuclideanLin π) (vecR n ω),
        centeredSufficientStat S β₀ Δ ((CFC.sqrt (ZtZ n)).toEuclideanLin π) (vecR n ω)))
      atTop (fun ω' ↦ (Z_S ω', Z_T ω')) (fun _ ↦ P) P') :
    TendstoInDistribution
      (fun n ω ↦ lm1Stat S β₀ (vecR n ω) -
        lmDriftID S β₀ Δ ((CFC.sqrt (ZtZ n)).toEuclideanLin π))
      atTop id (fun _ ↦ P) (gaussianReal 0 (Real.toNNReal (sivFAAsympVar S β₀ D Δ π))) := by
  have hmain := tendstoInDistribution_lm1Stat_sub_drift_sivFA hS β₀ hD Δ π hγ
    hZtZ_psd hZtZ hvecR_meas hZ hU
  have heq : (fun n ω ↦ lm1Stat S β₀ (vecR n ω) -
        lmDrift S β₀ Δ ((CFC.sqrt (ZtZ n)).toEuclideanLin π)) =
      fun n ω ↦ lm1Stat S β₀ (vecR n ω) -
        lmDriftID S β₀ Δ ((CFC.sqrt (ZtZ n)).toEuclideanLin π) := by
    ext n ω; rw [lmDrift_eq_lmDriftID_of_isImpossibilityDesign hS β₀ Δ (hID n)]
  rwa [heq] at hmain

/-- Under Assumption ID, $|c_{\mathrm{ID}}(\Delta, \mu)| \le \overline{m}$ for every $\Delta$. -/
theorem abs_lmDriftID_le_lmDriftBound
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ Δ : ℝ)
    {μ : EuclideanSpace ℝ ι}
    (hB : 0 < ⟪μ, ((sigma11 S β₀)⁻¹ * sigma12 S β₀ * (sigma11 S β₀)⁻¹ *
      sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ⟫) :
    |lmDriftID S β₀ Δ μ| ≤ lmDriftBound S β₀ μ := by
  rw [lmDriftID_def, lmDriftBound_def]
  set A := ⟪μ, (sigma11 S β₀)⁻¹.toEuclideanLin μ⟫
  set B := ⟪μ, ((sigma11 S β₀)⁻¹ * sigma12 S β₀ * (sigma11 S β₀)⁻¹ *
    sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ⟫
  have hA : 0 ≤ A := by
    dsimp [A]; rw [← ProbabilityTheory.mahalanobisForm_def]
    exact ProbabilityTheory.mahalanobisForm_nonneg (posDef_sigma11 hS β₀) μ
  by_cases hΔ : Δ = 0
  · subst hΔ; simp only [zero_mul, zero_div, abs_zero]; exact div_nonneg hA (Real.sqrt_nonneg _)
  · have hΔ_pos : 0 < |Δ| := abs_pos.mpr hΔ
    have hden_pos : 0 < Real.sqrt (A + Δ ^ 2 * B) :=
      Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos hA (mul_pos (sq_pos_of_ne_zero hΔ) hB))
    rw [abs_div, abs_mul, abs_of_nonneg hA, abs_of_pos hden_pos]
    have hsqrt_le : |Δ| * Real.sqrt B ≤ Real.sqrt (A + Δ ^ 2 * B) := by
      rw [← Real.sqrt_sq (abs_nonneg Δ), sq_abs, ← Real.sqrt_mul (sq_nonneg Δ)]
      exact Real.sqrt_le_sqrt (by linarith)
    calc |Δ| * A / Real.sqrt (A + Δ ^ 2 * B) ≤ |Δ| * A / (|Δ| * Real.sqrt B) :=
        div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg Δ) hA)
          (mul_pos hΔ_pos (Real.sqrt_pos.mpr hB)) hsqrt_le
      _ = A / Real.sqrt B := mul_div_mul_left A (Real.sqrt B) hΔ_pos.ne'

/-- Under Assumption ID, $|c_{\mathrm{ID}}(\Delta, \mu)| \to \overline{m}$ as
$|\Delta| \to \infty$. -/
theorem tendsto_abs_lmDriftID {α : Type*} {l : Filter α}
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    {μ : EuclideanSpace ℝ ι}
    (hB : 0 < ⟪μ, ((sigma11 S β₀)⁻¹ * sigma12 S β₀ * (sigma11 S β₀)⁻¹ *
      sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ⟫)
    {Δ : α → ℝ} (hΔ : Tendsto (fun x ↦ |Δ x|) l atTop) :
    Tendsto (fun x ↦ |lmDriftID S β₀ (Δ x) μ|) l (𝓝 (lmDriftBound S β₀ μ)) := by
  set A := ⟪μ, (sigma11 S β₀)⁻¹.toEuclideanLin μ⟫
  set B := ⟪μ, ((sigma11 S β₀)⁻¹ * sigma12 S β₀ * (sigma11 S β₀)⁻¹ *
    sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ⟫
  have hA : 0 ≤ A := by
    dsimp [A]; rw [← ProbabilityTheory.mahalanobisForm_def]
    exact ProbabilityTheory.mahalanobisForm_nonneg (posDef_sigma11 hS β₀) μ
  have hsq_atTop : Tendsto (fun x ↦ Δ x ^ 2) l atTop := by
    simpa only [← sq, sq_abs] using Tendsto.atTop_mul_atTop₀ hΔ hΔ
  have hinside : Tendsto (fun x ↦ A / Δ x ^ 2 + B) l (𝓝 B) := by
    simpa using (tendsto_const_nhds.div_atTop hsq_atTop).add tendsto_const_nhds
  have hlim : Tendsto (fun x ↦ A / Real.sqrt (A / Δ x ^ 2 + B)) l (𝓝 (A / Real.sqrt B)) :=
    tendsto_const_nhds.div hinside.sqrt (Real.sqrt_pos.mpr hB).ne'
  rw [lmDriftBound_def]; refine hlim.congr' ?_
  filter_upwards [hΔ.eventually_gt_atTop 0] with x hx
  have hx0 : Δ x ≠ 0 := abs_pos.mp hx
  rw [lmDriftID_def]
  have hden_pos : 0 < Real.sqrt (A + Δ x ^ 2 * B) :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos hA (mul_pos (sq_pos_of_ne_zero hx0) hB))
  rw [abs_div, abs_mul, abs_of_nonneg hA, abs_of_pos hden_pos]
  have hsplit : Real.sqrt (A + Δ x ^ 2 * B) = |Δ x| * Real.sqrt (A / Δ x ^ 2 + B) := by
    rw [← Real.sqrt_sq (abs_nonneg (Δ x)), sq_abs, ← Real.sqrt_mul (sq_nonneg (Δ x))]
    congr 1; field_simp [hx0]
  rw [hsplit, mul_div_mul_left A _ hx.ne']

private lemma inner_inv_sigma11_nonneg
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    (μ : EuclideanSpace ℝ ι) :
    0 ≤ ⟪μ, (sigma11 S β₀)⁻¹.toEuclideanLin μ⟫ := by
  rw [← ProbabilityTheory.mahalanobisForm_def]
  exact ProbabilityTheory.mahalanobisForm_nonneg (posDef_sigma11 hS β₀) μ

/-- Scaling law $\overline{m}(\eta \cdot \mu) = |\eta| \overline{m}(\mu)$ (line 801). -/
theorem lmDriftBound_smul
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    {η : ℝ} (hη : η ≠ 0) {μ : EuclideanSpace ℝ ι}
    (hB : 0 < ⟪μ, ((sigma11 S β₀)⁻¹ * sigma12 S β₀ * (sigma11 S β₀)⁻¹ *
      sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ⟫) :
    lmDriftBound S β₀ (η • μ) = |η| * lmDriftBound S β₀ μ := by
  have hA : 0 ≤ ⟪μ, (sigma11 S β₀)⁻¹.toEuclideanLin μ⟫ :=
    inner_inv_sigma11_nonneg hS β₀ μ
  rw [lmDriftBound_def, lmDriftBound_def]
  set A := ⟪μ, (sigma11 S β₀)⁻¹.toEuclideanLin μ⟫
  set B := ⟪μ, ((sigma11 S β₀)⁻¹ * sigma12 S β₀ * (sigma11 S β₀)⁻¹ *
    sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ⟫
  have hnum : ⟪η • μ, (sigma11 S β₀)⁻¹.toEuclideanLin (η • μ)⟫ = η ^ 2 * A := by
    dsimp [A]; rw [map_smul, inner_smul_left, inner_smul_right]; simp only [conj_trivial]; ring
  have hden : ⟪η • μ, ((sigma11 S β₀)⁻¹ * sigma12 S β₀ * (sigma11 S β₀)⁻¹ *
      sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin (η • μ)⟫ = η ^ 2 * B := by
    dsimp [B]; rw [map_smul, inner_smul_left, inner_smul_right]; simp only [conj_trivial]; ring
  rw [hnum, hden]
  have hnonneg_lhs : 0 ≤ η ^ 2 * A / Real.sqrt (η ^ 2 * B) :=
    div_nonneg (mul_nonneg (sq_nonneg η) hA) (Real.sqrt_nonneg _)
  have hnonneg_rhs : 0 ≤ |η| * (A / Real.sqrt B) :=
    mul_nonneg (abs_nonneg η) (div_nonneg hA (Real.sqrt_nonneg _))
  refine (sq_eq_sq₀ hnonneg_lhs hnonneg_rhs).mp ?_
  simp only [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg (sq_nonneg η) hB.le),
    Real.sq_sqrt hB.le, sq_abs]
  rw [← mul_div_assoc, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hη) hB.ne') hB.ne']
  ring

/-- Under positive-definite `S` and non-degenerate denominator, the finite LM drift bound
$\overline{m}(\eta \cdot \mu) \to 0$ as $\eta \to 0$ ($\eta \neq 0$) (line 801). -/
theorem tendsto_lmDriftBound_smul_nhds_zero
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    {μ : EuclideanSpace ℝ ι}
    (hB : 0 < ⟪μ, ((sigma11 S β₀)⁻¹ * sigma12 S β₀ * (sigma11 S β₀)⁻¹ *
      sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ⟫) :
    Tendsto (fun η : ℝ ↦ lmDriftBound S β₀ (η • μ)) (𝓝[≠] 0) (𝓝 0) := by
  have h0 : Tendsto (fun η : ℝ ↦ |η| * lmDriftBound S β₀ μ) (𝓝 0) (𝓝 0) :=
    ((continuous_abs : Continuous (abs : ℝ → ℝ)).mul_const
      (lmDriftBound S β₀ μ)).tendsto' 0 0 (by simp only [abs_zero, zero_mul])
  have hlim : Tendsto (fun η : ℝ ↦ |η| * lmDriftBound S β₀ μ) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds h0
  have hne : ∀ᶠ η : ℝ in 𝓝[≠] 0, η ≠ 0 := eventually_mem_nhdsWithin
  refine hlim.congr' ?_
  filter_upwards [hne] with η hη
  exact (lmDriftBound_smul hS β₀ hη hB).symm

end ImpossibilityDesigns

section AntiDiagonalWitness

/-- $2 \times 2$ anti-diagonal identity matrix $J_2 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$
from Figure 1 (line 858). -/
def antiDiagMat2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i ≠ j then 1 else 0

lemma antiDiagMat2_def :
    antiDiagMat2 = Matrix.of fun i j ↦ if i ≠ j then (1 : ℝ) else 0 := by unfold antiDiagMat2; rfl

/-- Explicit $4 \times 4$ covariance matrix on `Fin 2 × Fin 2` with $\Sigma_{11} = I_2$,
$\Sigma_{22} = I_2$, and $\Sigma_{12} = \Sigma_{21} = \frac{1}{2} J_2$ (Figure 1, line 858). -/
def antiDiagCov4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then (if p.2 = q.2 then 1 else 0)
    else (1 / 2 : ℝ) * antiDiagMat2 p.2 q.2

lemma antiDiagCov4_def :
    antiDiagCov4 = Matrix.of fun p q ↦
      if p.1 = q.1 then (if p.2 = q.2 then 1 else 0)
      else (1 / 2 : ℝ) * antiDiagMat2 p.2 q.2 := by unfold antiDiagCov4; rfl

/-- First-stage vector $\mu = \sqrt{\lambda} e_0 \in \mathbb{R}^2$ from Figure 1 (line 858). -/
def antiDiagMu2 (lam : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then Real.sqrt lam else 0

lemma antiDiagMu2_def (lam : ℝ) :
    antiDiagMu2 lam = WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then Real.sqrt lam else 0 := by
  unfold antiDiagMu2; rfl

theorem posDef_antiDiagCov4 : antiDiagCov4.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext ⟨c1, i1⟩ ⟨c2, i2⟩
    fin_cases c1 <;> fin_cases c2 <;> fin_cases i1 <;> fin_cases i2 <;>
      simp [antiDiagCov4_def, antiDiagMat2_def]
  · have hquad : star x ⬝ᵥ (antiDiagCov4 *ᵥ x) =
        (1 / 2 : ℝ) * (x (0, 0) ^ 2 + x (0, 1) ^ 2 + x (1, 0) ^ 2 + x (1, 1) ^ 2 +
          (x (0, 0) + x (1, 1)) ^ 2 + (x (0, 1) + x (1, 0)) ^ 2) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
        antiDiagCov4_def, antiDiagMat2_def, Matrix.of_apply]
      norm_num; ring
    rw [hquad]
    have hne : x (0, 0) ≠ 0 ∨ x (0, 1) ≠ 0 ∨ x (1, 0) ≠ 0 ∨ x (1, 1) ≠ 0 := by
      by_contra hall; push Not at hall; apply hx; ext ⟨c, i⟩
      fin_cases c <;> fin_cases i <;> tauto
    rcases hne with h | h | h | h <;>
      nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x (0, 0)), sq_nonneg (x (0, 1)),
        sq_nonneg (x (1, 0)), sq_nonneg (x (1, 1)),
        sq_nonneg (x (0, 0) + x (1, 1)), sq_nonneg (x (0, 1) + x (1, 0))]

theorem antiDiagMu2_ne_zero {lam : ℝ} (hlam : 0 < lam) : antiDiagMu2 lam ≠ 0 := by
  intro h0
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  simp [antiDiagMu2_def, (Real.sqrt_pos.mpr hlam).ne'] at h

private lemma sigma11_antiDiagCov4 : sigma11 antiDiagCov4 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sigma11_def, rotatedCov_def, antiDiagCov4_def, antiDiagMat2_def, rotMatrix_def,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.toBlocks₁₁]

private lemma sigma21_antiDiagCov4 : sigma21 antiDiagCov4 0 = (1 / 2 : ℝ) • antiDiagMat2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sigma21_def, rotatedCov_def, antiDiagCov4_def, antiDiagMat2_def, rotMatrix_def,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.toBlocks₂₁]

theorem isImpossibilityDesign_antiDiagCov4 (lam : ℝ) :
    IsImpossibilityDesign antiDiagCov4 0 (antiDiagMu2 lam) := by
  rw [isImpossibilityDesign_iff, sigma11_antiDiagCov4, sigma21_antiDiagCov4,
    inv_one, Matrix.one_mul, Matrix.mul_one]
  simp [PiLp.inner_apply, antiDiagMu2_def, antiDiagMat2_def,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

theorem sivFAGamma_antiDiagCov4_ne_zero {lam : ℝ} (hlam : 0 < lam) (Δ : ℝ) :
    sivFAGamma antiDiagCov4 0 1 Δ (antiDiagMu2 lam) ≠ 0 := by
  intro h0
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  simp [sivFAGamma_def, sigma11_antiDiagCov4, sigma21_antiDiagCov4, antiDiagMu2_def,
    antiDiagMat2_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    (Real.sqrt_pos.mpr hlam).ne'] at h

theorem antiDiagCov4_driftDen_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < ⟪antiDiagMu2 lam, ((sigma11 antiDiagCov4 0)⁻¹ * sigma12 antiDiagCov4 0 *
      (sigma11 antiDiagCov4 0)⁻¹ * sigma21 antiDiagCov4 0 *
      (sigma11 antiDiagCov4 0)⁻¹).toEuclideanLin (antiDiagMu2 lam)⟫ := by
  have h12 : sigma12 antiDiagCov4 0 = (1 / 2 : ℝ) • antiDiagMat2 := by
    have h21 := sigma21_eq_transpose posDef_antiDiagCov4 0
    ext i j
    have hij := congr_fun (congr_fun h21 j) i
    fin_cases i <;> fin_cases j <;> norm_num [sigma21_antiDiagCov4, antiDiagMat2_def] at hij ⊢ <;>
      linarith
  rw [sigma11_antiDiagCov4, sigma21_antiDiagCov4, h12, inv_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_one]
  norm_num [PiLp.inner_apply, antiDiagMu2_def, antiDiagMat2_def, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
  positivity

/-- Joint non-vacuity witness for fixed-alternative strong-instrument asymptotics under
Assumption ID on the explicit anti-diagonal covariance design. -/
theorem antiDiagCov4_sivFA_id_nonvacuity (Δ : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (ZtZ : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (vecR : ℕ → Ω → EuclideanSpace ℝ (Fin 2 × Fin 2))
      (Z_S Z_T : Ω' → EuclideanSpace ℝ (Fin 2)),
      (∀ n, (ZtZ n).PosSemidef) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ZtZ n) atTop (𝓝 (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (∀ n, IsImpossibilityDesign antiDiagCov4 0
        ((CFC.sqrt (ZtZ n)).toEuclideanLin (antiDiagMu2 1))) ∧
      sivFAGamma antiDiagCov4 0 1 Δ (antiDiagMu2 1) ≠ 0 ∧
      (∀ n, AEMeasurable (vecR n) P) ∧
      HasLaw (fun ω' ↦ WithLp.toLp 2 (Sum.elim (Z_S ω').ofLp (Z_T ω').ofLp))
        (multivariateGaussian 0 (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) P' ∧
      TendstoInDistribution
        (fun n ω ↦ (centeredPivotalStat antiDiagCov4 0 Δ
            ((CFC.sqrt (ZtZ n)).toEuclideanLin (antiDiagMu2 1)) (vecR n ω),
          centeredSufficientStat antiDiagCov4 0 Δ
            ((CFC.sqrt (ZtZ n)).toEuclideanLin (antiDiagMu2 1)) (vecR n ω)))
        atTop (fun ω' ↦ (Z_S ω', Z_T ω')) (fun _ ↦ P) P' ∧
      TendstoInDistribution
        (fun n ω ↦ lm1Stat antiDiagCov4 0 (vecR n ω) -
          lmDriftID antiDiagCov4 0 Δ ((CFC.sqrt (ZtZ n)).toEuclideanLin (antiDiagMu2 1)))
        atTop id (fun _ ↦ P)
        (gaussianReal 0
          (Real.toNNReal (sivFAAsympVar antiDiagCov4 0 1 Δ (antiDiagMu2 1)))) := by
  let Ω : Type := EuclideanSpace ℝ (Fin 2 × Fin 2)
  let P : Measure Ω := multivariateGaussian (0 : Ω) antiDiagCov4
  let Ω' : Type := EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)
  let P' : Measure Ω' :=
    multivariateGaussian (0 : Ω') (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
  let ZtZ : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun n ↦ (n : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let μₙ : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun n ↦ (CFC.sqrt (ZtZ n)).toEuclideanLin (antiDiagMu2 1)
  let vecR : ℕ → Ω → EuclideanSpace ℝ (Fin 2 × Fin 2) :=
    fun n ω ↦ vecOuter (μₙ n) (aVec (0 + Δ)) + ω
  let Z_S : Ω' → EuclideanSpace ℝ (Fin 2) :=
    fun ω' ↦ WithLp.toLp 2 fun i : Fin 2 ↦ ω' (Sum.inl i)
  let Z_T : Ω' → EuclideanSpace ℝ (Fin 2) :=
    fun ω' ↦ WithLp.toLp 2 fun i : Fin 2 ↦ ω' (Sum.inr i)
  have hP : IsProbabilityMeasure P :=
    (inferInstance :
      IsProbabilityMeasure (multivariateGaussian (0 : Ω) antiDiagCov4))
  have hP' : IsProbabilityMeasure P' :=
    (inferInstance : IsProbabilityMeasure
      (multivariateGaussian (0 : Ω') (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)))
  have hZtZ_psd : ∀ n, (ZtZ n).PosSemidef :=
    fun n ↦ Matrix.PosSemidef.one.smul (Nat.cast_nonneg n)
  have hZtZ : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ZtZ n) atTop
      (𝓝 (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    refine (tendsto_const_nhds (x := (1 : Matrix (Fin 2) (Fin 2) ℝ))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [ZtZ]
    rw [smul_smul, inv_mul_cancel₀ hn0, one_smul]
  have hsqrt : ∀ n : ℕ, CFC.sqrt (ZtZ n) = Real.sqrt n • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro n
    rw [CFC.sqrt_eq_iff (ZtZ n) (Real.sqrt n • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (hZtZ_psd n).nonneg (smul_nonneg (Real.sqrt_nonneg _) Matrix.PosSemidef.one.nonneg)]
    dsimp [ZtZ]
    rw [smul_mul_smul_comm, mul_one, ← sq, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hμ_eq : ∀ n : ℕ, μₙ n = Real.sqrt n • antiDiagMu2 1 := by
    intro n
    dsimp [μₙ]
    rw [hsqrt n]
    ext i
    simp [Matrix.toEuclideanLin]
  have hID : ∀ n, IsImpossibilityDesign antiDiagCov4 0 (μₙ n) := fun n ↦ by
    rw [hμ_eq n]
    exact isImpossibilityDesign_smul (isImpossibilityDesign_antiDiagCov4 1) (Real.sqrt n)
  have hγ : sivFAGamma antiDiagCov4 0 1 Δ (antiDiagMu2 1) ≠ 0 :=
    sivFAGamma_antiDiagCov4_ne_zero one_pos Δ
  have hvecR_meas : ∀ n, AEMeasurable (vecR n) P :=
    fun _ ↦ (continuous_const.add continuous_id).measurable.aemeasurable
  have hR_law : ∀ n, HasLaw (vecR n)
      (multivariateGaussian (vecOuter (μₙ n) (aVec (0 + Δ))) antiDiagCov4) P := by
    intro n
    refine HasLaw.mk (hvecR_meas n) ?_
    have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : Ω) posDef_antiDiagCov4.posSemidef (vecOuter (μₙ n) (aVec (0 + Δ))) 1
    simp only [one_smul, add_zero, one_pow] at hmap
    exact hmap
  have hZ : HasLaw (fun ω' ↦ WithLp.toLp 2 (Sum.elim (Z_S ω').ofLp (Z_T ω').ofLp))
      (multivariateGaussian 0 (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) P' := by
    have hZ_id :
        (fun ω' : Ω' ↦ WithLp.toLp 2 (Sum.elim (Z_S ω').ofLp (Z_T ω').ofLp)) = id := by
      ext ω' (i | i) <;> rfl
    rw [hZ_id]
    exact HasLaw.id
  let proj : Ω' → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    fun ω' ↦ (Z_S ω', Z_T ω')
  have hproj_cont : Continuous proj := by
    refine Continuous.prodMk
      ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
        (continuous_pi fun i ↦
          PiLp.continuous_apply 2 (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ) (Sum.inl i)))
      ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
        (continuous_pi fun i ↦
          PiLp.continuous_apply 2 (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ) (Sum.inr i)))
  have hpair_law : ∀ n, HasLaw
      (fun ω ↦ (centeredPivotalStat antiDiagCov4 0 Δ (μₙ n) (vecR n ω),
        centeredSufficientStat antiDiagCov4 0 Δ (μₙ n) (vecR n ω)))
      (P'.map proj) P := by
    intro n
    have hjoint := hasLaw_joint_centeredPivotalStat_centeredSufficientStat
      posDef_antiDiagCov4 0 Δ (μₙ n) (hR_law n)
    have hcomp := (hasLaw_map (P := P') hproj_cont.measurable.aemeasurable).comp hjoint
    have hfun : proj ∘ (fun ω ↦ WithLp.toLp 2 (Sum.elim
        (centeredPivotalStat antiDiagCov4 0 Δ (μₙ n) (vecR n ω)).ofLp
        (centeredSufficientStat antiDiagCov4 0 Δ (μₙ n) (vecR n ω)).ofLp)) =
        fun ω ↦ (centeredPivotalStat antiDiagCov4 0 Δ (μₙ n) (vecR n ω),
          centeredSufficientStat antiDiagCov4 0 Δ (μₙ n) (vecR n ω)) := by
      ext ω <;> rfl
    rwa [hfun] at hcomp
  have hU : TendstoInDistribution
      (fun n ω ↦ (centeredPivotalStat antiDiagCov4 0 Δ (μₙ n) (vecR n ω),
        centeredSufficientStat antiDiagCov4 0 Δ (μₙ n) (vecR n ω)))
      atTop (fun ω' ↦ (Z_S ω', Z_T ω')) (fun _ ↦ P) P' :=
    tendstoInDistribution_of_identDistrib 0
      (fun j ↦ ⟨(hpair_law 0).aemeasurable, (hpair_law j).aemeasurable,
        (hpair_law 0).map_eq.trans (hpair_law j).map_eq.symm⟩)
      ⟨(hpair_law 0).aemeasurable, hproj_cont.measurable.aemeasurable, (hpair_law 0).map_eq⟩
  have hconc : TendstoInDistribution
      (fun n ω ↦ lm1Stat antiDiagCov4 0 (vecR n ω) -
        lmDriftID antiDiagCov4 0 Δ (μₙ n))
      atTop id (fun _ ↦ P)
      (gaussianReal 0
        (Real.toNNReal (sivFAAsympVar antiDiagCov4 0 1 Δ (antiDiagMu2 1)))) :=
    tendstoInDistribution_lm1Stat_sivFA_id posDef_antiDiagCov4 0 Matrix.PosDef.one Δ
      (antiDiagMu2 1) hγ hZtZ_psd hZtZ hID hvecR_meas hZ hU
  exact ⟨Ω, inferInstance, P, hP, Ω', inferInstance, P', hP', ZtZ, vecR, Z_S, Z_T,
    hZtZ_psd, hZtZ, hID, hγ, hvecR_meas, hZ, hU, hconc⟩

end AntiDiagonalWitness

end Papers.arxiv_2603_21004

end
