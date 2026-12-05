module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guodong Sun, Samir M. Perlaza, Philippe
   Mary, Jean-Marie Gorce, "VLSF Decoding with Reliability Guarantees over Correlated
   Noncoherent Fading Channels", arXiv:2604.16062 (v1), https://arxiv.org/abs/2604.16062.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2604_16062.InfoDensityBounds

/-!
# Closed-Form Rényi Penalty, Feasibility Threshold, and Fading KL Divergences

This module formalizes Parts 1 and 2 of Lemma 1 (`\label{lemma:renyi_penalty}`, Equations (18)
and (19)) and the closed-form fading Kullback–Leibler divergences for Remark 3 from Section 3.2
of `arXiv:2604.16062v1`:

1. **Reference i.i.d. Gaussian fading measure $Q_{H^n} = \mathcal{N}(0, \sigma_h^2 I_n)$**:
   `refFadingMeasure`, `refFadingDensity`, `gaussianFadingLikelihoodRatio`, and the normalized
   Rényi precision matrix $M_n = I_n + r \sigma_h^2 (\Sigma_{H^n}^{-1} - \sigma_h^{-2} I_n)$
   (`renyiFadingMatrix`).
2. **Feasibility condition (`\label{eq:feasibility}`, Eq. (19))**:
   sum-of-squares decomposition of $\langle x, \Sigma_{H^n}^{-1} x \rangle$, the lower bound
   $\langle x, \Sigma_{H^n}^{-1} x \rangle \ge \frac{1 - \rho}{1 + \rho} \lVert x\rVert^2$, and
   positive definiteness of `renyiFadingMatrix` under strict feasibility
   $\sigma_h^2 > \frac{r - 1}{r} \frac{1 + \rho}{1 - \rho}$ (for $\rho \in [0, 1)$) as well as
   non-strict feasibility $\sigma_h^2 \ge \frac{r - 1}{r} \frac{1 + \rho}{1 - \rho}$ (for
   $\rho \in (0, 1)$).
3. **Closed-form Rényi moment (`\label{eq:r_th_moment_result}`, Eq. (18))**:
   exact determinant formula for both `gaussianFadingLikelihoodRatio` and the Radon–Nikodym
   likelihood ratio `fadingRNLikelihoodRatio` from Eq. (11), finiteness under Eq. (19), and
   Hellinger / Rényi divergence bridges.
4. **Closed-form fading KL divergences for Remark 3**:
   explicit formulas for $D(P_{H^n} \Vert Q_{H^n})$ and $D(Q_{H^n} \Vert P_{H^n})$ using the
   exact trace $\mathrm{tr}(\Sigma_{H^n}^{-1}) = \frac{n + (n - 2)\rho^2}{1 - \rho^2}$.

The asymptotic Szegő limit (Lemma 1 Part 3, Equations (20)–(21)) and its source-erratum
counterexamples are formalized in `Papers/arxiv-2604.16062/RenyiSzegoLimit.lean`.

## Main declarations

* `Papers.«arxiv-2604.16062».refFadingMeasure`, `Papers.«arxiv-2604.16062».refFadingDensity`,
  `Papers.«arxiv-2604.16062».gaussianFadingLikelihoodRatio`,
  `Papers.«arxiv-2604.16062».renyiFadingMatrix`.
* `Papers.«arxiv-2604.16062».le_inner_inv_fadingCovMatrix`,
  `Papers.«arxiv-2604.16062».posDef_renyiFadingMatrix_of_lt`,
  `Papers.«arxiv-2604.16062».posDef_renyiFadingMatrix_of_le`.
* `Papers.«arxiv-2604.16062».gaussianRenyiMomentClosedForm`,
  `Papers.«arxiv-2604.16062».integral_gaussianFadingLikelihoodRatio_rpow`,
  `Papers.«arxiv-2604.16062».integral_fadingRNLikelihoodRatio_refFadingMeasure_rpow`,
  `Papers.«arxiv-2604.16062».renyiMoment_finite_of_feasibility`,
  `Papers.«arxiv-2604.16062».hellingerIntegral_fadingMeasure_refFadingMeasure`,
  `Papers.«arxiv-2604.16062».toReal_renyiDiv_fadingMeasure_refFadingMeasure`.
* `Papers.«arxiv-2604.16062».toReal_klDiv_fadingMeasure_refFadingMeasure`,
  `Papers.«arxiv-2604.16062».toReal_klDiv_refFadingMeasure_fadingMeasure`.

## Source correspondence

* `\label{lemma:renyi_penalty}`, `\label{eq:r_th_moment_result}`, `\label{eq:feasibility}`, and
  Remark 3 in `3_Main_Results.tex`.
-/

@[expose] public section

noncomputable section

open Filter Function InformationTheory MeasureTheory Metric ProbabilityTheory Real Set
  TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2604_16062

/-! ### 1. Reference i.i.d. Gaussian fading measure and Rényi precision matrix -/

section ReferenceFading

/-- Covariance matrix $\sigma_h^2 I_n$ of $Q_{H^n} = \mathcal{N}(0, \sigma_h^2 I_n)$. -/
def refFadingCovMatrix (n : ℕ) (σ_h : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (σ_h ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- For $\sigma_h \ne 0$, `refFadingCovMatrix n σ_h` is positive definite. -/
theorem posDef_refFadingCovMatrix (n : ℕ) {σ_h : ℝ} (hσ : σ_h ≠ 0) :
    (refFadingCovMatrix n σ_h).PosDef :=
  Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)

/-- Determinant of `refFadingCovMatrix`: $\det(\sigma_h^2 I_n) = (\sigma_h^2)^n$. -/
@[simp]
theorem det_refFadingCovMatrix (n : ℕ) (σ_h : ℝ) :
    (refFadingCovMatrix n σ_h).det = (σ_h ^ 2) ^ n := by
  rw [refFadingCovMatrix, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]

/-- Inverse of the reference fading covariance matrix for $\sigma_h \ne 0$. -/
theorem inv_refFadingCovMatrix (n : ℕ) {σ_h : ℝ} (hσ : σ_h ≠ 0) :
    (refFadingCovMatrix n σ_h)⁻¹ = (σ_h ^ 2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [refFadingCovMatrix, smul_mul_smul_comm, mul_inv_cancel₀ (pow_ne_zero 2 hσ), one_mul, one_smul]

/-- Reference i.i.d. Gaussian fading measure $Q_{H^n} = \mathcal{N}(0, \sigma_h^2 I_n)$. -/
def refFadingMeasure (n : ℕ) (σ_h : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian 0 (refFadingCovMatrix n σ_h)

/-- `refFadingMeasure n σ_h` is a probability measure. -/
instance isProbabilityMeasure_refFadingMeasure (n : ℕ) (σ_h : ℝ) :
    IsProbabilityMeasure (refFadingMeasure n σ_h) := by
  rw [refFadingMeasure]
  infer_instance

/-- Lebesgue density of $Q_{H^n} = \mathcal{N}(0, \sigma_h^2 I_n)$. -/
def refFadingDensity (n : ℕ) (σ_h : ℝ) (h : EuclideanSpace ℝ (Fin n)) : ℝ :=
  multivariateGaussianPDFReal 0 (refFadingCovMatrix n σ_h) h

/-- For $\sigma_h \ne 0$, `refFadingDensity n σ_h h > 0` for all $h \in \mathbb{R}^n$. -/
theorem refFadingDensity_pos {n : ℕ} {σ_h : ℝ} (hσ : σ_h ≠ 0) (h : EuclideanSpace ℝ (Fin n)) :
    0 < refFadingDensity n σ_h h :=
  multivariateGaussianPDFReal_pos (posDef_refFadingCovMatrix n hσ).det_pos 0 h

/-- For $\rho \in [0, 1)$, `fadingDensity n ρ h > 0` for all $h \in \mathbb{R}^n$. -/
theorem fadingDensity_pos {n : ℕ} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (h : EuclideanSpace ℝ (Fin n)) :
    0 < fadingDensity n ρ h :=
  multivariateGaussianPDFReal_pos (posDef_fadingCovMatrix n hρ₀ hρ₁).det_pos 0 h

/-- For $\sigma_h \ne 0$, $Q_{H^n}$ is Lebesgue measure weighted by `refFadingDensity n σ_h`. -/
theorem refFadingMeasure_eq_withDensity (n : ℕ) {σ_h : ℝ} (hσ : σ_h ≠ 0) :
    refFadingMeasure n σ_h =
      volume.withDensity (fun h ↦ ENNReal.ofReal (refFadingDensity n σ_h h)) := by
  rw [refFadingMeasure, multivariateGaussian_eq_withDensity (posDef_refFadingCovMatrix n hσ) 0,
    multivariateGaussianPDF_def]
  rfl

/-- Fading likelihood ratio $L(h^n) = f_{H^n}(h^n) / g_{H^n}(h^n)$ (`\label{eq:llr_H}`). -/
def gaussianFadingLikelihoodRatio {n : ℕ} (ρ σ_h : ℝ) (h : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fadingDensity n ρ h / refFadingDensity n σ_h h

/-- Strict positivity of `gaussianFadingLikelihoodRatio` for $\rho \in [0, 1)$, $\sigma_h \ne 0$. -/
theorem gaussianFadingLikelihoodRatio_pos {n : ℕ} {ρ σ_h : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hσ : σ_h ≠ 0) (h : EuclideanSpace ℝ (Fin n)) :
    0 < gaussianFadingLikelihoodRatio ρ σ_h h :=
  div_pos (fadingDensity_pos hρ₀ hρ₁ h) (refFadingDensity_pos hσ h)

/-- Measurability of `gaussianFadingLikelihoodRatio ρ σ_h`. -/
@[fun_prop]
theorem measurable_gaussianFadingLikelihoodRatio {n : ℕ} (ρ σ_h : ℝ) :
    Measurable (gaussianFadingLikelihoodRatio (n := n) ρ σ_h) :=
  (measurable_multivariateGaussianPDFReal 0 (fadingCovMatrix n ρ)).div
    (measurable_multivariateGaussianPDFReal 0 (refFadingCovMatrix n σ_h))

/-- Normalized Rényi precision matrix
$M_n = I_n + r \sigma_h^2 (\Sigma_{H^n}^{-1} - \sigma_h^{-2} I_n)$
(`\label{eq:r_th_moment_result}`). -/
def renyiFadingMatrix (n : ℕ) (r ρ σ_h : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ) +
    (r * σ_h ^ 2) • ((fadingCovMatrix n ρ)⁻¹ - (σ_h ^ 2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))

/-- For $\sigma_h \ne 0$, `renyiFadingMatrix n r ρ σ_h = (1 - r) • 1 + (r * σ_h ^ 2) • Σ_H⁻¹`. -/
theorem renyiFadingMatrix_eq_add_smul {n : ℕ} (r ρ : ℝ) {σ_h : ℝ} (hσ : σ_h ≠ 0) :
    renyiFadingMatrix n r ρ σ_h =
      (1 - r) • (1 : Matrix (Fin n) (Fin n) ℝ) + (r * σ_h ^ 2) • (fadingCovMatrix n ρ)⁻¹ := by
  have hσ2 : σ_h ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  rw [renyiFadingMatrix, smul_sub, smul_smul, mul_assoc, mul_inv_cancel₀ hσ2, mul_one]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring

/-- `renyiFadingMatrix n r ρ σ_h` is Hermitian for $\rho \in [0, 1)$. -/
theorem isHermitian_renyiFadingMatrix (n : ℕ) (r : ℝ) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (σ_h : ℝ) :
    (renyiFadingMatrix n r ρ σ_h).IsHermitian := by
  have hinv : ((fadingCovMatrix n ρ)⁻¹)ᵀ = (fadingCovMatrix n ρ)⁻¹ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posDef_fadingCovMatrix n hρ₀ hρ₁).inv.isHermitian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, renyiFadingMatrix]
  simp [hinv]

end ReferenceFading

/-! ### 2. Sum-of-squares lower bound on $\Sigma_{H^n}^{-1}$ and feasibility condition -/

section Feasibility

/-- Exact telescoping sum-of-squares identity for the Gauss–Markov innovation quadratic form. -/
theorem sum_sq_fading_innovations {m : ℕ} (ρ : ℝ) (x : Fin (m + 1) → ℝ) :
    (1 - ρ ^ 2) * (x 0) ^ 2 + ∑ k : Fin m, (x k.succ - ρ * x k.castSucc) ^ 2 =
      (1 - ρ) ^ 2 * (∑ i : Fin (m + 1), (x i) ^ 2) +
        ρ * (1 - ρ) * ((x 0) ^ 2 + (x (Fin.last m)) ^ 2) +
        ρ * ∑ k : Fin m, (x k.succ - x k.castSucc) ^ 2 := by
  induction m with
  | zero =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.sum_univ_zero, add_zero, Fin.last_zero, mul_zero]
    ring
  | succ m ih =>
    have hih := ih (fun i : Fin (m + 1) ↦ x i.castSucc)
    simp only [Fin.castSucc_zero] at hih
    rw [Fin.sum_univ_castSucc (f := fun k : Fin (m + 1) ↦ (x k.succ - ρ * x k.castSucc) ^ 2),
      ← add_assoc]
    exact (congrArg (· + (x (Fin.last m).succ - ρ * x (Fin.last m).castSucc) ^ 2) hih).trans (by
      rw [Fin.sum_univ_castSucc (f := fun i : Fin (m + 2) ↦ (x i) ^ 2),
        Fin.sum_univ_castSucc (f := fun k : Fin (m + 1) ↦ (x k.succ - x k.castSucc) ^ 2)]
      simp only [Fin.succ_castSucc, Fin.succ_last]
      ring)

private lemma fadingUnitLower_toEuclideanLin_zero {m : ℕ} (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (fadingUnitLower (m + 1) ρ).toEuclideanLin x 0 = x 0 := by
  have hmul : ((fadingUnitLower (m + 1) ρ).toEuclideanLin x).ofLp =
      (fadingUnitLower (m + 1) ρ).mulVec x.ofLp := by
    simpa only [Matrix.toLin'_apply] using
      Matrix.ofLp_toLpLin (p := 2) (q := 2) (fadingUnitLower (m + 1) ρ) x
  change ((fadingUnitLower (m + 1) ρ).toEuclideanLin x).ofLp 0 = x 0
  rw [hmul, Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
  · simp [fadingUnitLower_apply]
  · intro j _ hj0
    simp [fadingUnitLower_apply, hj0.symm]
  · simp

private lemma fadingUnitLower_toEuclideanLin_succ {m : ℕ} (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) (k : Fin m) :
    (fadingUnitLower (m + 1) ρ).toEuclideanLin x k.succ = x k.succ - ρ * x k.castSucc := by
  have hmul : ((fadingUnitLower (m + 1) ρ).toEuclideanLin x).ofLp =
      (fadingUnitLower (m + 1) ρ).mulVec x.ofLp := by
    simpa only [Matrix.toLin'_apply] using
      Matrix.ofLp_toLpLin (p := 2) (q := 2) (fadingUnitLower (m + 1) ρ) x
  change ((fadingUnitLower (m + 1) ρ).toEuclideanLin x).ofLp k.succ = _
  rw [hmul, Matrix.mulVec, dotProduct]
  have hne : k.castSucc ≠ k.succ := fun h ↦ by have := congrArg Fin.val h; simp at this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.succ),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k.castSucc⟩)]
  have hzero : ∑ j ∈ (Finset.univ.erase k.succ).erase k.castSucc,
      fadingUnitLower (m + 1) ρ k.succ j * x j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj1 : j ≠ k.succ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
    have hj2 : j ≠ k.castSucc := (Finset.mem_erase.mp hj).1
    have hval : (k : ℕ) ≠ (j : ℕ) := fun h ↦ hj2 (Fin.ext h.symm)
    simp [fadingUnitLower_apply, hj1.symm, hval]
  rw [hzero, add_zero]
  simp only [fadingUnitLower_apply, ↓reduceIte, one_mul, hne.symm, Fin.val_succ, Fin.val_castSucc,
    neg_mul]
  ring

/-- Quadratic form of `fadingPrecisionMatrix (m + 1) ρ` multiplied by $1 - \rho^2$. -/
theorem mul_inner_fadingPrecisionMatrix_succ {m : ℕ} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (1 - ρ ^ 2) * ⟪x, (fadingPrecisionMatrix (m + 1) ρ).toEuclideanLin x⟫ =
      (1 - ρ) ^ 2 * ‖x‖ ^ 2 +
        ρ * (1 - ρ) * ((x 0) ^ 2 + (x (Fin.last m)) ^ 2) +
        ρ * ∑ k : Fin m, (x k.succ - x k.castSucc) ^ 2 := by
  have h1ρ : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  have hT : (fadingUnitLower (m + 1) ρ)ᵀ = (fadingUnitLower (m + 1) ρ)ᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hquad : ⟪x, (fadingPrecisionMatrix (m + 1) ρ).toEuclideanLin x⟫ =
      (x 0) ^ 2 + ∑ k : Fin m, (x k.succ - ρ * x k.castSucc) ^ 2 * (1 - ρ ^ 2)⁻¹ := by
    rw [fadingPrecisionMatrix, hT, ← Matrix.inner_toEuclideanLin_toEuclideanLin, real_inner_comm]
    have hdiag := Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ)
      (fun i : Fin (m + 1) ↦ if (i : ℕ) = 0 then (1 : ℝ) else (1 - ρ ^ 2)⁻¹)
      ((fadingUnitLower (m + 1) ρ).toEuclideanLin x)
    simp only [RCLike.re_to_real, RCLike.ofReal_real_eq_id, id_eq] at hdiag
    rw [fadingInnovDiagInv, hdiag, Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, mul_one, fadingUnitLower_toEuclideanLin_zero,
      Real.norm_eq_abs, sq_abs, Fin.val_succ, Nat.succ_ne_zero,
      fadingUnitLower_toEuclideanLin_succ]
  rw [hquad, mul_add, Finset.mul_sum]
  have hcancel : ∀ k : Fin m,
      (1 - ρ ^ 2) * ((x k.succ - ρ * x k.castSucc) ^ 2 * (1 - ρ ^ 2)⁻¹) =
        (x k.succ - ρ * x k.castSucc) ^ 2 := fun k ↦ by
    rw [mul_comm (1 - ρ ^ 2), mul_assoc, inv_mul_cancel₀ h1ρ, mul_one]
  simp_rw [hcancel]
  rw [sum_sq_fading_innovations, EuclideanSpace.real_norm_sq_eq]

/-- **Sharp lower bound on the Gauss–Markov precision quadratic form**: for $\rho \in [0, 1)$ and
$x \in \mathbb{R}^n$, $\langle x, \Sigma_{H^n}^{-1} x \rangle \ge \frac{1 - \rho}{1 + \rho}
\lVert x\rVert^2$. -/
theorem le_inner_inv_fadingCovMatrix {n : ℕ} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    ((1 - ρ) / (1 + ρ)) * ‖x‖ ^ 2 ≤ ⟪x, (fadingCovMatrix n ρ)⁻¹.toEuclideanLin x⟫ := by
  rw [inv_fadingCovMatrix n hρ₀ hρ₁]
  rcases n with _ | m
  · simp [Subsingleton.elim x 0]
  · have h1ρ_pos : 0 < 1 - ρ ^ 2 := by nlinarith
    have h1 : 0 ≤ ρ * (1 - ρ) * ((x 0) ^ 2 + (x (Fin.last m)) ^ 2) :=
      mul_nonneg (mul_nonneg hρ₀ (by linarith)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have h2 : 0 ≤ ρ * ∑ k : Fin m, (x k.succ - x k.castSucc) ^ 2 :=
      mul_nonneg hρ₀ (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
    have hmul := mul_inner_fadingPrecisionMatrix_succ hρ₀ hρ₁ x
    have hdiv : ((1 - ρ) / (1 + ρ)) * (1 - ρ ^ 2) = (1 - ρ) ^ 2 := by
      have hpos : 1 + ρ ≠ 0 := by linarith
      field_simp [hpos]
      ring
    nlinarith

/-- For $\rho \in (0, 1)$ and $x \ne 0$, the Gauss–Markov precision quadratic form strictly
exceeds $\frac{1 - \rho}{1 + \rho} \lVert x\rVert^2$. -/
theorem lt_inner_inv_fadingCovMatrix_of_ne_zero {n : ℕ} {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ((1 - ρ) / (1 + ρ)) * ‖x‖ ^ 2 < ⟪x, (fadingCovMatrix n ρ)⁻¹.toEuclideanLin x⟫ := by
  rw [inv_fadingCovMatrix n hρ₀.le hρ₁]
  rcases n with _ | m
  · exact absurd (Subsingleton.elim x 0) hx
  · have h1ρ_pos : 0 < 1 - ρ ^ 2 := by nlinarith
    have h1 : 0 ≤ ρ * (1 - ρ) * ((x 0) ^ 2 + (x (Fin.last m)) ^ 2) :=
      mul_nonneg (mul_nonneg hρ₀.le (by linarith)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have h2 : 0 ≤ ρ * ∑ k : Fin m, (x k.succ - x k.castSucc) ^ 2 :=
      mul_nonneg hρ₀.le (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
    have hstrict : 0 < ρ * (1 - ρ) * ((x 0) ^ 2 + (x (Fin.last m)) ^ 2) +
        ρ * ∑ k : Fin m, (x k.succ - x k.castSucc) ^ 2 := by
      by_contra hnot
      have hzero : ρ * (1 - ρ) * ((x 0) ^ 2 + (x (Fin.last m)) ^ 2) +
          ρ * ∑ k : Fin m, (x k.succ - x k.castSucc) ^ 2 = 0 := by linarith
      have h10 : (x 0) ^ 2 + (x (Fin.last m)) ^ 2 = 0 := by
        have hpos : 0 < ρ * (1 - ρ) := mul_pos hρ₀ (by linarith)
        nlinarith
      have hx0 : x 0 = 0 :=
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x (Fin.last m))])
      have hsum0 : ∑ k : Fin m, (x k.succ - x k.castSucc) ^ 2 = 0 := by nlinarith
      have hdiff : ∀ k : Fin m, x k.succ = x k.castSucc := fun k ↦
        sub_eq_zero.mp (sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum0 k
            (Finset.mem_univ k)))
      have hall : ∀ j : ℕ, (hj : j < m + 1) → x ⟨j, hj⟩ = 0 := by
        intro j
        induction j with
        | zero => intro _; exact hx0
        | succ j ih =>
          intro hj
          simpa using (hdiff ⟨j, Nat.lt_of_succ_lt_succ hj⟩).trans (ih (Nat.lt_of_succ_lt hj))
      exact hx (by ext i; exact hall i.val i.isLt)
    have hmul := mul_inner_fadingPrecisionMatrix_succ hρ₀.le hρ₁ x
    have hdiv : ((1 - ρ) / (1 + ρ)) * (1 - ρ ^ 2) = (1 - ρ) ^ 2 := by
      have hpos : 1 + ρ ≠ 0 := by linarith
      field_simp [hpos]
      ring
    nlinarith

private lemma toEuclideanLin_one_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
  ext i
  simp [Matrix.toEuclideanLin]

private lemma inner_renyiFadingMatrix_eq {n : ℕ} {r ρ σ_h : ℝ} (hσ : σ_h ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, (renyiFadingMatrix n r ρ σ_h).toEuclideanLin x⟫ =
      (1 - r) * ‖x‖ ^ 2 + (r * σ_h ^ 2) * ⟪x, (fadingCovMatrix n ρ)⁻¹.toEuclideanLin x⟫ := by
  rw [renyiFadingMatrix_eq_add_smul r ρ hσ, map_add, map_smul, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq]

private lemma dotProduct_renyiFadingMatrix_mulVec {n : ℕ} (r ρ σ_h : ℝ) (v : Fin n → ℝ) :
    star v ⬝ᵥ (renyiFadingMatrix n r ρ σ_h *ᵥ v) =
      ⟪WithLp.toLp 2 v, (renyiFadingMatrix n r ρ σ_h).toEuclideanLin (WithLp.toLp 2 v)⟫ := by
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hmul : ((renyiFadingMatrix n r ρ σ_h).toEuclideanLin x).ofLp =
      (renyiFadingMatrix n r ρ σ_h).mulVec v := by
    simpa only [Matrix.toLin'_apply] using
      Matrix.ofLp_toLpLin (p := 2) (q := 2) (renyiFadingMatrix n r ρ σ_h) x
  simp only [star_trivial, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change v ⬝ᵥ (renyiFadingMatrix n r ρ σ_h *ᵥ v) =
    ∑ i, ((renyiFadingMatrix n r ρ σ_h).toEuclideanLin x).ofLp i * v i
  rw [hmul, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- **Positive definiteness of `renyiFadingMatrix` under the feasibility condition Eq. (19)**
(`\label{eq:feasibility}`): if $\rho \in [0, 1)$, $r > 1$, and
$\sigma_h^2 > \frac{r - 1}{r} \frac{1 + \rho}{1 - \rho}$, then `renyiFadingMatrix n r ρ σ_h` is
positive definite for every blocklength $n \in \mathbb{N}$. -/
theorem posDef_renyiFadingMatrix_of_lt (n : ℕ) {r ρ σ_h : ℝ} (hr : 1 < r) (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ < 1) (hfeas : ((r - 1) / r) * ((1 + ρ) / (1 - ρ)) < σ_h ^ 2) :
    (renyiFadingMatrix n r ρ σ_h).PosDef := by
  have ⟨hr0, h1ρ, h1pρ⟩ : 0 < r ∧ 0 < 1 - ρ ∧ 0 < 1 + ρ :=
    ⟨by linarith, by linarith, by linarith⟩
  have hσ2 : 0 < σ_h ^ 2 := lt_trans (by positivity) hfeas
  have hσ : σ_h ≠ 0 := fun h ↦ by simp [h] at hσ2
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_renyiFadingMatrix n r hρ₀ hρ₁ σ_h) fun v hv ↦ ?_
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hx : x ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
  rw [dotProduct_renyiFadingMatrix_mulVec, inner_renyiFadingMatrix_eq hσ x]
  have hmul : (r * σ_h ^ 2) * (((1 - ρ) / (1 + ρ)) * ‖x‖ ^ 2) ≤
      (r * σ_h ^ 2) * ⟪x, (fadingCovMatrix n ρ)⁻¹.toEuclideanLin x⟫ :=
    mul_le_mul_of_nonneg_left (le_inner_inv_fadingCovMatrix hρ₀ hρ₁ x) (by positivity)
  have h1 : ((r - 1) * (1 + ρ)) / (r * (1 - ρ)) < σ_h ^ 2 := by
    simpa [div_mul_div_comm] using hfeas
  have h2 := (div_lt_iff₀ (mul_pos hr0 h1ρ)).mp h1
  have h3 : r - 1 < (r * σ_h ^ 2) * ((1 - ρ) / (1 + ρ)) := by
    rw [mul_div_assoc', lt_div_iff₀ h1pρ]
    linarith
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
  nlinarith

/-- **Positive definiteness of `renyiFadingMatrix` under the non-strict condition of Corollary 1**
(`\label{col:lower_bound}`): when $\rho \in (0, 1)$, $r > 1$, and
$\sigma_h^2 \ge \frac{r - 1}{r} \frac{1 + \rho}{1 - \rho}$, `renyiFadingMatrix n r ρ σ_h` is
positive definite for every blocklength $n \in \mathbb{N}$. -/
theorem posDef_renyiFadingMatrix_of_le (n : ℕ) {r ρ σ_h : ℝ} (hr : 1 < r) (hρ₀ : 0 < ρ)
    (hρ₁ : ρ < 1) (hfeas : ((r - 1) / r) * ((1 + ρ) / (1 - ρ)) ≤ σ_h ^ 2) :
    (renyiFadingMatrix n r ρ σ_h).PosDef := by
  have ⟨hr0, h1ρ, h1pρ⟩ : 0 < r ∧ 0 < 1 - ρ ∧ 0 < 1 + ρ :=
    ⟨by linarith, by linarith, by linarith⟩
  have hσ2 : 0 < σ_h ^ 2 := lt_of_lt_of_le (by positivity) hfeas
  have hσ : σ_h ≠ 0 := fun h ↦ by simp [h] at hσ2
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_renyiFadingMatrix n r hρ₀.le hρ₁ σ_h) fun v hv ↦ ?_
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hx : x ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
  rw [dotProduct_renyiFadingMatrix_mulVec, inner_renyiFadingMatrix_eq hσ x]
  have hmul : (r * σ_h ^ 2) * (((1 - ρ) / (1 + ρ)) * ‖x‖ ^ 2) <
      (r * σ_h ^ 2) * ⟪x, (fadingCovMatrix n ρ)⁻¹.toEuclideanLin x⟫ :=
    mul_lt_mul_of_pos_left (lt_inner_inv_fadingCovMatrix_of_ne_zero hρ₀ hρ₁ hx) (by positivity)
  have h1 : ((r - 1) * (1 + ρ)) / (r * (1 - ρ)) ≤ σ_h ^ 2 := by
    simpa [div_mul_div_comm] using hfeas
  have h2 := (div_le_iff₀ (mul_pos hr0 h1ρ)).mp h1
  have h3 : r - 1 ≤ (r * σ_h ^ 2) * ((1 - ρ) / (1 + ρ)) := by
    rw [mul_div_assoc', le_div_iff₀ h1pρ]
    linarith
  have hx_nonneg : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
  nlinarith

end Feasibility

/-! ### 3. Lemma 1 Parts 1 & 2: Closed-form Rényi moment and Hellinger / Rényi bridges -/

section RenyiMoment

/-- Closed-form expression for $\mathbb{E}_{Q_{H^n}}[L(H^n)^r]$
(`\label{eq:r_th_moment_result}`). -/
def gaussianRenyiMomentClosedForm (n : ℕ) (r ρ σ_h : ℝ) : ℝ :=
  ((σ_h ^ 2) ^ n / (fadingCovMatrix n ρ).det) ^ (r / 2) *
    (renyiFadingMatrix n r ρ σ_h).det ^ (-(1 : ℝ) / 2)

/-- Strict positivity of `gaussianRenyiMomentClosedForm`. -/
theorem gaussianRenyiMomentClosedForm_pos {n : ℕ} {r ρ σ_h : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hσ : σ_h ≠ 0) (hM : (renyiFadingMatrix n r ρ σ_h).PosDef) :
    0 < gaussianRenyiMomentClosedForm n r ρ σ_h := by
  rw [gaussianRenyiMomentClosedForm]
  have hdet_H := (posDef_fadingCovMatrix n hρ₀ hρ₁).det_pos
  have hdet_M := hM.det_pos
  have hσn : 0 < (σ_h ^ 2) ^ n := pow_pos (sq_pos_of_ne_zero hσ) n
  positivity

/-- Pointwise Gaussian density tilting identity for $L(h^n)^r g_{H^n}(h^n)$. -/
theorem gaussianFadingLikelihoodRatio_rpow_mul_refFadingDensity {n : ℕ} {r ρ σ_h : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hσ : σ_h ≠ 0) (hM : (renyiFadingMatrix n r ρ σ_h).PosDef)
    (h : EuclideanSpace ℝ (Fin n)) :
    gaussianFadingLikelihoodRatio ρ σ_h h ^ r * refFadingDensity n σ_h h =
      gaussianRenyiMomentClosedForm n r ρ σ_h *
        multivariateGaussianPDFReal 0 (((σ_h ^ 2)⁻¹ • renyiFadingMatrix n r ρ σ_h)⁻¹) h := by
  set S_H := fadingCovMatrix n ρ
  set S_Q := refFadingCovMatrix n σ_h
  set M := renyiFadingMatrix n r ρ σ_h
  set P := (σ_h ^ 2)⁻¹ • M
  have hσ2 : 0 < σ_h ^ 2 := sq_pos_of_ne_zero hσ
  have hσn : 0 < (σ_h ^ 2) ^ n := pow_pos hσ2 n
  have hdet_H : 0 < S_H.det := (posDef_fadingCovMatrix n hρ₀ hρ₁).det_pos
  have hdet_Q : S_Q.det = (σ_h ^ 2) ^ n := det_refFadingCovMatrix n σ_h
  have hdet_M : 0 < M.det := hM.det_pos
  have hP_pos : P.PosDef := hM.smul (inv_pos.mpr hσ2)
  have hP_det : P.det = ((σ_h ^ 2) ^ n)⁻¹ * M.det := by
    dsimp [P]
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow]
  have hPinv_det : (P⁻¹).det = (σ_h ^ 2) ^ n / M.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hP_det, mul_inv, inv_inv, div_eq_mul_inv]
  have hPinv_inv : (P⁻¹)⁻¹ = P :=
    Matrix.nonsing_inv_nonsing_inv P (isUnit_iff_ne_zero.mpr hP_pos.det_pos.ne')
  have h2pi_pos : 0 < (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hratio : gaussianFadingLikelihoodRatio ρ σ_h h =
      ((σ_h ^ 2) ^ n / S_H.det) ^ ((1 : ℝ) / 2) *
        Real.exp ((-⟪h, S_H⁻¹.toEuclideanLin h⟫ + (σ_h ^ 2)⁻¹ * ⟪h, h⟫) / 2) := by
    rw [gaussianFadingLikelihoodRatio, fadingDensity, refFadingDensity,
      multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
    dsimp only
    rw [sub_zero, hdet_Q, inv_refFadingCovMatrix n hσ, map_smul, LinearMap.smul_apply,
      real_inner_smul_right, toEuclideanLin_one_apply]
    have h1 : S_H.det ^ (-(1 : ℝ) / 2) / ((σ_h ^ 2) ^ n) ^ (-(1 : ℝ) / 2) =
        ((σ_h ^ 2) ^ n / S_H.det) ^ ((1 : ℝ) / 2) := by
      rw [← Real.div_rpow hdet_H.le hσn.le, show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring,
        Real.rpow_neg (div_nonneg hdet_H.le hσn.le),
        ← Real.inv_rpow (div_nonneg hdet_H.le hσn.le), inv_div]
    have hexp_div : Real.exp (-⟪h, S_H⁻¹.toEuclideanLin h⟫ / 2) /
        Real.exp (-((σ_h ^ 2)⁻¹ * ⟪h, h⟫) / 2) =
        Real.exp ((-⟪h, S_H⁻¹.toEuclideanLin h⟫ + (σ_h ^ 2)⁻¹ * ⟪h, h⟫) / 2) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    have hsplit : (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * S_H.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪h, S_H⁻¹.toEuclideanLin h⟫ / 2) /
        ((2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * ((σ_h ^ 2) ^ n) ^ (-(1 : ℝ) / 2) *
          Real.exp (-((σ_h ^ 2)⁻¹ * ⟪h, h⟫) / 2)) =
        (S_H.det ^ (-(1 : ℝ) / 2) / ((σ_h ^ 2) ^ n) ^ (-(1 : ℝ) / 2)) *
          (Real.exp (-⟪h, S_H⁻¹.toEuclideanLin h⟫ / 2) /
            Real.exp (-((σ_h ^ 2)⁻¹ * ⟪h, h⟫) / 2)) := by
      field_simp [h2pi_pos.ne']
    rw [hsplit, h1, hexp_div]
  have hrpow : gaussianFadingLikelihoodRatio ρ σ_h h ^ r =
      ((σ_h ^ 2) ^ n / S_H.det) ^ (r / 2) *
        Real.exp ((r * (-⟪h, S_H⁻¹.toEuclideanLin h⟫ + (σ_h ^ 2)⁻¹ * ⟪h, h⟫)) / 2) := by
    rw [hratio, Real.mul_rpow (Real.rpow_nonneg (div_nonneg hσn.le hdet_H.le) _)
      (Real.exp_pos _).le, ← Real.rpow_mul (div_nonneg hσn.le hdet_H.le), ← Real.exp_mul]
    congr 2 <;> ring
  have hquad_P : ⟪h, P.toEuclideanLin h⟫ =
      (1 - r) * ((σ_h ^ 2)⁻¹ * ⟪h, h⟫) + r * ⟪h, S_H⁻¹.toEuclideanLin h⟫ := by
    dsimp only [P, M, S_H]
    rw [map_smul, LinearMap.smul_apply, real_inner_smul_right, inner_renyiFadingMatrix_eq hσ h,
      real_inner_self_eq_norm_sq]
    field_simp [hσ2.ne']
  have hdet_prod : ((σ_h ^ 2) ^ n) ^ (-(1 : ℝ) / 2) =
      M.det ^ (-(1 : ℝ) / 2) * (P⁻¹).det ^ (-(1 : ℝ) / 2) := by
    rw [hPinv_det, ← Real.mul_rpow hdet_M.le (div_nonneg hσn.le hdet_M.le),
      mul_div_cancel₀ _ hdet_M.ne']
  rw [hrpow, refFadingDensity, multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
  dsimp only
  rw [sub_zero, hdet_Q, inv_refFadingCovMatrix n hσ, map_smul, LinearMap.smul_apply,
    real_inner_smul_right, toEuclideanLin_one_apply, hPinv_inv, hdet_prod,
    gaussianRenyiMomentClosedForm]
  have hexp_mul : Real.exp ((r * (-⟪h, S_H⁻¹.toEuclideanLin h⟫ + (σ_h ^ 2)⁻¹ * ⟪h, h⟫)) / 2) *
      Real.exp (-((σ_h ^ 2)⁻¹ * ⟪h, h⟫) / 2) = Real.exp (-⟪h, P.toEuclideanLin h⟫ / 2) := by
    rw [← Real.exp_add, hquad_P]
    congr 1
    ring
  rw [← hexp_mul]
  ring

/-- Lower Lebesgue integral evaluation of $L(h^n)^r$ under $Q_{H^n}$. -/
theorem lintegral_gaussianFadingLikelihoodRatio_rpow {n : ℕ} {r ρ σ_h : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ < 1) (hσ : σ_h ≠ 0) (hM : (renyiFadingMatrix n r ρ σ_h).PosDef) :
    ∫⁻ h, ENNReal.ofReal (gaussianFadingLikelihoodRatio ρ σ_h h ^ r) ∂(refFadingMeasure n σ_h) =
      ENNReal.ofReal (gaussianRenyiMomentClosedForm n r ρ σ_h) := by
  set P := (σ_h ^ 2)⁻¹ • renyiFadingMatrix n r ρ σ_h
  have hPinv_pos : (P⁻¹).PosDef := (hM.smul (inv_pos.mpr (sq_pos_of_ne_zero hσ))).inv
  have hm_ref : Measurable fun h : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (refFadingDensity n σ_h h) :=
    (measurable_multivariateGaussianPDFReal 0 (refFadingCovMatrix n σ_h)).ennreal_ofReal
  have hm_lr : Measurable fun h : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (gaussianFadingLikelihoodRatio ρ σ_h h ^ r) :=
    ((measurable_gaussianFadingLikelihoodRatio (n := n) ρ σ_h).pow_const r).ennreal_ofReal
  rw [refFadingMeasure_eq_withDensity n hσ,
    lintegral_withDensity_eq_lintegral_mul volume hm_ref hm_lr]
  have hpt : ∀ h : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (refFadingDensity n σ_h h) *
          ENNReal.ofReal (gaussianFadingLikelihoodRatio ρ σ_h h ^ r) =
        ENNReal.ofReal (gaussianRenyiMomentClosedForm n r ρ σ_h) *
          multivariateGaussianPDF 0 P⁻¹ h := fun h ↦ by
    have hlr_nonneg := Real.rpow_nonneg (gaussianFadingLikelihoodRatio_pos hρ₀ hρ₁ hσ h).le r
    have hmom_nonneg := (gaussianRenyiMomentClosedForm_pos hρ₀ hρ₁ hσ hM).le
    rw [mul_comm, ← ENNReal.ofReal_mul hlr_nonneg,
      gaussianFadingLikelihoodRatio_rpow_mul_refFadingDensity hρ₀ hρ₁ hσ hM h,
      ENNReal.ofReal_mul hmom_nonneg, multivariateGaussianPDF_def]
  simp only [Pi.mul_apply, hpt]
  rw [lintegral_const_mul _ (measurable_multivariateGaussianPDF 0 P⁻¹)]
  have huniv : ∫⁻ h, multivariateGaussianPDF 0 P⁻¹ h ∂volume = 1 := by
    have hwd := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin n)) ↦ μ Set.univ)
      (multivariateGaussian_eq_withDensity hPinv_pos 0)
    simpa only [measure_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      using hwd.symm
  rw [huniv, mul_one]

/-- **Finiteness / integrability of $L(H^n)^r$ under $Q_{H^n}$ (`\label{lemma:renyi_penalty}`)**. -/
theorem integrable_gaussianFadingLikelihoodRatio_rpow {n : ℕ} {r ρ σ_h : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ < 1) (hσ : σ_h ≠ 0) (hM : (renyiFadingMatrix n r ρ σ_h).PosDef) :
    Integrable (fun h ↦ gaussianFadingLikelihoodRatio ρ σ_h h ^ r) (refFadingMeasure n σ_h) := by
  refine ⟨((measurable_gaussianFadingLikelihoodRatio (n := n) ρ σ_h).pow_const
    r).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hpt : ∀ h : EuclideanSpace ℝ (Fin n),
      ‖gaussianFadingLikelihoodRatio ρ σ_h h ^ r‖ₑ =
        ENNReal.ofReal (gaussianFadingLikelihoodRatio ρ σ_h h ^ r) := fun h ↦
    Real.eNorm_eq_ofReal (Real.rpow_nonneg (gaussianFadingLikelihoodRatio_pos hρ₀ hρ₁ hσ h).le r)
  simp_rw [hpt]
  rw [lintegral_gaussianFadingLikelihoodRatio_rpow hρ₀ hρ₁ hσ hM]
  exact ENNReal.ofReal_lt_top

/-- **Lemma 1 Part 1: Explicit form of the $r$-th moment of the fading likelihood ratio**
(`\label{lemma:renyi_penalty}`, Equation (18), `\label{eq:r_th_moment_result}`). -/
theorem integral_gaussianFadingLikelihoodRatio_rpow {n : ℕ} {r ρ σ_h : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ < 1) (hσ : σ_h ≠ 0) (hM : (renyiFadingMatrix n r ρ σ_h).PosDef) :
    ∫ h, gaussianFadingLikelihoodRatio ρ σ_h h ^ r ∂(refFadingMeasure n σ_h) =
      gaussianRenyiMomentClosedForm n r ρ σ_h := by
  have hnonneg : 0 ≤ᵐ[refFadingMeasure n σ_h]
      fun h ↦ gaussianFadingLikelihoodRatio ρ σ_h h ^ r :=
    Filter.Eventually.of_forall fun h ↦
      Real.rpow_nonneg (gaussianFadingLikelihoodRatio_pos hρ₀ hρ₁ hσ h).le r
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg
    ((measurable_gaussianFadingLikelihoodRatio (n := n) ρ σ_h).pow_const r).aestronglyMeasurable,
    lintegral_gaussianFadingLikelihoodRatio_rpow hρ₀ hρ₁ hσ hM,
    ENNReal.toReal_ofReal (gaussianRenyiMomentClosedForm_pos hρ₀ hρ₁ hσ hM).le]

/-- Absolute continuity $P_{H^n} \ll Q_{H^n}$ for $\rho \in [0, 1)$ and $\sigma_h \ne 0$. -/
theorem fadingMeasure_absolutelyContinuous_refFadingMeasure {n : ℕ} {ρ σ_h : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ < 1) (hσ : σ_h ≠ 0) :
    fadingMeasure n ρ ≪ refFadingMeasure n σ_h :=
  multivariateGaussian_absolutelyContinuous_multivariateGaussian 0 0
    (posDef_fadingCovMatrix n hρ₀ hρ₁) (posDef_refFadingCovMatrix n hσ)

/-- The Radon–Nikodym derivative $\frac{\mathrm{d}P_{H^n}}{\mathrm{d}Q_{H^n}}$ agrees
$Q_{H^n}$-almost everywhere with `ENNReal.ofReal (gaussianFadingLikelihoodRatio ρ σ_h h)`. -/
theorem rnDeriv_fadingMeasure_refFadingMeasure_ae {n : ℕ} {ρ σ_h : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ < 1) (hσ : σ_h ≠ 0) :
    (fadingMeasure n ρ).rnDeriv (refFadingMeasure n σ_h) =ᵐ[refFadingMeasure n σ_h]
      fun h ↦ ENNReal.ofReal (gaussianFadingLikelihoodRatio ρ σ_h h) := by
  have hS₁ := posDef_fadingCovMatrix n hρ₀ hρ₁
  have hS₂ := posDef_refFadingCovMatrix n hσ
  have hac_Q : refFadingMeasure n σ_h ≪ volume :=
    multivariateGaussian_absolutelyContinuous_volume 0 hS₂
  have hac_vol : (volume : Measure (EuclideanSpace ℝ (Fin n))) ≪ refFadingMeasure n σ_h :=
    volume_absolutelyContinuous_multivariateGaussian 0 hS₂
  have hdiv : (fadingMeasure n ρ).rnDeriv (refFadingMeasure n σ_h) =ᵐ[volume]
      fun h ↦ (fadingMeasure n ρ).rnDeriv volume h /
        (refFadingMeasure n σ_h).rnDeriv volume h :=
    hac_vol.ae_le
      (Measure.rnDeriv_eq_div (multivariateGaussian_absolutelyContinuous_volume 0 hS₁) hac_Q)
  have hvol_ae : (fadingMeasure n ρ).rnDeriv (refFadingMeasure n σ_h) =ᵐ[volume]
      fun h ↦ ENNReal.ofReal (gaussianFadingLikelihoodRatio ρ σ_h h) := by
    filter_upwards [hdiv, rnDeriv_multivariateGaussian hS₁ 0,
      rnDeriv_multivariateGaussian hS₂ 0] with h hh h₁ h₂
    rw [hh, fadingMeasure_def, refFadingMeasure, h₁, h₂, gaussianFadingLikelihoodRatio,
      ENNReal.ofReal_div_of_pos (refFadingDensity_pos hσ h), fadingDensity, refFadingDensity,
      multivariateGaussianPDF_def, multivariateGaussianPDF_def]
  exact hac_Q.ae_le hvol_ae

/-- Almost-everywhere agreement between the Radon–Nikodym likelihood ratio
`fadingRNLikelihoodRatio` (Eq. 11) and `gaussianFadingLikelihoodRatio` under $Q_{H^n}$. -/
theorem fadingRNLikelihoodRatio_refFadingMeasure_ae_eq {n : ℕ} {ρ σ_h : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ < 1) (hσ : σ_h ≠ 0) :
    fadingRNLikelihoodRatio ρ (refFadingMeasure n σ_h) =ᵐ[refFadingMeasure n σ_h]
      gaussianFadingLikelihoodRatio ρ σ_h := by
  filter_upwards [rnDeriv_fadingMeasure_refFadingMeasure_ae hρ₀ hρ₁ hσ] with h hh
  rw [fadingRNLikelihoodRatio_def, hh,
    ENNReal.toReal_ofReal (gaussianFadingLikelihoodRatio_pos hρ₀ hρ₁ hσ h).le]

/-- **Lemma 1 Part 1 directly on the Eq. (11) Radon–Nikodym likelihood ratio
`fadingRNLikelihoodRatio`**:
$\mathbb{E}_{Q_{H^n}}[L(H^n)^r] = \mathrm{gaussianRenyiMomentClosedForm}(n, r, \rho, \sigma_h)$. -/
theorem integral_fadingRNLikelihoodRatio_refFadingMeasure_rpow {n : ℕ} {r ρ σ_h : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hσ : σ_h ≠ 0) (hM : (renyiFadingMatrix n r ρ σ_h).PosDef) :
    ∫ h, fadingRNLikelihoodRatio ρ (refFadingMeasure n σ_h) h ^ r ∂(refFadingMeasure n σ_h) =
      gaussianRenyiMomentClosedForm n r ρ σ_h := by
  have hae : (fun h ↦ fadingRNLikelihoodRatio ρ (refFadingMeasure n σ_h) h ^ r)
      =ᵐ[refFadingMeasure n σ_h] fun h ↦ gaussianFadingLikelihoodRatio ρ σ_h h ^ r :=
    (fadingRNLikelihoodRatio_refFadingMeasure_ae_eq hρ₀ hρ₁ hσ).mono fun h hh ↦ by
      dsimp only
      rw [hh]
  rw [integral_congr_ae hae, integral_gaussianFadingLikelihoodRatio_rpow hρ₀ hρ₁ hσ hM]

/-- Bridge from `InformationTheory.hellingerIntegral` to `gaussianRenyiMomentClosedForm`. -/
theorem hellingerIntegral_fadingMeasure_refFadingMeasure {n : ℕ} {r ρ σ_h : ℝ} (hr : 0 < r)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hσ : σ_h ≠ 0) (hM : (renyiFadingMatrix n r ρ σ_h).PosDef) :
    InformationTheory.hellingerIntegral r (fadingMeasure n ρ) (refFadingMeasure n σ_h) =
      ENNReal.ofReal (gaussianRenyiMomentClosedForm n r ρ σ_h) := by
  rw [InformationTheory.hellingerIntegral_of_pos_of_ac hr
    (fadingMeasure_absolutelyContinuous_refFadingMeasure hρ₀ hρ₁ hσ)]
  have hae : (fun h ↦ (fadingMeasure n ρ).rnDeriv (refFadingMeasure n σ_h) h ^ r)
      =ᵐ[refFadingMeasure n σ_h]
        fun h ↦ ENNReal.ofReal (gaussianFadingLikelihoodRatio ρ σ_h h ^ r) := by
    filter_upwards [rnDeriv_fadingMeasure_refFadingMeasure_ae hρ₀ hρ₁ hσ] with h hh
    rw [hh, ENNReal.ofReal_rpow_of_pos (gaussianFadingLikelihoodRatio_pos hρ₀ hρ₁ hσ h)]
  rw [lintegral_congr_ae hae, lintegral_gaussianFadingLikelihoodRatio_rpow hρ₀ hρ₁ hσ hM]

/-- Finiteness of the Hellinger integral between $P_{H^n}$ and $Q_{H^n}$. -/
theorem hellingerIntegral_fadingMeasure_refFadingMeasure_ne_top {n : ℕ} {r ρ σ_h : ℝ} (hr : 0 < r)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hσ : σ_h ≠ 0) (hM : (renyiFadingMatrix n r ρ σ_h).PosDef) :
    InformationTheory.hellingerIntegral r (fadingMeasure n ρ) (refFadingMeasure n σ_h) ≠ ⊤ := by
  rw [hellingerIntegral_fadingMeasure_refFadingMeasure hr hρ₀ hρ₁ hσ hM]
  exact ENNReal.ofReal_ne_top

/-- **Lemma 1 Parts 1 & 2 (Combined Headline under Eq. (19) Feasibility)**:
if $r > 1$, $\rho \in [0, 1)$, and $\sigma_h^2 > \frac{r - 1}{r} \frac{1 + \rho}{1 - \rho}$, then
for every $n \in \mathbb{N}$:
1. $L(H^n)^r$ is integrable under $Q_{H^n}$,
2. $H_r(P_{H^n} \Vert Q_{H^n}) < \infty$, and
3. $\mathbb{E}_{Q_{H^n}}[L(H^n)^r] = \mathrm{gaussianRenyiMomentClosedForm}(n, r, \rho, \sigma_h)$.
-/
theorem renyiMoment_finite_of_feasibility (n : ℕ) {r ρ σ_h : ℝ} (hr : 1 < r) (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ < 1) (hfeas : ((r - 1) / r) * ((1 + ρ) / (1 - ρ)) < σ_h ^ 2) :
    Integrable (fun h ↦ fadingRNLikelihoodRatio ρ (refFadingMeasure n σ_h) h ^ r)
        (refFadingMeasure n σ_h) ∧
      InformationTheory.hellingerIntegral r (fadingMeasure n ρ) (refFadingMeasure n σ_h) < ⊤ ∧
      ∫ h, fadingRNLikelihoodRatio ρ (refFadingMeasure n σ_h) h ^ r ∂(refFadingMeasure n σ_h) =
        gaussianRenyiMomentClosedForm n r ρ σ_h := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hσ2 : 0 < σ_h ^ 2 := lt_trans (by positivity) hfeas
  have hσ : σ_h ≠ 0 := fun h ↦ by simp [h] at hσ2
  have hM := posDef_renyiFadingMatrix_of_lt n hr hρ₀ hρ₁ hfeas
  have hae : (fun h ↦ gaussianFadingLikelihoodRatio ρ σ_h h ^ r) =ᵐ[refFadingMeasure n σ_h]
      fun h ↦ fadingRNLikelihoodRatio ρ (refFadingMeasure n σ_h) h ^ r :=
    (fadingRNLikelihoodRatio_refFadingMeasure_ae_eq hρ₀ hρ₁ hσ).symm.mono fun h hh ↦ by
      dsimp only
      rw [hh]
  refine ⟨(integrable_congr hae).mp
      (integrable_gaussianFadingLikelihoodRatio_rpow hρ₀ hρ₁ hσ hM),
    (hellingerIntegral_fadingMeasure_refFadingMeasure_ne_top hr0 hρ₀ hρ₁ hσ hM).lt_top,
    integral_fadingRNLikelihoodRatio_refFadingMeasure_rpow hρ₀ hρ₁ hσ hM⟩

/-- Closed-form evaluation of `InformationTheory.renyiDiv` between $P_{H^n}$ and $Q_{H^n}$. -/
theorem toReal_renyiDiv_fadingMeasure_refFadingMeasure {n : ℕ} {r ρ σ_h : ℝ} (hr : 1 < r)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hσ : σ_h ≠ 0) (hM : (renyiFadingMatrix n r ρ σ_h).PosDef) :
    (InformationTheory.renyiDiv (ENNReal.ofReal r) (fadingMeasure n ρ)
        (refFadingMeasure n σ_h)).toReal =
      (r - 1)⁻¹ * Real.log (gaussianRenyiMomentClosedForm n r ρ σ_h) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hpos := gaussianRenyiMomentClosedForm_pos hρ₀ hρ₁ hσ hM
  have h1_le : 1 ≤ gaussianRenyiMomentClosedForm n r ρ σ_h := by
    have hle := InformationTheory.one_le_hellingerIntegral
      (μ := fadingMeasure n ρ) (ν := refFadingMeasure n σ_h) hr
    rwa [hellingerIntegral_fadingMeasure_refFadingMeasure hr0 hρ₀ hρ₁ hσ hM,
      ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff hpos.le] at hle
  have hnonneg : 0 ≤ (r - 1)⁻¹ * Real.log (gaussianRenyiMomentClosedForm n r ρ σ_h) :=
    mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.log_nonneg h1_le)
  rw [InformationTheory.renyiDiv_ofReal hr0 hr.ne',
    hellingerIntegral_fadingMeasure_refFadingMeasure hr0 hρ₀ hρ₁ hσ hM,
    ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_mul, EReal.real_coe_toENNReal,
    ENNReal.toReal_ofReal hnonneg]

end RenyiMoment

/-! ### 4. Closed-form fading KL divergences for Remark 3 -/

section FadingKLDivergence

/-- **Closed-form Kullback–Leibler divergence $D(P_{H^n} \Vert Q_{H^n})$** for Remark 3. -/
theorem toReal_klDiv_fadingMeasure_refFadingMeasure {n : ℕ} (hn : 0 < n) {ρ σ_h : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ < 1) (hσ : σ_h ≠ 0) :
    (InformationTheory.klDiv (fadingMeasure n ρ) (refFadingMeasure n σ_h)).toReal =
      2⁻¹ * ((n : ℝ) * Real.log (σ_h ^ 2) - ((n - 1 : ℕ) : ℝ) * Real.log (1 - ρ ^ 2) -
        (n : ℝ) + (n : ℝ) / (σ_h ^ 2)) := by
  have hS₁ := posDef_fadingCovMatrix n hρ₀ hρ₁
  have hS₂ := posDef_refFadingCovMatrix n hσ
  have hσ2 : 0 < σ_h ^ 2 := sq_pos_of_ne_zero hσ
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  rw [fadingMeasure_def, refFadingMeasure,
    InformationTheory.toReal_klDiv_multivariateGaussian_same_mean 0 hS₁ hS₂,
    det_refFadingCovMatrix, det_fadingCovMatrix hn,
    Real.log_div (pow_pos hσ2 n).ne' (pow_pos h1ρ (n - 1)).ne',
    Real.log_pow (σ_h ^ 2) n, Real.log_pow (1 - ρ ^ 2) (n - 1), Fintype.card_fin,
    inv_refFadingCovMatrix n hσ, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    trace_fadingCovMatrix, smul_eq_mul, div_eq_inv_mul]

/-- **Closed-form reverse Kullback–Leibler divergence $D(Q_{H^n} \Vert P_{H^n})$** using the
explicit precision trace $\mathrm{tr}(\Sigma_{H^n}^{-1}) =
\frac{n + (n - 2)\rho^2}{1 - \rho^2}$. -/
theorem toReal_klDiv_refFadingMeasure_fadingMeasure {n : ℕ} (hn : 0 < n) {ρ σ_h : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ < 1) (hσ : σ_h ≠ 0) :
    (InformationTheory.klDiv (refFadingMeasure n σ_h) (fadingMeasure n ρ)).toReal =
      2⁻¹ * (((n - 1 : ℕ) : ℝ) * Real.log (1 - ρ ^ 2) - (n : ℝ) * Real.log (σ_h ^ 2) -
        (n : ℝ) + (σ_h ^ 2) * (((n : ℝ) + ((n : ℝ) - 2) * ρ ^ 2) / (1 - ρ ^ 2))) := by
  have hS₁ := posDef_refFadingCovMatrix n hσ
  have hS₂ := posDef_fadingCovMatrix n hρ₀ hρ₁
  have hσ2 : 0 < σ_h ^ 2 := sq_pos_of_ne_zero hσ
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  rw [refFadingMeasure, fadingMeasure_def,
    InformationTheory.toReal_klDiv_multivariateGaussian_same_mean 0 hS₁ hS₂,
    det_fadingCovMatrix hn, det_refFadingCovMatrix,
    Real.log_div (pow_pos h1ρ (n - 1)).ne' (pow_pos hσ2 n).ne',
    Real.log_pow (1 - ρ ^ 2) (n - 1), Real.log_pow (σ_h ^ 2) n, Fintype.card_fin,
    refFadingCovMatrix, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
    trace_inv_fadingCovMatrix hn hρ₀ hρ₁]

end FadingKLDivergence

end Papers.arxiv_2604_16062
