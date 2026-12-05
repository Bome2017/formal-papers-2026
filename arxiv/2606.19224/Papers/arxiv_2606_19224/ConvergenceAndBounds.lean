module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanghyun Lee, Zhengqi Liu, Jonathan Valyou, and Ludmil Zikatanov,
"A Conjugate Gradient Formulation of the EnKF Algorithm", arXiv:2606.19224 (2026),
https://arxiv.org/abs/2606.19224. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
definitions, statements, and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ClusteredCG
public import Papers.arxiv_2606_19224.MatrixFormulations

/-!
# Convergence, Error Bounds, and Reduced-Space Termination (`arXiv:2606.19224`)

Conjugate-gradient error analyses, asymptotic convergence, reduced-space low-rank termination,
Example 1b identity-perturbation termination, compiling errata witnesses, and a concrete
non-diagonal tridiagonal Toeplitz separation witness for Sanghyun Lee, Zhengqi Liu, Jonathan
Valyou, and Ludmil Zikatanov, *A Conjugate Gradient Formulation of the EnKF Algorithm*
(`arXiv:2606.19224`).

## Main declarations

- **CGD-EnKF Bridges**: `EnKF.cgdEnkfGain_eq_cgMatrixIterate_transpose`, `EnKF.cgdEnkfGain_zero`,
  `EnKF.cgdEnkfError_zero`, `EnKF.cgdEnkfError_eq_inv_mul_sub_cgMatrixIterate`,
  `EnKF.neg_cgdEnkfError_eq_cgMatrixIterate_sub`.
- **Section 4 (Error Analyses & Convergence)**: `EnKF.cgdEnkf_col_error_chebyshev`,
  `EnKF.cgdEnkf_error_chebyshev`, `EnKF.cgdEnkf_exact_of_card_le`, `EnKF.cgdEnkf_converges`,
  `EnKF.cgdEnkf_error_clustered`, `EnKF.cgdEnkf_error_clustered_of_subset`.
- **Section 5.2 (Reduced-Space CGD Termination)**: `EnKF.posDef_cgdReducedOp`,
  `EnKF.cgdReducedOp_cgIterate_eq_of_le`, `EnKF.cgdReducedOp_cgMatrixIterate_eq_of_le`.
- **Section 6.1 (Example 1b Clustered Spectrum)**: `EnKF.example1b_autoCov_one_rank_sub_le`,
  `EnKF.example1b_cgdEnkf_exact_of_card_ens_le`.
- **Counterexamples & Intended-Domain Witness**:
  `EnKF.erratum_prop1_prop3_spectral_truncation_identity_false`,
  `EnKF.erratum_prop1_prop3_spectral_truncation_false`,
  `EnKF.erratum_reduced_factor_R_vs_RN_false`, `EnKF.intended_domain_tridiag_enkf_witness`.

## Source correspondence

- `Paper.tex`:
  - Section 4 (`\label{sec:errorAnalysis}`, Eq. `\label{eq:e_r_def}`, Propositions
    `\label{prop:1}`, `\label{prop:2}`, `\label{prop:3}`):
    `EnKF.cgdEnkfGain_eq_cgMatrixIterate_transpose`, `EnKF.cgdEnkfGain_zero`,
    `EnKF.cgdEnkfError_zero`, `EnKF.cgdEnkfError_eq_inv_mul_sub_cgMatrixIterate`,
    `EnKF.neg_cgdEnkfError_eq_cgMatrixIterate_sub`, `EnKF.cgdEnkf_col_error_chebyshev`,
    `EnKF.cgdEnkf_error_chebyshev`, `EnKF.cgdEnkf_exact_of_card_le`, `EnKF.cgdEnkf_converges`,
    `EnKF.cgdEnkf_error_clustered`, `EnKF.cgdEnkf_error_clustered_of_subset`.
  - Section 5.2 (`\label{sec:matrix_reform_alg}`, Lemma `\label{l-1}`):
    `EnKF.posDef_cgdReducedOp`, `EnKF.cgdReducedOp_cgIterate_eq_of_le`,
    `EnKF.cgdReducedOp_cgMatrixIterate_eq_of_le` (generalized without requiring $N < p$).
  - Section 6.1 (`\label{sec:ex1}`, Example 1b) and Section 6.2 (`\label{sec:ex2}`, Example 2):
    `EnKF.example1b_autoCov_one_rank_sub_le`, `EnKF.example1b_cgdEnkf_exact_of_card_ens_le`,
    `EnKF.intended_domain_tridiag_enkf_witness`.
-/

public section

open Filter

open scoped Matrix Topology

namespace Papers.arxiv_2606_19224.EnKF

/-! ### 1. CGD-EnKF Matrix-Iteration Bridges -/

section Bridges

variable {ιm ιp ιN : Type*}

/-- Matrix-CG equivalence for the CGD-EnKF Kalman gain: `cgdEnkfGain X_f H R K₀ r` is the
transpose of columnwise matrix Conjugate Gradients applied to $\Psi_z K^\top = \Psi_x^\top$
starting from $K_0^\top$. -/
theorem cgdEnkfGain_eq_cgMatrixIterate_transpose [Fintype ιm] [Fintype ιp] [DecidableEq ιp]
    [Fintype ιN] (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ)
    (K₀ : Matrix ιm ιp ℝ) (r : ℕ) :
    cgdEnkfGain X_f H R K₀ r =
      ((autoCov (H * X_f) R).cgMatrixIterate (crossCov X_f (H * X_f))ᵀ K₀ᵀ r)ᵀ := by
  ext i j
  rw [Matrix.transpose_apply, cgdEnkfGain_apply, Matrix.cgMatrixIterate_apply]
  rfl

/-- At iteration `0`, `EnKF.cgdEnkfGain` equals the initial gain guess `K₀`. -/
@[simp, grind =] theorem cgdEnkfGain_zero [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ) (K₀ : Matrix ιm ιp ℝ) :
    cgdEnkfGain X_f H R K₀ 0 = K₀ := by
  rw [cgdEnkfGain_eq_cgMatrixIterate_transpose, Matrix.cgMatrixIterate_zero,
    Matrix.transpose_transpose]

/-- At iteration `0`, `EnKF.cgdEnkfError` equals $K^\top - K_0^\top$. -/
@[simp, grind =] theorem cgdEnkfError_zero [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ) (K₀ : Matrix ιm ιp ℝ) :
    cgdEnkfError X_f H R K₀ 0 = (enkfGain X_f H R)ᵀ - K₀ᵀ := by
  rw [cgdEnkfError_def, cgdEnkfGain_zero]

/-- Exact error identity `cgdEnkfError X_f H R K₀ r = Ψ_z⁻¹ Ψ_xᵀ - cgMatrixIterate ...` when
$N \ge 2$ and $R$ is positive definite. -/
theorem cgdEnkfError_eq_inv_mul_sub_cgMatrixIterate [Fintype ιm] [Fintype ιp] [DecidableEq ιp]
    [Fintype ιN] (hN : 2 ≤ Fintype.card ιN) (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ)
    (R : Matrix ιp ιp ℝ) (hR : R.PosDef) (K₀ : Matrix ιm ιp ℝ) (r : ℕ) :
    cgdEnkfError X_f H R K₀ r =
      (autoCov (H * X_f) R)⁻¹ * (crossCov X_f (H * X_f))ᵀ -
        (autoCov (H * X_f) R).cgMatrixIterate (crossCov X_f (H * X_f))ᵀ K₀ᵀ r := by
  rw [cgdEnkfError_def, enkfGain_transpose_eq_inv_mul hN X_f H R hR,
    cgdEnkfGain_eq_cgMatrixIterate_transpose, Matrix.transpose_transpose]

/-- Negated error identity matching the matrix-CG residual convention:
`-cgdEnkfError X_f H R K₀ r = cgMatrixIterate ... - Ψ_z⁻¹ Ψ_xᵀ` when $N \ge 2$ and $R$ is
positive definite. -/
theorem neg_cgdEnkfError_eq_cgMatrixIterate_sub [Fintype ιm] [Fintype ιp] [DecidableEq ιp]
    [Fintype ιN] (hN : 2 ≤ Fintype.card ιN) (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ)
    (R : Matrix ιp ιp ℝ) (hR : R.PosDef) (K₀ : Matrix ιm ιp ℝ) (r : ℕ) :
    -cgdEnkfError X_f H R K₀ r =
      (autoCov (H * X_f) R).cgMatrixIterate (crossCov X_f (H * X_f))ᵀ K₀ᵀ r -
        (autoCov (H * X_f) R)⁻¹ * (crossCov X_f (H * X_f))ᵀ := by
  rw [cgdEnkfError_eq_inv_mul_sub_cgMatrixIterate hN X_f H R hR K₀ r, neg_sub]

private lemma toLp_cgdEnkfError_col [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (hN : 2 ≤ Fintype.card ιN) (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ)
    (hR : R.PosDef) (K₀ : Matrix ιm ιp ℝ) (r : ℕ) (i : ιm) :
    WithLp.toLp 2 (fun j ↦ cgdEnkfError X_f H R K₀ r j i) =
      -((autoCov (H * X_f) R).cgIterate
          (WithLp.toLp 2 (crossCov X_f (H * X_f) i)) (WithLp.toLp 2 (K₀ i)) r -
        (autoCov (H * X_f) R)⁻¹.toEuclideanLin (WithLp.toLp 2 (crossCov X_f (H * X_f) i))) := by
  apply WithLp.ofLp_injective 2
  ext j
  rw [WithLp.ofLp_neg, Pi.neg_apply, WithLp.ofLp_sub, Pi.sub_apply, neg_sub]
  have hcol : ((autoCov (H * X_f) R)⁻¹.toEuclideanLin
      (WithLp.toLp 2 (crossCov X_f (H * X_f) i))).ofLp j =
      ((autoCov (H * X_f) R)⁻¹ * (crossCov X_f (H * X_f))ᵀ) j i := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.transpose_apply]
  change cgdEnkfError X_f H R K₀ r j i =
    ((autoCov (H * X_f) R)⁻¹.toEuclideanLin
      (WithLp.toLp 2 (crossCov X_f (H * X_f) i))).ofLp j -
      ((autoCov (H * X_f) R).cgIterate (WithLp.toLp 2 (crossCov X_f (H * X_f) i))
        (WithLp.toLp 2 (K₀ i)) r).ofLp j
  rw [cgdEnkfError_eq_inv_mul_sub_cgMatrixIterate hN X_f H R hR K₀ r, Matrix.sub_apply, hcol,
    Matrix.cgMatrixIterate_apply]
  rfl

end Bridges

/-! ### 2. Section 4 — Error Analyses and Asymptotic Convergence -/

section ErrorAnalysis

variable {ιm ιp ιN : Type*}

/-- Columnwise Chebyshev energy-norm convergence bound for `EnKF.cgdEnkfError` when `ιp` is
nonempty, $N \ge 2$, and $R$ is positive definite. -/
theorem cgdEnkf_col_error_chebyshev [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Nonempty ιp]
    [Fintype ιN] (hN : 2 ≤ Fintype.card ιN) (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ)
    (R : Matrix ιp ιp ℝ) (hR : R.PosDef) (K₀ : Matrix ιm ιp ℝ) (r : ℕ) (i : ιm) :
    let Ψ_z := autoCov (H * X_f) R
    Ψ_z.energyNorm (WithLp.toLp 2 fun j ↦ cgdEnkfError X_f H R K₀ r j i) ≤
      2 * ((Real.sqrt Ψ_z.l2CondNumber - 1) / (Real.sqrt Ψ_z.l2CondNumber + 1)) ^ r *
        Ψ_z.energyNorm (WithLp.toLp 2 fun j ↦ cgdEnkfError X_f H R K₀ 0 j i) := by
  intro Ψ_z
  have hΨ : Ψ_z.PosDef := posDef_autoCov hN (H * X_f) R hR
  have h0 : WithLp.toLp 2 (fun j ↦ cgdEnkfError X_f H R K₀ 0 j i) =
      -(WithLp.toLp 2 (K₀ i) -
        Ψ_z⁻¹.toEuclideanLin (WithLp.toLp 2 (crossCov X_f (H * X_f) i))) := by
    simpa only [Matrix.cgIterate_zero] using toLp_cgdEnkfError_col hN X_f H R hR K₀ 0 i
  rw [toLp_cgdEnkfError_col hN X_f H R hR K₀ r i, h0, Matrix.energyNorm_neg,
    Matrix.energyNorm_neg]
  exact Matrix.energyNorm_cgIterate_sub_le_l2CondNumber hΨ
    (WithLp.toLp 2 (crossCov X_f (H * X_f) i)) (WithLp.toLp 2 (K₀ i)) r

/-- Repaired matrix Chebyshev energy-norm bound for `EnKF.cgdEnkfError` when `ιp` is nonempty,
$N \ge 2$, and $R$ is positive definite:
$\|\vect{e}_r\|_{\Psi_z} \le 2 \bigl((\sqrt{\kappa_2(\Psi_z)} - 1) /
(\sqrt{\kappa_2(\Psi_z)} + 1)\bigr)^r \|\vect{e}_0\|_{\Psi_z}$. -/
theorem cgdEnkf_error_chebyshev [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Nonempty ιp]
    [Fintype ιN] (hN : 2 ≤ Fintype.card ιN) (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ)
    (R : Matrix ιp ιp ℝ) (hR : R.PosDef) (K₀ : Matrix ιm ιp ℝ) (r : ℕ) :
    let Ψ_z := autoCov (H * X_f) R
    Ψ_z.matrixEnergyNorm (cgdEnkfError X_f H R K₀ r) ≤
      2 * ((Real.sqrt Ψ_z.l2CondNumber - 1) / (Real.sqrt Ψ_z.l2CondNumber + 1)) ^ r *
        Ψ_z.matrixEnergyNorm (cgdEnkfError X_f H R K₀ 0) := by
  intro Ψ_z
  have hΨ : Ψ_z.PosDef := posDef_autoCov hN (H * X_f) R hR
  let M : ℝ := 2 * ((Real.sqrt Ψ_z.l2CondNumber - 1) / (Real.sqrt Ψ_z.l2CondNumber + 1)) ^ r
  have hκ_ge : 1 ≤ Ψ_z.l2CondNumber := Matrix.one_le_l2CondNumber hΨ.isUnit
  have hsqrt_ge : 1 ≤ Real.sqrt Ψ_z.l2CondNumber := Real.le_sqrt_of_sq_le (by linarith)
  have hM0 : 0 ≤ M :=
    mul_nonneg zero_le_two (pow_nonneg (div_nonneg (sub_nonneg.mpr hsqrt_ge) (by positivity)) _)
  have hsq : Ψ_z.matrixEnergyNorm (cgdEnkfError X_f H R K₀ r) ^ 2 ≤
      (M * Ψ_z.matrixEnergyNorm (cgdEnkfError X_f H R K₀ 0)) ^ 2 := by
    rw [Matrix.matrixEnergyNorm_sq_eq_sum, mul_pow, Matrix.matrixEnergyNorm_sq_eq_sum,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Ψ_z.energyNorm_nonneg _)
      (cgdEnkf_col_error_chebyshev hN X_f H R hR K₀ r i) 2
  rw [← Real.sqrt_sq (Ψ_z.matrixEnergyNorm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg hM0 (Ψ_z.matrixEnergyNorm_nonneg _))]
  exact Real.sqrt_le_sqrt hsq

/-- Exact finite termination of CGD-EnKF in at most $p = \mathrm{card}(\iota_p)$ iterations when
$N \ge 2$ and $R$ is positive definite. -/
theorem cgdEnkf_exact_of_card_le [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (hN : 2 ≤ Fintype.card ιN) (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ)
    (hR : R.PosDef) (y : ιp → ℝ) (K₀ : Matrix ιm ιp ℝ) {r : ℕ} (hr : Fintype.card ιp ≤ r) :
    cgdEnkfError X_f H R K₀ r = 0 ∧
      cgdEnkfGain X_f H R K₀ r = enkfGain X_f H R ∧
      cgdEnkfAnalysis X_f H R y K₀ r = enkfAnalysis X_f H R y := by
  have hΨ : (autoCov (H * X_f) R).PosDef := posDef_autoCov hN (H * X_f) R hR
  have hcg := Matrix.cgMatrixIterate_eq_of_card_le hΨ (crossCov X_f (H * X_f))ᵀ K₀ᵀ hr
  have hgain : cgdEnkfGain X_f H R K₀ r = enkfGain X_f H R := by
    rw [cgdEnkfGain_eq_cgMatrixIterate_transpose, hcg,
      ← enkfGain_transpose_eq_inv_mul hN X_f H R hR, Matrix.transpose_transpose]
  refine ⟨?_, hgain, ?_⟩
  · rw [cgdEnkfError_def, hgain, sub_self]
  · rw [cgdEnkfAnalysis_def, enkfAnalysis_def, hgain]

/-- Asymptotic convergence ($r \to \infty$) of the CGD-EnKF error, gain, analysis ensemble, and
matrix inverse iterates to the exact EnKF values when $N \ge 2$ and $R$ is positive definite. -/
theorem cgdEnkf_converges [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (hN : 2 ≤ Fintype.card ιN) (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ)
    (hR : R.PosDef) (y : ιp → ℝ) (K₀ : Matrix ιm ιp ℝ) (I₀ : Matrix ιp ιp ℝ) :
    Tendsto (fun r ↦ (autoCov (H * X_f) R).matrixEnergyNorm (cgdEnkfError X_f H R K₀ r))
      atTop (𝓝 0) ∧
      Tendsto (fun r ↦ cgdEnkfError X_f H R K₀ r) atTop (𝓝 0) ∧
      Tendsto (fun r ↦ cgdEnkfGain X_f H R K₀ r) atTop (𝓝 (enkfGain X_f H R)) ∧
      Tendsto (fun r ↦ cgdEnkfAnalysis X_f H R y K₀ r) atTop
        (𝓝 (enkfAnalysis X_f H R y)) ∧
      Tendsto (fun r ↦ (autoCov (H * X_f) R).cgMatrixIterate 1 I₀ r) atTop
        (𝓝 (autoCov (H * X_f) R)⁻¹) := by
  have hΨ : (autoCov (H * X_f) R).PosDef := posDef_autoCov hN (H * X_f) R hR
  refine ⟨tendsto_atTop_of_eventually_const (i₀ := Fintype.card ιp) fun r hr ↦ ?_,
    tendsto_atTop_of_eventually_const (i₀ := Fintype.card ιp) fun r hr ↦
      (cgdEnkf_exact_of_card_le hN X_f H R hR y K₀ hr).1,
    tendsto_atTop_of_eventually_const (i₀ := Fintype.card ιp) fun r hr ↦
      (cgdEnkf_exact_of_card_le hN X_f H R hR y K₀ hr).2.1,
    tendsto_atTop_of_eventually_const (i₀ := Fintype.card ιp) fun r hr ↦
      (cgdEnkf_exact_of_card_le hN X_f H R hR y K₀ hr).2.2, ?_⟩
  · rw [(cgdEnkf_exact_of_card_le hN X_f H R hR y K₀ hr).1, Matrix.matrixEnergyNorm_zero_right]
  · simpa only [Matrix.mul_one] using Matrix.tendsto_cgMatrixIterate_atTop hΨ 1 I₀

/-- Repaired clustered-eigenvalue CGD-EnKF error bound with ordered decreasing eigenvalues
$\lambda_{\mathrm{aIdx}}(\Psi_z) \le \lambda_{\mathrm{bIdx}}(\Psi_z)$: for all
$r \ge |\sigma_0(\Psi_z)|$,
$\|\vect{e}_r\|_{\Psi_z} \le 2 C \bigl((\sqrt{\kappa_{\mathrm{eff}}} - 1) /
(\sqrt{\kappa_{\mathrm{eff}}} + 1)\bigr)^{r - |\sigma_0|} \|\vect{e}_0\|_{\Psi_z}$. -/
theorem cgdEnkf_error_clustered [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (hN : 2 ≤ Fintype.card ιN) (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ)
    (hR : R.PosDef) (K₀ : Matrix ιm ιp ℝ) (bIdx aIdx : Fin (Fintype.card ιp)) (hb : bIdx ≤ aIdx)
    {r : ℕ}
    (hr : ((Finset.univ.image (posDef_autoCov hN (H * X_f) R hR).isHermitian.eigenvalues₀).filter
      (fun μ ↦ μ < (posDef_autoCov hN (H * X_f) R hR).isHermitian.eigenvalues₀ aIdx ∨
        (posDef_autoCov hN (H * X_f) R hR).isHermitian.eigenvalues₀ bIdx < μ)).card ≤ r) :
    let Ψ_z := autoCov (H * X_f) R
    let hΨ := posDef_autoCov hN (H * X_f) R hR
    let α := hΨ.isHermitian.eigenvalues₀ aIdx
    let β := hΨ.isHermitian.eigenvalues₀ bIdx
    let σ₀ := (Finset.univ.image hΨ.isHermitian.eigenvalues₀).filter (fun μ ↦ μ < α ∨ β < μ)
    let σ₁ := (Finset.univ.image hΨ.isHermitian.eigenvalues₀).filter (fun μ ↦ α ≤ μ ∧ μ ≤ β)
    let hσ₁ : σ₁.Nonempty := ⟨α, Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ aIdx), le_rfl,
        hΨ.isHermitian.eigenvalues₀_antitone hb⟩⟩
    let C := σ₁.sup' hσ₁ (fun μ₁ ↦ ∏ μ₀ ∈ σ₀, |1 - μ₁ / μ₀|)
    Ψ_z.matrixEnergyNorm (cgdEnkfError X_f H R K₀ r) ≤
      2 * C * ((Real.sqrt (β / α) - 1) / (Real.sqrt (β / α) + 1)) ^ (r - σ₀.card) *
        Ψ_z.matrixEnergyNorm (cgdEnkfError X_f H R K₀ 0) := by
  intro Ψ_z hΨ α β σ₀ σ₁ hσ₁ C
  have hbd := Matrix.matrixEnergyNorm_cgMatrixIterate_sub_le_clustered_ordered hΨ bIdx aIdx hb
    (crossCov X_f (H * X_f))ᵀ K₀ᵀ hr
  have he_r : Ψ_z.matrixEnergyNorm (cgdEnkfError X_f H R K₀ r) =
      Ψ_z.matrixEnergyNorm
        (Ψ_z.cgMatrixIterate (crossCov X_f (H * X_f))ᵀ K₀ᵀ r -
          Ψ_z⁻¹ * (crossCov X_f (H * X_f))ᵀ) := by
    rw [← neg_cgdEnkfError_eq_cgMatrixIterate_sub hN X_f H R hR K₀ r, Matrix.matrixEnergyNorm_neg]
  have he_0 : Ψ_z.matrixEnergyNorm (cgdEnkfError X_f H R K₀ 0) =
      Ψ_z.matrixEnergyNorm (K₀ᵀ - Ψ_z⁻¹ * (crossCov X_f (H * X_f))ᵀ) := by
    rw [← Matrix.cgMatrixIterate_zero Ψ_z (crossCov X_f (H * X_f))ᵀ K₀ᵀ,
      ← neg_cgdEnkfError_eq_cgMatrixIterate_sub hN X_f H R hR K₀ 0, Matrix.matrixEnergyNorm_neg]
  rw [he_r, he_0]
  exact hbd

/-- Repaired clustered-eigenvalue CGD-EnKF error bound for an arbitrary nonzero outlier set
$\sigma_0 \subset \mathbb{R} \setminus \{0\}$ and spectral cluster $[\alpha, \beta]$. -/
theorem cgdEnkf_error_clustered_of_subset [Fintype ιm] [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (hN : 2 ≤ Fintype.card ιN) (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ) (R : Matrix ιp ιp ℝ)
    (hR : R.PosDef) (K₀ : Matrix ιm ιp ℝ) {σ₀ : Finset ℝ} (hσ₀ : ∀ μ ∈ σ₀, μ ≠ 0)
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hspec : ∀ i : ιp, (posDef_autoCov hN (H * X_f) R hR).isHermitian.eigenvalues i ∈ σ₀ ∨
      (posDef_autoCov hN (H * X_f) R hR).isHermitian.eigenvalues i ∈ Set.Icc α β)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i : ιp, (posDef_autoCov hN (H * X_f) R hR).isHermitian.eigenvalues i ∉ σ₀ →
      (∏ μ ∈ σ₀, |1 - (posDef_autoCov hN (H * X_f) R hR).isHermitian.eigenvalues i / μ|) ≤ C)
    {r : ℕ} (hr : σ₀.card ≤ r) :
    let Ψ_z := autoCov (H * X_f) R
    Ψ_z.matrixEnergyNorm (cgdEnkfError X_f H R K₀ r) ≤
      2 * C * ((Real.sqrt (β / α) - 1) / (Real.sqrt (β / α) + 1)) ^ (r - σ₀.card) *
        Ψ_z.matrixEnergyNorm (cgdEnkfError X_f H R K₀ 0) := by
  intro Ψ_z
  have hΨ : Ψ_z.PosDef := posDef_autoCov hN (H * X_f) R hR
  have hbd := Matrix.matrixEnergyNorm_cgMatrixIterate_sub_le_clustered hΨ hσ₀ hα hαβ hspec hC0 hC
    (crossCov X_f (H * X_f))ᵀ K₀ᵀ hr
  have he_r : Ψ_z.matrixEnergyNorm (cgdEnkfError X_f H R K₀ r) =
      Ψ_z.matrixEnergyNorm
        (Ψ_z.cgMatrixIterate (crossCov X_f (H * X_f))ᵀ K₀ᵀ r -
          Ψ_z⁻¹ * (crossCov X_f (H * X_f))ᵀ) := by
    rw [← neg_cgdEnkfError_eq_cgMatrixIterate_sub hN X_f H R hR K₀ r, Matrix.matrixEnergyNorm_neg]
  have he_0 : Ψ_z.matrixEnergyNorm (cgdEnkfError X_f H R K₀ 0) =
      Ψ_z.matrixEnergyNorm (K₀ᵀ - Ψ_z⁻¹ * (crossCov X_f (H * X_f))ᵀ) := by
    rw [← Matrix.cgMatrixIterate_zero Ψ_z (crossCov X_f (H * X_f))ᵀ K₀ᵀ,
      ← neg_cgdEnkfError_eq_cgMatrixIterate_sub hN X_f H R hR K₀ 0, Matrix.matrixEnergyNorm_neg]
  rw [he_r, he_0]
  exact hbd

end ErrorAnalysis

/-! ### 3. Section 5.2 — Reduced-Space CGD Low-Rank Termination -/

section ReducedCGD

variable {ιp ιN J : Type*}

private lemma cgdReducedOp_eq_one_add [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (L : Matrix ιp ιp ℝ) (Z : Matrix ιp ιN ℝ) :
    cgdReducedOp L Z = 1 + (L⁻¹ * obsAnomaly Z) * (L⁻¹ * obsAnomaly Z)ᵀ := by
  rw [cgdReducedOp_def, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Positive definiteness of the reduced CGD operator
`cgdReducedOp L Z = I + L⁻¹ \widehat{Z} \widehat{Z}ᵀ L⁻ᵀ`. -/
theorem posDef_cgdReducedOp [Fintype ιp] [DecidableEq ιp] [Fintype ιN] (L : Matrix ιp ιp ℝ)
    (Z : Matrix ιp ιN ℝ) : (cgdReducedOp L Z).PosDef := by
  rw [cgdReducedOp_eq_one_add]
  exact posDef_one_add_mul_transpose (L⁻¹ * obsAnomaly Z)

/-- Finite termination of Conjugate Gradients on `EnKF.cgdReducedOp L Z` in at most
$\mathrm{card}(\iota_N) + 1$ steps. -/
theorem cgdReducedOp_cgIterate_eq_of_le [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (L : Matrix ιp ιp ℝ) (Z : Matrix ιp ιN ℝ) (g v₀ : EuclideanSpace ℝ ιp) {k : ℕ}
    (hk : Fintype.card ιN + 1 ≤ k) :
    (cgdReducedOp L Z).cgIterate g v₀ k = (cgdReducedOp L Z)⁻¹.toEuclideanLin g := by
  have hcg := (Matrix.cgIterate_one_add_mul_conjTranspose_eq_of_le (L⁻¹ * obsAnomaly Z) g v₀ hk).2
  simpa only [cgdReducedOp_eq_one_add, Matrix.conjTranspose_eq_transpose_of_trivial] using hcg

/-- Matrix Conjugate Gradient finite termination on `EnKF.cgdReducedOp L Z` in at most
$\mathrm{card}(\iota_N) + 1$ steps. -/
theorem cgdReducedOp_cgMatrixIterate_eq_of_le [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (L : Matrix ιp ιp ℝ) (Z : Matrix ιp ιN ℝ) (G V₀ : Matrix ιp J ℝ) {r : ℕ}
    (hr : Fintype.card ιN + 1 ≤ r) :
    (cgdReducedOp L Z).cgMatrixIterate G V₀ r = (cgdReducedOp L Z)⁻¹ * G := by
  have hpos : (cgdReducedOp L Z).PosDef := posDef_cgdReducedOp L Z
  have hrank : (cgdReducedOp L Z - 1).rank ≤ Fintype.card ιN := by
    rw [cgdReducedOp_eq_one_add, add_sub_cancel_left]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  exact Matrix.cgMatrixIterate_eq_of_rank_sub_one_add_one_le hpos G V₀
    ((Nat.add_le_add_right hrank 1).trans hr)

end ReducedCGD

/-! ### 4. Section 6.1 (Example 1b) — Identity-Perturbation Termination -/

section Example1b

variable {ιm ιp ιN : Type*}

private lemma obsAnomaly_mulVec_onesVec [Fintype ιN] (hN : 2 ≤ Fintype.card ιN)
    (Z : Matrix ιp ιN ℝ) : obsAnomaly Z *ᵥ onesVec ιN = 0 := by
  have hcard : (Fintype.card ιN : ℝ) ≠ 0 := by
    have h2 : (2 : ℝ) ≤ Fintype.card ιN := by exact_mod_cast hN
    linarith
  ext i
  simp only [Matrix.mulVec, dotProduct, obsAnomaly_apply, onesVec_apply, mul_one,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ensembleMean_apply, Pi.zero_apply]
  rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul, sub_self]

private lemma rank_smul_le {I J : Type*} [Fintype J] (c : ℝ) (A : Matrix I J ℝ) :
    (c • A).rank ≤ A.rank := by
  refine Submodule.finrank_mono ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨c • v, by simp⟩

/-- When $N \ge 2$ and $R = I$, the auto-covariance $\Psi_z = \mathrm{autoCov}\, Z\, 1$ is a
perturbation of the identity of rank at most $N - 1$, because $\widehat{Z} \mathbbm{1}_N = 0$. -/
theorem example1b_autoCov_one_rank_sub_le [Fintype ιp] [DecidableEq ιp] [Fintype ιN]
    (hN : 2 ≤ Fintype.card ιN) (Z : Matrix ιp ιN ℝ) :
    (autoCov Z 1 - 1).rank ≤ Fintype.card ιN - 1 := by
  have hNon : Nonempty ιN := Fintype.card_pos_iff.mp (by omega)
  let ⟨i₀⟩ := hNon
  have hker : onesVec ιN ∈ LinearMap.ker (obsAnomaly Z).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, obsAnomaly_mulVec_onesVec hN Z]
  have hne : onesVec ιN ≠ 0 := fun h ↦ by
    have h0 := congr_fun h i₀
    rw [onesVec_apply, Pi.zero_apply] at h0
    exact one_ne_zero h0
  have hker_pos : 1 ≤ Module.finrank ℝ (LinearMap.ker (obsAnomaly Z).mulVecLin) :=
    Submodule.one_le_finrank_iff.mpr fun hbot ↦
      hne ((Submodule.mem_bot ℝ).mp (hbot ▸ hker))
  have hnullity := LinearMap.finrank_range_add_finrank_ker (obsAnomaly Z).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hnullity
  have hrank_Z : (obsAnomaly Z).rank ≤ Fintype.card ιN - 1 := by
    change Module.finrank ℝ (LinearMap.range (obsAnomaly Z).mulVecLin) ≤ Fintype.card ιN - 1
    omega
  rw [autoCov_eq_obsAnomaly_mul_transpose, add_sub_cancel_right]
  exact (rank_smul_le _ _).trans ((Matrix.rank_mul_le_left _ _).trans hrank_Z)

/-- Dimension-independent finite termination when $R = I$ and $N \ge 2$: CGD-EnKF equals exact
EnKF once $r \ge N = \mathrm{card}(\iota_N)$ (and hence at $r = N + 1$), regardless of the
observation dimension $p = \mathrm{card}(\iota_p)$. -/
theorem example1b_cgdEnkf_exact_of_card_ens_le [Fintype ιm] [Fintype ιp] [DecidableEq ιp]
    [Fintype ιN] (hN : 2 ≤ Fintype.card ιN) (X_f : Matrix ιm ιN ℝ) (H : Matrix ιp ιm ℝ)
    (y : ιp → ℝ) (K₀ : Matrix ιm ιp ℝ) {r : ℕ} (hr : Fintype.card ιN ≤ r) :
    cgdEnkfError X_f H 1 K₀ r = 0 ∧
      cgdEnkfGain X_f H 1 K₀ r = enkfGain X_f H 1 ∧
      cgdEnkfAnalysis X_f H 1 y K₀ r = enkfAnalysis X_f H 1 y := by
  have hΨ : (autoCov (H * X_f) 1).PosDef :=
    posDef_autoCov hN (H * X_f) 1 (Matrix.PosDef.one)
  have hrank : (autoCov (H * X_f) 1 - 1).rank + 1 ≤ r := by
    have hsub := example1b_autoCov_one_rank_sub_le hN (H * X_f)
    omega
  have hcg := Matrix.cgMatrixIterate_eq_of_rank_sub_one_add_one_le hΨ
    (crossCov X_f (H * X_f))ᵀ K₀ᵀ hrank
  have hgain : cgdEnkfGain X_f H 1 K₀ r = enkfGain X_f H 1 := by
    rw [cgdEnkfGain_eq_cgMatrixIterate_transpose, hcg,
      ← enkfGain_transpose_eq_inv_mul hN X_f H 1 Matrix.PosDef.one, Matrix.transpose_transpose]
  refine ⟨?_, hgain, ?_⟩
  · rw [cgdEnkfError_def, hgain, sub_self]
  · rw [cgdEnkfAnalysis_def, enkfAnalysis_def, hgain]

end Example1b

/-! ### 5. Counterexamples and Intended-Domain Witness -/

section Witnesses

private lemma rank_sub_one_col_eq_two_contradiction {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsUnit M) (V₁ : Matrix (Fin 2) (Fin 1) ℝ) (D₁ : Matrix (Fin 1) (Fin 1) ℝ) :
    M⁻¹ ≠ V₁ * D₁⁻¹ * V₁ᵀ := by
  intro heq
  have h2 : (2 : ℕ) ≤ (M⁻¹).rank := by
    calc (2 : ℕ) = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := by simp
      _ = (M⁻¹ * M).rank := by
          rw [Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM)]
      _ ≤ (M⁻¹).rank := Matrix.rank_mul_le_left M⁻¹ M
  have h1 : (V₁ * D₁⁻¹ * V₁ᵀ).rank ≤ 1 := by
    calc (V₁ * D₁⁻¹ * V₁ᵀ).rank ≤ (V₁ * D₁⁻¹).rank := Matrix.rank_mul_le_left _ _
      _ ≤ V₁.rank := Matrix.rank_mul_le_left _ _
      _ ≤ 1 := by simpa using Matrix.rank_le_card_width V₁
  rw [heq] at h2
  omega

/-- Clean identity-covariance (`X_f = 0`, `R = 1`) counterexample to replacing `cgdEnkfError`
by the rank-$r$ spectral truncation of $\Psi_z^{-1}$: `cgdEnkfError = 0` at $r = 0$, whereas
the exact rank-$1$ eigen-truncation satisfies
`0 < Ψ_z.matrixEnergyNorm (Ψ_z⁻¹ - V₁ * D₁⁻¹ * V₁ᵀ)`. -/
theorem erratum_prop1_prop3_spectral_truncation_identity_false :
    let X_f : Matrix (Fin 2) (Fin 2) ℝ := 0
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let K₀ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let Ψ_z := autoCov (H * X_f) R
    let V₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let D₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![1]
    R.PosDef ∧ Ψ_z.PosDef ∧ cgdEnkfError X_f H R K₀ 0 = 0 ∧
      V₁ᵀ * Ψ_z * V₁ = D₁ ∧
      V₁ * D₁⁻¹ * V₁ᵀ = Matrix.diagonal ![(Ψ_z 0 0)⁻¹, 0] ∧
      0 < Ψ_z.matrixEnergyNorm (Ψ_z⁻¹ - V₁ * D₁⁻¹ * V₁ᵀ) := by
  dsimp only
  set X_f : Matrix (Fin 2) (Fin 2) ℝ := 0
  set H : Matrix (Fin 2) (Fin 2) ℝ := 1
  set R : Matrix (Fin 2) (Fin 2) ℝ := 1
  set K₀ : Matrix (Fin 2) (Fin 2) ℝ := 0
  set Ψ_z := autoCov (H * X_f) R
  set V₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  set D₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![1]
  have hR : R.PosDef := Matrix.PosDef.one
  have hΨ : Ψ_z.PosDef := posDef_autoCov (by simp) (H * X_f) R hR
  have hΨ_eq : Ψ_z = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Ψ_z, X_f, H, R, autoCov_apply, ensembleMean_apply]
  have hK : enkfGain X_f H R = 0 := by
    ext i j
    simp [enkfGain_apply, crossCov_apply, X_f, Matrix.mul_apply]
  have herr0 : cgdEnkfError X_f H R K₀ 0 = 0 := by
    rw [cgdEnkfError_zero, hK, Matrix.transpose_zero, sub_self]
  have hD₁ : V₁ᵀ * Ψ_z * V₁ = D₁ := by
    rw [hΨ_eq, Matrix.mul_one]
    ext i j; fin_cases i; fin_cases j
    simp [V₁, D₁, Matrix.mul_apply, Fin.sum_univ_two]
  have htrunc : V₁ * D₁⁻¹ * V₁ᵀ = Matrix.diagonal ![(Ψ_z 0 0)⁻¹, 0] := by
    have hD1_inv : D₁⁻¹ = 1 := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i; fin_cases j; simp [D₁]
    rw [hD1_inv, Matrix.mul_one, hΨ_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [V₁, Matrix.mul_apply]
  have hne : Ψ_z⁻¹ - V₁ * D₁⁻¹ * V₁ᵀ ≠ 0 :=
    sub_ne_zero.mpr (rank_sub_one_col_eq_two_contradiction hΨ.isUnit V₁ D₁)
  have hpos : 0 < Ψ_z.matrixEnergyNorm (Ψ_z⁻¹ - V₁ * D₁⁻¹ * V₁ᵀ) :=
    lt_of_le_of_ne (Ψ_z.matrixEnergyNorm_nonneg _)
      (fun h0 ↦ hne ((Matrix.matrixEnergyNorm_eq_zero_iff hΨ).mp h0.symm))
  exact ⟨hR, hΨ, herr0, hD₁, htrunc, hpos⟩

/-- Distinct-eigenvalue counterexample (`X_f = 1`, `R = diagonal ![2, 1]`,
`K₀ = enkfGain X_f H R`) to bounding the rank-$r$ spectral truncation error
$\|\Psi_z^{-1} - V_1 D_1^{-1} V_1^\top\|_{\Psi_z}$ by a multiple of $\|\mathbf{e}_0\|_{\Psi_z}$:
$\Psi_z$ is positive definite with strictly separated eigenvalues and
`cgdEnkfError X_f H R K₀ 0 = 0`, yet every rank-$1$ matrix $V_1 D_1^{-1} V_1^\top$ has strictly
positive $\Psi_z$-energy distance from $\Psi_z^{-1}$; also includes the diagonal-$\Psi_z$ witness
(`X_f = 0`) where the exact top-eigenvector truncation equals
`Matrix.diagonal ![(Ψ_z 0 0)⁻¹, 0]`. -/
theorem erratum_prop1_prop3_spectral_truncation_false :
    (let X_f : Matrix (Fin 2) (Fin 2) ℝ := 1
     let H : Matrix (Fin 2) (Fin 2) ℝ := 1
     let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
     let K₀ := enkfGain X_f H R
     let Ψ_z := autoCov (H * X_f) R
     let hΨ := posDef_autoCov (by simp) (H * X_f) R
       (Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num)
     Ψ_z.PosDef ∧
       hΨ.isHermitian.eigenvalues₀ 1 < hΨ.isHermitian.eigenvalues₀ 0 ∧
       cgdEnkfError X_f H R K₀ 0 = 0 ∧
       (∀ (V₁ : Matrix (Fin 2) (Fin 1) ℝ) (D₁ : Matrix (Fin 1) (Fin 1) ℝ),
         0 < Ψ_z.matrixEnergyNorm (Ψ_z⁻¹ - V₁ * D₁⁻¹ * V₁ᵀ))) ∧
    (let X_f : Matrix (Fin 2) (Fin 2) ℝ := 0
     let H : Matrix (Fin 2) (Fin 2) ℝ := 1
     let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
     let K₀ : Matrix (Fin 2) (Fin 2) ℝ := 0
     let Ψ_z := autoCov (H * X_f) R
     let V₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
     let D₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![2]
     cgdEnkfError X_f H R K₀ 0 = 0 ∧
       V₁ᵀ * Ψ_z * V₁ = D₁ ∧
       V₁ * D₁⁻¹ * V₁ᵀ = Matrix.diagonal ![(Ψ_z 0 0)⁻¹, 0] ∧
       0 < Ψ_z.matrixEnergyNorm (Ψ_z⁻¹ - V₁ * D₁⁻¹ * V₁ᵀ)) := by
  have hR : (Matrix.diagonal ![(2 : ℝ), 1]).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  constructor
  · dsimp only
    set X_f : Matrix (Fin 2) (Fin 2) ℝ := 1
    set H : Matrix (Fin 2) (Fin 2) ℝ := 1
    set R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    set K₀ := enkfGain X_f H R
    set Ψ_z := autoCov (H * X_f) R
    have hΨ : Ψ_z.PosDef := posDef_autoCov (by simp) (H * X_f) R hR
    have h01 : Ψ_z 0 1 = -(1 / 2 : ℝ) := by
      simp [Ψ_z, X_f, H, R, autoCov_apply, ensembleMean_apply, Fin.sum_univ_two]
      norm_num
    have hsep : hΨ.isHermitian.eigenvalues₀ 1 < hΨ.isHermitian.eigenvalues₀ 0 := by
      refine lt_of_le_of_ne (hΨ.isHermitian.eigenvalues₀_antitone (by decide)) ?_
      intro heq
      let μ := hΨ.isHermitian.eigenvalues₀ 1
      let U := (hΨ.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)
      have h01_k : ∀ k : Fin 2, hΨ.isHermitian.eigenvalues₀ k = μ := fun k ↦ by
        fin_cases k
        · exact heq.symm
        · rfl
      have heig_const : hΨ.isHermitian.eigenvalues = fun _ ↦ μ := by
        ext i
        exact h01_k ((Fintype.equivOfCardEq (Fintype.card_fin 2)).symm i)
      have hspec : Ψ_z = U * Matrix.diagonal (fun _ ↦ μ) *
          ((star hΨ.isHermitian.eigenvectorUnitary : Matrix.unitaryGroup (Fin 2) ℝ) :
            Matrix (Fin 2) (Fin 2) ℝ) := by
        have hsp := hΨ.isHermitian.spectral_theorem
        rw [heig_const] at hsp
        exact hsp
      have hdiag : (Matrix.diagonal fun _ : Fin 2 ↦ μ) = μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply]
      have hΨ_smul : Ψ_z = μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [hspec, hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          Unitary.coe_mul_star_self hΨ.isHermitian.eigenvectorUnitary]
      have h01' := congr_fun (congr_fun hΨ_smul 0) 1
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h01'
      norm_num at h01'
      linarith
    have herr0 : cgdEnkfError X_f H R K₀ 0 = 0 := by
      rw [cgdEnkfError_zero, sub_self]
    refine ⟨hΨ, hsep, herr0, fun V₁ D₁ ↦ ?_⟩
    have hne : Ψ_z⁻¹ - V₁ * D₁⁻¹ * V₁ᵀ ≠ 0 :=
      sub_ne_zero.mpr (rank_sub_one_col_eq_two_contradiction hΨ.isUnit V₁ D₁)
    exact lt_of_le_of_ne (Ψ_z.matrixEnergyNorm_nonneg _)
      (fun h0 ↦ hne ((Matrix.matrixEnergyNorm_eq_zero_iff hΨ).mp h0.symm))
  · dsimp only
    set X_f : Matrix (Fin 2) (Fin 2) ℝ := 0
    set H : Matrix (Fin 2) (Fin 2) ℝ := 1
    set R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    set K₀ : Matrix (Fin 2) (Fin 2) ℝ := 0
    set Ψ_z := autoCov (H * X_f) R
    set V₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    set D₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![2]
    have hΨ : Ψ_z.PosDef := posDef_autoCov (by simp) (H * X_f) R hR
    have hΨ_eq : Ψ_z = R := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Ψ_z, X_f, H, R, autoCov_apply, ensembleMean_apply]
    have hK : enkfGain X_f H R = 0 := by
      ext i j; simp [enkfGain_apply, crossCov_apply, X_f, Matrix.mul_apply]
    have herr0 : cgdEnkfError X_f H R K₀ 0 = 0 := by
      rw [cgdEnkfError_zero, hK, Matrix.transpose_zero, sub_self]
    have hD₁ : V₁ᵀ * Ψ_z * V₁ = D₁ := by
      rw [hΨ_eq]
      ext i j; fin_cases i; fin_cases j
      simp [V₁, D₁, R, Matrix.mul_apply, Fin.sum_univ_two]
    have htrunc : V₁ * D₁⁻¹ * V₁ᵀ = Matrix.diagonal ![(Ψ_z 0 0)⁻¹, 0] := by
      have hD1_inv : D₁⁻¹ = Matrix.diagonal ![(2 : ℝ)⁻¹] := by
        apply Matrix.inv_eq_right_inv
        ext i j; fin_cases i; fin_cases j; simp [D₁]
      rw [hD1_inv, hΨ_eq]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [V₁, R, Matrix.mul_apply, Matrix.vecMul, dotProduct]
    have hne : Ψ_z⁻¹ - V₁ * D₁⁻¹ * V₁ᵀ ≠ 0 :=
      sub_ne_zero.mpr (rank_sub_one_col_eq_two_contradiction hΨ.isUnit V₁ D₁)
    have hpos : 0 < Ψ_z.matrixEnergyNorm (Ψ_z⁻¹ - V₁ * D₁⁻¹ * V₁ᵀ) :=
      lt_of_le_of_ne (Ψ_z.matrixEnergyNorm_nonneg _)
        (fun h0 ↦ hne ((Matrix.matrixEnergyNorm_eq_zero_iff hΨ).mp h0.symm))
    exact ⟨herr0, hD₁, htrunc, hpos⟩

/-- Counterexample distinguishing factoring $R = L L^\top$ from factoring
$R_N = (N - 1) R = L L^\top$ in `EnKF.enkfReducedWithFactor`: for $N = 3$ and $R = I$, choosing
$L = I$ satisfies $R = L L^\top$ yet yields `(0, 1)` entry `1 / 2 ≠ 1 / 3`, whereas choosing
$L_N = \sqrt{2} I$ satisfies $R_N = L_N L_N^\top$ and recovers `enkfExact`. -/
theorem erratum_reduced_factor_R_vs_RN_false :
    let X_f : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, -1], ![0, 1, -1]]
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let y : Fin 2 → ℝ := ![1, 0]
    let L_N : Matrix (Fin 2) (Fin 2) ℝ := Real.sqrt 2 • 1
    R.PosDef ∧ L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ IsUnit L ∧ R = L * Lᵀ ∧
      enkfReducedWithFactor X_f H L y 0 1 = 1 / 2 ∧
      enkfExact X_f H R y 0 1 = 1 / 3 ∧
      enkfReducedWithFactor X_f H L y ≠ enkfExact X_f H R y ∧
      L_N.IsLowerTriangular ∧ (∀ i, 0 < L_N i i) ∧ IsUnit L_N ∧
      scaledObsCov (Fin 3) R = L_N * L_Nᵀ ∧
      enkfReducedWithFactor X_f H L_N y = enkfExact X_f H R y := by
  dsimp only
  set X_f : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, -1], ![0, 1, -1]]
  set H : Matrix (Fin 2) (Fin 2) ℝ := 1
  set R : Matrix (Fin 2) (Fin 2) ℝ := 1
  set L : Matrix (Fin 2) (Fin 2) ℝ := 1
  set y : Fin 2 → ℝ := ![1, 0]
  set L_N : Matrix (Fin 2) (Fin 2) ℝ := Real.sqrt 2 • 1
  have hR : R.PosDef := Matrix.PosDef.one
  have hL_tri : L.IsLowerTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [L]
  have hL_diag : ∀ i, 0 < L i i := fun i ↦ by simp [L]
  have hL_unit : IsUnit L := isUnit_one
  have hRL : R = L * Lᵀ := by simp [R, L]
  have hmean : ensembleMean (H * X_f) = 0 := by
    ext i; fin_cases i <;>
      simp [ensembleMean_apply, H, X_f, Matrix.one_mul, Fin.sum_univ_three]
  have hZhat : obsAnomaly (H * X_f) = X_f := by
    ext i j
    rw [obsAnomaly_apply, hmean, Pi.zero_apply, sub_zero, show H = 1 from rfl, Matrix.one_mul]
  have hZZT : obsAnomaly (H * X_f) * (obsAnomaly (H * X_f))ᵀ = Matrix.of ![![2, 1], ![1, 2]] := by
    rw [hZhat]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X_f, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hR_half : scaledObsCov (Fin 3) ((2⁻¹ : ℝ) • R) = L * Lᵀ := by
    rw [← hRL]
    ext i j
    simp only [scaledObsCov_apply, Matrix.smul_apply, smul_eq_mul, Fintype.card_fin]
    fin_cases i <;> fin_cases j <;> simp [R] <;> norm_num
  have hred_eq : enkfReducedWithFactor X_f H L y = enkfExact X_f H ((2⁻¹ : ℝ) • R) y :=
    (enkfExact_eq_enkfReducedWithFactor X_f H hL_unit hR_half y).symm
  have hinv_half : (obsAnomaly (H * X_f) * (obsAnomaly (H * X_f))ᵀ +
      scaledObsCov (Fin 3) ((2⁻¹ : ℝ) • R))⁻¹ =
      (1 / 8 : ℝ) • Matrix.of ![![3, -1], ![-1, 3]] := by
    apply Matrix.inv_eq_right_inv
    rw [hZZT]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [scaledObsCov_apply, R, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hinv_full : (obsAnomaly (H * X_f) * (obsAnomaly (H * X_f))ᵀ + scaledObsCov (Fin 3) R)⁻¹ =
      (1 / 15 : ℝ) • Matrix.of ![![4, -1], ![-1, 4]] := by
    apply Matrix.inv_eq_right_inv
    rw [hZZT]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [scaledObsCov_apply, R, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hval_red : enkfReducedWithFactor X_f H L y 0 1 = 1 / 2 := by
    rw [hred_eq, enkfExact_apply, hinv_half, hZhat, hmean, sub_zero]
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply,
      constCols_apply, Matrix.sub_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_three]
    norm_num [X_f, y]
  have hval_exact : enkfExact X_f H R y 0 1 = 1 / 3 := by
    rw [enkfExact_apply, hinv_full, hZhat, hmean, sub_zero]
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply,
      constCols_apply, Matrix.sub_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_three]
    norm_num [X_f, y]
  have hne : enkfReducedWithFactor X_f H L y ≠ enkfExact X_f H R y := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1
    rw [hval_red, hval_exact] at h01
    norm_num at h01
  have hLN_tri : L_N.IsLowerTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [L_N]
  have hLN_diag : ∀ i, 0 < L_N i i := fun i ↦ by
    simp [L_N, Real.sqrt_pos]
  have hLN_unit : IsUnit L_N := by
    have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (by simp [L_N])
  have hRN_eq : scaledObsCov (Fin 3) R = L_N * L_Nᵀ := by
    ext i j
    simp only [scaledObsCov_apply, Fintype.card_fin, L_N, Matrix.mul_smul, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [R] <;> norm_num
  have hred_N : enkfReducedWithFactor X_f H L_N y = enkfExact X_f H R y :=
    (enkfExact_eq_enkfReducedWithFactor X_f H hLN_unit hRN_eq y).symm
  exact ⟨hR, hL_tri, hL_diag, hL_unit, hRL, hval_red, hval_exact, hne, hLN_tri, hLN_diag,
    hLN_unit, hRN_eq, hred_N⟩

/-- Joint intended-domain non-vacuity and separation witness for the tridiagonal Toeplitz benchmark
($m = p = 4$, $N = 2$, $H = I$, $R = \mathrm{tridiagToeplitz}\, 4\, (3 / 10)\, (1 / 5)$): $R$ is
symmetric positive definite with nonzero off-diagonal correlation, $\Psi_z$ is positive definite,
lower-triangular Cholesky factorization yields full equivalence between `enkfAnalysis`,
`enkfExact`, `enkfReducedWithFactor`, and `cgdEnkfAnalysis ... 4`, while `senkfAnalysis` equals
`senkfMatrixAnalysis` yet strictly separates from `enkfAnalysis` at entry `(0, 0)`. -/
theorem intended_domain_tridiag_enkf_witness :
    let X_f : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![1, -1], ![0, 0], ![0, 0], ![1, 1]]
    let H : Matrix (Fin 4) (Fin 4) ℝ := 1
    let R : Matrix (Fin 4) (Fin 4) ℝ := tridiagToeplitz 4 (3 / 10) (1 / 5)
    let y : Fin 4 → ℝ := ![1, 1, 0, 1]
    let K₀ : Matrix (Fin 4) (Fin 4) ℝ := 0
    R.PosDef ∧ R 0 1 ≠ 0 ∧ (autoCov (H * X_f) R).PosDef ∧
      (∃ L : Matrix (Fin 4) (Fin 4) ℝ,
        L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ IsUnit L ∧ L * Lᵀ = scaledObsCov (Fin 2) R ∧
        enkfAnalysis X_f H R y = enkfExact X_f H R y ∧
        enkfExact X_f H R y = enkfReducedWithFactor X_f H L y) ∧
      cgdEnkfAnalysis X_f H R y K₀ 4 = enkfAnalysis X_f H R y ∧
      senkfAnalysis X_f H R y = senkfMatrixAnalysis X_f H R y ∧
      senkfAnalysis X_f H R y 0 0 ≠ enkfAnalysis X_f H R y 0 0 ∧
      senkfAnalysis X_f H R y ≠ enkfAnalysis X_f H R y := by
  dsimp only
  set X_f : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![1, -1], ![0, 0], ![0, 0], ![1, 1]]
  set H : Matrix (Fin 4) (Fin 4) ℝ := 1
  set R : Matrix (Fin 4) (Fin 4) ℝ := tridiagToeplitz 4 (3 / 10) (1 / 5)
  set y : Fin 4 → ℝ := ![1, 1, 0, 1]
  set K₀ : Matrix (Fin 4) (Fin 4) ℝ := 0
  have hR : R.PosDef := posDef_tridiagToeplitz 4 (by norm_num) (by norm_num)
  have hR01 : R 0 1 ≠ 0 := by
    dsimp only [R]
    rw [tridiagToeplitz_apply]
    norm_num
  have hN : 2 ≤ Fintype.card (Fin 2) := by simp
  have hΨ : (autoCov (H * X_f) R).PosDef := posDef_autoCov hN (H * X_f) R hR
  have hRN : (scaledObsCov (Fin 2) R).PosDef := by
    rw [scaledObsCov_def]
    exact hR.smul (by norm_num)
  obtain ⟨L, hL_tri, hL_diag, hL_unit, hLL⟩ := exists_lowerTriangular_cholesky hRN
  have hcgd : cgdEnkfAnalysis X_f H R y K₀ 4 = enkfAnalysis X_f H R y :=
    (cgdEnkf_exact_of_card_le hN X_f H R hR y K₀ (by simp)).2.2
  have hsenkf : senkfAnalysis X_f H R y = senkfMatrixAnalysis X_f H R y :=
    senkfAnalysis_eq_senkfMatrixAnalysis_of_posDef hN X_f H R hR y
  have hZ : H * X_f = X_f := Matrix.one_mul X_f
  have hmean : ensembleMean X_f = ![0, 0, 0, 1] := by
    ext i; fin_cases i <;>
      simp [ensembleMean_apply, X_f, Fin.sum_univ_two]; norm_num
  have hsenkf00 : senkfAnalysis X_f H R y 0 0 = 1 := by
    rw [senkfAnalysis_apply, hZ, Fin.sum_univ_four]
    have hs0 : senkfGainCol X_f X_f R 0 0 * (y 0 - X_f 0 0) = 0 := by
      simp [X_f, y]
    have hs1 : senkfGainCol X_f X_f R 1 0 * (y 1 - X_f 1 0) = 0 := by
      simp [senkfGainCol_apply, serialCrossCovCol_apply, X_f, Fin.sum_univ_two]
    have hs2 : senkfGainCol X_f X_f R 2 0 * (y 2 - X_f 2 0) = 0 := by
      simp [senkfGainCol_apply, serialCrossCovCol_apply, X_f, Fin.sum_univ_two]
    have hs3 : senkfGainCol X_f X_f R 3 0 * (y 3 - X_f 3 0) = 0 := by
      simp [senkfGainCol_apply, serialCrossCovCol_apply, X_f, Fin.sum_univ_two]
    rw [hs0, hs1, hs2, hs3]
    simp [X_f]
  have hcross0 : ∀ j : Fin 4, crossCov X_f (H * X_f) 0 j = if j = 0 then 2 else 0 := fun j ↦ by
    rw [hZ, crossCov_apply, hmean]
    fin_cases j <;> simp [X_f, Fin.sum_univ_two]; norm_num
  let Ψ_z := autoCov (H * X_f) R
  let v₀ : Fin 4 → ℝ := fun j ↦ (constCols (Fin 2) y - H * X_f) j 0
  let w : Fin 4 → ℝ := Ψ_z⁻¹ *ᵥ v₀
  have hv₀ : v₀ = ![0, 1, 0, 0] := by
    ext j; rw [show v₀ j = y j - X_f j 0 by simp [v₀, constCols_apply, hZ]]
    fin_cases j <;> simp [X_f, y]
  have hΨw : Ψ_z *ᵥ w = ![0, 1, 0, 0] := by
    rw [← hv₀, show w = Ψ_z⁻¹ *ᵥ v₀ from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv Ψ_z (Ψ_z.isUnit_iff_isUnit_det.mp hΨ.isUnit), Matrix.one_mulVec]
  have hw0_ne : w 0 ≠ 0 := by
    intro hw0
    have hr0 := congr_fun hΨw 0
    have hr1 := congr_fun hΨw 1
    have hr2 := congr_fun hΨw 2
    have hr3 := congr_fun hΨw 3
    have hΨ_ent : ∀ a b : Fin 4, Ψ_z a b =
        (if a = 0 ∧ b = 0 then 2 else 0) + tridiagToeplitz 4 (3 / 10) (1 / 5) a b := fun a b ↦ by
      rw [show Ψ_z = autoCov (H * X_f) R from rfl, hZ, autoCov_apply, hmean]
      fin_cases a <;> fin_cases b <;>
        simp [R, X_f, tridiagToeplitz_apply, Fin.sum_univ_two]; norm_num
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hΨ_ent,
      tridiagToeplitz_apply] at hr0 hr1 hr2 hr3
    norm_num at hr0 hr1 hr2 hr3
    linarith
  have henkf00 : enkfAnalysis X_f H R y 0 0 = 1 + 2 * w 0 := by
    rw [enkfAnalysis_apply, enkfGain_def, Matrix.mul_assoc]
    have hprod : (crossCov X_f (H * X_f) *
        ((autoCov (H * X_f) R)⁻¹ * (constCols (Fin 2) y - H * X_f))) 0 0 = 2 * w 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_four, hcross0 0, hcross0 1, hcross0 2, hcross0 3]
      have h0_eq : ((autoCov (H * X_f) R)⁻¹ * (constCols (Fin 2) y - H * X_f)) 0 0 = w 0 := by
        simp [w, v₀, Ψ_z, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      simp [h0_eq]
    rw [hprod]
    simp [X_f]
  have hsep00 : senkfAnalysis X_f H R y 0 0 ≠ enkfAnalysis X_f H R y 0 0 := by
    rw [hsenkf00, henkf00]
    intro heq
    exact hw0_ne (by linarith)
  have hsep : senkfAnalysis X_f H R y ≠ enkfAnalysis X_f H R y := fun h ↦
    hsep00 (congr_fun (congr_fun h 0) 0)
  exact ⟨hR, hR01, hΨ, ⟨L, hL_tri, hL_diag, hL_unit, hLL,
    enkfAnalysis_eq_enkfExact hN X_f H R hR y,
    enkfExact_eq_enkfReducedWithFactor X_f H hL_unit hLL.symm y⟩,
    hcgd, hsenkf, hsep00, hsep⟩

end Witnesses

end Papers.arxiv_2606_19224.EnKF

end
