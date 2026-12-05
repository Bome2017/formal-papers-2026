module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vo Phi Son, Van-Dinh Nguyen,
Nhan Thanh Nguyen, Tuan-Vu Truong, and Symeon Shatzinotas (S. Chatzinotas),
"Performance Analysis and Sensing-Aware Resource Allocation for Full-Duplex
Massive MIMO ISCC Networks", arXiv:2610.10598 (v1),
https://arxiv.org/abs/2610.10598. Original paper copyright (c) 2026 the
author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2610_10598/README.md.
-/

public import Papers.arxiv_2610_10598.SystemModel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Sensing Interference-Plus-Noise Covariance Characterization

This module formalizes Section III-B.1 (Lemma 1) and Appendix C of Vo Phi Son, Van-Dinh Nguyen,
Nhan Thanh Nguyen, Tuan-Vu Truong, and Symeon Shatzinotas (S. Chatzinotas), *Performance Analysis
and Sensing-Aware Resource Allocation for Full-Duplex Massive MIMO ISCC Networks*
(`main_1stSubmission.tex`, `arXiv:2610.10598v1`).

## Main declarations

- **Transmit beamforming covariance matrix**: `radarTransmitCovMatrix`,
  `trace_radarTransmitCovMatrix`, `trace_radarTransmitCovMatrix_of_unit_scaled`.
- **Bochner-integral covariance identities**: `integral_sum_mul_star_sum_eq_sum_integral`,
  `integral_conjTranspose_mul_mul_eq_trace_smul_one`, `nlosSICov_integral_eq`.
- **LoS and Rician RSI covariance analysis**: `losSICovMatrix`,
  `losSICovMatrix_eq_scalar_mul_outer`, `trace_losSICovMatrix`, `ricianWhiteBound_eq`,
  `mulVec_outer_eq_mul_radarTransmitCovMatrix_mul`, `rsiChannelMatrix_mulVec_outer_eq`,
  `ricianSICov_integral_eq`.
- **Single-snapshot and multi-snapshot sensing covariance (Lemma 1)**:
  `singleSnapshotSensingCovMatrix`, `sensingInterfNoiseCovMatrix`,
  `sensingInterfNoiseCovMatrix_eq_smul_one`, `sensingInterfNoiseScalar_pos`,
  `lemma1_bochner_snapshotCov_eq`, `radarSnapshotComponent`, `sum_radarSnapshotComponent_eq`,
  `radarSnapshotInterfNoise_cov_eq`.

## Source correspondence

All declarations live in `namespace Papers.arxiv_2610_10598` and correspond 1-to-1 to
`main_1stSubmission.tex`:
- Section III-B.1 (`\label{LM_lemma1}`, lines 173–185, Eq. (17)):
  `singleSnapshotSensingCovMatrix`, `sensingInterfNoiseCovMatrix`,
  `sensingInterfNoiseCovMatrix_eq_smul_one`, `lemma1_bochner_snapshotCov_eq`.
- Appendix C (`\label{app:proofoflemma1}`, lines 669–696):
  `integral_sum_mul_star_sum_eq_sum_integral`, `radarSnapshotComponent`,
  `sum_radarSnapshotComponent_eq`, `radarSnapshotInterfNoise_cov_eq`
  (`\label{eq:R_in_snapshot_decomposed}`, line 672), `ricianSICov_integral_eq`,
  `integral_conjTranspose_mul_mul_eq_trace_smul_one`, `nlosSICov_integral_eq`,
  `losSICovMatrix`, `losSICovMatrix_eq_scalar_mul_outer`, `trace_losSICovMatrix`,
  `ricianWhiteBound_eq`, `lemma1_bochner_snapshotCov_eq`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_10598

open MeasureTheory
open scoped BigOperators Matrix ComplexConjugate

/-! ### Transmit Beamforming Covariance Matrix and Rank-1 Properties -/

/-- Rank-1 transmit beamforming covariance matrix
$\boldsymbol{R}_w = \boldsymbol{w}\boldsymbol{w}^{\mathtt{H}}$. -/
def radarTransmitCovMatrix {Idx_t : Type*} (w : Idx_t → ℂ) : Matrix Idx_t Idx_t ℂ :=
  fun i j ↦ w i * star (w j)

theorem radarTransmitCovMatrix_def {Idx_t : Type*} (w : Idx_t → ℂ) :
    radarTransmitCovMatrix w = fun i j ↦ w i * star (w j) := by rfl

@[simp]
theorem radarTransmitCovMatrix_apply {Idx_t : Type*} (w : Idx_t → ℂ) (i j : Idx_t) :
    radarTransmitCovMatrix w i j = w i * star (w j) := by rfl

/-- The trace of $\boldsymbol{w}\boldsymbol{w}^{\mathtt{H}}$ equals $\|\boldsymbol{w}\|^2$. -/
theorem trace_radarTransmitCovMatrix {Idx_t : Type*} [Fintype Idx_t] (w : Idx_t → ℂ) :
    (radarTransmitCovMatrix w).trace = ((∑ t : Idx_t, ‖w t‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, radarTransmitCovMatrix_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- For a power-scaled unit-norm beamformer $\boldsymbol{w} = \sqrt{\rho}\,\tilde{\boldsymbol{w}}$
with $\rho \ge 0$ and $\|\tilde{\boldsymbol{w}}\|^2 = 1$, the trace of $\boldsymbol{R}_w$
equals $\rho$. -/
theorem trace_radarTransmitCovMatrix_of_unit_scaled {Idx_t : Type*} [Fintype Idx_t]
    {ρ : ℝ} {w_tilde : Idx_t → ℂ} (hρ : 0 ≤ ρ) (hunit : ∑ t : Idx_t, ‖w_tilde t‖ ^ 2 = 1) :
    (radarTransmitCovMatrix ((Real.sqrt ρ : ℂ) • w_tilde)).trace = (ρ : ℂ) := by
  rw [trace_radarTransmitCovMatrix]
  congr 1
  have hterm : ∀ t : Idx_t,
      ‖((Real.sqrt ρ : ℂ) • w_tilde) t‖ ^ 2 = ρ * ‖w_tilde t‖ ^ 2 := fun t ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg ρ), mul_pow, Real.sq_sqrt hρ]
  simp_rw [hterm, ← Finset.mul_sum, hunit, mul_one]

/-! ### Bochner-Integral Uncorrelated Sum and NLoS Rayleigh Covariance Identities -/

/-- Bochner-integral covariance of a finite sum of pairwise uncorrelated complex random variables
equals the sum of their individual covariances. -/
theorem integral_sum_mul_star_sum_eq_sum_integral
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (f g : ι → Ω → ℂ)
    (hInt : ∀ i j, Integrable (fun ω ↦ f i ω * star (g j ω)) μ)
    (hUncorr : ∀ i j, i ≠ j → ∫ ω, f i ω * star (g j ω) ∂μ = 0) :
    ∫ ω, (∑ i : ι, f i ω) * star (∑ j : ι, g j ω) ∂μ =
      ∑ i : ι, ∫ ω, f i ω * star (g i ω) ∂μ := by
  have hrew : (fun ω ↦ (∑ i : ι, f i ω) * star (∑ j : ι, g j ω)) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, f i ω * star (g j ω) := by
    funext ω
    simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hrew, integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hInt i j))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ (fun j _ ↦ hInt i j), Finset.sum_eq_single i]
  · exact fun j _ hji ↦ hUncorr i j (Ne.symm hji)
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Bochner-integral Rayleigh quadratic-form expectation identity
$\mathbb{E}[\boldsymbol{H}^{\mathtt{H}} \boldsymbol{A} \boldsymbol{H}] =
\mathrm{Tr}(\boldsymbol{A})\boldsymbol{I}$ for a random matrix $\boldsymbol{H}$ with zero-mean
uncorrelated unit-variance entries. -/
theorem integral_conjTranspose_mul_mul_eq_trace_smul_one
    {Ω Idx_t Idx_r : Type*} [MeasurableSpace Ω] [Fintype Idx_t]
    [DecidableEq Idx_t] [DecidableEq Idx_r]
    (μ : Measure Ω) (H : Ω → Matrix Idx_t Idx_r ℂ) (A : Matrix Idx_t Idx_t ℂ)
    (hInt : ∀ i j r₁ r₂, Integrable (fun ω ↦ star (H ω i r₁) * H ω j r₂) μ)
    (hCov : ∀ i j r₁ r₂,
      ∫ ω, star (H ω i r₁) * H ω j r₂ ∂μ = if i = j ∧ r₁ = r₂ then 1 else 0)
    (r₁ r₂ : Idx_r) :
    ∫ ω, ((H ω)ᴴ * A * H ω) r₁ r₂ ∂μ = A.trace * (1 : Matrix Idx_r Idx_r ℂ) r₁ r₂ := by
  have hrew : (fun ω ↦ ((H ω)ᴴ * A * H ω) r₁ r₂) =
      fun ω ↦ ∑ j : Idx_t, ∑ i : Idx_t, A i j * (star (H ω i r₁) * H ω j r₂) := by
    funext ω
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrew, integral_finsetSum _ (fun j _ ↦
    integrable_finsetSum _ (fun i _ ↦ (hInt i j r₁ r₂).const_mul (A i j)))]
  have hinner : ∀ j : Idx_t,
      ∫ ω, (∑ i : Idx_t, A i j * (star (H ω i r₁) * H ω j r₂)) ∂μ =
        if r₁ = r₂ then A j j else 0 := fun j ↦ by
    rw [integral_finsetSum _ (fun i _ ↦ (hInt i j r₁ r₂).const_mul (A i j))]
    simp_rw [integral_const_mul, hCov]
    by_cases hr : r₁ = r₂
    · subst hr; simp
    · simp [hr]
  simp_rw [hinner]
  by_cases hr : r₁ = r₂
  · subst hr; simp [Matrix.trace, Matrix.diag]
  · simp [hr, Matrix.one_apply_ne hr]

/-- Bochner-integral covariance of the scattered NLoS self-interference component:
$\mathbb{E}[(\boldsymbol{G}_{\mathtt{SI}}^{\mathtt{NLoS}})^{\mathtt{H}}
\boldsymbol{w}\boldsymbol{w}^{\mathtt{H}} \boldsymbol{G}_{\mathtt{SI}}^{\mathtt{NLoS}}] =
\|\boldsymbol{w}\|^2 \boldsymbol{I}_{N_{\mathtt{r}}}$. -/
theorem nlosSICov_integral_eq
    {Ω Idx_t Idx_r : Type*} [MeasurableSpace Ω] [Fintype Idx_t]
    [DecidableEq Idx_t] [DecidableEq Idx_r]
    (μ : Measure Ω) (H : Ω → Matrix Idx_t Idx_r ℂ) (w : Idx_t → ℂ)
    (hInt : ∀ i j r₁ r₂, Integrable (fun ω ↦ star (H ω i r₁) * H ω j r₂) μ)
    (hCov : ∀ i j r₁ r₂,
      ∫ ω, star (H ω i r₁) * H ω j r₂ ∂μ = if i = j ∧ r₁ = r₂ then 1 else 0)
    (r₁ r₂ : Idx_r) :
    ∫ ω, ((H ω)ᴴ * radarTransmitCovMatrix w * H ω) r₁ r₂ ∂μ =
      ((∑ t : Idx_t, ‖w t‖ ^ 2 : ℝ) : ℂ) * (1 : Matrix Idx_r Idx_r ℂ) r₁ r₂ := by
  rw [integral_conjTranspose_mul_mul_eq_trace_smul_one μ H (radarTransmitCovMatrix w)
    hInt hCov r₁ r₂, trace_radarTransmitCovMatrix]

/-- Specialization of the NLoS self-interference covariance identity to a power-scaled unit-norm
beamformer $\boldsymbol{w} = \sqrt{\rho}\,\tilde{\boldsymbol{w}}$. -/
theorem nlosSICov_integral_eq_of_unit_scaled
    {Ω Idx_t Idx_r : Type*} [MeasurableSpace Ω] [Fintype Idx_t]
    [DecidableEq Idx_t] [DecidableEq Idx_r]
    (μ : Measure Ω) (H : Ω → Matrix Idx_t Idx_r ℂ) {ρ : ℝ} (w_tilde : Idx_t → ℂ)
    (hρ : 0 ≤ ρ) (hunit : ∑ t : Idx_t, ‖w_tilde t‖ ^ 2 = 1)
    (hInt : ∀ i j r₁ r₂, Integrable (fun ω ↦ star (H ω i r₁) * H ω j r₂) μ)
    (hCov : ∀ i j r₁ r₂,
      ∫ ω, star (H ω i r₁) * H ω j r₂ ∂μ = if i = j ∧ r₁ = r₂ then 1 else 0)
    (r₁ r₂ : Idx_r) :
    ∫ ω, ((H ω)ᴴ * radarTransmitCovMatrix ((Real.sqrt ρ : ℂ) • w_tilde) * H ω) r₁ r₂ ∂μ =
      (ρ : ℂ) * (1 : Matrix Idx_r Idx_r ℂ) r₁ r₂ := by
  rw [integral_conjTranspose_mul_mul_eq_trace_smul_one μ H _ hInt hCov r₁ r₂,
    trace_radarTransmitCovMatrix_of_unit_scaled hρ hunit]

/-! ### Exact LoS RSI Outer-Product Identity and Rician RSI Decomposition -/

/-- Exact deterministic LoS self-interference covariance matrix
$(\boldsymbol{G}_{\mathtt{SI}}^{\mathtt{LoS}})^{\mathtt{H}}
\boldsymbol{w}\boldsymbol{w}^{\mathtt{H}} \boldsymbol{G}_{\mathtt{SI}}^{\mathtt{LoS}}$. -/
noncomputable def losSICovMatrix (N_rh N_rv N_th N_tv : ℕ) (θ_SI φ_SI : ℝ)
    (w : Fin N_th × Fin N_tv → ℂ) :
    Matrix (Fin N_rh × Fin N_rv) (Fin N_rh × Fin N_rv) ℂ :=
  (targetResponseMatrix N_th N_tv N_rh N_rv θ_SI φ_SI)ᴴ *
    radarTransmitCovMatrix w *
    targetResponseMatrix N_th N_tv N_rh N_rv θ_SI φ_SI

theorem losSICovMatrix_def (N_rh N_rv N_th N_tv : ℕ) (θ_SI φ_SI : ℝ)
    (w : Fin N_th × Fin N_tv → ℂ) :
    losSICovMatrix N_rh N_rv N_th N_tv θ_SI φ_SI w =
      (targetResponseMatrix N_th N_tv N_rh N_rv θ_SI φ_SI)ᴴ *
        radarTransmitCovMatrix w *
        targetResponseMatrix N_th N_tv N_rh N_rv θ_SI φ_SI := by rfl

/-- Exact rank-1 outer-product identity for the deterministic LoS self-interference covariance:
$(\boldsymbol{G}_{\mathtt{SI}}^{\mathtt{LoS}})^{\mathtt{H}}
\boldsymbol{w}\boldsymbol{w}^{\mathtt{H}} \boldsymbol{G}_{\mathtt{SI}}^{\mathtt{LoS}} =
|\boldsymbol{a}_{\mathtt{t}}^{\mathtt{H}}\boldsymbol{w}|^2
\boldsymbol{a}_{\mathtt{r}}\boldsymbol{a}_{\mathtt{r}}^{\mathtt{H}}$. -/
theorem losSICovMatrix_eq_scalar_mul_outer (N_rh N_rv N_th N_tv : ℕ) (θ_SI φ_SI : ℝ)
    (w : Fin N_th × Fin N_tv → ℂ) (r₁ r₂ : Fin N_rh × Fin N_rv) :
    losSICovMatrix N_rh N_rv N_th N_tv θ_SI φ_SI w r₁ r₂ =
      ((‖∑ t, star (upaSteeringVec N_th N_tv θ_SI φ_SI t) * w t‖ ^ 2 : ℝ) : ℂ) *
        (upaSteeringVec N_rh N_rv θ_SI φ_SI r₁ *
          star (upaSteeringVec N_rh N_rv θ_SI φ_SI r₂)) := by
  rw [losSICovMatrix_def]
  set z : ℂ := ∑ t, star (upaSteeringVec N_th N_tv θ_SI φ_SI t) * w t
  have hnorm : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hstar : star z = ∑ t, upaSteeringVec N_th N_tv θ_SI φ_SI t * star (w t) := by
    simp only [z, star_sum, star_mul, star_star]
    exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
  rw [hnorm]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, targetResponseMatrix_apply,
    radarTransmitCovMatrix_apply, star_mul, star_star]
  have hsum :
      ∑ t₂, (∑ t₁, upaSteeringVec N_rh N_rv θ_SI φ_SI r₁ *
          star (upaSteeringVec N_th N_tv θ_SI φ_SI t₁) * (w t₁ * star (w t₂))) *
          (upaSteeringVec N_th N_tv θ_SI φ_SI t₂ *
            star (upaSteeringVec N_rh N_rv θ_SI φ_SI r₂)) =
        ∑ t₂, z * (upaSteeringVec N_th N_tv θ_SI φ_SI t₂ * star (w t₂)) *
          (upaSteeringVec N_rh N_rv θ_SI φ_SI r₁ *
            star (upaSteeringVec N_rh N_rv θ_SI φ_SI r₂)) := by
    refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
    simp only [z, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t₁ _ ↦ by ring
  rw [hsum, ← Finset.sum_mul, ← Finset.mul_sum, hstar]

/-- Trace of the deterministic LoS self-interference covariance matrix equals
$N_{\mathtt{rh}} N_{\mathtt{rv}} |\boldsymbol{a}_{\mathtt{t}}^{\mathtt{H}}\boldsymbol{w}|^2$. -/
theorem trace_losSICovMatrix (N_rh N_rv N_th N_tv : ℕ) (θ_SI φ_SI : ℝ)
    (w : Fin N_th × Fin N_tv → ℂ) :
    (losSICovMatrix N_rh N_rv N_th N_tv θ_SI φ_SI w).trace =
      (((N_rh * N_rv : ℝ) *
        ‖∑ t, star (upaSteeringVec N_th N_tv θ_SI φ_SI t) * w t‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, losSICovMatrix_eq_scalar_mul_outer]
  have hdiag : ∀ r : Fin N_rh × Fin N_rv,
      upaSteeringVec N_rh N_rv θ_SI φ_SI r * star (upaSteeringVec N_rh N_rv θ_SI φ_SI r) = 1 :=
    fun r ↦ by rw [mul_comm, star_mul_self_upaSteeringVec_apply]
  simp only [hdiag, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Complex.ofReal_mul, Complex.ofReal_natCast]

/-- Scalar combination identity for the spatially-white Rician self-interference power bound:
the LoS and NLoS Rician weights sum to $\chi_{\mathtt{SI}}\rho$. -/
theorem ricianWhiteBound_eq {χ_SI ρ κ_SI : ℝ} (hκ : 0 ≤ κ_SI) :
    χ_SI * ρ * (κ_SI / (κ_SI + 1)) + χ_SI * ρ * (1 / (κ_SI + 1)) = χ_SI * ρ := by
  have hden : κ_SI + 1 ≠ 0 := by linarith
  field_simp [hden]

/-- Outer-product matrix identity relating the conjugate-transpose matrix-vector product to the
rank-1 transmit covariance matrix:
$(\boldsymbol{G}^{\mathtt{H}}\boldsymbol{w})(\boldsymbol{G}^{\mathtt{H}}\boldsymbol{w})^{\mathtt{H}}
= \boldsymbol{G}^{\mathtt{H}}(\boldsymbol{w}\boldsymbol{w}^{\mathtt{H}})\boldsymbol{G}$. -/
theorem mulVec_outer_eq_mul_radarTransmitCovMatrix_mul
    {Idx_r Idx_t : Type*} [Fintype Idx_t]
    (G : Matrix Idx_t Idx_r ℂ) (w : Idx_t → ℂ) (r₁ r₂ : Idx_r) :
    (Gᴴ.mulVec w) r₁ * star ((Gᴴ.mulVec w) r₂) =
      (Gᴴ * radarTransmitCovMatrix w * G) r₁ r₂ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
    radarTransmitCovMatrix_apply, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Outer-product identity for the residual self-interference channel matrix
$\boldsymbol{H}_{\mathtt{SI}} = \sqrt{\chi_{\mathtt{SI}}}\boldsymbol{G}_{\mathtt{SI}}^{\mathtt{H}}$
when $\chi_{\mathtt{SI}} \ge 0$. -/
theorem rsiChannelMatrix_mulVec_outer_eq
    {Idx_r Idx_t : Type*} [Fintype Idx_t]
    {χ_SI : ℝ} (hχ : 0 ≤ χ_SI) (G_SI : Matrix Idx_t Idx_r ℂ) (w : Idx_t → ℂ) (r₁ r₂ : Idx_r) :
    ((rsiChannelMatrix χ_SI G_SI).mulVec w) r₁ *
        star (((rsiChannelMatrix χ_SI G_SI).mulVec w) r₂) =
      (χ_SI : ℂ) * (G_SIᴴ * radarTransmitCovMatrix w * G_SI) r₁ r₂ := by
  rw [rsiChannelMatrix_def, Matrix.smul_mulVec]
  have hstar : star (Real.sqrt χ_SI : ℂ) = (Real.sqrt χ_SI : ℂ) := by simp
  have hsq : (Real.sqrt χ_SI : ℂ) * (Real.sqrt χ_SI : ℂ) = (χ_SI : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hχ]
  simp only [Pi.smul_apply, smul_eq_mul, star_mul, hstar]
  rw [← mulVec_outer_eq_mul_radarTransmitCovMatrix_mul, ← hsq]
  ring

/-- Exact Bochner-integral Rician RSI covariance decomposition into deterministic LoS and
spatially-white scattered NLoS components under a probability measure. -/
theorem ricianSICov_integral_eq
    {Ω Idx_t Idx_r : Type*} [MeasurableSpace Ω] [Fintype Idx_t]
    [DecidableEq Idx_t] [DecidableEq Idx_r]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {χ_SI κ_SI : ℝ} (hχ : 0 ≤ χ_SI) (hκ : 0 ≤ κ_SI)
    (G_LoS : Matrix Idx_t Idx_r ℂ) (G_NLoS : Ω → Matrix Idx_t Idx_r ℂ) (w : Idx_t → ℂ)
    (hInt1 : ∀ i r, Integrable (fun ω ↦ G_NLoS ω i r) μ)
    (hMean : ∀ i r, ∫ ω, G_NLoS ω i r ∂μ = 0)
    (hInt2 : ∀ i j r₁ r₂, Integrable (fun ω ↦ star (G_NLoS ω i r₁) * G_NLoS ω j r₂) μ)
    (hCov : ∀ i j r₁ r₂,
      ∫ ω, star (G_NLoS ω i r₁) * G_NLoS ω j r₂ ∂μ = if i = j ∧ r₁ = r₂ then 1 else 0)
    (r₁ r₂ : Idx_r) :
    ∫ ω, ((rsiChannelMatrix χ_SI (ricianSIFadingMatrix κ_SI G_LoS (G_NLoS ω))).mulVec w r₁ *
        star ((rsiChannelMatrix χ_SI
          (ricianSIFadingMatrix κ_SI G_LoS (G_NLoS ω))).mulVec w r₂)) ∂μ =
      ((χ_SI * (κ_SI / (κ_SI + 1)) : ℝ) : ℂ) * (G_LoSᴴ * radarTransmitCovMatrix w * G_LoS) r₁ r₂ +
      ((χ_SI * (1 / (κ_SI + 1)) * (∑ t : Idx_t, ‖w t‖ ^ 2) : ℝ) : ℂ) *
        (1 : Matrix Idx_r Idx_r ℂ) r₁ r₂ := by
  set c₁ : ℂ := (Real.sqrt (κ_SI / (κ_SI + 1)) : ℂ)
  set c₂ : ℂ := (Real.sqrt (1 / (κ_SI + 1)) : ℂ)
  set Rw : Matrix Idx_t Idx_t ℂ := radarTransmitCovMatrix w
  have hden : 0 ≤ κ_SI + 1 := by linarith
  have hc₁_sq : c₁ * c₁ = ((κ_SI / (κ_SI + 1) : ℝ) : ℂ) := by
    simp only [c₁, ← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg hκ hden)]
  have hc₂_sq : c₂ * c₂ = ((1 / (κ_SI + 1) : ℝ) : ℂ) := by
    simp only [c₂, ← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg zero_le_one hden)]
  have hstar_c₁ : star c₁ = c₁ := by simp [c₁]
  have hstar_c₂ : star c₂ = c₂ := by simp [c₂]
  let f₀ : Ω → ℂ := fun _ ↦ c₁ * c₁ * (G_LoSᴴ * Rw * G_LoS) r₁ r₂
  let f₁ : Ω → ℂ := fun ω ↦ c₁ * c₂ * (G_LoSᴴ * Rw * G_NLoS ω) r₁ r₂
  let f₂ : Ω → ℂ := fun ω ↦ c₂ * c₁ * ((G_NLoS ω)ᴴ * Rw * G_LoS) r₁ r₂
  let f₃ : Ω → ℂ := fun ω ↦ c₂ * c₂ * ((G_NLoS ω)ᴴ * Rw * G_NLoS ω) r₁ r₂
  have hexpand : ∀ ω,
      ((rsiChannelMatrix χ_SI (ricianSIFadingMatrix κ_SI G_LoS (G_NLoS ω))).mulVec w r₁ *
        star ((rsiChannelMatrix χ_SI
          (ricianSIFadingMatrix κ_SI G_LoS (G_NLoS ω))).mulVec w r₂)) =
      (χ_SI : ℂ) * (((f₀ ω + f₁ ω) + f₂ ω) + f₃ ω) := fun ω ↦ by
    rw [rsiChannelMatrix_mulVec_outer_eq hχ, ricianSIFadingMatrix_def]
    change (χ_SI : ℂ) * ((c₁ • G_LoS + c₂ • G_NLoS ω)ᴴ * Rw * (c₁ • G_LoS + c₂ • G_NLoS ω)) r₁ r₂ =
      _
    congr 1
    simp only [f₀, f₁, f₂, f₃, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hstar_c₁,
      hstar_c₂, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  have h12_eq : (fun ω ↦ (G_LoSᴴ * Rw * G_NLoS ω) r₁ r₂) =
      fun ω ↦ ∑ j : Idx_t, (G_LoSᴴ * Rw) r₁ j * G_NLoS ω j r₂ := by
    funext ω; simp [Matrix.mul_apply]
  have h21_eq : (fun ω ↦ ((G_NLoS ω)ᴴ * Rw * G_LoS) r₁ r₂) =
      fun ω ↦ ∑ i : Idx_t, (Rw * G_LoS) i r₂ * star (G_NLoS ω i r₁) := by
    funext ω; rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hIntStar : ∀ i, Integrable (fun ω ↦ star (G_NLoS ω i r₁)) μ := fun i ↦
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (hInt1 i r₁)
  have hi₀ : Integrable f₀ μ := integrable_const _
  have hi₁ : Integrable f₁ μ :=
    (h12_eq ▸ integrable_finsetSum _ fun j _ ↦ (hInt1 j r₂).const_mul _).const_mul _
  have hi₂ : Integrable f₂ μ :=
    (h21_eq ▸ integrable_finsetSum _ fun i _ ↦ (hIntStar i).const_mul _).const_mul _
  have hi₃ : Integrable f₃ μ := by
    have h : (fun ω ↦ ((G_NLoS ω)ᴴ * Rw * G_NLoS ω) r₁ r₂) =
        fun ω ↦ ∑ j : Idx_t, ∑ i : Idx_t, Rw i j * (star (G_NLoS ω i r₁) * G_NLoS ω j r₂) := by
      funext ω; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    exact (h ▸ integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun i _ ↦ (hInt2 i j r₁ r₂).const_mul _).const_mul _
  have hzero₁ : ∫ ω, f₁ ω ∂μ = 0 := by
    dsimp only [f₁]
    rw [integral_const_mul, h12_eq, integral_finsetSum _ fun j _ ↦ (hInt1 j r₂).const_mul _]
    simp_rw [integral_const_mul, hMean, mul_zero, Finset.sum_const_zero, mul_zero]
  have hzero₂ : ∫ ω, f₂ ω ∂μ = 0 := by
    dsimp only [f₂]
    rw [integral_const_mul, h21_eq, integral_finsetSum _ fun i _ ↦ (hIntStar i).const_mul _]
    have hstarMean : ∀ i, ∫ ω, star (G_NLoS ω i r₁) ∂μ = 0 := fun i ↦ by
      have h := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (hInt1 i r₁)
      simpa [hMean i r₁] using h
    simp_rw [integral_const_mul, hstarMean, mul_zero, Finset.sum_const_zero, mul_zero]
  have hi₀₁ : Integrable (fun ω ↦ f₀ ω + f₁ ω) μ := hi₀.add hi₁
  have hi₀₁₂ : Integrable (fun ω ↦ f₀ ω + f₁ ω + f₂ ω) μ := hi₀₁.add hi₂
  simp_rw [hexpand, integral_const_mul]
  rw [integral_add hi₀₁₂ hi₃, integral_add hi₀₁ hi₂, integral_add hi₀ hi₁,
    hzero₁, hzero₂, add_zero, add_zero]
  simp only [f₀, f₃, Rw, integral_const, probReal_univ, one_smul, integral_const_mul,
    nlosSICov_integral_eq μ G_NLoS w hInt2 hCov r₁ r₂, hc₁_sq, hc₂_sq]
  push_cast
  ring

/-! ### Single-Snapshot and Multi-Snapshot Kronecker Sensing Covariance Matrix -/

/-- Equivalent single-snapshot sensing interference-plus-noise covariance matrix
$\boldsymbol{R}_{\mathtt{in}}(l) =
\left(I^{\mathtt{up}}(\boldsymbol{p}) + \sigma_{\mathtt{rad}}^2(\rho)\right)
\boldsymbol{I}_{N_{\mathtt{r}}}$. -/
def singleSnapshotSensingCovMatrix {Idx_r : Type*} [DecidableEq Idx_r]
    {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (p_MEC β_MEC : K_MEC → ℝ) (p_com β_com : K_com → ℝ) (χ_SI σ_c_sq ρ : ℝ) :
    Matrix Idx_r Idx_r ℂ :=
  ((uplinkSensingInterf p_MEC β_MEC p_com β_com + radarEffNoiseVar χ_SI σ_c_sq ρ : ℝ) : ℂ) •
    (1 : Matrix Idx_r Idx_r ℂ)

theorem singleSnapshotSensingCovMatrix_def {Idx_r : Type*} [DecidableEq Idx_r]
    {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (p_MEC β_MEC : K_MEC → ℝ) (p_com β_com : K_com → ℝ) (χ_SI σ_c_sq ρ : ℝ) :
    singleSnapshotSensingCovMatrix (Idx_r := Idx_r) p_MEC β_MEC p_com β_com χ_SI σ_c_sq ρ =
      ((uplinkSensingInterf p_MEC β_MEC p_com β_com + radarEffNoiseVar χ_SI σ_c_sq ρ : ℝ) : ℂ) •
        (1 : Matrix Idx_r Idx_r ℂ) := by rfl

@[simp]
theorem singleSnapshotSensingCovMatrix_apply {Idx_r : Type*} [DecidableEq Idx_r]
    {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (p_MEC β_MEC : K_MEC → ℝ) (p_com β_com : K_com → ℝ) (χ_SI σ_c_sq ρ : ℝ)
    (r₁ r₂ : Idx_r) :
    singleSnapshotSensingCovMatrix p_MEC β_MEC p_com β_com χ_SI σ_c_sq ρ r₁ r₂ =
      ((uplinkSensingInterf p_MEC β_MEC p_com β_com + radarEffNoiseVar χ_SI σ_c_sq ρ : ℝ) : ℂ) *
        (1 : Matrix Idx_r Idx_r ℂ) r₁ r₂ := by rfl

/-- Multi-snapshot Kronecker sensing interference-plus-noise covariance matrix
$\boldsymbol{R}_{\mathtt{in}} = \boldsymbol{I}_L \otimes \boldsymbol{R}_{\mathtt{in}}(l)$. -/
def sensingInterfNoiseCovMatrix {Idx_L Idx_r : Type*} [DecidableEq Idx_L] [DecidableEq Idx_r]
    {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (p_MEC β_MEC : K_MEC → ℝ) (p_com β_com : K_com → ℝ) (χ_SI σ_c_sq ρ : ℝ) :
    Matrix (Idx_L × Idx_r) (Idx_L × Idx_r) ℂ :=
  Matrix.kroneckerMap (· * ·) (1 : Matrix Idx_L Idx_L ℂ)
    (singleSnapshotSensingCovMatrix p_MEC β_MEC p_com β_com χ_SI σ_c_sq ρ)

theorem sensingInterfNoiseCovMatrix_def {Idx_L Idx_r : Type*} [DecidableEq Idx_L]
    [DecidableEq Idx_r] {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (p_MEC β_MEC : K_MEC → ℝ) (p_com β_com : K_com → ℝ) (χ_SI σ_c_sq ρ : ℝ) :
    sensingInterfNoiseCovMatrix (Idx_L := Idx_L) (Idx_r := Idx_r)
        p_MEC β_MEC p_com β_com χ_SI σ_c_sq ρ =
      Matrix.kroneckerMap (· * ·) (1 : Matrix Idx_L Idx_L ℂ)
        (singleSnapshotSensingCovMatrix p_MEC β_MEC p_com β_com χ_SI σ_c_sq ρ) := by rfl

/-- The multi-snapshot Kronecker sensing interference-plus-noise covariance matrix simplifies to
a scaled identity matrix
$\left(I^{\mathtt{up}}(\boldsymbol{p}) + \sigma_{\mathtt{rad}}^2(\rho)\right)
\boldsymbol{I}_{N_{\mathtt{r}} L}$. -/
theorem sensingInterfNoiseCovMatrix_eq_smul_one
    {Idx_L Idx_r : Type*} [DecidableEq Idx_L] [DecidableEq Idx_r]
    {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (p_MEC β_MEC : K_MEC → ℝ) (p_com β_com : K_com → ℝ) (χ_SI σ_c_sq ρ : ℝ) :
    sensingInterfNoiseCovMatrix (Idx_L := Idx_L) (Idx_r := Idx_r)
        p_MEC β_MEC p_com β_com χ_SI σ_c_sq ρ =
      ((uplinkSensingInterf p_MEC β_MEC p_com β_com + radarEffNoiseVar χ_SI σ_c_sq ρ : ℝ) : ℂ) •
        (1 : Matrix (Idx_L × Idx_r) (Idx_L × Idx_r) ℂ) := by
  ext ⟨l₁, r₁⟩ ⟨l₂, r₂⟩
  rw [sensingInterfNoiseCovMatrix_def, Matrix.kroneckerMap_apply,
    singleSnapshotSensingCovMatrix_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Prod.mk.injEq]
  by_cases hl : l₁ = l₂ <;> by_cases hr : r₁ = r₂ <;> simp [hl, hr]

/-- Positivity of the aggregate sensing interference-plus-noise variance scalar
$I^{\mathtt{up}}(\boldsymbol{p}) + \sigma_{\mathtt{rad}}^2(\rho) > 0$. -/
theorem sensingInterfNoiseScalar_pos
    {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    {p_MEC β_MEC : K_MEC → ℝ} {p_com β_com : K_com → ℝ} {χ_SI σ_c_sq ρ : ℝ}
    (hp_MEC : ∀ k, 0 ≤ p_MEC k) (hβ_MEC : ∀ k, 0 ≤ β_MEC k)
    (hp_com : ∀ k', 0 ≤ p_com k') (hβ_com : ∀ k', 0 ≤ β_com k')
    (hχ : 0 ≤ χ_SI) (hσ : 0 < σ_c_sq) (hρ : 0 ≤ ρ) :
    0 < uplinkSensingInterf p_MEC β_MEC p_com β_com + radarEffNoiseVar χ_SI σ_c_sq ρ :=
  add_pos_of_nonneg_of_pos
    (uplinkSensingInterf_nonneg hp_MEC hβ_MEC hp_com hβ_com)
    (radarEffNoiseVar_pos hχ hσ hρ)

/-- Aggregate Bochner-integral single-snapshot and multi-snapshot Kronecker covariance
characterization under spatially-white LoS RSI upper-bounding: combining the MEC uplink,
conventional communication uplink, Rician RSI (white LoS bound plus scattered NLoS Bochner
integral), and AWGN terms yields `singleSnapshotSensingCovMatrix`, and its Kronecker product
with $\boldsymbol{I}_L$ equals
$(I^{\mathtt{up}}(\boldsymbol{p}) + \sigma_{\mathtt{rad}}^2(\rho))\boldsymbol{I}_{N_{\mathtt{r}}L}$.
-/
theorem lemma1_bochner_snapshotCov_eq
    {Ω Idx_L Idx_r Idx_t K_MEC K_com : Type*} [MeasurableSpace Ω] [Fintype Idx_t]
    [Fintype K_MEC] [Fintype K_com] [DecidableEq Idx_L] [DecidableEq Idx_r] [DecidableEq Idx_t]
    (μ : Measure Ω)
    (h_MEC : Ω → K_MEC → Idx_r → ℂ) (p_MEC β_MEC : K_MEC → ℝ)
    (h_com : Ω → K_com → Idx_r → ℂ) (p_com β_com : K_com → ℝ)
    (G_NLoS : Ω → Matrix Idx_t Idx_r ℂ) (w : Idx_t → ℂ) (n_c : Ω → Idx_r → ℂ)
    {χ_SI κ_SI σ_c_sq ρ : ℝ}
    (hκ : 0 ≤ κ_SI) (hw : ∑ t : Idx_t, ‖w t‖ ^ 2 = ρ)
    (hMEC_cov : ∀ k r₁ r₂,
      ∫ ω, h_MEC ω k r₁ * star (h_MEC ω k r₂) ∂μ =
        (β_MEC k : ℂ) * (1 : Matrix Idx_r Idx_r ℂ) r₁ r₂)
    (hcom_cov : ∀ k' r₁ r₂,
      ∫ ω, h_com ω k' r₁ * star (h_com ω k' r₂) ∂μ =
        (β_com k' : ℂ) * (1 : Matrix Idx_r Idx_r ℂ) r₁ r₂)
    (hNLoS_int : ∀ i j r₁ r₂, Integrable (fun ω ↦ star (G_NLoS ω i r₁) * G_NLoS ω j r₂) μ)
    (hNLoS_cov : ∀ i j r₁ r₂,
      ∫ ω, star (G_NLoS ω i r₁) * G_NLoS ω j r₂ ∂μ = if i = j ∧ r₁ = r₂ then 1 else 0)
    (hNoise_cov : ∀ r₁ r₂,
      ∫ ω, n_c ω r₁ * star (n_c ω r₂) ∂μ = (σ_c_sq : ℂ) * (1 : Matrix Idx_r Idx_r ℂ) r₁ r₂) :
    let R_snap : Matrix Idx_r Idx_r ℂ := fun r₁ r₂ ↦
      (∑ k : K_MEC, (p_MEC k : ℂ) * ∫ ω, h_MEC ω k r₁ * star (h_MEC ω k r₂) ∂μ) +
      (∑ k' : K_com, (p_com k' : ℂ) * ∫ ω, h_com ω k' r₁ * star (h_com ω k' r₂) ∂μ) +
      (((χ_SI * ρ * (κ_SI / (κ_SI + 1)) : ℝ) : ℂ) * (1 : Matrix Idx_r Idx_r ℂ) r₁ r₂ +
        ((χ_SI * (1 / (κ_SI + 1)) : ℝ) : ℂ) *
          ∫ ω, ((G_NLoS ω)ᴴ * radarTransmitCovMatrix w * G_NLoS ω) r₁ r₂ ∂μ) +
      ∫ ω, n_c ω r₁ * star (n_c ω r₂) ∂μ
    R_snap = singleSnapshotSensingCovMatrix p_MEC β_MEC p_com β_com χ_SI σ_c_sq ρ ∧
    Matrix.kroneckerMap (· * ·) (1 : Matrix Idx_L Idx_L ℂ) R_snap =
      ((uplinkSensingInterf p_MEC β_MEC p_com β_com +
        radarEffNoiseVar χ_SI σ_c_sq ρ : ℝ) : ℂ) •
        (1 : Matrix (Idx_L × Idx_r) (Idx_L × Idx_r) ℂ) := by
  intro R_snap
  have hsnap :
      R_snap = singleSnapshotSensingCovMatrix p_MEC β_MEC p_com β_com χ_SI σ_c_sq ρ := by
    ext r₁ r₂
    dsimp only [R_snap]
    simp_rw [hMEC_cov, hcom_cov, hNoise_cov,
      nlosSICov_integral_eq μ G_NLoS w hNLoS_int hNLoS_cov, hw]
    rw [singleSnapshotSensingCovMatrix_apply, uplinkSensingInterf_def, radarEffNoiseVar_def]
    have hSI := congrArg (fun x : ℝ ↦ (x : ℂ)) (ricianWhiteBound_eq (χ_SI := χ_SI) (ρ := ρ) hκ)
    simp only [← mul_assoc, ← Finset.sum_mul, Complex.ofReal_add, Complex.ofReal_sum,
      Complex.ofReal_mul] at hSI ⊢
    linear_combination hSI * (1 : Matrix Idx_r Idx_r ℂ) r₁ r₂
  refine ⟨hsnap, ?_⟩
  rw [hsnap, ← sensingInterfNoiseCovMatrix_def, sensingInterfNoiseCovMatrix_eq_smul_one]

/-- Individual additive component of the instantaneous radar interference-plus-noise vector
$\boldsymbol{n}_{\mathtt{eq}}(l)$, indexed over
$(K_{\mathtt{MEC}} \oplus K_{\mathtt{com}}) \oplus \mathrm{Fin}\,2$: `Sum.inl (Sum.inl k)` is
MEC user $k$, `Sum.inl (Sum.inr k')` is communication user $k'$, `Sum.inr 0` is residual
self-interference, and `Sum.inr 1` is receiver AWGN. -/
noncomputable def radarSnapshotComponent
    {Idx_r Idx_t K_MEC K_com : Type*} [Fintype Idx_t]
    (h_MEC : K_MEC → Idx_r → ℂ) (p_MEC : K_MEC → ℝ) (s_MEC : K_MEC → ℂ)
    (h_com : K_com → Idx_r → ℂ) (p_com : K_com → ℝ) (s_com : K_com → ℂ)
    (H_SI : Matrix Idx_r Idx_t ℂ) (w : Idx_t → ℂ) (s_rad : ℂ) (n_c : Idx_r → ℂ) :
    (K_MEC ⊕ K_com) ⊕ Fin 2 → Idx_r → ℂ
  | Sum.inl (Sum.inl k) => ((Real.sqrt (p_MEC k) : ℂ) * s_MEC k) • h_MEC k
  | Sum.inl (Sum.inr k') => ((Real.sqrt (p_com k') : ℂ) * s_com k') • h_com k'
  | Sum.inr 0 => s_rad • H_SI.mulVec w
  | Sum.inr 1 => n_c

@[simp]
theorem radarSnapshotComponent_mec {Idx_r Idx_t K_MEC K_com : Type*} [Fintype Idx_t]
    (h_MEC : K_MEC → Idx_r → ℂ) (p_MEC : K_MEC → ℝ) (s_MEC : K_MEC → ℂ)
    (h_com : K_com → Idx_r → ℂ) (p_com : K_com → ℝ) (s_com : K_com → ℂ)
    (H_SI : Matrix Idx_r Idx_t ℂ) (w : Idx_t → ℂ) (s_rad : ℂ) (n_c : Idx_r → ℂ)
    (k : K_MEC) (r : Idx_r) :
    radarSnapshotComponent h_MEC p_MEC s_MEC h_com p_com s_com H_SI w s_rad n_c
        (Sum.inl (Sum.inl k)) r =
      (Real.sqrt (p_MEC k) : ℂ) * s_MEC k * h_MEC k r := by
  rfl

@[simp]
theorem radarSnapshotComponent_com {Idx_r Idx_t K_MEC K_com : Type*} [Fintype Idx_t]
    (h_MEC : K_MEC → Idx_r → ℂ) (p_MEC : K_MEC → ℝ) (s_MEC : K_MEC → ℂ)
    (h_com : K_com → Idx_r → ℂ) (p_com : K_com → ℝ) (s_com : K_com → ℂ)
    (H_SI : Matrix Idx_r Idx_t ℂ) (w : Idx_t → ℂ) (s_rad : ℂ) (n_c : Idx_r → ℂ)
    (k' : K_com) (r : Idx_r) :
    radarSnapshotComponent h_MEC p_MEC s_MEC h_com p_com s_com H_SI w s_rad n_c
        (Sum.inl (Sum.inr k')) r =
      (Real.sqrt (p_com k') : ℂ) * s_com k' * h_com k' r := by
  rfl

@[simp]
theorem radarSnapshotComponent_si {Idx_r Idx_t K_MEC K_com : Type*} [Fintype Idx_t]
    (h_MEC : K_MEC → Idx_r → ℂ) (p_MEC : K_MEC → ℝ) (s_MEC : K_MEC → ℂ)
    (h_com : K_com → Idx_r → ℂ) (p_com : K_com → ℝ) (s_com : K_com → ℂ)
    (H_SI : Matrix Idx_r Idx_t ℂ) (w : Idx_t → ℂ) (s_rad : ℂ) (n_c : Idx_r → ℂ) (r : Idx_r) :
    radarSnapshotComponent h_MEC p_MEC s_MEC h_com p_com s_com H_SI w s_rad n_c
        (Sum.inr 0) r =
      s_rad * H_SI.mulVec w r := by
  rfl

@[simp]
theorem radarSnapshotComponent_noise {Idx_r Idx_t K_MEC K_com : Type*} [Fintype Idx_t]
    (h_MEC : K_MEC → Idx_r → ℂ) (p_MEC : K_MEC → ℝ) (s_MEC : K_MEC → ℂ)
    (h_com : K_com → Idx_r → ℂ) (p_com : K_com → ℝ) (s_com : K_com → ℂ)
    (H_SI : Matrix Idx_r Idx_t ℂ) (w : Idx_t → ℂ) (s_rad : ℂ) (n_c : Idx_r → ℂ) (r : Idx_r) :
    radarSnapshotComponent h_MEC p_MEC s_MEC h_com p_com s_com H_SI w s_rad n_c
        (Sum.inr 1) r =
      n_c r := by
  rfl

/-- The sum of all `radarSnapshotComponent` terms equals `radarSnapshotInterfNoise`. -/
theorem sum_radarSnapshotComponent_eq
    {Idx_r Idx_t K_MEC K_com : Type*} [Fintype Idx_t] [Fintype K_MEC] [Fintype K_com]
    (h_MEC : K_MEC → Idx_r → ℂ) (p_MEC : K_MEC → ℝ) (s_MEC : K_MEC → ℂ)
    (h_com : K_com → Idx_r → ℂ) (p_com : K_com → ℝ) (s_com : K_com → ℂ)
    (H_SI : Matrix Idx_r Idx_t ℂ) (w : Idx_t → ℂ) (s_rad : ℂ) (n_c : Idx_r → ℂ) (r : Idx_r) :
    ∑ i : (K_MEC ⊕ K_com) ⊕ Fin 2,
        radarSnapshotComponent h_MEC p_MEC s_MEC h_com p_com s_com H_SI w s_rad n_c i r =
      radarSnapshotInterfNoise h_MEC p_MEC s_MEC h_com p_com s_com H_SI w s_rad n_c r := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_two, radarSnapshotInterfNoise_def]
  simp only [radarSnapshotComponent_mec, radarSnapshotComponent_com, radarSnapshotComponent_si,
    radarSnapshotComponent_noise, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Snapshot interference-plus-noise covariance expansion: when distinct user signals, residual
self-interference, and AWGN are pairwise uncorrelated in Bochner expectation and each unit-power
symbol factors out of its self-covariance, the covariance
$\mathbb{E}[\boldsymbol{n}_{\mathtt{eq}}(l)\boldsymbol{n}_{\mathtt{eq}}^{\mathtt{H}}(l)]$ of
`radarSnapshotInterfNoise` decomposes into the sum of uplink MEC, uplink communication, Rician
self-interference, and AWGN covariance terms. -/
theorem radarSnapshotInterfNoise_cov_eq
    {Ω Idx_r Idx_t K_MEC K_com : Type*} [MeasurableSpace Ω] [Fintype Idx_t]
    [Fintype K_MEC] [Fintype K_com]
    (μ : Measure Ω)
    (h_MEC : Ω → K_MEC → Idx_r → ℂ) (p_MEC : K_MEC → ℝ) (s_MEC : Ω → K_MEC → ℂ)
    (h_com : Ω → K_com → Idx_r → ℂ) (p_com : K_com → ℝ) (s_com : Ω → K_com → ℂ)
    {χ_SI : ℝ} (hχ : 0 ≤ χ_SI) (G_SI : Ω → Matrix Idx_t Idx_r ℂ) (w : Idx_t → ℂ)
    (s_rad : Ω → ℂ) (n_c : Ω → Idx_r → ℂ) (r₁ r₂ : Idx_r)
    (hInt : ∀ i j : (K_MEC ⊕ K_com) ⊕ Fin 2,
      Integrable (fun ω ↦
        radarSnapshotComponent (h_MEC ω) p_MEC (s_MEC ω) (h_com ω) p_com (s_com ω)
          (rsiChannelMatrix χ_SI (G_SI ω)) w (s_rad ω) (n_c ω) i r₁ *
        star (radarSnapshotComponent (h_MEC ω) p_MEC (s_MEC ω) (h_com ω) p_com (s_com ω)
          (rsiChannelMatrix χ_SI (G_SI ω)) w (s_rad ω) (n_c ω) j r₂)) μ)
    (hUncorr : ∀ i j : (K_MEC ⊕ K_com) ⊕ Fin 2, i ≠ j →
      ∫ ω, radarSnapshotComponent (h_MEC ω) p_MEC (s_MEC ω) (h_com ω) p_com (s_com ω)
          (rsiChannelMatrix χ_SI (G_SI ω)) w (s_rad ω) (n_c ω) i r₁ *
        star (radarSnapshotComponent (h_MEC ω) p_MEC (s_MEC ω) (h_com ω) p_com (s_com ω)
          (rsiChannelMatrix χ_SI (G_SI ω)) w (s_rad ω) (n_c ω) j r₂) ∂μ = 0)
    (hMEC_pow : ∀ k : K_MEC,
      ∫ ω, ((Real.sqrt (p_MEC k) : ℂ) * s_MEC ω k * h_MEC ω k r₁) *
        star ((Real.sqrt (p_MEC k) : ℂ) * s_MEC ω k * h_MEC ω k r₂) ∂μ =
      (p_MEC k : ℂ) * ∫ ω, h_MEC ω k r₁ * star (h_MEC ω k r₂) ∂μ)
    (hcom_pow : ∀ k' : K_com,
      ∫ ω, ((Real.sqrt (p_com k') : ℂ) * s_com ω k' * h_com ω k' r₁) *
        star ((Real.sqrt (p_com k') : ℂ) * s_com ω k' * h_com ω k' r₂) ∂μ =
      (p_com k' : ℂ) * ∫ ω, h_com ω k' r₁ * star (h_com ω k' r₂) ∂μ)
    (hsrad_pow :
      ∫ ω, (s_rad ω * (rsiChannelMatrix χ_SI (G_SI ω)).mulVec w r₁) *
        star (s_rad ω * (rsiChannelMatrix χ_SI (G_SI ω)).mulVec w r₂) ∂μ =
      ∫ ω, (rsiChannelMatrix χ_SI (G_SI ω)).mulVec w r₁ *
        star ((rsiChannelMatrix χ_SI (G_SI ω)).mulVec w r₂) ∂μ) :
    ∫ ω, radarSnapshotInterfNoise (h_MEC ω) p_MEC (s_MEC ω) (h_com ω) p_com (s_com ω)
        (rsiChannelMatrix χ_SI (G_SI ω)) w (s_rad ω) (n_c ω) r₁ *
      star (radarSnapshotInterfNoise (h_MEC ω) p_MEC (s_MEC ω) (h_com ω) p_com (s_com ω)
        (rsiChannelMatrix χ_SI (G_SI ω)) w (s_rad ω) (n_c ω) r₂) ∂μ =
    (∑ k : K_MEC, (p_MEC k : ℂ) * ∫ ω, h_MEC ω k r₁ * star (h_MEC ω k r₂) ∂μ) +
    (∑ k' : K_com, (p_com k' : ℂ) * ∫ ω, h_com ω k' r₁ * star (h_com ω k' r₂) ∂μ) +
    (χ_SI : ℂ) * ∫ ω, ((G_SI ω)ᴴ * radarTransmitCovMatrix w * G_SI ω) r₁ r₂ ∂μ +
    ∫ ω, n_c ω r₁ * star (n_c ω r₂) ∂μ := by
  let f : (K_MEC ⊕ K_com) ⊕ Fin 2 → Ω → ℂ := fun i ω ↦
    radarSnapshotComponent (h_MEC ω) p_MEC (s_MEC ω) (h_com ω) p_com (s_com ω)
      (rsiChannelMatrix χ_SI (G_SI ω)) w (s_rad ω) (n_c ω) i r₁
  let g : (K_MEC ⊕ K_com) ⊕ Fin 2 → Ω → ℂ := fun i ω ↦
    radarSnapshotComponent (h_MEC ω) p_MEC (s_MEC ω) (h_com ω) p_com (s_com ω)
      (rsiChannelMatrix χ_SI (G_SI ω)) w (s_rad ω) (n_c ω) i r₂
  have hrew :
      (fun ω ↦ radarSnapshotInterfNoise (h_MEC ω) p_MEC (s_MEC ω) (h_com ω) p_com (s_com ω)
          (rsiChannelMatrix χ_SI (G_SI ω)) w (s_rad ω) (n_c ω) r₁ *
        star (radarSnapshotInterfNoise (h_MEC ω) p_MEC (s_MEC ω) (h_com ω) p_com (s_com ω)
          (rsiChannelMatrix χ_SI (G_SI ω)) w (s_rad ω) (n_c ω) r₂)) =
      fun ω ↦ (∑ i : (K_MEC ⊕ K_com) ⊕ Fin 2, f i ω) *
        star (∑ j : (K_MEC ⊕ K_com) ⊕ Fin 2, g j ω) := by
    funext ω
    simp only [f, g, sum_radarSnapshotComponent_eq]
  rw [hrew, integral_sum_mul_star_sum_eq_sum_integral μ f g hInt hUncorr,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_two]
  simp only [f, g, radarSnapshotComponent_mec, radarSnapshotComponent_com,
    radarSnapshotComponent_si, radarSnapshotComponent_noise]
  simp_rw [hMEC_pow, hcom_pow, hsrad_pow, rsiChannelMatrix_mulVec_outer_eq hχ, integral_const_mul]
  ring

end Papers.arxiv_2610_10598
