module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Akrout, Robert W. Heath,
   "Finite-SNR Closed Form for the Square Marčenko-Pastur MIMO Capacity", arXiv:2609.03356 (v1),
   https://arxiv.org/abs/2609.03356v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.MimoCapacity.Waterfilling
public import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur
public import PaperLib.Probability.SpikedSampleCovariance.ShannonTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Full-CSIT MIMO Waterfilling Model and Marčenko–Pastur Spectral Setup

This module formalizes Section II and Subsections III-A, III-B, and III-D
of `arXiv:2609.03356v1`: the linear MIMO signal model, the Shannon transform, the full-CSIT
waterfilling power allocation and end-to-end complex matrix log-determinant reduction, the
empirical spectral distribution and measure, the Marčenko–Pastur limiting spectral density
bridged to canonical `PaperLib` and `TauCeti` carriers, the waterfilling cutoff and asymptotic
capacity/power-constraint integrals, and the hard-edge singularity at the square aspect ratio
$\beta = 1$.

## Main declarations

* `Papers.arxiv_2609_03356.receivedSignal`, `Papers.arxiv_2609_03356.avgReceivedSNR`,
  `Papers.arxiv_2609_03356.normalizedInputCovariance`: MIMO received-signal model
  $\mathbf{y} = \mathbf{H}\mathbf{x} + \mathbf{v}$, per-observation average received SNR, and
  energy-normalized input covariance $\mathbf{\Phi}$ with
  $\mathrm{tr}(\mathbf{\Phi}) = N_{\mathrm{t}}$.
* `Papers.arxiv_2609_03356.shannonTransform`,
  `Papers.arxiv_2609_03356.shannonTransform_marchenkoPasturMeasure`,
  `Papers.arxiv_2609_03356.matrixLogDetRate`,
  `Papers.arxiv_2609_03356.det_one_add_smul_channel_gram_comm`,
  `Papers.arxiv_2609_03356.matrixLogDetRate_unitary_diagonal`,
  `Papers.arxiv_2609_03356.matrixLogDetRate_waterfill`: Shannon transform of a spectral measure
  (bridged to `ProbabilityTheory.marchenkoPasturShannonTransform`) and complete finite-antenna
  log-determinant rate reduction from $\mathbf{H}\mathbf{\Phi}\mathbf{H}^*$ via the
  Weinstein–Aronszajn identity and unitary eigendecomposition.
* `Papers.arxiv_2609_03356.waterfillPower`,
  `Papers.arxiv_2609_03356.waterfillPower_pos_iff`,
  `Papers.arxiv_2609_03356.log_one_add_snr_mul_waterfillPower`,
  `Papers.arxiv_2609_03356.sum_log_one_add_snr_mul_waterfillPower_eq`,
  `Papers.arxiv_2609_03356.sum_log_one_add_le_waterfillPower`,
  `Papers.arxiv_2609_03356.empiricalSpectralCDF`,
  `Papers.arxiv_2609_03356.empiricalSpectralMeasure`: full-CSIT waterfilling power allocation
  built on `InformationTheory.waterfillPower`, positivity threshold, pointwise and finite-sum
  positive-part logarithmic rate reductions, KKT concavity optimality over arbitrary non-negative
  eigenvalues and power allocations, and empirical spectral CDF and measure.
* `Papers.arxiv_2609_03356.mpLowerEdge`, `Papers.arxiv_2609_03356.mpUpperEdge`,
  `Papers.arxiv_2609_03356.mpDensity`,
  `Papers.arxiv_2609_03356.marchenkoPastur_eq_withDensity_mpDensity`: Marčenko–Pastur support
  edges and density recalled from `ProbabilityTheory.marchenkoPasturLowerEdge`,
  `ProbabilityTheory.marchenkoPasturUpperEdge`, and `ProbabilityTheory.marchenkoPasturDensity`,
  bridged to `TauCeti.Probability.marchenkoPastur`.
* `Papers.arxiv_2609_03356.waterfillCutoff`,
  `Papers.arxiv_2609_03356.mpWaterfillCapacityPosPart`,
  `Papers.arxiv_2609_03356.mpWaterfillCapacityIntegral`,
  `Papers.arxiv_2609_03356.mpWaterfillCapacityPosPart_eq_integral`,
  `Papers.arxiv_2609_03356.mpPowerConstraintIntegral`: waterfilling cutoff eigenvalue
  $\lambda_{\mathrm{cut}} = \beta / (\mathsf{SNR}\,\nu)$, asymptotic full-CSIT capacity integral,
  equivalence between positive-part and truncated-support forms, and total-power constraint
  functional.
* `Papers.arxiv_2609_03356.mpLowerEdge_pos_iff`, `Papers.arxiv_2609_03356.mpSquareDensity`,
  `Papers.arxiv_2609_03356.mpDensity_one_eq_mpSquareDensity`,
  `Papers.arxiv_2609_03356.mpSquareDensity_eq_sqrt_div`,
  `Papers.arxiv_2609_03356.tendsto_mpSquareDensity_zero_atTop`,
  `Papers.arxiv_2609_03356.max_mpLowerEdge_one_waterfillCutoff`: soft-edge gap characterization
  $a(\beta) > 0 \leftrightarrow \beta \ne 1$, square-ratio density
  $f_1(\lambda) = \frac{1}{2\pi}\sqrt{(4 - \lambda)/\lambda}$, hard-edge blow-up as
  $\lambda \to 0^+$, and interior persistence of $\lambda_{\mathrm{cut}} > 0$ at every finite SNR.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2609.03356v1`):
  - Section II, Equations `\label{eq:channel}`, `\label{eq:shannon}`:
    `receivedSignal`, `avgReceivedSNR`, `normalizedInputCovariance`, `shannonTransform`,
    `shannonTransform_marchenkoPasturMeasure`, `matrixLogDetRate`,
    `det_one_add_smul_channel_gram_comm`.
  - Section II-C, Equations `\label{eq:wf}`, `\label{eq:cap-limit}`: `waterfillPower`,
    `waterfillPower_pos_iff`,
    `log_one_add_snr_mul_waterfillPower`, `sum_log_one_add_snr_mul_waterfillPower_eq`,
    `matrixLogDetRate_unitary_diagonal`, `matrixLogDetRate_waterfill`,
    `sum_log_one_add_le_waterfillPower`, `empiricalSpectralCDF`, `empiricalSpectralMeasure`,
    `empiricalSpectralMeasure_Iic`, `integral_empiricalSpectralMeasure`,
    `mpWaterfillCapacityPosPart`.
  - Section III, Equations `\label{eq:mpedges}`, `\label{eq:mp1}`: `mpLowerEdge`, `mpUpperEdge`,
    `mpDensity`,
    `marchenkoPastur_eq_withDensity_mpDensity`, `waterfillCutoff`,
    `mpWaterfillCapacityIntegral`, `mpWaterfillCapacityPosPart_eq_integral`,
    `mpPowerConstraintIntegral`, `mpLowerEdge_pos_iff`, `mpSquareDensity`,
    `mpDensity_one_eq_mpSquareDensity`, `mpSquareDensity_eq_sqrt_div`,
    `tendsto_mpSquareDensity_zero_atTop`, `max_mpLowerEdge_one_waterfillCutoff`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2609_03356

/-! ### Section II-A & II-B: Linear MIMO Signal Model and Shannon Transform -/

section SignalModel

variable {Nr Nt : Type*}

/-- The linear MIMO received signal vector $\mathbf{y} = \mathbf{H}\mathbf{x} + \mathbf{v}$ for
channel matrix $\mathbf{H}$, transmit vector $\mathbf{x}$, and additive noise vector
$\mathbf{v}$. -/
def receivedSignal [Fintype Nt] (H : Matrix Nr Nt ℂ) (x : Nt → ℂ) (v : Nr → ℂ) : Nr → ℂ :=
  H.mulVec x + v

/-- Definitional unfolding of `receivedSignal`. -/
theorem receivedSignal_def [Fintype Nt] (H : Matrix Nr Nt ℂ) (x : Nt → ℂ) (v : Nr → ℂ) :
    receivedSignal H x v = H.mulVec x + v := by
  rfl

/-- Coordinate evaluation of `receivedSignal`. -/
@[simp, grind =]
theorem receivedSignal_apply [Fintype Nt] (H : Matrix Nr Nt ℂ) (x : Nt → ℂ) (v : Nr → ℂ)
    (i : Nr) :
    receivedSignal H x v i = (H.mulVec x) i + v i := by
  rfl

/-- The average received signal-to-noise ratio per receive antenna
$\mathsf{SNR} = \frac{P_x}{\frac{1}{N_{\mathrm{r}}} P_v}$ for total transmit energy
$P_x = \mathbb{E}[\|\mathbf{x}\|^2]$, total noise energy $P_v = \mathbb{E}[\|\mathbf{v}\|^2]$, and
$N_{\mathrm{r}}$ receive antennas. -/
noncomputable def avgReceivedSNR (nr : ℕ) (Px Pv : ℝ) : ℝ :=
  Px / ((1 / (nr : ℝ)) * Pv)

/-- Definitional unfolding of `avgReceivedSNR`. -/
theorem avgReceivedSNR_def (nr : ℕ) (Px Pv : ℝ) :
    avgReceivedSNR nr Px Pv = Px / ((1 / (nr : ℝ)) * Pv) := by
  rfl

/-- Simplified ratio form $\mathsf{SNR} = N_{\mathrm{r}} P_x / P_v$. -/
theorem avgReceivedSNR_eq_mul_div (nr : ℕ) (Px Pv : ℝ) :
    avgReceivedSNR nr Px Pv = (nr : ℝ) * Px / Pv := by
  rw [avgReceivedSNR_def, one_div_mul_eq_div, div_div_eq_mul_div, mul_comm]

/-- For positive antenna count and positive signal and noise energies, `avgReceivedSNR` is
strictly positive. -/
theorem avgReceivedSNR_pos {nr : ℕ} (hnr : 0 < nr) {Px Pv : ℝ} (hPx : 0 < Px) (hPv : 0 < Pv) :
    0 < avgReceivedSNR nr Px Pv := by
  rw [avgReceivedSNR_def]
  positivity

/-- The energy-normalized input covariance matrix
$\mathbf{\Phi} = \frac{1}{\frac{1}{N_{\mathrm{t}}} P_x} \mathbf{\Sigma}_x$ associated with raw input
covariance $\mathbf{\Sigma}_x = \mathbb{E}[\mathbf{x}\mathbf{x}^*]$ and total transmit power
$P_x = \mathbb{E}[\|\mathbf{x}\|^2]$. -/
noncomputable def normalizedInputCovariance [Fintype Nt] (Px : ℝ)
    (covX : Matrix Nt Nt ℂ) : Matrix Nt Nt ℂ :=
  (((1 / (Fintype.card Nt : ℝ)) * Px)⁻¹ : ℝ) • covX

/-- Definitional unfolding of `normalizedInputCovariance`. -/
theorem normalizedInputCovariance_def [Fintype Nt] (Px : ℝ) (covX : Matrix Nt Nt ℂ) :
    normalizedInputCovariance Px covX = (((1 / (Fintype.card Nt : ℝ)) * Px)⁻¹ : ℝ) • covX := by
  rfl

/-- When the raw input covariance satisfies $\mathrm{tr}(\mathbf{\Sigma}_x) = P_x \ne 0$, the
normalized input covariance satisfies $\mathrm{tr}(\mathbf{\Phi}) = N_{\mathrm{t}}$. -/
theorem trace_normalizedInputCovariance [Fintype Nt] {Px : ℝ} (hPx : Px ≠ 0)
    (covX : Matrix Nt Nt ℂ) (htr : covX.trace = (Px : ℂ)) :
    (normalizedInputCovariance Px covX).trace = (Fintype.card Nt : ℂ) := by
  by_cases hcard : Fintype.card Nt = 0
  · have : IsEmpty Nt := Fintype.card_eq_zero_iff.mp hcard
    simp [Matrix.trace]
  · have hcardR : (Fintype.card Nt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
    rw [normalizedInputCovariance_def, Matrix.trace_smul, htr, Complex.real_smul,
      ← Complex.ofReal_mul]
    congr 1
    field_simp [hPx, hcardR]

/-- The Shannon transform $\mathcal{V}_\mu(\mathsf{SNR}) = \int \log(1 + \mathsf{SNR}\,x)\,d\mu(x)$
of a spectral measure $\mu$ on $\mathbb{R}$. -/
noncomputable def shannonTransform (μ : Measure ℝ) (snr : ℝ) : ℝ :=
  ∫ x, Real.log (1 + snr * x) ∂μ

/-- Definitional unfolding of `shannonTransform`. -/
theorem shannonTransform_def (μ : Measure ℝ) (snr : ℝ) :
    shannonTransform μ snr = ∫ x, Real.log (1 + snr * x) ∂μ := by
  rfl

/-- At $\mathsf{SNR} = 0$, the Shannon transform of any measure vanishes. -/
@[simp, grind =]
theorem shannonTransform_zero (μ : Measure ℝ) : shannonTransform μ 0 = 0 := by
  simp [shannonTransform_def]

/-- Exact bridge between `shannonTransform` on `marchenkoPasturMeasure` and the canonical
`ProbabilityTheory.marchenkoPasturShannonTransform`. -/
theorem shannonTransform_marchenkoPasturMeasure (γ snr : ℝ) :
    shannonTransform (marchenkoPasturMeasure γ) snr = marchenkoPasturShannonTransform γ snr := by
  rw [shannonTransform_def, marchenkoPasturShannonTransform_def]

/-- The per-receive-antenna finite-dimensional log-determinant rate
$\frac{1}{N_{\mathrm{r}}} \log \mathrm{Re}\,\det(\mathbf{I}
  + \mathsf{SNR}\,\mathbf{H}\mathbf{\Phi}\mathbf{H}^*)$. -/
noncomputable def matrixLogDetRate [Fintype Nr] [Fintype Nt] [DecidableEq Nr] (snr : ℝ)
    (H : Matrix Nr Nt ℂ) (Φ : Matrix Nt Nt ℂ) : ℝ :=
  (1 / (Fintype.card Nr : ℝ)) *
    Real.log ((1 + (snr : ℂ) • (H * Φ * Hᴴ)).det.re)

/-- Definitional unfolding of `matrixLogDetRate`. -/
theorem matrixLogDetRate_def [Fintype Nr] [Fintype Nt] [DecidableEq Nr] (snr : ℝ)
    (H : Matrix Nr Nt ℂ) (Φ : Matrix Nt Nt ℂ) :
    matrixLogDetRate snr H Φ =
      (1 / (Fintype.card Nr : ℝ)) *
        Real.log ((1 + (snr : ℂ) • (H * Φ * Hᴴ)).det.re) := by
  rfl

/-- Weinstein–Aronszajn determinant identity switching between the receive-side effective Gram
matrix $\mathbf{H}\mathbf{\Phi}\mathbf{H}^*$ and the transmit-side product
$\mathbf{\Phi}\mathbf{H}^*\mathbf{H}$:
$\det(\mathbf{I}_{N_{\mathrm{r}}} + c\,\mathbf{H}\mathbf{\Phi}\mathbf{H}^*)
  = \det(\mathbf{I}_{N_{\mathrm{t}}} + c\,\mathbf{\Phi}\mathbf{H}^*\mathbf{H})$. -/
theorem det_one_add_smul_channel_gram_comm [Fintype Nr] [Fintype Nt] [DecidableEq Nr]
    [DecidableEq Nt] (c : ℂ) (H : Matrix Nr Nt ℂ) (Φ : Matrix Nt Nt ℂ) :
    (1 + c • (H * Φ * Hᴴ)).det = (1 + c • (Φ * (Hᴴ * H))).det := by
  have h1 : (1 : Matrix Nr Nr ℂ) + c • (H * Φ * Hᴴ) = 1 + H * (c • (Φ * Hᴴ)) := by
    rw [Matrix.mul_smul, Matrix.mul_assoc]
  have h2 : (1 : Matrix Nt Nt ℂ) + c • (Φ * (Hᴴ * H)) = 1 + (c • (Φ * Hᴴ)) * H := by
    rw [Matrix.smul_mul, Matrix.mul_assoc]
  rw [h1, h2, Matrix.det_one_add_mul_comm]

/-- For diagonal power allocation $\mathbf{P} = \mathrm{diag}(p)$ and diagonal eigenvalue matrix
$\mathbf{\Lambda} = \mathrm{diag}(\lambda)$, the log-determinant rate reduces to the sum of scalar
eigenmode rates $\sum_j \log(1 + \mathsf{SNR}\,p_j\,\lambda_j)$. -/
theorem log_det_one_add_smul_diagonal_mul_diagonal [Fintype Nt] [DecidableEq Nt] (snr : ℝ)
    (p l : Nt → ℝ) (hpos : ∀ j, 0 < 1 + snr * p j * l j) :
    Real.log (((1 : Matrix Nt Nt ℝ) + snr • (Matrix.diagonal p * Matrix.diagonal l)).det) =
      ∑ j : Nt, Real.log (1 + snr * p j * l j) := by
  have hdiag : (1 : Matrix Nt Nt ℝ) + snr • (Matrix.diagonal p * Matrix.diagonal l) =
      Matrix.diagonal (fun j ↦ 1 + snr * p j * l j) := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.diagonal, mul_assoc]
    · simp [Matrix.diagonal, hij]
  rw [hdiag, Matrix.det_diagonal, Real.log_prod fun j _ ↦ (hpos j).ne']

/-- End-to-end complex matrix log-determinant reduction (Equation `\label{eq:shannon2}`, first
three equalities): when $\mathbf{V}$ is unitary ($\mathbf{V}^*\mathbf{V} = \mathbf{I}$ and
$\mathbf{V}\mathbf{V}^* = \mathbf{I}$), $\mathbf{H}^*\mathbf{H} = \mathbf{V}\mathbf{\Lambda}
\mathbf{V}^*$ with $\mathbf{\Lambda} = \mathrm{diag}(\lambda)$, and
$\mathbf{\Phi} = \mathbf{V}\mathbf{P}\mathbf{V}^*$ with $\mathbf{P} = \mathrm{diag}(p)$, the
complex receive-side log-determinant rate equals
$\frac{1}{N_{\mathrm{r}}} \sum_j \log(1 + \mathsf{SNR}\,p_j\,\lambda_j)$. -/
theorem matrixLogDetRate_unitary_diagonal [Fintype Nr] [Fintype Nt] [DecidableEq Nr]
    [DecidableEq Nt] (snr : ℝ) (H : Matrix Nr Nt ℂ) (V : Matrix Nt Nt ℂ)
    (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1) (p l : Nt → ℝ)
    (hgram : Hᴴ * H = V * Matrix.diagonal (fun j ↦ (l j : ℂ)) * Vᴴ)
    (hpos : ∀ j, 0 < 1 + snr * p j * l j) :
    matrixLogDetRate snr H (V * Matrix.diagonal (fun j ↦ (p j : ℂ)) * Vᴴ) =
      (1 / (Fintype.card Nr : ℝ)) * ∑ j : Nt, Real.log (1 + snr * p j * l j) := by
  rw [matrixLogDetRate_def, det_one_add_smul_channel_gram_comm, hgram]
  set P : Matrix Nt Nt ℂ := Matrix.diagonal (fun j ↦ (p j : ℂ))
  set Λ : Matrix Nt Nt ℂ := Matrix.diagonal (fun j ↦ (l j : ℂ))
  have hprod : (V * P * Vᴴ) * (V * Λ * Vᴴ) = V * (P * Λ) * Vᴴ := by
    calc (V * P * Vᴴ) * (V * Λ * Vᴴ)
        = V * P * (Vᴴ * V) * Λ * Vᴴ := by simp [Matrix.mul_assoc]
      _ = V * (P * Λ) * Vᴴ := by rw [hVl]; simp [Matrix.mul_assoc]
  have hconj : (1 : Matrix Nt Nt ℂ) + (snr : ℂ) • (V * (P * Λ) * Vᴴ) =
      V * ((1 : Matrix Nt Nt ℂ) + (snr : ℂ) • (P * Λ)) * Vᴴ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hVr,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hdet_V : V.det * Vᴴ.det = 1 := by
    rw [← Matrix.det_mul, hVr, Matrix.det_one]
  have hdet_eq : ((1 : Matrix Nt Nt ℂ) + (snr : ℂ) • ((V * P * Vᴴ) * (V * Λ * Vᴴ))).det =
      ((1 : Matrix Nt Nt ℂ) + (snr : ℂ) • (P * Λ)).det := by
    rw [hprod, hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdet_V, one_mul]
  have hdiag : (1 : Matrix Nt Nt ℂ) + (snr : ℂ) • (P * Λ) =
      Matrix.diagonal (fun j ↦ ((1 + snr * p j * l j : ℝ) : ℂ)) := by
    dsimp [P, Λ]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.diagonal, mul_assoc]
    · simp [Matrix.diagonal, hij]
  rw [hdet_eq, hdiag, Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re,
    Real.log_prod fun j _ ↦ (hpos j).ne']

end SignalModel

/-! ### Section II-C: Full-CSIT Waterfilling Allocation and Finite-Spectrum Rate Reduction -/

section Waterfilling

/-- The full-CSIT waterfilling power allocation
$p(\nu, \mathsf{SNR}, \lambda) = (\nu - \frac{1}{\mathsf{SNR}\,\lambda})^+$ for
$\mathsf{SNR}\,\lambda > 0$ (and $0$ otherwise), recalled directly from the canonical
`InformationTheory.waterfillPower` carrier. -/
noncomputable def waterfillPower (ν snr l : ℝ) : ℝ :=
  InformationTheory.waterfillPower ν (snr * l)

/-- Definitional unfolding of `waterfillPower` to `InformationTheory.waterfillPower`. -/
theorem waterfillPower_def (ν snr l : ℝ) :
    waterfillPower ν snr l = InformationTheory.waterfillPower ν (snr * l) := by
  rfl

/-- Explicit piecewise formula for `waterfillPower`. -/
theorem waterfillPower_eq_ite (ν snr l : ℝ) :
    waterfillPower ν snr l = if 0 < snr * l then max (ν - 1 / (snr * l)) 0 else 0 := by
  rw [waterfillPower_def, InformationTheory.waterfillPower_apply, one_div]

/-- For $\mathsf{SNR} > 0$ and $\lambda > 0$, `waterfillPower` equals the paper's positive-part
expression $(\nu - \frac{1}{\mathsf{SNR}\,\lambda})^+$. -/
theorem waterfillPower_of_pos {ν snr l : ℝ} (hsnr : 0 < snr) (hl : 0 < l) :
    waterfillPower ν snr l = max (ν - 1 / (snr * l)) 0 := by
  rw [waterfillPower_eq_ite, ite_eq_left (mul_pos hsnr hl)]

/-- A zero (or non-positive) eigenmode receives zero waterfilling power. -/
theorem waterfillPower_eq_zero_of_nonpos {ν snr l : ℝ} (hsnr : 0 ≤ snr) (hl : l ≤ 0) :
    waterfillPower ν snr l = 0 :=
  InformationTheory.waterfillPower_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hsnr hl)

/-- Waterfilling allocated power is always non-negative. -/
@[simp]
theorem waterfillPower_nonneg (ν snr l : ℝ) : 0 ≤ waterfillPower ν snr l :=
  InformationTheory.waterfillPower_nonneg ν (snr * l)

/-- For $\mathsf{SNR} > 0$, $\lambda > 0$, and $\nu > 0$, an eigenmode receives strictly positive
power under `waterfillPower` if and only if $\lambda > 1 / (\mathsf{SNR}\,\nu)$. -/
theorem waterfillPower_pos_iff {ν snr l : ℝ} (hν : 0 < ν) (hsnr : 0 < snr) (hl : 0 < l) :
    0 < waterfillPower ν snr l ↔ 1 / (snr * ν) < l := by
  rw [waterfillPower_of_pos hsnr hl, lt_max_iff, lt_self_iff_false, or_false, sub_pos,
    div_lt_iff₀ (mul_pos hsnr hl), div_lt_iff₀ (mul_pos hsnr hν)]
  constructor <;> intro h <;> linarith

/-- When $\lambda \le 1 / (\mathsf{SNR}\,\nu)$ with $\mathsf{SNR} > 0$, $\lambda > 0$, and
$\nu > 0$, the waterfilling power allocation vanishes. -/
theorem waterfillPower_eq_zero_of_le {ν snr l : ℝ} (hν : 0 < ν) (hsnr : 0 < snr) (hl : 0 < l)
    (hle : l ≤ 1 / (snr * ν)) :
    waterfillPower ν snr l = 0 := by
  rw [waterfillPower_of_pos hsnr hl, max_eq_right_iff, sub_nonpos, le_div_iff₀ (mul_pos hsnr hl)]
  rw [le_div_iff₀ (mul_pos hsnr hν)] at hle
  linarith

/-- When $1 / (\mathsf{SNR}\,\nu) \le \lambda$ with $\mathsf{SNR} > 0$, $\lambda > 0$, and
$\nu > 0$, the waterfilling power allocation equals $\nu - 1 / (\mathsf{SNR}\,\lambda)$. -/
theorem waterfillPower_eq_sub_of_le {ν snr l : ℝ} (hν : 0 < ν) (hsnr : 0 < snr) (hl : 0 < l)
    (hle : 1 / (snr * ν) ≤ l) :
    waterfillPower ν snr l = ν - 1 / (snr * l) := by
  rw [waterfillPower_of_pos hsnr hl, max_eq_left_iff, sub_nonneg, div_le_iff₀ (mul_pos hsnr hl)]
  rw [div_le_iff₀ (mul_pos hsnr hν)] at hle
  linarith

/-- Pointwise waterfilling rate identity: for $\nu > 0$, $\mathsf{SNR} > 0$, and $\lambda > 0$,
$\log(1 + \mathsf{SNR}\,p(\nu, \mathsf{SNR}, \lambda)\,\lambda)
  = (\log(\mathsf{SNR}\,\nu\,\lambda))^+$. -/
theorem log_one_add_snr_mul_waterfillPower {ν snr l : ℝ} (hν : 0 < ν) (hsnr : 0 < snr)
    (hl : 0 < l) :
    Real.log (1 + snr * waterfillPower ν snr l * l) = max (Real.log (snr * ν * l)) 0 := by
  rw [waterfillPower_of_pos hsnr hl]
  have hsnrl : snr * l ≠ 0 := (mul_pos hsnr hl).ne'
  have hsnrvl : 0 < snr * ν * l := by positivity
  rcases le_total (ν - 1 / (snr * l)) 0 with hle | hge
  · have hmax : max (ν - 1 / (snr * l)) 0 = 0 := max_eq_right hle
    have h1 : snr * ν * l ≤ 1 := by
      have h' : ν ≤ 1 / (snr * l) := sub_nonpos.mp hle
      have h'' := mul_le_mul_of_nonneg_right h' (mul_pos hsnr hl).le
      rw [one_div_mul_cancel hsnrl] at h''
      linarith
    rw [hmax, mul_zero, zero_mul, add_zero, Real.log_one,
      max_eq_right (Real.log_nonpos hsnrvl.le h1)]
  · have hmax : max (ν - 1 / (snr * l)) 0 = ν - 1 / (snr * l) := max_eq_left hge
    have h1 : 1 ≤ snr * ν * l := by
      have h' : 1 / (snr * l) ≤ ν := sub_nonneg.mp hge
      have h'' := mul_le_mul_of_nonneg_right h' (mul_pos hsnr hl).le
      rw [one_div_mul_cancel hsnrl] at h''
      linarith
    have hprod : 1 + snr * (ν - 1 / (snr * l)) * l = snr * ν * l := by
      field_simp [hsnrl]
      ring
    rw [hmax, hprod, max_eq_left (Real.log_nonneg h1)]

/-- Finite-antenna full-CSIT waterfilling capacity decomposition: for positive eigenvalues
$\lambda_1, \dots, \lambda_{N_{\mathrm{t}}}$, $\nu > 0$, and $\mathsf{SNR} > 0$,
$\frac{1}{N_{\mathrm{r}}} \sum_j \log(1 + \mathsf{SNR}\,[\mathbf{P}]_{j,j}\,\lambda_j)
  = \frac{N_{\mathrm{t}}}{N_{\mathrm{r}}} \cdot \frac{1}{N_{\mathrm{t}}}
    \sum_j (\log(\mathsf{SNR}\,\nu\,\lambda_j))^+$. -/
theorem sum_log_one_add_snr_mul_waterfillPower_eq {Nt : Type*} [Fintype Nt] [Nonempty Nt]
    (nr : ℕ) {ν snr : ℝ} (hν : 0 < ν) (hsnr : 0 < snr) {l : Nt → ℝ} (hl : ∀ j, 0 < l j) :
    (1 / (nr : ℝ)) * ∑ j : Nt, Real.log (1 + snr * waterfillPower ν snr (l j) * l j) =
      ((Fintype.card Nt : ℝ) / (nr : ℝ)) *
        ((1 / (Fintype.card Nt : ℝ)) * ∑ j : Nt, max (Real.log (snr * ν * l j)) 0) := by
  have hcard : (Fintype.card Nt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ j : Nt, Real.log (1 + snr * waterfillPower ν snr (l j) * l j) =
      ∑ j : Nt, max (Real.log (snr * ν * l j)) 0 :=
    Finset.sum_congr rfl fun j _ ↦ log_one_add_snr_mul_waterfillPower hν hsnr (hl j)
  rw [hsum]
  field_simp [hcard]

/-- Complete Equation `\label{eq:shannon2}` chain from the complex matrix log-determinant rate to
the empirical spectral average of $(\log(\mathsf{SNR}\,\nu\,\lambda_j))^+$ for a full-CSIT
waterfilling covariance $\mathbf{\Phi} = \mathbf{V}\mathbf{P}\mathbf{V}^*$. -/
theorem matrixLogDetRate_waterfill {Nr Nt : Type*} [Fintype Nr] [Fintype Nt] [Nonempty Nt]
    [DecidableEq Nr] [DecidableEq Nt] {ν snr : ℝ} (hν : 0 < ν) (hsnr : 0 < snr)
    (H : Matrix Nr Nt ℂ) (V : Matrix Nt Nt ℂ) (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1)
    {l : Nt → ℝ} (hl : ∀ j, 0 < l j)
    (hgram : Hᴴ * H = V * Matrix.diagonal (fun j ↦ (l j : ℂ)) * Vᴴ) :
    matrixLogDetRate snr H
        (V * Matrix.diagonal (fun j ↦ (waterfillPower ν snr (l j) : ℂ)) * Vᴴ) =
      ((Fintype.card Nt : ℝ) / (Fintype.card Nr : ℝ)) *
        ((1 / (Fintype.card Nt : ℝ)) * ∑ j : Nt, max (Real.log (snr * ν * l j)) 0) := by
  have hpos : ∀ j, 0 < 1 + snr * waterfillPower ν snr (l j) * l j := fun j ↦ by
    have hp := waterfillPower_nonneg ν snr (l j)
    have hlj := hl j
    positivity
  rw [matrixLogDetRate_unitary_diagonal snr H V hVl hVr _ l hgram hpos,
    sum_log_one_add_snr_mul_waterfillPower_eq (Fintype.card Nr) hν hsnr hl]

/-- Scalar KKT inequality for waterfilling: for $\nu > 0$, $\mathsf{SNR} > 0$, $\lambda \ge 0$, and
any non-negative power $q \ge 0$,
$\log(1 + \mathsf{SNR}\,q\,\lambda) \le
  \log(1 + \mathsf{SNR}\,p(\nu, \mathsf{SNR}, \lambda)\,\lambda)
  + \nu^{-1} (q - p(\nu, \mathsf{SNR}, \lambda))$. -/
theorem log_one_add_le_waterfillPower_add {ν snr l q : ℝ} (hν : 0 < ν) (hsnr : 0 < snr)
    (hl : 0 ≤ l) (hq : 0 ≤ q) :
    Real.log (1 + snr * q * l) ≤
      Real.log (1 + snr * waterfillPower ν snr l * l) +
        ν⁻¹ * (q - waterfillPower ν snr l) := by
  rcases hl.eq_or_lt with rfl | hl_pos
  · rw [waterfillPower_eq_zero_of_nonpos hsnr.le le_rfl]
    simp only [mul_zero, add_zero, Real.log_one, sub_zero, zero_add]
    exact mul_nonneg (inv_nonneg.mpr hν.le) hq
  · set p := waterfillPower ν snr l
    have hp_eq : p = max (ν - 1 / (snr * l)) 0 := waterfillPower_of_pos hsnr hl_pos
    have hp_nonneg : 0 ≤ p := waterfillPower_nonneg ν snr l
    have h1p : 0 < 1 + snr * p * l := by positivity
    have h1q : 0 < 1 + snr * q * l := by positivity
    have hratio : (1 + snr * q * l) / (1 + snr * p * l) - 1 =
        (snr * l / (1 + snr * p * l)) * (q - p) := by
      field_simp [h1p.ne']
      ring
    have hlog_le : Real.log (1 + snr * q * l) - Real.log (1 + snr * p * l) ≤
        (snr * l / (1 + snr * p * l)) * (q - p) := by
      rw [← Real.log_div h1q.ne' h1p.ne', ← hratio]
      exact Real.log_le_sub_one_of_pos (div_pos h1q h1p)
    have hcoeff_le : (snr * l / (1 + snr * p * l)) * (q - p) ≤ ν⁻¹ * (q - p) := by
      rcases le_total (ν - 1 / (snr * l)) 0 with hle | hge
      · have hp0 : p = 0 := by rw [hp_eq, max_eq_right hle]
        have hsnrl : snr * l ≤ ν⁻¹ := by
          have h' : ν ≤ (snr * l)⁻¹ := by
            simpa only [one_div] using sub_nonpos.mp hle
          exact (le_inv_comm₀ (mul_pos hsnr hl_pos) hν).mpr h'
        rw [hp0, mul_zero, zero_mul, add_zero, div_one, sub_zero]
        exact mul_le_mul_of_nonneg_right hsnrl hq
      · have hpsub : p = ν - 1 / (snr * l) := by rw [hp_eq, max_eq_left hge]
        have h1peq : 1 + snr * p * l = snr * ν * l := by
          rw [hpsub]
          have hsnrl : snr * l ≠ 0 := (mul_pos hsnr hl_pos).ne'
          field_simp [hsnrl]
          ring
        have hce : snr * l / (1 + snr * p * l) = ν⁻¹ := by
          rw [h1peq, inv_eq_one_div]
          have hsnrl : snr * l ≠ 0 := (mul_pos hsnr hl_pos).ne'
          field_simp [hsnrl, hν.ne']
        rw [hce]
    linarith

/-- Global optimality of the full-CSIT waterfilling power allocation over any non-negative power
allocation $q$ and non-negative Gram eigenvalues $\lambda_j \ge 0$ satisfying
$\sum_j q_j \le \sum_j p(\nu, \mathsf{SNR}, \lambda_j)$. -/
theorem sum_log_one_add_le_waterfillPower {Nt : Type*} [Fintype Nt] {ν snr : ℝ} (hν : 0 < ν)
    (hsnr : 0 < snr) {l q : Nt → ℝ} (hl : ∀ j, 0 ≤ l j) (hq : ∀ j, 0 ≤ q j)
    (hsum : ∑ j : Nt, q j ≤ ∑ j : Nt, waterfillPower ν snr (l j)) :
    ∑ j : Nt, Real.log (1 + snr * q j * l j) ≤
      ∑ j : Nt, Real.log (1 + snr * waterfillPower ν snr (l j) * l j) := by
  have hpt : ∑ j : Nt, Real.log (1 + snr * q j * l j) ≤
      ∑ j : Nt, (Real.log (1 + snr * waterfillPower ν snr (l j) * l j) +
        ν⁻¹ * (q j - waterfillPower ν snr (l j))) :=
    Finset.sum_le_sum fun j _ ↦ log_one_add_le_waterfillPower_add hν hsnr (hl j) (hq j)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hpt
  have hdiff : ν⁻¹ * (∑ j : Nt, q j - ∑ j : Nt, waterfillPower ν snr (l j)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hν.le) (sub_nonpos.mpr hsum)
  linarith

/-- The empirical spectral cumulative distribution function
$F_\lambda^{(N_{\mathrm{t}})}(x) = \frac{1}{N_{\mathrm{t}}} \#\{j : \lambda_j \le x\}$ of an
eigenvalue tuple $\lambda : N_{\mathrm{t}} \to \mathbb{R}$. -/
noncomputable def empiricalSpectralCDF {Nt : Type*} [Fintype Nt] (l : Nt → ℝ) (x : ℝ) : ℝ := by
  classical
  exact (1 / (Fintype.card Nt : ℝ)) *
    ((Finset.univ.filter fun j : Nt ↦ l j ≤ x).card : ℝ)

/-- Definitional unfolding of `empiricalSpectralCDF`. -/
theorem empiricalSpectralCDF_def {Nt : Type*} [Fintype Nt] (l : Nt → ℝ) (x : ℝ)
    [DecidablePred fun j : Nt ↦ l j ≤ x] :
    empiricalSpectralCDF l x =
      (1 / (Fintype.card Nt : ℝ)) *
        ((Finset.univ.filter fun j : Nt ↦ l j ≤ x).card : ℝ) := by
  unfold empiricalSpectralCDF
  congr

/-- The empirical spectral cumulative distribution function takes values in $[0, 1]$ on any
nonempty index type. -/
theorem empiricalSpectralCDF_mem_Icc {Nt : Type*} [Fintype Nt] [Nonempty Nt] (l : Nt → ℝ)
    (x : ℝ) :
    empiricalSpectralCDF l x ∈ Icc (0 : ℝ) 1 := by
  classical
  rw [empiricalSpectralCDF_def]
  have hcard : (0 : ℝ) < (Fintype.card Nt : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨by positivity, ?_⟩
  rw [one_div_mul_eq_div, div_le_one hcard]
  exact_mod_cast Finset.card_filter_le Finset.univ (fun j : Nt ↦ l j ≤ x)

/-- The empirical spectral probability measure
$\mu_\lambda^{(N_{\mathrm{t}})} = \frac{1}{N_{\mathrm{t}}} \sum_j \delta_{\lambda_j}$ associated
with an eigenvalue tuple $\lambda : N_{\mathrm{t}} \to \mathbb{R}$. -/
noncomputable def empiricalSpectralMeasure {Nt : Type*} [Fintype Nt] (l : Nt → ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / (Fintype.card Nt : ℝ)) • ∑ j : Nt, Measure.dirac (l j)

/-- Definitional unfolding of `empiricalSpectralMeasure`. -/
theorem empiricalSpectralMeasure_def {Nt : Type*} [Fintype Nt] (l : Nt → ℝ) :
    empiricalSpectralMeasure l =
      ENNReal.ofReal (1 / (Fintype.card Nt : ℝ)) • ∑ j : Nt, Measure.dirac (l j) := by
  rfl

private lemma finset_sum_dirac_apply {Nt : Type*} (s : Finset Nt) (l : Nt → ℝ) (A : Set ℝ) :
    (∑ j ∈ s, Measure.dirac (l j)) A = ∑ j ∈ s, Measure.dirac (l j) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma integrable_finset_sum_dirac {Nt : Type*} (s : Finset Nt) (l : Nt → ℝ)
    (f : ℝ → ℝ) :
    Integrable f (∑ j ∈ s, Measure.dirac (l j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (integrable_dirac (by simp)).add_measure ih

private lemma integral_finset_sum_dirac {Nt : Type*} (s : Finset Nt) (l : Nt → ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(∑ j ∈ s, Measure.dirac (l j)) = ∑ j ∈ s, f (l j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,
      integral_add_measure (integrable_dirac (by simp)) (integrable_finset_sum_dirac s l f),
      integral_dirac, ih, Finset.sum_insert ha]

/-- The cumulative distribution function of `empiricalSpectralMeasure l` on $(-\infty, x]$ equals
`empiricalSpectralCDF l x`. -/
theorem empiricalSpectralMeasure_Iic {Nt : Type*} [Fintype Nt] (l : Nt → ℝ) (x : ℝ) :
    empiricalSpectralMeasure l (Iic x) = ENNReal.ofReal (empiricalSpectralCDF l x) := by
  classical
  rw [empiricalSpectralMeasure_def, empiricalSpectralCDF_def, smul_apply,
    finset_sum_dirac_apply, smul_eq_mul, ENNReal.ofReal_mul (by positivity)]
  congr 1
  calc ∑ j : Nt, Measure.dirac (l j) (Iic x)
      = ∑ j : Nt, if l j ≤ x then (1 : ℝ≥0∞) else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply]
        simp [mem_Iic]
    _ = ((Finset.univ.filter fun j : Nt ↦ l j ≤ x).card : ℝ≥0∞) := by
        simp
    _ = ENNReal.ofReal ((Finset.univ.filter fun j : Nt ↦ l j ≤ x).card : ℝ) := by
        rw [ENNReal.ofReal_natCast]

/-- Integrating any real-valued function against `empiricalSpectralMeasure l` equals its finite
empirical average $\frac{1}{N_{\mathrm{t}}} \sum_j f(\lambda_j)$. -/
theorem integral_empiricalSpectralMeasure {Nt : Type*} [Fintype Nt] (l : Nt → ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(empiricalSpectralMeasure l) = (1 / (Fintype.card Nt : ℝ)) * ∑ j : Nt, f (l j) := by
  rw [empiricalSpectralMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, integral_finset_sum_dirac]

end Waterfilling

/-! ### Section III: Marčenko–Pastur Law, Waterfilling Cutoff, and Square-Ratio Singularity -/

section MarchenkoPasturCases

/-- Lower support edge $a(\beta) = (1 - \sqrt{\beta})^2$ of the Marčenko–Pastur law, recalled
from `ProbabilityTheory.marchenkoPasturLowerEdge`. -/
noncomputable abbrev mpLowerEdge : ℝ → ℝ :=
  ProbabilityTheory.marchenkoPasturLowerEdge

/-- Definitional unfolding of `mpLowerEdge`. -/
theorem mpLowerEdge_def (β : ℝ) : mpLowerEdge β = (1 - √β) ^ 2 :=
  marchenkoPasturLowerEdge_def β

/-- Upper support edge $b(\beta) = (1 + \sqrt{\beta})^2$ of the Marčenko–Pastur law, recalled
from `ProbabilityTheory.marchenkoPasturUpperEdge`. -/
noncomputable abbrev mpUpperEdge : ℝ → ℝ :=
  ProbabilityTheory.marchenkoPasturUpperEdge

/-- Definitional unfolding of `mpUpperEdge`. -/
theorem mpUpperEdge_def (β : ℝ) : mpUpperEdge β = (1 + √β) ^ 2 :=
  marchenkoPasturUpperEdge_def β

/-- The lower support edge $a(\beta)$ is always non-negative. -/
@[simp]
theorem mpLowerEdge_nonneg (β : ℝ) : 0 ≤ mpLowerEdge β :=
  marchenkoPasturLowerEdge_nonneg β

/-- The upper support edge $b(\beta)$ is always non-negative. -/
@[simp]
theorem mpUpperEdge_nonneg (β : ℝ) : 0 ≤ mpUpperEdge β :=
  (marchenkoPasturUpperEdge_pos β).le

/-- The lower support edge satisfies $a(\beta) \le b(\beta)$ for every $\beta \in \mathbb{R}$. -/
theorem mpLowerEdge_le_mpUpperEdge (β : ℝ) : mpLowerEdge β ≤ mpUpperEdge β :=
  marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge β

/-- At the square ratio $\beta = 1$, the lower support edge vanishes: $a(1) = 0$. -/
@[simp, grind =]
theorem mpLowerEdge_one : mpLowerEdge 1 = 0 := by
  simp [mpLowerEdge_def]

/-- At the square ratio $\beta = 1$, the upper support edge equals $4$: $b(1) = 4$. -/
@[simp, grind =]
theorem mpUpperEdge_one : mpUpperEdge 1 = 4 := by
  norm_num [mpUpperEdge_def]

/-- For $\beta > 0$, the lower edge $a(\beta) = (1 - \sqrt{\beta})^2$ is strictly positive if and
only if $\beta \ne 1$ (the soft-edge gap condition). -/
theorem mpLowerEdge_pos_iff {β : ℝ} (hβ : 0 < β) :
    0 < mpLowerEdge β ↔ β ≠ 1 := by
  rw [mpLowerEdge_def, sq_pos_iff, sub_ne_zero, ne_comm]
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ by rw [h, Real.sqrt_one]⟩
  have hsq := congrArg (· ^ 2) h
  simpa [Real.sq_sqrt hβ.le] using hsq

/-- The Marčenko–Pastur density
$f_\beta(\lambda) = \frac{\sqrt{(\lambda - a(\beta))(b(\beta) - \lambda)}}{2\pi\beta\lambda}$,
recalled from `ProbabilityTheory.marchenkoPasturDensity`. -/
noncomputable abbrev mpDensity : ℝ → ℝ → ℝ :=
  ProbabilityTheory.marchenkoPasturDensity

/-- For $\beta > 0$, `mpDensity β l` agrees everywhere on $\mathbb{R}$ with the radical quotient
$\frac{\sqrt{(\lambda - a(\beta))(b(\beta) - \lambda)}}{2\pi\beta\lambda}$. -/
theorem mpDensity_def {β : ℝ} (hβ : 0 < β) (l : ℝ) :
    mpDensity β l = √((l - mpLowerEdge β) * (mpUpperEdge β - l)) / (2 * π * β * l) :=
  marchenkoPasturDensity_eq_sqrt_div hβ l

/-- `mpDensity β` is measurable for every $\beta \in \mathbb{R}$. -/
@[fun_prop]
theorem measurable_mpDensity (β : ℝ) : Measurable (mpDensity β) :=
  measurable_marchenkoPasturDensity β

/-- `mpDensity β l` is non-negative for every $\beta, \lambda \in \mathbb{R}$. -/
theorem mpDensity_nonneg (β l : ℝ) : 0 ≤ mpDensity β l :=
  marchenkoPasturDensity_nonneg β l

/-- Exact bridge between `mpDensity` and `TauCeti.Probability.marchenkoPastur`: for any positive
aspect ratio $y > 0$, `marchenkoPastur y` is the origin atom of mass $((y - 1)/y)_+$ plus the
Lebesgue measure weighted by `mpDensity y`. -/
theorem marchenkoPastur_eq_withDensity_mpDensity {y : ℝ≥0} (hy : 0 < y) :
    marchenkoPastur y =
      ENNReal.ofReal (((y : ℝ) - 1) / (y : ℝ)) • Measure.dirac 0 +
        volume.withDensity fun x ↦ ENNReal.ofReal (mpDensity (y : ℝ) x) := by
  rw [marchenkoPastur_eq_withDensity hy]
  congr 2
  ext x
  rw [mpDensity_def (by exact_mod_cast hy), mpLowerEdge_def, mpUpperEdge_def,
    mul_comm (x - (1 - √(y : ℝ)) ^ 2)]

/-- For $0 < y \le 1$, `TauCeti.Probability.marchenkoPastur y` has no atom at the origin and is
purely the Lebesgue measure with density `mpDensity y`. -/
theorem marchenkoPastur_eq_withDensity_mpDensity_of_le_one {y : ℝ≥0} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    marchenkoPastur y = volume.withDensity fun x ↦ ENNReal.ofReal (mpDensity (y : ℝ) x) := by
  have hyR : (y : ℝ) ≤ 1 := by exact_mod_cast hy1
  have hatom : ENNReal.ofReal (((y : ℝ) - 1) / (y : ℝ)) = 0 :=
    ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hyR) y.coe_nonneg)
  rw [marchenkoPastur_eq_withDensity_mpDensity hy0, hatom, zero_smul, zero_add]

/-- Outside the closed support interval $[a(\beta), b(\beta)]$, the Marčenko–Pastur density
vanishes. -/
theorem mpDensity_eq_zero_of_notMem_Icc {β l : ℝ} (h : l ∉ Icc (mpLowerEdge β) (mpUpperEdge β)) :
    mpDensity β l = 0 :=
  marchenkoPasturDensity_of_notMem_Ioo (fun hmem ↦ h ⟨hmem.1.le, hmem.2.le⟩)

/-- The waterfilling cutoff eigenvalue
$\lambda_{\mathrm{cut}}(\beta, \mathsf{SNR}, \nu) = \frac{\beta}{\mathsf{SNR}\,\nu}$. -/
noncomputable def waterfillCutoff (β snr ν : ℝ) : ℝ :=
  β / (snr * ν)

/-- Definitional unfolding of `waterfillCutoff`. -/
theorem waterfillCutoff_def (β snr ν : ℝ) :
    waterfillCutoff β snr ν = β / (snr * ν) := by
  rfl

/-- For $\beta > 0$, $\mathsf{SNR} > 0$, and $\nu > 0$, the waterfilling cutoff is strictly
positive. -/
theorem waterfillCutoff_pos {β snr ν : ℝ} (hβ : 0 < β) (hsnr : 0 < snr) (hν : 0 < ν) :
    0 < waterfillCutoff β snr ν := by
  rw [waterfillCutoff_def]
  positivity

/-- The asymptotic full-CSIT capacity functional in positive-part form over $[a(\beta), b(\beta)]$:
$\beta \int_{a(\beta)}^{b(\beta)} (\log(\frac{\nu\,\mathsf{SNR}}{\beta}\lambda))^+
  f_\beta(\lambda)\,d\lambda$. -/
noncomputable def mpWaterfillCapacityPosPart (β snr ν : ℝ) : ℝ :=
  β * ∫ l in mpLowerEdge β..mpUpperEdge β,
    max (Real.log ((ν * snr / β) * l)) 0 * mpDensity β l

/-- Definitional unfolding of `mpWaterfillCapacityPosPart`. -/
theorem mpWaterfillCapacityPosPart_def (β snr ν : ℝ) :
    mpWaterfillCapacityPosPart β snr ν =
      β * ∫ l in mpLowerEdge β..mpUpperEdge β,
        max (Real.log ((ν * snr / β) * l)) 0 * mpDensity β l := by
  rfl

/-- The asymptotic full-CSIT capacity functional in truncated lower-limit form:
$\beta \int_{\max\{a(\beta), \lambda_{\mathrm{cut}}\}}^{b(\beta)}
  \log(\frac{\nu\,\mathsf{SNR}}{\beta}\lambda)\,f_\beta(\lambda)\,d\lambda$. -/
noncomputable def mpWaterfillCapacityIntegral (β snr ν : ℝ) : ℝ :=
  β * ∫ l in max (mpLowerEdge β) (waterfillCutoff β snr ν)..mpUpperEdge β,
    Real.log ((ν * snr / β) * l) * mpDensity β l

/-- Definitional unfolding of `mpWaterfillCapacityIntegral`. -/
theorem mpWaterfillCapacityIntegral_def (β snr ν : ℝ) :
    mpWaterfillCapacityIntegral β snr ν =
      β * ∫ l in max (mpLowerEdge β) (waterfillCutoff β snr ν)..mpUpperEdge β,
        Real.log ((ν * snr / β) * l) * mpDensity β l := by
  rfl

/-- Equivalence of the positive-part capacity integral `mpWaterfillCapacityPosPart` and the
truncated-support capacity integral `mpWaterfillCapacityIntegral` whenever
$\lambda_{\mathrm{cut}} \le b(\beta)$. -/
theorem mpWaterfillCapacityPosPart_eq_integral {β snr ν : ℝ} (hβ : 0 < β) (hsnr : 0 < snr)
    (hν : 0 < ν) (hcut : waterfillCutoff β snr ν ≤ mpUpperEdge β) :
    mpWaterfillCapacityPosPart β snr ν = mpWaterfillCapacityIntegral β snr ν := by
  rw [mpWaterfillCapacityPosPart_def, mpWaterfillCapacityIntegral_def]
  congr 1
  set c := max (mpLowerEdge β) (waterfillCutoff β snr ν)
  have hac : mpLowerEdge β ≤ c := le_max_left _ _
  have hcb : c ≤ mpUpperEdge β := max_le (mpLowerEdge_le_mpUpperEdge β) hcut
  have hzero_on : ∀ l ∈ Ioc (mpLowerEdge β) c,
      max (Real.log ((ν * snr / β) * l)) 0 * mpDensity β l = 0 := by
    intro l hl
    rw [mem_Ioc] at hl
    have hl0 : 0 < l := (mpLowerEdge_nonneg β).trans_lt hl.1
    have hle_cut : l ≤ waterfillCutoff β snr ν := by
      rcases le_total (mpLowerEdge β) (waterfillCutoff β snr ν) with h | h
      · simpa [c, max_eq_right h] using hl.2
      · have hceq : c = mpLowerEdge β := max_eq_left h
        linarith [hl.1, hl.2]
    have hprod_le : (ν * snr / β) * l ≤ 1 := by
      rw [waterfillCutoff_def, le_div_iff₀ (mul_pos hsnr hν)] at hle_cut
      rw [div_mul_eq_mul_div, div_le_one hβ]
      linarith
    have hprod_pos : 0 < (ν * snr / β) * l := by positivity
    rw [max_eq_right (Real.log_nonpos hprod_pos.le hprod_le), zero_mul]
  have hint1 : IntervalIntegrable
      (fun l ↦ max (Real.log ((ν * snr / β) * l)) 0 * mpDensity β l) volume
      (mpLowerEdge β) c := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hac]
    exact IntegrableOn.congr_fun integrableOn_zero
      (fun l hl ↦ (hzero_on l hl).symm) measurableSet_Ioc
  have hcut_pos : 0 < waterfillCutoff β snr ν := waterfillCutoff_pos hβ hsnr hν
  have hint2 : IntervalIntegrable
      (fun l ↦ max (Real.log ((ν * snr / β) * l)) 0 * mpDensity β l) volume
      c (mpUpperEdge β) := by
    have hlog_cont : ContinuousOn (fun l : ℝ ↦ Real.log ((ν * snr / β) * l))
        (Icc c (mpUpperEdge β)) := by
      refine ContinuousOn.log (continuousOn_const.mul continuousOn_id) fun l hl ↦ ?_
      have hl_pos : 0 < l := hcut_pos.trans_le ((le_max_right _ _).trans hl.1)
      positivity
    have hmp_cont : ContinuousOn (mpDensity β) (Icc c (mpUpperEdge β)) := by
      rw [funext (mpDensity_def hβ)]
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun l hl ↦ ?_
      have hl_pos : 0 < l := hcut_pos.trans_le ((le_max_right _ _).trans hl.1)
      positivity
    exact ((hlog_cont.sup continuousOn_const).mul hmp_cont).intervalIntegrable_of_Icc hcb
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hzero : ∫ l in mpLowerEdge β..c,
      max (Real.log ((ν * snr / β) * l)) 0 * mpDensity β l = 0 := by
    rw [intervalIntegral.integral_of_le hac]
    exact setIntegral_eq_zero_of_forall_eq_zero hzero_on
  rw [hzero, zero_add]
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le hcb]
  filter_upwards with l hl
  rw [mem_Ioc] at hl
  have hl_ge_cut : waterfillCutoff β snr ν ≤ l := (le_max_right _ _).trans hl.1.le
  have hprod_ge : 1 ≤ (ν * snr / β) * l := by
    rw [waterfillCutoff_def, div_le_iff₀ (mul_pos hsnr hν)] at hl_ge_cut
    rw [div_mul_eq_mul_div, one_le_div hβ]
    linarith
  rw [max_eq_left (Real.log_nonneg hprod_ge)]

/-- The asymptotic total-power constraint functional
$\int_{\max\{a(\beta), \lambda_{\mathrm{cut}}\}}^{b(\beta)}
  (\nu - \frac{\beta}{\mathsf{SNR}\,\lambda}) f_\beta(\lambda)\,d\lambda$. -/
noncomputable def mpPowerConstraintIntegral (β snr ν : ℝ) : ℝ :=
  ∫ l in max (mpLowerEdge β) (waterfillCutoff β snr ν)..mpUpperEdge β,
    (ν - β / (snr * l)) * mpDensity β l

/-- Definitional unfolding of `mpPowerConstraintIntegral`. -/
theorem mpPowerConstraintIntegral_def (β snr ν : ℝ) :
    mpPowerConstraintIntegral β snr ν =
      ∫ l in max (mpLowerEdge β) (waterfillCutoff β snr ν)..mpUpperEdge β,
        (ν - β / (snr * l)) * mpDensity β l := by
  rfl

/-! ### Section III-D: The Obstacle at the Square Ratio $\beta = 1$ -/

/-- The Marčenko–Pastur density at the square ratio $\beta = 1$:
$f_1(\lambda) = \frac{\sqrt{\lambda(4 - \lambda)}}{2\pi\lambda}$. -/
noncomputable def mpSquareDensity (l : ℝ) : ℝ :=
  √(l * (4 - l)) / (2 * π * l)

/-- Definitional unfolding of `mpSquareDensity`. -/
theorem mpSquareDensity_def (l : ℝ) :
    mpSquareDensity l = √(l * (4 - l)) / (2 * π * l) := by
  rfl

/-- `mpDensity 1` coincides with `mpSquareDensity`. -/
theorem mpDensity_one_eq_mpSquareDensity (l : ℝ) :
    mpDensity 1 l = mpSquareDensity l := by
  rw [mpDensity_def zero_lt_one, mpLowerEdge_one, mpUpperEdge_one, sub_zero, mul_one,
    mpSquareDensity_def]

/-- Simplified quotient-under-the-radical form of the square Marčenko–Pastur density on
$\lambda \in (0, 4]$:
$f_1(\lambda) = \frac{1}{2\pi}\sqrt{\frac{4 - \lambda}{\lambda}}$. -/
theorem mpSquareDensity_eq_sqrt_div {l : ℝ} (hl0 : 0 < l) :
    mpSquareDensity l = (1 / (2 * π)) * √((4 - l) / l) := by
  rw [mpSquareDensity_def, Real.sqrt_div' (4 - l) hl0.le,
    Real.sqrt_mul hl0.le (4 - l)]
  have hsqrt : √l ≠ 0 := (Real.sqrt_pos.mpr hl0).ne'
  have hsq : √l ^ 2 = l := Real.sq_sqrt hl0.le
  field_simp [hsqrt, Real.pi_ne_zero]
  rw [hsq]

/-- On the open support $(0, 4)$, `mpSquareDensity` is strictly positive. -/
theorem mpSquareDensity_pos {l : ℝ} (hl0 : 0 < l) (hl4 : l < 4) :
    0 < mpSquareDensity l := by
  rw [mpSquareDensity_def]
  have hprod : 0 < l * (4 - l) := mul_pos hl0 (by linarith)
  positivity

/-- At the upper support edge $\lambda = 4$, `mpSquareDensity` vanishes. -/
@[simp, grind =]
theorem mpSquareDensity_four : mpSquareDensity 4 = 0 := by
  simp [mpSquareDensity_def]

/-- Hard-edge blow-up at the square ratio: as $\lambda \downarrow 0$, the square Marčenko–Pastur
density diverges to $+\infty$ ($f_1(\lambda) \to +\infty$). -/
theorem tendsto_mpSquareDensity_zero_atTop :
    Tendsto mpSquareDensity (𝓝[>] 0) atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  let M : ℝ := max B 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  let δ : ℝ := min 2 (2 / ((2 * π * M) ^ 2))
  have hδ : 0 < δ := lt_min two_pos (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hδ] with l hl
  rw [mem_Ioo] at hl
  have hl2 : l ≤ 2 := hl.2.le.trans (min_le_left _ _)
  have hl_bound : l ≤ 2 / ((2 * π * M) ^ 2) := hl.2.le.trans (min_le_right _ _)
  have h4l : 2 ≤ 4 - l := by linarith
  have hquot : (2 * π * M) ^ 2 ≤ (4 - l) / l := by
    rw [le_div_iff₀ hl.1]
    have h1 := mul_le_mul_of_nonneg_left hl_bound (sq_nonneg (2 * π * M))
    rw [mul_div_cancel₀ _ (by positivity)] at h1
    linarith
  have hsqrt : 2 * π * M ≤ √((4 - l) / l) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * π * M)]
    exact Real.sqrt_le_sqrt hquot
  rw [mpSquareDensity_eq_sqrt_div hl.1]
  have hdiv : M ≤ (1 / (2 * π)) * √((4 - l) / l) := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  exact (le_max_left B 1).trans hdiv

/-- At the square ratio $\beta = 1$, for every finite $\mathsf{SNR} > 0$ and water level $\nu > 0$,
the lower integration limit $\max\{a(1), \lambda_{\mathrm{cut}}\}$ is strictly positive and equals
$\lambda_{\mathrm{cut}} = 1 / (\mathsf{SNR}\,\nu) > 0$. -/
theorem max_mpLowerEdge_one_waterfillCutoff {snr ν : ℝ} (hsnr : 0 < snr) (hν : 0 < ν) :
    max (mpLowerEdge 1) (waterfillCutoff 1 snr ν) = waterfillCutoff 1 snr ν ∧
      0 < waterfillCutoff 1 snr ν := by
  have hpos : 0 < waterfillCutoff 1 snr ν := waterfillCutoff_pos zero_lt_one hsnr hν
  rw [mpLowerEdge_one]
  exact ⟨max_eq_right hpos.le, hpos⟩

end MarchenkoPasturCases

end Papers.arxiv_2609_03356
