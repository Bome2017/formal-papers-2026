module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, "MISO
   Downlink with Fluid Antenna Multiple Access", arXiv:2605.23260 (v1),
   https://arxiv.org/abs/2605.23260. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Probability.Distributions.MonotonePushforward
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

import PaperLib.Probability.Distributions.GaussianSum
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Sum
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# MISO Downlink with Fluid Antenna Multiple Access: System Model and Channel Gain Laws

Formalization of the fluid-antenna geometry, Bessel spatial correlation model, constructive
displaced circularly symmetric complex Gaussian channel model, downlink multiuser signal model,
maximum-ratio transmission (MRT) and zero-forcing (ZF) linear precoding, per-port SINR and SIR,
and effective channel gain distributions from Section II, Section III, and Appendix A of
Papazafeiropoulos, *"MISO Downlink with Fluid Antenna Multiple Access"* (`arXiv:2605.23260v1`),
under standard Lean axioms.

## Main declarations

- **Section II.A — Fluid Antenna Geometry and Spatial Correlation**:
  - `portDisplacement`, `portDisplacement_one`, `portDisplacement_self`, `portDisplacement_sub`,
    `portDisplacement_succ_sub`, `monotone_portDisplacement`: uniform port displacements
    $d_k = \frac{k - 1}{N - 1} W \lambda$.
  - `spatialCorrelationCoeff`, `spatialCorrelationMatrix`, `spatialCorrelationCoeff_comm`,
    `spatialCorrelationCoeff_self`, `abs_spatialCorrelationCoeff_le_one`,
    `spatialCorrelationCoeff_eq_of_pos`, `spatialCorrelationMatrix_comm`,
    `spatialCorrelationMatrix_self`: Bessel spatial correlation and covariance matrix
    $\beta_u J_0\!\left(\frac{2\pi}{\lambda} |d_k - d_\ell|\right) \mathbf{I}_M$.
  - `portCorrelationMu`, `portCorrelationMu_one`, `portCorrelationMu_eq_spatialCorrelationCoeff`,
    `abs_portCorrelationMu_le_one`, `portCorrelationMu_mem_Icc`: reference-port correlation
    $\mu_k = J_0\!\left(2\pi W \frac{k-1}{N-1}\right)$.
  - `displacedGaussianVec`, `portChannelVec`, `hasLaw_displacedGaussianVec`,
    `hasLaw_portChannelVec`, `integral_portChannelVec_mul_conj_ref`,
    `integral_portChannelVec_mul_conj_of_ne`: constructive displaced channel model
    $\mathbf{h}_{u,k} = \sqrt{\beta_u}\left(\mu_k \mathbf{x}_{u,0} +
    \sqrt{1 - \mu_k^2}\,\mathbf{x}_{u,k}\right)$, complex Gaussian law preservation, and
    cross-covariances.
- **Section II.B, II.C, II.D — Downlink Signal Model, MRT/ZF Precoding, SINR, and SIR**:
  - `hermitianInner`, `vecNormSq`, `vecNorm`, `hermitianInner_self_eq_vecNormSq`,
    `norm_hermitianInner_sq_le`: complex inner product $\mathbf{h}^{\mathsf{H}}\mathbf{w}$ and
    Euclidean norm on $\mathbb{C}^M$.
  - `transmitSignal`, `receivedSignal`, `receivedSignal_eq_desired_add_interference_add_noise`:
    downlink superposition and desired-signal / multiuser-interference / noise decomposition.
  - `portSINR`, `portSIRGeneral`, `desiredPower`, `interferencePower`, `portSIR`,
    `portSINR_zero_noise`, `tendsto_portSINR_zero_noise`, `portSIRGeneral_const_power`,
    `portSIR_scale_channel`: per-port SINR and SIR.
  - `mrtPrecoder`, `vecNormSq_mrtPrecoder`, `hermitianInner_mrtPrecoder`,
    `desiredPower_ref_mrtPrecoder`: MRT beamforming and reference-port array gain.
  - `zfUnnormalizedMatrix`, `zfUnnormalizedCol`, `zfPrecoder`, `vecNormSq_zfPrecoder`,
    `conjTranspose_mul_zfUnnormalizedMatrix`, `hermitianInner_ref_zfUnnormalizedCol`,
    `hermitianInner_ref_zfPrecoder_of_ne`, `interferencePower_ref_zfPrecoder`,
    `desiredPower_ref_zfPrecoder`, `hermitianInner_displaced_zfPrecoder_of_ne`,
    `desiredPower_displaced_zfPrecoder_of_ne`: reference-port ZF beamforming, unit-norm
    normalization, interference cancellation, desired signal power, and displaced-port residual
    interference.
- **Section III & Appendix A — Effective Channel Gain Laws and Non-Reference Port Analysis**:
  - `hasLaw_desiredPower_ref_mrt`: under
    $\mathbf{g}_{u,1} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$, the reference-port MRT desired
    power $|\mathbf{g}_{u,1}^{\mathsf{H}} \mathbf{w}_u^{\mathrm{MRT}}|^2 = \|\mathbf{g}_{u,1}\|^2$
    has law $\Gamma(M, 1)$.
  - `hasLaw_hermitianInner_of_vecNormSq_eq_one`, `hasLaw_desiredPower_of_vecNormSq_eq_one`:
    projection of $\mathbf{g} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$ onto any deterministic
    unit vector $\mathbf{w}$ has law $\mathcal{CN}(0, 1)$, and its squared modulus has law
    $\mathrm{Exp}(1) = \Gamma(1, 1)$.
  - `hasLaw_sum_expMeasure_eq_gammaMeasure`: the sum of $L \ge 1$ independent $\mathrm{Exp}(1)$
    interference terms has law $\Gamma(L, 1)$.
  - `hasLaw_subspace_proj_properComplexGaussianMeasure`,
    `vecNormSq_conjTranspose_mul_mulVec_of_mul_conjTranspose_eq_one`,
    `hasLaw_vecNormSq_subspace_proj`: isometric subspace projection $\mathbf{Q}\mathbf{g} \sim
    \mathcal{CN}(\mathbf{0}, \mathbf{I}_d)$ and $\|\mathbf{Q}\mathbf{g}\|^2 \sim \Gamma(d, 1)$.
  - `desiredPower_ref_zfPrecoder_eq_vecNormSq_proj`, `hasLaw_desiredPower_ref_zf`: exact co-user
    nullspace projection identity $U_1^{\mathrm{ZF}} = \|\mathbf{P}_u^\perp \mathbf{h}_{u,1}\|^2 =
    \|\mathbf{Q}\mathbf{h}_{u,1}\|^2$ and end-to-end reference-port ZF desired-gain law
    $U_1^{\mathrm{ZF}} \sim \Gamma(M - U + 1, 1)$ under mutually independent
    $\mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$ reference-port channels ($1 \le U \le M$).
  - `hasLaw_desiredPower_displaced_zero_unit`, `counterexample_nonref_port_gain_ne_gammaMeasure`:
    at an uncorrelated non-reference port ($\mu_k = 0$), projection onto any deterministic unit
    beamformer has law $\Gamma(1, 1) \neq \Gamma(M, 1)$ for $M \ge 2$.

## Source correspondence

- Section II.A, Equations (1)–(5): `portDisplacement` through
  `integral_portChannelVec_mul_conj_of_ne`.
- Section II.B–II.D, Equations (6)–(19): `hermitianInner` through
  `desiredPower_displaced_zfPrecoder_of_ne`.
- Section III.A–III.B, Equations (21)–(23), (33)–(36) and Appendix A, Equations (59)–(64):
  `hasLaw_desiredPower_ref_mrt` through `counterexample_nonref_port_gain_ne_gammaMeasure`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder Matrix ENNReal NNReal Topology

namespace Papers.arxiv_2605_23260

/-! ### 1. Fluid Antenna Geometry and Bessel Spatial Correlation -/

/-- Displacement $d_k = \frac{k - 1}{N - 1} W \lambda$ of the $k$-th fluid-antenna port along a
one-dimensional aperture of length $W \lambda$ with $N$ uniformly distributed ports. -/
@[expose, nolint defsWithUnderscore]
def portDisplacement (W lam : ℝ) (N k : ℕ) : ℝ :=
  (((k : ℝ) - 1) / ((N : ℝ) - 1)) * (W * lam)

/-- Definitional unfolding of `portDisplacement`. -/
theorem portDisplacement_def (W lam : ℝ) (N k : ℕ) :
    portDisplacement W lam N k = (((k : ℝ) - 1) / ((N : ℝ) - 1)) * (W * lam) := rfl

/-- The reference port $k = 1$ has zero displacement $d_1 = 0$. -/
@[simp]
theorem portDisplacement_one (W lam : ℝ) (N : ℕ) :
    portDisplacement W lam N 1 = 0 := by simp [portDisplacement]

/-- At the final port $k = N$ (with $1 < N$), the displacement equals $d_N = W \lambda$. -/
theorem portDisplacement_self (W lam : ℝ) {N : ℕ} (hN : 1 < N) :
    portDisplacement W lam N N = W * lam := by
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith [show (1 : ℝ) < (N : ℝ) from Nat.one_lt_cast.mpr hN]
  simp [portDisplacement, div_self hN1]

/-- Difference between displacements at ports $k$ and $\ell$:
$d_k - d_\ell = \frac{k - \ell}{N - 1} W \lambda$. -/
theorem portDisplacement_sub (W lam : ℝ) (N k l : ℕ) :
    portDisplacement W lam N k - portDisplacement W lam N l =
      (((k : ℝ) - (l : ℝ)) / ((N : ℝ) - 1)) * (W * lam) := by
  simp only [portDisplacement]; ring

/-- Uniform inter-port spacing $d_{k+1} - d_k = \frac{W \lambda}{N - 1}$. -/
theorem portDisplacement_succ_sub (W lam : ℝ) (N k : ℕ) :
    portDisplacement W lam N (k + 1) - portDisplacement W lam N k =
      (W * lam) / ((N : ℝ) - 1) := by
  rw [portDisplacement_sub]; push_cast; ring

/-- The port displacement $k \mapsto d_k$ is monotone when $0 \le W$, $0 \le \lambda$, and
$1 < N$. -/
theorem monotone_portDisplacement {W lam : ℝ} (hW : 0 ≤ W) (hlam : 0 ≤ lam) {N : ℕ}
    (hN : 1 < N) : Monotone (portDisplacement W lam N) := fun k l hkl ↦ by
  have hN1 : 0 < (N : ℝ) - 1 := by linarith [show (1 : ℝ) < (N : ℝ) from Nat.one_lt_cast.mpr hN]
  have hkl' : (k : ℝ) - 1 ≤ (l : ℝ) - 1 := sub_le_sub_right (Nat.cast_le.mpr hkl) 1
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hkl' hN1.le) (mul_nonneg hW hlam)

/-- Spatial correlation coefficient $J_0\!\left(\frac{2\pi}{\lambda} |d_k - d_\ell|\right)$ between
ports $k$ and $\ell$ in an azimuthally isotropic 2D scattering environment. -/
@[expose, nolint defsWithUnderscore]
def spatialCorrelationCoeff (W lam : ℝ) (N k l : ℕ) : ℝ :=
  Real.besselJ 0 ((2 * Real.pi / lam) * |portDisplacement W lam N k - portDisplacement W lam N l|)

/-- Definitional unfolding of `spatialCorrelationCoeff`. -/
theorem spatialCorrelationCoeff_def (W lam : ℝ) (N k l : ℕ) :
    spatialCorrelationCoeff W lam N k l =
      Real.besselJ 0
        ((2 * Real.pi / lam) * |portDisplacement W lam N k - portDisplacement W lam N l|) := rfl

/-- Symmetry of the spatial correlation coefficient across port indices $k$ and $\ell$. -/
theorem spatialCorrelationCoeff_comm (W lam : ℝ) (N k l : ℕ) :
    spatialCorrelationCoeff W lam N k l = spatialCorrelationCoeff W lam N l k := by
  simp only [spatialCorrelationCoeff, abs_sub_comm]

/-- Unit self-correlation at any port $k$: $J_0(0) = 1$. -/
@[simp]
theorem spatialCorrelationCoeff_self (W lam : ℝ) (N k : ℕ) :
    spatialCorrelationCoeff W lam N k k = 1 := by simp [spatialCorrelationCoeff]

/-- The spatial correlation coefficient lies in $[-1, 1]$ in absolute value. -/
theorem abs_spatialCorrelationCoeff_le_one (W lam : ℝ) (N k l : ℕ) :
    |spatialCorrelationCoeff W lam N k l| ≤ 1 := by
  simpa [spatialCorrelationCoeff] using
    Real.abs_besselJ_int_le_one 0
      ((2 * Real.pi / lam) * |portDisplacement W lam N k - portDisplacement W lam N l|)

/-- For positive carrier wavelength $\lambda > 0$, $\lambda$ cancels from the spatial correlation
coefficient, leaving $J_0\!\left(2\pi \left|\frac{k - \ell}{N - 1} W\right|\right)$. -/
theorem spatialCorrelationCoeff_eq_of_pos (W : ℝ) {lam : ℝ} (hlam : 0 < lam) (N k l : ℕ) :
    spatialCorrelationCoeff W lam N k l =
      Real.besselJ 0 (2 * Real.pi * |(((k : ℝ) - (l : ℝ)) / ((N : ℝ) - 1)) * W|) := by
  rw [spatialCorrelationCoeff, portDisplacement_sub]
  congr 1
  rw [show (((k : ℝ) - (l : ℝ)) / ((N : ℝ) - 1)) * (W * lam) =
      ((((k : ℝ) - (l : ℝ)) / ((N : ℝ) - 1)) * W) * lam by ring,
    abs_mul, abs_of_pos hlam]
  field_simp [hlam.ne']

/-- Spatial correlation matrix $\mathbb{E}[\mathbf{h}_{u,k}\mathbf{h}_{u,\ell}^{\mathsf{H}}] =
\beta_u J_0\!\left(\frac{2\pi}{\lambda}|d_k - d_\ell|\right) \mathbf{I}_M$ between the $M$-antenna
channel vectors at ports $k$ and $\ell$ of user $u$. -/
@[expose, nolint defsWithUnderscore]
def spatialCorrelationMatrix (beta_u W lam : ℝ) (M N k l : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  ((beta_u * spatialCorrelationCoeff W lam N k l : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)

/-- Definitional unfolding of `spatialCorrelationMatrix`. -/
theorem spatialCorrelationMatrix_def (beta_u W lam : ℝ) (M N k l : ℕ) :
    spatialCorrelationMatrix beta_u W lam M N k l =
      ((beta_u * spatialCorrelationCoeff W lam N k l : ℝ) : ℂ) •
        (1 : Matrix (Fin M) (Fin M) ℂ) := rfl

/-- Symmetry of the spatial correlation matrix in the port indices $k$ and $\ell$. -/
theorem spatialCorrelationMatrix_comm (beta_u W lam : ℝ) (M N k l : ℕ) :
    spatialCorrelationMatrix beta_u W lam M N k l =
      spatialCorrelationMatrix beta_u W lam M N l k := by
  simp only [spatialCorrelationMatrix, spatialCorrelationCoeff_comm]

/-- At $k = \ell$, the spatial correlation matrix equals $\beta_u \mathbf{I}_M$. -/
@[simp]
theorem spatialCorrelationMatrix_self (beta_u W lam : ℝ) (M N k : ℕ) :
    spatialCorrelationMatrix beta_u W lam M N k k =
      (beta_u : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by simp [spatialCorrelationMatrix]

/-- Reference-port correlation parameter $\mu_k = J_0\!\left(2\pi W \frac{k - 1}{N - 1}\right)$
measuring the spatial correlation between port $k$ and the reference port $1$. -/
@[expose, nolint defsWithUnderscore]
def portCorrelationMu (W : ℝ) (N k : ℕ) : ℝ :=
  Real.besselJ 0 (2 * Real.pi * W * (((k : ℝ) - 1) / ((N : ℝ) - 1)))

/-- Definitional unfolding of `portCorrelationMu`. -/
theorem portCorrelationMu_def (W : ℝ) (N k : ℕ) :
    portCorrelationMu W N k =
      Real.besselJ 0 (2 * Real.pi * W * (((k : ℝ) - 1) / ((N : ℝ) - 1))) := rfl

/-- At the reference port $k = 1$, $\mu_1 = J_0(0) = 1$. -/
@[simp]
theorem portCorrelationMu_one (W : ℝ) (N : ℕ) :
    portCorrelationMu W N 1 = 1 := by simp [portCorrelationMu]

/-- For $W \ge 0$, $\lambda > 0$, $1 < N$, and $1 \le k$, $\mu_k$ coincides with the spatial
correlation coefficient `spatialCorrelationCoeff W lam N k 1` relative to the reference port $1$. -/
theorem portCorrelationMu_eq_spatialCorrelationCoeff {W lam : ℝ} (hW : 0 ≤ W) (hlam : 0 < lam)
    {N k : ℕ} (hN : 1 < N) (hk : 1 ≤ k) :
    portCorrelationMu W N k = spatialCorrelationCoeff W lam N k 1 := by
  rw [spatialCorrelationCoeff_eq_of_pos W hlam N k 1, portCorrelationMu, Nat.cast_one]
  have hN1 : 0 < (N : ℝ) - 1 := by linarith [show (1 : ℝ) < (N : ℝ) from Nat.one_lt_cast.mpr hN]
  have hk1 : 0 ≤ (k : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ (k : ℝ) from Nat.one_le_cast.mpr hk]
  rw [abs_of_nonneg (mul_nonneg (div_nonneg hk1 hN1.le) hW)]; ring_nf

/-- Uniform Bessel bound $|\mu_k| \le 1$. -/
theorem abs_portCorrelationMu_le_one (W : ℝ) (N k : ℕ) :
    |portCorrelationMu W N k| ≤ 1 := by
  simpa [portCorrelationMu] using
    Real.abs_besselJ_int_le_one 0 (2 * Real.pi * W * (((k : ℝ) - 1) / ((N : ℝ) - 1)))

/-- The reference-port correlation parameter satisfies $\mu_k \in [-1, 1]$. -/
theorem portCorrelationMu_mem_Icc (W : ℝ) (N k : ℕ) :
    portCorrelationMu W N k ∈ Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_portCorrelationMu_le_one W N k)

/-- Nonnegativity $0 \le 1 - \mu_k^2$ of the innovation variance factor. -/
theorem one_sub_portCorrelationMu_sq_nonneg (W : ℝ) (N k : ℕ) :
    0 ≤ 1 - portCorrelationMu W N k ^ 2 := by
  have h := abs_portCorrelationMu_le_one W N k
  nlinarith [sq_abs (portCorrelationMu W N k), abs_nonneg (portCorrelationMu W N k)]

/-- Upper bound $1 - \mu_k^2 \le 1$ on the innovation variance factor. -/
theorem one_sub_portCorrelationMu_sq_le_one (W : ℝ) (N k : ℕ) :
    1 - portCorrelationMu W N k ^ 2 ≤ 1 := by
  linarith [sq_nonneg (portCorrelationMu W N k)]

/-! ### 2. Constructive Displaced Complex Gaussian Channel Model -/

/-- Normalized displaced Gaussian channel vector
$\mathbf{g}_{u,k} = \mu \mathbf{x}_0 + \sqrt{1 - \mu^2}\,\mathbf{x}_k \in \mathbb{C}^M$. -/
@[expose, nolint defsWithUnderscore]
def displacedGaussianVec {M : ℕ} (mu : ℝ) (x0 xk : Fin M → ℂ) : Fin M → ℂ :=
  fun m ↦ (mu : ℂ) * x0 m + (Real.sqrt (1 - mu ^ 2) : ℂ) * xk m

/-- Definitional unfolding of `displacedGaussianVec`. -/
theorem displacedGaussianVec_def {M : ℕ} (mu : ℝ) (x0 xk : Fin M → ℂ) :
    displacedGaussianVec mu x0 xk =
      fun m ↦ (mu : ℂ) * x0 m + (Real.sqrt (1 - mu ^ 2) : ℂ) * xk m := rfl

/-- Coordinate evaluation of `displacedGaussianVec`. -/
@[simp]
theorem displacedGaussianVec_apply {M : ℕ} (mu : ℝ) (x0 xk : Fin M → ℂ) (m : Fin M) :
    displacedGaussianVec mu x0 xk m =
      (mu : ℂ) * x0 m + (Real.sqrt (1 - mu ^ 2) : ℂ) * xk m := rfl

/-- At the reference port ($\mu = 1$), `displacedGaussianVec 1 x0 xk = x0`. -/
@[simp]
theorem displacedGaussianVec_one {M : ℕ} (x0 xk : Fin M → ℂ) :
    displacedGaussianVec 1 x0 xk = x0 := by ext m; simp [displacedGaussianVec]

/-- At an uncorrelated port ($\mu = 0$), `displacedGaussianVec 0 x0 xk = xk`. -/
@[simp]
theorem displacedGaussianVec_zero {M : ℕ} (x0 xk : Fin M → ℂ) :
    displacedGaussianVec 0 x0 xk = xk := by ext m; simp [displacedGaussianVec]

/-- Constructive complex baseband channel vector
$\mathbf{h}_{u,k} = \sqrt{\beta_u}\left(\mu_k \mathbf{x}_{u,0} +
\sqrt{1 - \mu_k^2}\,\mathbf{x}_{u,k}\right) \in \mathbb{C}^M$ at port $k$ of user $u$. -/
@[expose, nolint defsWithUnderscore]
def portChannelVec {M : ℕ} (beta_u mu : ℝ) (x0 xk : Fin M → ℂ) : Fin M → ℂ :=
  fun m ↦ (Real.sqrt beta_u : ℂ) * displacedGaussianVec mu x0 xk m

/-- Definitional unfolding of `portChannelVec`. -/
theorem portChannelVec_def {M : ℕ} (beta_u mu : ℝ) (x0 xk : Fin M → ℂ) :
    portChannelVec beta_u mu x0 xk =
      fun m ↦ (Real.sqrt beta_u : ℂ) * displacedGaussianVec mu x0 xk m := rfl

/-- Coordinate evaluation of `portChannelVec`. -/
@[simp]
theorem portChannelVec_apply {M : ℕ} (beta_u mu : ℝ) (x0 xk : Fin M → ℂ) (m : Fin M) :
    portChannelVec beta_u mu x0 xk m =
      (Real.sqrt beta_u : ℂ) * displacedGaussianVec mu x0 xk m := rfl

/-- At $\mu = 1$, the constructive channel model reduces to $\sqrt{\beta_u}\,\mathbf{x}_{u,0}$. -/
@[simp]
theorem portChannelVec_one {M : ℕ} (beta_u : ℝ) (x0 xk : Fin M → ℂ) :
    portChannelVec beta_u 1 x0 xk = fun m ↦ (Real.sqrt beta_u : ℂ) * x0 m := by
  ext m; simp [portChannelVec]

/-- At $\mu = 0$, the constructive channel model reduces to $\sqrt{\beta_u}\,\mathbf{x}_{u,k}$. -/
@[simp]
theorem portChannelVec_zero {M : ℕ} (beta_u : ℝ) (x0 xk : Fin M → ℂ) :
    portChannelVec beta_u 0 x0 xk = fun m ↦ (Real.sqrt beta_u : ℂ) * xk m := by
  ext m; simp [portChannelVec]

private lemma hasLaw_real_scale_properComplexGaussianMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} {X : Ω → Fin M → ℂ}
    (hX : HasLaw X (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P) (c : ℝ) :
    HasLaw (fun ω m ↦ (c : ℂ) * X ω m)
      (properComplexGaussianMeasure (0 : Fin M → ℂ) (((c ^ 2 : ℝ) : ℂ) • 1)) P := by
  let L : Matrix (Fin M) (Fin M) ℂ := (c : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
  have hlaw := hX.affine_properComplexGaussianMeasure Matrix.PosSemidef.one L 0
  have hfun : (fun ω ↦ L *ᵥ X ω + 0) = fun ω m ↦ (c : ℂ) * X ω m := by
    ext ω m; simp [L, Matrix.smul_mulVec]
  have hmean : L *ᵥ (0 : Fin M → ℂ) + 0 = 0 := by simp
  have hcov : L * (1 : Matrix (Fin M) (Fin M) ℂ) * Lᴴ =
      (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by
    ext i j; simp [L, Matrix.conjTranspose_smul, sq, mul_assoc]
  rwa [hfun, hmean, hcov] at hlaw

private lemma complexGaussianRealCovariance_real_smul_one {M : ℕ} (a : ℝ) :
    complexGaussianRealCovariance (((a : ℂ)) • (1 : Matrix (Fin M) (Fin M) ℂ)) =
      a • complexGaussianRealCovariance (1 : Matrix (Fin M) (Fin M) ℂ) := by
  ext i j; cases i <;> cases j <;> simp [Matrix.smul_apply] <;> ring

/-- If $\mathbf{x}_0, \mathbf{x}_k \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$ are independent and
$|\mu| \le 1$, then $\mu \mathbf{x}_0 + \sqrt{1 - \mu^2}\,\mathbf{x}_k$ has law
$\mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$. -/
theorem hasLaw_displacedGaussianVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    {mu : ℝ} (hmu : |mu| ≤ 1) {x0 xk : Ω → Fin M → ℂ}
    (hx0 : HasLaw x0 (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P)
    (hxk : HasLaw xk (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P)
    (hind : IndepFun x0 xk P) :
    HasLaw (fun ω ↦ displacedGaussianVec mu (x0 ω) (xk ω))
      (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P := by
  have h1mu : 0 ≤ 1 - mu ^ 2 := by nlinarith [sq_abs mu, abs_nonneg mu]
  let u0 : Ω → Fin M → ℂ := fun ω m ↦ (mu : ℂ) * x0 ω m
  let uk : Ω → Fin M → ℂ := fun ω m ↦ (Real.sqrt (1 - mu ^ 2) : ℂ) * xk ω m
  have hu0 := hasLaw_real_scale_properComplexGaussianMeasure hx0 mu
  have huk : HasLaw uk
      (properComplexGaussianMeasure (0 : Fin M → ℂ) (((1 - mu ^ 2 : ℝ) : ℂ) • 1)) P := by
    have h := hasLaw_real_scale_properComplexGaussianMeasure hxk (Real.sqrt (1 - mu ^ 2))
    rwa [Real.sq_sqrt h1mu] at h
  have hu0_real := hu0.complexToRealEuclidean_properComplexGaussianMeasure
  have huk_real := huk.complexToRealEuclidean_properComplexGaussianMeasure
  rw [map_zero] at hu0_real huk_real
  have hm (c : ℂ) : Measurable fun v : Fin M → ℂ ↦
      complexToRealEuclidean (Fin M) fun m ↦ c * v m :=
    (complexToRealEuclidean (Fin M)).continuous.measurable.comp (by fun_prop)
  have hind_real := hind.comp (hm mu) (hm (Real.sqrt (1 - mu ^ 2)))
  have hpsd (a : ℝ) (ha : 0 ≤ a) : (complexGaussianRealCovariance
      (((a : ℂ)) • (1 : Matrix (Fin M) (Fin M) ℂ))).PosSemidef := by
    rw [complexGaussianRealCovariance_real_smul_one]
    exact ((posSemidef_complexGaussianRealCovariance_iff (1 : Matrix (Fin M) (Fin M) ℂ)).2
      Matrix.PosSemidef.one).smul ha
  have hsum_real := hind_real.hasLaw_add_multivariateGaussian_zero hu0_real huk_real
    (hpsd (mu ^ 2) (sq_nonneg mu)) (hpsd (1 - mu ^ 2) h1mu)
  rw [complexGaussianRealCovariance_real_smul_one, complexGaussianRealCovariance_real_smul_one,
    ← add_smul, add_sub_cancel, one_smul] at hsum_real
  have hback : HasLaw
      (fun ω ↦ (complexToRealEuclidean (Fin M)).symm
        (complexToRealEuclidean (Fin M) (u0 ω) + complexToRealEuclidean (Fin M) (uk ω)))
      (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P := by
    rw [properComplexGaussianMeasure_def, map_zero]
    exact (HasLaw.mk (complexToRealEuclidean (Fin M)).symm.continuous.measurable.aemeasurable
      rfl).fun_comp hsum_real
  convert hback using 1; ext ω m
  rw [← map_add (complexToRealEuclidean (Fin M)), ContinuousLinearEquiv.symm_apply_apply]; rfl

/-- If $\mathbf{x}_0, \mathbf{x}_k \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$ are independent,
$|\mu| \le 1$, and $\beta_u \ge 0$, then $\mathbf{h}_{u,k}$ has law
$\mathcal{CN}(\mathbf{0}, \beta_u \mathbf{I}_M)$. -/
theorem hasLaw_portChannelVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    {beta_u mu : ℝ} (hbeta : 0 ≤ beta_u) (hmu : |mu| ≤ 1) {x0 xk : Ω → Fin M → ℂ}
    (hx0 : HasLaw x0 (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P)
    (hxk : HasLaw xk (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P)
    (hind : IndepFun x0 xk P) :
    HasLaw (fun ω ↦ portChannelVec beta_u mu (x0 ω) (xk ω))
      (properComplexGaussianMeasure (0 : Fin M → ℂ) ((beta_u : ℂ) • 1)) P := by
  have h := hasLaw_real_scale_properComplexGaussianMeasure
    (hasLaw_displacedGaussianVec hmu hx0 hxk hind) (Real.sqrt beta_u)
  rwa [Real.sq_sqrt hbeta] at h

private lemma integrable_coord_of_hasLaw_properComplexGaussianMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ} {X : Ω → Fin M → ℂ}
    (hX : HasLaw X (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P) (m : Fin M) :
    Integrable (fun ω ↦ X ω m) P := by
  have hm := (memLp_apply_properComplexGaussianMeasure (0 : Fin M → ℂ) 1 m 1
    (by simp)).integrable le_rfl
  rw [← hX.map_eq] at hm
  exact (integrable_map_measure hm.aestronglyMeasurable hX.aemeasurable).mp hm

private lemma integral_coord_of_hasLaw_properComplexGaussianMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ} {X : Ω → Fin M → ℂ}
    (hX : HasLaw X (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P) (m : Fin M) :
    ∫ ω, X ω m ∂P = 0 := by
  rw [show (fun ω ↦ X ω m) = (fun z : Fin M → ℂ ↦ z m) ∘ X from rfl,
    hX.integral_comp (measurable_pi_apply m).aestronglyMeasurable,
    ← eval_integral (fun i ↦
      (memLp_apply_properComplexGaussianMeasure (0 : Fin M → ℂ) 1 i 1 (by simp)).integrable le_rfl),
    integral_id_properComplexGaussianMeasure, Pi.zero_apply]

private lemma integrable_mul_conj_of_hasLaw_properComplexGaussianMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ} {X : Ω → Fin M → ℂ}
    (hX : HasLaw X (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P) (m n : Fin M) :
    Integrable (fun ω ↦ X ω m * star (X ω n)) P := by
  have hm := integrable_mul_conj_sub_properComplexGaussianMeasure (0 : Fin M → ℂ) 1 m n
  simp only [Pi.zero_apply, sub_zero, ← hX.map_eq] at hm
  exact (integrable_map_measure hm.aestronglyMeasurable hX.aemeasurable).mp hm

private lemma integral_mul_conj_of_hasLaw_properComplexGaussianMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ} {X : Ω → Fin M → ℂ}
    (hX : HasLaw X (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P) (m n : Fin M) :
    ∫ ω, X ω m * star (X ω n) ∂P = if m = n then 1 else 0 := by
  have hm := integrable_mul_conj_sub_properComplexGaussianMeasure (0 : Fin M → ℂ) 1 m n
  simp only [Pi.zero_apply, sub_zero] at hm
  rw [show (fun ω ↦ X ω m * star (X ω n)) = (fun z : Fin M → ℂ ↦ z m * star (z n)) ∘ X from rfl,
    hX.integral_comp hm.aestronglyMeasurable]
  simpa [Matrix.one_apply] using integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin M → ℂ)
    (C := (1 : Matrix (Fin M) (Fin M) ℂ)) Matrix.PosSemidef.one m n

private lemma integrable_mul_conj_of_indepFun_properComplexGaussianMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ} {X Y : Ω → Fin M → ℂ}
    (hX : HasLaw X (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P)
    (hY : HasLaw Y (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P)
    (hXY : IndepFun X Y P) (m n : Fin M) :
    Integrable (fun ω ↦ X ω m * star (Y ω n)) P :=
  (hXY.comp (measurable_pi_apply m)
    (continuous_star.measurable.comp (measurable_pi_apply n))).integrable_mul
    (integrable_coord_of_hasLaw_properComplexGaussianMeasure hX m)
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp
      (integrable_coord_of_hasLaw_properComplexGaussianMeasure hY n))

private lemma integral_mul_conj_of_indepFun_properComplexGaussianMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ} {X Y : Ω → Fin M → ℂ}
    (hX : HasLaw X (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P)
    (hY : HasLaw Y (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P)
    (hXY : IndepFun X Y P) (m n : Fin M) :
    ∫ ω, X ω m * star (Y ω n) ∂P = 0 := by
  have hind_coord : IndepFun (fun ω ↦ X ω m) (fun ω ↦ star (Y ω n)) P :=
    hXY.comp (measurable_pi_apply m) (continuous_star.measurable.comp (measurable_pi_apply n))
  have hY_star : Integrable (fun ω ↦ star (Y ω n)) P :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp
      (integrable_coord_of_hasLaw_properComplexGaussianMeasure hY n)
  rw [hind_coord.integral_fun_mul_eq_mul_integral
    (integrable_coord_of_hasLaw_properComplexGaussianMeasure hX m).aestronglyMeasurable
    hY_star.aestronglyMeasurable,
    integral_coord_of_hasLaw_properComplexGaussianMeasure hX m, zero_mul]

/-- Cross-covariance between port $k$ and the reference port $1$:
$\mathbb{E}[h_{u,k,m} \overline{h_{u,1,n}}] = \delta_{mn} \beta_u \mu_k$. -/
theorem integral_portChannelVec_mul_conj_ref {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} {beta_u : ℝ} (hbeta : 0 ≤ beta_u) (mu_k : ℝ) {x0 xk : Ω → Fin M → ℂ}
    (hx0 : HasLaw x0 (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P)
    (hxk : HasLaw xk (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P)
    (hind : IndepFun x0 xk P) (m n : Fin M) :
    ∫ ω, portChannelVec beta_u mu_k (x0 ω) (xk ω) m *
        star (portChannelVec beta_u 1 (x0 ω) (x0 ω) n) ∂P =
      if m = n then ((beta_u * mu_k : ℝ) : ℂ) else 0 := by
  have hsq : (Real.sqrt beta_u : ℂ) * (Real.sqrt beta_u : ℂ) = (beta_u : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hbeta
  have hrew (ω : Ω) :
      portChannelVec beta_u mu_k (x0 ω) (xk ω) m *
          star (portChannelVec beta_u 1 (x0 ω) (x0 ω) n) =
        ((beta_u * mu_k : ℝ) : ℂ) * (x0 ω m * star (x0 ω n)) +
          ((beta_u * Real.sqrt (1 - mu_k ^ 2) : ℝ) : ℂ) * (xk ω m * star (x0 ω n)) := by
    rw [portChannelVec_one]
    simp only [portChannelVec_apply, displacedGaussianVec_apply, map_mul,
      Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    linear_combination (mu_k * x0 ω m * (starRingEnd ℂ) (x0 ω n) +
      Real.sqrt (1 - mu_k ^ 2) * xk ω m * (starRingEnd ℂ) (x0 ω n)) * hsq
  simp_rw [hrew]
  have hint1 := (integrable_mul_conj_of_hasLaw_properComplexGaussianMeasure hx0 m n).const_mul
    ((beta_u * mu_k : ℝ) : ℂ)
  have hint2 := (integrable_mul_conj_of_indepFun_properComplexGaussianMeasure hxk hx0
    hind.symm m n).const_mul ((beta_u * Real.sqrt (1 - mu_k ^ 2) : ℝ) : ℂ)
  rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul,
    integral_mul_conj_of_hasLaw_properComplexGaussianMeasure hx0 m n,
    integral_mul_conj_of_indepFun_properComplexGaussianMeasure hxk hx0 hind.symm m n,
    mul_zero, add_zero]
  split_ifs <;> simp

/-- Cross-covariance between distinct non-reference ports $k$ and $\ell$ in the constructive model
with pairwise independent innovations $(\mathbf{x}_{u,0}, \mathbf{x}_{u,k}, \mathbf{x}_{u,\ell})$:
$\mathbb{E}[h_{u,k,m} \overline{h_{u,\ell,n}}] = \delta_{mn} \beta_u \mu_k \mu_\ell$. -/
theorem integral_portChannelVec_mul_conj_of_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} {beta_u : ℝ} (hbeta : 0 ≤ beta_u) (mu_k mu_l : ℝ) {x0 xk xl : Ω → Fin M → ℂ}
    (hx0 : HasLaw x0 (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P)
    (hxk : HasLaw xk (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P)
    (hxl : HasLaw xl (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P)
    (h0k : IndepFun x0 xk P) (h0l : IndepFun x0 xl P) (hkl : IndepFun xk xl P) (m n : Fin M) :
    ∫ ω, portChannelVec beta_u mu_k (x0 ω) (xk ω) m *
        star (portChannelVec beta_u mu_l (x0 ω) (xl ω) n) ∂P =
      if m = n then ((beta_u * mu_k * mu_l : ℝ) : ℂ) else 0 := by
  let sk : ℝ := Real.sqrt (1 - mu_k ^ 2); let sl : ℝ := Real.sqrt (1 - mu_l ^ 2)
  have hsq : (Real.sqrt beta_u : ℂ) * (Real.sqrt beta_u : ℂ) = (beta_u : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hbeta
  have hrew (ω : Ω) :
      portChannelVec beta_u mu_k (x0 ω) (xk ω) m *
          star (portChannelVec beta_u mu_l (x0 ω) (xl ω) n) =
        (((beta_u * mu_k * mu_l : ℝ) : ℂ) * (x0 ω m * star (x0 ω n)) +
          ((beta_u * mu_k * sl : ℝ) : ℂ) * (x0 ω m * star (xl ω n))) +
        (((beta_u * sk * mu_l : ℝ) : ℂ) * (xk ω m * star (x0 ω n)) +
          ((beta_u * sk * sl : ℝ) : ℂ) * (xk ω m * star (xl ω n))) := by
    simp only [portChannelVec_apply, displacedGaussianVec_apply, map_mul, map_add,
      Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul, sk, sl]
    linear_combination ((mu_k * x0 ω m + sk * xk ω m) *
      (mu_l * (starRingEnd ℂ) (x0 ω n) + sl * (starRingEnd ℂ) (xl ω n))) * hsq
  simp_rw [hrew]
  have hint00 := (integrable_mul_conj_of_hasLaw_properComplexGaussianMeasure hx0 m n).const_mul
    ((beta_u * mu_k * mu_l : ℝ) : ℂ)
  have hint0l := (integrable_mul_conj_of_indepFun_properComplexGaussianMeasure hx0 hxl h0l
    m n).const_mul ((beta_u * mu_k * sl : ℝ) : ℂ)
  have hintk0 := (integrable_mul_conj_of_indepFun_properComplexGaussianMeasure hxk hx0 h0k.symm
    m n).const_mul ((beta_u * sk * mu_l : ℝ) : ℂ)
  have hintkl := (integrable_mul_conj_of_indepFun_properComplexGaussianMeasure hxk hxl hkl
    m n).const_mul ((beta_u * sk * sl : ℝ) : ℂ)
  rw [integral_add (hint00.fun_add hint0l) (hintk0.fun_add hintkl),
    integral_add hint00 hint0l, integral_add hintk0 hintkl,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_mul_conj_of_hasLaw_properComplexGaussianMeasure hx0 m n,
    integral_mul_conj_of_indepFun_properComplexGaussianMeasure hx0 hxl h0l m n,
    integral_mul_conj_of_indepFun_properComplexGaussianMeasure hxk hx0 h0k.symm m n,
    integral_mul_conj_of_indepFun_properComplexGaussianMeasure hxk hxl hkl m n,
    mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero]
  split_ifs <;> simp

/-! ### 3. Downlink Signal Model, MRT/ZF Beamforming, SINR, and SIR -/

/-- Complex Hermitian inner product $\mathbf{h}^{\mathsf{H}}\mathbf{w} =
\sum_{m=1}^{M} \overline{h_m}\,w_m$ on $\mathbb{C}^M$. -/
@[expose, nolint defsWithUnderscore]
def hermitianInner {M : ℕ} (h w : Fin M → ℂ) : ℂ := star h ⬝ᵥ w

/-- Definitional unfolding of `hermitianInner`. -/
theorem hermitianInner_def {M : ℕ} (h w : Fin M → ℂ) :
    hermitianInner h w = star h ⬝ᵥ w := rfl

/-- Summation expansion of `hermitianInner`. -/
theorem hermitianInner_eq_sum {M : ℕ} (h w : Fin M → ℂ) :
    hermitianInner h w = ∑ m : Fin M, star (h m) * w m := rfl

/-- Conjugate symmetry $\overline{\mathbf{h}^{\mathsf{H}}\mathbf{w}} =
\mathbf{w}^{\mathsf{H}}\mathbf{h}$. -/
@[simp]
theorem star_hermitianInner {M : ℕ} (h w : Fin M → ℂ) :
    star (hermitianInner h w) = hermitianInner w h := by simp [hermitianInner_eq_sum, mul_comm]

/-- Norm symmetry $|\mathbf{h}^{\mathsf{H}}\mathbf{w}| = |\mathbf{w}^{\mathsf{H}}\mathbf{h}|$. -/
theorem norm_hermitianInner_comm {M : ℕ} (h w : Fin M → ℂ) :
    ‖hermitianInner h w‖ = ‖hermitianInner w h‖ := by rw [← star_hermitianInner, norm_star]

/-- Additivity of `hermitianInner` in the first argument. -/
theorem hermitianInner_add_left {M : ℕ} (h1 h2 w : Fin M → ℂ) :
    hermitianInner (h1 + h2) w = hermitianInner h1 w + hermitianInner h2 w := by
  simp [hermitianInner, add_dotProduct]

/-- Additivity of `hermitianInner` in the second argument. -/
theorem hermitianInner_add_right {M : ℕ} (h w1 w2 : Fin M → ℂ) :
    hermitianInner h (w1 + w2) = hermitianInner h w1 + hermitianInner h w2 := by
  simp [hermitianInner, dotProduct_add]

/-- Conjugate-linearity of `hermitianInner` in the first argument. -/
theorem hermitianInner_smul_left {M : ℕ} (c : ℂ) (h w : Fin M → ℂ) :
    hermitianInner (fun m ↦ c * h m) w = star c * hermitianInner h w := by
  change star (c • h) ⬝ᵥ w = star c * (star h ⬝ᵥ w)
  rw [star_smul, smul_dotProduct, smul_eq_mul]

/-- Linearity of `hermitianInner` in the second argument. -/
theorem hermitianInner_smul_right {M : ℕ} (c : ℂ) (h w : Fin M → ℂ) :
    hermitianInner h (fun m ↦ c * w m) = c * hermitianInner h w := by
  change star h ⬝ᵥ (c • w) = c * (star h ⬝ᵥ w)
  rw [dotProduct_smul, smul_eq_mul]

/-- Zero left argument in `hermitianInner`. -/
@[simp]
theorem hermitianInner_zero_left {M : ℕ} (w : Fin M → ℂ) :
    hermitianInner 0 w = 0 := by simp [hermitianInner]

/-- Zero right argument in `hermitianInner`. -/
@[simp]
theorem hermitianInner_zero_right {M : ℕ} (h : Fin M → ℂ) :
    hermitianInner h 0 = 0 := by simp [hermitianInner]

/-- Squared Euclidean norm $\|\mathbf{h}\|^2 = \sum_{m=1}^{M} |h_m|^2$ on $\mathbb{C}^M$. -/
@[expose, nolint defsWithUnderscore]
def vecNormSq {M : ℕ} (h : Fin M → ℂ) : ℝ := ∑ m : Fin M, ‖h m‖ ^ 2

/-- Definitional unfolding of `vecNormSq`. -/
theorem vecNormSq_def {M : ℕ} (h : Fin M → ℂ) :
    vecNormSq h = ∑ m : Fin M, ‖h m‖ ^ 2 := rfl

/-- Euclidean norm $\|\mathbf{h}\| = \sqrt{\sum_{m=1}^{M} |h_m|^2}$ on $\mathbb{C}^M$. -/
@[expose, nolint defsWithUnderscore]
def vecNorm {M : ℕ} (h : Fin M → ℂ) : ℝ := Real.sqrt (vecNormSq h)

/-- Definitional unfolding of `vecNorm`. -/
theorem vecNorm_def {M : ℕ} (h : Fin M → ℂ) :
    vecNorm h = Real.sqrt (vecNormSq h) := rfl

/-- Nonnegativity of `vecNormSq`. -/
theorem vecNormSq_nonneg {M : ℕ} (h : Fin M → ℂ) : 0 ≤ vecNormSq h :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `vecNorm`. -/
theorem vecNorm_nonneg {M : ℕ} (h : Fin M → ℂ) : 0 ≤ vecNorm h :=
  Real.sqrt_nonneg _

/-- Squaring `vecNorm` recovers `vecNormSq`. -/
@[simp]
theorem sq_vecNorm {M : ℕ} (h : Fin M → ℂ) : vecNorm h ^ 2 = vecNormSq h :=
  Real.sq_sqrt (vecNormSq_nonneg h)

/-- Zero vector has `vecNormSq 0 = 0`. -/
@[simp]
theorem vecNormSq_zero {M : ℕ} : vecNormSq (0 : Fin M → ℂ) = 0 := by simp [vecNormSq]

/-- Zero vector has `vecNorm 0 = 0`. -/
@[simp]
theorem vecNorm_zero {M : ℕ} : vecNorm (0 : Fin M → ℂ) = 0 := by simp [vecNorm]

/-- `vecNormSq h = 0` if and only if `h = 0`. -/
@[simp]
theorem vecNormSq_eq_zero_iff {M : ℕ} {h : Fin M → ℂ} : vecNormSq h = 0 ↔ h = 0 := by
  rw [vecNormSq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]; simp [funext_iff]

/-- `vecNorm h = 0` if and only if `h = 0`. -/
@[simp]
theorem vecNorm_eq_zero_iff {M : ℕ} {h : Fin M → ℂ} : vecNorm h = 0 ↔ h = 0 := by
  rw [vecNorm, Real.sqrt_eq_zero (vecNormSq_nonneg h), vecNormSq_eq_zero_iff]

/-- For $h \neq 0$, `0 < vecNormSq h`. -/
theorem vecNormSq_pos {M : ℕ} {h : Fin M → ℂ} (hh : h ≠ 0) : 0 < vecNormSq h :=
  lt_of_le_of_ne (vecNormSq_nonneg h) (Ne.symm (vecNormSq_eq_zero_iff.not.mpr hh))

/-- For $h \neq 0$, `0 < vecNorm h`. -/
theorem vecNorm_pos {M : ℕ} {h : Fin M → ℂ} (hh : h ≠ 0) : 0 < vecNorm h :=
  Real.sqrt_pos.mpr (vecNormSq_pos hh)

/-- Scaling a vector by $c \in \mathbb{C}$ scales `vecNormSq` by $\|c\|^2$. -/
theorem vecNormSq_smul {M : ℕ} (c : ℂ) (h : Fin M → ℂ) :
    vecNormSq (fun m ↦ c * h m) = ‖c‖ ^ 2 * vecNormSq h := by
  simp only [vecNormSq, norm_mul, mul_pow, ← Finset.mul_sum]

/-- Self-inner-product identity $\mathbf{h}^{\mathsf{H}}\mathbf{h} = \|\mathbf{h}\|^2$. -/
theorem hermitianInner_self_eq_vecNormSq {M : ℕ} (h : Fin M → ℂ) :
    hermitianInner h h = (vecNormSq h : ℂ) := by
  rw [hermitianInner_eq_sum, vecNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Cauchy–Schwarz inequality $|\mathbf{h}^{\mathsf{H}}\mathbf{w}|^2 \le
\|\mathbf{h}\|^2 \|\mathbf{w}\|^2$ on $\mathbb{C}^M$. -/
theorem norm_hermitianInner_sq_le {M : ℕ} (h w : Fin M → ℂ) :
    ‖hermitianInner h w‖ ^ 2 ≤ vecNormSq h * vecNormSq w := by
  have h1 : ‖hermitianInner h w‖ ≤ ∑ m : Fin M, ‖h m‖ * ‖w m‖ :=
    (norm_sum_le Finset.univ fun m ↦ star (h m) * w m).trans_eq (by simp)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun m ↦ ‖h m‖) (fun m ↦ ‖w m‖))

/-- Downlink BS transmit signal $\mathbf{x} = \sum_{u=1}^{U} \mathbf{w}_u s_u \in \mathbb{C}^M$
for precoding vectors $\mathbf{w}_u$ and data symbols $s_u$. -/
@[expose, nolint defsWithUnderscore]
def transmitSignal {U M : ℕ} (w : Fin U → Fin M → ℂ) (s : Fin U → ℂ) : Fin M → ℂ :=
  fun m ↦ ∑ u : Fin U, w u m * s u

/-- Definitional unfolding of `transmitSignal`. -/
theorem transmitSignal_def {U M : ℕ} (w : Fin U → Fin M → ℂ) (s : Fin U → ℂ) :
    transmitSignal w s = fun m ↦ ∑ u : Fin U, w u m * s u := rfl

/-- Received baseband signal $z_{u,k} = \mathbf{h}_{u,k}^{\mathsf{H}} \mathbf{x} + \eta_{u,k}$
at port $k$ of user $u$. -/
@[expose, nolint defsWithUnderscore]
def receivedSignal {U M : ℕ} (h_uk : Fin M → ℂ) (w : Fin U → Fin M → ℂ) (s : Fin U → ℂ)
    (eta_uk : ℂ) : ℂ :=
  hermitianInner h_uk (transmitSignal w s) + eta_uk

/-- Definitional unfolding of `receivedSignal`. -/
theorem receivedSignal_def {U M : ℕ} (h_uk : Fin M → ℂ) (w : Fin U → Fin M → ℂ) (s : Fin U → ℂ)
    (eta_uk : ℂ) :
    receivedSignal h_uk w s eta_uk = hermitianInner h_uk (transmitSignal w s) + eta_uk := rfl

/-- Decomposition of the received signal $z_{u,k}$ at port $k$ of user $u$ into desired signal,
multiuser interference, and additive thermal noise:
$z_{u,k} = \mathbf{h}_{u,k}^{\mathsf{H}}\mathbf{w}_u s_u +
\sum_{i \neq u} \mathbf{h}_{u,k}^{\mathsf{H}}\mathbf{w}_i s_i + \eta_{u,k}$. -/
theorem receivedSignal_eq_desired_add_interference_add_noise {U M : ℕ} (u : Fin U)
    (h_uk : Fin M → ℂ) (w : Fin U → Fin M → ℂ) (s : Fin U → ℂ) (eta_uk : ℂ) :
    receivedSignal h_uk w s eta_uk =
      hermitianInner h_uk (w u) * s u +
        (∑ i ∈ Finset.univ.erase u, hermitianInner h_uk (w i) * s i) + eta_uk := by
  rw [receivedSignal, hermitianInner_eq_sum]
  have hsum : (∑ m : Fin M, star (h_uk m) * transmitSignal w s m) =
      ∑ i : Fin U, hermitianInner h_uk (w i) * s i := by
    simp only [transmitSignal, hermitianInner_eq_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsum, ← Finset.add_sum_erase Finset.univ (fun i ↦ hermitianInner h_uk (w i) * s i)
    (Finset.mem_univ u)]

/-- Instantaneous per-port signal-to-interference-plus-noise ratio:
$\mathrm{SINR}_{u,k} = \frac{P_u |\mathbf{h}_{u,k}^{\mathsf{H}}\mathbf{w}_u|^2}
{\sum_{i \neq u} P_i |\mathbf{h}_{u,k}^{\mathsf{H}}\mathbf{w}_i|^2 + \sigma^2}$. -/
@[expose, nolint defsWithUnderscore]
def portSINR {U M : ℕ} (P_pow : Fin U → ℝ) (sigmaSq : ℝ) (u : Fin U) (h_uk : Fin M → ℂ)
    (w : Fin U → Fin M → ℂ) : ℝ :=
  (P_pow u * ‖hermitianInner h_uk (w u)‖ ^ 2) /
    ((∑ i ∈ Finset.univ.erase u, P_pow i * ‖hermitianInner h_uk (w i)‖ ^ 2) + sigmaSq)

/-- Definitional unfolding of `portSINR`. -/
theorem portSINR_def {U M : ℕ} (P_pow : Fin U → ℝ) (sigmaSq : ℝ) (u : Fin U) (h_uk : Fin M → ℂ)
    (w : Fin U → Fin M → ℂ) :
    portSINR P_pow sigmaSq u h_uk w =
      (P_pow u * ‖hermitianInner h_uk (w u)‖ ^ 2) /
        ((∑ i ∈ Finset.univ.erase u, P_pow i * ‖hermitianInner h_uk (w i)‖ ^ 2) + sigmaSq) := rfl

/-- General power-weighted per-port signal-to-interference ratio:
$X_{u,k} = \frac{P_u |\mathbf{h}_{u,k}^{\mathsf{H}}\mathbf{w}_u|^2}
{\sum_{i \neq u} P_i |\mathbf{h}_{u,k}^{\mathsf{H}}\mathbf{w}_i|^2}$. -/
@[expose, nolint defsWithUnderscore]
def portSIRGeneral {U M : ℕ} (P_pow : Fin U → ℝ) (u : Fin U) (h_uk : Fin M → ℂ)
    (w : Fin U → Fin M → ℂ) : ℝ :=
  (P_pow u * ‖hermitianInner h_uk (w u)‖ ^ 2) /
    (∑ i ∈ Finset.univ.erase u, P_pow i * ‖hermitianInner h_uk (w i)‖ ^ 2)

/-- Definitional unfolding of `portSIRGeneral`. -/
theorem portSIRGeneral_def {U M : ℕ} (P_pow : Fin U → ℝ) (u : Fin U) (h_uk : Fin M → ℂ)
    (w : Fin U → Fin M → ℂ) :
    portSIRGeneral P_pow u h_uk w =
      (P_pow u * ‖hermitianInner h_uk (w u)‖ ^ 2) /
        (∑ i ∈ Finset.univ.erase u, P_pow i * ‖hermitianInner h_uk (w i)‖ ^ 2) := rfl

/-- Equal-power desired signal power $U_k = |\mathbf{h}_{u,k}^{\mathsf{H}}\mathbf{w}_u|^2$
at port $k$ of user $u$. -/
@[expose, nolint defsWithUnderscore]
def desiredPower {M : ℕ} (h_uk w_u : Fin M → ℂ) : ℝ := ‖hermitianInner h_uk w_u‖ ^ 2

/-- Definitional unfolding of `desiredPower`. -/
theorem desiredPower_def {M : ℕ} (h_uk w_u : Fin M → ℂ) :
    desiredPower h_uk w_u = ‖hermitianInner h_uk w_u‖ ^ 2 := rfl

/-- Equal-power aggregate multiuser interference power
$V_k = \sum_{i \neq u} |\mathbf{h}_{u,k}^{\mathsf{H}}\mathbf{w}_i|^2$ at port $k$ of user $u$. -/
@[expose, nolint defsWithUnderscore]
def interferencePower {U M : ℕ} (u : Fin U) (h_uk : Fin M → ℂ) (w : Fin U → Fin M → ℂ) : ℝ :=
  ∑ i ∈ Finset.univ.erase u, ‖hermitianInner h_uk (w i)‖ ^ 2

/-- Definitional unfolding of `interferencePower`. -/
theorem interferencePower_def {U M : ℕ} (u : Fin U) (h_uk : Fin M → ℂ)
    (w : Fin U → Fin M → ℂ) :
    interferencePower u h_uk w =
      ∑ i ∈ Finset.univ.erase u, ‖hermitianInner h_uk (w i)‖ ^ 2 := rfl

/-- Equal-power per-port signal-to-interference ratio $X_{u,k} = U_k / V_k$. -/
@[expose, nolint defsWithUnderscore]
def portSIR {U M : ℕ} (u : Fin U) (h_uk : Fin M → ℂ) (w : Fin U → Fin M → ℂ) : ℝ :=
  desiredPower h_uk (w u) / interferencePower u h_uk w

/-- Definitional unfolding of `portSIR`. -/
theorem portSIR_def {U M : ℕ} (u : Fin U) (h_uk : Fin M → ℂ) (w : Fin U → Fin M → ℂ) :
    portSIR u h_uk w = desiredPower h_uk (w u) / interferencePower u h_uk w := rfl

/-- Nonnegativity of `desiredPower`. -/
theorem desiredPower_nonneg {M : ℕ} (h_uk w_u : Fin M → ℂ) : 0 ≤ desiredPower h_uk w_u :=
  sq_nonneg _

/-- Nonnegativity of `interferencePower`. -/
theorem interferencePower_nonneg {U M : ℕ} (u : Fin U) (h_uk : Fin M → ℂ)
    (w : Fin U → Fin M → ℂ) : 0 ≤ interferencePower u h_uk w :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `portSIR`. -/
theorem portSIR_nonneg {U M : ℕ} (u : Fin U) (h_uk : Fin M → ℂ) (w : Fin U → Fin M → ℂ) :
    0 ≤ portSIR u h_uk w :=
  div_nonneg (desiredPower_nonneg h_uk (w u)) (interferencePower_nonneg u h_uk w)

/-- At zero noise variance ($\sigma^2 = 0$), `portSINR` equals `portSIRGeneral`. -/
@[simp]
theorem portSINR_zero_noise {U M : ℕ} (P_pow : Fin U → ℝ) (u : Fin U) (h_uk : Fin M → ℂ)
    (w : Fin U → Fin M → ℂ) :
    portSINR P_pow 0 u h_uk w = portSIRGeneral P_pow u h_uk w := by
  simp [portSINR, portSIRGeneral]

/-- As the noise variance $\sigma^2 \to 0$, `portSINR` converges to `portSIRGeneral` whenever
the aggregate interference power is nonzero. -/
theorem tendsto_portSINR_zero_noise {U M : ℕ} (P_pow : Fin U → ℝ) (u : Fin U)
    (h_uk : Fin M → ℂ) (w : Fin U → Fin M → ℂ)
    (hI : (∑ i ∈ Finset.univ.erase u, P_pow i * ‖hermitianInner h_uk (w i)‖ ^ 2) ≠ 0) :
    Tendsto (fun sigmaSq : ℝ ↦ portSINR P_pow sigmaSq u h_uk w) (𝓝 0)
      (𝓝 (portSIRGeneral P_pow u h_uk w)) := by
  rw [← portSINR_zero_noise P_pow u h_uk w]
  unfold portSINR
  exact tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_id) (by simpa using hI)

/-- Under equal nonzero transmit power allocation $P_i = P$, `portSIRGeneral` reduces to
`portSIR`. -/
theorem portSIRGeneral_const_power {U M : ℕ} {P : ℝ} (hP : P ≠ 0) (u : Fin U)
    (h_uk : Fin M → ℂ) (w : Fin U → Fin M → ℂ) :
    portSIRGeneral (fun _ ↦ P) u h_uk w = portSIR u h_uk w := by
  rw [portSIRGeneral, portSIR, desiredPower, interferencePower, ← Finset.mul_sum,
    mul_div_mul_left _ _ hP]

/-- Scaling the channel vector $\mathbf{h}_{u,k}$ by $\sqrt{\beta_u}$ ($\beta_u \ge 0$) scales
`desiredPower` by $\beta_u$. -/
theorem desiredPower_scale_channel {M : ℕ} {beta_u : ℝ} (hbeta : 0 ≤ beta_u)
    (g_uk w_u : Fin M → ℂ) :
    desiredPower (fun m ↦ (Real.sqrt beta_u : ℂ) * g_uk m) w_u =
      beta_u * desiredPower g_uk w_u := by
  rw [desiredPower, desiredPower, hermitianInner_smul_left, norm_mul, mul_pow, norm_star,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hbeta]

/-- Scaling the channel vector $\mathbf{h}_{u,k}$ by $\sqrt{\beta_u}$ ($\beta_u \ge 0$) scales
`interferencePower` by $\beta_u$. -/
theorem interferencePower_scale_channel {U M : ℕ} {beta_u : ℝ} (hbeta : 0 ≤ beta_u) (u : Fin U)
    (g_uk : Fin M → ℂ) (w : Fin U → Fin M → ℂ) :
    interferencePower u (fun m ↦ (Real.sqrt beta_u : ℂ) * g_uk m) w =
      beta_u * interferencePower u g_uk w := by
  simp only [interferencePower, ← desiredPower_def, desiredPower_scale_channel hbeta,
    ← Finset.mul_sum]

/-- Large-scale fading $\beta_u > 0$ cancels out of the per-port SIR $X_{u,k} = U_k / V_k$. -/
theorem portSIR_scale_channel {U M : ℕ} {beta_u : ℝ} (hbeta : 0 < beta_u) (u : Fin U)
    (g_uk : Fin M → ℂ) (w : Fin U → Fin M → ℂ) :
    portSIR u (fun m ↦ (Real.sqrt beta_u : ℂ) * g_uk m) w = portSIR u g_uk w := by
  rw [portSIR, desiredPower_scale_channel hbeta.le, interferencePower_scale_channel hbeta.le,
    mul_div_mul_left _ _ hbeta.ne', ← portSIR]

/-! ### 4. MRT and ZF Linear Precoding -/

/-- Maximum-ratio transmission (MRT) precoding vector
$\mathbf{w}_u^{\mathrm{MRT}} = \frac{\mathbf{h}_{u,1}}{\|\mathbf{h}_{u,1}\|}$ constructed from
the reference-port channel vector $\mathbf{h}_{u,1}$. -/
@[expose, nolint defsWithUnderscore]
def mrtPrecoder {M : ℕ} (h1 : Fin M → ℂ) : Fin M → ℂ :=
  fun m ↦ (vecNorm h1 : ℂ)⁻¹ * h1 m

/-- Definitional unfolding of `mrtPrecoder`. -/
theorem mrtPrecoder_def {M : ℕ} (h1 : Fin M → ℂ) :
    mrtPrecoder h1 = fun m ↦ (vecNorm h1 : ℂ)⁻¹ * h1 m := rfl

/-- Coordinate evaluation of `mrtPrecoder`. -/
@[simp]
theorem mrtPrecoder_apply {M : ℕ} (h1 : Fin M → ℂ) (m : Fin M) :
    mrtPrecoder h1 m = (vecNorm h1 : ℂ)⁻¹ * h1 m := rfl

/-- At `h1 = 0`, `mrtPrecoder 0 = 0`. -/
@[simp]
theorem mrtPrecoder_zero {M : ℕ} : mrtPrecoder (0 : Fin M → ℂ) = 0 := by
  ext m; simp [mrtPrecoder]

/-- Every nonzero reference-port channel vector yields a unit-norm MRT precoder:
$\|\mathbf{w}_u^{\mathrm{MRT}}\|^2 = 1$. -/
theorem vecNormSq_mrtPrecoder {M : ℕ} {h1 : Fin M → ℂ} (hh1 : h1 ≠ 0) :
    vecNormSq (mrtPrecoder h1) = 1 := by
  rw [mrtPrecoder_def, vecNormSq_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (vecNorm_nonneg h1), inv_pow, sq_vecNorm,
    inv_mul_cancel₀ (vecNormSq_pos hh1).ne']

/-- Effective projected channel under MRT precoding:
$\mathbf{h}_{u,k}^{\mathsf{H}}\mathbf{w}_i^{\mathrm{MRT}} =
\frac{\mathbf{h}_{u,k}^{\mathsf{H}}\mathbf{h}_{i,1}}{\|\mathbf{h}_{i,1}\|}$. -/
theorem hermitianInner_mrtPrecoder {M : ℕ} (h_uk h_i1 : Fin M → ℂ) :
    hermitianInner h_uk (mrtPrecoder h_i1) =
      hermitianInner h_uk h_i1 / (vecNorm h_i1 : ℂ) := by
  rw [mrtPrecoder_def, hermitianInner_smul_right, div_eq_inv_mul]

/-- At the reference port $k = 1$, the MRT desired signal power equals the squared Euclidean norm
of the reference-port channel vector:
$U_1^{\mathrm{MRT}} = |\mathbf{h}_{u,1}^{\mathsf{H}}\mathbf{w}_u^{\mathrm{MRT}}|^2 =
\|\mathbf{h}_{u,1}\|^2$ (holding unconditionally, including at $\mathbf{h}_{u,1} = \mathbf{0}$). -/
@[simp]
theorem desiredPower_ref_mrtPrecoder {M : ℕ} (h1 : Fin M → ℂ) :
    desiredPower h1 (mrtPrecoder h1) = vecNormSq h1 := by
  by_cases hh1 : h1 = 0
  · subst hh1; simp [desiredPower]
  · rw [desiredPower, hermitianInner_mrtPrecoder, hermitianInner_self_eq_vecNormSq, norm_div,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (vecNormSq_nonneg h1),
      Real.norm_of_nonneg (vecNorm_nonneg h1), div_pow, sq_vecNorm, sq,
      mul_div_cancel_right₀ _ (vecNormSq_pos hh1).ne']

/-- Unnormalized zero-forcing (ZF) precoder matrix
$\widetilde{\mathbf{W}}^{\mathrm{ZF}} = \mathbf{H}_1 (\mathbf{H}_1^{\mathsf{H}}\mathbf{H}_1)^{-1}$
constructed from the reference-port channel matrix
$\mathbf{H}_1 = [\mathbf{h}_{1,1}, \ldots, \mathbf{h}_{U,1}] \in \mathbb{C}^{M \times U}$. -/
@[expose, nolint defsWithUnderscore]
def zfUnnormalizedMatrix {M U : ℕ} (H1 : Matrix (Fin M) (Fin U) ℂ) : Matrix (Fin M) (Fin U) ℂ :=
  H1 * (H1ᴴ * H1)⁻¹

/-- Definitional unfolding of `zfUnnormalizedMatrix`. -/
theorem zfUnnormalizedMatrix_def {M U : ℕ} (H1 : Matrix (Fin M) (Fin U) ℂ) :
    zfUnnormalizedMatrix H1 = H1 * (H1ᴴ * H1)⁻¹ := rfl

/-- The $u$-th column $\widetilde{\mathbf{w}}_u^{\mathrm{ZF}}$ of the unnormalized ZF precoder
matrix $\widetilde{\mathbf{W}}^{\mathrm{ZF}}$. -/
@[expose, nolint defsWithUnderscore]
def zfUnnormalizedCol {M U : ℕ} (H1 : Matrix (Fin M) (Fin U) ℂ) (u : Fin U) : Fin M → ℂ :=
  fun m ↦ zfUnnormalizedMatrix H1 m u

/-- Definitional unfolding of `zfUnnormalizedCol`. -/
theorem zfUnnormalizedCol_def {M U : ℕ} (H1 : Matrix (Fin M) (Fin U) ℂ) (u : Fin U) :
    zfUnnormalizedCol H1 u = fun m ↦ zfUnnormalizedMatrix H1 m u := rfl

/-- Per-column normalized ZF precoding vector
$\mathbf{w}_u^{\mathrm{ZF}} =
\frac{\widetilde{\mathbf{w}}_u^{\mathrm{ZF}}}{\|\widetilde{\mathbf{w}}_u^{\mathrm{ZF}}\|}$
for user $u$. -/
@[expose, nolint defsWithUnderscore]
def zfPrecoder {M U : ℕ} (H1 : Matrix (Fin M) (Fin U) ℂ) (u : Fin U) : Fin M → ℂ :=
  mrtPrecoder (zfUnnormalizedCol H1 u)

/-- Definitional unfolding of `zfPrecoder`. -/
theorem zfPrecoder_def {M U : ℕ} (H1 : Matrix (Fin M) (Fin U) ℂ) (u : Fin U) :
    zfPrecoder H1 u = mrtPrecoder (zfUnnormalizedCol H1 u) := rfl

/-- When the Gram matrix $\mathbf{H}_1^{\mathsf{H}}\mathbf{H}_1$ is invertible, the unnormalized
ZF precoder matrix satisfies
$\mathbf{H}_1^{\mathsf{H}}\widetilde{\mathbf{W}}^{\mathrm{ZF}} = \mathbf{I}_U$. -/
theorem conjTranspose_mul_zfUnnormalizedMatrix {M U : ℕ} {H1 : Matrix (Fin M) (Fin U) ℂ}
    (hInv : IsUnit (H1ᴴ * H1)) :
    H1ᴴ * zfUnnormalizedMatrix H1 = 1 := by
  rw [zfUnnormalizedMatrix, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hInv)]

/-- When $\mathbf{H}_1^{\mathsf{H}}\mathbf{H}_1$ is invertible, the reference-port channels and
unnormalized ZF columns are biorthogonal:
$\mathbf{h}_{i,1}^{\mathsf{H}}\widetilde{\mathbf{w}}_u^{\mathrm{ZF}} = \delta_{iu}$. -/
theorem hermitianInner_ref_zfUnnormalizedCol {M U : ℕ} {H1 : Matrix (Fin M) (Fin U) ℂ}
    (hInv : IsUnit (H1ᴴ * H1)) (i u : Fin U) :
    hermitianInner (fun m ↦ H1 m i) (zfUnnormalizedCol H1 u) = if i = u then 1 else 0 := by
  have hentry : hermitianInner (fun m ↦ H1 m i) (zfUnnormalizedCol H1 u) =
      (H1ᴴ * zfUnnormalizedMatrix H1) i u := by
    simp [hermitianInner_eq_sum, zfUnnormalizedCol, Matrix.mul_apply]
  rw [hentry, conjTranspose_mul_zfUnnormalizedMatrix hInv, Matrix.one_apply]

/-- Every invertible Gram matrix $\mathbf{H}_1^{\mathsf{H}}\mathbf{H}_1$ yields a unit-norm ZF
precoding vector $\|\mathbf{w}_u^{\mathrm{ZF}}\|^2 = 1$. -/
theorem vecNormSq_zfPrecoder {M U : ℕ} {H1 : Matrix (Fin M) (Fin U) ℂ}
    (hInv : IsUnit (H1ᴴ * H1)) (u : Fin U) :
    vecNormSq (zfPrecoder H1 u) = 1 := by
  have hcol : zfUnnormalizedCol H1 u ≠ 0 := by
    intro h0
    have h1 := hermitianInner_ref_zfUnnormalizedCol hInv u u
    simp [h0] at h1
  exact vecNormSq_mrtPrecoder hcol

/-- Zero-forcing multiuser interference cancellation at the reference port:
for all $i \neq u$, $\mathbf{h}_{i,1}^{\mathsf{H}}\mathbf{w}_u^{\mathrm{ZF}} = 0$. -/
theorem hermitianInner_ref_zfPrecoder_of_ne {M U : ℕ} {H1 : Matrix (Fin M) (Fin U) ℂ}
    (hInv : IsUnit (H1ᴴ * H1)) {i u : Fin U} (hne : i ≠ u) :
    hermitianInner (fun m ↦ H1 m i) (zfPrecoder H1 u) = 0 := by
  rw [zfPrecoder, hermitianInner_mrtPrecoder, hermitianInner_ref_zfUnnormalizedCol hInv i u,
    ite_eq_right hne, zero_div]

/-- At the reference port $k = 1$, ZF precoding completely eliminates multiuser interference:
$V_1^{\mathrm{ZF}} =
\sum_{i \neq u} |\mathbf{h}_{u,1}^{\mathsf{H}}\mathbf{w}_i^{\mathrm{ZF}}|^2 = 0$. -/
theorem interferencePower_ref_zfPrecoder {M U : ℕ} {H1 : Matrix (Fin M) (Fin U) ℂ}
    (hInv : IsUnit (H1ᴴ * H1)) (u : Fin U) :
    interferencePower u (fun m ↦ H1 m u) (zfPrecoder H1) = 0 := by
  rw [interferencePower]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [hermitianInner_ref_zfPrecoder_of_ne hInv (Finset.ne_of_mem_erase hi).symm,
    norm_zero, sq, zero_mul]

/-- At the reference port $k = 1$, when the Gram matrix $\mathbf{H}_1^{\mathsf{H}}\mathbf{H}_1$
is invertible, the ZF desired signal power equals the reciprocal of the squared Euclidean norm of
the unnormalized ZF column:
$U_1^{\mathrm{ZF}} = |\mathbf{h}_{u,1}^{\mathsf{H}}\mathbf{w}_u^{\mathrm{ZF}}|^2 =
\|\widetilde{\mathbf{w}}_u^{\mathrm{ZF}}\|^{-2}$. -/
theorem desiredPower_ref_zfPrecoder {M U : ℕ} {H1 : Matrix (Fin M) (Fin U) ℂ}
    (hInv : IsUnit (H1ᴴ * H1)) (u : Fin U) :
    desiredPower (fun m ↦ H1 m u) (zfPrecoder H1 u) =
      (vecNormSq (zfUnnormalizedCol H1 u))⁻¹ := by
  have hw1 : hermitianInner (fun m ↦ H1 m u) (zfUnnormalizedCol H1 u) = 1 := by
    simpa using hermitianInner_ref_zfUnnormalizedCol hInv u u
  rw [desiredPower, zfPrecoder, hermitianInner_mrtPrecoder, hw1, norm_div, norm_one,
    Complex.norm_real, Real.norm_of_nonneg (vecNorm_nonneg _), div_pow, one_pow, sq_vecNorm,
    one_div]

/-- At a displaced fluid-antenna port $\mathbf{h}_{u,k} = \mu_k \mathbf{h}_{u,1} +
\sqrt{1 - \mu_k^2}\,\mathbf{e}_{u,k}$, the correlated reference component
$\mu_k \mathbf{h}_{u,1}$ is nulled by any interfering ZF beamformer $\mathbf{w}_i^{\mathrm{ZF}}$
($i \neq u$), so residual interference arises solely from the innovation component
$\mathbf{e}_{u,k}$:
$\mathbf{h}_{u,k}^{\mathsf{H}}\mathbf{w}_i^{\mathrm{ZF}} =
\sqrt{1 - \mu_k^2}\,\mathbf{e}_{u,k}^{\mathsf{H}}\mathbf{w}_i^{\mathrm{ZF}}$. -/
theorem hermitianInner_displaced_zfPrecoder_of_ne {M U : ℕ} {H1 : Matrix (Fin M) (Fin U) ℂ}
    (hInv : IsUnit (H1ᴴ * H1)) (mu_k : ℝ) (e_uk : Fin M → ℂ) {u i : Fin U} (hne : i ≠ u) :
    hermitianInner (displacedGaussianVec mu_k (fun m ↦ H1 m u) e_uk) (zfPrecoder H1 i) =
      (Real.sqrt (1 - mu_k ^ 2) : ℂ) * hermitianInner e_uk (zfPrecoder H1 i) := by
  have hsplit : displacedGaussianVec mu_k (fun m ↦ H1 m u) e_uk =
      (fun m ↦ (mu_k : ℂ) * H1 m u) + (fun m ↦ (Real.sqrt (1 - mu_k ^ 2) : ℂ) * e_uk m) := by
    ext m; rfl
  rw [hsplit, hermitianInner_add_left, hermitianInner_smul_left, hermitianInner_smul_left,
    hermitianInner_ref_zfPrecoder_of_ne hInv hne.symm, mul_zero, zero_add, Complex.star_def,
    Complex.conj_ofReal]

/-- Residual interfering power from user $i \neq u$ at displaced port $k$ under ZF precoding
scales the innovation projection power by $1 - \mu_k^2$ for $|\mu_k| \le 1$:
$|\mathbf{h}_{u,k}^{\mathsf{H}}\mathbf{w}_i^{\mathrm{ZF}}|^2 =
(1 - \mu_k^2) |\mathbf{e}_{u,k}^{\mathsf{H}}\mathbf{w}_i^{\mathrm{ZF}}|^2$. -/
theorem desiredPower_displaced_zfPrecoder_of_ne {M U : ℕ} {H1 : Matrix (Fin M) (Fin U) ℂ}
    (hInv : IsUnit (H1ᴴ * H1)) {mu_k : ℝ} (hmu : |mu_k| ≤ 1) (e_uk : Fin M → ℂ)
    {u i : Fin U} (hne : i ≠ u) :
    desiredPower (displacedGaussianVec mu_k (fun m ↦ H1 m u) e_uk) (zfPrecoder H1 i) =
      (1 - mu_k ^ 2) * desiredPower e_uk (zfPrecoder H1 i) := by
  have h1mu : 0 ≤ 1 - mu_k ^ 2 := by nlinarith [sq_abs mu_k, abs_nonneg mu_k]
  rw [desiredPower, desiredPower, hermitianInner_displaced_zfPrecoder_of_ne hInv mu_k e_uk hne,
    norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt h1mu]

/-! ### 5. Effective Channel Gain Distributions -/

/-- At the reference port $k = 1$, under standard circularly symmetric complex Gaussian fading
$\mathbf{g}_{u,1} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$ with $M \ge 1$, the MRT desired
signal power $U_1^{\mathrm{MRT}} = |\mathbf{g}_{u,1}^{\mathsf{H}}\mathbf{w}_u^{\mathrm{MRT}}|^2 =
\|\mathbf{g}_{u,1}\|^2$ has law $\Gamma(M, 1)$. -/
theorem hasLaw_desiredPower_ref_mrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    [NeZero M] {g_u1 : Ω → Fin M → ℂ}
    (hg : HasLaw g_u1 (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P) :
    HasLaw (fun ω ↦ desiredPower (g_u1 ω) (mrtPrecoder (g_u1 ω)))
      (gammaMeasure (M : ℝ) 1) P := by
  have hmap := map_sum_norm_sq_properComplexGaussianMeasure (Fin M)
  rw [Fintype.card_fin] at hmap
  have hm : Measurable (fun z : Fin M → ℂ ↦ ∑ m : Fin M, ‖z m‖ ^ 2) := by fun_prop
  have hlaw := (HasLaw.mk hm.aemeasurable hmap).fun_comp hg
  simpa only [Function.comp_def, ← vecNormSq_def, ← desiredPower_ref_mrtPrecoder] using hlaw

/-- Projection of $\mathbf{g} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$ onto any deterministic
unit-norm beamforming vector $\mathbf{w} \in \mathbb{C}^M$ ($\|\mathbf{w}\|^2 = 1$) via
$\mathbf{w}^{\mathsf{H}}\mathbf{g}$ has law `stdComplexGaussianMeasure` ($\mathcal{CN}(0, 1)$). -/
theorem hasLaw_hermitianInner_left_of_vecNormSq_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} {w : Fin M → ℂ} (hw : vecNormSq w = 1) {g : Ω → Fin M → ℂ}
    (hg : HasLaw g (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P) :
    HasLaw (fun ω ↦ hermitianInner w (g ω)) stdComplexGaussianMeasure P := by
  let L : Matrix (Fin 1) (Fin M) ℂ := Matrix.of fun _ m ↦ star (w m)
  have haff := hg.affine_properComplexGaussianMeasure Matrix.PosSemidef.one L 0
  have hmean : L *ᵥ (0 : Fin M → ℂ) + 0 = 0 := by simp
  have hcov : L * (1 : Matrix (Fin M) (Fin M) ℂ) * Lᴴ = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_one, Matrix.mul_apply, L, Matrix.of_apply, Matrix.conjTranspose_apply,
      star_star, Fin.zero_eta, Matrix.one_apply_eq]
    rw [← hermitianInner_eq_sum, hermitianInner_self_eq_vecNormSq, hw, Complex.ofReal_one]
  rw [hmean, hcov] at haff
  have heval : HasLaw (fun ω ↦ (L *ᵥ g ω + 0) 0) stdComplexGaussianMeasure P :=
    (HasLaw.mk (measurable_pi_apply 0).aemeasurable
      stdComplexGaussianMeasure_def.symm).fun_comp haff
  convert heval using 1
  ext ω; simp [L, hermitianInner_eq_sum, Matrix.mulVec, dotProduct]

private lemma map_star_stdComplexGaussianMeasure :
    stdComplexGaussianMeasure.map star = stdComplexGaussianMeasure := by
  let D : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.diagonal (Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ)))
  have hS := (posSemidef_complexGaussianRealCovariance_iff (1 : Matrix (Fin 1) (Fin 1) ℂ)).2
    Matrix.PosSemidef.one
  have hDcov : D * complexGaussianRealCovariance (1 : Matrix (Fin 1) (Fin 1) ℂ) * D.transpose =
      complexGaussianRealCovariance (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_transpose]
  have haff := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) hS D 0
  simp only [map_zero, add_zero, hDcov] at haff
  have hstar_pi : Measurable (star : (Fin 1 → ℂ) → (Fin 1 → ℂ)) :=
    Measurable.of_eval fun i ↦ continuous_star.measurable.comp (measurable_pi_apply i)
  have hprop : (properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map star =
      properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1 := by
    rw [properComplexGaussianMeasure_def, map_zero, Measure.map_map hstar_pi (by fun_prop),
      show (star ∘ (complexToRealEuclidean (Fin 1)).symm) =
        (complexToRealEuclidean (Fin 1)).symm ∘ (fun x ↦ D.toEuclideanLin x) by
        ext x i; fin_cases i
        simp [D, complexToRealEuclidean_symm_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal],
      ← Measure.map_map (by fun_prop) (by fun_prop), haff]
  rw [stdComplexGaussianMeasure_def, Measure.map_map continuous_star.measurable (by fun_prop),
    show (star ∘ fun w : Fin 1 → ℂ ↦ w 0) = (fun w : Fin 1 → ℂ ↦ w 0) ∘ star from rfl,
    ← Measure.map_map (by fun_prop) hstar_pi, hprop]

/-- Projection $\mathbf{g}^{\mathsf{H}}\mathbf{w}$ of
$\mathbf{g} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$ onto any deterministic unit-norm
beamforming vector $\mathbf{w} \in \mathbb{C}^M$ ($\|\mathbf{w}\|^2 = 1$) has law
`stdComplexGaussianMeasure` ($\mathcal{CN}(0, 1)$). -/
theorem hasLaw_hermitianInner_of_vecNormSq_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} {w : Fin M → ℂ} (hw : vecNormSq w = 1) {g : Ω → Fin M → ℂ}
    (hg : HasLaw g (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P) :
    HasLaw (fun ω ↦ hermitianInner (g ω) w) stdComplexGaussianMeasure P := by
  have hleft := hasLaw_hermitianInner_left_of_vecNormSq_eq_one hw hg
  have hstar := (HasLaw.mk continuous_star.measurable.aemeasurable
    map_star_stdComplexGaussianMeasure).fun_comp hleft
  simpa only [Function.comp_def, star_hermitianInner] using hstar

/-- Squared projection power $|\mathbf{g}^{\mathsf{H}}\mathbf{w}|^2$ of
$\mathbf{g} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$ onto any deterministic unit-norm
beamforming vector $\mathbf{w} \in \mathbb{C}^M$ ($\|\mathbf{w}\|^2 = 1$) has law
`expMeasure 1` ($\mathrm{Exp}(1) = \Gamma(1, 1)$). -/
theorem hasLaw_desiredPower_of_vecNormSq_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} {w : Fin M → ℂ} (hw : vecNormSq w = 1) {g : Ω → Fin M → ℂ}
    (hg : HasLaw g (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P) :
    HasLaw (fun ω ↦ desiredPower (g ω) w) (expMeasure 1) P := by
  have hinner := hasLaw_hermitianInner_of_vecNormSq_eq_one hw hg
  exact (HasLaw.mk (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2).aemeasurable
    map_norm_sq_stdComplexGaussianMeasure).fun_comp hinner

/-- The sum of $L \ge 1$ mutually independent $\mathrm{Exp}(1)$ interference powers has law
$\Gamma(L, 1)$. -/
theorem hasLaw_sum_expMeasure_eq_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℕ} [NeZero L] {I : Fin L → Ω → ℝ} (hind : iIndepFun I P)
    (hlaw : ∀ i : Fin L, HasLaw (I i) (expMeasure 1) P) :
    HasLaw (fun ω ↦ ∑ i : Fin L, I i ω) (gammaMeasure (L : ℝ) 1) P := by
  have hlaw' : ∀ i ∈ (Finset.univ : Finset (Fin L)), HasLaw (I i) (gammaMeasure 1 1) P :=
    fun i _ ↦ hlaw i
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using
    hind.hasLaw_sum_gammaMeasure (s := Finset.univ) (a := fun _ : Fin L ↦ (1 : ℝ))
      one_pos Finset.univ_nonempty (fun _ _ ↦ one_pos) hlaw'

/-- For an isometric subspace basis matrix $\mathbf{Q} \in \mathbb{C}^{d \times M}$ satisfying
$\mathbf{Q}\mathbf{Q}^{\mathsf{H}} = \mathbf{I}_d$ (representing the orthogonal projection onto a
$d$-dimensional nullspace, with $d = M - U + 1$ for ZF) and
$\mathbf{g} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$, the projected coordinate vector
$\mathbf{Q}\mathbf{g}$ has law $\mathcal{CN}(\mathbf{0}, \mathbf{I}_d)$. -/
theorem hasLaw_subspace_proj_properComplexGaussianMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M d : ℕ} {Q : Matrix (Fin d) (Fin M) ℂ} (hQ : Q * Qᴴ = 1)
    {g : Ω → Fin M → ℂ} (hg : HasLaw g (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P) :
    HasLaw (fun ω ↦ Q *ᵥ g ω) (properComplexGaussianMeasure (0 : Fin d → ℂ) 1) P := by
  have haff := hg.affine_properComplexGaussianMeasure Matrix.PosSemidef.one Q 0
  simpa [Matrix.mul_one, hQ] using haff

/-- For an isometric subspace basis matrix $\mathbf{Q} \in \mathbb{C}^{d \times M}$ with
$\mathbf{Q}\mathbf{Q}^{\mathsf{H}} = \mathbf{I}_d$, the orthogonal projector
$\mathbf{P}_u^\perp = \mathbf{Q}^{\mathsf{H}}\mathbf{Q}$ satisfies
$\|\mathbf{P}_u^\perp \mathbf{g}\|^2 = \|\mathbf{Q}\mathbf{g}\|^2$. -/
theorem vecNormSq_conjTranspose_mul_mulVec_of_mul_conjTranspose_eq_one {M d : ℕ}
    {Q : Matrix (Fin d) (Fin M) ℂ} (hQ : Q * Qᴴ = 1) (g : Fin M → ℂ) :
    vecNormSq ((Qᴴ * Q) *ᵥ g) = vecNormSq (Q *ᵥ g) := by
  apply Complex.ofReal_injective
  rw [← hermitianInner_self_eq_vecNormSq, ← hermitianInner_self_eq_vecNormSq]
  change star ((Qᴴ * Q) *ᵥ g) ⬝ᵥ ((Qᴴ * Q) *ᵥ g) = star (Q *ᵥ g) ⬝ᵥ (Q *ᵥ g)
  rw [← Matrix.mulVec_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hQ, Matrix.vecMul_one]

/-- Under $\mathbf{g} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$ and an isometric subspace basis
matrix $\mathbf{Q} \in \mathbb{C}^{d \times M}$ with
$\mathbf{Q}\mathbf{Q}^{\mathsf{H}} = \mathbf{I}_d$ ($d \ge 1$), the squared norm
$\|\mathbf{Q}\mathbf{g}\|^2 = \|\mathbf{P}_u^\perp \mathbf{g}\|^2$ on the $d$-dimensional subspace
has law $\Gamma(d, 1)$. -/
theorem hasLaw_vecNormSq_subspace_proj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin M) ℂ} (hQ : Q * Qᴴ = 1)
    {g : Ω → Fin M → ℂ} (hg : HasLaw g (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P) :
    HasLaw (fun ω ↦ vecNormSq (Q *ᵥ g ω)) (gammaMeasure (d : ℝ) 1) P := by
  have hproj := hasLaw_subspace_proj_properComplexGaussianMeasure hQ hg
  have hmap := map_sum_norm_sq_properComplexGaussianMeasure (Fin d)
  rw [Fintype.card_fin] at hmap
  have hm : Measurable (fun z : Fin d → ℂ ↦ ∑ i : Fin d, ‖z i‖ ^ 2) := by fun_prop
  exact (HasLaw.mk hm.aemeasurable hmap).fun_comp hproj

/-- Exact co-user nullspace projection identity for reference-port ZF precoding: if
$\mathbf{Q} \in \mathbb{C}^{d \times M}$ satisfies
$\mathbf{Q}\mathbf{Q}^{\mathsf{H}} = \mathbf{I}_d$ such that
$\mathbf{P}_u^\perp = \mathbf{Q}^{\mathsf{H}}\mathbf{Q}$ annihilates every interfering
reference-port column $\mathbf{h}_{i,1}$ ($i \neq u$) and fixes every vector orthogonal to
$\{\mathbf{h}_{i,1} : i \neq u\}$, then $U_1^{\mathrm{ZF}} =
\|\mathbf{P}_u^\perp \mathbf{h}_{u,1}\|^2 = \|\mathbf{Q}\mathbf{h}_{u,1}\|^2$. -/
theorem desiredPower_ref_zfPrecoder_eq_vecNormSq_proj {M U d : ℕ}
    {H1 : Matrix (Fin M) (Fin U) ℂ} (hInv : IsUnit (H1ᴴ * H1)) (u : Fin U)
    {Q : Matrix (Fin d) (Fin M) ℂ} (hQ : Q * Qᴴ = 1)
    (hNull : ∀ i : Fin U, i ≠ u → (Qᴴ * Q) *ᵥ (fun m ↦ H1 m i) = 0)
    (hFix : ∀ w : Fin M → ℂ,
      (∀ i : Fin U, i ≠ u → hermitianInner (fun m ↦ H1 m i) w = 0) →
        (Qᴴ * Q) *ᵥ w = w) :
    desiredPower (fun m ↦ H1 m u) (zfPrecoder H1 u) =
      vecNormSq ((Qᴴ * Q) *ᵥ (fun m ↦ H1 m u)) ∧
    desiredPower (fun m ↦ H1 m u) (zfPrecoder H1 u) =
      vecNormSq (Q *ᵥ (fun m ↦ H1 m u)) := by
  let hu : Fin M → ℂ := fun m ↦ H1 m u
  let w : Fin M → ℂ := zfUnnormalizedCol H1 u
  let c : ℂ := (H1ᴴ * H1)⁻¹ u u
  have hw_fix : (Qᴴ * Q) *ᵥ w = w :=
    hFix w fun i hne ↦ by simpa [w, hne] using hermitianInner_ref_zfUnnormalizedCol hInv i u
  have hw_sum : w = ∑ j : Fin U, ((H1ᴴ * H1)⁻¹ j u) • (fun m ↦ H1 m j) := by
    ext m; simp [w, zfUnnormalizedCol, zfUnnormalizedMatrix, Matrix.mul_apply, mul_comm]
  have hw_col : w = fun m ↦ c * ((Qᴴ * Q) *ᵥ hu) m := by
    have hmul : (Qᴴ * Q) *ᵥ w = c • ((Qᴴ * Q) *ᵥ hu) := by
      rw [hw_sum, Matrix.mulVec_sum]
      refine (Finset.sum_eq_single u (fun j _ hne ↦ ?_) (by simp)).trans
        (Matrix.mulVec_smul (Qᴴ * Q) c hu)
      rw [Matrix.mulVec_smul, hNull j hne, smul_zero]
    rw [hw_fix] at hmul; ext m; exact congrFun hmul m
  have hc1 : c * (vecNormSq (Q *ᵥ hu) : ℂ) = 1 := by
    have hinner : hermitianInner hu ((Qᴴ * Q) *ᵥ hu) = (vecNormSq (Q *ᵥ hu) : ℂ) := by
      rw [← hermitianInner_self_eq_vecNormSq]
      change star hu ⬝ᵥ ((Qᴴ * Q) *ᵥ hu) = star (Q *ᵥ hu) ⬝ᵥ (Q *ᵥ hu)
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    have hw1 : hermitianInner hu w = 1 := by
      simpa [hu, w] using hermitianInner_ref_zfUnnormalizedCol hInv u u
    rwa [hw_col, hermitianInner_smul_right, hinner] at hw1
  have hnorm1 : ‖c‖ * vecNormSq (Q *ᵥ hu) = 1 := by
    simpa [norm_mul, Real.norm_of_nonneg (vecNormSq_nonneg _)] using congrArg norm hc1
  have hnorm_w : vecNormSq (zfUnnormalizedCol H1 u) = ‖c‖ ^ 2 * vecNormSq (Q *ᵥ hu) := by
    change vecNormSq w = _
    rw [hw_col, vecNormSq_smul, vecNormSq_conjTranspose_mul_mulVec_of_mul_conjTranspose_eq_one hQ]
  have hmain : desiredPower hu (zfPrecoder H1 u) = vecNormSq (Q *ᵥ hu) := by
    rw [desiredPower_ref_zfPrecoder hInv u, hnorm_w]
    exact inv_eq_of_mul_eq_one_right (by nlinarith [hnorm1])
  exact ⟨hmain.trans
    (vecNormSq_conjTranspose_mul_mulVec_of_mul_conjTranspose_eq_one hQ hu).symm, hmain⟩

private lemma isUnit_gram_iff_linearIndependent {M k : ℕ} (v : Fin k → Fin M → ℂ) :
    IsUnit ((Matrix.of fun m i ↦ v i m)ᴴ * (Matrix.of fun m i ↦ v i m)) ↔
      LinearIndependent ℂ v := by
  have hker : ∀ c : Fin k → ℂ,
      ((Matrix.of fun m i ↦ v i m)ᴴ * (Matrix.of fun m i ↦ v i m)) *ᵥ c = 0 ↔
        (Matrix.of fun m i ↦ v i m) *ᵥ c = 0 := fun c ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]⟩
    have h0 : star c ⬝ᵥ (((Matrix.of fun m i ↦ v i m)ᴴ *
        (Matrix.of fun m i ↦ v i m)) *ᵥ c) = 0 := by rw [h, dotProduct_zero]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec] at h0
    exact vecNormSq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp
      ((hermitianInner_self_eq_vecNormSq _).symm.trans h0))
  have hHmul : ∀ c : Fin k → ℂ, (Matrix.of fun m i ↦ v i m) *ᵥ c = ∑ i : Fin k, c i • v i :=
    fun c ↦ by ext m; simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← not_iff_not, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff, Fintype.linearIndependent_iff]
  simp only [hker, hHmul, not_forall]
  exact ⟨fun ⟨c, hc, hsum⟩ ↦ ⟨c, hsum, not_forall.mp (funext_iff.not.mp hc)⟩,
    fun ⟨c, hsum, i, hci⟩ ↦ ⟨c, fun hc0 ↦ hci (congrFun hc0 i), hsum⟩⟩

private lemma exists_nullspace_isometry {M k : ℕ} {v : Fin k → Fin M → ℂ}
    (hv : LinearIndependent ℂ v) (hk : k ≤ M) :
    ∃ Q : Matrix (Fin (M - k)) (Fin M) ℂ,
      Q * Qᴴ = 1 ∧ (∀ i : Fin k, Q *ᵥ v i = 0) ∧
      (∀ w : Fin M → ℂ, (∀ i : Fin k, hermitianInner (v i) w = 0) → (Qᴴ * Q) *ᵥ w = w) := by
  let e := (EuclideanSpace.equiv (Fin M) ℂ).symm.toLinearEquiv
  let S := Submodule.span ℂ (Set.range fun i : Fin k ↦ e (v i))
  have hvE : LinearIndependent ℂ (fun i : Fin k ↦ e (v i)) :=
    Fintype.linearIndependent_iff.mpr fun c hc ↦
      Fintype.linearIndependent_iff.mp hv c (e.injective (by simpa [map_sum, map_smul] using hc))
  have hdim : Module.finrank ℂ Sᗮ = M - k := by
    have hsum := Submodule.finrank_add_finrank_orthogonal S
    rw [show Module.finrank ℂ S = k by simpa [S] using finrank_span_eq_card hvE,
      finrank_euclideanSpace_fin] at hsum; omega
  let b := (stdOrthonormalBasis ℂ Sᗮ).reindex (finCongr hdim)
  let Q : Matrix (Fin (M - k)) (Fin M) ℂ :=
    Matrix.of fun r m ↦ star ((b r : EuclideanSpace ℂ (Fin M)).ofLp m)
  have hQapply (r : Fin (M - k)) (x : Fin M → ℂ) :
      (Q *ᵥ x) r = inner ℂ (b r : EuclideanSpace ℂ (Fin M)) (e x) := by
    simp [Q, e, Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, mul_comm]
  refine ⟨Q, ?_, ?_, ?_⟩
  · ext r s; have hob := orthonormal_iff_ite.mp b.orthonormal r s
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct] at hob
    simpa [Q, Matrix.mul_apply, Matrix.one_apply, dotProduct, mul_comm] using hob
  · intro i; ext r; rw [hQapply, Pi.zero_apply]
    exact inner_eq_zero_symm.mp
      ((Submodule.mem_orthogonal S _).mp (b r).2 (e (v i)) (Submodule.subset_span ⟨i, rfl⟩))
  · intro w hw
    have hw_orth : e w ∈ Sᗮ := (Submodule.mem_orthogonal S _).mpr fun u hu ↦
      Submodule.span_induction (fun _ ⟨i, h⟩ ↦ h ▸ by
        simpa [e, EuclideanSpace.inner_eq_star_dotProduct, hermitianInner, dotProduct, mul_comm]
          using hw i) (by simp)
        (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun _ _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
    ext m; have hm := congrArg (fun t : Sᗮ ↦ (t : EuclideanSpace ℂ (Fin M)).ofLp m)
      (b.sum_repr ⟨e w, hw_orth⟩)
    simp [OrthonormalBasis.repr_apply_apply, Submodule.coe_inner,
      EuclideanSpace.inner_eq_star_dotProduct] at hm
    rw [← Matrix.mulVec_mulVec]
    simpa [Q, e, Matrix.mulVec, dotProduct, hQapply, EuclideanSpace.inner_eq_star_dotProduct,
      mul_comm] using hm

private lemma linearIndependent_insertNth_of_nullspace {M n d : ℕ} (u : Fin (n + 1))
    {y : Fin n → Fin M → ℂ} (hy : LinearIndependent ℂ y) {Q : Matrix (Fin d) (Fin M) ℂ}
    (hNull : ∀ j : Fin n, Q *ᵥ y j = 0) {g : Fin M → ℂ} (hg : Q *ᵥ g ≠ 0) :
    LinearIndependent ℂ (@Fin.insertNth n (fun _ ↦ Fin M → ℂ) u g y) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
  have hQsum : Q *ᵥ (∑ i : Fin (n + 1),
      c i • @Fin.insertNth n (fun _ ↦ Fin M → ℂ) u g y i) = 0 := by rw [hc, Matrix.mulVec_zero]
  rw [Matrix.mulVec_sum, Fin.sum_univ_succAbove _ u] at hQsum
  simp only [Matrix.mulVec_smul, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
    hNull, smul_zero, Finset.sum_const_zero, add_zero] at hQsum
  have hcu : c u = 0 := (smul_eq_zero.mp hQsum).resolve_right hg
  rw [Fin.sum_univ_succAbove _ u, hcu, zero_smul, zero_add] at hc
  simp only [Fin.insertNth_apply_succAbove] at hc
  have hcj := Fintype.linearIndependent_iff.mp hy (fun j ↦ c (u.succAbove j)) hc
  intro i; by_cases hiu : i = u
  · exact hiu ▸ hcu
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hiu; exact hcj j

private lemma ae_pos_vecNormSq_proj {M d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin M) ℂ}
    (hQ : Q * Qᴴ = 1) :
    ∀ᵐ g ∂properComplexGaussianMeasure (0 : Fin M → ℂ) 1, 0 < vecNormSq (Q *ᵥ g) := by
  have hlawQ := hasLaw_vecNormSq_subspace_proj hQ ⟨aemeasurable_id, Measure.map_id⟩
  exact (ae_map_iff hlawQ.aemeasurable (measurableSet_lt measurable_const measurable_id)).mp
    (hlawQ.map_eq ▸ ae_pos_gammaMeasure (d : ℝ) 1)

private lemma ae_linearIndependent_pi_properComplexGaussianMeasure (M : ℕ) :
    ∀ {k : ℕ}, k ≤ M →
      ∀ᵐ v ∂(Measure.pi fun _ : Fin k ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) 1),
        LinearIndependent ℂ v
  | 0, _ => Filter.Eventually.of_forall fun _ ↦ linearIndependent_empty_type
  | k + 1, hk1 => by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Fin M → ℂ) 0).symm
    have mp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) 1) 0).symm
    have hs : MeasurableSet {v : Fin (k + 1) → Fin M → ℂ | ¬LinearIndependent ℂ v} := by
      have hEq : {v : Fin (k + 1) → Fin M → ℂ | ¬LinearIndependent ℂ v} =
          (fun v : Fin (k + 1) → Fin M → ℂ ↦
            ((Matrix.of fun m i ↦ v i m)ᴴ * (Matrix.of fun m i ↦ v i m)).det) ⁻¹' {0} := by
        ext v; simp [← isUnit_gram_iff_linearIndependent, Matrix.isUnit_iff_isUnit_det]
      rw [hEq]; refine (Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)).measurable
        (measurableSet_singleton (0 : ℂ))
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]; fun_prop
    rw [ae_iff, ← mp.measure_preimage hs.nullMeasurableSet,
      Measure.prod_apply_symm (hs.preimage e.measurable)]
    have hae : ∀ᵐ y ∂(Measure.pi fun _ : Fin k ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) 1),
        properComplexGaussianMeasure (0 : Fin M → ℂ) 1
          ((fun x ↦ (x, y)) ⁻¹' (⇑e ⁻¹' {v | ¬LinearIndependent ℂ v})) = 0 := by
      filter_upwards [ae_linearIndependent_pi_properComplexGaussianMeasure M (by omega)] with y hy
      obtain ⟨Q, hQ, hNull, _⟩ := exists_nullspace_isometry hy (by omega)
      have : NeZero (M - k) := ⟨by omega⟩
      have hsub : ((fun x : Fin M → ℂ ↦ (x, y)) ⁻¹' (⇑e ⁻¹' {v | ¬LinearIndependent ℂ v})) ⊆
          {g : Fin M → ℂ | ¬0 < vecNormSq (Q *ᵥ g)} := fun g hg hpos ↦
        hg (linearIndependent_insertNth_of_nullspace 0 hy hNull fun h0 ↦ by simp [h0] at hpos)
      exact measure_mono_null hsub (ae_iff.mp (ae_pos_vecNormSq_proj hQ))
    rw [lintegral_congr_ae hae, lintegral_zero]

private lemma measurable_desiredPower_ref_zfPrecoder (M U : ℕ) (u : Fin U) :
    Measurable fun H : Fin U → Fin M → ℂ ↦
      desiredPower (H u) (zfPrecoder (Matrix.of fun m i ↦ H i m) u) := by
  have hG : Continuous fun H : Fin U → Fin M → ℂ ↦
      (Matrix.of fun m i ↦ H i m)ᴴ * (Matrix.of fun m i ↦ H i m) :=
    continuous_matrix fun i j ↦ by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]; fun_prop
  have hInv (j : Fin U) : Measurable fun H : Fin U → Fin M → ℂ ↦
      ((Matrix.of fun m i ↦ H i m)ᴴ * (Matrix.of fun m i ↦ H i m))⁻¹ j u := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    exact hG.matrix_det.measurable.inv.mul
      (((continuous_apply u).comp ((continuous_apply j).comp hG.matrix_adjugate)).measurable)
  have hCol (m : Fin M) : Measurable fun H : Fin U → Fin M → ℂ ↦
      zfUnnormalizedCol (Matrix.of fun m i ↦ H i m) u m := by
    simp only [zfUnnormalizedCol, zfUnnormalizedMatrix, Matrix.mul_apply, Matrix.of_apply]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      (by fun_prop : Measurable fun H : Fin U → Fin M → ℂ ↦ H j m).mul (hInv j)
  have hNorm := Real.continuous_sqrt.measurable.comp (Finset.measurable_sum Finset.univ fun m _ ↦
    (continuous_norm.pow 2).measurable.comp (hCol m))
  simp only [desiredPower, hermitianInner_eq_sum, zfPrecoder, mrtPrecoder, vecNorm, vecNormSq]
  exact (continuous_norm.pow 2).measurable.comp (Finset.measurable_sum Finset.univ fun m _ ↦
    (by fun_prop : Measurable fun H : Fin U → Fin M → ℂ ↦ star (H u m)).mul
      (((Complex.continuous_ofReal.measurable.comp hNorm).inv).mul (hCol m)))

/-- At the reference port $k = 1$, under mutually independent standard circularly symmetric
complex Gaussian channel vectors $\mathbf{h}_{1,1}, \ldots, \mathbf{h}_{U,1} \sim
\mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$ with $1 \le U \le M$, the ZF desired signal power
$U_1^{\mathrm{ZF}} = |\mathbf{h}_{u,1}^{\mathsf{H}}\mathbf{w}_u^{\mathrm{ZF}}|^2$ has law
$\Gamma(M - U + 1, 1)$. -/
theorem hasLaw_desiredPower_ref_zf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M U : ℕ} (hU : 1 ≤ U) (hUM : U ≤ M) (u : Fin U)
    {h1 : Fin U → Ω → Fin M → ℂ} (hIndep : iIndepFun h1 P)
    (hLaw : ∀ i : Fin U,
      HasLaw (h1 i) (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P) :
    HasLaw (fun ω ↦ desiredPower (h1 u ω) (zfPrecoder (Matrix.of fun m i ↦ h1 i ω m) u))
      (gammaMeasure ((M - U + 1 : ℕ) : ℝ) 1) P := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : U ≠ 0)
  have : IsProbabilityMeasure P := ⟨by
    have hmap := congrArg (· Set.univ) (hLaw u).map_eq
    rwa [Measure.map_apply_of_aemeasurable (hLaw u).aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ (μ := properComplexGaussianMeasure (0 : Fin M → ℂ) 1)]
      at hmap⟩
  have hJoint : HasLaw (fun ω i ↦ h1 i ω)
      (Measure.pi fun _ : Fin (n + 1) ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P :=
    ⟨AEMeasurable.of_eval fun i ↦ (hLaw i).aemeasurable,
      ((iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hLaw i).aemeasurable).mp hIndep).trans
        (by simp_rw [(hLaw _).map_eq])⟩
  let F := fun H : Fin (n + 1) → Fin M → ℂ ↦
    desiredPower (H u) (zfPrecoder (Matrix.of fun m i ↦ H i m) u)
  have hF : Measurable F := measurable_desiredPower_ref_zfPrecoder M (n + 1) u
  refine (HasLaw.mk hF.aemeasurable (Measure.ext fun s hs ↦ ?_)).fun_comp hJoint
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Fin M → ℂ) u).symm
  have mp := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) 1) u).symm
  rw [Measure.map_apply hF hs, ← mp.measure_preimage (hF hs).nullMeasurableSet,
    Measure.prod_apply_symm ((hF hs).preimage e.measurable)]
  have hae : ∀ᵐ y ∂(Measure.pi fun _ : Fin n ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) 1),
      properComplexGaussianMeasure (0 : Fin M → ℂ) 1
        ((fun x ↦ (x, y)) ⁻¹' (⇑e ⁻¹' (F ⁻¹' s))) = gammaMeasure ((M - n : ℕ) : ℝ) 1 s := by
    filter_upwards [ae_linearIndependent_pi_properComplexGaussianMeasure M (by omega)] with y hy
    obtain ⟨Q, hQ, hNull, hFix⟩ := exists_nullspace_isometry hy (by omega)
    have : NeZero (M - n) := ⟨by omega⟩
    have hlawQ := hasLaw_vecNormSq_subspace_proj hQ ⟨aemeasurable_id, Measure.map_id⟩
    have heq_ae : ((fun x : Fin M → ℂ ↦ (x, y)) ⁻¹' (⇑e ⁻¹' (F ⁻¹' s))) =ᵐ[
        properComplexGaussianMeasure (0 : Fin M → ℂ) 1]
        (fun g : Fin M → ℂ ↦ vecNormSq (Q *ᵥ g)) ⁻¹' s := by
      filter_upwards [ae_pos_vecNormSq_proj hQ] with g hg
      let H := @Fin.insertNth n (fun _ ↦ Fin M → ℂ) u g y
      have hInv := (isUnit_gram_iff_linearIndependent H).mpr
        (linearIndependent_insertNth_of_nullspace u hy hNull (fun h0 ↦ by simp [h0] at hg))
      have hFH : F H = vecNormSq (Q *ᵥ g) := by
        simpa [F, H] using (desiredPower_ref_zfPrecoder_eq_vecNormSq_proj hInv u hQ
          (fun i hiu ↦ by obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hiu; simpa [H,
            ← Matrix.mulVec_mulVec] using congrArg (Qᴴ *ᵥ ·) (hNull j))
          (fun w hw ↦ hFix w fun j ↦ by
            simpa [H] using hw (u.succAbove j) (Fin.succAbove_ne u j))).2
      exact iff_of_eq (congrArg (· ∈ s) hFH)
    rw [measure_congr heq_ae, ← Measure.map_apply (by simp only [vecNormSq]; fun_prop) hs]
    exact congrArg (· s) hlawQ.map_eq
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one,
    show M - (n + 1) + 1 = M - n by omega]

/-! ### 6. Non-Reference Port Discrepancy Analysis -/

/-- At an uncorrelated non-reference port ($\mu_k = 0$), the displaced channel vector
`displacedGaussianVec 0 (x0 ω) (xk ω)` equals `xk ω`, so its squared projection onto any
deterministic unit beamformer $\mathbf{w}$ ($\|\mathbf{w}\|^2 = 1$) has law
$\mathrm{Exp}(1) = \Gamma(1, 1)$. -/
theorem hasLaw_desiredPower_displaced_zero_unit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} {w : Fin M → ℂ} (hw : vecNormSq w = 1) (x0 : Ω → Fin M → ℂ)
    {xk : Ω → Fin M → ℂ} (hxk : HasLaw xk (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P) :
    HasLaw (fun ω ↦ desiredPower (displacedGaussianVec 0 (x0 ω) (xk ω)) w)
      (gammaMeasure 1 1) P := by
  change HasLaw (fun ω ↦ desiredPower (displacedGaussianVec 0 (x0 ω) (xk ω)) w) (expMeasure 1) P
  simpa only [displacedGaussianVec_zero] using hasLaw_desiredPower_of_vecNormSq_eq_one hw hxk

/-- For any multi-antenna BS array ($M \ge 2$), the $\Gamma(1, 1) = \mathrm{Exp}(1)$ law of the
squared projection of an independent $\mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$ non-reference port
channel onto a unit-norm beamformer has mean $1$, whereas $\Gamma(M, 1)$ has mean $M \ge 2$;
consequently $\Gamma(1, 1) \neq \Gamma(M, 1)$. -/
theorem counterexample_nonref_port_gain_ne_gammaMeasure {M : ℕ} (hM : 2 ≤ M) :
    ∫ x : ℝ, x ∂gammaMeasure 1 1 = 1 ∧
      ∫ x : ℝ, x ∂gammaMeasure (M : ℝ) 1 = (M : ℝ) ∧
      gammaMeasure (1 : ℝ) 1 ≠ gammaMeasure (M : ℝ) 1 := by
  have h1 : ∫ x : ℝ, x ∂gammaMeasure 1 1 = 1 := by simp [integral_id_gammaMeasure one_pos one_pos]
  have h2 : ∫ x : ℝ, x ∂gammaMeasure (M : ℝ) 1 = (M : ℝ) := by
    simp [integral_id_gammaMeasure (by positivity : (0 : ℝ) < (M : ℝ)) one_pos]
  refine ⟨h1, h2, fun hEq ↦ ?_⟩
  have hmean : (1 : ℝ) = (M : ℝ) := by rw [← h1, ← h2, hEq]
  linarith [show (2 : ℝ) ≤ (M : ℝ) from Nat.ofNat_le_cast.mpr hM]

end Papers.arxiv_2605_23260
