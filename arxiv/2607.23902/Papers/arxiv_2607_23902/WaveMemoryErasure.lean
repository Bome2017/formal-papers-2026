module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Dehghani, "Autonomous Physical
   Computation: A Categorical Closure Criterion for Physical and Neuromorphic Reservoirs",
   arXiv:2607.23902 (v1), https://arxiv.org/abs/2607.23902v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2607_23902.Defs

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Stroboscopic Wave Memory, Trajectory Readout, and Phase-Opposed Erasure

Analytical, geometric, and Hilbert-space memory properties of the stroboscopic walker reservoir:
global smoothness, radial gradients, and $L^2(\Omega)$ energy positivity of the Bessel wave source;
exponential decay powers, phase-locked forces, and dimensionless rescaling; trajectory-trace sums,
truncation bounds, Markov memory horizons, trajectory RMS distance, and local slope readout; and
inner-product interference, $\pi$-shift decomposition, destructive erasure, erasure efficiency, and
finite-time trajectory reversal.

## Main declarations

- `Papers.arxiv_2607_23902.contDiff_besselSource`,
  `Papers.arxiv_2607_23902.gradient_besselSource_self`,
  `Papers.arxiv_2607_23902.gradient_besselSource_of_ne`,
  `Papers.arxiv_2607_23902.gradient_harmonicPotential`,
  `Papers.arxiv_2607_23902.memLp_besselSource`,
  `Papers.arxiv_2607_23902.integral_sq_besselSource_zero_pos`: Bessel smoothness, gradients, and
  $L^2(\Omega)$ energy positivity.
- `Papers.arxiv_2607_23902.memoryDecay_pow`,
  `Papers.arxiv_2607_23902.waveForce_bounceSign_smul`, `Papers.arxiv_2607_23902.rescaledField`,
  `Papers.arxiv_2607_23902.rescaledField_writeWave_besselSource`: decay powers, phase-locked
  guidance force, and dimensionless wave update.
- `Papers.arxiv_2607_23902.waveFieldSeq`,
  `Papers.arxiv_2607_23902.waveFieldSeq_zero_eq_lag_sum`,
  `Papers.arxiv_2607_23902.walkerStep_iterate_field_eq_waveFieldSeq`,
  `Papers.arxiv_2607_23902.truncatedWaveField`, `Papers.arxiv_2607_23902.waveWritingMap`,
  `Papers.arxiv_2607_23902.norm_waveFieldSeq_sub_truncatedWaveField_le`,
  `Papers.arxiv_2607_23902.residualBound_le_iff_horizon_le`,
  `Papers.arxiv_2607_23902.trajectoryRmsDist`, `Papers.arxiv_2607_23902.HasTrajectoryMemory`,
  `Papers.arxiv_2607_23902.readSlope_waveFieldSeq_zero`: trajectory traces, truncation bounds,
  Markov horizon, RMS distance, and gradient history readout.
- `Papers.arxiv_2607_23902.norm_sq_waveFieldSeq_zero_eq_double_sum`,
  `Papers.arxiv_2607_23902.waveForce_phaseShift`, `Papers.arxiv_2607_23902.postShiftOldField`,
  `Papers.arxiv_2607_23902.postShiftNewField`,
  `Papers.arxiv_2607_23902.waveFieldSeq_add_eq_old_add_new`,
  `Papers.arxiv_2607_23902.norm_add_sq_lt_norm_sq_iff`,
  `Papers.arxiv_2607_23902.erasureEfficiency_pos_iff`,
  `Papers.arxiv_2607_23902.erasureEfficiency_eq_one_iff`,
  `Papers.arxiv_2607_23902.relativeWaveEnergy`,
  `Papers.arxiv_2607_23902.besselSource_high_memory_erasure`,
  `Papers.arxiv_2607_23902.backtrackingError`,
  `Papers.arxiv_2607_23902.HasFiniteTimeReversal`: interference, $\pi$-shift decomposition,
  destructive erasure, erasure efficiency, concrete Bessel erasure, and finite-time reversal.

## Source correspondence

Formalizes `arXiv:2607.23902v1`, `waveComp.tex` (`\label{sec:model}`,
Eqs. (1)--(17)), `s1_physModelWave.tex`, and `s2_memoryErasure.tex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_23902

open MeasureTheory Metric Set
open scoped ENNReal Gradient Real

/-! ### Bessel Source Smoothness, Gradients, and $L^2(\Omega)$ Energy Properties -/

private lemma besselSource_eq_regularizedHGFun (h₀ k_F : ℝ) (r ρ : EuclideanPlane) :
    besselSource h₀ k_F r ρ =
      h₀ * (Complex.regularizedHGFun 0 {1} ((-(k_F ^ 2 / 4) * ‖ρ - r‖ ^ 2 : ℝ) : ℂ)).re := by
  rw [besselSource_def, Real.besselJ_eq_rpow_mul, Real.rpow_zero, one_mul, zero_add]
  rw [show -((k_F * ‖ρ - r‖ / 2) ^ 2) = -(k_F ^ 2 / 4) * ‖ρ - r‖ ^ 2 by ring]; norm_num

private lemma contDiff_regularizedHGFun_one_re :
    ContDiff ℝ ⊤ (fun y : ℝ ↦ (Complex.regularizedHGFun 0 {1} (y : ℂ)).re) :=
  AnalyticOnNhd.contDiff fun y _ ↦ (Complex.reCLM.analyticAt _).comp
    (((Complex.analyticAt_regularizedHGFun_zero (y : ℂ)).restrictScalars).comp
      (Complex.ofRealCLM.analyticAt y))

/-- Smoothness ($C^\infty$) of $\psi_{\mathbf{r}}(\rho) = h_0 J_0(k_F \lVert \rho - \mathbf{r}
\rVert)$ across $\mathbb{R}^2$, including at $\rho = \mathbf{r}$. -/
theorem contDiff_besselSource (h₀ k_F : ℝ) (r : EuclideanPlane) :
    ContDiff ℝ ⊤ (besselSource h₀ k_F r) := by
  rw [funext (besselSource_eq_regularizedHGFun h₀ k_F r)]
  exact contDiff_const.mul (contDiff_regularizedHGFun_one_re.comp
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)))

/-- Global Fréchet differentiability of the Bessel wave source $\psi_{\mathbf{r}}$. -/
theorem differentiable_besselSource (h₀ k_F : ℝ) (r : EuclideanPlane) :
    Differentiable ℝ (besselSource h₀ k_F r) :=
  (contDiff_besselSource h₀ k_F r).differentiable (by simp)

/-- Uniform amplitude bound $|\psi_{\mathbf{r}}(\rho)| \le |h_0|$ on $\mathbb{R}^2$. -/
theorem abs_besselSource_le (h₀ k_F : ℝ) (r ρ : EuclideanPlane) :
    |besselSource h₀ k_F r ρ| ≤ |h₀| := by
  rw [besselSource_def, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg h₀)
    (by simpa using Real.abs_besselJ_natCast_le_one 0 (k_F * ‖ρ - r‖))

private lemma hasGradientAt_besselSource_aux (h₀ k_F : ℝ) (r ρ : EuclideanPlane) :
    HasGradientAt (besselSource h₀ k_F r)
      ((-(h₀ * k_F ^ 2 / 2) * (Complex.regularizedHGFun 0 {2}
        ((-(k_F ^ 2 / 4) * ‖ρ - r‖ ^ 2 : ℝ) : ℂ)).re) • (ρ - r)) ρ := by
  let f : ℝ → ℝ := fun y ↦ h₀ * (Complex.regularizedHGFun 0 {1} (y : ℂ)).re
  let g : EuclideanPlane → ℝ := fun z ↦ -(k_F ^ 2 / 4) * ‖z - r‖ ^ 2
  rw [show besselSource h₀ k_F r = f ∘ g from funext (besselSource_eq_regularizedHGFun h₀ k_F r)]
  have hf : HasDerivAt f (h₀ * (Complex.regularizedHGFun 0 {2} (g ρ : ℂ)).re) (g ρ) := by
    have hd := (Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re 1 (g ρ)).const_mul h₀
    norm_num at hd; exact hd
  have hg : HasGradientAt g ((-(k_F ^ 2 / 2)) • (ρ - r)) ρ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((TauCeti.hasGradientAt_norm_sq_sub r ρ).hasFDerivAt.const_mul
      (-(k_F ^ 2 / 4))).congr_fderiv ?_
    ext v; simp only [InnerProductSpace.toDual_apply_apply, smul_apply, smul_eq_mul,
      real_inner_smul_left]; ring
  convert HasDerivAt.comp_hasGradientAt (f := f) (g := g) (x := ρ) hf hg using 1
  rw [smul_smul]; congr 1; ring

/-- At the impact center $\rho = \mathbf{r}$, $\psi_{\mathbf{r}}$ has zero gradient. -/
@[simp, grind =] theorem gradient_besselSource_self (h₀ k_F : ℝ) (r : EuclideanPlane) :
    ∇ (besselSource h₀ k_F r) r = 0 :=
  (show HasGradientAt (besselSource h₀ k_F r) 0 r by
    simpa using hasGradientAt_besselSource_aux h₀ k_F r r).gradient

@[simp, grind =] lemma readSlope_besselSource_self (h₀ k_F : ℝ) (r : EuclideanPlane) :
    readSlope (besselSource h₀ k_F r) r = 0 := by rw [readSlope_def, gradient_besselSource_self]

/-- Radial gradient formula for $\psi_{\mathbf{r}}$ away from $\mathbf{r}$. -/
theorem gradient_besselSource_of_ne (h₀ k_F : ℝ) {r ρ : EuclideanPlane} (h : ρ ≠ r) :
    ∇ (besselSource h₀ k_F r) ρ =
      (-(h₀ * k_F * Real.besselJ 1 (k_F * ‖ρ - r‖)) / ‖ρ - r‖) • (ρ - r) := by
  have hR : ‖ρ - r‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hb1 : Real.besselJ 1 (k_F * ‖ρ - r‖) = (k_F * ‖ρ - r‖ / 2) *
      (Complex.regularizedHGFun 0 {2} ((-(k_F ^ 2 / 4) * ‖ρ - r‖ ^ 2 : ℝ) : ℂ)).re := by
    rw [Real.besselJ_eq_rpow_mul, Real.rpow_one,
      show -((k_F * ‖ρ - r‖ / 2) ^ 2) = -(k_F ^ 2 / 4) * ‖ρ - r‖ ^ 2 by ring]; norm_num
  refine (show HasGradientAt (besselSource h₀ k_F r) _ ρ from ?_).gradient
  convert hasGradientAt_besselSource_aux h₀ k_F r ρ using 2
  rw [hb1]; field_simp [hR]

/-- Gradient of the harmonic potential $V(\mathbf{r}) = \frac{1}{2} m \omega^2 \lVert \mathbf{r}
\rVert^2$. -/
@[simp, grind =] theorem gradient_harmonicPotential (m_mass ω : ℝ) (r : EuclideanPlane) :
    ∇ (harmonicPotential m_mass ω) r = (m_mass * ω ^ 2) • r := by
  rw [show harmonicPotential m_mass ω = fun y ↦ (m_mass * ω ^ 2) / 2 * ‖y‖ ^ 2 + 0 by
    ext y; rw [harmonicPotential_def]; ring]
  exact TauCeti.gradient_mul_norm_sq_add (m_mass * ω ^ 2) 0 r

/-- Membership $\psi_{\mathbf{r}} \in L^2(\Omega)$ on any finite-measure bath domain $\Omega$. -/
theorem memLp_besselSource (h₀ k_F : ℝ) (r : EuclideanPlane)
    {Ω : Set EuclideanPlane} (hΩ : volume Ω ≠ ⊤) :
    MemLp (besselSource h₀ k_F r) 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ
  exact MemLp.of_bound (contDiff_besselSource h₀ k_F r).continuous.aestronglyMeasurable |h₀|
    (ae_of_all _ fun ρ ↦ by simpa [Real.norm_eq_abs] using abs_besselSource_le h₀ k_F r ρ)

/-- Integrability of $\psi_{\mathbf{r}}^2$ on any finite-measure bath domain $\Omega$. -/
theorem integrableOn_sq_besselSource (h₀ k_F : ℝ) (r : EuclideanPlane)
    {Ω : Set EuclideanPlane} (hΩ : volume Ω ≠ ⊤) :
    IntegrableOn (fun ρ ↦ (besselSource h₀ k_F r ρ) ^ 2) Ω volume :=
  (memLp_besselSource h₀ k_F r hΩ).integrable_sq

/-- Upper bound $\int_\Omega \psi_{\mathbf{r}}(\rho)^2\,d\rho \le h_0^2\,\mathrm{vol}(\Omega)$ on
finite-measure $\Omega$. -/
theorem integral_sq_besselSource_le (h₀ k_F : ℝ) (r : EuclideanPlane)
    {Ω : Set EuclideanPlane} (hΩ : volume Ω ≠ ⊤) :
    ∫ ρ in Ω, (besselSource h₀ k_F r ρ) ^ 2 ≤ h₀ ^ 2 * volume.real Ω := by
  refine (setIntegral_mono (integrableOn_sq_besselSource h₀ k_F r hΩ)
    (integrableOn_const (C := h₀ ^ 2) hΩ) fun ρ ↦ ?_).trans_eq
    (by rw [setIntegral_const, smul_eq_mul, mul_comm])
  rw [← sq_abs (besselSource h₀ k_F r ρ), ← sq_abs h₀]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_besselSource_le h₀ k_F r ρ) 2

/-- Strict positivity $\int_\Omega \psi_{\mathbf{0}}(\rho)^2\,d\rho > 0$ on any finite-measure open
bath domain $\Omega$ containing $\mathbf{0}$ when $h_0 \neq 0$. -/
theorem integral_sq_besselSource_zero_pos {Ω : Set EuclideanPlane} {h₀ k_F : ℝ}
    (hh₀ : h₀ ≠ 0) (hΩ_open : IsOpen Ω) (h0 : (0 : EuclideanPlane) ∈ Ω)
    (hΩ_fin : volume Ω ≠ ⊤) : 0 < ∫ ρ in Ω, (besselSource h₀ k_F 0 ρ) ^ 2 := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    (integrableOn_sq_besselSource h₀ k_F 0 hΩ_fin)]
  exact ((isOpen_compl_singleton.preimage
    ((contDiff_besselSource h₀ k_F 0).continuous.pow 2)).inter hΩ_open).measure_pos volume
    ⟨0, by simp [hh₀], h0⟩

/-! ### Stroboscopic Decay Identities, Phase-Locked Force, and Dimensionless Rescaling -/

/-- Over $m$ Faraday periods, $\lambda = \exp(-1 / M_e)$ satisfies $\lambda^m = \exp(-m / M_e)$. -/
theorem memoryDecay_pow (M_e : ℝ) (m : ℕ) :
    (memoryDecay M_e) ^ m = Real.exp (-(m : ℝ) / M_e) := by
  rw [memoryDecay_def, ← Real.exp_nat_mul]; congr 1; ring

@[simp, grind =] lemma readSlope_smul (c : ℝ) (H : EuclideanPlane → ℝ) (r : EuclideanPlane) :
    readSlope (c • H) r = c • readSlope H r := by
  rw [readSlope_def, readSlope_def, TauCeti.gradient_const_smul, RCLike.conj_to_real]

/-- In the phase-locked regime $H = \sigma H_{\mathrm{base}}$, $\sigma^2 = 1$ cancels and the wave
force reduces to $-C \nabla H_{\mathrm{base}}(\mathbf{r})$. -/
theorem waveForce_bounceSign_smul (C_coup : ℝ) (σ : ℤˣ)
    (H_base : EuclideanPlane → ℝ) (r : EuclideanPlane) :
    waveForce C_coup σ (bounceSign σ • H_base) r = -C_coup • readSlope H_base r := by
  rw [waveForce_def, readSlope_smul, smul_smul]; congr 1
  rw [show -(C_coup * bounceSign σ) * bounceSign σ = -(C_coup * (bounceSign σ * bounceSign σ))
    by ring, bounceSign_mul_self, mul_one]

/-- Nondimensionalized wave-memory field $\bar{H}(\bar{\rho}) = H(\lambda_F \bar{\rho}) / h_0$. -/
def rescaledField (lam_F h₀ : ℝ) (H : EuclideanPlane → ℝ) (ρ_bar : EuclideanPlane) : ℝ :=
  H (lam_F • ρ_bar) / h₀

lemma rescaledField_def (lam_F h₀ : ℝ) (H : EuclideanPlane → ℝ) (ρ_bar : EuclideanPlane) :
    rescaledField lam_F h₀ H ρ_bar = H (lam_F • ρ_bar) / h₀ := rfl

/-- Dimensionless Bessel wave-writing update $\bar{H}_{n+1}(\bar{\rho}) = \lambda
\bar{H}_n(\bar{\rho}) + \sigma J_0(2\pi \lVert \bar{\rho} - \mathbf{r} / \lambda_F \rVert)$. -/
theorem rescaledField_writeWave_besselSource {lam_F h₀ : ℝ} (hlam_F : 0 < lam_F) (hh₀ : h₀ ≠ 0)
    (lam : ℝ) (r : EuclideanPlane) (σ : ℤˣ) (H : EuclideanPlane → ℝ) (ρ_bar : EuclideanPlane) :
    rescaledField lam_F h₀
        (writeWave lam (besselSource h₀ (faradayWavenumber lam_F)) r σ H) ρ_bar =
      lam * rescaledField lam_F h₀ H ρ_bar +
        bounceSign σ * Real.besselJ 0 (2 * Real.pi * ‖ρ_bar - (1 / lam_F) • r‖) := by
  have hsub : lam_F • ρ_bar - r = lam_F • (ρ_bar - (1 / lam_F) • r) := by
    rw [smul_sub, smul_smul, mul_one_div_cancel hlam_F.ne', one_smul]
  have hnorm : faradayWavenumber lam_F * ‖lam_F • ρ_bar - r‖ =
      2 * Real.pi * ‖ρ_bar - (1 / lam_F) • r‖ := by
    rw [hsub, norm_smul, Real.norm_of_nonneg hlam_F.le, ← mul_assoc,
      faradayWavenumber_mul_wavelength hlam_F.ne']
  rw [rescaledField_def, rescaledField_def, writeWave_def, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, besselSource_def, hnorm]
  field_simp [hh₀]

/-! ### Trajectory Trace, Finite-Horizon Truncation, Markov Horizon, and Slope History -/

section ModuleTrace

variable {𝓗 : Type*} [AddCommGroup 𝓗] [Module ℝ 𝓗]

/-- Iterated wave-memory field sequence $H_n \in \mathcal{H}$ generated from $H_0$ along impact
positions $\mathbf{r}$ and bounce phases $\sigma$ with decay factor $\lambda$. -/
def waveFieldSeq (lam : ℝ) (ψ : EuclideanPlane → 𝓗) (r : ℕ → EuclideanPlane) (σ : ℕ → ℤˣ)
    (H₀ : 𝓗) : ℕ → 𝓗
  | 0 => H₀
  | n + 1 => writeWave lam ψ (r n) (σ n) (waveFieldSeq lam ψ r σ H₀ n)
lemma waveFieldSeq_def (lam : ℝ) (ψ : EuclideanPlane → 𝓗) (r : ℕ → EuclideanPlane) (σ : ℕ → ℤˣ)
    (H₀ : 𝓗) (n : ℕ) : waveFieldSeq lam ψ r σ H₀ n = match n with
      | 0 => H₀ | m + 1 => writeWave lam ψ (r m) (σ m) (waveFieldSeq lam ψ r σ H₀ m) := by
  cases n <;> rfl
@[simp, grind =] lemma waveFieldSeq_zero (lam : ℝ) (ψ : EuclideanPlane → 𝓗)
    (r : ℕ → EuclideanPlane) (σ : ℕ → ℤˣ) (H₀ : 𝓗) : waveFieldSeq lam ψ r σ H₀ 0 = H₀ := rfl
@[simp, grind =] lemma waveFieldSeq_succ (lam : ℝ) (ψ : EuclideanPlane → 𝓗)
    (r : ℕ → EuclideanPlane) (σ : ℕ → ℤˣ) (H₀ : 𝓗) (n : ℕ) :
    waveFieldSeq lam ψ r σ H₀ (n + 1) =
      writeWave lam ψ (r n) (σ n) (waveFieldSeq lam ψ r σ H₀ n) := rfl

/-- Closed-form trajectory-trace expansion $H_n = \lambda^n H_0 + \sum_{j=0}^{n-1}
\lambda^{n-1-j} \sigma_j \psi_{\mathbf{r}_j}$. -/
theorem waveFieldSeq_eq_sum_add (lam : ℝ) (ψ : EuclideanPlane → 𝓗) (r : ℕ → EuclideanPlane)
    (σ : ℕ → ℤˣ) (H₀ : 𝓗) (n : ℕ) :
    waveFieldSeq lam ψ r σ H₀ n =
      lam ^ n • H₀ + ∑ j ∈ Finset.range n, (lam ^ (n - 1 - j) * bounceSign (σ j)) • ψ (r j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [waveFieldSeq_succ, ih, writeWave_def, smul_add, smul_smul, Finset.smul_sum,
      Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, ← pow_succ',
      add_assoc]
    congr 2; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [smul_smul]; congr 1
    rw [show n - j = (n - 1 - j) + 1 by rw [Finset.mem_range] at hj; omega, pow_succ]; ring

/-- Lag-indexed trajectory-trace formula $H_n = \sum_{q=1}^n \lambda^{q-1} \sigma_{n-q}
\psi_{\mathbf{r}_{n-q}}$ for $H_0 = 0$. -/
theorem waveFieldSeq_zero_eq_lag_sum (lam : ℝ) (ψ : EuclideanPlane → 𝓗) (r : ℕ → EuclideanPlane)
    (σ : ℕ → ℤˣ) (n : ℕ) :
    waveFieldSeq lam ψ r σ 0 n =
      ∑ q ∈ Finset.Icc 1 n, (lam ^ (q - 1) * bounceSign (σ (n - q))) • ψ (r (n - q)) := by
  rw [waveFieldSeq_eq_sum_add, smul_zero, zero_add]
  refine Finset.sum_bij (fun j _ ↦ n - j)
    (fun j hj ↦ by rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr (by omega))
    (fun j₁ hj₁ j₂ hj₂ _ ↦ by rw [Finset.mem_range] at hj₁ hj₂; omega)
    (fun q hq ↦ by rw [Finset.mem_Icc] at hq; exact ⟨n - q, Finset.mem_range.mpr (by omega),
      by omega⟩)
    fun j hj ↦ by
      rw [Finset.mem_range] at hj
      rw [show n - 1 - j = n - j - 1 by omega, show n - (n - j) = j by omega]

/-- Finite-memory $L$-step truncated wave field $H_n^{(L)} = \sum_{q=1}^L \lambda^{q-1}
\sigma_{n-q} \psi_{\mathbf{r}_{n-q}}$. -/
def truncatedWaveField (lam : ℝ) (ψ : EuclideanPlane → 𝓗) (r : ℕ → EuclideanPlane) (σ : ℕ → ℤˣ)
    (n L : ℕ) : 𝓗 :=
  ∑ q ∈ Finset.Icc 1 L, (lam ^ (q - 1) * bounceSign (σ (n - q))) • ψ (r (n - q))
lemma truncatedWaveField_def (lam : ℝ) (ψ : EuclideanPlane → 𝓗) (r : ℕ → EuclideanPlane)
    (σ : ℕ → ℤˣ) (n L : ℕ) : truncatedWaveField lam ψ r σ n L =
      ∑ q ∈ Finset.Icc 1 L, (lam ^ (q - 1) * bounceSign (σ (n - q))) • ψ (r (n - q)) := rfl
@[simp, grind =] lemma truncatedWaveField_zero (lam : ℝ) (ψ : EuclideanPlane → 𝓗)
    (r : ℕ → EuclideanPlane) (σ : ℕ → ℤˣ) (n : ℕ) :
    truncatedWaveField lam ψ r σ n 0 = 0 := by simp [truncatedWaveField_def]

/-- Finite-memory wave-writing map $\mathcal{W}_L : (\mathrm{Fin}\,L \to \mathbb{R}^2) \to
\mathcal{H}$ on chronological $L$-step trajectory segments. -/
def waveWritingMap {L : ℕ} (lam : ℝ) (ψ : EuclideanPlane → 𝓗) (σ_seg : Fin L → ℤˣ)
    (seg : Fin L → EuclideanPlane) : 𝓗 :=
  ∑ i : Fin L, (lam ^ (L - 1 - (i : ℕ)) * bounceSign (σ_seg i)) • ψ (seg i)
lemma waveWritingMap_def {L : ℕ} (lam : ℝ) (ψ : EuclideanPlane → 𝓗) (σ_seg : Fin L → ℤˣ)
    (seg : Fin L → EuclideanPlane) : waveWritingMap lam ψ σ_seg seg =
      ∑ i : Fin L, (lam ^ (L - 1 - (i : ℕ)) * bounceSign (σ_seg i)) • ψ (seg i) := rfl

/-- Constant-phase factorization of the finite-memory wave-writing map $\mathcal{W}_L$. -/
theorem waveWritingMap_const_phase {L : ℕ} (lam : ℝ) (ψ : EuclideanPlane → 𝓗) (σ₀ : ℤˣ)
    (seg : Fin L → EuclideanPlane) :
    waveWritingMap lam ψ (fun _ ↦ σ₀) seg =
      bounceSign σ₀ • ∑ i : Fin L, lam ^ (L - 1 - (i : ℕ)) • ψ (seg i) := by
  rw [waveWritingMap_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_comm]

/-- On the chronological segment $(\mathbf{r}_{n-L}, \ldots, \mathbf{r}_{n-1})$ for $L \le n$,
$\mathcal{W}_L$ equals $H_n^{(L)}$. -/
theorem waveWritingMap_eq_truncatedWaveField (lam : ℝ) (ψ : EuclideanPlane → 𝓗)
    (r : ℕ → EuclideanPlane) (σ : ℕ → ℤˣ) {n L : ℕ} (hLn : L ≤ n) :
    waveWritingMap lam ψ (fun i : Fin L ↦ σ (n - L + i)) (fun i : Fin L ↦ r (n - L + i)) =
      truncatedWaveField lam ψ r σ n L := by
  rw [waveWritingMap_def, truncatedWaveField_def]
  refine Finset.sum_bij (fun (i : Fin L) _ ↦ L - (i : ℕ))
    (fun i _ ↦ Finset.mem_Icc.mpr (by have := i.isLt; omega))
    (fun i₁ _ i₂ _ _ ↦ Fin.ext (by have := i₁.isLt; have := i₂.isLt; omega))
    (fun q hq ↦ by rw [Finset.mem_Icc] at hq; exact ⟨⟨L - q, by omega⟩, Finset.mem_univ _,
      by dsimp only; omega⟩)
    fun i _ ↦ by
      have := i.isLt
      rw [show L - 1 - (i : ℕ) = L - (i : ℕ) - 1 by omega,
        show n - L + (i : ℕ) = n - (L - (i : ℕ)) by omega]

end ModuleTrace

@[simp, grind =] lemma walkerStep_iterate_phase (a κ χ T_F lam : ℝ) (V : EuclideanPlane → ℝ)
    (ψ : EuclideanPlane → EuclideanPlane → ℝ) (x₀ : WalkerPoint (EuclideanPlane → ℝ)) (n : ℕ) :
    ((walkerStep a κ χ T_F lam V ψ)^[n] x₀).phase = x₀.phase := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', walkerStep_phase, ih]

@[simp, grind =] lemma besselWalkerStep_iterate_phase (a κ χ T_F lam h₀ k_F : ℝ)
    (V : EuclideanPlane → ℝ) (x₀ : WalkerPoint (EuclideanPlane → ℝ)) (n : ℕ) :
    ((besselWalkerStep a κ χ T_F lam h₀ k_F V)^[n] x₀).phase = x₀.phase := by
  rw [funext (besselWalkerStep_def a κ χ T_F lam h₀ k_F V)]; exact walkerStep_iterate_phase ..

/-- The wave-memory component of $F^n(x_0)$ agrees with `waveFieldSeq` along the orbit positions
$k \mapsto (F^k(x_0)).\mathrm{pos}$ and locked bounce phase $x_0.\mathrm{phase}$. -/
theorem walkerStep_iterate_field_eq_waveFieldSeq (a κ χ T_F lam : ℝ) (V : EuclideanPlane → ℝ)
    (ψ : EuclideanPlane → EuclideanPlane → ℝ) (x₀ : WalkerPoint (EuclideanPlane → ℝ)) (n : ℕ) :
    ((walkerStep a κ χ T_F lam V ψ)^[n] x₀).field =
      waveFieldSeq lam ψ (fun k ↦ ((walkerStep a κ χ T_F lam V ψ)^[k] x₀).pos)
        (fun _ ↦ x₀.phase) x₀.field n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', walkerStep_field, walkerStep_iterate_phase, ih,
      waveFieldSeq_succ]

/-- Specialization of `walkerStep_iterate_field_eq_waveFieldSeq` to `besselWalkerStep`. -/
theorem besselWalkerStep_iterate_field_eq_waveFieldSeq (a κ χ T_F lam h₀ k_F : ℝ)
    (V : EuclideanPlane → ℝ) (x₀ : WalkerPoint (EuclideanPlane → ℝ)) (n : ℕ) :
    ((besselWalkerStep a κ χ T_F lam h₀ k_F V)^[n] x₀).field =
      waveFieldSeq lam (besselSource h₀ k_F)
        (fun k ↦ ((besselWalkerStep a κ χ T_F lam h₀ k_F V)^[k] x₀).pos)
        (fun _ ↦ x₀.phase) x₀.field n := by
  rw [funext (besselWalkerStep_def a κ χ T_F lam h₀ k_F V)]
  exact walkerStep_iterate_field_eq_waveFieldSeq a κ χ T_F lam V (besselSource h₀ k_F) x₀ n

/-- Exponential truncation bound $\lVert H_n - H_n^{(L)} \rVert_{\mathcal{H}} \le
\Psi_0 \lambda^L / (1 - \lambda)$ for impacts uniformly bounded in norm by $\Psi_0 \ge 0$. -/
theorem norm_waveFieldSeq_sub_truncatedWaveField_le
    {𝓗 : Type*} [NormedAddCommGroup 𝓗] [NormedSpace ℝ 𝓗]
    {lam Ψ₀ : ℝ} (hlam_nn : 0 ≤ lam) (hlam_lt : lam < 1) (hΨ₀ : 0 ≤ Ψ₀)
    (ψ : EuclideanPlane → 𝓗) (r : ℕ → EuclideanPlane) (σ : ℕ → ℤˣ)
    {n L : ℕ} (hLn : L ≤ n) (hΨ : ∀ j < n, ‖ψ (r j)‖ ≤ Ψ₀) :
    ‖waveFieldSeq lam ψ r σ 0 n - truncatedWaveField lam ψ r σ n L‖ ≤
      Ψ₀ * lam ^ L / (1 - lam) := by
  have hunion : Finset.Icc 1 n = Finset.Icc 1 L ∪ Finset.Icc (L + 1) n := by
    ext q; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 L) (Finset.Icc (L + 1) n) :=
    Finset.disjoint_left.mpr fun q h₁ h₂ ↦ by rw [Finset.mem_Icc] at h₁ h₂; omega
  rw [waveFieldSeq_zero_eq_lag_sum, truncatedWaveField_def, hunion, Finset.sum_union hdisj,
    add_sub_cancel_left]
  calc ‖∑ q ∈ Finset.Icc (L + 1) n, (lam ^ (q - 1) * bounceSign (σ (n - q))) • ψ (r (n - q))‖
      ≤ ∑ q ∈ Finset.Icc (L + 1) n, lam ^ (q - 1) * Ψ₀ :=
        (norm_sum_le _ _).trans <| Finset.sum_le_sum fun q hq ↦ by
          rw [Finset.mem_Icc] at hq
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_bounceSign, mul_one,
            abs_of_nonneg (pow_nonneg hlam_nn _)]
          exact mul_le_mul_of_nonneg_left (hΨ (n - q) (by omega)) (pow_nonneg hlam_nn _)
    _ = Ψ₀ * lam ^ L * ∑ k ∈ Finset.range (n - L), lam ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun q _ ↦ q - (L + 1))
          (fun q hq ↦ by rw [Finset.mem_Icc] at hq; exact Finset.mem_range.mpr (by omega))
          (fun q₁ hq₁ q₂ hq₂ _ ↦ by rw [Finset.mem_Icc] at hq₁ hq₂; omega)
          (fun k hk ↦ by rw [Finset.mem_range] at hk; exact ⟨L + 1 + k,
            Finset.mem_Icc.mpr (by omega), by omega⟩)
          fun q hq ↦ by
            rw [Finset.mem_Icc] at hq
            rw [show q - 1 = L + (q - (L + 1)) by omega, pow_add]; ring
    _ ≤ Ψ₀ * lam ^ L / (1 - lam) := by
        have hone : 0 < 1 - lam := sub_pos.mpr hlam_lt
        have hgeom : ∑ k ∈ Finset.range (n - L), lam ^ k ≤ 1 / (1 - lam) := by
          rw [geom_sum_eq hlam_lt.ne, show (lam ^ (n - L) - 1) / (lam - 1) =
            (1 - lam ^ (n - L)) / (1 - lam) by
              have hne : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam_lt.ne
              field_simp [hne, hone.ne']; ring]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hlam_nn (n - L)]) hone.le
        exact (mul_le_mul_of_nonneg_left hgeom
          (mul_nonneg hΨ₀ (pow_nonneg hlam_nn L))).trans_eq (mul_one_div _ _)

/-- Pointwise uniform truncation bound $|H_n(\rho) - H_n^{(L)}(\rho)| \le |h_0| \lambda^L /
(1 - \lambda)$ for the Bessel wave-memory field. -/
theorem abs_waveFieldSeq_besselSource_sub_truncatedWaveField_le
    {lam : ℝ} (hlam_nn : 0 ≤ lam) (hlam_lt : lam < 1) (h₀ k_F : ℝ)
    (r : ℕ → EuclideanPlane) (σ : ℕ → ℤˣ) {n L : ℕ} (hLn : L ≤ n) (ρ : EuclideanPlane) :
    |waveFieldSeq lam (besselSource h₀ k_F) r σ 0 n ρ -
        truncatedWaveField lam (besselSource h₀ k_F) r σ n L ρ| ≤
      |h₀| * lam ^ L / (1 - lam) := by
  rw [show waveFieldSeq lam (besselSource h₀ k_F) r σ 0 n ρ =
      waveFieldSeq lam (fun r' ↦ besselSource h₀ k_F r' ρ) r σ 0 n by
        simp only [waveFieldSeq_zero_eq_lag_sum, Finset.sum_apply, Pi.smul_apply],
    show truncatedWaveField lam (besselSource h₀ k_F) r σ n L ρ =
      truncatedWaveField lam (fun r' ↦ besselSource h₀ k_F r' ρ) r σ n L by
        simp [truncatedWaveField_def], ← Real.norm_eq_abs]
  exact norm_waveFieldSeq_sub_truncatedWaveField_le hlam_nn hlam_lt (abs_nonneg h₀)
    (fun r' ↦ besselSource h₀ k_F r' ρ) r σ hLn
    fun j _ ↦ by simpa [Real.norm_eq_abs] using abs_besselSource_le h₀ k_F (r j) ρ

/-- Exact Markov-horizon characterization: for $M_e > 0$, $\Psi_0 > 0$, and $\varepsilon_H > 0$,
$\Psi_0 \lambda^L / (1 - \lambda) \le \varepsilon_H \iff
M_e \log(\Psi_0 / (\varepsilon_H (1 - \lambda))) \le L$ where $\lambda = \exp(-1 / M_e)$. -/
theorem residualBound_le_iff_horizon_le
    {M_e Ψ₀ ε_H : ℝ} (hM : 0 < M_e) (hΨ : 0 < Ψ₀) (hε : 0 < ε_H) (L : ℕ) :
    Ψ₀ * (memoryDecay M_e) ^ L / (1 - memoryDecay M_e) ≤ ε_H ↔
      M_e * Real.log (Ψ₀ / (ε_H * (1 - memoryDecay M_e))) ≤ (L : ℝ) := by
  have hone_sub : 0 < 1 - memoryDecay M_e := sub_pos.mpr (memoryDecay_lt_one hM)
  have hdenom : 0 < ε_H * (1 - memoryDecay M_e) := mul_pos hε hone_sub
  rw [div_le_iff₀ hone_sub, memoryDecay_pow, show -(L : ℝ) / M_e = -((L : ℝ) / M_e) by ring,
    Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), ← div_le_iff₀' hdenom,
    ← Real.log_le_iff_le_exp (div_pos hΨ hdenom), le_div_iff₀ hM, mul_comm]

section TrajectoryMetrics

variable {L : ℕ}

/-- Root-mean-square spatial distance between $L$-step trajectory segments. -/
def trajectoryRmsDist (seg₁ seg₂ : Fin L → EuclideanPlane) : ℝ :=
  Real.sqrt ((1 / (L : ℝ)) * ∑ i : Fin L, ‖seg₁ i - seg₂ i‖ ^ 2)
lemma trajectoryRmsDist_def (seg₁ seg₂ : Fin L → EuclideanPlane) : trajectoryRmsDist seg₁ seg₂ =
    Real.sqrt ((1 / (L : ℝ)) * ∑ i : Fin L, ‖seg₁ i - seg₂ i‖ ^ 2) := rfl
@[simp] lemma trajectoryRmsDist_nonneg (seg₁ seg₂ : Fin L → EuclideanPlane) :
    0 ≤ trajectoryRmsDist seg₁ seg₂ := Real.sqrt_nonneg _
@[simp, grind =] lemma trajectoryRmsDist_self (seg : Fin L → EuclideanPlane) :
    trajectoryRmsDist seg seg = 0 := by simp [trajectoryRmsDist_def]

/-- Symmetry $d_L(\mathcal{T}_1, \mathcal{T}_2) = d_L(\mathcal{T}_2, \mathcal{T}_1)$. -/
theorem trajectoryRmsDist_comm (seg₁ seg₂ : Fin L → EuclideanPlane) :
    trajectoryRmsDist seg₁ seg₂ = trajectoryRmsDist seg₂ seg₁ := by
  rw [trajectoryRmsDist_def, trajectoryRmsDist_def]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_rev]

/-- Definiteness of `trajectoryRmsDist` for $L > 0$. -/
theorem trajectoryRmsDist_eq_zero_iff (hL : 0 < L) (seg₁ seg₂ : Fin L → EuclideanPlane) :
    trajectoryRmsDist seg₁ seg₂ = 0 ↔ seg₁ = seg₂ := by
  have hL_ne : (1 : ℝ) / (L : ℝ) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hL.ne')
  have hprod_nn : 0 ≤ (1 / (L : ℝ)) * ∑ i : Fin L, ‖seg₁ i - seg₂ i‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [trajectoryRmsDist_def, Real.sqrt_eq_zero hprod_nn, mul_eq_zero, or_iff_right hL_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), funext_iff]
  simp [sub_eq_zero]

/-- Recoverability of an $L$-step trajectory segment $\mathcal{T}$ from wave field $H$ at spatial
RMS resolution $\varepsilon_r$ via decoder $D_L$. -/
def HasTrajectoryMemory {𝓗 : Type*} (D_L : 𝓗 → Fin L → EuclideanPlane) (H : 𝓗)
    (seg : Fin L → EuclideanPlane) (ε_r : ℝ) : Prop :=
  trajectoryRmsDist (D_L H) seg < ε_r
@[simp, grind =] lemma hasTrajectoryMemory_iff {𝓗 : Type*} (D_L : 𝓗 → Fin L → EuclideanPlane)
    (H : 𝓗) (seg : Fin L → EuclideanPlane) (ε_r : ℝ) :
    HasTrajectoryMemory D_L H seg ε_r ↔ trajectoryRmsDist (D_L H) seg < ε_r := Iff.rfl

/-- Any exact left-inverse decoder on a written wave field achieves $L$-step trajectory memory at
every positive spatial resolution $\varepsilon_r > 0$. -/
theorem hasTrajectoryMemory_of_decode_eq {𝓗 : Type*} [AddCommGroup 𝓗] [Module ℝ 𝓗]
    {D_L : 𝓗 → Fin L → EuclideanPlane} {lam : ℝ} {ψ : EuclideanPlane → 𝓗}
    {σ_seg : Fin L → ℤˣ} {seg : Fin L → EuclideanPlane} {ε_r : ℝ}
    (hdec : D_L (waveWritingMap lam ψ σ_seg seg) = seg) (hε : 0 < ε_r) :
    HasTrajectoryMemory D_L (waveWritingMap lam ψ σ_seg seg) seg ε_r := by
  rw [hasTrajectoryMemory_iff, hdec, trajectoryRmsDist_self]; exact hε

end TrajectoryMetrics

private lemma differentiableAt_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanPlane → ℝ) (x : EuclideanPlane)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (∑ i ∈ s, f i) x ∧ ∇ (∑ i ∈ s, f i) x = ∑ i ∈ s, ∇ (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨differentiableAt_const 0, by simp [← readSlope_def]⟩
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨hfa.add hfs.1, by rw [TauCeti.gradient_add hfa hfs.1, hfs.2]⟩

/-- Local wave-slope history expansion $\nabla H_n(\mathbf{x}) = \sum_{q=1}^n \lambda^{q-1}
\sigma_{n-q} \nabla \psi_{\mathbf{r}_{n-q}}(\mathbf{x})$ under pointwise differentiability. -/
theorem readSlope_waveFieldSeq_zero (lam : ℝ) (ψ : EuclideanPlane → EuclideanPlane → ℝ)
    (r : ℕ → EuclideanPlane) (σ : ℕ → ℤˣ) (n : ℕ) (x : EuclideanPlane)
    (hdiff : ∀ j < n, DifferentiableAt ℝ (ψ (r j)) x) :
    readSlope (waveFieldSeq lam ψ r σ 0 n) x =
      ∑ q ∈ Finset.Icc 1 n,
        (lam ^ (q - 1) * bounceSign (σ (n - q))) • readSlope (ψ (r (n - q))) x := by
  rw [waveFieldSeq_zero_eq_lag_sum, readSlope_def, (differentiableAt_finset_sum (Finset.Icc 1 n)
    (fun q ↦ (lam ^ (q - 1) * bounceSign (σ (n - q))) • ψ (r (n - q))) x fun q hq ↦ by
      rw [Finset.mem_Icc] at hq; exact (hdiff (n - q) (by omega)).const_smul _).2]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [TauCeti.gradient_const_smul, RCLike.conj_to_real, ← readSlope_def]

/-- Unconditional local wave-slope history expansion for the smooth Bessel source kernel. -/
theorem readSlope_waveFieldSeq_besselSource (lam h₀ k_F : ℝ) (r : ℕ → EuclideanPlane)
    (σ : ℕ → ℤˣ) (n : ℕ) (x : EuclideanPlane) :
    readSlope (waveFieldSeq lam (besselSource h₀ k_F) r σ 0 n) x =
      ∑ q ∈ Finset.Icc 1 n,
        (lam ^ (q - 1) * bounceSign (σ (n - q))) •
          readSlope (besselSource h₀ k_F (r (n - q))) x :=
  readSlope_waveFieldSeq_zero lam (besselSource h₀ k_F) r σ n x
    fun j _ ↦ differentiable_besselSource h₀ k_F (r j) x

/-! ### Wave Interference, $\pi$-Shift Decomposition, Destructive Erasure, and Reversal -/

/-- Pairwise inner-product interference expansion $\lVert H_n \rVert^2 = \sum_{q, q' = 1}^n
\lambda^{q-1} \lambda^{q'-1} \sigma_{n-q} \sigma_{n-q'}
\langle \psi_{\mathbf{r}_{n-q}}, \psi_{\mathbf{r}_{n-q'}} \rangle$. -/
theorem norm_sq_waveFieldSeq_zero_eq_double_sum
    {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    (lam : ℝ) (ψ : EuclideanPlane → 𝓗) (r : ℕ → EuclideanPlane) (σ : ℕ → ℤˣ) (n : ℕ) :
    ‖waveFieldSeq lam ψ r σ 0 n‖ ^ 2 =
      ∑ q ∈ Finset.Icc 1 n, ∑ q' ∈ Finset.Icc 1 n,
        lam ^ (q - 1) * lam ^ (q' - 1) * bounceSign (σ (n - q)) * bounceSign (σ (n - q')) *
          @inner ℝ 𝓗 _ (ψ (r (n - q))) (ψ (r (n - q'))) := by
  rw [waveFieldSeq_zero_eq_lag_sum, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [inner_sum]; refine Finset.sum_congr rfl fun q' _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right]; ring

/-- Imposing $P_\pi$ instantaneously reverses the wave-induced horizontal force. -/
@[grind =] theorem waveForce_phaseShift (C_coup : ℝ) (x : WalkerPoint (EuclideanPlane → ℝ)) :
    waveForce C_coup (phaseShift x).phase (phaseShift x).field (phaseShift x).pos =
      -waveForce C_coup x.phase x.field x.pos := by simp

/-- Pre-shift memory component $H_{\mathrm{old}}^{(m)} = \lambda^m H_{n_\pi}$ after $m$ bounces. -/
def postShiftOldField {𝓗 : Type*} [SMul ℝ 𝓗] (lam : ℝ) (H_shift : 𝓗) (m : ℕ) : 𝓗 :=
  (lam ^ m) • H_shift
lemma postShiftOldField_def {𝓗 : Type*} [SMul ℝ 𝓗] (lam : ℝ) (H_shift : 𝓗) (m : ℕ) :
    postShiftOldField lam H_shift m = (lam ^ m) • H_shift := rfl
@[simp, grind =] lemma postShiftOldField_zero {𝓗 : Type*} [MulAction ℝ 𝓗] (lam : ℝ) (H_shift : 𝓗) :
    postShiftOldField lam H_shift 0 = H_shift := by simp [postShiftOldField_def]

section PostShiftModule

variable {𝓗 : Type*} [AddCommGroup 𝓗] [Module ℝ 𝓗]

/-- Newly written phase-opposed wave component $H_{\mathrm{new}}^{(m)} = -\sigma_+
\sum_{\ell = 0}^{m - 1} \lambda^{m - 1 - \ell} \psi_{\mathbf{r}_{n_\pi + \ell}}$. -/
def postShiftNewField (lam : ℝ) (ψ : EuclideanPlane → 𝓗) (r : ℕ → EuclideanPlane) (σ_plus : ℤˣ)
    (n_π m : ℕ) : 𝓗 :=
  -bounceSign σ_plus • ∑ ℓ ∈ Finset.range m, lam ^ (m - 1 - ℓ) • ψ (r (n_π + ℓ))
lemma postShiftNewField_def (lam : ℝ) (ψ : EuclideanPlane → 𝓗) (r : ℕ → EuclideanPlane)
    (σ_plus : ℤˣ) (n_π m : ℕ) : postShiftNewField lam ψ r σ_plus n_π m =
      -bounceSign σ_plus • ∑ ℓ ∈ Finset.range m, lam ^ (m - 1 - ℓ) • ψ (r (n_π + ℓ)) := rfl
@[simp, grind =] lemma postShiftNewField_zero (lam : ℝ) (ψ : EuclideanPlane → 𝓗)
    (r : ℕ → EuclideanPlane) (σ_plus : ℤˣ) (n_π : ℕ) :
    postShiftNewField lam ψ r σ_plus n_π 0 = 0 := by simp [postShiftNewField_def]

/-- Exact post-shift decomposition $H_{n_\pi + m} = H_{\mathrm{old}}^{(m)} +
H_{\mathrm{new}}^{(m)}$ when all post-shift bounces $n_\pi + \ell$ ($0 \le \ell < m$) occur at
flipped phase $-\sigma_+$. -/
theorem waveFieldSeq_add_eq_old_add_new (lam : ℝ) (ψ : EuclideanPlane → 𝓗)
    (r : ℕ → EuclideanPlane) (σ : ℕ → ℤˣ) (H₀ : 𝓗) (σ_plus : ℤˣ) (n_π m : ℕ)
    (hσ : ∀ ℓ < m, σ (n_π + ℓ) = -σ_plus) :
    waveFieldSeq lam ψ r σ H₀ (n_π + m) =
      postShiftOldField lam (waveFieldSeq lam ψ r σ H₀ n_π) m +
        postShiftNewField lam ψ r σ_plus n_π m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, waveFieldSeq_succ, ih (fun ℓ hℓ ↦ hσ ℓ (Nat.lt_succ_of_lt hℓ)),
      hσ m (Nat.lt_succ_self m), writeWave_def, bounceSign_neg, smul_add, postShiftOldField_def,
      postShiftOldField_def, smul_smul, ← pow_succ', add_assoc]
    congr 1
    rw [postShiftNewField_def, postShiftNewField_def, Finset.sum_range_succ, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero, one_smul, smul_comm lam (-bounceSign σ_plus), Finset.smul_sum,
      ← smul_add]
    congr 2; refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [smul_smul]; congr 1
    rw [show m - ℓ = (m - 1 - ℓ) + 1 by rw [Finset.mem_range] at hℓ; omega, pow_succ']

end PostShiftModule

/-- Hilbert-space characterization of destructive wave erasure:
$\lVert H_{\mathrm{old}} + H_{\mathrm{new}} \rVert^2 < \lVert H_{\mathrm{old}} \rVert^2 \iff
2 \langle H_{\mathrm{old}}, H_{\mathrm{new}} \rangle + \lVert H_{\mathrm{new}} \rVert^2 < 0$. -/
theorem norm_add_sq_lt_norm_sq_iff
    {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] (h_old h_new : 𝓗) :
    ‖h_old + h_new‖ ^ 2 < ‖h_old‖ ^ 2 ↔
      2 * @inner ℝ 𝓗 _ h_old h_new + ‖h_new‖ ^ 2 < 0 := by
  rw [norm_add_sq_real]; constructor <;> intro h <;> linarith

/-- For $H_{\mathrm{old}} \neq 0$, $\eta_{\mathrm{erase}} > 0 \iff
\lVert H_{\mathrm{old}} + H_{\mathrm{new}} \rVert^2 < \lVert H_{\mathrm{old}} \rVert^2$. -/
theorem erasureEfficiency_pos_iff
    {𝓗 : Type*} [NormedAddCommGroup 𝓗] {h_old : 𝓗} (hh : h_old ≠ 0) (h_new : 𝓗) :
    0 < erasureEfficiency h_old h_new ↔ ‖h_old + h_new‖ ^ 2 < ‖h_old‖ ^ 2 := by
  rw [erasureEfficiency_def, sub_pos, div_lt_one (pow_pos (norm_pos_iff.mpr hh) 2)]

/-- Upper bound $\eta_{\mathrm{erase}} \le 1$ on erasure efficiency. -/
theorem erasureEfficiency_le_one {𝓗 : Type*} [SeminormedAddCommGroup 𝓗] (h_old h_new : 𝓗) :
    erasureEfficiency h_old h_new ≤ 1 := by
  rw [erasureEfficiency_def]
  have hnn : 0 ≤ ‖h_old + h_new‖ ^ 2 / ‖h_old‖ ^ 2 := by positivity
  linarith

/-- For $H_{\mathrm{old}} \neq 0$, $\eta_{\mathrm{erase}} = 1 \iff
H_{\mathrm{old}} + H_{\mathrm{new}} = 0$. -/
theorem erasureEfficiency_eq_one_iff
    {𝓗 : Type*} [NormedAddCommGroup 𝓗] {h_old : 𝓗} (hh : h_old ≠ 0) (h_new : 𝓗) :
    erasureEfficiency h_old h_new = 1 ↔ h_old + h_new = 0 := by
  have hne : ‖h_old‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hh)
  rw [erasureEfficiency_def, sub_eq_self, div_eq_zero_iff, or_iff_left hne, sq_eq_zero_iff,
    norm_eq_zero]

/-- Quadratic homogeneity $E_W(c H) = c^2 E_W(H)$ of normalized $L^2(\Omega)$ wave energy. -/
theorem normalizedWaveEnergy_smul (Ω : Set EuclideanPlane) (h₀ k_F c : ℝ)
    (H : EuclideanPlane → ℝ) :
    normalizedWaveEnergy Ω h₀ k_F (c • H) = c ^ 2 * normalizedWaveEnergy Ω h₀ k_F H := by
  rw [normalizedWaveEnergy_def, normalizedWaveEnergy_def,
    show (fun ρ ↦ ((c • H) ρ) ^ 2) = fun ρ ↦ c ^ 2 * (H ρ) ^ 2 by
      ext ρ; simp only [Pi.smul_apply, smul_eq_mul]; ring,
    integral_const_mul, mul_div_assoc]

@[simp, grind =] lemma normalizedWaveEnergy_bounceSign_smul (Ω : Set EuclideanPlane) (h₀ k_F : ℝ)
    (σ : ℤˣ) (H : EuclideanPlane → ℝ) :
    normalizedWaveEnergy Ω h₀ k_F (bounceSign σ • H) = normalizedWaveEnergy Ω h₀ k_F H := by
  rw [normalizedWaveEnergy_smul, bounceSign_sq, one_mul]

/-- Unit normalized wave energy $E_W(\psi_{\mathbf{0}}) = 1$ on any finite-measure open bath domain
containing $\mathbf{0}$ when $h_0 \neq 0$. -/
theorem normalizedWaveEnergy_besselSource_zero {Ω : Set EuclideanPlane} {h₀ k_F : ℝ}
    (hh₀ : h₀ ≠ 0) (hΩ_open : IsOpen Ω) (h0 : (0 : EuclideanPlane) ∈ Ω)
    (hΩ_fin : volume Ω ≠ ⊤) : normalizedWaveEnergy Ω h₀ k_F (besselSource h₀ k_F 0) = 1 := by
  rw [normalizedWaveEnergy_def]
  exact div_self (integral_sq_besselSource_zero_pos hh₀ hΩ_open h0 hΩ_fin).ne'

/-- Post-shift wave energy normalized by pre-shift wave energy,
$\widetilde{E}_W = E_W(H) / E_W(H_{\mathrm{shift}})$. -/
def relativeWaveEnergy (Ω : Set EuclideanPlane) (h₀ k_F : ℝ)
    (H_shift H : EuclideanPlane → ℝ) : ℝ :=
  normalizedWaveEnergy Ω h₀ k_F H / normalizedWaveEnergy Ω h₀ k_F H_shift
lemma relativeWaveEnergy_def (Ω : Set EuclideanPlane) (h₀ k_F : ℝ)
    (H_shift H : EuclideanPlane → ℝ) : relativeWaveEnergy Ω h₀ k_F H_shift H =
      normalizedWaveEnergy Ω h₀ k_F H / normalizedWaveEnergy Ω h₀ k_F H_shift := rfl

/-- When pre-shift wave energy is positive, $\widetilde{E}_W < 1 \iff E_W(H) <
E_W(H_{\mathrm{shift}})$. -/
theorem relativeWaveEnergy_lt_one_iff {Ω : Set EuclideanPlane} {h₀ k_F : ℝ}
    {H_shift H : EuclideanPlane → ℝ} (hpos : 0 < normalizedWaveEnergy Ω h₀ k_F H_shift) :
    relativeWaveEnergy Ω h₀ k_F H_shift H < 1 ↔
      normalizedWaveEnergy Ω h₀ k_F H < normalizedWaveEnergy Ω h₀ k_F H_shift := by
  rw [relativeWaveEnergy_def, div_lt_one hpos]

/-- Concrete high-memory destructive Bessel erasure on $L^2(\Omega)$: for $\frac{1}{2} < \lambda <
1$ and $h_0 \neq 0$, a pre-shift impact $H_1 = \sigma_0 \psi_{\mathbf{0}}$ at $\mathbf{0}$ followed
by one phase-opposed impact at $\mathbf{0}$ strictly lowers $L^2(\Omega)$ energy below passive decay
and achieves $E_W = (1 - \lambda)^2$ with $\widetilde{E}_W < 1$. -/
theorem besselSource_high_memory_erasure {Ω : Set EuclideanPlane} {lam h₀ k_F : ℝ}
    (hlam_gt : 1 / 2 < lam) (hlam_lt : lam < 1) (hh₀ : h₀ ≠ 0) (hΩ_open : IsOpen Ω)
    (h0 : (0 : EuclideanPlane) ∈ Ω) (hΩ_fin : volume Ω ≠ ⊤) (σ₀ : ℤˣ) :
    (∫ ρ in Ω, ((lam • (bounceSign σ₀ • besselSource h₀ k_F 0) -
        bounceSign σ₀ • besselSource h₀ k_F 0) ρ) ^ 2 <
      ∫ ρ in Ω, ((lam • (bounceSign σ₀ • besselSource h₀ k_F 0)) ρ) ^ 2) ∧
      normalizedWaveEnergy Ω h₀ k_F
        (lam • (bounceSign σ₀ • besselSource h₀ k_F 0) -
          bounceSign σ₀ • besselSource h₀ k_F 0) = (1 - lam) ^ 2 ∧
      relativeWaveEnergy Ω h₀ k_F (bounceSign σ₀ • besselSource h₀ k_F 0)
        (lam • (bounceSign σ₀ • besselSource h₀ k_F 0) -
          bounceSign σ₀ • besselSource h₀ k_F 0) < 1 := by
  have hcomb : lam • (bounceSign σ₀ • besselSource h₀ k_F 0) -
      bounceSign σ₀ • besselSource h₀ k_F 0 =
      (lam - 1) • (bounceSign σ₀ • besselSource h₀ k_F 0) := by
    ext ρ; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hlhs : (fun ρ ↦ (((lam - 1) • (bounceSign σ₀ • besselSource h₀ k_F 0)) ρ) ^ 2) =
      fun ρ ↦ (1 - lam) ^ 2 * (besselSource h₀ k_F 0 ρ) ^ 2 := by
    ext ρ; simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination ((1 - lam) ^ 2 * besselSource h₀ k_F 0 ρ ^ 2) * bounceSign_sq σ₀
  have hrhs : (fun ρ ↦ ((lam • (bounceSign σ₀ • besselSource h₀ k_F 0)) ρ) ^ 2) =
      fun ρ ↦ lam ^ 2 * (besselSource h₀ k_F 0 ρ) ^ 2 := by
    ext ρ; simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination (lam ^ 2 * besselSource h₀ k_F 0 ρ ^ 2) * bounceSign_sq σ₀
  have hE₁ : normalizedWaveEnergy Ω h₀ k_F (bounceSign σ₀ • besselSource h₀ k_F 0) = 1 := by
    rw [normalizedWaveEnergy_bounceSign_smul]
    exact normalizedWaveEnergy_besselSource_zero hh₀ hΩ_open h0 hΩ_fin
  have hE₂ : normalizedWaveEnergy Ω h₀ k_F
      ((lam - 1) • (bounceSign σ₀ • besselSource h₀ k_F 0)) = (1 - lam) ^ 2 := by
    rw [normalizedWaveEnergy_smul, hE₁, mul_one]; ring
  rw [hcomb]
  refine ⟨?_, hE₂, by rw [relativeWaveEnergy_def, hE₂, hE₁, div_one]; nlinarith⟩
  rw [hlhs, hrhs, integral_const_mul, integral_const_mul]
  exact mul_lt_mul_of_pos_right (by nlinarith)
    (integral_sq_besselSource_zero_pos hh₀ hΩ_open h0 hΩ_fin)

/-- Spatial backtracking error $d_{\mathrm{rev}}(m) = \lVert \mathbf{r}_{n_\pi + m} -
\mathbf{r}_{n_\pi - m} \rVert$. -/
def backtrackingError (r : ℕ → EuclideanPlane) (n_π m : ℕ) : ℝ := ‖r (n_π + m) - r (n_π - m)‖
lemma backtrackingError_def (r : ℕ → EuclideanPlane) (n_π m : ℕ) :
    backtrackingError r n_π m = ‖r (n_π + m) - r (n_π - m)‖ := rfl
@[simp, grind =] lemma backtrackingError_zero (r : ℕ → EuclideanPlane) (n_π : ℕ) :
    backtrackingError r n_π 0 = 0 := by simp [backtrackingError_def]
@[simp] lemma backtrackingError_nonneg (r : ℕ → EuclideanPlane) (n_π m : ℕ) :
    0 ≤ backtrackingError r n_π m := norm_nonneg _

/-- Finite-time memory-mediated trajectory reversal over horizon $m_\ast \le n_\pi$ at spatial
tolerance $\varepsilon_{\mathrm{rev}}$ following a $\pi$-phase shift at step $n_\pi$. -/
def HasFiniteTimeReversal {𝓗 : Type*} (F : WalkerPoint 𝓗 → WalkerPoint 𝓗) (x₀ : WalkerPoint 𝓗)
    (n_π m_star : ℕ) (ε_rev : ℝ) : Prop :=
  m_star ≤ n_π ∧
    ∀ m ∈ Finset.Icc 1 m_star,
      ‖posProj (F^[m] (phaseShift (F^[n_π] x₀))) - posProj (F^[n_π - m] x₀)‖ < ε_rev
@[simp, grind =] lemma hasFiniteTimeReversal_iff {𝓗 : Type*} (F : WalkerPoint 𝓗 → WalkerPoint 𝓗)
    (x₀ : WalkerPoint 𝓗) (n_π m_star : ℕ) (ε_rev : ℝ) :
    HasFiniteTimeReversal F x₀ n_π m_star ε_rev ↔
      m_star ≤ n_π ∧
        ∀ m ∈ Finset.Icc 1 m_star,
          ‖posProj (F^[m] (phaseShift (F^[n_π] x₀))) - posProj (F^[n_π - m] x₀)‖ < ε_rev :=
  Iff.rfl

/-- Equivalence between `HasFiniteTimeReversal` and uniform `backtrackingError` bounds along the
composite pre- and post-shift position trajectory. -/
theorem hasFiniteTimeReversal_iff_backtrackingError {𝓗 : Type*}
    (F : WalkerPoint 𝓗 → WalkerPoint 𝓗) (x₀ : WalkerPoint 𝓗) (n_π m_star : ℕ) (ε_rev : ℝ) :
    HasFiniteTimeReversal F x₀ n_π m_star ε_rev ↔
      m_star ≤ n_π ∧
        ∀ m ∈ Finset.Icc 1 m_star,
          backtrackingError
            (fun k ↦ if k ≤ n_π then posProj (F^[k] x₀)
              else posProj (F^[k - n_π] (phaseShift (F^[n_π] x₀))))
            n_π m < ε_rev := by
  rw [hasFiniteTimeReversal_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [backtrackingError_def, ite_eq_right (by omega), ite_eq_left (Nat.sub_le n_π m),
    Nat.add_sub_cancel_left]

/-- Any trajectory remaining at a stationary impact position $\mathbf{r}_0$ before and after the
$\pi$-shift satisfies `HasFiniteTimeReversal` at every tolerance
$\varepsilon_{\mathrm{rev}} > 0$. -/
theorem hasFiniteTimeReversal_of_stationary_pos {𝓗 : Type*}
    {F : WalkerPoint 𝓗 → WalkerPoint 𝓗} {x₀ : WalkerPoint 𝓗}
    {n_π m_star : ℕ} {ε_rev : ℝ} {r₀ : EuclideanPlane}
    (hmn : m_star ≤ n_π) (hε : 0 < ε_rev)
    (hpre : ∀ k ≤ n_π, posProj (F^[k] x₀) = r₀)
    (hpost : ∀ m ∈ Finset.Icc 1 m_star, posProj (F^[m] (phaseShift (F^[n_π] x₀))) = r₀) :
    HasFiniteTimeReversal F x₀ n_π m_star ε_rev := by
  refine ⟨hmn, fun m hm ↦ ?_⟩
  rw [hpost m hm, hpre (n_π - m) (Nat.sub_le n_π m), sub_self, norm_zero]; exact hε

end Papers.arxiv_2607_23902
