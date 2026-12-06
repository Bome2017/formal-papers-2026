module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manan Mittal, Kanad Sarkar, Ryan M. Corey,
   John R. Buck, Andrew C. Singer, "Universal Short-Time Fourier Transform: Data-Adaptive
   Window-Length Selection for Time-Frequency Analysis", arXiv:2610.37795 (v1),
   https://arxiv.org/abs/2610.37795v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2610_37795.CandidateBank
public import Papers.arxiv_2610_37795.RegretBounds
public import Papers.arxiv_2610_37795.TrellisRecursion

/-!
# Effective Analysis Window, Posterior Mix-Loss Dominance, and Overlap-Add Synthesis

This module formalizes Sections V-B, V-C, and VI of `arXiv:2610.37795v1` under standard Lean
axioms, reusing `PaperLib.Probability.MarkovChain.ForwardFiltering` and
`PaperLib.InformationTheory.Entropy.Shannon` via `Papers.arxiv_2610_37795.TrellisRecursion`:

1. **Effective Analysis Window and Stationary Phase (Section V-B, Proposition 2)**: posterior
   composite spectrum `compositeSpectrum`, effective window `effectiveWindow`, linearity identity
   `compositeSpectrum_eq_candidateSpectrum_effectiveWindow`, and stationary-phase integral linearity
   `sum_mul_stationaryPhaseIntegral`.
2. **Posterior Mix-Loss Dominance (Section V-B, Theorem 4)**: `frameMixLoss`,
   `posteriorExpectedLoss`, and `discreteKL` bridged to `ProbabilityTheory.stepMixLoss`,
   `ProbabilityTheory.posteriorExpectedStepLoss`, and `InformationTheory.discreteKLDiv`, with KL
   identity `posteriorExpectedLoss_eq_frameMixLoss_sub_kl`, dominance
   `posteriorExpectedLoss_le_frameMixLoss`, telescoping
   `sum_frameMixLoss_trellisPriorSeq_eq_mixLoss`, realized loss bound
   `sum_realizedLoss_le_sum_frameMixLoss`, Markovian trellis regret bounds
   `sum_posteriorExpectedLoss_add_kl_le_cumulativeLoss_add` and
   `sum_posteriorExpectedLoss_add_kl_le_trellis`, and the counterexample
   `not_trellis_posterior_regret_le_theorem2_bound` refuting applying Theorem 2's
   $\mathcal{O}((k+1)\log M)$ bound directly to the Markovian trellis mix-loss.
3. **Companion Synthesis Stream and Exact Identity Reconstruction (Section V-C, Theorem 5)**:
   `extendFrameToTime`, causal envelope positivity `sampleEnvelope_pos_of_lt`,
   `prenormalizedSignal`, `companionSynthesisSpectrum`, `recoveredCompanionFrame_eq`, and
   overlap-add identity reconstruction `overlapAddSynthesis_effectiveWindow_eq`.
4. **Reconstruction Fidelity and Hyperbolic Chirp Benchmark (Section VI)**:
   `normalizedReconstructionError_overlapAddSynthesis_eq_zero`, `hyperbolicChirpFreq`, and
   non-vacuity witness `synthesis_nonvacuous`.

## Main declarations

* `Papers.arxiv_2610_37795.compositeSpectrum`, `Papers.arxiv_2610_37795.effectiveWindow`,
  `Papers.arxiv_2610_37795.compositeSpectrum_eq_candidateSpectrum_effectiveWindow`,
  `Papers.arxiv_2610_37795.stationaryPhaseFunc`,
  `Papers.arxiv_2610_37795.stationaryPhaseIntegral`,
  `Papers.arxiv_2610_37795.sum_mul_stationaryPhaseIntegral`.
* `Papers.arxiv_2610_37795.frameMixLoss`, `Papers.arxiv_2610_37795.posteriorExpectedLoss`,
  `Papers.arxiv_2610_37795.discreteKL`, `Papers.arxiv_2610_37795.discreteKL_nonneg`,
  `Papers.arxiv_2610_37795.posteriorExpectedLoss_eq_frameMixLoss_sub_kl`,
  `Papers.arxiv_2610_37795.posteriorExpectedLoss_le_frameMixLoss`,
  `Papers.arxiv_2610_37795.sum_posteriorExpectedLoss_add_kl_eq_sum_frameMixLoss`,
  `Papers.arxiv_2610_37795.sum_frameMixLoss_trellisPriorSeq_eq_mixLoss`,
  `Papers.arxiv_2610_37795.sum_realizedLoss_le_sum_frameMixLoss`,
  `Papers.arxiv_2610_37795.sum_realizedLoss_le_mixLoss`,
  `Papers.arxiv_2610_37795.sum_posteriorExpectedLoss_add_kl_le_cumulativeLoss_add`,
  `Papers.arxiv_2610_37795.sum_posteriorExpectedLoss_add_kl_le_trellis`,
  `Papers.arxiv_2610_37795.trellisTheorem4CounterexampleLoss`,
  `Papers.arxiv_2610_37795.not_trellis_posterior_regret_le_theorem2_bound`.
* `Papers.arxiv_2610_37795.extendFrameToTime`, `Papers.arxiv_2610_37795.sampleEnvelope`,
  `Papers.arxiv_2610_37795.sampleEnvelope_pos_of_lt`,
  `Papers.arxiv_2610_37795.prenormalizedSignal`,
  `Papers.arxiv_2610_37795.companionSynthesisSpectrum`,
  `Papers.arxiv_2610_37795.recoveredCompanionFrame`,
  `Papers.arxiv_2610_37795.overlapAddSynthesis`,
  `Papers.arxiv_2610_37795.overlapAddSynthesis_effectiveWindow_eq`.
* `Papers.arxiv_2610_37795.normalizedReconstructionError`,
  `Papers.arxiv_2610_37795.normalizedReconstructionError_overlapAddSynthesis_eq_zero`,
  `Papers.arxiv_2610_37795.hyperbolicChirpFreq`,
  `Papers.arxiv_2610_37795.strictAntiOn_hyperbolicChirpFreq`,
  `Papers.arxiv_2610_37795.synthesis_nonvacuous`.

## Source correspondence

* `paper.tex`, Section V-B (lines 456–535): Eqs. (42)–(44) and Proposition 2 (`paper.tex:472-480`),
  Eq. (46) (`paper.tex:498`, `stationaryPhaseIntegral`), and Theorem 4 (`paper.tex:510-525`,
  Eqs. (47)–(48)).
* `paper.tex`, Section V-C (lines 536–578): Eqs. (50)–(52) (`paper.tex:541-555`) and Theorem 5
  (`paper.tex:557-560`).
* `paper.tex`, Section VI (lines 580–620): $\mathcal{E}_{\mathrm{rec}}$ (`paper.tex:610`) and
  Eq. (56) (`paper.tex:615`).

## Formalization notes

* **Section V-B, Theorem 4 (`paper.tex:517-523`, Eq. (48))**: Because the forward trellis recursion
  propagates predictions under the Markovian transition kernel `trellisKernel` rather than Section
  IV-C's exchangeable Dirichlet-multinomial prior `dirichletSchedulePrior` (see
  `TrellisRecursion.lean`), the cumulative trellis mix-loss equals
  `mixLoss (markovSchedulePrior (trellisKernel s_max) π₀) β d` and satisfies the posterior regret
  bound with code length $\beta^{-1} \ln(1 / P_{\mathrm{trellis}}(\tau^*))$
  (`sum_posteriorExpectedLoss_add_kl_le_cumulativeLoss_add`,
  `sum_posteriorExpectedLoss_add_kl_le_trellis`). It does not satisfy Theorem 2's
  $\mathcal{O}((k+1)\log M)$ Dirichlet-multinomial regret bound directly, as proved by the
  counterexample `not_trellis_posterior_regret_le_theorem2_bound` ($s_{\max} = 1$, $M = 128$,
  $k = 0$, $\beta = 1$).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2610_37795

/-! ### Section V-B: Effective Analysis Window and Stationary Phase (Proposition 2) -/

/-- Posterior-weighted composite complex spectrum
$S_A[m,k] = \sum_{s=0}^{s_{\max}} \mu_m(s) X_{m,s}[k] \in \mathbb{C}^N$. -/
noncomputable def compositeSpectrum {s_max N : ℕ} (μ : Fin (s_max + 1) → ℝ)
    (X : Fin (s_max + 1) → Fin N → ℂ) (k : Fin N) : ℂ :=
  ∑ s : Fin (s_max + 1), (μ s : ℂ) * X s k
/-- Definitional formula for `compositeSpectrum`. -/
theorem compositeSpectrum_def {s_max N : ℕ} (μ : Fin (s_max + 1) → ℝ)
    (X : Fin (s_max + 1) → Fin N → ℂ) :
    compositeSpectrum μ X = fun k : Fin N ↦ ∑ s : Fin (s_max + 1), (μ s : ℂ) * X s k := by rfl
/-- Pointwise evaluation formula for `compositeSpectrum`. -/
@[simp, grind =] theorem compositeSpectrum_apply {s_max N : ℕ} (μ : Fin (s_max + 1) → ℝ)
    (X : Fin (s_max + 1) → Fin N → ℂ) (k : Fin N) :
    compositeSpectrum μ X k = ∑ s : Fin (s_max + 1), (μ s : ℂ) * X s k := by rfl

/-- Posterior-weighted effective analysis window
$\mathbf{g}_m = \sum_{s=0}^{s_{\max}} \mu_m(s) \mathbf{w}_{L_s} \in \mathbb{R}^N$. -/
noncomputable def effectiveWindow {s_max N : ℕ} (μ : Fin (s_max + 1) → ℝ)
    (w : Fin (s_max + 1) → Fin N → ℝ) (ν : Fin N) : ℝ :=
  ∑ s : Fin (s_max + 1), μ s * w s ν
/-- Definitional formula for `effectiveWindow`. -/
theorem effectiveWindow_def {s_max N : ℕ} (μ : Fin (s_max + 1) → ℝ)
    (w : Fin (s_max + 1) → Fin N → ℝ) :
    effectiveWindow μ w = fun ν : Fin N ↦ ∑ s : Fin (s_max + 1), μ s * w s ν := by rfl
/-- Pointwise evaluation formula for `effectiveWindow`. -/
@[simp, grind =] theorem effectiveWindow_apply {s_max N : ℕ} (μ : Fin (s_max + 1) → ℝ)
    (w : Fin (s_max + 1) → Fin N → ℝ) (ν : Fin N) :
    effectiveWindow μ w ν = ∑ s : Fin (s_max + 1), μ s * w s ν := by rfl

/-- The effective analysis window is componentwise nonnegative whenever $\mu$ and all candidate
windows $w_s$ are nonnegative. -/
theorem effectiveWindow_nonneg {s_max N : ℕ} {μ : Fin (s_max + 1) → ℝ} (hμ : ∀ s, 0 ≤ μ s)
    {w : Fin (s_max + 1) → Fin N → ℝ} (hw : ∀ s ν, 0 ≤ w s ν) (ν : Fin N) :
    0 ≤ effectiveWindow μ w ν :=
  Finset.sum_nonneg fun s _ ↦ mul_nonneg (hμ s) (hw s ν)

/-- When $\sum_s \mu(s) = 1$ and each candidate taper $w_s$ has unit $L^1$ sum, the effective
analysis window $\mathbf{g}_m$ also has unit $L^1$ sum across the $N$-sample buffer. -/
theorem sum_effectiveWindow_eq_one {s_max N : ℕ} {μ : Fin (s_max + 1) → ℝ}
    (hμ : ∑ s : Fin (s_max + 1), μ s = 1) {w : Fin (s_max + 1) → Fin N → ℝ}
    (hw : ∀ s, ∑ ν : Fin N, w s ν = 1) :
    ∑ ν : Fin N, effectiveWindow μ w ν = 1 := by
  simp only [effectiveWindow_apply]
  rw [Finset.sum_comm]
  have hinner : ∀ s : Fin (s_max + 1), ∑ ν : Fin N, μ s * w s ν = μ s := fun s ↦ by
    rw [← Finset.mul_sum, hw s, mul_one]
  simp_rw [hinner, hμ]

/-- Because every candidate taper $w_s$ is strictly positive over the newest hop
$N - H \le \nu < N$ and $\mu$ is a nonnegative distribution with $\sum_s \mu(s) = 1$, the effective
window $\mathbf{g}_m[\nu]$ is strictly positive for every sample $\nu$ in the newest hop. -/
theorem effectiveWindow_pos_newest_hop {s_max H N : ℕ}
    {μ : Fin (s_max + 1) → ℝ} (hμ_nonneg : ∀ s, 0 ≤ μ s) (hμ_sum : ∑ s : Fin (s_max + 1), μ s = 1)
    {w : Fin (s_max + 1) → Fin N → ℝ} (hw : ∀ s, IsCandidateTaper N (windowSupport H s.1) (w s))
    {ν : Fin N} (hν : N - H ≤ ν.1) :
    0 < effectiveWindow μ w ν := by
  have hex : ∃ s : Fin (s_max + 1), 0 < μ s := by
    by_contra hnot
    push Not at hnot
    have hzero : ∑ s : Fin (s_max + 1), μ s = 0 :=
      Finset.sum_eq_zero fun s _ ↦ le_antisymm (hnot s) (hμ_nonneg s)
    linarith
  rcases hex with ⟨s₀, hs₀⟩
  rw [effectiveWindow_apply]
  exact Finset.sum_pos' (fun s _ ↦ mul_nonneg (hμ_nonneg s) ((hw s).nonneg ν))
    ⟨s₀, Finset.mem_univ s₀, mul_pos hs₀ ((hw s₀).pos_newest_hop ν hν)⟩

/-- Effective-window identity (Proposition 2): the posterior-weighted composite spectrum
$\sum_{s=0}^{s_{\max}} \mu_m(s) \mathcal{F}_N(\mathbf{w}_{L_s} \odot \mathbf{x}_m)$ is
identical to a single unitary DFT evaluated with the effective analysis window $\mathbf{g}_m$. -/
theorem compositeSpectrum_eq_candidateSpectrum_effectiveWindow {s_max N : ℕ}
    (μ : Fin (s_max + 1) → ℝ) (w : Fin (s_max + 1) → Fin N → ℝ) (x : Fin N → ℝ) :
    compositeSpectrum μ (fun s ↦ candidateSpectrum (w s) x) =
      candidateSpectrum (effectiveWindow μ w) x := by
  ext k
  simp only [compositeSpectrum_apply, candidateSpectrum_apply]
  have h1 : ∀ s : Fin (s_max + 1),
      (μ s : ℂ) * unitaryDFT (realToComplexFrame (windowedFrame (w s) x)) k =
        unitaryDFT (realToComplexFrame (windowedFrame (fun ν ↦ μ s * w s ν) x)) k := by
    intro s
    have hsmul : realToComplexFrame (windowedFrame (fun ν ↦ μ s * w s ν) x) =
        (μ s : ℂ) • realToComplexFrame (windowedFrame (w s) x) := by
      ext ν
      simp [mul_assoc]
    rw [hsmul, unitaryDFT_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [h1]
  rw [← congr_fun (unitaryDFT_sum Finset.univ
    (fun s : Fin (s_max + 1) ↦ realToComplexFrame (windowedFrame (fun ν ↦ μ s * w s ν) x))) k,
    ← realToComplexFrame_sum, ← windowedFrame_sum_left, ← effectiveWindow_def]

/-- Pointwise evaluation form of the effective-window identity at frequency bin $k$. -/
theorem compositeSpectrum_apply_eq_unitaryDFT_effectiveWindow {s_max N : ℕ}
    (μ : Fin (s_max + 1) → ℝ) (w : Fin (s_max + 1) → Fin N → ℝ) (x : Fin N → ℝ) (k : Fin N) :
    compositeSpectrum μ (fun s ↦ candidateSpectrum (w s) x) k =
      unitaryDFT (realToComplexFrame (windowedFrame (effectiveWindow μ w) x)) k := by
  rw [compositeSpectrum_eq_candidateSpectrum_effectiveWindow, candidateSpectrum_apply]

/-- Continuous stationary-phase argument $\Psi_m(u; \omega) = \Phi(n_m - N + u) - \omega u$ for an
oscillatory signal component $A(t) e^{i \Phi(t)}$ analyzed at frame boundary $n_m$ with buffer
length $N$ and angular frequency $\omega$. -/
def stationaryPhaseFunc (Φ : ℝ → ℝ) (nm N : ℕ) (ω u : ℝ) : ℝ :=
  Φ ((nm : ℝ) - (N : ℝ) + u) - ω * u
/-- Definitional formula for `stationaryPhaseFunc`. -/
theorem stationaryPhaseFunc_def (Φ : ℝ → ℝ) (nm N : ℕ) (ω : ℝ) :
    stationaryPhaseFunc Φ nm N ω = fun u : ℝ ↦ Φ ((nm : ℝ) - (N : ℝ) + u) - ω * u := by rfl
/-- Pointwise evaluation formula for `stationaryPhaseFunc`. -/
@[simp, grind =] theorem stationaryPhaseFunc_apply (Φ : ℝ → ℝ) (nm N : ℕ) (ω u : ℝ) :
    stationaryPhaseFunc Φ nm N ω u = Φ ((nm : ℝ) - (N : ℝ) + u) - ω * u := by rfl

/-- Continuous-time oscillatory integral counterpart
$X_{m,s}(\omega) = \int_{\mathbb{R}} A(n_m - N + u) w(u) e^{i \Psi_m(u; \omega)} \, du$ of the
candidate STFT transform. -/
noncomputable def stationaryPhaseIntegral (A Φ w : ℝ → ℝ) (nm N : ℕ) (ω : ℝ) : ℂ :=
  ∫ u : ℝ, ((A ((nm : ℝ) - (N : ℝ) + u) * w u : ℝ) : ℂ) *
    Complex.exp (Complex.I * (stationaryPhaseFunc Φ nm N ω u : ℂ))
/-- Definitional formula for `stationaryPhaseIntegral`. -/
theorem stationaryPhaseIntegral_def (A Φ w : ℝ → ℝ) (nm N : ℕ) :
    stationaryPhaseIntegral A Φ w nm N = fun ω : ℝ ↦
      ∫ u : ℝ, ((A ((nm : ℝ) - (N : ℝ) + u) * w u : ℝ) : ℂ) *
        Complex.exp (Complex.I * (stationaryPhaseFunc Φ nm N ω u : ℂ)) := by rfl
/-- Pointwise evaluation formula for `stationaryPhaseIntegral`. -/
@[simp, grind =] theorem stationaryPhaseIntegral_apply (A Φ w : ℝ → ℝ) (nm N : ℕ) (ω : ℝ) :
    stationaryPhaseIntegral A Φ w nm N ω =
      ∫ u : ℝ, ((A ((nm : ℝ) - (N : ℝ) + u) * w u : ℝ) : ℂ) *
        Complex.exp (Complex.I * (stationaryPhaseFunc Φ nm N ω u : ℂ)) := by rfl

/-- Linearity of the continuous stationary-phase oscillatory integral across the
posterior-weighted mixture of candidate windows $w_s$. -/
theorem sum_mul_stationaryPhaseIntegral {s_max : ℕ} (μ : Fin (s_max + 1) → ℝ)
    (A Φ : ℝ → ℝ) (w : Fin (s_max + 1) → ℝ → ℝ) (nm N : ℕ) (ω : ℝ)
    (hint : ∀ s : Fin (s_max + 1), MeasureTheory.Integrable (fun u : ℝ ↦
      ((A ((nm : ℝ) - (N : ℝ) + u) * w s u : ℝ) : ℂ) *
        Complex.exp (Complex.I * (stationaryPhaseFunc Φ nm N ω u : ℂ)))) :
    ∑ s : Fin (s_max + 1), (μ s : ℂ) * stationaryPhaseIntegral A Φ (w s) nm N ω =
      stationaryPhaseIntegral A Φ (fun u ↦ ∑ s : Fin (s_max + 1), μ s * w s u) nm N ω := by
  simp only [stationaryPhaseIntegral_apply]
  have hsmul : ∀ s : Fin (s_max + 1), (μ s : ℂ) * (∫ u : ℝ,
        ((A ((nm : ℝ) - (N : ℝ) + u) * w s u : ℝ) : ℂ) *
          Complex.exp (Complex.I * (stationaryPhaseFunc Φ nm N ω u : ℂ))) =
      ∫ u : ℝ, (μ s : ℂ) * (((A ((nm : ℝ) - (N : ℝ) + u) * w s u : ℝ) : ℂ) *
        Complex.exp (Complex.I * (stationaryPhaseFunc Φ nm N ω u : ℂ))) :=
    fun s ↦ (MeasureTheory.integral_const_mul (μ s : ℂ) _).symm
  simp_rw [hsmul]
  rw [← MeasureTheory.integral_finsetSum Finset.univ (fun s _ ↦ (hint s).const_mul (μ s : ℂ))]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm]

/-! ### Section V-B: Posterior Mix-Loss Dominance (Theorem 4) -/

/-- Predictive frame mix-loss
$d_m^{\mathrm{mix}} = -\beta^{-1} \ln \widetilde{P}_u(\mathbf{x}_m \mid
\widetilde{\mathbf{x}}^{m-1})$ at frame $m$, bridged to `ProbabilityTheory.stepMixLoss`. -/
noncomputable abbrev frameMixLoss {s_max : ℕ} (π : Fin (s_max + 1) → ℝ) (β : ℝ)
    (dm : Fin (s_max + 1) → ℝ) : ℝ :=
  ProbabilityTheory.stepMixLoss π β dm
/-- Definitional formula for `frameMixLoss`. -/
theorem frameMixLoss_def {s_max : ℕ} (π : Fin (s_max + 1) → ℝ) (β : ℝ)
    (dm : Fin (s_max + 1) → ℝ) :
    frameMixLoss π β dm = -β⁻¹ * Real.log (marginalFrameEvidence π β dm) := by rfl
/-- Pointwise evaluation formula for `frameMixLoss`. -/
@[simp, grind =] theorem frameMixLoss_apply {s_max : ℕ} (π : Fin (s_max + 1) → ℝ) (β : ℝ)
    (dm : Fin (s_max + 1) → ℝ) :
    frameMixLoss π β dm = -β⁻¹ * Real.log (marginalFrameEvidence π β dm) := by rfl

/-- Posterior-expected frame loss $\bar{d}_m^{\mathrm{post}} = \sum_{s=0}^{s_{\max}} \mu_m(s)
d_{m,s}$ at frame $m$, bridged to `ProbabilityTheory.posteriorExpectedStepLoss`. -/
noncomputable abbrev posteriorExpectedLoss {s_max : ℕ} (π : Fin (s_max + 1) → ℝ) (β : ℝ)
    (dm : Fin (s_max + 1) → ℝ) : ℝ :=
  ProbabilityTheory.posteriorExpectedStepLoss π β dm
/-- Definitional formula for `posteriorExpectedLoss`. -/
theorem posteriorExpectedLoss_def {s_max : ℕ} (π : Fin (s_max + 1) → ℝ) (β : ℝ)
    (dm : Fin (s_max + 1) → ℝ) :
    posteriorExpectedLoss π β dm =
      ∑ s : Fin (s_max + 1), filteredPosterior π β dm s * dm s := by rfl
/-- Pointwise evaluation formula for `posteriorExpectedLoss`. -/
@[simp, grind =] theorem posteriorExpectedLoss_apply {s_max : ℕ} (π : Fin (s_max + 1) → ℝ) (β : ℝ)
    (dm : Fin (s_max + 1) → ℝ) :
    posteriorExpectedLoss π β dm =
      ∑ s : Fin (s_max + 1), filteredPosterior π β dm s * dm s := by rfl

/-- Discrete Kullback--Leibler divergence
$D_{\mathrm{KL}}(\mu \,\|\, \pi) = \sum_{s=0}^{s_{\max}} \mu(s) \ln \frac{\mu(s)}{\pi(s)}$
between distributions on $\{0, \dots, s_{\max}\}$, bridged to `InformationTheory.discreteKLDiv`. -/
noncomputable abbrev discreteKL {s_max : ℕ} (μ π : Fin (s_max + 1) → ℝ) : ℝ :=
  InformationTheory.discreteKLDiv μ π
/-- Definitional formula for `discreteKL`. -/
theorem discreteKL_def {s_max : ℕ} (μ π : Fin (s_max + 1) → ℝ) :
    discreteKL μ π = ∑ s : Fin (s_max + 1), μ s * Real.log (μ s / π s) :=
  InformationTheory.discreteKLDiv_eq_sum μ π
/-- Pointwise evaluation formula for `discreteKL`. -/
@[simp, grind =] theorem discreteKL_apply {s_max : ℕ} (μ π : Fin (s_max + 1) → ℝ) :
    discreteKL μ π = ∑ s : Fin (s_max + 1), μ s * Real.log (μ s / π s) :=
  InformationTheory.discreteKLDiv_eq_sum μ π

/-- Gibbs' inequality: the Kullback--Leibler divergence $D_{\mathrm{KL}}(\mu \,\|\, \pi)$ between
two finite distributions on $\{0, \dots, s_{\max}\}$ with $\mathrm{supp}(\mu) \subseteq
\mathrm{supp}(\pi)$ is nonnegative. -/
theorem discreteKL_nonneg {s_max : ℕ} {μ π : Fin (s_max + 1) → ℝ}
    (hμ_nonneg : ∀ s, 0 ≤ μ s) (hπ_nonneg : ∀ s, 0 ≤ π s)
    (hμ_sum : ∑ s : Fin (s_max + 1), μ s = 1) (hπ_sum : ∑ s : Fin (s_max + 1), π s = 1)
    (hsupp : ∀ s, π s = 0 → μ s = 0) :
    0 ≤ discreteKL μ π :=
  InformationTheory.discreteKLDiv_nonneg hμ_nonneg hπ_nonneg hμ_sum hπ_sum hsupp

/-- Exact posterior mix-loss Kullback--Leibler identity (Theorem 4):
$\bar{d}_m^{\mathrm{post}} = d_m^{\mathrm{mix}} - \beta^{-1} D_{\mathrm{KL}}(\mu_m \,\|\,
\pi_{m-1})$ for any predictive probability distribution $\pi$ and $\beta \ne 0$. -/
theorem posteriorExpectedLoss_eq_frameMixLoss_sub_kl {s_max : ℕ}
    {π : Fin (s_max + 1) → ℝ} (hπ : ProbabilityTheory.IsProbDist π) {β : ℝ} (hβ : β ≠ 0)
    (dm : Fin (s_max + 1) → ℝ) :
    posteriorExpectedLoss π β dm =
      frameMixLoss π β dm - β⁻¹ * discreteKL (filteredPosterior π β dm) π :=
  ProbabilityTheory.posteriorExpectedStepLoss_eq_stepMixLoss_sub_discreteKLDiv hπ hβ dm

/-- Posterior mix-loss dominance (Theorem 4): for any predictive probability distribution $\pi$ and
inverse temperature $\beta > 0$, the posterior-expected frame loss is bounded above by the
predictive mix-loss ($\bar{d}_m^{\mathrm{post}} \le d_m^{\mathrm{mix}}$). -/
theorem posteriorExpectedLoss_le_frameMixLoss {s_max : ℕ}
    {π : Fin (s_max + 1) → ℝ} (hπ : ProbabilityTheory.IsProbDist π) {β : ℝ} (hβ : 0 < β)
    (dm : Fin (s_max + 1) → ℝ) :
    posteriorExpectedLoss π β dm ≤ frameMixLoss π β dm :=
  ProbabilityTheory.posteriorExpectedStepLoss_le_stepMixLoss hπ hβ dm

/-- Cumulative posterior mix-loss identity: summing the posterior-expected losses and scaled
Kullback--Leibler divergences over $m \in \mathrm{Fin}\, M$ equals the cumulative predictive
mix-loss $\sum_{m : \mathrm{Fin}\, M} d_m^{\mathrm{mix}}$. -/
theorem sum_posteriorExpectedLoss_add_kl_eq_sum_frameMixLoss {s_max M : ℕ}
    {π : Fin M → Fin (s_max + 1) → ℝ} (hπ : ∀ m, ProbabilityTheory.IsProbDist (π m))
    {β : ℝ} (hβ : β ≠ 0) (d : Fin M → Fin (s_max + 1) → ℝ) :
    (∑ m : Fin M, posteriorExpectedLoss (π m) β (d m)) +
      β⁻¹ * (∑ m : Fin M, discreteKL (filteredPosterior (π m) β (d m)) (π m)) =
      ∑ m : Fin M, frameMixLoss (π m) β (d m) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [posteriorExpectedLoss_eq_frameMixLoss_sub_kl (hπ m) hβ (d m)]; ring

/-- Along the forward trellis sequence `trellisPriorSeq`, the sum of predictive frame mix-losses
over $m \in \mathrm{Fin}\, M$ equals the universal schedule mix-loss `mixLoss` under
`markovSchedulePrior K π₀`. -/
theorem sum_frameMixLoss_trellisPriorSeq_eq_mixLoss {s_max M : ℕ}
    {K : Matrix (Fin (s_max + 1)) (Fin (s_max + 1)) ℝ}
    (hK : ProbabilityTheory.IsStochasticMatrix K)
    (hK_adm : ∀ s next, ¬ isAdmissibleTransition s next → K s next = 0)
    {π₀ : Fin (s_max + 1) → ℝ} (hπ₀ : ProbabilityTheory.IsProbDist π₀)
    (β : ℝ) (d : Fin M → Fin (s_max + 1) → ℝ) :
    (∑ m : Fin M, frameMixLoss (trellisPriorSeq K π₀ β d m.1) β (d m)) =
      mixLoss (markovSchedulePrior K π₀) β d := by
  simp only [frameMixLoss_apply, mixLoss_apply, ← Finset.mul_sum]
  congr 1
  have hZ_ne : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      marginalFrameEvidence (trellisPriorSeq K π₀ β d m.1) β (d m) ≠ 0 := fun m _ ↦
    (ProbabilityTheory.forwardExpEvidence_pos
      (ProbabilityTheory.isProbDist_forwardPriorSeq hK hπ₀ β d m.1) β (d m)).ne'
  rw [← Real.log_prod hZ_ne,
    prod_marginalFrameEvidence_eq_universalMixture hK hK_adm hπ₀ β d]

/-- Whenever the realized composite spectrum losses $d_m(S_A)$ satisfy
$d_m(S_A) - \bar{d}_m^{\mathrm{post}} \le \beta^{-1} D_{\mathrm{KL}}(\mu_m \,\|\, \pi_{m-1})$
at each frame $m$, the cumulative realized composite loss is bounded above by the cumulative
predictive mix-loss $\sum_{m=1}^M d_m^{\mathrm{mix}}$. -/
theorem sum_realizedLoss_le_sum_frameMixLoss {s_max M : ℕ}
    {π : Fin M → Fin (s_max + 1) → ℝ} (hπ : ∀ m, ProbabilityTheory.IsProbDist (π m))
    {β : ℝ} (hβ : β ≠ 0) (d : Fin M → Fin (s_max + 1) → ℝ) (dSA : Fin M → ℝ)
    (hSA : ∀ m : Fin M, dSA m - posteriorExpectedLoss (π m) β (d m) ≤
      β⁻¹ * discreteKL (filteredPosterior (π m) β (d m)) (π m)) :
    ∑ m : Fin M, dSA m ≤ ∑ m : Fin M, frameMixLoss (π m) β (d m) := by
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hm := hSA m
  have hid := posteriorExpectedLoss_eq_frameMixLoss_sub_kl (hπ m) hβ (d m)
  linarith

/-- Realized composite spectrum mix-loss bound along the forward trellis recursion (Theorem 4):
whenever $d_m(S_A) - \bar{d}_m^{\mathrm{post}} \le \beta^{-1} D_{\mathrm{KL}}(\mu_m \,\|\,
\pi_{m-1})$ at every frame $m$, the cumulative realized composite loss is bounded above by the
trellis universal mix-loss $L_M^{\mathrm{mix}}$. -/
theorem sum_realizedLoss_le_mixLoss {s_max M : ℕ}
    {K : Matrix (Fin (s_max + 1)) (Fin (s_max + 1)) ℝ}
    (hK : ProbabilityTheory.IsStochasticMatrix K)
    (hK_adm : ∀ s next, ¬ isAdmissibleTransition s next → K s next = 0)
    {π₀ : Fin (s_max + 1) → ℝ} (hπ₀ : ProbabilityTheory.IsProbDist π₀)
    {β : ℝ} (hβ : β ≠ 0) (d : Fin M → Fin (s_max + 1) → ℝ) (dSA : Fin M → ℝ)
    (hSA : ∀ m : Fin M,
      dSA m - posteriorExpectedLoss (trellisPriorSeq K π₀ β d m.1) β (d m) ≤
        β⁻¹ * discreteKL (trellisPosteriorSeq K π₀ β d m) (trellisPriorSeq K π₀ β d m.1)) :
    ∑ m : Fin M, dSA m ≤ mixLoss (markovSchedulePrior K π₀) β d := by
  rw [← sum_frameMixLoss_trellisPriorSeq_eq_mixLoss hK hK_adm hπ₀ β d]
  refine sum_realizedLoss_le_sum_frameMixLoss
    (fun m ↦ ProbabilityTheory.isProbDist_forwardPriorSeq hK hπ₀ β d m.1) hβ d dSA ?_
  intro m
  simpa [trellisPosteriorSeq_def] using hSA m

/-- Cumulative posterior regret bound (Theorem 4): along the forward trellis recursion driven by
a row-stochastic transition matrix $K$ supported on causally admissible transitions, the sum of
posterior-expected frame losses plus scaled Kullback--Leibler divergences is bounded above by the
cumulative loss of any admissible comparison schedule $\tau^* \in \mathcal{T}_M$ plus its code
length $\beta^{-1} \ln(1 / P(\tau^*))$. -/
theorem sum_posteriorExpectedLoss_add_kl_le_cumulativeLoss_add {s_max M : ℕ}
    {K : Matrix (Fin (s_max + 1)) (Fin (s_max + 1)) ℝ}
    (hK : ProbabilityTheory.IsStochasticMatrix K)
    (hK_adm : ∀ s next, ¬ isAdmissibleTransition s next → K s next = 0)
    {π₀ : Fin (s_max + 1) → ℝ} (hπ₀ : ProbabilityTheory.IsProbDist π₀)
    {β : ℝ} (hβ : 0 < β) (d : Fin M → Fin (s_max + 1) → ℝ)
    {τStar : Fin M → Fin (s_max + 1)} (hτ : τStar ∈ admissibleSchedules s_max M)
    (hP_pos : 0 < markovSchedulePrior K π₀ τStar) :
    (∑ m : Fin M, posteriorExpectedLoss (trellisPriorSeq K π₀ β d m.1) β (d m)) +
      β⁻¹ * (∑ m : Fin M,
        discreteKL (trellisPosteriorSeq K π₀ β d m) (trellisPriorSeq K π₀ β d m.1)) ≤
      cumulativeLoss d τStar + β⁻¹ * Real.log (1 / markovSchedulePrior K π₀ τStar) := by
  have heq :
      (∑ m : Fin M, posteriorExpectedLoss (trellisPriorSeq K π₀ β d m.1) β (d m)) +
        β⁻¹ * (∑ m : Fin M,
          discreteKL (trellisPosteriorSeq K π₀ β d m) (trellisPriorSeq K π₀ β d m.1)) =
        mixLoss (markovSchedulePrior K π₀) β d := by
    simp_rw [trellisPosteriorSeq_def]
    rw [sum_posteriorExpectedLoss_add_kl_eq_sum_frameMixLoss
      (fun m ↦ ProbabilityTheory.isProbDist_forwardPriorSeq hK hπ₀ β d m.1) hβ.ne' d]
    exact sum_frameMixLoss_trellisPriorSeq_eq_mixLoss hK hK_adm hπ₀ β d
  rw [heq]
  exact mixLoss_le_cumulativeLoss_add hβ
    (fun τ _ ↦ (ProbabilityTheory.isProbDist_markovPathWeight hK hπ₀).nonneg τ) d hτ hP_pos

/-- Cumulative posterior regret bound specialized to the concrete Markovian trellis kernel
`trellisKernel s_max` (Theorem 4): for any strictly positive initial distribution $\pi_0$ and any
bounded-switch comparison schedule $\tau^* \in \mathcal{T}_{k,M}$, the posterior-expected frame
losses plus scaled KL divergences are bounded above by $D_M(\tau^*) + \beta^{-1} \ln(1 /
P_{\mathrm{trellis}}(\tau^*))$. -/
theorem sum_posteriorExpectedLoss_add_kl_le_trellis {s_max M k : ℕ}
    {π₀ : Fin (s_max + 1) → ℝ} (hπ₀_pos : ∀ s, 0 < π₀ s) (hπ₀_sum : ∑ s, π₀ s = 1)
    {β : ℝ} (hβ : 0 < β) (d : Fin M → Fin (s_max + 1) → ℝ)
    {τStar : Fin M → Fin (s_max + 1)} (hτ : τStar ∈ boundedSwitchSchedules s_max k M) :
    (∑ m : Fin M,
        posteriorExpectedLoss (trellisPriorSeq (trellisKernel s_max) π₀ β d m.1) β (d m)) +
      β⁻¹ * (∑ m : Fin M,
        discreteKL (trellisPosteriorSeq (trellisKernel s_max) π₀ β d m)
          (trellisPriorSeq (trellisKernel s_max) π₀ β d m.1)) ≤
      cumulativeLoss d τStar +
        β⁻¹ * Real.log (1 / markovSchedulePrior (trellisKernel s_max) π₀ τStar) := by
  have hτ_adm : τStar ∈ admissibleSchedules s_max M :=
    boundedSwitchSchedules_subset_admissibleSchedules s_max k M hτ
  have hπ₀ : ProbabilityTheory.IsProbDist π₀ := ⟨fun s ↦ (hπ₀_pos s).le, hπ₀_sum⟩
  have hP_pos : 0 < markovSchedulePrior (trellisKernel s_max) π₀ τStar := by
    rw [markovSchedulePrior_apply]
    split_ifs with hM
    · refine mul_pos (hπ₀_pos _) (Finset.prod_pos fun i _ ↦ ?_)
      rw [trellisKernel_apply, trellisTransition_pos_iff_isAdmissibleTransition]
      have hadm := (isAdmissibleSchedule_iff_fin τStar).mp (mem_admissibleSchedules.mp hτ_adm) i
      exact hadm
    · exact zero_lt_one
  exact sum_posteriorExpectedLoss_add_kl_le_cumulativeLoss_add
    (isStochasticMatrix_trellisKernel s_max)
    (fun _ _ h ↦ by
      rw [trellisKernel_apply]; exact trellisTransition_eq_zero_of_not_isAdmissibleTransition h)
    hπ₀ hβ d hτ_adm hP_pos

/-- Nonnegative 2-state frame loss assigning loss $0$ to state $s = 0$ and loss $2$ to state
$s = 1$, used to show that the Markovian trellis mix-loss does not satisfy Theorem 2's
$\mathcal{O}((k+1)\log M)$ Dirichlet-multinomial regret bound. -/
def trellisTheorem4CounterexampleLoss (s : Fin 2) : ℝ := if s.1 = 1 then 2 else 0

/-- Pointwise evaluation formula for `trellisTheorem4CounterexampleLoss`. -/
@[simp, grind =]
theorem trellisTheorem4CounterexampleLoss_apply (s : Fin 2) :
    trellisTheorem4CounterexampleLoss s = if s.1 = 1 then 2 else 0 := by rfl

private theorem trellisPriorSeq_counterexample_bounds {M : ℕ}
    (d : Fin M → Fin 2 → ℝ) (m : ℕ) (hm : m ≤ M) :
    trellisPriorSeq (trellisKernel 1) (uniformInitialPrior 1) 1 d m ⟨0, by decide⟩ ≤ 2 / 3 ∧
      1 / 3 ≤ trellisPriorSeq (trellisKernel 1) (uniformInitialPrior 1) 1 d m ⟨1, by decide⟩ := by
  have hK := isStochasticMatrix_trellisKernel 1
  have hπ₀ := isProbDist_uniformInitialPrior 1
  induction m with
  | zero =>
    simp only [trellisPriorSeq_zero, uniformInitialPrior_apply]
    constructor <;> norm_num
  | succ m _ =>
    have hm_lt : m < M := by omega
    have hprob_π : ProbabilityTheory.IsProbDist
        (trellisPriorSeq (trellisKernel 1) (uniformInitialPrior 1) 1 d m) :=
      ProbabilityTheory.isProbDist_forwardPriorSeq hK hπ₀ 1 d m
    have hZ_pos : 0 < marginalFrameEvidence
        (trellisPriorSeq (trellisKernel 1) (uniformInitialPrior 1) 1 d m) 1 (d ⟨m, hm_lt⟩) :=
      ProbabilityTheory.forwardExpEvidence_pos hprob_π 1 (d ⟨m, hm_lt⟩)
    set μ := filteredPosterior
      (trellisPriorSeq (trellisKernel 1) (uniformInitialPrior 1) 1 d m) 1 (d ⟨m, hm_lt⟩)
    have hμ_nonneg : ∀ s, 0 ≤ μ s :=
      fun s ↦ filteredPosterior_nonneg hprob_π.nonneg 1 (d ⟨m, hm_lt⟩) s
    have hμ_sum : μ ⟨0, by decide⟩ + μ ⟨1, by decide⟩ = 1 := by
      have h1 := sum_filteredPosterior_eq_one hZ_pos
      rw [Fin.sum_univ_two] at h1
      exact h1
    have h0 : trellisPriorSeq (trellisKernel 1) (uniformInitialPrior 1) 1 d (m + 1) ⟨0, by decide⟩ =
        μ ⟨0, by decide⟩ * (2 / 3 : ℝ) + μ ⟨1, by decide⟩ * (1 / 4 : ℝ) := by
      have hk0 : trellisKernel 1 (0 : Fin 2) ⟨0, by decide⟩ = 2 / 3 := by
        have h0_eq : (0 : Fin 2) = ⟨0, by decide⟩ := rfl
        rw [trellisKernel_apply, trellisTransition_apply, h0_eq]
        simp only [trellisMaintainProb_apply, trellisGrowProb_apply, trellisResetProb_apply]
        norm_num
      have hk1 : trellisKernel 1 (1 : Fin 2) ⟨0, by decide⟩ = 1 / 4 := by
        have h1_eq : (1 : Fin 2) = ⟨1, by decide⟩ := rfl
        rw [trellisKernel_apply, trellisTransition_apply, h1_eq]
        simp only [trellisMaintainProb_apply, trellisGrowProb_apply, trellisResetProb_apply]
        norm_num
      rw [trellisPriorSeq_succ_of_lt (trellisKernel 1) (uniformInitialPrior 1) 1 d hm_lt,
        propagatePrior_apply, Fin.sum_univ_two, hk0, hk1]
      rfl
    have hprob_succ : ProbabilityTheory.IsProbDist
        (trellisPriorSeq (trellisKernel 1) (uniformInitialPrior 1) 1 d (m + 1)) :=
      ProbabilityTheory.isProbDist_forwardPriorSeq hK hπ₀ 1 d (m + 1)
    have hsum_succ :
        trellisPriorSeq (trellisKernel 1) (uniformInitialPrior 1) 1 d (m + 1) ⟨0, by decide⟩ +
        trellisPriorSeq (trellisKernel 1) (uniformInitialPrior 1) 1 d (m + 1) ⟨1, by decide⟩ =
          1 := by
      have h1 := hprob_succ.sum_eq_one
      rw [Fin.sum_univ_two] at h1
      exact h1
    have h0_le : trellisPriorSeq (trellisKernel 1) (uniformInitialPrior 1) 1 d (m + 1)
        ⟨0, by decide⟩ ≤ 2 / 3 := by
      rw [h0]
      nlinarith [hμ_nonneg ⟨0, by decide⟩, hμ_nonneg ⟨1, by decide⟩]
    exact ⟨h0_le, by linarith⟩

/-- Counterexample refuting Eq. (48) of Theorem 4 when the Markovian trellis mix-loss is compared
against Theorem 2's $\mathcal{O}((k+1)\log M)$ Dirichlet-multinomial regret bound
(`paper.tex:518-522`): for $s_{\max} = 1$, $M = 128$, $k = 0$, $\beta = 1$, uniform $\pi_0$, and
`trellisTheorem4CounterexampleLoss`, the cumulative posterior loss plus scaled KL divergence
strictly exceeds $\min_{\tau \in \mathcal{T}_{0,M}} D_M(\tau) + \beta^{-1}(\ln(1/\pi_{\min}) +
2(k+1)\ln(M/(k+1)) + C k)$. -/
theorem not_trellis_posterior_regret_le_theorem2_bound :
    let s_max : ℕ := 1
    let M : ℕ := 128
    let k : ℕ := 0
    let π₀ : Fin (s_max + 1) → ℝ := uniformInitialPrior s_max
    let K : Matrix (Fin (s_max + 1)) (Fin (s_max + 1)) ℝ := trellisKernel s_max
    let d : Fin M → Fin (s_max + 1) → ℝ := fun _ ↦ trellisTheorem4CounterexampleLoss
    ¬ ((∑ m : Fin M, posteriorExpectedLoss (trellisPriorSeq K π₀ 1 d m.1) 1 (d m)) +
        (1 : ℝ)⁻¹ * (∑ m : Fin M,
          discreteKL (trellisPosteriorSeq K π₀ 1 d m) (trellisPriorSeq K π₀ 1 d m.1)) ≤
        bestScheduleLoss s_max k M d +
          (1 : ℝ)⁻¹ * (Real.log (1 / minInitialPrior π₀) +
            2 * ((k : ℝ) + 1) * Real.log ((M : ℝ) / ((k : ℝ) + 1)) +
            ktCodeLengthConst * (k : ℝ))) := by
  intro s_max M k π₀ K d hle
  have hK := isStochasticMatrix_trellisKernel s_max
  have hπ₀ := isProbDist_uniformInitialPrior s_max
  have heq : (∑ m : Fin M, posteriorExpectedLoss (trellisPriorSeq K π₀ 1 d m.1) 1 (d m)) +
      (1 : ℝ)⁻¹ * (∑ m : Fin M,
        discreteKL (trellisPosteriorSeq K π₀ 1 d m) (trellisPriorSeq K π₀ 1 d m.1)) =
      ∑ m : Fin M, frameMixLoss (trellisPriorSeq K π₀ 1 d m.1) 1 (d m) := by
    simp_rw [trellisPosteriorSeq_def]
    exact sum_posteriorExpectedLoss_add_kl_eq_sum_frameMixLoss
      (fun m ↦ ProbabilityTheory.isProbDist_forwardPriorSeq hK hπ₀ 1 d m.1) one_ne_zero d
  have he1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp_two : Real.exp (-2 : ℝ) < 1 / 4 := by
    have he2 : (4 : ℝ) < Real.exp 2 := by
      have hpow : Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      rw [hpow]
      nlinarith
    rw [Real.exp_neg]
    exact inv_lt_of_inv_lt₀ (by positivity) (by norm_num; exact he2)
  have hlog43 : (1 / 5 : ℝ) < Real.log (4 / 3) := by
    have hadd : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))]
    have hexp_le : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by
      rw [Real.exp_neg] at hadd
      rw [← inv_le_inv₀ (by norm_num) (Real.exp_pos _)]
      norm_num
      exact hadd
    have hexp_lt : Real.exp (1 / 5 : ℝ) < 4 / 3 := lt_of_le_of_lt hexp_le (by norm_num)
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_lt
  have hterm : ∀ m : Fin M, (1 / 5 : ℝ) < frameMixLoss (trellisPriorSeq K π₀ 1 d m.1) 1 (d m) := by
    intro m
    have hprob := ProbabilityTheory.isProbDist_forwardPriorSeq hK hπ₀ 1 d m.1
    have hZ_pos : 0 < marginalFrameEvidence (trellisPriorSeq K π₀ 1 d m.1) 1 (d m) :=
      ProbabilityTheory.forwardExpEvidence_pos hprob 1 (d m)
    have hb := trellisPriorSeq_counterexample_bounds d m.1 m.2.le
    have hsum_pi : trellisPriorSeq K π₀ 1 d m.1 ⟨0, by decide⟩ +
        trellisPriorSeq K π₀ 1 d m.1 ⟨1, by decide⟩ = 1 := by
      dsimp only [s_max, K, π₀]
      have h1 := hprob.sum_eq_one
      rw [Fin.sum_univ_two] at h1
      exact h1
    have hZ_eq : marginalFrameEvidence (trellisPriorSeq K π₀ 1 d m.1) 1 (d m) =
        trellisPriorSeq K π₀ 1 d m.1 ⟨0, by decide⟩ +
          trellisPriorSeq K π₀ 1 d m.1 ⟨1, by decide⟩ * Real.exp (-2 : ℝ) := by
      rw [marginalFrameEvidence_apply, Fin.sum_univ_two]
      simp [d, trellisTheorem4CounterexampleLoss, frameLikelihood_apply]
    have hZ_lt : marginalFrameEvidence (trellisPriorSeq K π₀ 1 d m.1) 1 (d m) < 3 / 4 := by
      rw [hZ_eq]
      have h1 : trellisPriorSeq K π₀ 1 d m.1 ⟨1, by decide⟩ * Real.exp (-2 : ℝ) <
          trellisPriorSeq K π₀ 1 d m.1 ⟨1, by decide⟩ * (1 / 4 : ℝ) :=
        mul_lt_mul_of_pos_left hexp_two (by linarith [hb.2])
      linarith [hb.2, hsum_pi]
    rw [frameMixLoss_apply, inv_one, neg_one_mul]
    have hlog_lt : Real.log (marginalFrameEvidence (trellisPriorSeq K π₀ 1 d m.1) 1 (d m)) <
        Real.log (3 / 4) := Real.log_lt_log hZ_pos hZ_lt
    have hlog_neg : -Real.log (3 / 4 : ℝ) = Real.log (4 / 3) := by
      rw [← Real.log_inv]; norm_num
    linarith
  have hlhs_gt : (128 / 5 : ℝ) <
      ∑ m : Fin M, frameMixLoss (trellisPriorSeq K π₀ 1 d m.1) 1 (d m) := by
    have hsum_gt : ∑ _m : Fin M, (1 / 5 : ℝ) <
        ∑ m : Fin M, frameMixLoss (trellisPriorSeq K π₀ 1 d m.1) 1 (d m) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun m _ ↦ hterm m)
    have hconst : ∑ _m : Fin M, (1 / 5 : ℝ) = 128 / 5 := by
      simp [M]; norm_num
    linarith
  have hbest_le : bestScheduleLoss s_max k M d ≤ 0 := by
    have h0 := bestScheduleLoss_le d (constSchedule_mem_boundedSwitchSchedules (s_max := s_max)
      (k := k) (M := M) ⟨0, by decide⟩)
    have hcum0 : cumulativeLoss d (constSchedule M ⟨0, by decide⟩) = 0 := by
      simp [d, trellisTheorem4CounterexampleLoss]
    linarith
  have hmin_eq : minInitialPrior π₀ = 1 / 2 := by
    apply le_antisymm
    · dsimp only [s_max, π₀]
      have hle0 := minInitialPrior_le (uniformInitialPrior 1) ⟨0, by decide⟩
      rw [uniformInitialPrior_apply] at hle0
      linarith
    · rw [minInitialPrior_def]
      refine (Finset.le_min'_iff _ _).mpr ?_
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨s, _, rfl⟩
      dsimp only [s_max, π₀]
      simp [uniformInitialPrior_apply]; norm_num
  have hlog2_lt : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr he1
  have hlog128 : Real.log (128 : ℝ) = 7 * Real.log 2 := by
    rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [heq, hmin_eq] at hle
  simp only [k, M, Nat.cast_zero, zero_add, div_one, mul_zero, add_zero, inv_one, one_mul,
    one_div_one_div] at hle
  norm_num only [Nat.cast_ofNat] at hle
  rw [hlog128] at hle
  linarith

/-! ### Section V-C: Companion Synthesis Stream and Exact Identity Reconstruction (Theorem 5) -/

/-- Global time-aligned extension $f_m^{\mathrm{ext}}[n]$ of a length-$N$ frame vector
$f \in \mathbb{R}^N$ placed at frame $m \in \mathbb{N}$ (whose observation window spans global
sample indices $[n_{m+1} - N, n_{m+1})$ with terminal boundary $n_{m+1} = (m + 1) H$). -/
def extendFrameToTime (H N : ℕ) (f : Fin N → ℝ) (m : ℕ) (n : ℕ) : ℝ :=
  if h : (frameBoundary H (m + 1) : ℤ) - (N : ℤ) ≤ (n : ℤ) ∧
      (n : ℤ) < (frameBoundary H (m + 1) : ℤ) then
    f ⟨((n : ℤ) - ((frameBoundary H (m + 1) : ℤ) - (N : ℤ))).toNat, by omega⟩
  else 0
/-- Definitional formula for `extendFrameToTime`. -/
theorem extendFrameToTime_def (H N : ℕ) (f : Fin N → ℝ) (m : ℕ) :
    extendFrameToTime H N f m = fun n : ℕ ↦
      if h : (frameBoundary H (m + 1) : ℤ) - (N : ℤ) ≤ (n : ℤ) ∧
          (n : ℤ) < (frameBoundary H (m + 1) : ℤ) then
        f ⟨((n : ℤ) - ((frameBoundary H (m + 1) : ℤ) - (N : ℤ))).toNat, by omega⟩
      else 0 := by rfl
/-- Pointwise evaluation formula for `extendFrameToTime`. -/
@[simp, grind =] theorem extendFrameToTime_apply (H N : ℕ) (f : Fin N → ℝ) (m : ℕ) (n : ℕ) :
    extendFrameToTime H N f m n =
      if h : (frameBoundary H (m + 1) : ℤ) - (N : ℤ) ≤ (n : ℤ) ∧
          (n : ℤ) < (frameBoundary H (m + 1) : ℤ) then
        f ⟨((n : ℤ) - ((frameBoundary H (m + 1) : ℤ) - (N : ℤ))).toNat, by omega⟩
      else 0 := by rfl

/-- Extending a nonnegative frame vector to global time yields a nonnegative sequence. -/
theorem extendFrameToTime_nonneg (H N : ℕ) {f : Fin N → ℝ} (hf : ∀ ν, 0 ≤ f ν) (m n : ℕ) :
    0 ≤ extendFrameToTime H N f m n := by
  rw [extendFrameToTime_apply]
  split_ifs
  exacts [hf _, le_rfl]

/-- Time-alignment consistency between `extendFrameToTime` and `observationBuffer`: extending the
Hadamard product $\mathbf{g}_m \odot \mathbf{u}_{m+1}$ of a window $g$ and the $(m+1)$-st
observation buffer of $u$ to global time index $n$ evaluates to
$u[n] \cdot g_m^{\mathrm{ext}}[n]$. -/
theorem extendFrameToTime_windowedFrame_observationBuffer (H N : ℕ) (g : Fin N → ℝ)
    (u : ℕ → ℝ) (m n : ℕ) :
    extendFrameToTime H N (windowedFrame g (observationBuffer H N u (m + 1))) m n =
      u n * extendFrameToTime H N g m n := by
  simp only [extendFrameToTime_apply]
  split_ifs with h
  · rw [windowedFrame_apply, observationBuffer_apply]
    set ν : ℕ := ((n : ℤ) - ((frameBoundary H (m + 1) : ℤ) - (N : ℤ))).toNat
    have hidx : (frameBoundary H (m + 1) : ℤ) - (N : ℤ) + (ν : ℤ) = (n : ℤ) := by omega
    rw [hidx, zeroPadSignal_natCast, mul_comm]
  · ring

/-- Cumulative sample envelope $E[n] = \sum_{m=0}^{M-1} g_m^{\mathrm{ext}}[n]$ formed by summing
the time-aligned effective analysis windows across all $M$ frames. -/
def sampleEnvelope {M : ℕ} (H N : ℕ) (g : Fin M → Fin N → ℝ) (n : ℕ) : ℝ :=
  ∑ m : Fin M, extendFrameToTime H N (g m) m.1 n
/-- Definitional formula for `sampleEnvelope`. -/
theorem sampleEnvelope_def {M : ℕ} (H N : ℕ) (g : Fin M → Fin N → ℝ) :
    sampleEnvelope H N g = fun n : ℕ ↦ ∑ m : Fin M, extendFrameToTime H N (g m) m.1 n := by rfl
/-- Pointwise evaluation formula for `sampleEnvelope`. -/
@[simp, grind =] theorem sampleEnvelope_apply {M : ℕ} (H N : ℕ) (g : Fin M → Fin N → ℝ)
    (n : ℕ) :
    sampleEnvelope H N g n = ∑ m : Fin M, extendFrameToTime H N (g m) m.1 n := by rfl

/-- The cumulative sample envelope $E[n]$ is nonnegative whenever every frame window $g_m$ is
nonnegative. -/
theorem sampleEnvelope_nonneg {M : ℕ} (H N : ℕ) {g : Fin M → Fin N → ℝ}
    (hg : ∀ m ν, 0 ≤ g m ν) (n : ℕ) :
    0 ≤ sampleEnvelope H N g n :=
  Finset.sum_nonneg fun m _ ↦ extendFrameToTime_nonneg H N (hg m) m.1 n

/-- Strict positivity of the cumulative sample envelope $E[n]$ across the entire analyzed signal
record $0 \le n < M H$: because every candidate taper is strictly positive over the newest hop of
length $H$ and $\sum_s \mu_m(s) = 1$, sample $n$ lies in the newest hop of frame
$m = \lfloor n / H \rfloor < M$, guaranteeing $E[n] > 0$. -/
theorem sampleEnvelope_pos_of_lt {s_max M H N : ℕ} (hH : 0 < H) (hHN : H ≤ N)
    {μ : Fin M → Fin (s_max + 1) → ℝ} (hμ_nonneg : ∀ m s, 0 ≤ μ m s)
    (hμ_sum : ∀ m, ∑ s : Fin (s_max + 1), μ m s = 1) {w : Fin (s_max + 1) → Fin N → ℝ}
    (hw : ∀ s, IsCandidateTaper N (windowSupport H s.1) (w s)) {n : ℕ} (hn : n < M * H) :
    0 < sampleEnvelope H N (fun m ↦ effectiveWindow (μ m) w) n := by
  have hm₀_lt : n / H < M := Nat.div_lt_of_lt_mul (by linarith)
  let m₀ : Fin M := ⟨n / H, hm₀_lt⟩
  have hlow : (n / H) * H ≤ n := Nat.div_mul_le_self n H
  have hhigh : n < (n / H) * H + H := by
    have h1 := Nat.lt_mul_div_succ n hH
    linarith [mul_comm H (n / H + 1), Nat.add_mul (n / H) 1 H, one_mul H]
  have hfb : frameBoundary H (m₀.1 + 1) = (n / H) * H + H := by
    rw [frameBoundary_apply]
    dsimp [m₀]
    ring
  rw [sampleEnvelope_apply]
  refine Finset.sum_pos' (fun m _ ↦ extendFrameToTime_nonneg H N
      (effectiveWindow_nonneg (hμ_nonneg m) (fun s ν ↦ (hw s).nonneg ν)) m.1 n)
    ⟨m₀, Finset.mem_univ m₀, ?_⟩
  rw [extendFrameToTime_apply]
  split_ifs with hcond
  · refine effectiveWindow_pos_newest_hop (hμ_nonneg m₀) (hμ_sum m₀) hw ?_
    dsimp
    omega
  · exfalso; apply hcond; omega

/-- Envelope-prenormalized discrete-time signal $u[n] = x[n] / E[n]$. -/
noncomputable def prenormalizedSignal {M : ℕ} (H N : ℕ) (g : Fin M → Fin N → ℝ)
    (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  x n / sampleEnvelope H N g n
/-- Definitional formula for `prenormalizedSignal`. -/
theorem prenormalizedSignal_def {M : ℕ} (H N : ℕ) (g : Fin M → Fin N → ℝ) (x : ℕ → ℝ) :
    prenormalizedSignal H N g x = fun n : ℕ ↦ x n / sampleEnvelope H N g n := by rfl
/-- Pointwise evaluation formula for `prenormalizedSignal`. -/
@[simp, grind =] theorem prenormalizedSignal_apply {M : ℕ} (H N : ℕ) (g : Fin M → Fin N → ℝ)
    (x : ℕ → ℝ) (n : ℕ) :
    prenormalizedSignal H N g x n = x n / sampleEnvelope H N g n := by rfl

/-- Companion synthesis spectrum $S_F[m,\cdot] = \mathcal{F}_N(\mathbf{g}_m \odot \mathbf{u}_m)
\in \mathbb{C}^N$ obtained by applying the effective window $\mathbf{g}_m$ and unitary $N$-point
DFT to the observation buffer of the envelope-prenormalized signal $u$. -/
noncomputable def companionSynthesisSpectrum {M : ℕ} (H N : ℕ) (g : Fin M → Fin N → ℝ)
    (x : ℕ → ℝ) (m : Fin M) : Fin N → ℂ :=
  candidateSpectrum (g m) (observationBuffer H N (prenormalizedSignal H N g x) (m.1 + 1))
/-- Definitional formula for `companionSynthesisSpectrum`. -/
theorem companionSynthesisSpectrum_def {M : ℕ} (H N : ℕ) (g : Fin M → Fin N → ℝ)
    (x : ℕ → ℝ) (m : Fin M) :
    companionSynthesisSpectrum H N g x m = candidateSpectrum (g m)
      (observationBuffer H N (prenormalizedSignal H N g x) (m.1 + 1)) := by rfl
/-- Pointwise evaluation formula for `companionSynthesisSpectrum`. -/
@[simp, grind =] theorem companionSynthesisSpectrum_apply {M : ℕ} (H N : ℕ)
    (g : Fin M → Fin N → ℝ) (x : ℕ → ℝ) (m : Fin M) (k : Fin N) :
    companionSynthesisSpectrum H N g x m k = candidateSpectrum (g m)
      (observationBuffer H N (prenormalizedSignal H N g x) (m.1 + 1)) k := by rfl

/-- Time-domain frame $\mathbf{z}_m^F = \mathrm{Re}(\mathcal{F}_N^{-1} S_F[m,\cdot]) \in
\mathbb{R}^N$ recovered by applying the inverse unitary DFT to the companion synthesis spectrum. -/
noncomputable def recoveredCompanionFrame {M : ℕ} (H N : ℕ) (g : Fin M → Fin N → ℝ)
    (x : ℕ → ℝ) (m : Fin M) (ν : Fin N) : ℝ :=
  (invUnitaryDFT (companionSynthesisSpectrum H N g x m) ν).re
/-- Definitional formula for `recoveredCompanionFrame`. -/
theorem recoveredCompanionFrame_def {M : ℕ} (H N : ℕ) (g : Fin M → Fin N → ℝ)
    (x : ℕ → ℝ) (m : Fin M) :
    recoveredCompanionFrame H N g x m = fun ν : Fin N ↦
      (invUnitaryDFT (companionSynthesisSpectrum H N g x m) ν).re := by rfl
/-- Pointwise evaluation formula for `recoveredCompanionFrame`. -/
@[simp, grind =] theorem recoveredCompanionFrame_apply {M : ℕ} (H N : ℕ)
    (g : Fin M → Fin N → ℝ) (x : ℕ → ℝ) (m : Fin M) (ν : Fin N) :
    recoveredCompanionFrame H N g x m ν =
      (invUnitaryDFT (companionSynthesisSpectrum H N g x m) ν).re := by rfl

/-- Applying the inverse unitary DFT $\mathcal{F}_N^{-1}$ to the companion synthesis spectrum
$S_F[m,\cdot]$ exactly recovers the windowed pre-normalized frame
$\mathbf{g}_m \odot \mathbf{u}_m$. -/
theorem recoveredCompanionFrame_eq {M H N : ℕ} (hN : 0 < N) (g : Fin M → Fin N → ℝ)
    (x : ℕ → ℝ) (m : Fin M) :
    recoveredCompanionFrame H N g x m =
      windowedFrame (g m) (observationBuffer H N (prenormalizedSignal H N g x) (m.1 + 1)) := by
  ext ν
  rw [recoveredCompanionFrame_apply, companionSynthesisSpectrum_def,
    invUnitaryDFT_candidateSpectrum hN, realToComplexFrame_apply, Complex.ofReal_re]

/-- Unweighted overlap-add synthesis $\widehat{x}[n] = \sum_{m=0}^{M-1}
(\mathbf{z}_m^F)^{\mathrm{ext}}[n]$ accumulating the time-aligned recovered companion frames
across all $M$ frames. -/
noncomputable def overlapAddSynthesis {M : ℕ} (H N : ℕ) (g : Fin M → Fin N → ℝ)
    (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ m : Fin M, extendFrameToTime H N (recoveredCompanionFrame H N g x m) m.1 n
/-- Definitional formula for `overlapAddSynthesis`. -/
theorem overlapAddSynthesis_def {M : ℕ} (H N : ℕ) (g : Fin M → Fin N → ℝ) (x : ℕ → ℝ) :
    overlapAddSynthesis H N g x = fun n : ℕ ↦
      ∑ m : Fin M, extendFrameToTime H N (recoveredCompanionFrame H N g x m) m.1 n := by rfl
/-- Pointwise evaluation formula for `overlapAddSynthesis`. -/
@[simp, grind =] theorem overlapAddSynthesis_apply {M : ℕ} (H N : ℕ) (g : Fin M → Fin N → ℝ)
    (x : ℕ → ℝ) (n : ℕ) :
    overlapAddSynthesis H N g x n =
      ∑ m : Fin M, extendFrameToTime H N (recoveredCompanionFrame H N g x m) m.1 n := by rfl

/-- Exact identity reconstruction (Theorem 5): at every sample index $n$ where the cumulative
sample envelope $E[n]$ is strictly positive, applying $\mathcal{F}_N^{-1}$ to the companion
synthesis stream $S_F[m,\cdot]$ followed by unweighted overlap-add synthesis reconstructs $x[n]$
identically. -/
theorem overlapAddSynthesis_eq_of_sampleEnvelope_pos {M H N : ℕ} (hN : 0 < N)
    (g : Fin M → Fin N → ℝ) (x : ℕ → ℝ) {n : ℕ} (hE : 0 < sampleEnvelope H N g n) :
    overlapAddSynthesis H N g x n = x n := by
  rw [overlapAddSynthesis_apply]
  have hterm : ∀ m : Fin M,
      extendFrameToTime H N (recoveredCompanionFrame H N g x m) m.1 n =
        prenormalizedSignal H N g x n * extendFrameToTime H N (g m) m.1 n := fun m ↦ by
    rw [recoveredCompanionFrame_eq hN g x m, extendFrameToTime_windowedFrame_observationBuffer]
  simp_rw [hterm, ← Finset.mul_sum, ← sampleEnvelope_apply, prenormalizedSignal_apply]
  exact div_mul_cancel₀ (x n) hE.ne'

/-- Unconditional exact identity reconstruction (Theorem 5) for the U-STFT effective analysis
windows $\mathbf{g}_m$ across the entire analyzed signal record $0 \le n < M H$. -/
theorem overlapAddSynthesis_effectiveWindow_eq {s_max M H N : ℕ} (hH : 0 < H) (hHN : H ≤ N)
    {μ : Fin M → Fin (s_max + 1) → ℝ} (hμ_nonneg : ∀ m s, 0 ≤ μ m s)
    (hμ_sum : ∀ m, ∑ s : Fin (s_max + 1), μ m s = 1) {w : Fin (s_max + 1) → Fin N → ℝ}
    (hw : ∀ s, IsCandidateTaper N (windowSupport H s.1) (w s))
    (x : ℕ → ℝ) {n : ℕ} (hn : n < M * H) :
    overlapAddSynthesis H N (fun m ↦ effectiveWindow (μ m) w) x n = x n :=
  overlapAddSynthesis_eq_of_sampleEnvelope_pos (lt_of_lt_of_le hH hHN)
    (fun m ↦ effectiveWindow (μ m) w) x
    (sampleEnvelope_pos_of_lt hH hHN hμ_nonneg hμ_sum hw hn)

/-! ### Section VI: Normalized Reconstruction Error and Hyperbolic Chirp Benchmark -/

/-- Normalized $\ell^2$ reconstruction error $\mathcal{E}_{\mathrm{rec}} = \|x - \widehat{x}\|_2 /
\|x\|_2$ over a finite signal horizon of $K$ samples $\{0, \dots, K - 1\}$. -/
noncomputable def normalizedReconstructionError (K : ℕ) (x xHat : ℕ → ℝ) : ℝ :=
  Real.sqrt (∑ n ∈ Finset.range K, (x n - xHat n) ^ 2) /
    Real.sqrt (∑ n ∈ Finset.range K, (x n) ^ 2)
/-- Definitional formula for `normalizedReconstructionError`. -/
theorem normalizedReconstructionError_def (K : ℕ) (x : ℕ → ℝ) :
    normalizedReconstructionError K x = fun xHat : ℕ → ℝ ↦
      Real.sqrt (∑ n ∈ Finset.range K, (x n - xHat n) ^ 2) /
        Real.sqrt (∑ n ∈ Finset.range K, (x n) ^ 2) := by rfl
/-- Pointwise evaluation formula for `normalizedReconstructionError`. -/
@[simp, grind =] theorem normalizedReconstructionError_apply (K : ℕ) (x xHat : ℕ → ℝ) :
    normalizedReconstructionError K x xHat =
      Real.sqrt (∑ n ∈ Finset.range K, (x n - xHat n) ^ 2) /
        Real.sqrt (∑ n ∈ Finset.range K, (x n) ^ 2) := by rfl

/-- The normalized reconstruction error between any signal $x$ and itself is $0$. -/
theorem normalizedReconstructionError_self (K : ℕ) (x : ℕ → ℝ) :
    normalizedReconstructionError K x x = 0 := by
  simp [normalizedReconstructionError_apply]

/-- Across the analyzed signal record of length $K = M H$, the U-STFT companion-stream overlap-add
synthesis achieves zero normalized reconstruction error ($\mathcal{E}_{\mathrm{rec}} = 0$). -/
theorem normalizedReconstructionError_overlapAddSynthesis_eq_zero
    {s_max M H N : ℕ} (hH : 0 < H) (hHN : H ≤ N)
    {μ : Fin M → Fin (s_max + 1) → ℝ} (hμ_nonneg : ∀ m s, 0 ≤ μ m s)
    (hμ_sum : ∀ m, ∑ s : Fin (s_max + 1), μ m s = 1) {w : Fin (s_max + 1) → Fin N → ℝ}
    (hw : ∀ s, IsCandidateTaper N (windowSupport H s.1) (w s)) (x : ℕ → ℝ) :
    normalizedReconstructionError (M * H) x
      (overlapAddSynthesis H N (fun m ↦ effectiveWindow (μ m) w) x) = 0 := by
  rw [normalizedReconstructionError_apply]
  have hsum : ∑ n ∈ Finset.range (M * H),
        (x n - overlapAddSynthesis H N (fun m ↦ effectiveWindow (μ m) w) x n) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    rw [overlapAddSynthesis_effectiveWindow_eq hH hHN hμ_nonneg hμ_sum hw x hn, sub_self, sq,
      mul_zero]
  rw [hsum, Real.sqrt_zero, zero_div]

/-- Instantaneous frequency trajectory $f_c(t) = \frac{4000}{1 + (23 / 101) t}$ (in Hz) of the
hyperbolic chirp evaluation benchmark for $t \ge 0$. -/
noncomputable def hyperbolicChirpFreq (t : ℝ) : ℝ :=
  4000 / (1 + (23 / 101 : ℝ) * t)
/-- Definitional formula for `hyperbolicChirpFreq`. -/
theorem hyperbolicChirpFreq_def :
    hyperbolicChirpFreq = fun t : ℝ ↦ 4000 / (1 + (23 / 101 : ℝ) * t) := by rfl
/-- Pointwise evaluation formula for `hyperbolicChirpFreq`. -/
@[simp, grind =] theorem hyperbolicChirpFreq_apply (t : ℝ) :
    hyperbolicChirpFreq t = 4000 / (1 + (23 / 101 : ℝ) * t) := by rfl

/-- At the initial time $t = 0$, the hyperbolic chirp instantaneous frequency starts at $4000$ Hz
($4.0$ kHz). -/
theorem hyperbolicChirpFreq_zero : hyperbolicChirpFreq 0 = 4000 := by
  rw [hyperbolicChirpFreq_apply]; norm_num

/-- At the terminal benchmark time $t = 15$ s, the hyperbolic chirp instantaneous frequency equals
$404000 / 446 = 202000 / 223$ Hz ($\approx 905.83$ Hz). -/
theorem hyperbolicChirpFreq_fifteen : hyperbolicChirpFreq 15 = 202000 / 223 := by
  rw [hyperbolicChirpFreq_apply]; norm_num

/-- For every non-negative time $t \ge 0$, the hyperbolic chirp instantaneous frequency $f_c(t)$
is strictly positive. -/
theorem hyperbolicChirpFreq_pos {t : ℝ} (ht : 0 ≤ t) : 0 < hyperbolicChirpFreq t := by
  rw [hyperbolicChirpFreq_apply]; positivity

/-- The hyperbolic chirp instantaneous frequency $f_c(t)$ is strictly decreasing on
$[0, \infty)$. -/
theorem strictAntiOn_hyperbolicChirpFreq :
    StrictAntiOn hyperbolicChirpFreq (Set.Ici (0 : ℝ)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [Set.mem_Ici] at ht₁ ht₂
  rw [hyperbolicChirpFreq_apply, hyperbolicChirpFreq_apply]
  have h1 : 0 < 1 + (23 / 101 : ℝ) * t₁ := by positivity
  have h2 : 1 + (23 / 101 : ℝ) * t₁ < 1 + (23 / 101 : ℝ) * t₂ := by linarith
  exact div_lt_div_of_pos_left (by norm_num) h1 h2

/-! ### Non-Vacuity Witness -/

/-- Joint non-vacuity witness for Sections V-B, V-C, and VI on a concrete non-degenerate
2-state, 2-frame configuration ($s_{\max} = 1$, $M = 2$, $H = 2$, $N = 4$, uniform initial prior,
`trellisKernel 1`, uniform candidate tapers, trellis posterior sequence `μ`, and positive affine
signal $x[n] = n + 1$), verifying posterior mix-loss dominance, exact overlap-add reconstruction,
and zero normalized reconstruction error. -/
theorem synthesis_nonvacuous :
    let s_max : ℕ := 1
    let M : ℕ := 2
    let H : ℕ := 2
    let N : ℕ := 4
    let π₀ : Fin (s_max + 1) → ℝ := uniformInitialPrior s_max
    let K : Matrix (Fin (s_max + 1)) (Fin (s_max + 1)) ℝ := trellisKernel s_max
    let d : Fin M → Fin (s_max + 1) → ℝ := fun m s ↦ ((m.1 : ℝ) + 1) * ((s.1 : ℝ) + 1)
    let w : Fin (s_max + 1) → Fin N → ℝ := fun s ↦ uniformTaper N (windowSupport H s.1)
    let μ : Fin M → Fin (s_max + 1) → ℝ := trellisPosteriorSeq K π₀ 1 d
    let x : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    ProbabilityTheory.IsStochasticMatrix K ∧
    ProbabilityTheory.IsProbDist π₀ ∧
    (∀ s, IsCandidateTaper N (windowSupport H s.1) (w s)) ∧
    (∀ m s, 0 ≤ μ m s) ∧
    (∀ m, ∑ s : Fin (s_max + 1), μ m s = 1) ∧
    (∀ m : Fin M,
      posteriorExpectedLoss (trellisPriorSeq K π₀ 1 d m.1) 1 (d m) ≤
        frameMixLoss (trellisPriorSeq K π₀ 1 d m.1) 1 (d m)) ∧
    (∀ n < M * H, overlapAddSynthesis H N (fun m ↦ effectiveWindow (μ m) w) x n = x n) ∧
    normalizedReconstructionError (M * H) x
      (overlapAddSynthesis H N (fun m ↦ effectiveWindow (μ m) w) x) = 0 := by
  intro s_max M H N π₀ K d w μ x
  have hK : ProbabilityTheory.IsStochasticMatrix K := isStochasticMatrix_trellisKernel s_max
  have hπ₀ : ProbabilityTheory.IsProbDist π₀ := isProbDist_uniformInitialPrior s_max
  have hw : ∀ s : Fin (s_max + 1), IsCandidateTaper N (windowSupport H s.1) (w s) := fun s ↦ by
    have hL : 0 < windowSupport H s.1 := windowSupport_pos (by decide : 0 < H) s.1
    have hLN : windowSupport H s.1 ≤ N := by
      have hs : s.1 ≤ 1 := Nat.lt_succ_iff.mp s.2
      rw [windowSupport_apply]
      dsimp only [H, N]
      omega
    exact isCandidateTaper_uniformTaper hL hLN
  have hμ_nonneg : ∀ (m : Fin M) (s : Fin (s_max + 1)), 0 ≤ μ m s := fun m s ↦
    (ProbabilityTheory.isProbDist_forwardPosteriorSeq hK hπ₀ 1 d m.1).nonneg s
  have hμ_sum : ∀ m : Fin M, ∑ s : Fin (s_max + 1), μ m s = 1 := fun m ↦
    (ProbabilityTheory.isProbDist_forwardPosteriorSeq hK hπ₀ 1 d m.1).sum_eq_one
  have hdom : ∀ m : Fin M,
      posteriorExpectedLoss (trellisPriorSeq K π₀ 1 d m.1) 1 (d m) ≤
        frameMixLoss (trellisPriorSeq K π₀ 1 d m.1) 1 (d m) := fun m ↦
    posteriorExpectedLoss_le_frameMixLoss
      (ProbabilityTheory.isProbDist_forwardPriorSeq hK hπ₀ 1 d m.1) zero_lt_one (d m)
  have hrec : ∀ n < M * H,
      overlapAddSynthesis H N (fun m ↦ effectiveWindow (μ m) w) x n = x n := fun _ hn ↦
    overlapAddSynthesis_effectiveWindow_eq (by decide : 0 < H) (by decide : H ≤ N)
      hμ_nonneg hμ_sum hw x hn
  have herr : normalizedReconstructionError (M * H) x
      (overlapAddSynthesis H N (fun m ↦ effectiveWindow (μ m) w) x) = 0 :=
    normalizedReconstructionError_overlapAddSynthesis_eq_zero (by decide : 0 < H)
      (by decide : H ≤ N) hμ_nonneg hμ_sum hw x
  exact ⟨hK, hπ₀, hw, hμ_nonneg, hμ_sum, hdom, hrec, herr⟩

attribute [nolint defsWithUnderscore]
  compositeSpectrum effectiveWindow stationaryPhaseFunc stationaryPhaseIntegral frameMixLoss
  posteriorExpectedLoss discreteKL trellisTheorem4CounterexampleLoss extendFrameToTime
  sampleEnvelope prenormalizedSignal companionSynthesisSpectrum recoveredCompanionFrame
  overlapAddSynthesis normalizedReconstructionError hyperbolicChirpFreq

end Papers.arxiv_2610_37795
