module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leighton P. Barnes and Alex Dytso,
   "Sub-Gaussian Concentration and Entropic Normality of the Maximum Likelihood Estimator",
   arXiv:2605.07107v4, https://arxiv.org/abs/2605.07107v4.
   Original paper copyright (c) 2026 the author(s), licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
public import Papers.arxiv_2605_07107.Defs
public import Papers.arxiv_2605_07107.KLBounds

import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Entropic Central Limit Theorem for the Smoothed and Unsmoothed Maximum Likelihood Estimator

Formalizes the characteristic-function Taylor expansion, low- and high-frequency Fourier $L^2$
convergence, Ornstein–Uhlenbeck Gaussian smoothing bounds, the three-limit relative-entropy
convergence master theorem ($n \to \infty$, $M \to \infty$, $T \to \infty$), Theorem 2
(`\label{thm1}`, entropic normality of the Gaussian-smoothed estimator $\widetilde{Z}_n$), and
Corollary 1 (`\label{prop:without_smooth}`, unsmoothed entropic central limit theorem under either
uniformly bounded Fisher information or uniformly bounded density derivative) from Sections III,
IV-B, and IV-C of Barnes and Dytso (`arXiv:2605.07107v4`).

## Main declarations

* `Papers.arxiv_2605_07107.densityCharFun_eq_charFun_withDensity`,
  `Papers.arxiv_2605_07107.norm_densityCharFun_le_one`,
  `Papers.arxiv_2605_07107.norm_densityCharFun_sub_taylor_sum_le`,
  `Papers.arxiv_2605_07107.densityCharFun_stdNormalPDF`,
  `Papers.arxiv_2605_07107.norm_densityCharFun_stdNormalPDF`,
  `Papers.arxiv_2605_07107.tendsto_densityCharFun_of_moments`,
  `Papers.arxiv_2605_07107.tendsto_setIntegral_Icc_norm_densityCharFun_sub_sq_zero`,
  `Papers.arxiv_2605_07107.tendsto_setIntegral_Icc_norm_densityCharFun_sub_sq_zero_of_moments`:
  bridge between `densityCharFun` and `MeasureTheory.charFun`, characteristic-function Taylor
  expansion, standard normal characteristic function evaluation, and
  low-frequency $L^2([-M, M])$ convergence from moment convergence.
* `Papers.arxiv_2605_07107.smoothedDensity_eq_gaussianSmoothedPDF`,
  `Papers.arxiv_2605_07107.withDensity_smoothedDensity_eq_conv_gaussianReal`,
  `Papers.arxiv_2605_07107.isProbabilityDensity_smoothedDensity`,
  `Papers.arxiv_2605_07107.memLp_smoothedDensity_two`,
  `Papers.arxiv_2605_07107.densityCharFun_smoothedDensity`,
  `Papers.arxiv_2605_07107.norm_densityCharFun_smoothedDensity_le`,
  `Papers.arxiv_2605_07107.setIntegral_Ici_norm_densityCharFun_smoothedDensity_sub_sq_le`,
  `Papers.arxiv_2605_07107.tendsto_four_mul_setIntegral_Ici_exp_zero`:
  Ornstein–Uhlenbeck convolution representation of `smoothedDensity`, $L^1 \cap L^2$ regularity,
  characteristic-function factorization, and uniform Gaussian high-frequency tail decay.
* `Papers.arxiv_2605_07107.densityKLDiv_stdNormalPDF_nonneg`,
  `Papers.arxiv_2605_07107.tendsto_densityKLDiv_stdNormalPDF_zero_of_fourier_and_tails`,
  `Papers.arxiv_2605_07107.tendsto_densityKLDiv_smoothedDensity_stdNormalPDF_zero`,
  `Papers.arxiv_2605_07107.tendsto_densityKLDiv_smoothedDensity_stdNormalPDF_zero_of_moments`:
  nonnegativity of relative entropy $D(q \| \phi)$, the three-limit master theorem
  ($n \to \infty$, $M \to \infty$, $T \to \infty$), and Theorem 2.
* Corollary 1 (`\label{prop:without_smooth}`, in `Papers.arxiv_2605_07107`):
  `tendsto_densityKLDiv_stdNormalPDF_zero_of_hasUniformBoundedDensityDeriv`,
  `tendsto_densityKLDiv_stdNormalPDF_zero_of_hasUniformBoundedFisherInfo`,
  `tendsto_densityKLDiv_stdNormalPDF_zero_of_hasSmoothNormalizedDensity`,
  `tendsto_densityKLDiv_stdNormalPDF_zero_of_hasSmoothNormalizedDensity_of_moments` — removing the
  Gaussian smoothing under either uniform Fisher-information or uniform density-derivative bounds.

## Source correspondence

All declarations below live in `Papers.arxiv_2605_07107`:

* Section III (`ITW_v3_extended.tex`, lines 461–498):
  * Theorem 2:
    `tendsto_densityKLDiv_smoothedDensity_stdNormalPDF_zero`,
    `tendsto_densityKLDiv_smoothedDensity_stdNormalPDF_zero_of_moments`.
  * Corollary 1:
    `tendsto_densityKLDiv_stdNormalPDF_zero_of_hasSmoothNormalizedDensity`,
    `tendsto_densityKLDiv_stdNormalPDF_zero_of_hasSmoothNormalizedDensity_of_moments`.
* Section IV-B (`ITW_v3_extended.tex`, lines 636–721):
  * Characteristic function Taylor expansion (`\label{eq:taylor_exp}`, lines 658–672):
    `densityCharFun_eq_charFun_withDensity`,
    `norm_densityCharFun_sub_taylor_sum_le`,
    `tendsto_densityCharFun_of_moments`,
    `tendsto_setIntegral_Icc_norm_densityCharFun_sub_sq_zero`,
    `tendsto_setIntegral_Icc_norm_densityCharFun_sub_sq_zero_of_moments`.
  * Smoothed density and high-frequency Fourier tail (`\label{Eq:Bound_on_diff}`, lines 691–720):
    `isProbabilityDensity_smoothedDensity`,
    `densityCharFun_smoothedDensity`,
    `norm_densityCharFun_smoothedDensity_le`,
    `setIntegral_Ici_norm_densityCharFun_smoothedDensity_sub_sq_le`,
    `tendsto_four_mul_setIntegral_Ici_exp_zero`,
    `tendsto_densityKLDiv_stdNormalPDF_zero_of_fourier_and_tails`.
* Section IV-C (`ITW_v3_extended.tex`, lines 723–766):
  `tendsto_densityKLDiv_stdNormalPDF_zero_of_hasUniformBoundedFisherInfo`,
  `tendsto_densityKLDiv_stdNormalPDF_zero_of_hasUniformBoundedDensityDeriv`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_07107

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology FourierTransform

/-! ### 1. Characteristic Function Bridge, Taylor Expansion, and Low-Frequency $L^2$ Convergence -/

private lemma aemeasurable_ofReal_of_isProbabilityDensity {p : ℝ → ℝ}
    (hp : IsProbabilityDensity p) : AEMeasurable (fun z ↦ ENNReal.ofReal (p z)) volume := by
  rw [isProbabilityDensity_iff] at hp; exact hp.2.1.aemeasurable.ennreal_ofReal

private lemma integral_withDensity_of_isProbabilityDensity {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ → ℝ}
    (hp : IsProbabilityDensity p) (g : ℝ → E) :
    ∫ z, g z ∂(volume.withDensity (fun z ↦ ENNReal.ofReal (p z))) = ∫ z, p z • g z := by
  have hm := aemeasurable_ofReal_of_isProbabilityDensity hp
  rw [isProbabilityDensity_iff] at hp
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [ENNReal.toReal_ofReal (hp.1 z)])

/-- For any probability density $p$, integrating a real-valued function $g$ against the measure
`volume.withDensity (ofReal ∘ p)` equals the Lebesgue integral $\int_{\mathbb{R}} g(z) p(z)\,dz$.
-/
theorem integral_real_withDensity_of_isProbabilityDensity {p : ℝ → ℝ}
    (hp : IsProbabilityDensity p) (g : ℝ → ℝ) :
    ∫ z, g z ∂(volume.withDensity (fun z ↦ ENNReal.ofReal (p z))) = ∫ z, g z * p z := by
  rw [integral_withDensity_of_isProbabilityDensity hp g]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [smul_eq_mul, mul_comm])

/-- For any probability density $p$, a real-valued function $g$ is integrable against
`volume.withDensity (ofReal ∘ p)` if and only if $z \mapsto g(z) p(z)$ is Lebesgue integrable. -/
theorem integrable_real_withDensity_iff_of_isProbabilityDensity {p : ℝ → ℝ}
    (hp : IsProbabilityDensity p) (g : ℝ → ℝ) :
    Integrable g (volume.withDensity (fun z ↦ ENNReal.ofReal (p z))) ↔
      Integrable (fun z ↦ g z * p z) volume := by
  have hm := aemeasurable_ofReal_of_isProbabilityDensity hp
  rw [isProbabilityDensity_iff] at hp
  rw [integrable_withDensity_iff_integrable_smul₀' hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (ae_of_all _ fun z ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hp.1 z), smul_eq_mul, mul_comm])

/-- For any probability density $p$ and frequency $\omega \in \mathbb{R}$, the Fourier-analytic
characteristic function `densityCharFun p ω` coincides with the measure-theoretic characteristic
function `charFun (volume.withDensity (ofReal ∘ p)) (-2 * π * ω)`. -/
theorem densityCharFun_eq_charFun_withDensity {p : ℝ → ℝ}
    (hp : IsProbabilityDensity p) (ω : ℝ) :
    densityCharFun p ω =
      charFun (volume.withDensity (fun z ↦ ENNReal.ofReal (p z))) (-2 * Real.pi * ω) := by
  rw [densityCharFun_eq_integral, charFun_apply_real,
    integral_withDensity_of_isProbabilityDensity hp]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only; rw [Complex.real_smul, mul_comm (p z : ℂ)]; congr 2; push_cast; ring

/-- For any probability density $p$ and frequency $\omega \in \mathbb{R}$,
$\|\widehat{p}(\omega)\| \le 1$. -/
theorem norm_densityCharFun_le_one {p : ℝ → ℝ}
    (hp : IsProbabilityDensity p) (ω : ℝ) : ‖densityCharFun p ω‖ ≤ 1 := by
  have _ := isProbabilityMeasure_withDensity_of_isProbabilityDensity hp
  rw [densityCharFun_eq_charFun_withDensity hp ω]; exact norm_charFun_le_one (-2 * Real.pi * ω)

/-- Finite-order Taylor remainder bound for `densityCharFun`: if $p$ is
a probability density with finite $(m + 1)$-st absolute moment
$\int_{\mathbb{R}} |z|^{m+1} p(z)\,dz$, then for every $\omega \in \mathbb{R}$,
$$\left\|\widehat{p}(\omega) - \sum_{k=0}^m \frac{(-2\pi i \omega)^k}{k!}
  \int_{\mathbb{R}} z^k p(z)\,dz\right\|
  \le \frac{(2\pi|\omega|)^{m+1}}{(m+1)!} \int_{\mathbb{R}} |z|^{m+1} p(z)\,dz.$$ -/
theorem norm_densityCharFun_sub_taylor_sum_le {p : ℝ → ℝ}
    (hp : IsProbabilityDensity p) (m : ℕ) (ω : ℝ)
    (hmom : Integrable (fun z ↦ |z| ^ (m + 1) * p z) volume) :
    ‖densityCharFun p ω -
        ∑ k ∈ Finset.range (m + 1),
          ((-2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) ^ k / (k.factorial : ℂ)) *
            ((∫ z : ℝ, z ^ k * p z : ℝ) : ℂ)‖ ≤
      (2 * Real.pi * |ω|) ^ (m + 1) / ((m + 1).factorial : ℝ) *
        ∫ z : ℝ, |z| ^ (m + 1) * p z := by
  set μ := volume.withDensity (fun z ↦ ENNReal.ofReal (p z))
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_withDensity_of_isProbabilityDensity hp
  have hμ_int : Integrable (fun z : ℝ ↦ |z| ^ (m + 1)) μ :=
    (integrable_real_withDensity_iff_of_isProbabilityDensity hp _).mpr hmom
  have hpoly_eq : ProbabilityTheory.charFunTaylorPoly μ m (-2 * Real.pi * ω) =
      ∑ k ∈ Finset.range (m + 1),
        ((-2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) ^ k / (k.factorial : ℂ)) *
          ((∫ z : ℝ, z ^ k * p z : ℝ) : ℂ) := by
    rw [ProbabilityTheory.charFunTaylorPoly_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_real_withDensity_of_isProbabilityDensity hp (fun z : ℝ ↦ z ^ k)]
    congr 2; push_cast; ring
  rw [densityCharFun_eq_charFun_withDensity hp ω, ← hpoly_eq]
  have hrem := ProbabilityTheory.norm_charFun_sub_charFunTaylorPoly_le hμ_int (-2 * Real.pi * ω)
  refine hrem.trans_eq ?_
  rw [integral_real_withDensity_of_isProbabilityDensity hp (fun z : ℝ ↦ |z| ^ (m + 1))]
  have habs : |-2 * Real.pi * ω| = 2 * Real.pi * |ω| := by
    rw [show -2 * Real.pi * ω = -(2 * Real.pi * ω) by ring, abs_neg, abs_mul,
      abs_of_pos Real.two_pi_pos]
  rw [habs]

/-- The measure `volume.withDensity (ofReal ∘ stdNormalPDF)` equals the standard Gaussian measure
`gaussianReal 0 1`. -/
theorem withDensity_stdNormalPDF_eq_gaussianReal :
    volume.withDensity (fun z ↦ ENNReal.ofReal (stdNormalPDF z)) = gaussianReal 0 1 := by
  rw [gaussianReal_of_var_ne_zero 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
  exact withDensity_congr_ae (ae_of_all _ fun z ↦ by
    dsimp only; rw [stdNormalPDF_apply, ProbabilityTheory.gaussianPDF])

/-- Closed-form evaluation of the characteristic function of the standard normal density:
$\widehat{\phi}(\omega) = \exp(-2\pi^2 \omega^2)$ in $\mathbb{C}$. -/
theorem densityCharFun_stdNormalPDF (ω : ℝ) :
    densityCharFun stdNormalPDF ω = Complex.exp (-(2 * (Real.pi : ℂ) ^ 2 * (ω : ℂ) ^ 2)) := by
  rw [densityCharFun_eq_charFun_withDensity isProbabilityDensity_stdNormalPDF ω,
    withDensity_stdNormalPDF_eq_gaussianReal, charFun_gaussianReal]
  congr 1; push_cast; ring

/-- Real-exponential coercion form of `densityCharFun stdNormalPDF ω`. -/
theorem densityCharFun_stdNormalPDF_eq_ofReal (ω : ℝ) :
    densityCharFun stdNormalPDF ω = ((Real.exp (-2 * Real.pi ^ 2 * ω ^ 2) : ℝ) : ℂ) := by
  rw [densityCharFun_stdNormalPDF, Complex.ofReal_exp]; congr 1; push_cast; ring

/-- The modulus of the standard normal characteristic function is
$\|\widehat{\phi}(\omega)\| = \exp(-2\pi^2 \omega^2)$. -/
theorem norm_densityCharFun_stdNormalPDF (ω : ℝ) :
    ‖densityCharFun stdNormalPDF ω‖ = Real.exp (-2 * Real.pi ^ 2 * ω ^ 2) := by
  rw [densityCharFun_stdNormalPDF_eq_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _)]

/-- Pointwise convergence of characteristic functions
$\widehat{p}_n(\omega) \to \widehat{\phi}(\omega)$ from raw moment convergence
$\int z^k p_n(z)\,dz \to \int z^k \phi(z)\,dz$ for all $k \in \mathbb{N}$. -/
theorem tendsto_densityCharFun_of_moments {p : ℕ → ℝ → ℝ}
    (hp : ∀ n, IsProbabilityDensity (p n))
    (hp_int : ∀ k : ℕ, ∀ᶠ n in atTop, Integrable (fun z ↦ z ^ k * p n z) volume)
    (hmom : ∀ k : ℕ, Tendsto (fun n ↦ ∫ z, z ^ k * p n z) atTop
      (𝓝 (∫ z, z ^ k * stdNormalPDF z)))
    (ω : ℝ) :
    Tendsto (fun n ↦ densityCharFun (p n) ω) atTop (𝓝 (densityCharFun stdNormalPDF ω)) := by
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ⟨volume.withDensity (fun z ↦ ENNReal.ofReal (p n z)),
      isProbabilityMeasure_withDensity_of_isProbabilityDensity (hp n)⟩
  let ν : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have hν_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hLp := memLp_id_gaussianReal' (μ := 0) (v := (1 : ℝ≥0)) (k : ℝ≥0∞)
        (ENNReal.natCast_ne_top k)
      exact ((hLp.norm_rpow (Nat.cast_ne_zero.mpr hk)
        (ENNReal.natCast_ne_top k)).integrable le_rfl).mono' (by fun_prop) (ae_of_all _ fun _ ↦ by
          simp [Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast])
  have hμ_int : ∀ k : ℕ, ∀ᶠ n in atTop, Integrable (fun x : ℝ ↦ x ^ k) (μs n : Measure ℝ) :=
    fun k ↦ (hp_int k).mono fun n hn ↦
      (integrable_real_withDensity_iff_of_isProbabilityDensity (hp n) _).mpr hn
  have hmom' : ∀ k : ℕ, Tendsto (fun n ↦ ∫ x : ℝ, x ^ k ∂(μs n : Measure ℝ)) atTop
      (𝓝 (∫ x : ℝ, x ^ k ∂(ν : Measure ℝ))) := fun k ↦ by
    have hν_eq : ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ) = ∫ z, z ^ k * stdNormalPDF z := by
      change ∫ x : ℝ, x ^ k ∂gaussianReal 0 1 = _
      rw [← withDensity_stdNormalPDF_eq_gaussianReal,
        integral_real_withDensity_of_isProbabilityDensity isProbabilityDensity_stdNormalPDF]
    rw [hν_eq]
    exact (hmom k).congr fun n ↦
      (integral_real_withDensity_of_isProbabilityDensity (hp n) _).symm
  have hcf := MeasureTheory.ProbabilityMeasure.tendsto_charFun_of_moments hν_int hμ_int hmom'
    (ProbabilityTheory.tendsto_even_moment_div_factorial_gaussianReal 0 1) (-2 * Real.pi * ω)
  have hlim_eq : charFun (ν : Measure ℝ) (-2 * Real.pi * ω) = densityCharFun stdNormalPDF ω := by
    change charFun (gaussianReal 0 1) (-2 * Real.pi * ω) = _
    rw [← withDensity_stdNormalPDF_eq_gaussianReal,
      ← densityCharFun_eq_charFun_withDensity isProbabilityDensity_stdNormalPDF ω]
  rw [hlim_eq] at hcf
  exact hcf.congr fun n ↦ (densityCharFun_eq_charFun_withDensity (hp n) ω).symm

/-- Low-frequency $L^2([-M, M])$ convergence of characteristic functions: if $p_n$ is a sequence
of probability densities such that $\widehat{p}_n(\omega) \to \widehat{\phi}(\omega)$ for all
$\omega \in [-M, M]$, then
$\lim_{n \to \infty} \int_{-M}^M \|\widehat{p}_n(\omega) - \widehat{\phi}(\omega)\|^2 = 0$. -/
theorem tendsto_setIntegral_Icc_norm_densityCharFun_sub_sq_zero {p : ℕ → ℝ → ℝ}
    (hp : ∀ n, IsProbabilityDensity (p n)) {M : ℝ}
    (hcf : ∀ ω ∈ Set.Icc (-M) M,
      Tendsto (fun n ↦ densityCharFun (p n) ω) atTop (𝓝 (densityCharFun stdNormalPDF ω))) :
    Tendsto (fun n ↦ ∫ ω in Set.Icc (-M) M,
      ‖densityCharFun (p n) ω - densityCharFun stdNormalPDF ω‖ ^ 2) atTop (𝓝 0) := by
  have hφ_cont : Continuous (densityCharFun stdNormalPDF) := by
    rw [densityCharFun_def]; exact isProbabilityDensity_stdNormalPDF.2.1.ofReal.continuous_fourier
  have hp_cont (n : ℕ) : Continuous (densityCharFun (p n)) := by
    rw [densityCharFun_def]
    exact ((isProbabilityDensity_iff (p n)).mp (hp n)).2.1.ofReal.continuous_fourier
  have hlim := tendsto_integral_of_dominated_convergence
    (F := fun n ω ↦ ‖densityCharFun (p n) ω - densityCharFun stdNormalPDF ω‖ ^ 2)
    (f := fun _ ↦ (0 : ℝ)) (bound := fun _ ↦ (4 : ℝ)) (μ := volume.restrict (Set.Icc (-M) M))
    (fun n ↦ (((hp_cont n).sub hφ_cont).norm.pow 2).aestronglyMeasurable)
    (integrable_const (4 : ℝ))
    (fun n ↦ ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : ‖densityCharFun (p n) ω - densityCharFun stdNormalPDF ω‖ ≤ 2 := by
        linarith [norm_sub_le (densityCharFun (p n) ω) (densityCharFun stdNormalPDF ω),
          norm_densityCharFun_le_one (hp n) ω,
          norm_densityCharFun_le_one isProbabilityDensity_stdNormalPDF ω]
      nlinarith [norm_nonneg (densityCharFun (p n) ω - densityCharFun stdNormalPDF ω)])
    ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun ω hω ↦ by
      simpa using (((hcf ω hω).sub_const (densityCharFun stdNormalPDF ω)).norm).pow 2))
  simpa using hlim

/-- Low-frequency $L^2([-M, M])$ characteristic-function convergence from raw moment convergence
(`ITW_v3_extended.tex`, equation (75), line 671). -/
theorem tendsto_setIntegral_Icc_norm_densityCharFun_sub_sq_zero_of_moments {p : ℕ → ℝ → ℝ}
    (hp : ∀ n, IsProbabilityDensity (p n))
    (hp_int : ∀ k : ℕ, ∀ᶠ n in atTop, Integrable (fun z ↦ z ^ k * p n z) volume)
    (hmom : ∀ k : ℕ, Tendsto (fun n ↦ ∫ z, z ^ k * p n z) atTop
      (𝓝 (∫ z, z ^ k * stdNormalPDF z)))
    (M : ℝ) :
    Tendsto
      (fun n ↦ ∫ ω in Set.Icc (-M) M,
        ‖densityCharFun (p n) ω - densityCharFun stdNormalPDF ω‖ ^ 2)
      atTop (𝓝 0) :=
  tendsto_setIntegral_Icc_norm_densityCharFun_sub_sq_zero hp fun ω _ ↦
    tendsto_densityCharFun_of_moments hp hp_int hmom ω

/-! ### 2. Smoothed Density Properties and High-Frequency Characteristic Function Tail Bound -/

/-- For $\varepsilon \in (0, 1)$ and any probability density $p_n$, `smoothedDensity ε p_n`
coincides with `ProbabilityTheory.gaussianSmoothedPDF` of the scaled pushforward measure
`((volume.withDensity (ofReal ∘ p_n)).map (z ↦ √(1 - ε) * z))` at variance $\varepsilon$. -/
theorem smoothedDensity_eq_gaussianSmoothedPDF {ε : ℝ} {p_n : ℝ → ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hp : IsProbabilityDensity p_n) (z : ℝ) :
    smoothedDensity ε p_n z =
      ProbabilityTheory.gaussianSmoothedPDF
        ((volume.withDensity (fun u ↦ ENNReal.ofReal (p_n u))).map
          (fun u ↦ Real.sqrt (1 - ε) * u)) ε z := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
  have hsqrt1ε : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr h1ε
  have hsqrtε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε₀
  set P := volume.withDensity (fun u ↦ ENNReal.ofReal (p_n u))
  set a := Real.sqrt (1 - ε)
  have hkernel (w : ℝ) :
      gaussianPDFReal w ε.toNNReal z =
        (Real.sqrt ε)⁻¹ * stdNormalPDF ((z - w) / Real.sqrt ε) := by
    rw [ProbabilityTheory.gaussianPDFReal_toNNReal_of_pos hε₀ w z, stdNormalPDF_apply,
      ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [← mul_assoc, ← mul_inv, ← Real.sqrt_mul hε₀.le, mul_comm ε (2 * Real.pi),
      div_pow, Real.sq_sqrt hε₀.le]
    ring_nf
  rw [ProbabilityTheory.gaussianSmoothedPDF_def,
    integral_map (by fun_prop) (by simp only [gaussianPDFReal_def]; fun_prop),
    integral_real_withDensity_of_isProbabilityDensity hp]
  simp_rw [hkernel]
  have hpull :
      (∫ u : ℝ, (Real.sqrt ε)⁻¹ * stdNormalPDF ((z - a * u) / Real.sqrt ε) * p_n u) =
        (Real.sqrt ε)⁻¹ * ∫ u : ℝ, p_n u * stdNormalPDF ((z - a * u) / Real.sqrt ε) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only; ring)
  rw [hpull]
  have hdiv := Measure.integral_comp_div
    (fun u : ℝ ↦ p_n u * stdNormalPDF ((z - a * u) / Real.sqrt ε)) a
  simp only [abs_of_pos hsqrt1ε, smul_eq_mul, mul_div_cancel₀ _ hsqrt1ε.ne'] at hdiv
  have hdiv' :
      (∫ u : ℝ, p_n u * stdNormalPDF ((z - a * u) / Real.sqrt ε)) =
        a⁻¹ * ∫ y : ℝ, p_n (y / a) * stdNormalPDF ((z - y) / Real.sqrt ε) := by
    rw [hdiv, inv_mul_cancel_left₀ hsqrt1ε.ne']
  have hsub := integral_sub_left_eq_self
    (fun y : ℝ ↦ p_n (y / a) * stdNormalPDF ((z - y) / Real.sqrt ε)) volume z
  simp only [sub_sub_cancel] at hsub
  rw [hdiv', ← hsub, smoothedDensity_def, Real.sqrt_mul hε₀.le, mul_inv]
  ring

/-- The measure `volume.withDensity (ofReal ∘ smoothedDensity ε p_n)` equals the Ornstein–Uhlenbeck
Gaussian convolution `((volume.withDensity (ofReal ∘ p_n)).map (z ↦ √(1 - ε) * z)) ∗ N(0, ε)`. -/
theorem withDensity_smoothedDensity_eq_conv_gaussianReal {ε : ℝ} {p_n : ℝ → ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hp : IsProbabilityDensity p_n) :
    volume.withDensity (fun z ↦ ENNReal.ofReal (smoothedDensity ε p_n z)) =
      ((volume.withDensity (fun z ↦ ENNReal.ofReal (p_n z))).map
        (fun z ↦ Real.sqrt (1 - ε) * z)) ∗ gaussianReal 0 ε.toNNReal := by
  set P := volume.withDensity (fun z ↦ ENNReal.ofReal (p_n z))
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_withDensity_of_isProbabilityDensity hp
  set Q := P.map (fun z ↦ Real.sqrt (1 - ε) * z)
  have _ : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [InformationTheory.conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF (P := Q) hε₀]
  exact withDensity_congr_ae (ae_of_all _ fun z ↦ by
    dsimp only
    rw [smoothedDensity_eq_gaussianSmoothedPDF hε₀ hε₁ hp z])

/-- For $\varepsilon \in (0, 1)$ and any probability density $p_n$, `smoothedDensity ε p_n` is
strictly positive everywhere on $\mathbb{R}$. -/
theorem smoothedDensity_pos {ε : ℝ} {p_n : ℝ → ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hp : IsProbabilityDensity p_n) (z : ℝ) :
    0 < smoothedDensity ε p_n z := by
  set P := volume.withDensity (fun u ↦ ENNReal.ofReal (p_n u))
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_withDensity_of_isProbabilityDensity hp
  set Q := P.map (fun u ↦ Real.sqrt (1 - ε) * u)
  have _ : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [smoothedDensity_eq_gaussianSmoothedPDF hε₀ hε₁ hp z]
  exact ProbabilityTheory.gaussianSmoothedPDF_pos Q hε₀ z

/-- For $\varepsilon \in (0, 1)$ and any probability density $p_n$, `smoothedDensity ε p_n` is
nonnegative everywhere on $\mathbb{R}$. -/
theorem smoothedDensity_nonneg {ε : ℝ} {p_n : ℝ → ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hp : IsProbabilityDensity p_n) (z : ℝ) :
    0 ≤ smoothedDensity ε p_n z :=
  (smoothedDensity_pos hε₀ hε₁ hp z).le

/-- For $\varepsilon \in (0, 1)$ and any probability density $p_n$, `smoothedDensity ε p_n` is
a probability density on $\mathbb{R}$. -/
theorem isProbabilityDensity_smoothedDensity {ε : ℝ} {p_n : ℝ → ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hp : IsProbabilityDensity p_n) :
    IsProbabilityDensity (smoothedDensity ε p_n) := by
  set P := volume.withDensity (fun u ↦ ENNReal.ofReal (p_n u))
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_withDensity_of_isProbabilityDensity hp
  set Q := P.map (fun u ↦ Real.sqrt (1 - ε) * u)
  have _ : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hfun : smoothedDensity ε p_n = ProbabilityTheory.gaussianSmoothedPDF Q ε :=
    funext (smoothedDensity_eq_gaussianSmoothedPDF hε₀ hε₁ hp)
  rw [isProbabilityDensity_iff, hfun]
  exact ⟨fun z ↦ (ProbabilityTheory.gaussianSmoothedPDF_pos Q hε₀ z).le,
    ProbabilityTheory.integrable_gaussianSmoothedPDF Q hε₀,
    ProbabilityTheory.integral_gaussianSmoothedPDF_eq_one Q hε₀⟩

/-- For $\varepsilon \in (0, 1)$ and any probability density $p_n$, `smoothedDensity ε p_n`
belongs to $L^2(\mathbb{R})$. -/
theorem memLp_smoothedDensity_two {ε : ℝ} {p_n : ℝ → ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hp : IsProbabilityDensity p_n) :
    MemLp (smoothedDensity ε p_n) 2 volume := by
  have hsm := (isProbabilityDensity_iff _).mp (isProbabilityDensity_smoothedDensity hε₀ hε₁ hp)
  rw [memLp_two_iff_integrable_sq hsm.2.1.aestronglyMeasurable]
  refine (hsm.2.1.const_mul (Real.sqrt (2 * Real.pi * ε))⁻¹).mono'
    (hsm.2.1.aestronglyMeasurable.pow 2) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (smoothedDensity_le_inv_sqrt_two_pi_mul hε₀ hε₁ hp z) (hsm.1 z)

/-- Characteristic function factorization for the Gaussian-smoothed density (`ITW_v3_extended.tex`,
line 714): for $\varepsilon \in (0, 1)$ and any probability density $p_n$,
$$\widehat{\widetilde{p}}_n(\omega) =
  \widehat{p}_n(\sqrt{1 - \varepsilon}\,\omega)\,\widehat{\phi}(\sqrt{\varepsilon}\,\omega).$$ -/
theorem densityCharFun_smoothedDensity {ε : ℝ} {p_n : ℝ → ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hp : IsProbabilityDensity p_n) (ω : ℝ) :
    densityCharFun (smoothedDensity ε p_n) ω =
      densityCharFun p_n (Real.sqrt (1 - ε) * ω) *
        densityCharFun stdNormalPDF (Real.sqrt ε * ω) := by
  have hsm := isProbabilityDensity_smoothedDensity hε₀ hε₁ hp
  set P := volume.withDensity (fun z ↦ ENNReal.ofReal (p_n z))
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_withDensity_of_isProbabilityDensity hp
  set a := Real.sqrt (1 - ε)
  set Q := P.map (fun z ↦ a * z)
  have _ : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [densityCharFun_eq_charFun_withDensity hsm ω,
    withDensity_smoothedDensity_eq_conv_gaussianReal hε₀ hε₁ hp, charFun_conv]
  congr 1
  · rw [densityCharFun_eq_charFun_withDensity hp (a * ω), charFun_apply_real, charFun_apply_real,
      integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    congr 1
    push_cast
    ring
  · rw [charFun_gaussianReal, densityCharFun_stdNormalPDF_eq_ofReal, Complex.ofReal_exp]
    congr 1
    simp only [Complex.ofReal_zero, Real.coe_toNNReal _ hε₀.le, mul_pow, Real.sq_sqrt hε₀.le]
    push_cast
    ring

/-- Pointwise modulus bound on the smoothed characteristic function (`ITW_v3_extended.tex`,
line 714):
$\|\widehat{\widetilde{p}}_n(\omega)\| \le \|\widehat{\phi}(\sqrt{\varepsilon}\,\omega)\|$. -/
theorem norm_densityCharFun_smoothedDensity_le_norm_stdNormalPDF {ε : ℝ} {p_n : ℝ → ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hp : IsProbabilityDensity p_n) (ω : ℝ) :
    ‖densityCharFun (smoothedDensity ε p_n) ω‖ ≤
      ‖densityCharFun stdNormalPDF (Real.sqrt ε * ω)‖ := by
  rw [densityCharFun_smoothedDensity hε₀ hε₁ hp ω, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (norm_densityCharFun_le_one hp (Real.sqrt (1 - ε) * ω))

/-- Explicit Gaussian modulus bound on the smoothed characteristic function (`ITW_v3_extended.tex`,
line 714): $\|\widehat{\widetilde{p}}_n(\omega)\| \le \exp(-2\pi^2 \varepsilon \omega^2)$. -/
theorem norm_densityCharFun_smoothedDensity_le {ε : ℝ} {p_n : ℝ → ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hp : IsProbabilityDensity p_n) (ω : ℝ) :
    ‖densityCharFun (smoothedDensity ε p_n) ω‖ ≤
      Real.exp (-2 * Real.pi ^ 2 * ε * ω ^ 2) := by
  refine (norm_densityCharFun_smoothedDensity_le_norm_stdNormalPDF hε₀ hε₁ hp ω).trans_eq ?_
  rw [norm_densityCharFun_stdNormalPDF, mul_pow, Real.sq_sqrt hε₀.le]
  ring_nf

/-- High-frequency characteristic-function difference tail bound (`\label{Eq:Bound_on_diff}`,
`ITW_v3_extended.tex`, lines 710–715): for $\varepsilon \in (0, 1)$, any probability density $p_n$,
and $M \in \mathbb{R}$,
$$\int_M^\infty \|\widehat{\widetilde{p}}_n(\omega) - \widehat{\phi}(\omega)\|^2\,d\omega
  \le 4 \int_M^\infty \exp(-4\pi^2 \varepsilon \omega^2)\,d\omega.$$ -/
theorem setIntegral_Ici_norm_densityCharFun_smoothedDensity_sub_sq_le {ε : ℝ} {p_n : ℝ → ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hp : IsProbabilityDensity p_n) {M : ℝ} :
    ∫ ω in Set.Ici M,
        ‖densityCharFun (smoothedDensity ε p_n) ω -
          densityCharFun stdNormalPDF ω‖ ^ 2 ≤
      4 * ∫ ω in Set.Ici M, Real.exp (-4 * Real.pi ^ 2 * ε * ω ^ 2) := by
  have hsm := (isProbabilityDensity_iff _).mp (isProbabilityDensity_smoothedDensity hε₀ hε₁ hp)
  have hf_cont : Continuous (densityCharFun (smoothedDensity ε p_n)) := by
    rw [densityCharFun_def]; exact hsm.2.1.ofReal.continuous_fourier
  have hh_cont : Continuous (densityCharFun stdNormalPDF) := by
    rw [densityCharFun_def]; exact isProbabilityDensity_stdNormalPDF.2.1.ofReal.continuous_fourier
  let g : ℝ → ℝ := fun ω ↦ Real.exp (-2 * Real.pi ^ 2 * ε * ω ^ 2)
  have hg_sq : (fun ω ↦ g ω ^ 2) = fun ω ↦ Real.exp (-4 * Real.pi ^ 2 * ε * ω ^ 2) := by
    ext ω; dsimp only [g]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hg_int : Integrable (fun ω ↦ g ω ^ 2) volume := by
    rw [hg_sq]
    have hc : 0 < 4 * Real.pi ^ 2 * ε := by positivity
    exact (integrable_exp_neg_mul_sq hc).congr (ae_of_all _ fun ω ↦ by dsimp only; ring_nf)
  rw [← hg_sq]
  refine setIntegral_Ici_norm_sub_sq_le_four_mul
    hf_cont.aestronglyMeasurable hh_cont.aestronglyMeasurable
    (fun ω _ ↦ norm_densityCharFun_smoothedDensity_le hε₀ hε₁ hp ω)
    (fun ω _ ↦ ?_) hg_int.integrableOn
  rw [norm_densityCharFun_stdNormalPDF]
  dsimp only [g]
  refine Real.exp_le_exp.mpr ?_
  have h2 : 0 ≤ 2 * Real.pi ^ 2 * ω ^ 2 := by positivity
  nlinarith

/-- The high-frequency Gaussian Fourier tail
$4 \int_M^\infty \exp(-4\pi^2 \varepsilon \omega^2)\,d\omega$ converges to $0$ as $M \to \infty$
for every fixed $\varepsilon > 0$. -/
theorem tendsto_four_mul_setIntegral_Ici_exp_zero {ε : ℝ} (hε₀ : 0 < ε) :
    Tendsto
      (fun M : ℝ ↦ 4 * ∫ ω in Set.Ici M, Real.exp (-4 * Real.pi ^ 2 * ε * ω ^ 2))
      atTop (𝓝 0) := by
  let f : ℝ → ℝ := fun ω ↦ Real.exp (-4 * Real.pi ^ 2 * ε * ω ^ 2)
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hf_int : Integrable f volume := by
    have hc : 0 < 4 * Real.pi ^ 2 * ε := by positivity
    exact (integrable_exp_neg_mul_sq hc).congr (ae_of_all _ fun ω ↦ by dsimp only [f]; ring_nf)
  have htail : Tendsto (fun M : ℝ ↦ ∫ ω in Set.Ici M, f ω) atTop (𝓝 0) := by
    simp_rw [← integral_indicator measurableSet_Ici]
    have hdom := tendsto_integral_filter_of_dominated_convergence
      (F := fun M ω ↦ (Set.Ici M).indicator f ω)
      (f := fun _ ↦ (0 : ℝ))
      (bound := f)
      (Eventually.of_forall fun _ ↦ hf_cont.aestronglyMeasurable.indicator measurableSet_Ici)
      (Eventually.of_forall fun M ↦ ae_of_all _ fun ω ↦ by
        by_cases hω : ω ∈ Set.Ici M
        · rw [Set.indicator_of_mem hω, Real.norm_of_nonneg (Real.exp_nonneg _)]
        · rw [Set.indicator_of_notMem hω, norm_zero]; exact Real.exp_nonneg _)
      hf_int
      (ae_of_all _ fun ω ↦ tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop ω] with M hM
        exact (Set.indicator_of_notMem (Set.notMem_Ici.mpr hM) f).symm))
    simpa using hdom
  have hmul := htail.const_mul 4
  rw [mul_zero] at hmul
  exact hmul

/-! ### 3. Three-Limit Master Lemma and Proof of Theorem 2 -/

/-- Relative entropy $D(q \| \phi)$ from any probability density $q$ (with integrable $q \log q$
and $z^2 q$) to the standard normal density $\phi$ is nonnegative. -/
theorem densityKLDiv_stdNormalPDF_nonneg {q : ℝ → ℝ} (hq : IsProbabilityDensity q)
    (h_ent : Integrable (fun z ↦ q z * Real.log (q z)) volume)
    (h_sq : Integrable (fun z ↦ z ^ 2 * q z) volume) :
    0 ≤ densityKLDiv q stdNormalPDF := by
  have hq_iff := (isProbabilityDensity_iff q).mp hq
  have h_pt_eq : (fun z : ℝ ↦ q z * Real.log (q z / stdNormalPDF z)) =
      fun z : ℝ ↦ (q z * Real.log (q z) + 2⁻¹ * Real.log (2 * Real.pi) * q z) +
        2⁻¹ * (z ^ 2 * q z) := by
    ext z
    by_cases hqz : q z = 0
    · simp [hqz]
    · have hqz_pos : 0 < q z := lt_of_le_of_ne (hq_iff.1 z) (Ne.symm hqz)
      rw [Real.log_div hqz_pos.ne' (stdNormalPDF_pos z).ne', log_stdNormalPDF]
      ring
  have h_kl_int : Integrable (fun z ↦ q z * Real.log (q z / stdNormalPDF z)) volume := by
    rw [h_pt_eq]
    exact (h_ent.add (hq_iff.2.1.const_mul (2⁻¹ * Real.log (2 * Real.pi)))).add
      (h_sq.const_mul 2⁻¹)
  have h_pt_le (z : ℝ) : q z - stdNormalPDF z ≤ q z * Real.log (q z / stdNormalPDF z) := by
    by_cases hqz : q z = 0
    · have hφ := stdNormalPDF_nonneg z
      rw [hqz, zero_sub, zero_mul, neg_nonpos]; exact hφ
    · have hqz_pos : 0 < q z := lt_of_le_of_ne (hq_iff.1 z) (Ne.symm hqz)
      have hφ_pos : 0 < stdNormalPDF z := stdNormalPDF_pos z
      have hlog := Real.log_le_sub_one_of_pos (div_pos hφ_pos hqz_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog hqz_pos.le
      have hrhs : q z * (stdNormalPDF z / q z - 1) = stdNormalPDF z - q z := by
        rw [mul_sub, mul_div_cancel₀ _ hqz, mul_one]
      have hlhs : q z * Real.log (stdNormalPDF z / q z) =
          -(q z * Real.log (q z / stdNormalPDF z)) := by
        rw [← inv_div, Real.log_inv, mul_neg]
      linarith
  have h_zero : (0 : ℝ) = ∫ z : ℝ, (q z - stdNormalPDF z) := by
    rw [integral_sub hq_iff.2.1 integrable_stdNormalPDF, hq_iff.2.2,
      integral_stdNormalPDF_eq_one, sub_self]
  rw [h_zero, densityKLDiv_def]
  exact integral_mono (hq_iff.2.1.sub integrable_stdNormalPDF) h_kl_int h_pt_le

private lemma memLp_two_of_isProbabilityDensity_of_le {q : ℝ → ℝ} {U : ℝ}
    (hq : IsProbabilityDensity q) (hq_le : ∀ z, q z ≤ U) : MemLp q 2 volume := by
  have hq_iff := (isProbabilityDensity_iff q).mp hq
  rw [memLp_two_iff_integrable_sq hq_iff.2.1.aestronglyMeasurable]
  refine (hq_iff.2.1.const_mul U).mono' (hq_iff.2.1.aestronglyMeasurable.pow 2)
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hq_le z) (hq_iff.1 z)

/-- If a probability density $q$ has integrable fourth moment $z \mapsto z^4 q(z)$, then it also
has integrable second moment $z \mapsto z^2 q(z)$. -/
theorem integrable_sq_mul_of_isProbabilityDensity_of_pow_four {q : ℝ → ℝ}
    (hq : IsProbabilityDensity q) (hq4 : Integrable (fun z ↦ z ^ 4 * q z) volume) :
    Integrable (fun z ↦ z ^ 2 * q z) volume := by
  have hq_iff := (isProbabilityDensity_iff q).mp hq
  refine (hq_iff.2.1.add hq4).mono'
    ((continuous_id.pow 2).aestronglyMeasurable.mul hq_iff.2.1.aestronglyMeasurable)
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg z) (hq_iff.1 z)), Pi.add_apply]
  have h1 : z ^ 2 ≤ 1 + z ^ 4 := by nlinarith [sq_nonneg (z ^ 2 - 1)]
  nlinarith [hq_iff.1 z]

/-- If a probability density $q$ is uniformly bounded above by $U$ and has integrable second moment,
then $z \mapsto q(z) \log q(z)$ is Lebesgue integrable. -/
theorem integrable_mul_log_of_isProbabilityDensity_of_le {q : ℝ → ℝ} {U : ℝ}
    (hq : IsProbabilityDensity q) (hq_le : ∀ z, q z ≤ U)
    (hq2 : Integrable (fun z ↦ z ^ 2 * q z) volume) :
    Integrable (fun z ↦ q z * Real.log (q z)) volume := by
  have hq_iff := (isProbabilityDensity_iff q).mp hq
  have h_meas : AEStronglyMeasurable (fun z ↦ q z * Real.log (q z)) volume :=
    (hq_iff.2.1.aemeasurable.mul
      (Real.measurable_log.comp_aemeasurable hq_iff.2.1.aemeasurable)).aestronglyMeasurable
  have h_dom_int : Integrable (fun z ↦ |Real.log U| * q z + z ^ 2 * q z +
      2 * Real.sqrt (2 * Real.pi) * stdNormalPDF z) volume :=
    ((hq_iff.2.1.const_mul |Real.log U|).add hq2).add
      (integrable_stdNormalPDF.const_mul (2 * Real.sqrt (2 * Real.pi)))
  refine h_dom_int.mono' h_meas (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  have hφ_nn : 0 ≤ 2 * Real.sqrt (2 * Real.pi) * stdNormalPDF z :=
    mul_nonneg (by positivity) (stdNormalPDF_nonneg z)
  have h12_nn : 0 ≤ |Real.log U| * q z + z ^ 2 * q z :=
    add_nonneg (mul_nonneg (abs_nonneg _) (hq_iff.1 z)) (mul_nonneg (sq_nonneg z) (hq_iff.1 z))
  by_cases hqz : q z = 0
  · rw [hqz, zero_mul, abs_zero, mul_zero, mul_zero, add_zero, zero_add]; exact hφ_nn
  · have hqz_pos : 0 < q z := lt_of_le_of_ne (hq_iff.1 z) (Ne.symm hqz)
    by_cases hge : Real.exp (-z ^ 2) ≤ q z
    · have hlog_low : -z ^ 2 ≤ Real.log (q z) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hge
      have hlog_high : Real.log (q z) ≤ |Real.log U| :=
        (Real.log_le_log hqz_pos (hq_le z)).trans (le_abs_self _)
      have habs_log : |Real.log (q z)| ≤ |Real.log U| + z ^ 2 :=
        abs_le.mpr ⟨by linarith [abs_nonneg (Real.log U)], by linarith [sq_nonneg z]⟩
      rw [abs_mul, abs_of_pos hqz_pos]
      have hmul := mul_le_mul_of_nonneg_left habs_log hqz_pos.le
      linarith
    · have hge' : q z < Real.exp (-z ^ 2) := lt_of_not_ge hge
      have hexp_le_one : Real.exp (-z ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg z))
      have hlog_neg : Real.log (q z) < 0 := Real.log_neg hqz_pos (hge'.trans_le hexp_le_one)
      set s := Real.sqrt (q z)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hqz_pos
      have hs_sq : s * s = q z := Real.mul_self_sqrt hqz_pos.le
      have hlog_s : Real.log (s⁻¹) ≤ s⁻¹ :=
        (Real.log_le_sub_one_of_pos (inv_pos.mpr hs_pos)).trans (sub_le_self _ zero_le_one)
      have hlog_s_eq : Real.log (s⁻¹) = -(2⁻¹ * Real.log (q z)) := by
        dsimp only [s]; rw [Real.log_inv, Real.log_sqrt hqz_pos.le]; ring
      rw [hlog_s_eq] at hlog_s
      have hmul_s := mul_le_mul_of_nonneg_left hlog_s (by positivity : 0 ≤ 2 * (s * s))
      have h_neg_qlog : -(q z * Real.log (q z)) ≤ 2 * s := by
        calc
          -(q z * Real.log (q z)) = 2 * (s * s) * -(2⁻¹ * Real.log (q z)) := by rw [hs_sq]; ring
          _ ≤ 2 * (s * s) * s⁻¹ := hmul_s
          _ = 2 * s := by field_simp [hs_pos.ne']
      have hs_le_exp : s ≤ Real.exp (-z ^ 2 / 2) := by
        dsimp only [s]
        have hexp_sq : Real.exp (-z ^ 2) = (Real.exp (-z ^ 2 / 2)) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [← Real.sqrt_sq (Real.exp_nonneg (-z ^ 2 / 2)), ← hexp_sq]
        exact Real.sqrt_le_sqrt hge'.le
      have hexp_eq_phi : Real.exp (-z ^ 2 / 2) = Real.sqrt (2 * Real.pi) * stdNormalPDF z := by
        rw [stdNormalPDF_apply, ProbabilityTheory.gaussianPDFReal_def]
        simp only [NNReal.coe_one, mul_one, sub_zero, ← mul_assoc,
          mul_inv_cancel₀ (Real.sqrt_pos.mpr Real.two_pi_pos).ne', one_mul]
      rw [abs_of_neg (mul_neg_of_pos_of_neg hqz_pos hlog_neg)]
      linarith

/-- **Three-limit relative-entropy convergence master theorem** (`ITW_v3_extended.tex`, line 717,
taking $n \to \infty$, then $M \to \infty$, and finally $T \to \infty$): if a sequence of
probability densities $q_n$ is eventually uniformly bounded above by $U > 0$, has uniformly bounded
fourth moments $\int z^4 q_n(z)\,dz \le B_4$, converges in $L^2([-M, M])$ in the Fourier domain for
every $M \ge 0$, and has a uniform high-frequency Fourier tail bound $g(M) \to 0$ on $[M, \infty)$,
then $\lim_{n \to \infty} D(q_n \| \phi) = 0$. -/
theorem tendsto_densityKLDiv_stdNormalPDF_zero_of_fourier_and_tails
    {q : ℕ → ℝ → ℝ}
    (hq_prob : ∀ᶠ n in atTop, IsProbabilityDensity (q n))
    (hq_bdd : ∃ U > 0, ∀ᶠ n in atTop, ∀ z, q n z ≤ U)
    (hq_mom4 : ∃ B₄ ≥ 0, ∀ᶠ n in atTop,
      Integrable (fun z ↦ z ^ 4 * q n z) volume ∧ ∫ z, z ^ 4 * q n z ≤ B₄)
    (hq_low : ∀ M ≥ 0, Tendsto
      (fun n ↦ ∫ ω in Set.Icc (-M) M,
        ‖densityCharFun (q n) ω - densityCharFun stdNormalPDF ω‖ ^ 2)
      atTop (𝓝 0))
    (hq_high : ∃ g : ℝ → ℝ, Tendsto g atTop (𝓝 0) ∧
      ∀ M > 0, ∀ᶠ n in atTop,
        ∫ ω in Set.Ici M,
          ‖densityCharFun (q n) ω - densityCharFun stdNormalPDF ω‖ ^ 2 ≤ g M) :
    Tendsto (fun n ↦ densityKLDiv (q n) stdNormalPDF) atTop (𝓝 0) := by
  obtain ⟨U, _hU, hqU⟩ := hq_bdd
  obtain ⟨B₄, hB₄, hq4⟩ := hq_mom4
  obtain ⟨g, hg_lim, hqg⟩ := hq_high
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set C_tail := (1 / 2 + max (Real.log U) 0) * B₄
  have h_spatial_lim :
      Tendsto (fun T : ℝ ↦ Real.exp (-T ^ 2 / 2) + C_tail * (T ^ 2)⁻¹) atTop (𝓝 0) := by
    have hsq : Tendsto (fun T : ℝ ↦ T ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hexp : Tendsto (fun T : ℝ ↦ Real.exp (-T ^ 2 / 2)) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (hsq.atTop_div_const zero_lt_two))).congr
        fun T ↦ by dsimp; ring_nf
    have hinv : Tendsto (fun T : ℝ ↦ C_tail * (T ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hsq).const_mul C_tail
    simpa using hexp.add hinv
  obtain ⟨T, hT1, hT_lt⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (h_spatial_lim.eventually (gt_mem_nhds (by positivity : 0 < δ / 3)))).exists
  have hT_pos : 0 < T := zero_lt_one.trans_le hT1
  set K_T := Real.sqrt (2 * Real.pi) * Real.exp (T ^ 2 / 2)
  have hKT_pos : 0 < K_T := by dsimp only [K_T]; positivity
  have h_high_lim : Tendsto (fun M : ℝ ↦ K_T * (2 * g M)) atTop (𝓝 0) := by
    simpa using (hg_lim.const_mul 2).const_mul K_T
  obtain ⟨M, hM_pos, hM_lt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (h_high_lim.eventually (gt_mem_nhds (by positivity : 0 < δ / 3)))).exists
  have h_low_lim :
      Tendsto
        (fun n ↦ K_T * ∫ ω in Set.Icc (-M) M,
          ‖densityCharFun (q n) ω - densityCharFun stdNormalPDF ω‖ ^ 2)
        atTop (𝓝 0) := by
    simpa using (hq_low M hM_pos.le).const_mul K_T
  filter_upwards [hq_prob, hqU, hq4, hqg M hM_pos,
    h_low_lim.eventually (gt_mem_nhds (by positivity : 0 < δ / 3))] with
    n hqn_prob hqn_le ⟨hqn4_int, hqn4_le⟩ hqn_high hqn_low
  have hqn_iff := (isProbabilityDensity_iff (q n)).mp hqn_prob
  have hqn_lp : MemLp (q n) 2 volume := memLp_two_of_isProbabilityDensity_of_le hqn_prob hqn_le
  have hqn_sq : Integrable (fun z ↦ z ^ 2 * q n z) volume :=
    integrable_sq_mul_of_isProbabilityDensity_of_pow_four hqn_prob hqn4_int
  have hqn_ent : Integrable (fun z ↦ q n z * Real.log (q n z)) volume :=
    integrable_mul_log_of_isProbabilityDensity_of_le hqn_prob hqn_le hqn_sq
  have hkl_nn : 0 ≤ densityKLDiv (q n) stdNormalPDF :=
    densityKLDiv_stdNormalPDF_nonneg hqn_prob hqn_ent hqn_sq
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hkl_nn]
  have hbobkov :
      densityKLDiv (q n) stdNormalPDF ≤
        Real.exp (-T ^ 2 / 2) +
        Real.sqrt (2 * Real.pi) *
          (∫ z in Set.Icc (-T) T,
            (q n z - gaussianPDFReal 0 1 z) ^ 2 * Real.exp (z ^ 2 / 2)) +
        (1 / 2) * (∫ z in {z : ℝ | T ≤ |z|}, z ^ 2 * q n z) +
        ∫ z in {z : ℝ | T ≤ |z|}, q n z * Real.log (q n z) := by
    rw [densityKLDiv_def]
    simpa only [stdNormalPDF_apply] using
      bobkov_klDiv_gaussian_le hqn_iff.1 hqn_iff.2.1 hqn_iff.2.2 hqn_lp hqn_ent hqn_sq hT_pos.le
  have hcore :
      ∫ z in Set.Icc (-T) T, (q n z - gaussianPDFReal 0 1 z) ^ 2 * Real.exp (z ^ 2 / 2) ≤
        Real.exp (T ^ 2 / 2) *
          ((∫ ω in Set.Icc (-M) M,
              ‖densityCharFun (q n) ω - densityCharFun stdNormalPDF ω‖ ^ 2) +
            2 * g M) := by
    refine (setIntegral_Icc_sq_sub_mul_exp_le hqn_iff.2.1 hqn_lp T).trans ?_
    rw [integral_norm_densityCharFun_sub_sq_eq_Icc_add_two_mul_Ici hqn_iff.2.1 hqn_lp hM_pos.le]
    have hφ_eq : densityCharFun (gaussianPDFReal 0 1) = densityCharFun stdNormalPDF := rfl
    rw [hφ_eq]
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hqn_high zero_le_two)) (Real.exp_nonneg _)
  have htail_sq : ∫ z in {z : ℝ | T ≤ |z|}, z ^ 2 * q n z ≤ B₄ * (T ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (setIntegral_abs_ge_sq_mul_le_div_sq hqn_iff.1 hqn_iff.2.1 hqn4_int hT_pos).trans
      (div_le_div_of_nonneg_right hqn4_le (sq_nonneg T))
  have hSm : MeasurableSet {z : ℝ | T ≤ |z|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have htail_mass :
      ∫ z in {z : ℝ | T ≤ |z|}, q n z ≤ ∫ z in {z : ℝ | T ≤ |z|}, z ^ 2 * q n z := by
    refine setIntegral_mono_on hqn_iff.2.1.integrableOn hqn_sq.integrableOn hSm fun z hz ↦ ?_
    have hz1 : 1 ≤ |z| := hT1.trans hz
    have hz_sq : 1 ≤ z ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ zero_le_one hz1 2
    nlinarith [hqn_iff.1 z]
  have htail_ent :
      ∫ z in {z : ℝ | T ≤ |z|}, q n z * Real.log (q n z) ≤
        max (Real.log U) 0 * (B₄ * (T ^ 2)⁻¹) :=
    (setIntegral_mul_log_le_of_le (fun z _ ↦ hqn_iff.1 z) (fun z _ ↦ hqn_le z) hSm
      hqn_iff.2.1.integrableOn hqn_ent.integrableOn).trans
      (mul_le_mul_of_nonneg_left (htail_mass.trans htail_sq) (le_max_right _ _))
  dsimp only [C_tail, K_T] at hT_lt hM_lt hqn_low
  have hcore_mul := mul_le_mul_of_nonneg_left hcore (Real.sqrt_nonneg (2 * Real.pi))
  linarith

/-- Fourth-moment stability under Ornstein–Uhlenbeck Gaussian smoothing: for
$\varepsilon \in (0, 1)$ and any probability density $p_n$ with integrable fourth moment
$\int z^4 p_n(z)\,dz$, `smoothedDensity ε p_n` has integrable fourth moment satisfying
$$\int_{\mathbb{R}} z^4 \widetilde{p}_n(z)\,dz \le 8 \int_{\mathbb{R}} z^4 p_n(z)\,dz + 24.$$ -/
theorem integrable_and_integral_pow_four_smoothedDensity_le {ε : ℝ} {p_n : ℝ → ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hp : IsProbabilityDensity p_n)
    (hp4 : Integrable (fun z ↦ z ^ 4 * p_n z) volume) :
    Integrable (fun z ↦ z ^ 4 * smoothedDensity ε p_n z) volume ∧
      ∫ z, z ^ 4 * smoothedDensity ε p_n z ≤ 8 * (∫ z, z ^ 4 * p_n z) + 24 := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
  have hsm := isProbabilityDensity_smoothedDensity hε₀ hε₁ hp
  set P := volume.withDensity (fun z ↦ ENNReal.ofReal (p_n z))
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_withDensity_of_isProbabilityDensity hp
  set a := Real.sqrt (1 - ε)
  set Q := P.map (fun z ↦ a * z)
  have _ : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  set G := gaussianReal 0 ε.toNNReal
  have hP4 : Integrable (fun z : ℝ ↦ z ^ 4) P :=
    (integrable_real_withDensity_iff_of_isProbabilityDensity hp _).mpr hp4
  have hQ4 : Integrable (fun x : ℝ ↦ x ^ 4) Q := by
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    exact (hP4.const_mul (a ^ 4)).congr (ae_of_all _ fun z ↦ by dsimp only [Function.comp]; ring)
  have hQ4_le : ∫ x, x ^ 4 ∂Q ≤ ∫ z, z ^ 4 * p_n z := by
    rw [integral_map (by fun_prop) (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 4) Q)]
    have hrew : (fun z : ℝ ↦ (a * z) ^ 4) = fun z : ℝ ↦ (1 - ε) ^ 2 * z ^ 4 :=
      funext fun z ↦ by rw [mul_pow, show a ^ 4 = (a ^ 2) ^ 2 by ring, Real.sq_sqrt h1ε.le]
    rw [hrew, integral_const_mul, integral_real_withDensity_of_isProbabilityDensity hp]
    have h1ε_sq : (1 - ε) ^ 2 ≤ 1 := by nlinarith
    have hp4_nn : 0 ≤ ∫ z, z ^ 4 * p_n z :=
      integral_nonneg fun z ↦ mul_nonneg (by positivity) (((isProbabilityDensity_iff _).mp hp).1 z)
    exact mul_le_of_le_one_left hp4_nn h1ε_sq
  have hG4 : Integrable (fun y : ℝ ↦ y ^ 4) G := by
    have hLp := memLp_id_gaussianReal' (μ := 0) (v := ε.toNNReal) (4 : ℝ≥0∞) (by norm_num)
    exact ((hLp.norm_rpow (by norm_num) (by norm_num)).integrable le_rfl).mono' (by fun_prop)
      (ae_of_all _ fun y ↦ by
        simp only [id_eq, Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_ofNat]
        exact (abs_pow y 4).le)
  have hG4_le : ∫ y, y ^ 4 ∂G ≤ 3 := by
    have hmom := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 ε.toNNReal
    simp only [sub_zero, Real.coe_toNNReal _ hε₀.le] at hmom
    rw [hmom]; nlinarith
  have hprod_dom :
      Integrable (fun q : ℝ × ℝ ↦ 8 * (q.1 ^ 4 * 1) + 8 * ((1 : ℝ) * q.2 ^ 4)) (Q.prod G) :=
    ((hQ4.mul_prod (integrable_const (1 : ℝ))).const_mul 8).add
      (((integrable_const (1 : ℝ)).mul_prod hG4).const_mul 8)
  have hpt_pow4 (q : ℝ × ℝ) :
      (q.1 + q.2) ^ 4 ≤ 8 * (q.1 ^ 4 * 1) + 8 * ((1 : ℝ) * q.2 ^ 4) := by
    nlinarith [sq_nonneg ((q.1 + q.2) * (q.1 - q.2)), sq_nonneg ((q.1 - q.2) ^ 2)]
  have hprod_int : Integrable (fun q : ℝ × ℝ ↦ (q.1 + q.2) ^ 4) (Q.prod G) :=
    hprod_dom.mono' (by fun_prop) (ae_of_all _ fun q ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt_pow4 q)
  have hconv_int : Integrable (fun z : ℝ ↦ z ^ 4) (Q ∗ G) := by
    rw [Measure.conv, integrable_map_measure (by fun_prop) (by fun_prop)]; exact hprod_int
  have hsm_int : Integrable (fun z ↦ z ^ 4 * smoothedDensity ε p_n z) volume := by
    rw [← integrable_real_withDensity_iff_of_isProbabilityDensity hsm,
      withDensity_smoothedDensity_eq_conv_gaussianReal hε₀ hε₁ hp]
    exact hconv_int
  refine ⟨hsm_int, ?_⟩
  rw [← integral_real_withDensity_of_isProbabilityDensity hsm,
    withDensity_smoothedDensity_eq_conv_gaussianReal hε₀ hε₁ hp, Measure.conv,
    integral_map (by fun_prop) (by fun_prop)]
  calc
    ∫ q : ℝ × ℝ, (q.1 + q.2) ^ 4 ∂(Q.prod G)
        ≤ ∫ q : ℝ × ℝ, (8 * (q.1 ^ 4 * 1) + 8 * ((1 : ℝ) * q.2 ^ 4)) ∂(Q.prod G) :=
          integral_mono hprod_int hprod_dom hpt_pow4
    _ = 8 * (∫ x, x ^ 4 ∂Q) + 8 * (∫ y, y ^ 4 ∂G) := by
          rw [integral_add ((hQ4.mul_prod (integrable_const (1 : ℝ))).const_mul 8)
            (((integrable_const (1 : ℝ)).mul_prod hG4).const_mul 8),
            integral_const_mul, integral_const_mul,
            integral_prod_mul (f := fun x : ℝ ↦ x ^ 4) (g := fun _ : ℝ ↦ (1 : ℝ)),
            integral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun y : ℝ ↦ y ^ 4)]
          simp
    _ ≤ 8 * (∫ z, z ^ 4 * p_n z) + 24 := by linarith

/-- **Theorem 2** (`\label{thm1}`, characteristic-function form, `ITW_v3_extended.tex`,
lines 461–474, 717–720): for any fixed smoothing parameter $\varepsilon \in (0, 1)$ and sequence
of probability densities $p_n$ with uniformly bounded fourth moments and pointwise characteristic
function convergence $\widehat{p}_n(\omega) \to \widehat{\phi}(\omega)$,
$$\lim_{n \to \infty} D(\widetilde{p}_n \| \phi) = 0.$$ -/
theorem tendsto_densityKLDiv_smoothedDensity_stdNormalPDF_zero
    {p : ℕ → ℝ → ℝ} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hp : ∀ n, IsProbabilityDensity (p n))
    (hp_mom4 : ∃ B₄ ≥ 0, ∀ᶠ n in atTop,
      Integrable (fun z ↦ z ^ 4 * p n z) volume ∧ ∫ z, z ^ 4 * p n z ≤ B₄)
    (hcf : ∀ ω,
      Tendsto (fun n ↦ densityCharFun (p n) ω) atTop (𝓝 (densityCharFun stdNormalPDF ω))) :
    Tendsto (fun n ↦ densityKLDiv (smoothedDensity ε (p n)) stdNormalPDF) atTop (𝓝 0) := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
  have hq_prob : ∀ n, IsProbabilityDensity (smoothedDensity ε (p n)) :=
    fun n ↦ isProbabilityDensity_smoothedDensity hε₀ hε₁ (hp n)
  have hq_cf : ∀ ω,
      Tendsto (fun n ↦ densityCharFun (smoothedDensity ε (p n)) ω) atTop
        (𝓝 (densityCharFun stdNormalPDF ω)) := fun ω ↦ by
    have hprod_eq :
        densityCharFun stdNormalPDF (Real.sqrt (1 - ε) * ω) *
            densityCharFun stdNormalPDF (Real.sqrt ε * ω) =
          densityCharFun stdNormalPDF ω := by
      rw [densityCharFun_stdNormalPDF_eq_ofReal, densityCharFun_stdNormalPDF_eq_ofReal,
        densityCharFun_stdNormalPDF_eq_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      rw [mul_pow, mul_pow, Real.sq_sqrt h1ε.le, Real.sq_sqrt hε₀.le]
      ring
    rw [← hprod_eq]
    simpa only [densityCharFun_smoothedDensity hε₀ hε₁ (hp _) ω] using
      (hcf (Real.sqrt (1 - ε) * ω)).mul_const (densityCharFun stdNormalPDF (Real.sqrt ε * ω))
  obtain ⟨B₄, hB₄, hp4⟩ := hp_mom4
  refine tendsto_densityKLDiv_stdNormalPDF_zero_of_fourier_and_tails
    (Eventually.of_forall hq_prob)
    ⟨(Real.sqrt (2 * Real.pi * ε))⁻¹, by positivity, Eventually.of_forall fun n z ↦
      smoothedDensity_le_inv_sqrt_two_pi_mul hε₀ hε₁ (hp n) z⟩
    ⟨8 * B₄ + 24, by positivity, hp4.mono fun n ⟨hn_int, hn_le⟩ ↦ by
      obtain ⟨hsm_int, hsm_le⟩ :=
        integrable_and_integral_pow_four_smoothedDensity_le hε₀ hε₁ (hp n) hn_int
      exact ⟨hsm_int, hsm_le.trans (by linarith)⟩⟩
    (fun M _ ↦ tendsto_setIntegral_Icc_norm_densityCharFun_sub_sq_zero hq_prob fun ω _ ↦ hq_cf ω)
    ⟨fun M ↦ 4 * ∫ ω in Set.Ici M, Real.exp (-4 * Real.pi ^ 2 * ε * ω ^ 2),
      tendsto_four_mul_setIntegral_Ici_exp_zero hε₀,
      fun _ _ ↦ Eventually.of_forall fun n ↦
        setIntegral_Ici_norm_densityCharFun_smoothedDensity_sub_sq_le hε₀ hε₁ (hp n)⟩

/-- **Theorem 2** (`\label{thm1}`, method-of-moments form, `ITW_v3_extended.tex`,
lines 461–474, 658–720): if all raw moments of $p_n$ eventually exist and converge to those of the
standard normal density $\phi$, then for every fixed $\varepsilon \in (0, 1)$,
$$\lim_{n \to \infty} D(\widetilde{p}_n \| \phi) = 0.$$ -/
theorem tendsto_densityKLDiv_smoothedDensity_stdNormalPDF_zero_of_moments
    {p : ℕ → ℝ → ℝ} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hp : ∀ n, IsProbabilityDensity (p n))
    (hp_int : ∀ k : ℕ, ∀ᶠ n in atTop, Integrable (fun z ↦ z ^ k * p n z) volume)
    (hmom : ∀ k : ℕ, Tendsto (fun n ↦ ∫ z, z ^ k * p n z) atTop
      (𝓝 (∫ z, z ^ k * stdNormalPDF z))) :
    Tendsto (fun n ↦ densityKLDiv (smoothedDensity ε (p n)) stdNormalPDF) atTop (𝓝 0) := by
  set L₄ := ∫ z, z ^ 4 * stdNormalPDF z
  have hL₄_nn : 0 ≤ L₄ :=
    integral_nonneg fun z ↦ mul_nonneg (by positivity) (stdNormalPDF_nonneg z)
  have hev4 : ∀ᶠ n in atTop, ∫ z, z ^ 4 * p n z < L₄ + 1 :=
    (hmom 4).eventually (gt_mem_nhds (by linarith : L₄ < L₄ + 1))
  exact tendsto_densityKLDiv_smoothedDensity_stdNormalPDF_zero hε₀ hε₁ hp
    ⟨L₄ + 1, by positivity, (hp_int 4).and (hev4.mono fun _ h ↦ h.le)⟩
    (tendsto_densityCharFun_of_moments hp hp_int hmom)

/-! ### 4. Proof of Corollary 1 -/

/-- **Corollary 1, Case 2** (`\label{prop:without_smooth}`, bounded-derivative branch,
`ITW_v3_extended.tex`, lines 485–494, 748–766): if $p_n$ is a sequence of probability densities
with uniformly bounded fourth moments, $\widehat{p}_n(\omega) \to \widehat{\phi}(\omega)$
pointwise, and `HasUniformBoundedDensityDeriv p`, then
$$\lim_{n \to \infty} D(p_n \| \phi) = 0.$$ -/
theorem tendsto_densityKLDiv_stdNormalPDF_zero_of_hasUniformBoundedDensityDeriv
    {p : ℕ → ℝ → ℝ} (hp : ∀ n, IsProbabilityDensity (p n))
    (hp_mom4 : ∃ B₄ ≥ 0, ∀ᶠ n in atTop,
      Integrable (fun z ↦ z ^ 4 * p n z) volume ∧ ∫ z, z ^ 4 * p n z ≤ B₄)
    (hcf : ∀ ω,
      Tendsto (fun n ↦ densityCharFun (p n) ω) atTop (𝓝 (densityCharFun stdNormalPDF ω)))
    (h_deriv : HasUniformBoundedDensityDeriv p) :
    Tendsto (fun n ↦ densityKLDiv (p n) stdNormalPDF) atTop (𝓝 0) := by
  obtain ⟨N₀, R, hR, hN₀⟩ := (hasUniformBoundedDensityDeriv_iff p).mp h_deriv
  have hφ_cont : Continuous (densityCharFun stdNormalPDF) := by
    rw [densityCharFun_def]; exact isProbabilityDensity_stdNormalPDF.2.1.ofReal.continuous_fourier
  have hφ_sq_int : Integrable (fun ω ↦ ‖densityCharFun stdNormalPDF ω‖ ^ 2) volume := by
    have h_eq : (fun ω ↦ ‖densityCharFun stdNormalPDF ω‖ ^ 2) =
        fun ω ↦ Real.exp (-4 * Real.pi ^ 2 * 1 * ω ^ 2) := by
      ext ω; rw [norm_densityCharFun_stdNormalPDF, sq, ← Real.exp_add]; congr 1; ring
    rw [h_eq]
    have hc : 0 < 4 * Real.pi ^ 2 * (1 : ℝ) := by positivity
    exact (integrable_exp_neg_mul_sq hc).congr (ae_of_all _ fun ω ↦ by dsimp only; ring_nf)
  let g : ℝ → ℝ := fun M ↦
    R * M⁻¹ + 2 * ∫ ω in Set.Ici M, Real.exp (-4 * Real.pi ^ 2 * 1 * ω ^ 2)
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℝ ↦ R * M⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul R
    have h2 : Tendsto
        (fun M : ℝ ↦ 2 * ∫ ω in Set.Ici M, Real.exp (-4 * Real.pi ^ 2 * 1 * ω ^ 2))
        atTop (𝓝 0) := by
      have h4 := (tendsto_four_mul_setIntegral_Ici_exp_zero one_pos).const_mul (2⁻¹ : ℝ)
      simpa only [← mul_assoc, show (2⁻¹ : ℝ) * 4 = 2 by norm_num, mul_zero] using h4
    simpa [g] using h1.add h2
  refine tendsto_densityKLDiv_stdNormalPDF_zero_of_fourier_and_tails (Eventually.of_forall hp)
    ⟨Real.sqrt R, Real.sqrt_pos.mpr hR, ?_⟩ hp_mom4
    (fun M _ ↦ tendsto_setIntegral_Icc_norm_densityCharFun_sub_sq_zero hp fun ω _ ↦ hcf ω)
    ⟨g, hg_lim, fun M hM ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop N₀] with n hn z
    have hpn := (isProbabilityDensity_iff (p n)).mp (hp n)
    obtain ⟨hdiff, hder⟩ := hN₀ n hn
    exact density_le_sqrt_of_abs_deriv_le hpn.1 hpn.2.1 hpn.2.2 hdiff hR hder z
  · filter_upwards [eventually_ge_atTop N₀] with n hn
    have hpn := (isProbabilityDensity_iff (p n)).mp (hp n)
    obtain ⟨hdiff, hder⟩ := hN₀ n hn
    have hpn_lp : MemLp (p n) 2 volume :=
      memLp_two_of_isProbabilityDensity_of_le (hp n) fun z ↦
        density_le_sqrt_of_abs_deriv_le hpn.1 hpn.2.1 hpn.2.2 hdiff hR hder z
    have hpn_cf_mem : MemLp (densityCharFun (p n)) 2 volume := by
      rw [densityCharFun_def]
      exact hpn.2.1.ofReal.memLp_fourier_two (by
        have hmeas : AEStronglyMeasurable (fun z : ℝ ↦ (p n z : ℂ)) volume :=
          (Complex.continuous_ofReal.measurable.comp_aemeasurable
            hpn_lp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
        rw [memLp_two_iff_integrable_sq_norm hmeas]
        simpa only [Complex.norm_real] using
          (memLp_two_iff_integrable_sq_norm hpn_lp.aestronglyMeasurable).mp hpn_lp)
    have hpn_cf_sq : Integrable (fun ω ↦ ‖densityCharFun (p n) ω‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hpn_cf_mem.aestronglyMeasurable).mp hpn_cf_mem
    have hsub_int : IntegrableOn
        (fun ω ↦ ‖densityCharFun (p n) ω - densityCharFun stdNormalPDF ω‖ ^ 2)
        (Set.Ici M) volume := by
      refine ((hpn_cf_sq.integrableOn.const_mul 2).add
        (hφ_sq_int.integrableOn.const_mul 2)).mono'
        (((hpn_cf_mem.aestronglyMeasurable.sub
          hφ_cont.aestronglyMeasurable).norm.pow 2).restrict) (ae_of_all _ fun ω ↦ ?_)
      dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri := norm_sub_le (densityCharFun (p n) ω) (densityCharFun stdNormalPDF ω)
      nlinarith [norm_nonneg (densityCharFun (p n) ω - densityCharFun stdNormalPDF ω),
        sq_nonneg (‖densityCharFun (p n) ω‖ - ‖densityCharFun stdNormalPDF ω‖)]
    have hsplit_le :
        ∫ ω in Set.Ici M, ‖densityCharFun (p n) ω - densityCharFun stdNormalPDF ω‖ ^ 2 ≤
          2 * (∫ ω in Set.Ici M, ‖densityCharFun (p n) ω‖ ^ 2) +
            2 * ∫ ω in Set.Ici M, Real.exp (-4 * Real.pi ^ 2 * 1 * ω ^ 2) := by
      have hdom_on : IntegrableOn
          (fun ω ↦ 2 * ‖densityCharFun (p n) ω‖ ^ 2 + 2 * ‖densityCharFun stdNormalPDF ω‖ ^ 2)
          (Set.Ici M) volume :=
        (hpn_cf_sq.integrableOn.const_mul 2).add (hφ_sq_int.integrableOn.const_mul 2)
      calc
        ∫ ω in Set.Ici M, ‖densityCharFun (p n) ω - densityCharFun stdNormalPDF ω‖ ^ 2
            ≤ ∫ ω in Set.Ici M,
                (2 * ‖densityCharFun (p n) ω‖ ^ 2 + 2 * ‖densityCharFun stdNormalPDF ω‖ ^ 2) := by
              refine setIntegral_mono hsub_int hdom_on fun ω ↦ ?_
              have htri := norm_sub_le (densityCharFun (p n) ω) (densityCharFun stdNormalPDF ω)
              nlinarith [norm_nonneg (densityCharFun (p n) ω - densityCharFun stdNormalPDF ω),
                sq_nonneg (‖densityCharFun (p n) ω‖ - ‖densityCharFun stdNormalPDF ω‖)]
        _ = 2 * (∫ ω in Set.Ici M, ‖densityCharFun (p n) ω‖ ^ 2) +
              2 * ∫ ω in Set.Ici M, Real.exp (-4 * Real.pi ^ 2 * 1 * ω ^ 2) := by
              rw [integral_add (hpn_cf_sq.integrableOn.const_mul 2)
                (hφ_sq_int.integrableOn.const_mul 2), integral_const_mul, integral_const_mul]
              congr 2
              refine setIntegral_congr_fun measurableSet_Ici fun ω _ ↦ ?_
              rw [norm_densityCharFun_stdNormalPDF, sq, ← Real.exp_add]; congr 1; ring
    have hpn_tail :=
      setIntegral_Ici_norm_densityCharFun_sq_le_div hpn.1 hpn.2.1 hpn.2.2 hdiff hR hder hM
    have h2_mul : 2 * (R / (2 * M)) = R * M⁻¹ := by field_simp [hM.ne']
    dsimp only [g]; linarith

/-- For any probability density $q$ with integrable $q \log q$ and finite second moment, the real
part of the measure-theoretic KL divergence `InformationTheory.klDiv` from
`volume.withDensity (ofReal ∘ q)` to `gaussianReal 0 1` equals `densityKLDiv q stdNormalPDF`. -/
theorem toReal_klDiv_withDensity_eq_densityKLDiv {q : ℝ → ℝ}
    (hq : IsProbabilityDensity q) (h_ent : Integrable (fun z ↦ q z * Real.log (q z)) volume)
    (h_sq : Integrable (fun z ↦ z ^ 2 * q z) volume) :
    (InformationTheory.klDiv
      (volume.withDensity (fun z ↦ ENNReal.ofReal (q z))) (gaussianReal 0 1)).toReal =
      densityKLDiv q stdNormalPDF := by
  have hq_iff := (isProbabilityDensity_iff q).mp hq
  set P := volume.withDensity (fun z ↦ ENNReal.ofReal (q z))
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_withDensity_of_isProbabilityDensity hq
  have h2 : MemLp id 2 P := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    exact (integrable_real_withDensity_iff_of_isProbabilityDensity hq (fun z : ℝ ↦ z ^ 2)).mpr h_sq
  let f_nn : ℝ → ℝ≥0 := fun z ↦ (q z).toNNReal
  have hwd : P = volume.withDensity (fun z ↦ (f_nn z : ℝ≥0∞)) :=
    withDensity_congr_ae (ae_of_all _ fun z ↦ by dsimp only [f_nn, ENNReal.ofReal])
  have hent_eq :
      InformationTheory.diffEntropy P = ((-(∫ z, q z * Real.log (q z)) : ℝ) : EReal) := by
    rw [InformationTheory.diffEntropy_def, InformationTheory.relDiffEntropy_def, hwd,
      TauCeti.boltzmannEntropy_withDensity hq_iff.2.1.aemeasurable.real_toNNReal,
      show (fun z : ℝ ↦ (f_nn z : ℝ) * Real.log (f_nn z)) = fun z : ℝ ↦ q z * Real.log (q z) from
        funext fun z ↦ by simp [f_nn, hq_iff.1 z],
      TauCeti.potentialEnergy_of_integrable h_ent, EReal.coe_neg]
  have hbridge := InformationTheory.klDiv_gaussianReal_eq_neg_diffEntropy_add h2 0
    (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  simp only [NNReal.coe_one, mul_one, sub_zero] at hbridge
  rw [hent_eq, ← EReal.coe_neg, neg_neg, ← EReal.coe_add,
    integral_real_withDensity_of_isProbabilityDensity hq (fun z : ℝ ↦ z ^ 2)] at hbridge
  have h_real := congrArg EReal.toReal hbridge
  rw [EReal.toReal_coe_ennreal, EReal.toReal_coe] at h_real
  rw [h_real, densityKLDiv_stdNormalPDF_eq hq h_ent h_sq]; ring

/-- If a probability density $q$ has integrable second moment and its induced measure admits an
$L^2$ location score, then $z \mapsto q(z) \log q(z)$ is Lebesgue integrable. -/
theorem integrable_mul_log_of_hasLocationScore {q : ℝ → ℝ}
    (hq : IsProbabilityDensity q) (h_sq : Integrable (fun z ↦ z ^ 2 * q z) volume)
    {ρ : Lp ℝ 2 (volume.withDensity (fun z ↦ ENNReal.ofReal (q z)))}
    (hρ : InformationTheory.HasLocationScore
      (volume.withDensity (fun z ↦ ENNReal.ofReal (q z))) ρ) :
    Integrable (fun z ↦ q z * Real.log (q z)) volume := by
  have hq_iff := (isProbabilityDensity_iff q).mp hq
  set P := volume.withDensity (fun z ↦ ENNReal.ofReal (q z))
  have h2 : MemLp id 2 P := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    exact (integrable_real_withDensity_iff_of_isProbabilityDensity hq (fun z : ℝ ↦ z ^ 2)).mpr h_sq
  have htop := hρ.diffEntropy_ne_top h2
  have hbot := hρ.diffEntropy_ne_bot h2
  let f_nn : ℝ → ℝ≥0 := fun z ↦ (q z).toNNReal
  have hwd : P = volume.withDensity (fun z ↦ (f_nn z : ℝ≥0∞)) :=
    withDensity_congr_ae (ae_of_all _ fun z ↦ by dsimp only [f_nn, ENNReal.ofReal])
  have hpe_eq : TauCeti.potentialEnergy (fun z ↦ q z * Real.log (q z)) volume =
      -InformationTheory.diffEntropy P := by
    rw [InformationTheory.diffEntropy_def, InformationTheory.relDiffEntropy_def, neg_neg, hwd,
      TauCeti.boltzmannEntropy_withDensity hq_iff.2.1.aemeasurable.real_toNNReal,
      show (fun z : ℝ ↦ (f_nn z : ℝ) * Real.log (f_nn z)) = fun z : ℝ ↦ q z * Real.log (q z) from
        funext fun z ↦ by simp [f_nn, hq_iff.1 z]]
  have h_meas : AEStronglyMeasurable (fun z ↦ q z * Real.log (q z)) volume :=
    (hq_iff.2.1.aemeasurable.mul
      (Real.measurable_log.comp_aemeasurable hq_iff.2.1.aemeasurable)).aestronglyMeasurable
  rw [TauCeti.integrable_iff_potentialEnergy_ne_top_and_ne_bot h_meas, hpe_eq]
  exact ⟨fun h ↦ hbot (EReal.neg_eq_top_iff.mp h), fun h ↦ htop (EReal.neg_eq_bot_iff.mp h)⟩

/-- **Corollary 1, Case 1** (`\label{prop:without_smooth}`, bounded-Fisher-information branch,
`ITW_v3_extended.tex`, lines 485–494, 726–746): if $p_n$ is a sequence of probability densities
with uniformly bounded fourth moments, second moments converging to $1$, pointwise characteristic
function convergence $\widehat{p}_n(\omega) \to \widehat{\phi}(\omega)$, and
`HasUniformBoundedFisherInfo p`, then
$$\lim_{n \to \infty} D(p_n \| \phi) = 0.$$ -/
theorem tendsto_densityKLDiv_stdNormalPDF_zero_of_hasUniformBoundedFisherInfo
    {p : ℕ → ℝ → ℝ} (hp : ∀ n, IsProbabilityDensity (p n))
    (hp_mom4 : ∃ B₄ ≥ 0, ∀ᶠ n in atTop,
      Integrable (fun z ↦ z ^ 4 * p n z) volume ∧ ∫ z, z ^ 4 * p n z ≤ B₄)
    (hp_mom2 : Tendsto (fun n ↦ ∫ z, z ^ 2 * p n z) atTop (𝓝 1))
    (hcf : ∀ ω,
      Tendsto (fun n ↦ densityCharFun (p n) ω) atTop (𝓝 (densityCharFun stdNormalPDF ω)))
    (h_fisher : HasUniformBoundedFisherInfo p) :
    Tendsto (fun n ↦ densityKLDiv (p n) stdNormalPDF) atTop (𝓝 0) := by
  obtain ⟨N₀, I₀, hI₀, hN₀⟩ := (hasUniformBoundedFisherInfo_iff p).mp h_fisher
  obtain ⟨B₄, _hB₄, hp4⟩ := hp_mom4
  let P : ℕ → Measure ℝ := fun n ↦ volume.withDensity (fun z ↦ ENNReal.ofReal (p n z))
  have hscore : ∀ᶠ n in atTop,
      (∃ ρ : Lp ℝ 2 (P n), InformationTheory.HasLocationScore (P n) ρ) ∧
      MemLp id 2 (P n) ∧ (InformationTheory.locationFisherInfo (P n)).toReal ≤ I₀ ∧
      densityKLDiv (p n) stdNormalPDF =
        (InformationTheory.klDiv (P n) (gaussianReal 0 1)).toReal := by
    filter_upwards [eventually_ge_atTop N₀, hp4] with n hn ⟨hn4_int, _⟩
    have hpn := (isProbabilityDensity_iff (p n)).mp (hp n)
    obtain ⟨hdiff, hder_int, hJ_int, hJ_le⟩ := hN₀ n hn
    have hρ := InformationTheory.hasLocationScore_withDensity_of_differentiable
      hdiff hpn.1 hpn.2.2 hder_int hJ_int
    have hpn_sq : Integrable (fun z ↦ z ^ 2 * p n z) volume :=
      integrable_sq_mul_of_isProbabilityDensity_of_pow_four (hp n) hn4_int
    have h2 : MemLp id 2 (P n) := by
      rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
      exact (integrable_real_withDensity_iff_of_isProbabilityDensity (hp n)
        (fun z : ℝ ↦ z ^ 2)).mpr hpn_sq
    have hI_le : (InformationTheory.locationFisherInfo (P n)).toReal ≤ I₀ := by
      dsimp only [P]
      rw [InformationTheory.locationFisherInfo_withDensity_of_differentiable
        hdiff hpn.1 hpn.2.2 hder_int hJ_int]
      exact ENNReal.toReal_le_of_le_ofReal hI₀ (ENNReal.ofReal_le_ofReal hJ_le)
    have hpn_ent : Integrable (fun z ↦ p n z * Real.log (p n z)) volume :=
      integrable_mul_log_of_hasLocationScore (hp n) hpn_sq hρ
    exact ⟨⟨_, hρ⟩, h2, hI_le,
      (toReal_klDiv_withDensity_eq_densityKLDiv (hp n) hpn_ent hpn_sq).symm⟩
  have hmom_P : Tendsto (fun n ↦ ∫ z, z ^ 2 ∂(P n)) atTop (𝓝 1) :=
    hp_mom2.congr fun n ↦
      (integral_real_withDensity_of_isProbabilityDensity (hp n) (fun z : ℝ ↦ z ^ 2)).symm
  have hsm_P : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦
        (InformationTheory.klDiv
          (((P n).map (fun z ↦ Real.sqrt (1 - ε) * z)) ∗ gaussianReal 0 ε.toNNReal)
          (gaussianReal 0 1)).toReal) atTop (𝓝 0) := fun ε hε ↦ by
    have hthm2 := tendsto_densityKLDiv_smoothedDensity_stdNormalPDF_zero
      hε.1 hε.2 hp ⟨B₄, _hB₄, hp4⟩ hcf
    refine hthm2.congr' ?_
    filter_upwards [hp4] with n ⟨hn4_int, _⟩
    have hsm_prob := isProbabilityDensity_smoothedDensity hε.1 hε.2 (hp n)
    have hsm4 := (integrable_and_integral_pow_four_smoothedDensity_le
      hε.1 hε.2 (hp n) hn4_int).1
    have hsm_sq := integrable_sq_mul_of_isProbabilityDensity_of_pow_four hsm_prob hsm4
    have hsm_ent := integrable_mul_log_of_isProbabilityDensity_of_le hsm_prob
      (smoothedDensity_le_inv_sqrt_two_pi_mul hε.1 hε.2 (hp n)) hsm_sq
    dsimp only [P]
    rw [← withDensity_smoothedDensity_eq_conv_gaussianReal hε.1 hε.2 (hp n),
      toReal_klDiv_withDensity_eq_densityKLDiv hsm_prob hsm_ent hsm_sq]
  have hkl_lim := tendsto_klDiv_zero_of_smoothed_of_locationFisherInfo_le
    (hscore.mono fun _ ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩) hmom_P hsm_P
  exact hkl_lim.congr' (hscore.mono fun _ ⟨_, _, _, h4⟩ ↦ h4.symm)

/-- **Corollary 1** (`\label{prop:without_smooth}`, characteristic-function form,
`ITW_v3_extended.tex`, lines 485–498, 723–766): under `HasSmoothNormalizedDensity p` (either
uniformly bounded Fisher information or uniformly bounded first derivative), uniformly bounded
fourth moments, second moments converging to $1$, and pointwise characteristic-function convergence
$\widehat{p}_n(\omega) \to \widehat{\phi}(\omega)$,
$$\lim_{n \to \infty} D(p_n \| \phi) = 0.$$ -/
theorem tendsto_densityKLDiv_stdNormalPDF_zero_of_hasSmoothNormalizedDensity
    {p : ℕ → ℝ → ℝ} (hp : ∀ n, IsProbabilityDensity (p n))
    (hp_mom4 : ∃ B₄ ≥ 0, ∀ᶠ n in atTop,
      Integrable (fun z ↦ z ^ 4 * p n z) volume ∧ ∫ z, z ^ 4 * p n z ≤ B₄)
    (hp_mom2 : Tendsto (fun n ↦ ∫ z, z ^ 2 * p n z) atTop (𝓝 1))
    (hcf : ∀ ω,
      Tendsto (fun n ↦ densityCharFun (p n) ω) atTop (𝓝 (densityCharFun stdNormalPDF ω)))
    (hsmooth : HasSmoothNormalizedDensity p) :
    Tendsto (fun n ↦ densityKLDiv (p n) stdNormalPDF) atTop (𝓝 0) := by
  rcases (hasSmoothNormalizedDensity_iff p).mp hsmooth with h_fisher | h_deriv
  · exact tendsto_densityKLDiv_stdNormalPDF_zero_of_hasUniformBoundedFisherInfo
      hp hp_mom4 hp_mom2 hcf h_fisher
  · exact tendsto_densityKLDiv_stdNormalPDF_zero_of_hasUniformBoundedDensityDeriv
      hp hp_mom4 hcf h_deriv

/-- **Corollary 1** (`\label{prop:without_smooth}`, method-of-moments form,
`ITW_v3_extended.tex`, lines 485–498, 723–766): if $p_n$ is a sequence of probability densities
satisfying `HasSmoothNormalizedDensity p` whose raw moments eventually exist and converge to those
of the standard normal density $\phi$, then
$$\lim_{n \to \infty} D(p_n \| \phi) = 0.$$ -/
theorem tendsto_densityKLDiv_stdNormalPDF_zero_of_hasSmoothNormalizedDensity_of_moments
    {p : ℕ → ℝ → ℝ} (hp : ∀ n, IsProbabilityDensity (p n))
    (hp_int : ∀ k : ℕ, ∀ᶠ n in atTop, Integrable (fun z ↦ z ^ k * p n z) volume)
    (hmom : ∀ k : ℕ, Tendsto (fun n ↦ ∫ z, z ^ k * p n z) atTop
      (𝓝 (∫ z, z ^ k * stdNormalPDF z)))
    (hsmooth : HasSmoothNormalizedDensity p) :
    Tendsto (fun n ↦ densityKLDiv (p n) stdNormalPDF) atTop (𝓝 0) := by
  set L₄ := ∫ z, z ^ 4 * stdNormalPDF z
  have hL₄_nn : 0 ≤ L₄ :=
    integral_nonneg fun z ↦ mul_nonneg (by positivity) (stdNormalPDF_nonneg z)
  have hev4 : ∀ᶠ n in atTop, ∫ z, z ^ 4 * p n z < L₄ + 1 :=
    (hmom 4).eventually (gt_mem_nhds (by linarith : L₄ < L₄ + 1))
  have hφ_sq : ∫ z, z ^ 2 * stdNormalPDF z = 1 := by
    rw [← integral_real_withDensity_of_isProbabilityDensity isProbabilityDensity_stdNormalPDF,
      withDensity_stdNormalPDF_eq_gaussianReal]
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hmom2 : Tendsto (fun n ↦ ∫ z, z ^ 2 * p n z) atTop (𝓝 1) := by
    rw [← hφ_sq]; exact hmom 2
  exact tendsto_densityKLDiv_stdNormalPDF_zero_of_hasSmoothNormalizedDensity hp
    ⟨L₄ + 1, by positivity, (hp_int 4).and (hev4.mono fun _ h ↦ h.le)⟩
    hmom2 (tendsto_densityCharFun_of_moments hp hp_int hmom) hsmooth

end Papers.arxiv_2605_07107
