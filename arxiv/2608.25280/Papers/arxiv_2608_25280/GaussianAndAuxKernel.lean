module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Han, Vicki Modisette, Ting Li, Akidul
   Haque, "Empirical-Bayes Elastic-Net Computation for Exponential Random Graph Models",
   arXiv:2608.25280 (v1), https://arxiv.org/abs/2608.25280. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25280.PopulationMCMC
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Kernel.Composition.Power

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Multivariate Gaussian Innovation Bridge and $L$-Step Auxiliary ERGM Kernel Power

This module complements `PopulationMCMC.lean` with two concrete specializations of Algorithm 1,
**Theorem 3**,
and the sharp $H$-chain **Proposition 2** from Section 3 of
Han, Modisette, Li, and Haque (`arXiv:2608.25280v1`):

1. **Multivariate Gaussian Innovation $\epsilon \sim N_p(0, S)$**: bridges Algorithm 1 line 6 to
   `TauCeti.Probability.multivariateGaussianPDFReal` via `MeasurableEquiv.toLp 2 (Fin p → ℝ)` and
   `PiLp.volume_preserving_toLp`, proving symmetry, unit normalization, the Algorithm 1 line 9
   log-acceptance ratio identity, the Gaussian version of Theorem 3 together with a concrete
   non-vacuity witness, and the Gaussian one-step Proposition 2 bound.
2. **Literal $L$-Step Auxiliary ERGM Kernel Power $K_{\theta'}^L$**: models the auxiliary network
   simulation $\mu_L(\theta') = K_{\theta'}^L(x_0(\theta'), \cdot)$ via kernel powers
   `K_aux θ' ^ L` from `TauCeti.Probability.Kernel.Composition.Power`, proving measurability and
   the kernel-power one-step version of Proposition 2.

## Main declarations

* `gaussianInnovationDensity`, `integral_gaussianInnovationDensity_eq_one`,
  `log_exchangeAcceptProb_condGauss_gaussian`, `log_exchangeAcceptProb_condGauss_gaussian_sub`,
  `theorem_ideal_population_invariance_gaussian`,
  `exists_ideal_population_invariance_gaussian_witness`,
  `prop_auxiliary_perturbation_one_step_gaussian`: multivariate Gaussian innovation bridge.
* `measurable_kernel_pow`, `auxLawFromKernel`, `pmf_auxLawFromKernel_eq`,
  `prop_auxiliary_perturbation_one_step_kernel`: $L$-step auxiliary ERGM kernel power
  formulation.

## Source correspondence

* `main.tex` (`\label{sec:algorithms}`, Section 3):
  - Algorithm 1 line 6 ($\epsilon \sim N_p(0, S)$) and line 9 (log-acceptance ratio):
    `gaussianInnovationDensity`, `log_exchangeAcceptProb_condGauss_gaussian`,
    `log_exchangeAcceptProb_condGauss_gaussian_sub`.
  - Theorem 3:
    `theorem_ideal_population_invariance_gaussian`,
    `exists_ideal_population_invariance_gaussian_witness`.
  - Proposition 2:
    `prop_auxiliary_perturbation_one_step_gaussian`,
    `prop_auxiliary_perturbation_one_step_kernel`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2608_25280

/-! ### 1. Multivariate Gaussian Innovation Bridge (Algorithm 1 line 6) -/

/-- Multivariate normal innovation density $\varphi_S(u)$ on $\mathbb{R}^p$ corresponding to
$\epsilon \sim N_p(0, S)$ in Algorithm 1 line 6, bridged to
`TauCeti.Probability.multivariateGaussianPDFReal` via `MeasurableEquiv.toLp 2 (Fin p → ℝ)`. -/
def gaussianInnovationDensity {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (u : Fin p → ℝ) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal 0 S (MeasurableEquiv.toLp 2 (Fin p → ℝ) u)

theorem gaussianInnovationDensity_def {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (u : Fin p → ℝ) :
    gaussianInnovationDensity S u =
      TauCeti.Probability.multivariateGaussianPDFReal 0 S
        (MeasurableEquiv.toLp 2 (Fin p → ℝ) u) := rfl

theorem gaussianInnovationDensity_nonneg {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (u : Fin p → ℝ) :
    0 ≤ gaussianInnovationDensity S u :=
  TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 S _

theorem gaussianInnovationDensity_pos {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (u : Fin p → ℝ) : 0 < gaussianInnovationDensity S u :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos hS.det_pos 0 _

theorem measurable_gaussianInnovationDensity {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) :
    Measurable (gaussianInnovationDensity S) :=
  (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 S).comp
    (MeasurableEquiv.toLp 2 (Fin p → ℝ)).measurable

theorem gaussianInnovationDensity_symm {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (u : Fin p → ℝ) :
    gaussianInnovationDensity S (-u) = gaussianInnovationDensity S u := by
  have hneg : MeasurableEquiv.toLp 2 (Fin p → ℝ) (-u) =
      -MeasurableEquiv.toLp 2 (Fin p → ℝ) u := rfl
  rw [gaussianInnovationDensity_def, gaussianInnovationDensity_def, hneg,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  simp only [sub_zero, map_neg, inner_neg_neg]

private theorem lintegral_gaussianInnovationDensity_eq_one {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) :
    (∫⁻ u : Fin p → ℝ, ENNReal.ofReal (gaussianInnovationDensity S u) ∂volume) = 1 := by
  let e := MeasurableEquiv.toLp 2 (Fin p → ℝ)
  have he_mp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin p)
  have hl : (∫⁻ u : Fin p → ℝ, ENNReal.ofReal (gaussianInnovationDensity S u) ∂volume) =
      ∫⁻ x : EuclideanSpace ℝ (Fin p),
        TauCeti.Probability.multivariateGaussianPDF 0 S x ∂volume := by
    rw [← he_mp.lintegral_comp_emb e.measurableEmbedding]
    refine lintegral_congr fun u ↦ ?_
    rw [gaussianInnovationDensity_def, TauCeti.Probability.multivariateGaussianPDF_def]
  rw [hl, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0, measure_univ]

theorem integrable_gaussianInnovationDensity {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) : Integrable (gaussianInnovationDensity S) := by
  refine ⟨(measurable_gaussianInnovationDensity S).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hrew : (fun u : Fin p → ℝ ↦ ENNReal.ofReal ‖gaussianInnovationDensity S u‖) =
      fun u ↦ ENNReal.ofReal (gaussianInnovationDensity S u) := by
    ext u; rw [Real.norm_of_nonneg (gaussianInnovationDensity_nonneg S u)]
  rw [hrew, lintegral_gaussianInnovationDensity_eq_one hS]
  exact ENNReal.one_lt_top

theorem integral_gaussianInnovationDensity_eq_one {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) : ∫ u : Fin p → ℝ, gaussianInnovationDensity S u = 1 := by
  have h1 := ofReal_integral_eq_lintegral_ofReal (integrable_gaussianInnovationDensity hS)
    (Eventually.of_forall (gaussianInnovationDensity_nonneg S))
  rw [lintegral_gaussianInnovationDensity_eq_one hS, ← ENNReal.ofReal_one] at h1
  have hnonneg : 0 ≤ ∫ u : Fin p → ℝ, gaussianInnovationDensity S u :=
    integral_nonneg (gaussianInnovationDensity_nonneg S)
  exact (ENNReal.ofReal_eq_ofReal_iff hnonneg zero_le_one).mp h1

/-- **Theorem 3** (`\label{thm:ideal-population-invariance}`, multivariate Gaussian innovation
specialization $\epsilon \sim N_p(0, S)$): for any positive-definite proposal covariance $S$, the
Algorithm 1 population exchange–Gibbs kernel preserves $\Pi_H$. -/
theorem theorem_ideal_population_invariance_gaussian {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    {p H : ℕ} (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    (idealPopExchangeGibbsKernel s y hlam1 hlam2 hH γ
      (measurable_gaussianInnovationDensity S) (gaussianInnovationDensity_nonneg S)
      (integrable_gaussianInnovationDensity hS)
      (integral_gaussianInnovationDensity_eq_one hS)).Invariant
      (Measure.pi fun _ : Fin H ↦ ergmAugPosteriorMeasure s y lam1 lam2) :=
  theorem_ideal_population_invariance s y hlam1 hlam2 hH γ
    (measurable_gaussianInnovationDensity S) (gaussianInnovationDensity_nonneg S)
    (integrable_gaussianInnovationDensity hS) (integral_gaussianInnovationDensity_eq_one hS)
    (gaussianInnovationDensity_symm S)

/-- **Proposition 2** (`\label{prop:auxiliary-perturbation}`, Gaussian-innovation one-step
perturbation bound): for any positive-definite covariance $S$,
$\mathrm{tvDist}(P_L(z), P(z)) \le H\,\varepsilon_L$. -/
theorem prop_auxiliary_perturbation_one_step_gaussian {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {μ_L : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_L θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_L θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_L θ' y' = 1)
    {ε_L : ℝ} (hε : 0 ≤ ε_L)
    (htv_aux : ∀ θ' : Fin p → ℝ,
      let P_L_aux : Measure 𝒴 := (PMF.ofFintype (fun y' ↦ ENNReal.ofReal (μ_L θ' y')) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun y' _ ↦ hμ_nn θ' y'), hμ_sum θ',
          ENNReal.ofReal_one])).toMeasure
      tvDist P_L_aux (ergmMeasure s θ') ≤ ε_L)
    (z : Fin H → ChainState p) :
    tvDist
      (popExchangeGibbsKernel s y hlam1 hlam2 hH γ
        (measurable_gaussianInnovationDensity S) (gaussianInnovationDensity_nonneg S)
        (integrable_gaussianInnovationDensity hS) (integral_gaussianInnovationDensity_eq_one hS)
        hμ_meas hμ_nn hμ_sum z)
      (idealPopExchangeGibbsKernel s y hlam1 hlam2 hH γ
        (measurable_gaussianInnovationDensity S) (gaussianInnovationDensity_nonneg S)
        (integrable_gaussianInnovationDensity hS) (integral_gaussianInnovationDensity_eq_one hS)
        z) ≤ (H : ℝ) * ε_L :=
  prop_auxiliary_perturbation_one_step s y hlam1 hlam2 hH γ
    (measurable_gaussianInnovationDensity S) (gaussianInnovationDensity_nonneg S)
    (integrable_gaussianInnovationDensity hS) (integral_gaussianInnovationDensity_eq_one hS)
    hμ_meas hμ_nn hμ_sum hε htv_aux z

/-- Algorithm 1 line 9 log-acceptance ratio with conditional
Gaussian prior $\pi(\theta_h \mid t_h, \lambda_2)$ and symmetric Gaussian differential-evolution
proposal density. -/
theorem log_exchangeAcceptProb_condGauss_gaussian {𝒴 : Type*} {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y y' : 𝒴) {lam2 : ℝ} (hlam2 : 0 < lam2)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (hH : 3 ≤ H) (γ : ℝ)
    (θpop : Fin H → Fin p → ℝ) (h : Fin H) (t_h θ θ' : Fin p → ℝ) :
    Real.log (exchangeAcceptProb s y y' (condGaussPrior lam2 t_h)
        (popDEProposalDensity γ (gaussianInnovationDensity S) θpop h) θ θ') =
      min 0 (dotProduct (θ - θ') (s y' - s y) +
        Real.log (condGaussPrior lam2 t_h θ' / condGaussPrior lam2 t_h θ)) := by
  have hcard_pos : 0 < ((admissiblePairs H h).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (admissiblePairs_nonempty hH h))
  have hsum_pos : 0 < ∑ q ∈ admissiblePairs H h,
      gaussianInnovationDensity S (θ' - θ - γ • (θpop q.1 - θpop q.2)) :=
    Finset.sum_pos (fun _ _ ↦ gaussianInnovationDensity_pos hS _) (admissiblePairs_nonempty hH h)
  have hprop_pos : 0 < popDEProposalDensity γ (gaussianInnovationDensity S) θpop h θ θ' := by
    rw [popDEProposalDensity_def]
    exact mul_pos (inv_pos.mpr hcard_pos) hsum_pos
  exact log_exchangeAcceptProb_of_symm s y y' (condGaussPrior_pos hlam2 t_h θ)
    (condGaussPrior_pos hlam2 t_h θ')
    (popDEProposalDensity_symm γ (gaussianInnovationDensity_symm S) θpop h θ θ').symm
    hprop_pos.ne'

/-- Difference-of-logs form of `log_exchangeAcceptProb_condGauss_gaussian` matching Algorithm 1
line 9. -/
theorem log_exchangeAcceptProb_condGauss_gaussian_sub {𝒴 : Type*} {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y y' : 𝒴) {lam2 : ℝ} (hlam2 : 0 < lam2)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (hH : 3 ≤ H) (γ : ℝ)
    (θpop : Fin H → Fin p → ℝ) (h : Fin H) (t_h θ θ' : Fin p → ℝ) :
    Real.log (exchangeAcceptProb s y y' (condGaussPrior lam2 t_h)
        (popDEProposalDensity γ (gaussianInnovationDensity S) θpop h) θ θ') =
      min 0 (dotProduct (θ - θ') (s y' - s y) +
        (Real.log (condGaussPrior lam2 t_h θ') - Real.log (condGaussPrior lam2 t_h θ))) := by
  rw [log_exchangeAcceptProb_condGauss_gaussian s y y' hlam2 hS hH γ θpop h t_h θ θ',
    Real.log_div (condGaussPrior_pos hlam2 t_h θ').ne' (condGaussPrior_pos hlam2 t_h θ).ne']

/-- Concrete non-degenerate non-vacuity witness for **Theorem 3** on `SimpleGraph (Fin 3)` with
$p = 2$, $H = 3$,
$\lambda_1 = \lambda_2 = 1$, $\gamma = 1/2$, and Gaussian innovation covariance $S = I_2$: the
$3$-chain product augmented posterior `PiH` is a probability measure, the ideal Algorithm 1 kernel
`P` is a Markov kernel, and `P.Invariant PiH` holds jointly. -/
theorem exists_ideal_population_invariance_gaussian_witness :
    let s : SimpleGraph (Fin 3) → Fin 2 → ℝ := fun G _ ↦ edgeCountSimpleGraph G
    let y : SimpleGraph (Fin 3) := ⊤
    let lam1 : ℝ := 1
    let lam2 : ℝ := 1
    let hlam1 : 0 < lam1 := by norm_num
    let hlam2 : 0 < lam2 := by norm_num
    let hH : 3 ≤ (3 : ℕ) := by norm_num
    let γ : ℝ := 1 / 2
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let hS : S.PosDef := Matrix.PosDef.one
    let P := idealPopExchangeGibbsKernel s y hlam1 hlam2 hH γ
      (measurable_gaussianInnovationDensity S) (gaussianInnovationDensity_nonneg S)
      (integrable_gaussianInnovationDensity hS) (integral_gaussianInnovationDensity_eq_one hS)
    let PiH := Measure.pi fun _ : Fin 3 ↦ ergmAugPosteriorMeasure s y lam1 lam2
    IsProbabilityMeasure PiH ∧ IsMarkovKernel P ∧ P.Invariant PiH := by
  intro s y lam1 lam2 hlam1 hlam2 hH γ S hS P PiH
  have : IsProbabilityMeasure (ergmAugPosteriorMeasure s y lam1 lam2) :=
    isProbabilityMeasure_ergmAugPosteriorMeasure s y hlam1 hlam2
  exact ⟨inferInstance, inferInstance,
    theorem_ideal_population_invariance_gaussian s y hlam1 hlam2 hH γ hS⟩

/-! ### 2. Literal $L$-Step Auxiliary ERGM Kernel Power Formulation -/

private lemma lintegral_fintype_singleton {𝒴 : Type*} [Fintype 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (ν : Measure 𝒴) (f : 𝒴 → ℝ≥0∞) :
    ∫⁻ z : 𝒴, f z ∂ν = ∑ z : 𝒴, f z * ν {z} := by
  classical
  have hind : ∀ s : Finset 𝒴,
      (∫⁻ z : 𝒴, ∑ x ∈ s, ({x} : Set 𝒴).indicator (fun _ ↦ f x) z ∂ν) =
        ∑ x ∈ s, f x * ν {x} := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      simp_rw [Finset.sum_insert hx]
      rw [lintegral_add_left (measurable_const.indicator (measurableSet_singleton x)),
        lintegral_indicator (measurableSet_singleton x), setLIntegral_const, ih]
  have hfun : f = fun z : 𝒴 ↦ ∑ x ∈ Finset.univ, ({x} : Set 𝒴).indicator (fun _ ↦ f x) z := by
    ext z
    rw [Finset.sum_eq_single z]
    · simp
    · intro w _ hw; simp [hw.symm]
    · intro hz; exact absurd (Finset.mem_univ z) hz
  conv_lhs => rw [hfun]
  exact hind Finset.univ

/-- Measurability of $L$-step auxiliary ERGM kernel transition probabilities
$\theta' \mapsto K_{\theta'}^L(x, \{y'\})$ on a finite network space $\mathcal{Y}$. -/
theorem measurable_kernel_pow {𝒴 : Type*} [Finite 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {p : ℕ} (K_aux : (Fin p → ℝ) → Kernel 𝒴 𝒴)
    (hK_meas : ∀ x y' : 𝒴, Measurable (fun θ' ↦ K_aux θ' x {y'})) :
    ∀ (L : ℕ) (x y' : 𝒴), Measurable (fun θ' ↦ (K_aux θ' ^ L) x {y'})
  | 0, x, y' => by
      simp_rw [pow_zero, ProbabilityTheory.Kernel.one_def, Kernel.id_apply]; exact measurable_const
  | L + 1, x, y' => by
      have := Fintype.ofFinite 𝒴
      have hih := fun z ↦ measurable_kernel_pow K_aux hK_meas L z y'
      have heq : (fun θ' ↦ (K_aux θ' ^ (L + 1)) x {y'}) =
          fun θ' ↦ ∑ z : 𝒴, (K_aux θ' ^ L) z {y'} * K_aux θ' x {z} := by
        ext θ'
        rw [pow_succ]; change ((K_aux θ' ^ L) ∘ₖ K_aux θ') x {y'} = _
        rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton y'), lintegral_fintype_singleton]
      rw [heq]; exact Finset.measurable_sum Finset.univ fun z _ ↦ (hih z).mul (hK_meas x z)

/-- Real-valued auxiliary law $\mu_L(\theta', y') = K_{\theta'}^L(x_0(\theta'), \{y'\})$
generated by $L$ transitions of an auxiliary ERGM Markov kernel `K_aux θ'` starting from `x₀ θ'`. -/
def auxLawFromKernel {𝒴 : Type*} [MeasurableSpace 𝒴] {p : ℕ}
    (K_aux : (Fin p → ℝ) → Kernel 𝒴 𝒴) (L : ℕ) (x₀ : (Fin p → ℝ) → 𝒴)
    (θ' : Fin p → ℝ) (y' : 𝒴) : ℝ :=
  ((K_aux θ' ^ L) (x₀ θ') {y'}).toReal

theorem auxLawFromKernel_def {𝒴 : Type*} [MeasurableSpace 𝒴] {p : ℕ}
    (K_aux : (Fin p → ℝ) → Kernel 𝒴 𝒴) (L : ℕ) (x₀ : (Fin p → ℝ) → 𝒴)
    (θ' : Fin p → ℝ) (y' : 𝒴) :
    auxLawFromKernel K_aux L x₀ θ' y' = ((K_aux θ' ^ L) (x₀ θ') {y'}).toReal := rfl

theorem auxLawFromKernel_nonneg {𝒴 : Type*} [MeasurableSpace 𝒴] {p : ℕ}
    (K_aux : (Fin p → ℝ) → Kernel 𝒴 𝒴) (L : ℕ) (x₀ : (Fin p → ℝ) → 𝒴)
    (θ' : Fin p → ℝ) (y' : 𝒴) :
    0 ≤ auxLawFromKernel K_aux L x₀ θ' y' :=
  ENNReal.toReal_nonneg

theorem auxLawFromKernel_sum {𝒴 : Type*} [Fintype 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {p : ℕ} (K_aux : (Fin p → ℝ) → Kernel 𝒴 𝒴)
    [∀ θ', IsMarkovKernel (K_aux θ')] (L : ℕ) (x₀ : (Fin p → ℝ) → 𝒴) (θ' : Fin p → ℝ) :
    ∑ y' : 𝒴, auxLawFromKernel K_aux L x₀ θ' y' = 1 := by
  have : IsMarkovKernel (K_aux θ' ^ L) := ProbabilityTheory.IsMarkovKernel.pow _ _
  simp_rw [auxLawFromKernel_def]
  rw [← ENNReal.toReal_sum (fun y' _ ↦ measure_ne_top _ _),
    MeasureTheory.sum_measure_singleton, Finset.coe_univ, measure_univ, ENNReal.toReal_one]

theorem measurable_auxLawFromKernel {𝒴 : Type*} [Finite 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {p : ℕ} (K_aux : (Fin p → ℝ) → Kernel 𝒴 𝒴)
    (hK_meas : ∀ x y' : 𝒴, Measurable (fun θ' ↦ K_aux θ' x {y'}))
    (L : ℕ) {x₀ : (Fin p → ℝ) → 𝒴} (hx₀ : Measurable x₀) (y' : 𝒴) :
    Measurable (fun θ' ↦ auxLawFromKernel K_aux L x₀ θ' y') := by
  classical
  have := Fintype.ofFinite 𝒴
  have heq : (fun θ' ↦ auxLawFromKernel K_aux L x₀ θ' y') =
      fun θ' ↦ ∑ x : 𝒴, if x₀ θ' = x then ((K_aux θ' ^ L) x {y'}).toReal else 0 := by
    ext θ'
    rw [Finset.sum_eq_single (x₀ θ')]
    · simp [auxLawFromKernel_def]
    · intro x _ hx; simp [hx.symm]
    · intro hx; exact absurd (Finset.mem_univ (x₀ θ')) hx
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun x _ ↦ ?_
  exact Measurable.ite (hx₀ (measurableSet_singleton x))
    ((measurable_kernel_pow K_aux hK_meas L x y').ennreal_toReal) measurable_const

theorem pmf_auxLawFromKernel_eq {𝒴 : Type*} [Fintype 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {p : ℕ} (K_aux : (Fin p → ℝ) → Kernel 𝒴 𝒴)
    [∀ θ', IsMarkovKernel (K_aux θ')] (L : ℕ) (x₀ : (Fin p → ℝ) → 𝒴) (θ' : Fin p → ℝ) :
    (PMF.ofFintype (fun y' ↦ ENNReal.ofReal (auxLawFromKernel K_aux L x₀ θ' y')) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun y' _ ↦ auxLawFromKernel_nonneg K_aux L x₀ θ' y'),
        auxLawFromKernel_sum K_aux L x₀ θ', ENNReal.ofReal_one])).toMeasure =
      (K_aux θ' ^ L) (x₀ θ') := by
  have : IsMarkovKernel (K_aux θ' ^ L) := ProbabilityTheory.IsMarkovKernel.pow _ _
  refine Measure.ext_iff_singleton.mpr fun y' ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y'),
    PMF.ofFintype_apply, auxLawFromKernel_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- **Proposition 2** (`\label{prop:auxiliary-perturbation}`, literal $L$-step auxiliary ERGM
kernel power one-step bound): if the $L$-step auxiliary kernel $K_{\theta'}^L$ approximates
$\pi(\cdot \mid \theta')$ within $\varepsilon_L \ge 0$ in total variation uniformly over
$(\theta', x)$, then the $H$-chain Algorithm 1 kernel $P_L$ built from
$\mu_L(\theta') = K_{\theta'}^L(x_0(\theta'), \cdot)$ satisfies
$\mathrm{tvDist}(P_L(z), P(z)) \le H\,\varepsilon_L$. -/
theorem prop_auxiliary_perturbation_one_step_kernel {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    (K_aux : (Fin p → ℝ) → Kernel 𝒴 𝒴) [∀ θ', IsMarkovKernel (K_aux θ')]
    (hK_meas : ∀ x y' : 𝒴, Measurable (fun θ' ↦ K_aux θ' x {y'}))
    (L : ℕ) {x₀ : (Fin p → ℝ) → 𝒴} (hx₀ : Measurable x₀)
    {ε_L : ℝ} (hε : 0 ≤ ε_L)
    (htv_kernel : ∀ (θ' : Fin p → ℝ) (x : 𝒴),
      tvDist ((K_aux θ' ^ L) x) (ergmMeasure s θ') ≤ ε_L)
    (z : Fin H → ChainState p) :
    tvDist
      (popExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
        (measurable_auxLawFromKernel K_aux hK_meas L hx₀)
        (auxLawFromKernel_nonneg K_aux L x₀)
        (auxLawFromKernel_sum K_aux L x₀) z)
      (idealPopExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one z) ≤
      (H : ℝ) * ε_L :=
  prop_auxiliary_perturbation_one_step s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
    (measurable_auxLawFromKernel K_aux hK_meas L hx₀)
    (auxLawFromKernel_nonneg K_aux L x₀)
    (auxLawFromKernel_sum K_aux L x₀)
    hε
    (fun θ' ↦ by
      dsimp only
      rw [pmf_auxLawFromKernel_eq K_aux L x₀ θ']
      exact htv_kernel θ' (x₀ θ'))
    z

end Papers.arxiv_2608_25280

end
