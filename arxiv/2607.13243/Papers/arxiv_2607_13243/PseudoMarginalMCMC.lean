module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, Michael Y. Li,
   "MCMC Methods for Parameter Inference in Structurally Nonidentifiable Models",
   arXiv:2607.13243 (v1), https://arxiv.org/abs/2607.13243. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.MarkovChain.HarrisErgodic
public import PaperLib.Probability.MonteCarlo.Ergodicity
public import Papers.arxiv_2607_13243.PseudoMarginalKernel

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.Subtype
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Pseudo-Marginal MCMC Convergence, Rational Model Bundle, and Uniform Regularity

Formalizes the total-variation convergence, Harris recurrence, and finite-sample reconstruction
error decomposition of Algorithm `\label{alg:IAPMCMC}` (`\label{thm:weak-tv}`,
`\eqref{eq:weak-tv}`), the bundled model hypotheses, and the uniformly
regular smooth compact foliation geometric convergence corollary (Section 3.2.3, L2919–2987).

## Main declarations

- **Convergence**:
  `tendsto_tvDist_pow_pseudoMarginalKernel_comp_zero`,
  `tendsto_tvDist_pow_pseudoMarginalKernel_apply_zero`,
  `isHarrisRecurrent_pseudoMarginalKernel`, `tvDist_resampledMarginalLaw_le`,
  `jointResamplingKernel_comp_pseudoMarginalTarget_eq`, `tvDist_reconstructedChainLaw_le`,
  `tendsto_tvDist_reconstructedChainLaw_zero`.
- **Rational model bundle**: `PseudoMarginalAssumptions`,
  `PseudoMarginalAssumptions.convergence_summary`.
- **Uniform regularity foliation corollary**: `coareaJacobian_ge_pow_of_minSingularValue`,
  `tvDist_resampledMarginalLaw_le_of_uniform_bound`, `isDoeblinMinorized_mhKernel_of_pos_bounds`,
  `thm_uniformlyRegular_foliation_ergodic`.

## Source correspondence

- `Journal_of_Computational_and_Graphical_Statistics_template.tex`:
  Section 3.2.3, Assumption `\label{ass:rational}`, Theorem `\label{thm:weak-tv}`
  (`\eqref{eq:weak-tv}`), Algorithm `\label{alg:IAPMCMC}`, and the uniform-regularity foliation
  corollary (L2919–2987).

## Formalization Notes

- **Conditioning of `U_k` given `\boldsymbol{c}_k` in Theorem `\label{thm:weak-tv}`(iii)**: the
  proof of `\eqref{eq:weak-tv}` assumes `U_k \mid \boldsymbol{c}_k \sim \mu_{N,\boldsymbol{c}_k}`
  to invoke Lemma `\label{lem:3.4}`, which holds when `U` is freshly drawn given
  `\boldsymbol{c}_k` (formalized in `tvDist_resampledMarginalLaw_le`). For the coupled chain
  `(\boldsymbol{c}_k, U_k)` of Algorithm `\label{alg:IAPMCMC}`, resampling `\widehat{\Pi}`
  recovers `\pi` exactly (`jointResamplingKernel_comp_pseudoMarginalTarget_eq`), yielding
  `d_{\mathrm{TV}}(\mathcal{L}(\boldsymbol{\theta}_k), \pi) \to 0` as `k \to \infty`
  (`tendsto_tvDist_reconstructedChainLaw_zero`).
- **Rank notation in Assumption `\label{ass:rational}`(i)**: the prose writes "generic rank `p`"
  where `q` is the target dimension of `\boldsymbol{\xi} : \Theta \to \mathcal{C} \subseteq
  \mathbb{R}^q`.
-/

public section

noncomputable section

open MeasureTheory Measure Set Filter Function ProbabilityTheory
open scoped ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2607_13243

/-! ### 1. Convergence Theorem (`\label{thm:weak-tv}`, `\eqref{eq:weak-tv}`) -/

section ConvergenceTheorem

/-- **Theorem (`\label{thm:weak-tv}`(ii), total-variation convergence from any initial law)**:
for every initial probability distribution `\rho_0` on `\mathcal{C} \times E^N`,
`d_{\mathrm{TV}}(\widetilde{P}^k \circ_m \rho_0, \widehat{\Pi}) \to 0`. -/
theorem tendsto_tvDist_pow_pseudoMarginalKernel_comp_zero {C E : Type*} [MeasurableSpace C]
    [MeasurableSpace E] {μ_C : Measure C} [SigmaFinite μ_C] (hμC : μ_C ≠ 0) (μ_c : Kernel C E)
    [IsMarkovKernel μ_c] {N : ℕ} (hN : 0 < N) {w : C → E → ℝ}
    (hw : Measurable (Function.uncurry w)) (hw_pos : ∀ c x, 0 < w c x) {tildePiC : C → ℝ}
    (hw_int : ∀ᵐ c ∂μ_C, Integrable (w c) (μ_c c))
    (hunbiased : ∀ᵐ c ∂μ_C, ∫ θ, w c θ ∂(μ_c c) = tildePiC c)
    (htilde_int : Integrable tildePiC μ_C) {q : C → C → ℝ}
    (hq : Measurable (Function.uncurry q)) (hq_pos : ∀ c c', 0 < q c c')
    (hq_prob : ∀ c, ∫⁻ c', ENNReal.ofReal (q c c') ∂μ_C = 1)
    (ρ₀ : Measure (C × (Fin N → E))) [IsProbabilityMeasure ρ₀] :
    Tendsto (fun k : ℕ ↦
      tvDist ((pseudoMarginalKernel μ_C μ_c N w q ^ k : Kernel _ _) ∘ₘ ρ₀)
        (pseudoMarginalTarget μ_C μ_c N w)) atTop (𝓝 0) := by
  have : SigmaFinite (pseudoMarginalRefMeasure μ_C μ_c N) :=
    sigmaFinite_pseudoMarginalRefMeasure μ_C μ_c N
  have hw_nn : ∀ c x, 0 ≤ w c x := fun c x ↦ (hw_pos c x).le
  have htilde_nn : ∀ᵐ c ∂μ_C, 0 ≤ tildePiC c :=
    hunbiased.mono fun c hc ↦ hc ▸ integral_nonneg (hw_nn c)
  have hπ_int := integrable_pseudoMarginalEstimator_ref μ_c hN hw hw_nn htilde_nn hw_int
    hunbiased htilde_int
  rw [pseudoMarginalKernel_def, pseudoMarginalTarget_def]
  exact tendsto_tvDist_pow_mhKernel_comp_zero (pseudoMarginalRefMeasure_ne_zero hμC μ_c N)
    (measurable_uncurry_pseudoMarginalEstimator N hw)
    (fun x ↦ pseudoMarginalEstimator_pos hN hw_pos x.1 x.2) hπ_int
    (measurable_proposal_aug_real N hq) (fun x y ↦ hq_pos x.1 y.1)
    (lintegral_proposal_refMeasure_eq_one μ_C μ_c N hq hq_prob) ρ₀

/-- **Theorem (`\label{thm:weak-tv}`(ii), pointwise total-variation convergence)**: for every
initial state `(\boldsymbol{c}_0, U_0) \in \mathcal{C} \times E^N`,
`d_{\mathrm{TV}}(\widetilde{P}^k((\boldsymbol{c}_0, U_0), \cdot), \widehat{\Pi}) \to 0`. -/
theorem tendsto_tvDist_pow_pseudoMarginalKernel_apply_zero {C E : Type*} [MeasurableSpace C]
    [MeasurableSpace E] {μ_C : Measure C} [SigmaFinite μ_C] (hμC : μ_C ≠ 0) (μ_c : Kernel C E)
    [IsMarkovKernel μ_c] {N : ℕ} (hN : 0 < N) {w : C → E → ℝ}
    (hw : Measurable (Function.uncurry w)) (hw_pos : ∀ c x, 0 < w c x) {tildePiC : C → ℝ}
    (hw_int : ∀ᵐ c ∂μ_C, Integrable (w c) (μ_c c))
    (hunbiased : ∀ᵐ c ∂μ_C, ∫ θ, w c θ ∂(μ_c c) = tildePiC c)
    (htilde_int : Integrable tildePiC μ_C) {q : C → C → ℝ}
    (hq : Measurable (Function.uncurry q)) (hq_pos : ∀ c c', 0 < q c c')
    (hq_prob : ∀ c, ∫⁻ c', ENNReal.ofReal (q c c') ∂μ_C = 1)
    (x₀ : C × (Fin N → E)) :
    Tendsto (fun k : ℕ ↦
      tvDist ((pseudoMarginalKernel μ_C μ_c N w q ^ k : Kernel _ _) x₀)
        (pseudoMarginalTarget μ_C μ_c N w)) atTop (𝓝 0) := by
  have : IsMarkovKernel (pseudoMarginalKernel μ_C μ_c N w q) :=
    isMarkovKernel_pseudoMarginalKernel μ_C μ_c N hw hq hq_prob
  exact (tendsto_tvDist_pow_pseudoMarginalKernel_comp_zero hμC μ_c hN hw hw_pos hw_int hunbiased
    htilde_int hq hq_pos hq_prob (Measure.dirac x₀)).congr fun _ ↦
      congrArg (tvDist · _) (Measure.dirac_bind (Kernel.measurable _) x₀)

/-- **Theorem (`\label{thm:weak-tv}`(ii), Harris recurrence)**: the augmented pseudo-marginal
Markov kernel `\widetilde{P}` is Harris recurrent with respect to `\widehat{\Pi}`. -/
theorem isHarrisRecurrent_pseudoMarginalKernel {C E : Type*} [MeasurableSpace C]
    [MeasurableSpace E] {μ_C : Measure C} [SigmaFinite μ_C] (hμC : μ_C ≠ 0) (μ_c : Kernel C E)
    [IsMarkovKernel μ_c] {N : ℕ} (hN : 0 < N) {w : C → E → ℝ}
    (hw : Measurable (Function.uncurry w)) (hw_pos : ∀ c x, 0 < w c x) {tildePiC : C → ℝ}
    (hw_int : ∀ᵐ c ∂μ_C, Integrable (w c) (μ_c c))
    (hunbiased : ∀ᵐ c ∂μ_C, ∫ θ, w c θ ∂(μ_c c) = tildePiC c)
    (htilde_int : Integrable tildePiC μ_C) (hZ_pos : 0 < ∫ c, tildePiC c ∂μ_C)
    {q : C → C → ℝ} (hq : Measurable (Function.uncurry q)) (hq_pos : ∀ c c', 0 < q c c')
    (hq_prob : ∀ c, ∫⁻ c', ENNReal.ofReal (q c c') ∂μ_C = 1) :
    have : IsMarkovKernel (pseudoMarginalKernel μ_C μ_c N w q) :=
      isMarkovKernel_pseudoMarginalKernel μ_C μ_c N hw hq hq_prob
    (pseudoMarginalKernel μ_C μ_c N w q).IsHarrisRecurrent
      (pseudoMarginalTarget μ_C μ_c N w) := by
  have : IsMarkovKernel (pseudoMarginalKernel μ_C μ_c N w q) :=
    isMarkovKernel_pseudoMarginalKernel μ_C μ_c N hw hq hq_prob
  have hw_nn : ∀ c x, 0 ≤ w c x := fun c x ↦ (hw_pos c x).le
  have htilde_nn : ∀ᵐ c ∂μ_C, 0 ≤ tildePiC c :=
    hunbiased.mono fun c hc ↦ hc ▸ integral_nonneg (hw_nn c)
  have : IsProbabilityMeasure (pseudoMarginalTarget μ_C μ_c N w) :=
    isProbabilityMeasure_pseudoMarginalTarget μ_c hN hw hw_nn htilde_nn hw_int hunbiased
      htilde_int hZ_pos
  exact Kernel.isHarrisRecurrent_of_tendsto_tvDist
    (invariant_pseudoMarginalKernel μ_C μ_c N hw hq hq_prob)
    (tendsto_tvDist_pow_pseudoMarginalKernel_apply_zero hμC μ_c hN hw hw_pos hw_int hunbiased
      htilde_int hq hq_pos hq_prob)

private lemma tvDist_kernel_comp_le_integral_bound {C E : Type*} [MeasurableSpace C]
    [MeasurableSpace E] (κ₁ κ₂ : Kernel C E) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (ρ : Measure C) [IsProbabilityMeasure ρ] {b : C → ℝ} (hb_int : Integrable b ρ)
    (hb_bd : ∀ c, tvDist (κ₁ c) (κ₂ c) ≤ b c) :
    tvDist (κ₁ ∘ₘ ρ) (κ₂ ∘ₘ ρ) ≤ ∫ c, b c ∂ρ := by
  have hb_nn : ∀ c, 0 ≤ b c := fun c ↦ tvDist_nonneg.trans (hb_bd c)
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (∫ c, b c / 2 ∂ρ) = ENNReal.ofReal (∫ c, b c ∂ρ) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul zero_le_two, ← integral_const_mul]
    congr 2; ext c; ring
  have h_univ_eq : (κ₁ ∘ₘ ρ) Set.univ = (κ₂ ∘ₘ ρ) Set.univ := by simp [measure_univ]
  have hetv : etvDist (κ₁ ∘ₘ ρ) (κ₂ ∘ₘ ρ) ≤ ENNReal.ofReal (∫ c, b c ∂ρ) := by
    rw [← h2, etvDist_le_two_mul_iff h_univ_eq]
    intro A hA
    have hpt : ∀ c, (κ₁ c) A ≤ (κ₂ c) A + ENNReal.ofReal (b c / 2) := fun c ↦ by
      have h_c : (κ₁ c) Set.univ = (κ₂ c) Set.univ := by simp [measure_univ]
      have hetv_c : etvDist (κ₁ c) (κ₂ c) ≤ 2 * ENNReal.ofReal (b c / 2) := by
        rw [← ofReal_tvDist, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul zero_le_two]
        exact ENNReal.ofReal_le_ofReal (by linarith [hb_bd c])
      exact (etvDist_le_two_mul_iff h_c).mp hetv_c A hA
    calc (κ₁ ∘ₘ ρ) A = ∫⁻ c, κ₁ c A ∂ρ := Measure.bind_apply hA κ₁.aemeasurable
      _ ≤ ∫⁻ c, (κ₂ c A + ENNReal.ofReal (b c / 2)) ∂ρ := lintegral_mono hpt
      _ = (∫⁻ c, κ₂ c A ∂ρ) + ∫⁻ c, ENNReal.ofReal (b c / 2) ∂ρ :=
          lintegral_add_left (κ₂.measurable_coe hA) _
      _ = (κ₂ ∘ₘ ρ) A + ENNReal.ofReal (∫ c, b c / 2 ∂ρ) := by
          rw [Measure.bind_apply hA κ₂.aemeasurable,
            lintegral_ofReal_eq_integral_of_nonneg (hb_int.div_const 2)
              (fun c ↦ div_nonneg (hb_nn c) zero_le_two)]
  rw [tvDist]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hetv).trans_eq
    (ENNReal.toReal_ofReal (integral_nonneg hb_nn))

/-- **Theorem (`\label{thm:weak-tv}`(iii), fresh-draw / `k = 0` bound `\eqref{eq:weak-tv}`)**:
reconstructing `\boldsymbol{\theta}` from fresh fiber samples `U \sim \mu_{N, c}` at any
`\mathcal{C}`-marginal law `\rho_c` satisfies
`d_{\mathrm{TV}}(\widehat{\pi}_N \circ_m \rho_c, \pi) \le
d_{\mathrm{TV}}(\rho_c, \pi_{\mathcal{C}}) + N^{-1/2} \int_{\mathcal{C}} C(c)\,\rho_c(\mathrm{d}c)`.
-/
theorem tvDist_resampledMarginalLaw_le {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    {μ_C : Measure C} (μ_c : Kernel C E) [IsMarkovKernel μ_c] {N : ℕ} (hN : 0 < N)
    {w : C → E → ℝ} (hw : Measurable (Function.uncurry w)) (hw_nn : ∀ c x, 0 ≤ w c x)
    (hw_lp : ∀ c, MemLp (w c) 2 (μ_c c)) (hZ : ∀ c, 0 < ∫ θ, w c θ ∂(μ_c c))
    {tildePiC : C → ℝ} (htilde_nn : ∀ᵐ c ∂μ_C, 0 ≤ tildePiC c)
    (htilde_int : Integrable tildePiC μ_C) (hZ_C : 0 < ∫ c, tildePiC c ∂μ_C)
    (ρ_c : Measure C) [IsProbabilityMeasure ρ_c]
    (hC_int : Integrable (fun c ↦
      resamplingTVConst (∫ θ, w c θ ∂(μ_c c)) (∫ θ, w c θ ^ 2 ∂(μ_c c))) ρ_c) :
    tvDist (resampledMarginalLaw μ_c N hw ρ_c) (fullTargetMeasure μ_C μ_c tildePiC hw) ≤
      tvDist ρ_c (marginalTargetMeasure μ_C tildePiC) + (1 / Real.sqrt N) *
        ∫ c, resamplingTVConst (∫ θ, w c θ ∂(μ_c c)) (∫ θ, w c θ ^ 2 ∂(μ_c c)) ∂ρ_c := by
  have : IsMarkovKernel (resampledMarginalKernel μ_c N hw) :=
    isMarkovKernel_resampledMarginalKernel μ_c hN hw hw_nn
  have : IsMarkovKernel (conditionalTargetKernel μ_c hw) :=
    isMarkovKernel_conditionalTargetKernel μ_c hw hw_nn
      (fun c ↦ (hw_lp c).integrable one_le_two) hZ
  have : IsProbabilityMeasure (marginalTargetMeasure μ_C tildePiC) :=
    isProbabilityMeasure_marginalTargetMeasure htilde_nn htilde_int hZ_C
  have : IsProbabilityMeasure (conditionalTargetKernel μ_c hw ∘ₘ ρ_c) := inferInstance
  let b : C → ℝ := fun c ↦
    resamplingTVConst (∫ θ, w c θ ∂(μ_c c)) (∫ θ, w c θ ^ 2 ∂(μ_c c)) / Real.sqrt N
  have hb_bd : ∀ c, tvDist (resampledMarginalKernel μ_c N hw c)
      (conditionalTargetKernel μ_c hw c) ≤ b c := fun c ↦ by
    rw [resampledMarginalKernel_apply μ_c N hw c, conditionalTargetKernel_apply μ_c hw c]
    exact tvDist_resampledLaw_le_explicit (hw.of_uncurry_left (x := c)) (hw_nn c) (hw_lp c)
      (hZ c) hN
  have h1 : tvDist (resampledMarginalLaw μ_c N hw ρ_c) (conditionalTargetKernel μ_c hw ∘ₘ ρ_c) ≤
      (1 / Real.sqrt N) *
        ∫ c, resamplingTVConst (∫ θ, w c θ ∂(μ_c c)) (∫ θ, w c θ ^ 2 ∂(μ_c c)) ∂ρ_c := by
    rw [resampledMarginalLaw_def]
    calc tvDist (resampledMarginalKernel μ_c N hw ∘ₘ ρ_c) (conditionalTargetKernel μ_c hw ∘ₘ ρ_c)
        ≤ ∫ c, b c ∂ρ_c :=
          tvDist_kernel_comp_le_integral_bound _ _ ρ_c (hC_int.div_const (Real.sqrt N)) hb_bd
      _ = (1 / Real.sqrt N) *
            ∫ c, resamplingTVConst (∫ θ, w c θ ∂(μ_c c)) (∫ θ, w c θ ^ 2 ∂(μ_c c)) ∂ρ_c := by
          simp only [b, div_eq_mul_inv, one_mul]
          rw [integral_mul_const, mul_comm]
  have h_univ : ρ_c Set.univ = (marginalTargetMeasure μ_C tildePiC) Set.univ := by
    simp [measure_univ]
  have h2 : tvDist (conditionalTargetKernel μ_c hw ∘ₘ ρ_c)
      (fullTargetMeasure μ_C μ_c tildePiC hw) ≤
      tvDist ρ_c (marginalTargetMeasure μ_C tildePiC) := by
    rw [fullTargetMeasure_def]; exact tvDist_comp_le (conditionalTargetKernel μ_c hw) h_univ
  exact (tvDist_triangle _ (conditionalTargetKernel μ_c hw ∘ₘ ρ_c) _).trans (by linarith)

/-- **Exact invariant-measure reconstruction identity**: applying the importance-resampling
kernel `jointResamplingKernel` to the invariant distribution `\widehat{\Pi}` of Algorithm
`\label{alg:IAPMCMC}` recovers the full target posterior `\pi` exactly for every `N \ge 1`. -/
theorem jointResamplingKernel_comp_pseudoMarginalTarget_eq {C E : Type*} [MeasurableSpace C]
    [MeasurableSpace E] (μ_C : Measure C) [SigmaFinite μ_C] (μ_c : Kernel C E)
    [IsMarkovKernel μ_c] {N : ℕ} (hN : 0 < N) {w : C → E → ℝ}
    (hw : Measurable (Function.uncurry w)) (hw_nn : ∀ c x, 0 ≤ w c x) {tildePiC : C → ℝ}
    (htilde_meas : Measurable tildePiC)
    (hw_int : ∀ᵐ c ∂μ_C, Integrable (w c) (μ_c c))
    (hunbiased : ∀ᵐ c ∂μ_C, ∫ θ, w c θ ∂(μ_c c) = tildePiC c) :
    jointResamplingKernel N hw ∘ₘ pseudoMarginalTarget μ_C μ_c N w =
      fullTargetMeasure μ_C μ_c tildePiC hw := by
  have : IsMarkovKernel (iidFiberKernel μ_c N) := isMarkovKernel_iidFiberKernel μ_c N
  let p : C × (Fin N → E) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (pseudoMarginalEstimator N w x.1 x.2)
  have hp_meas : Measurable p :=
    ENNReal.measurable_ofReal.comp (measurable_uncurry_pseudoMarginalEstimator N hw)
  let pC : C → ℝ≥0∞ := fun c ↦ ENNReal.ofReal (tildePiC c)
  have hpC_meas : Measurable pC := ENNReal.measurable_ofReal.comp htilde_meas
  have hZ := lintegral_ofReal_estimator_ref μ_C μ_c hN hw hw_nn hw_int hunbiased
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), pseudoMarginalTarget_def,
    lintegral_normalizedDensityMeasure _ hp_meas ((jointResamplingKernel N hw).measurable_coe hs),
    fullTargetMeasure_def, Measure.bind_apply hs (Kernel.aemeasurable _), marginalTargetMeasure_def,
    lintegral_normalizedDensityMeasure _ hpC_meas
      ((conditionalTargetKernel μ_c hw).measurable_coe hs), hZ]
  congr 1
  have hprod : Measurable fun x : C × (Fin N → E) ↦ p x * jointResamplingKernel N hw x s :=
    hp_meas.mul ((jointResamplingKernel N hw).measurable_coe hs)
  rw [pseudoMarginalRefMeasure_def, Measure.lintegral_compProd hprod]
  refine lintegral_congr_ae ?_
  filter_upwards [hw_int, hunbiased] with c hc_int hc_eq
  have hpt : ∀ U : Fin N → E, p (c, U) * jointResamplingKernel N hw (c, U) s =
      ENNReal.ofReal (N : ℝ)⁻¹ * ∑ i : Fin N, ENNReal.ofReal (w c (U i)) *
        s.indicator 1 (U i) := by
    intro U
    rw [jointResamplingKernel_apply, resamplingMeasure_apply _ _ _ hs]
    dsimp only [p]
    rw [pseudoMarginalEstimator_apply]
    set S := ∑ j : Fin N, w c (U j)
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ hw_nn c (U j)
    by_cases hS : 0 < S
    · rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg N)), mul_assoc, Finset.mul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [normalizedImportanceWeight_apply, ite_eq_left_iff.mpr fun hn ↦ (hn hS).elim,
        ← mul_assoc, ← ENNReal.ofReal_mul hS_nn, mul_div_cancel₀ _ hS.ne']
    · have hS0 : S = 0 := le_antisymm (not_lt.mp hS) hS_nn
      have hwi0 : ∀ i : Fin N, w c (U i) = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hw_nn c (U j))).mp hS0 i (Finset.mem_univ i)
      simp [hS0, hwi0]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hterm_meas : ∀ i : Fin N, Measurable fun U : Fin N → E ↦
      ENNReal.ofReal (w c (U i)) * s.indicator 1 (U i) := fun i ↦
    ((ENNReal.measurable_ofReal.comp hw.of_uncurry_left).mul
      (measurable_const.indicator hs)).comp (measurable_pi_apply i)
  rw [lintegral_finset_sum_right Finset.univ fun i _ ↦ hterm_meas i]
  have hterm : ∀ i : Fin N, ∫⁻ U : Fin N → E,
      ENNReal.ofReal (w c (U i)) * s.indicator 1 (U i) ∂(iidFiberKernel μ_c N c) =
      ∫⁻ θ in s, ENNReal.ofReal (w c θ) ∂(μ_c c) := fun i ↦ by
    rw [iidFiberKernel_apply, ← lintegral_indicator hs]
    have h_ind : Measurable (s.indicator fun θ ↦ ENNReal.ofReal (w c θ)) :=
      Measurable.indicator (ENNReal.measurable_ofReal.comp hw.of_uncurry_left) hs
    conv_rhs =>
      rw [← (measurePreserving_eval (fun _ : Fin N ↦ μ_c c) i).map_eq,
        lintegral_map h_ind (measurable_pi_apply i)]
    exact lintegral_congr fun U ↦ by by_cases hU : U i ∈ s <;> simp [hU]
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [show (N : ℝ≥0∞) = ENNReal.ofReal N by simp,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hNpos.le), inv_mul_cancel₀ hNpos.ne',
    ENNReal.ofReal_one, one_mul, conditionalTargetKernel_apply,
    normalizedDensityMeasure_apply _ _ hs]
  have hZc : ∫⁻ θ, ENNReal.ofReal (w c θ) ∂(μ_c c) = pC c := by
    rw [lintegral_ofReal_eq_integral_of_nonneg hc_int (hw_nn c), hc_eq]
  rw [hZc, ← mul_assoc]
  by_cases hp0 : pC c = 0
  · have hle : ∫⁻ θ in s, ENNReal.ofReal (w c θ) ∂(μ_c c) ≤ pC c := by
      rw [← hZc]; exact setLIntegral_le_lintegral _ _
    simp [hp0, le_zero_iff.mp (hle.trans_eq hp0)]
  · rw [ENNReal.mul_inv_cancel hp0 ENNReal.ofReal_ne_top, one_mul]

/-- **Theorem (`\label{thm:weak-tv}`(iii), coupled-chain data-processing bound)**: for the
reconstructed sample `\boldsymbol{\theta}_k` of Algorithm `\label{alg:IAPMCMC}`,
`d_{\mathrm{TV}}(\mathcal{L}(\boldsymbol{\theta}_k), \pi) \le
d_{\mathrm{TV}}(\mathcal{L}(\boldsymbol{c}_k, U_k), \widehat{\Pi})`. -/
theorem tvDist_reconstructedChainLaw_le {C E : Type*} [MeasurableSpace C] [MeasurableSpace E]
    (μ_C : Measure C) [SigmaFinite μ_C] (μ_c : Kernel C E) [IsMarkovKernel μ_c] {N : ℕ}
    (hN : 0 < N) {w : C → E → ℝ} (hw : Measurable (Function.uncurry w))
    (hw_nn : ∀ c x, 0 ≤ w c x) {tildePiC : C → ℝ} (htilde_meas : Measurable tildePiC)
    (htilde_nn : ∀ᵐ c ∂μ_C, 0 ≤ tildePiC c)
    (hw_int : ∀ᵐ c ∂μ_C, Integrable (w c) (μ_c c))
    (hunbiased : ∀ᵐ c ∂μ_C, ∫ θ, w c θ ∂(μ_c c) = tildePiC c)
    (htilde_int : Integrable tildePiC μ_C) (hZ_pos : 0 < ∫ c, tildePiC c ∂μ_C)
    {q : C → C → ℝ} (hq : Measurable (Function.uncurry q))
    (hq_prob : ∀ c, ∫⁻ c', ENNReal.ofReal (q c c') ∂μ_C = 1)
    (ρ₀ : Measure (C × (Fin N → E))) [IsProbabilityMeasure ρ₀] (k : ℕ) :
    tvDist (reconstructedChainLaw μ_C μ_c N hw q ρ₀ k)
      (fullTargetMeasure μ_C μ_c tildePiC hw) ≤
      tvDist ((pseudoMarginalKernel μ_C μ_c N w q ^ k : Kernel _ _) ∘ₘ ρ₀)
        (pseudoMarginalTarget μ_C μ_c N w) := by
  have : IsMarkovKernel (jointResamplingKernel N hw) :=
    isMarkovKernel_jointResamplingKernel hN hw hw_nn
  have : IsMarkovKernel (pseudoMarginalKernel μ_C μ_c N w q) :=
    isMarkovKernel_pseudoMarginalKernel μ_C μ_c N hw hq hq_prob
  have : IsProbabilityMeasure (pseudoMarginalTarget μ_C μ_c N w) :=
    isProbabilityMeasure_pseudoMarginalTarget μ_c hN hw hw_nn htilde_nn hw_int hunbiased
      htilde_int hZ_pos
  have h_univ : ((pseudoMarginalKernel μ_C μ_c N w q ^ k : Kernel _ _) ∘ₘ ρ₀) Set.univ =
      (pseudoMarginalTarget μ_C μ_c N w) Set.univ := by simp [measure_univ]
  rw [reconstructedChainLaw_def, ← jointResamplingKernel_comp_pseudoMarginalTarget_eq μ_C μ_c hN
    hw hw_nn htilde_meas hw_int hunbiased]
  exact tvDist_comp_le (jointResamplingKernel N hw) h_univ

/-- **Theorem (`\label{thm:weak-tv}`(iii), convergence of `\boldsymbol{\theta}_k`)**: under
Algorithm `\label{alg:IAPMCMC}`, `d_{\mathrm{TV}}(\mathcal{L}(\boldsymbol{\theta}_k), \pi) \to
0` as `k \to \infty` for every `N \ge 1`. -/
theorem tendsto_tvDist_reconstructedChainLaw_zero {C E : Type*} [MeasurableSpace C]
    [MeasurableSpace E] {μ_C : Measure C} [SigmaFinite μ_C] (hμC : μ_C ≠ 0) (μ_c : Kernel C E)
    [IsMarkovKernel μ_c] {N : ℕ} (hN : 0 < N) {w : C → E → ℝ}
    (hw : Measurable (Function.uncurry w)) (hw_pos : ∀ c x, 0 < w c x) {tildePiC : C → ℝ}
    (htilde_meas : Measurable tildePiC)
    (hw_int : ∀ᵐ c ∂μ_C, Integrable (w c) (μ_c c))
    (hunbiased : ∀ᵐ c ∂μ_C, ∫ θ, w c θ ∂(μ_c c) = tildePiC c)
    (htilde_int : Integrable tildePiC μ_C) (hZ_pos : 0 < ∫ c, tildePiC c ∂μ_C)
    {q : C → C → ℝ} (hq : Measurable (Function.uncurry q)) (hq_pos : ∀ c c', 0 < q c c')
    (hq_prob : ∀ c, ∫⁻ c', ENNReal.ofReal (q c c') ∂μ_C = 1)
    (ρ₀ : Measure (C × (Fin N → E))) [IsProbabilityMeasure ρ₀] :
    Tendsto (fun k : ℕ ↦
      tvDist (reconstructedChainLaw μ_C μ_c N hw q ρ₀ k) (fullTargetMeasure μ_C μ_c tildePiC hw))
      atTop (𝓝 0) := by
  have hw_nn : ∀ c x, 0 ≤ w c x := fun c x ↦ (hw_pos c x).le
  have htilde_nn : ∀ᵐ c ∂μ_C, 0 ≤ tildePiC c :=
    hunbiased.mono fun c hc ↦ hc ▸ integral_nonneg (hw_nn c)
  exact squeeze_zero (fun _ ↦ tvDist_nonneg)
    (tvDist_reconstructedChainLaw_le μ_C μ_c hN hw hw_nn htilde_meas htilde_nn hw_int hunbiased
      htilde_int hZ_pos hq hq_prob ρ₀)
    (tendsto_tvDist_pow_pseudoMarginalKernel_comp_zero hμC μ_c hN hw hw_pos hw_int hunbiased
      htilde_int hq hq_pos hq_prob ρ₀)

end ConvergenceTheorem

/-! ### 2. Rational Model Assumptions -/

section RationalModel

/-- Bundled assumptions of Assumption `\label{ass:rational}` for a compact connected parameter
domain `\Theta \subseteq \mathbb{R}^d`, a rational identifiable map `\boldsymbol{\xi} :
\mathbb{R}^d \to \mathbb{R}^q` of generic rank `q` on `\Theta`, fiber importance weights `w`,
and an everywhere-positive proposal density `q` on `\mathcal{C} = \boldsymbol{\xi}(\Theta)`. -/
structure PseudoMarginalAssumptions (d q N : ℕ) (E : Type*) [MeasurableSpace E] where
  /-- Compact, connected admissible parameter domain `\Theta \subseteq \mathbb{R}^d`. -/
  admissible : Set (EuclideanSpace ℝ (Fin d))
  isCompact_admissible : IsCompact admissible
  isConnected_admissible : IsConnected admissible
  /-- Rational identifiable parameter combination map `\boldsymbol{\xi}`. -/
  rationalMap : RationalCombinationMap d q
  subset_regularDomain : admissible ⊆ rationalMap.regularDomain
  ae_surjective_fderiv :
    ∀ᵐ θ ∂(volume.restrict admissible), Surjective (fderiv ℝ rationalMap.eval θ)
  pos_volume_range : 0 < volume (rationalMap.eval '' admissible)
  /-- Conditional fiber sampling kernel `c \mapsto q_c` on `E` and sample size `N \ge 1`. -/
  pos_sampleCount : 0 < N
  /-- Conditional fiber sampling kernel `c \mapsto q_c` on `E`. -/
  fiberKernel : Kernel ↥(rationalMap.eval '' admissible) E
  isMarkovKernel_fiberKernel : IsMarkovKernel fiberKernel
  /-- Unnormalized fiber importance weight `w(c, \theta) > 0`. -/
  weight : ↥(rationalMap.eval '' admissible) → E → ℝ
  measurable_uncurry_weight : Measurable (Function.uncurry weight)
  pos_weight : ∀ c θ, 0 < weight c θ
  memLp_weight : ∀ c, MemLp (weight c) 2 (fiberKernel c)
  /-- Unnormalized marginal posterior `\tilde{\pi}_{\mathcal{C}}(c) = \mathbb{E}[w(c,\cdot)]`.
  -/
  tildePiC : ↥(rationalMap.eval '' admissible) → ℝ
  measurable_tildePiC : Measurable tildePiC
  unbiased_tildePiC : ∀ c, ∫ θ, weight c θ ∂(fiberKernel c) = tildePiC c
  integrable_tildePiC :
    Integrable tildePiC (volume.comap ((↑) : ↥(rationalMap.eval '' admissible) →
      EuclideanSpace ℝ (Fin q)))
  pos_integral_tildePiC :
    0 < ∫ c, tildePiC c ∂(volume.comap ((↑) : ↥(rationalMap.eval '' admissible) →
      EuclideanSpace ℝ (Fin q)))
  integrable_resamplingConst :
    Integrable (fun c ↦ resamplingTVConst (tildePiC c) (∫ θ, weight c θ ^ 2 ∂(fiberKernel c)))
      (marginalTargetMeasure (volume.comap ((↑) : ↥(rationalMap.eval '' admissible) →
        EuclideanSpace ℝ (Fin q))) tildePiC)
  /-- Proposal transition density `q(c' \mid c) > 0` on `\mathcal{C} \times \mathcal{C}`. -/
  proposalDensity :
    ↥(rationalMap.eval '' admissible) → ↥(rationalMap.eval '' admissible) → ℝ
  measurable_uncurry_proposal : Measurable (Function.uncurry proposalDensity)
  pos_proposal : ∀ c c', 0 < proposalDensity c c'
  lintegral_proposal_eq_one :
    ∀ c, ∫⁻ c', ENNReal.ofReal (proposalDensity c c')
      ∂(volume.comap ((↑) : ↥(rationalMap.eval '' admissible) →
        EuclideanSpace ℝ (Fin q))) = 1

namespace PseudoMarginalAssumptions

/-- Identifiable range `\mathcal{C} := \boldsymbol{\xi}(\Theta) \subseteq \mathbb{R}^q`. -/
@[expose] def identifiableRange {d q N : ℕ} {E : Type*} [MeasurableSpace E]
    (M : PseudoMarginalAssumptions d q N E) : Set (EuclideanSpace ℝ (Fin q)) :=
  M.rationalMap.eval '' M.admissible

theorem identifiableRange_def {d q N : ℕ} {E : Type*} [MeasurableSpace E]
    (M : PseudoMarginalAssumptions d q N E) :
    M.identifiableRange = M.rationalMap.eval '' M.admissible := by rfl

/-- Reference Lebesgue measure restricted to the identifiable image `\mathcal{C}`. -/
@[expose] def rangeRefMeasure {d q N : ℕ} {E : Type*} [MeasurableSpace E]
    (M : PseudoMarginalAssumptions d q N E) : Measure ↥(M.rationalMap.eval '' M.admissible) :=
  volume.comap ((↑) : ↥(M.rationalMap.eval '' M.admissible) → EuclideanSpace ℝ (Fin q))

theorem rangeRefMeasure_def {d q N : ℕ} {E : Type*} [MeasurableSpace E]
    (M : PseudoMarginalAssumptions d q N E) :
    M.rangeRefMeasure =
      volume.comap ((↑) : ↥(M.rationalMap.eval '' M.admissible) → EuclideanSpace ℝ (Fin q)) := by
  rfl

theorem isCompact_identifiableRange {d q N : ℕ} {E : Type*} [MeasurableSpace E]
    (M : PseudoMarginalAssumptions d q N E) : IsCompact M.identifiableRange :=
  M.isCompact_admissible.image_of_continuousOn
    ((contDiffOn_eval M.rationalMap).continuousOn.mono M.subset_regularDomain)

theorem isConnected_identifiableRange {d q N : ℕ} {E : Type*} [MeasurableSpace E]
    (M : PseudoMarginalAssumptions d q N E) : IsConnected M.identifiableRange :=
  M.isConnected_admissible.image _
    ((contDiffOn_eval M.rationalMap).continuousOn.mono M.subset_regularDomain)

theorem ae_coareaJacobian_pos {d q N : ℕ} {E : Type*} [MeasurableSpace E]
    (M : PseudoMarginalAssumptions d q N E) :
    ∀ᵐ θ ∂(volume.restrict M.admissible), 0 < coareaJacobian M.rationalMap.eval θ :=
  M.ae_surjective_fderiv.mono fun θ hθ ↦
    (coareaJacobian_pos_iff_surjective M.rationalMap.eval θ).mpr hθ

theorem sigmaFinite_rangeRefMeasure {d q N : ℕ} {E : Type*} [MeasurableSpace E]
    (M : PseudoMarginalAssumptions d q N E) : SigmaFinite M.rangeRefMeasure :=
  have hC : IsCompact (M.rationalMap.eval '' M.admissible) := M.isCompact_identifiableRange
  hC.isSigmaCompact.sigmaFinite_comap

theorem isFiniteMeasure_rangeRefMeasure {d q N : ℕ} {E : Type*} [MeasurableSpace E]
    (M : PseudoMarginalAssumptions d q N E) : IsFiniteMeasure M.rangeRefMeasure := by
  refine ⟨?_⟩
  have hC : IsCompact (M.rationalMap.eval '' M.admissible) := M.isCompact_identifiableRange
  have hmeas : MeasurableSet (M.rationalMap.eval '' M.admissible) := hC.isClosed.measurableSet
  rw [rangeRefMeasure_def, comap_subtype_coe_apply hmeas, Subtype.coe_image_univ]
  exact hC.measure_lt_top

theorem rangeRefMeasure_ne_zero {d q N : ℕ} {E : Type*} [MeasurableSpace E]
    (M : PseudoMarginalAssumptions d q N E) : M.rangeRefMeasure ≠ 0 := by
  have hC : IsCompact (M.rationalMap.eval '' M.admissible) := M.isCompact_identifiableRange
  have hmeas : MeasurableSet (M.rationalMap.eval '' M.admissible) := hC.isClosed.measurableSet
  intro h0
  have huniv : M.rangeRefMeasure Set.univ = 0 := by rw [h0]; rfl
  rw [rangeRefMeasure_def, comap_subtype_coe_apply hmeas, Subtype.coe_image_univ] at huniv
  exact M.pos_volume_range.ne' huniv

/-- Under `PseudoMarginalAssumptions`, the augmented pseudo-marginal kernel is Markov,
reversible, invariant, Harris recurrent, converges in total variation, and satisfies the
stationary fresh-draw bound (`\eqref{eq:weak-tv}`) as well as exact coupled-chain convergence. -/
theorem convergence_summary {d q N : ℕ} {E : Type*} [MeasurableSpace E]
    (M : PseudoMarginalAssumptions d q N E) :
    have : IsMarkovKernel M.fiberKernel := M.isMarkovKernel_fiberKernel
    have : SigmaFinite M.rangeRefMeasure := M.sigmaFinite_rangeRefMeasure
    let κ := pseudoMarginalKernel M.rangeRefMeasure M.fiberKernel N M.weight M.proposalDensity
    have : IsMarkovKernel κ := isMarkovKernel_pseudoMarginalKernel M.rangeRefMeasure M.fiberKernel N
      M.measurable_uncurry_weight M.measurable_uncurry_proposal
      (fun c ↦ M.rangeRefMeasure_def ▸ M.lintegral_proposal_eq_one c)
    let piHat := pseudoMarginalTarget M.rangeRefMeasure M.fiberKernel N M.weight
    let π_C := marginalTargetMeasure M.rangeRefMeasure M.tildePiC
    let π_full := fullTargetMeasure M.rangeRefMeasure M.fiberKernel M.tildePiC
      M.measurable_uncurry_weight
    IsMarkovKernel κ ∧ κ.IsReversible piHat ∧ κ.Invariant piHat ∧
      κ.IsHarrisRecurrent piHat ∧ piHat.map Prod.fst = π_C ∧
      (∀ x₀, Tendsto (fun k : ℕ ↦ tvDist ((κ ^ k : Kernel _ _) x₀) piHat) atTop (𝓝 0)) ∧
      (tvDist (resampledMarginalLaw M.fiberKernel N M.measurable_uncurry_weight π_C) π_full ≤
        (1 / Real.sqrt N) *
          ∫ c, resamplingTVConst (M.tildePiC c)
            (∫ θ, M.weight c θ ^ 2 ∂(M.fiberKernel c)) ∂π_C) ∧
      (∀ (ρ₀ : Measure (↥(M.rationalMap.eval '' M.admissible) × (Fin N → E)))
          [IsProbabilityMeasure ρ₀],
        Tendsto (fun k : ℕ ↦ tvDist
          (reconstructedChainLaw M.rangeRefMeasure M.fiberKernel N M.measurable_uncurry_weight
            M.proposalDensity ρ₀ k) π_full) atTop (𝓝 0)) := by
  have : IsMarkovKernel M.fiberKernel := M.isMarkovKernel_fiberKernel
  have : SigmaFinite M.rangeRefMeasure := M.sigmaFinite_rangeRefMeasure
  have hw_nn : ∀ c θ, 0 ≤ M.weight c θ := fun c θ ↦ (M.pos_weight c θ).le
  have hw_int : ∀ᵐ c ∂M.rangeRefMeasure, Integrable (M.weight c) (M.fiberKernel c) :=
    ae_of_all _ fun c ↦ (M.memLp_weight c).integrable one_le_two
  have hunb : ∀ᵐ c ∂M.rangeRefMeasure,
      ∫ θ, M.weight c θ ∂(M.fiberKernel c) = M.tildePiC c :=
    ae_of_all _ M.unbiased_tildePiC
  have htilde_nn : ∀ᵐ c ∂M.rangeRefMeasure, 0 ≤ M.tildePiC c :=
    hunb.mono fun c hc ↦ hc ▸ integral_nonneg (hw_nn c)
  have hZ : ∀ c, 0 < ∫ θ, M.weight c θ ∂(M.fiberKernel c) := fun c ↦ by
    have h_meas : Measurable fun θ ↦ ENNReal.ofReal (M.weight c θ) :=
      ENNReal.measurable_ofReal.comp M.measurable_uncurry_weight.of_uncurry_left
    have hpos_lint : 0 < ∫⁻ θ, ENNReal.ofReal (M.weight c θ) ∂(M.fiberKernel c) := by
      rw [lintegral_pos_iff_support h_meas]
      have hsup : Function.support (fun θ ↦ ENNReal.ofReal (M.weight c θ)) = Set.univ := by
        ext θ; simp [M.pos_weight c θ]
      rw [hsup, measure_univ]; exact zero_lt_one
    rw [lintegral_ofReal_eq_integral_of_nonneg ((M.memLp_weight c).integrable one_le_two)
      (hw_nn c)] at hpos_lint
    exact ENNReal.ofReal_pos.mp hpos_lint
  have : IsProbabilityMeasure (marginalTargetMeasure M.rangeRefMeasure M.tildePiC) :=
    isProbabilityMeasure_marginalTargetMeasure htilde_nn M.integrable_tildePiC
      M.pos_integral_tildePiC
  have hC_int : Integrable (fun c ↦ resamplingTVConst
      (∫ θ, M.weight c θ ∂(M.fiberKernel c)) (∫ θ, M.weight c θ ^ 2 ∂(M.fiberKernel c)))
      (marginalTargetMeasure M.rangeRefMeasure M.tildePiC) := by
    have h := M.integrable_resamplingConst
    simp_rw [← M.unbiased_tildePiC] at h
    exact h
  have hq_prob : ∀ c, ∫⁻ c', ENNReal.ofReal (M.proposalDensity c c') ∂M.rangeRefMeasure = 1 :=
    fun c ↦ M.rangeRefMeasure_def ▸ M.lintegral_proposal_eq_one c
  refine ⟨isMarkovKernel_pseudoMarginalKernel M.rangeRefMeasure M.fiberKernel N
      M.measurable_uncurry_weight M.measurable_uncurry_proposal hq_prob,
    isReversible_pseudoMarginalKernel M.rangeRefMeasure M.fiberKernel N
      M.measurable_uncurry_weight M.measurable_uncurry_proposal,
    invariant_pseudoMarginalKernel M.rangeRefMeasure M.fiberKernel N M.measurable_uncurry_weight
      M.measurable_uncurry_proposal hq_prob,
    isHarrisRecurrent_pseudoMarginalKernel M.rangeRefMeasure_ne_zero M.fiberKernel
      M.pos_sampleCount M.measurable_uncurry_weight M.pos_weight hw_int hunb
      M.integrable_tildePiC M.pos_integral_tildePiC M.measurable_uncurry_proposal M.pos_proposal
      hq_prob,
    map_fst_pseudoMarginalTarget_eq M.rangeRefMeasure M.fiberKernel M.pos_sampleCount
      M.measurable_uncurry_weight hw_nn hw_int hunb,
    tendsto_tvDist_pow_pseudoMarginalKernel_apply_zero M.rangeRefMeasure_ne_zero M.fiberKernel
      M.pos_sampleCount M.measurable_uncurry_weight M.pos_weight hw_int hunb
      M.integrable_tildePiC M.measurable_uncurry_proposal M.pos_proposal hq_prob,
    ?_,
    fun ρ₀ _ ↦ tendsto_tvDist_reconstructedChainLaw_zero M.rangeRefMeasure_ne_zero M.fiberKernel
      M.pos_sampleCount M.measurable_uncurry_weight M.pos_weight M.measurable_tildePiC hw_int
      hunb M.integrable_tildePiC M.pos_integral_tildePiC M.measurable_uncurry_proposal
      M.pos_proposal hq_prob ρ₀⟩
  have htv := tvDist_resampledMarginalLaw_le M.fiberKernel M.pos_sampleCount
    M.measurable_uncurry_weight hw_nn M.memLp_weight hZ htilde_nn M.integrable_tildePiC
    M.pos_integral_tildePiC (marginalTargetMeasure M.rangeRefMeasure M.tildePiC) hC_int
  rw [tvDist_self, zero_add] at htv
  refine htv.trans_eq ?_
  congr 1
  exact integral_congr_ae (ae_of_all _ fun c ↦ by dsimp only; rw [M.unbiased_tildePiC])

end PseudoMarginalAssumptions

end RationalModel

/-! ### 3. Uniform Regularity and Smooth Compact Foliation Corollary -/

section UniformRegularity

/-- Lower bound on the smallest singular value `\sigma_{\min}(\nabla \boldsymbol{\xi}(\theta)) \ge
\delta > 0` implies surjectivity of `D\boldsymbol{\xi}(\theta)` and the quantitative coarea
Jacobian lower bound `J_{\boldsymbol{\xi}}(\theta) \ge \delta^q`. -/
theorem coareaJacobian_ge_pow_of_minSingularValue {d q : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (θ : EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ)
    (hmin : ∀ u : EuclideanSpace ℝ (Fin q), δ * ‖u‖ ≤ ‖(fderiv ℝ f θ).adjoint u‖) :
    Surjective (fderiv ℝ f θ) ∧ δ ^ q ≤ coareaJacobian f θ := by
  let A : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin d) := (fderiv ℝ f θ).adjoint
  have hA_inj : Injective A := (injective_iff_map_eq_zero A).mpr fun u hu ↦ by
    have hnorm : δ * ‖u‖ ≤ 0 := (hmin u).trans_eq (by rw [hu, norm_zero])
    exact norm_eq_zero.mp (le_antisymm
      (le_of_mul_le_mul_left (hnorm.trans_eq (mul_zero δ).symm) hδ) (norm_nonneg u))
  have hker : A.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot.mpr hA_inj
  have hA_pos : 0 < A.toLinearMap.normDet :=
    lt_of_le_of_ne (LinearMap.normDet_nonneg _)
      (Ne.symm (mt LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp (not_not.mpr hker)))
  refine ⟨LinearMap.normDet_adjoint_pos_iff.mp hA_pos, ?_⟩
  rw [coareaJacobian_apply, LinearMap.normDet_eq_prod_singularValues,
    finrank_euclideanSpace_fin]
  have hσ_ge : ∀ i ∈ Finset.range q, δ ≤ A.toLinearMap.singularValues i := fun i hi ↦ by
    have hi' : i < Module.finrank ℝ (EuclideanSpace ℝ (Fin q)) := by
      simpa [finrank_euclideanSpace_fin] using Finset.mem_range.mp hi
    obtain ⟨v, hv⟩ :=
      (A.toLinearMap.hasEigenvalue_adjoint_comp_self_sq_singularValues hi').exists_hasEigenvector
    have hv_norm2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv.2)
    have heq : ‖A v‖ ^ 2 = A.toLinearMap.singularValues i ^ 2 * ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq (A v)]
      change ⟪A.toLinearMap v, A.toLinearMap v⟫_ℝ = _
      rw [← LinearMap.adjoint_inner_right A.toLinearMap v (A.toLinearMap v),
        ← LinearMap.comp_apply, hv.apply_eq_smul, inner_smul_right,
        RCLike.ofReal_real_eq_id, id_eq, real_inner_self_eq_norm_sq v]
    have hsq : δ ^ 2 * ‖v‖ ^ 2 ≤ A.toLinearMap.singularValues i ^ 2 * ‖v‖ ^ 2 := by
      rw [← mul_pow, ← heq]
      exact sq_le_sq₀ (mul_nonneg hδ.le (norm_nonneg v)) (norm_nonneg (A v)) |>.mpr (hmin v)
    have hsq_le : δ ^ 2 ≤ A.toLinearMap.singularValues i ^ 2 :=
      le_of_mul_le_mul_right hsq hv_norm2
    exact (sq_le_sq₀ hδ.le (LinearMap.singularValues_nonneg _ i)).mp hsq_le
  calc δ ^ q = ∏ _ ∈ Finset.range q, δ := by simp
    _ ≤ ∏ i ∈ Finset.range q, A.toLinearMap.singularValues i :=
      Finset.prod_le_prod₀ (fun _ _ ↦ hδ.le) hσ_ge

/-- Under a uniform bound `\sup_c C(c) \le C_\delta`, the fresh-draw reconstruction error bound
simplifies to `d_{\mathrm{TV}}(\rho_c, \pi_{\mathcal{C}}) + C_\delta / \sqrt{N}`. -/
theorem tvDist_resampledMarginalLaw_le_of_uniform_bound {C E : Type*} [MeasurableSpace C]
    [MeasurableSpace E] {μ_C : Measure C} (μ_c : Kernel C E) [IsMarkovKernel μ_c] {N : ℕ}
    (hN : 0 < N) {w : C → E → ℝ} (hw : Measurable (Function.uncurry w)) (hw_nn : ∀ c x, 0 ≤ w c x)
    (hw_lp : ∀ c, MemLp (w c) 2 (μ_c c)) (hZ : ∀ c, 0 < ∫ θ, w c θ ∂(μ_c c))
    {tildePiC : C → ℝ} (htilde_nn : ∀ᵐ c ∂μ_C, 0 ≤ tildePiC c)
    (htilde_int : Integrable tildePiC μ_C) (hZ_C : 0 < ∫ c, tildePiC c ∂μ_C)
    (ρ_c : Measure C) [IsProbabilityMeasure ρ_c] {C_δ : ℝ}
    (hC_unif : ∀ c, resamplingTVConst (∫ θ, w c θ ∂(μ_c c)) (∫ θ, w c θ ^ 2 ∂(μ_c c)) ≤ C_δ)
    (hC_int : Integrable (fun c ↦
      resamplingTVConst (∫ θ, w c θ ∂(μ_c c)) (∫ θ, w c θ ^ 2 ∂(μ_c c))) ρ_c) :
    tvDist (resampledMarginalLaw μ_c N hw ρ_c) (fullTargetMeasure μ_C μ_c tildePiC hw) ≤
      tvDist ρ_c (marginalTargetMeasure μ_C tildePiC) + C_δ / Real.sqrt N := by
  have hbase := tvDist_resampledMarginalLaw_le μ_c hN hw hw_nn hw_lp hZ htilde_nn htilde_int
    hZ_C ρ_c hC_int
  have hint_le : ∫ c, resamplingTVConst (∫ θ, w c θ ∂(μ_c c))
      (∫ θ, w c θ ^ 2 ∂(μ_c c)) ∂ρ_c ≤ C_δ := by
    calc ∫ c, resamplingTVConst (∫ θ, w c θ ∂(μ_c c)) (∫ θ, w c θ ^ 2 ∂(μ_c c)) ∂ρ_c
        ≤ ∫ _ : C, C_δ ∂ρ_c := integral_mono hC_int (integrable_const C_δ) hC_unif
      _ = C_δ := by simp [probReal_univ]
  have hsqrt : 0 ≤ 1 / Real.sqrt N := one_div_nonneg.mpr (Real.sqrt_nonneg N)
  calc tvDist (resampledMarginalLaw μ_c N hw ρ_c) (fullTargetMeasure μ_C μ_c tildePiC hw)
      ≤ tvDist ρ_c (marginalTargetMeasure μ_C tildePiC) + (1 / Real.sqrt N) *
          ∫ c, resamplingTVConst (∫ θ, w c θ ∂(μ_c c)) (∫ θ, w c θ ^ 2 ∂(μ_c c)) ∂ρ_c := hbase
    _ ≤ tvDist ρ_c (marginalTargetMeasure μ_C tildePiC) + (1 / Real.sqrt N) * C_δ := by
        gcongr
    _ = tvDist ρ_c (marginalTargetMeasure μ_C tildePiC) + C_δ / Real.sqrt N := by
        rw [one_div_mul_eq_div]

/-- A Metropolis--Hastings kernel on a nonzero finite measure space whose target and proposal
densities are bounded above and below by positive constants is uniformly Doeblin minorized,
with contraction factor `\rho = 1 - \varepsilon \in (0, 1)`. -/
theorem isDoeblinMinorized_mhKernel_of_pos_bounds {C : Type*} [MeasurableSpace C]
    {μ_C : Measure C} [IsFiniteMeasure μ_C] (hμC : μ_C ≠ 0) {πHat : C → ℝ}
    (hπ_meas : Measurable πHat) {mπ Mπ : ℝ} (hmπ : 0 < mπ)
    (hπ_lb : ∀ c, mπ ≤ πHat c) (hπ_ub : ∀ c, πHat c ≤ Mπ) {q : C → C → ℝ}
    (hq_meas : Measurable (Function.uncurry q)) {mq Mq : ℝ} (hmq : 0 < mq)
    (hq_lb : ∀ c c', mq ≤ q c c') (hq_ub : ∀ c c', q c c' ≤ Mq)
    (hq_prob : ∀ c, ∫⁻ c', ENNReal.ofReal (q c c') ∂μ_C = 1) :
    ∃ (ε : ℝ) (ν : Measure C), 0 < ε ∧ ε ≤ 1 / 2 ∧ IsProbabilityMeasure ν ∧
      IsDoeblinMinorized
        (mhKernel μ_C (fun c ↦ ENNReal.ofReal (πHat c)) (fun c c' ↦ ENNReal.ofReal (q c c')))
        ε ν := by
  have hne : Nonempty C := by
    by_contra hem
    rw [not_nonempty_iff] at hem
    exact hμC (Measure.eq_zero_of_isEmpty μ_C)
  obtain ⟨c_wit⟩ := hne
  have hmπ_le : mπ ≤ Mπ := (hπ_lb c_wit).trans (hπ_ub c_wit)
  have hmq_le : mq ≤ Mq := (hq_lb c_wit c_wit).trans (hq_ub c_wit c_wit)
  have hMπ : 0 < Mπ := hmπ.trans_le hmπ_le
  have hMq : 0 < Mq := hmq.trans_le hmq_le
  have hμC_pos : 0 < μ_C Set.univ := pos_iff_ne_zero.mpr fun h0 ↦
    hμC (Measure.measure_univ_eq_zero.mp h0)
  have hμC_top : μ_C Set.univ ≠ ⊤ := measure_ne_top μ_C Set.univ
  have hμC_real_pos : 0 < μ_C.real Set.univ := ENNReal.toReal_pos hμC_pos.ne' hμC_top
  let ν : Measure C := normalizedDensityMeasure μ_C (fun _ ↦ 1)
  have hν_prob : IsProbabilityMeasure ν := by
    refine isProbabilityMeasure_normalizedDensityMeasure ?_ ?_
    · rw [lintegral_one]; exact hμC_pos
    · rw [lintegral_one]; exact hμC_top
  let r : ℝ := (mπ * mq) / (Mπ * Mq)
  let c₀ : ℝ := mq * r
  let ε : ℝ := min (μ_C.real Set.univ * c₀) (1 / 2)
  have hr_pos : 0 < r := div_pos (mul_pos hmπ hmq) (mul_pos hMπ hMq)
  have hr_le : r ≤ 1 := (div_le_one (mul_pos hMπ hMq)).mpr
    (mul_le_mul hmπ_le hmq_le hmq.le hMπ.le)
  have hc₀_pos : 0 < c₀ := mul_pos hmq hr_pos
  have hε_pos : 0 < ε := lt_min (mul_pos hμC_real_pos hc₀_pos) (by norm_num)
  have hε_le : ε ≤ 1 / 2 := min_le_right _ _
  refine ⟨ε, ν, hε_pos, hε_le, hν_prob, ?_⟩
  rw [isDoeblinMinorized_iff]
  refine ⟨hε_pos.le, hν_prob, fun c B hB ↦ ?_⟩
  let P : C → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (πHat x)
  let Q : C → C → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (q x y)
  have hP_meas : Measurable P := ENNReal.measurable_ofReal.comp hπ_meas
  have hQ_meas : Measurable (Function.uncurry Q) := ENNReal.measurable_ofReal.comp hq_meas
  have : IsMarkovKernel (proposalDensityKernel μ_C Q) :=
    isMarkovKernel_proposalDensityKernel μ_C hQ_meas hq_prob
  have hα_meas : Measurable (Function.uncurry (mhAcceptProb P Q)) :=
    measurable_uncurry_mhAcceptProb hP_meas hQ_meas
  have hacc_le : ENNReal.ofReal c₀ * μ_C B ≤
      mhKernel μ_C P Q c B := by
    rw [mhKernel_def, acceptRejectKernel_apply' _ hα_meas _ hB]
    refine le_trans ?_ le_self_add
    rw [proposalDensityKernel_apply μ_C hQ_meas c,
      setLIntegral_withDensity_eq_lintegral_mul₀ (hQ_meas.of_uncurry_left.aemeasurable)
        (hα_meas.of_uncurry_left.aemeasurable) hB]
    have hpt : ∀ c' : C, ENNReal.ofReal c₀ ≤ Q c c' * mhAcceptProb P Q c c' := fun c' ↦ by
      have hPQ_pos : 0 < πHat c * q c c' :=
        mul_pos (hmπ.trans_le (hπ_lb c)) (hmq.trans_le (hq_lb c c'))
      have hPQ_ne0 : P c * Q c c' ≠ 0 := by
        rw [← ENNReal.ofReal_mul (hmπ.trans_le (hπ_lb c)).le]
        exact (ENNReal.ofReal_pos.mpr hPQ_pos).ne'
      have hα_ge : ENNReal.ofReal r ≤ mhAcceptProb P Q c c' := by
        rw [mhAcceptProb_of_mul_ne_zero hPQ_ne0]
        refine le_min (ENNReal.ofReal_le_one.mpr hr_le) ?_
        have hnum : ENNReal.ofReal (mπ * mq) ≤ P c' * Q c' c := by
          rw [← ENNReal.ofReal_mul (hmπ.trans_le (hπ_lb c')).le]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul (hπ_lb c') (hq_lb c' c) hmq.le (hmπ.trans_le (hπ_lb c')).le)
        have hden : P c * Q c c' ≤ ENNReal.ofReal (Mπ * Mq) := by
          rw [← ENNReal.ofReal_mul (hmπ.trans_le (hπ_lb c)).le]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul (hπ_ub c) (hq_ub c c') (hmq.trans_le (hq_lb c c')).le hMπ.le)
        have hdiv : ENNReal.ofReal (mπ * mq) / ENNReal.ofReal (Mπ * Mq) ≤
            (P c' * Q c' c) / (P c * Q c c') :=
          ENNReal.div_le_div hnum hden
        rwa [← ENNReal.ofReal_div_of_pos (mul_pos hMπ hMq)] at hdiv
      have hQ_ge : ENNReal.ofReal mq ≤ Q c c' := ENNReal.ofReal_le_ofReal (hq_lb c c')
      rw [ENNReal.ofReal_mul hmq.le]
      exact mul_le_mul' hQ_ge hα_ge
    calc ENNReal.ofReal c₀ * μ_C B = ∫⁻ _ in B, ENNReal.ofReal c₀ ∂μ_C := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ c' in B, (Q c c' * mhAcceptProb P Q c c') ∂μ_C :=
          setLIntegral_mono_ae' hB (ae_of_all _ fun c' _ ↦ hpt c')
  have hν_eq : ν B = (μ_C Set.univ)⁻¹ * μ_C B := by
    rw [normalizedDensityMeasure_apply _ _ hB, lintegral_one, setLIntegral_const, one_mul]
  rw [hν_eq, ← mul_assoc]
  have hε_bound : ENNReal.ofReal ε * (μ_C Set.univ)⁻¹ ≤ ENNReal.ofReal c₀ := by
    calc ENNReal.ofReal ε * (μ_C Set.univ)⁻¹
        ≤ ENNReal.ofReal (μ_C.real Set.univ * c₀) * (μ_C Set.univ)⁻¹ :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (min_le_left _ _)) bot_le
      _ = ENNReal.ofReal (μ_C.real Set.univ) * ENNReal.ofReal c₀ * (μ_C Set.univ)⁻¹ := by
          rw [ENNReal.ofReal_mul hμC_real_pos.le]
      _ = μ_C Set.univ * (μ_C Set.univ)⁻¹ * ENNReal.ofReal c₀ := by
          rw [Measure.real, ENNReal.ofReal_toReal hμC_top]; ring
      _ = ENNReal.ofReal c₀ := by
          rw [ENNReal.mul_inv_cancel hμC_pos.ne' hμC_top, one_mul]
  exact (mul_le_mul_of_nonneg_right hε_bound bot_le).trans hacc_le

/-- **Uniformly regular foliation geometric convergence corollary (Section 3.2.3, L2919–2987)**:
if `\sigma_{\min}(\nabla \boldsymbol{\xi}(\boldsymbol{\theta})) \ge \delta > 0` on
`\Theta`, the resampling error constant `C(\boldsymbol{c})` is uniformly bounded by `C_\delta`,
and `\tilde{\pi}_{\mathcal{C}}, q` are positive and continuous on the compact identifiable
image `\mathcal{C}`, then the marginal Metropolis--Hastings chain on `\mathcal{C}` is uniformly
geometrically ergodic (`r(k) \le M \rho^k`) and fresh-draw reconstruction satisfies
`d_{\mathrm{TV}} \le M \rho^k + C_\delta / \sqrt{N}`. -/
theorem thm_uniformlyRegular_foliation_ergodic {d q N : ℕ} {E : Type*} [MeasurableSpace E]
    (M : PseudoMarginalAssumptions d q N E) {δ C_δ : ℝ} (hδ : 0 < δ)
    (hσ : ∀ θ ∈ M.admissible, ∀ u : EuclideanSpace ℝ (Fin q),
      δ * ‖u‖ ≤ ‖(fderiv ℝ M.rationalMap.eval θ).adjoint u‖)
    (hC_unif : ∀ c, resamplingTVConst (∫ θ, M.weight c θ ∂(M.fiberKernel c))
      (∫ θ, M.weight c θ ^ 2 ∂(M.fiberKernel c)) ≤ C_δ)
    (hπ_cont : Continuous M.tildePiC) (hπ_pos : ∀ c, 0 < M.tildePiC c)
    (hq_cont : Continuous (Function.uncurry M.proposalDensity)) :
    have : SigmaFinite M.rangeRefMeasure := M.sigmaFinite_rangeRefMeasure
    have : IsMarkovKernel M.fiberKernel := M.isMarkovKernel_fiberKernel
    (∀ θ ∈ M.admissible,
      Surjective (fderiv ℝ M.rationalMap.eval θ) ∧ δ ^ q ≤ coareaJacobian M.rationalMap.eval θ) ∧
    ∃ M₀ > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      let κ_C := mhKernel M.rangeRefMeasure (fun c ↦ ENNReal.ofReal (M.tildePiC c))
        (fun c c' ↦ ENNReal.ofReal (M.proposalDensity c c'))
      have : IsMarkovKernel κ_C := isMarkovKernel_mhKernel M.rangeRefMeasure
        (ENNReal.measurable_ofReal.comp M.measurable_tildePiC)
        (ENNReal.measurable_ofReal.comp M.measurable_uncurry_proposal) M.lintegral_proposal_eq_one
      let π_C := marginalTargetMeasure M.rangeRefMeasure M.tildePiC
      let π_full := fullTargetMeasure M.rangeRefMeasure M.fiberKernel M.tildePiC
        M.measurable_uncurry_weight
      ∀ (ρ₀ : Measure ↥(M.rationalMap.eval '' M.admissible)) [IsProbabilityMeasure ρ₀] (k : ℕ),
        tvDist ((κ_C ^ k : Kernel _ _) ∘ₘ ρ₀) π_C ≤ M₀ * ρ ^ k ∧
        tvDist (resampledMarginalLaw M.fiberKernel N M.measurable_uncurry_weight
          ((κ_C ^ k : Kernel _ _) ∘ₘ ρ₀)) π_full ≤ M₀ * ρ ^ k + C_δ / Real.sqrt N := by
  have hjac : ∀ θ ∈ M.admissible,
      Surjective (fderiv ℝ M.rationalMap.eval θ) ∧ δ ^ q ≤ coareaJacobian M.rationalMap.eval θ :=
    fun θ hθ ↦ coareaJacobian_ge_pow_of_minSingularValue M.rationalMap.eval θ hδ (hσ θ hθ)
  have : CompactSpace ↥(M.rationalMap.eval '' M.admissible) :=
    isCompact_iff_compactSpace.mp M.isCompact_identifiableRange
  have hne : (Set.univ : Set ↥(M.rationalMap.eval '' M.admissible)).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    have : IsEmpty ↥(M.rationalMap.eval '' M.admissible) := ⟨fun x ↦ by
      have : x ∈ (∅ : Set ↥(M.rationalMap.eval '' M.admissible)) := hem ▸ Set.mem_univ x
      exact this⟩
    exact M.rangeRefMeasure_ne_zero (Measure.eq_zero_of_isEmpty M.rangeRefMeasure)
  obtain ⟨c_min, _, hc_min⟩ := isCompact_univ.exists_isMinOn hne hπ_cont.continuousOn
  obtain ⟨c_max, _, hc_max⟩ := isCompact_univ.exists_isMaxOn hne hπ_cont.continuousOn
  have hne_prod : (Set.univ : Set (↥(M.rationalMap.eval '' M.admissible) ×
      ↥(M.rationalMap.eval '' M.admissible))).Nonempty :=
    ⟨(c_min, c_min), trivial⟩
  obtain ⟨p_min, _, hp_min⟩ := isCompact_univ.exists_isMinOn hne_prod hq_cont.continuousOn
  obtain ⟨p_max, _, hp_max⟩ := isCompact_univ.exists_isMaxOn hne_prod hq_cont.continuousOn
  have : SigmaFinite M.rangeRefMeasure := M.sigmaFinite_rangeRefMeasure
  have : IsFiniteMeasure M.rangeRefMeasure := M.isFiniteMeasure_rangeRefMeasure
  obtain ⟨ε, ν, hε_pos, hε_le, _, hdoeb⟩ := isDoeblinMinorized_mhKernel_of_pos_bounds
    M.rangeRefMeasure_ne_zero M.measurable_tildePiC (hπ_pos c_min)
    (fun c ↦ hc_min (Set.mem_univ c)) (fun c ↦ hc_max (Set.mem_univ c))
    M.measurable_uncurry_proposal (M.pos_proposal p_min.1 p_min.2)
    (fun c c' ↦ hp_min (Set.mem_univ (c, c'))) (fun c c' ↦ hp_max (Set.mem_univ (c, c')))
    M.lintegral_proposal_eq_one
  let κ_C := mhKernel M.rangeRefMeasure (fun c ↦ ENNReal.ofReal (M.tildePiC c))
    (fun c c' ↦ ENNReal.ofReal (M.proposalDensity c c'))
  let π_C := marginalTargetMeasure M.rangeRefMeasure M.tildePiC
  have htilde_nn : ∀ᵐ c ∂M.rangeRefMeasure, 0 ≤ M.tildePiC c :=
    ae_of_all _ fun c ↦ (hπ_pos c).le
  have : IsProbabilityMeasure π_C :=
    isProbabilityMeasure_marginalTargetMeasure htilde_nn M.integrable_tildePiC
      M.pos_integral_tildePiC
  have hP_meas : Measurable fun c ↦ ENNReal.ofReal (M.tildePiC c) :=
    ENNReal.measurable_ofReal.comp M.measurable_tildePiC
  have hQ_meas : Measurable (Function.uncurry fun c c' ↦ ENNReal.ofReal (M.proposalDensity c c')) :=
    ENNReal.measurable_ofReal.comp M.measurable_uncurry_proposal
  have : IsMarkovKernel κ_C := isMarkovKernel_mhKernel M.rangeRefMeasure hP_meas hQ_meas
    M.lintegral_proposal_eq_one
  have hκ_inv : κ_C.Invariant π_C := by
    rw [show π_C = normalizedDensityMeasure M.rangeRefMeasure
      (fun c ↦ ENNReal.ofReal (M.tildePiC c)) from marginalTargetMeasure_def _ _]
    exact invariant_mhKernel_normalizedDensityMeasure
      M.rangeRefMeasure hP_meas hQ_meas (fun _ ↦ ENNReal.ofReal_ne_top)
      (fun _ _ ↦ ENNReal.ofReal_ne_top) M.lintegral_proposal_eq_one
  refine ⟨hjac, 2, by norm_num, 1 - ε, ⟨by linarith, by linarith⟩, ?_⟩
  dsimp only
  intro ρ₀ _ k
  have : IsMarkovKernel M.fiberKernel := M.isMarkovKernel_fiberKernel
  have : IsProbabilityMeasure ((κ_C ^ k : Kernel _ _) ∘ₘ ρ₀) := inferInstance
  have hrk : tvDist ((κ_C ^ k : Kernel _ _) ∘ₘ ρ₀) π_C ≤ 2 * (1 - ε) ^ k := by
    have hpow := hdoeb.tvDist_pow_comp_le (μ := ρ₀) (μ' := π_C) k
    rwa [hκ_inv.pow_comp k] at hpow
  have hw_nn : ∀ c θ, 0 ≤ M.weight c θ := fun c θ ↦ (M.pos_weight c θ).le
  have hZ : ∀ c, 0 < ∫ θ, M.weight c θ ∂(M.fiberKernel c) := fun c ↦ by
    rw [M.unbiased_tildePiC]; exact hπ_pos c
  have hC_meas : Measurable (fun c ↦ resamplingTVConst
      (∫ θ, M.weight c θ ∂(M.fiberKernel c)) (∫ θ, M.weight c θ ^ 2 ∂(M.fiberKernel c))) := by
    have h1 : Measurable fun c ↦ ∫ θ, M.weight c θ ∂(M.fiberKernel c) := by
      simpa only [M.unbiased_tildePiC] using M.measurable_tildePiC
    have hsq_un : Measurable (Function.uncurry fun c θ ↦ ENNReal.ofReal (M.weight c θ ^ 2)) :=
      ENNReal.measurable_ofReal.comp (M.measurable_uncurry_weight.pow_const 2)
    have h2 : Measurable fun c ↦ ∫ θ, M.weight c θ ^ 2 ∂(M.fiberKernel c) := by
      have heq : (fun c ↦ ∫ θ, M.weight c θ ^ 2 ∂(M.fiberKernel c)) =
          fun c ↦ (∫⁻ θ, ENNReal.ofReal (M.weight c θ ^ 2) ∂(M.fiberKernel c)).toReal := by
        ext c
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
          ((M.memLp_weight c).integrable_sq.aestronglyMeasurable)]
      rw [heq]
      exact hsq_un.lintegral_kernel_prod_right.ennreal_toReal
    simp_rw [resamplingTVConst_apply]
    exact (((measurable_const.mul h2.sqrt).div h1).add
      ((measurable_const.mul h2).div (h1.pow_const 2)))
  have hC_int : Integrable (fun c ↦ resamplingTVConst
      (∫ θ, M.weight c θ ∂(M.fiberKernel c)) (∫ θ, M.weight c θ ^ 2 ∂(M.fiberKernel c)))
      ((κ_C ^ k : Kernel _ _) ∘ₘ ρ₀) := by
    refine Integrable.mono' (integrable_const C_δ) hC_meas.aestronglyMeasurable
      (ae_of_all _ fun c ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (resamplingTVConst_nonneg (hZ c).le
      (integral_nonneg fun _ ↦ sq_nonneg _))]
    exact hC_unif c
  have hfresh := tvDist_resampledMarginalLaw_le_of_uniform_bound M.fiberKernel M.pos_sampleCount
    M.measurable_uncurry_weight hw_nn M.memLp_weight hZ htilde_nn M.integrable_tildePiC
    M.pos_integral_tildePiC ((κ_C ^ k : Kernel _ _) ∘ₘ ρ₀) hC_unif hC_int
  exact ⟨hrk, hfresh.trans (by gcongr)⟩

end UniformRegularity

end Papers.arxiv_2607_13243
