module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Inoue, Michel Mandjes, Liron
   Ravner, "Structure-Aware Online Optimization of the Age of Information with Unknown System
   Statistics", arXiv:2610.13142 (v1), https://arxiv.org/abs/2610.13142. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13142.Example1
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Example 1 (Part IIIa): Covariance Matrix, Multivariate CLT, and Sample Covariance Consistency

This module formalizes the multivariate CLT and empirical covariance foundations of Appendix D of
`arXiv:2610.13142v1` for Example 1 under standard Lean axioms:

* **Covariance matrix (`\eqref{eq:CLT-theta-A}`)**:
  `fcfsCovMatrix`, `posSemidef_fcfsCovMatrix`, and `quadForm_fcfsCovMatrix_eq_integral`.
* **Multivariate CLT (`\eqref{eq:CLT-theta-A}`)**:
  `fcfs_rawEstimator_clt`.
* **Asymptotic inactivity of truncation**:
  `fcfsTruncEstimator_eq_raw_of_mem_fcfsParamSpace`,
  `tendsto_measureReal_fcfsRawEstimator_notMem_fcfsParamSpace`, and
  `tendsto_measureReal_fcfsTruncEstimator_ne_raw`.
* **Strong laws and sample covariance consistency**:
  `fcfsSampleCovMatrix`, `posSemidef_fcfsSampleCovMatrix`, `tendsto_ae_fcfsRawEstimator`,
  `tendsto_ae_fcfsTruncEstimator`, `tendsto_ae_fcfsSampleCovMatrix`,
  `tendstoInMeasure_fcfsSampleCovMatrix_entry`, and `tendsto_measureReal_fcfsSampleCovMatrix_entry`.

## Source correspondence

* `arXiv:2610.13142v1`, Appendix D (`\label{app:delta}`, `\eqref{eq:Z-A}`–`\eqref{eq:CLT-theta-A}`,
  `\eqref{eq:CI-A}`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped MeasureTheory ProbabilityTheory RealInnerProductSpace NNReal

namespace Papers.arxiv_2610_13142

/-! ### Internal and Shared Measurability, Moment, and Convergence Helpers -/

private lemma ae_nonneg_of_Iio_zero {μ : Measure ℝ} (hsupp : μ (Set.Iio 0) = 0) :
    ∀ᵐ u ∂μ, 0 ≤ u := by
  rwa [ae_iff, show {u : ℝ | ¬ (0 : ℝ) ≤ u} = Set.Iio 0 by ext u; simp]

private lemma integral_fin4_sum {μ : Measure ℝ} {f : Fin 4 → ℝ → ℝ}
    (hf : ∀ a, Integrable (f a) μ) :
    ∑ a : Fin 4, ∫ h, f a h ∂μ = ∫ h, ∑ a : Fin 4, f a h ∂μ := by
  simp only [Fin.sum_univ_four]
  have h01 : ∫ h, f 0 h ∂μ + ∫ h, f 1 h ∂μ = ∫ h, f 0 h + f 1 h ∂μ :=
    (integral_add (hf 0) (hf 1)).symm
  have h012 : ∫ h, f 0 h + f 1 h ∂μ + ∫ h, f 2 h ∂μ = ∫ h, f 0 h + f 1 h + f 2 h ∂μ :=
    (integral_add ((hf 0).add (hf 1)) (hf 2)).symm
  have h0123 : ∫ h, f 0 h + f 1 h + f 2 h ∂μ + ∫ h, f 3 h ∂μ =
      ∫ h, f 0 h + f 1 h + f 2 h + f 3 h ∂μ :=
    (integral_add (((hf 0).add (hf 1)).add (hf 2)) (hf 3)).symm
  linarith

/-- `AE`-measurability of `fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω)`. -/
theorem aemeasurable_fcfsRawEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {lam : ℝ} {H : ℕ → Ω → ℝ} (hH : ∀ k, AEMeasurable (H k) P) (n : ℕ) :
    AEMeasurable (fun ω ↦ fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω)) P := by
  have hObs : Measurable (fcfsObsVec lam) :=
    (continuous_fcfsObsVec.comp (continuous_const.prodMk continuous_id)).measurable
  have hsum : AEMeasurable (fun ω ↦ ∑ i : Fin n, fcfsObsVec lam (H i.1 ω)) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hObs.comp_aemeasurable (hH i.1)
  have hmean : (fun ω ↦ fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω)) =
      fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, fcfsObsVec lam (H i.1 ω) := by
    ext ω; simp [fcfsRawEstimator_apply, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]
  rw [hmean]
  exact (measurable_const_smul (n : ℝ)⁻¹).comp_aemeasurable hsum

/-- `AE`-measurability of `fcfsTruncEstimator lamMin lamMax K ε lam (fun i : Fin n ↦ H i.1 ω)`. -/
theorem aemeasurable_fcfsTruncEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {lamMin lamMax K ε lam : ℝ} {H : ℕ → Ω → ℝ} (hH : ∀ k, AEMeasurable (H k) P) (n : ℕ) :
    AEMeasurable (fun ω ↦ fcfsTruncEstimator lamMin lamMax K ε lam (fun i : Fin n ↦ H i.1 ω))
      P := by
  have hcont : Continuous (fun v : Fin n → ℝ ↦ fcfsTruncEstimator lamMin lamMax K ε lam v) :=
    (continuous_fcfsTruncEstimator_prod lamMin lamMax K ε n).comp
      (continuous_const.prodMk continuous_id)
  have hvec : AEMeasurable (fun ω (i : Fin n) ↦ H i.1 ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ hH i.1
  exact hcont.measurable.comp_aemeasurable hvec

/-- Coordinatewise `L^2(μH)` membership for `fcfsObsVec lam`. -/
theorem memLp_fcfsObsVec_coord {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH) {lam : ℝ} (hlam : 0 ≤ lam) (a : Fin 4) :
    MemLp (fun h ↦ fcfsObsVec lam h a) 2 μH := by
  have hMeas : Continuous (fun h ↦ fcfsObsVec lam h a) :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) a).comp
      (continuous_fcfsObsVec.comp (continuous_const.prodMk continuous_id))
  refine (memLp_two_fcfsObsVec hsupp hH4 hlam).mono hMeas.aestronglyMeasurable ?_
  filter_upwards with h
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (fcfsObsVec lam h) a

/-- Coordinatewise unbiasedness `∫ h, fcfsObsVec lam h a ∂μH = fcfsTrueParam μH lam a`. -/
theorem integral_fcfsObsVec_coord {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH) {lam : ℝ} (hlam : 0 ≤ lam) (a : Fin 4) :
    ∫ h, fcfsObsVec lam h a ∂μH = fcfsTrueParam μH lam a := by
  have h := integral_fcfsObsVec_eq_trueParam hsupp hH2 hlam
  fin_cases a
  · exact h.1.trans (fcfsTrueParam_zero μH lam).symm
  · exact h.2.1.trans (fcfsTrueParam_one μH lam).symm
  · exact h.2.2.1.trans (fcfsTrueParam_two μH lam).symm
  · exact h.2.2.2.1.trans (fcfsTrueParam_three μH lam).symm

/-- Transfer of `TendstoInDistribution` when `P {ω | Y n ω ≠ X n ω} → 0`. -/
theorem tendstoInDistribution_of_tendsto_measureReal_ne {J E Ω' : Type*} {Ω : J → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : J) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [PseudoMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {l : Filter J} [l.IsCountablyGenerated]
    {X Y : (i : J) → Ω i → E} {Z : Ω' → E} (hXZ : TendstoInDistribution X l Z P P')
    (hY : ∀ i, AEMeasurable (Y i) (P i))
    (hne : Tendsto (fun i ↦ (P i).real {ω | Y i ω ≠ X i ω}) l (𝓝 0)) :
    TendstoInDistribution Y l Z P P' :=
  tendstoInDistribution_of_tendsto_measure_dist_ge hXZ hY fun _ hε ↦
    squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun i ↦ measureReal_mono (s₂ := {ω | Y i ω ≠ X i ω})
        fun _ hle heq ↦ by simp [heq, not_le_of_gt hε] at hle) hne

/-- Almost-sure convergence of real random variables implies convergence in probability. -/
theorem tendsto_measureReal_abs_sub_ge_of_tendsto_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {c : ℝ}
    (hf : ∀ n, AEMeasurable (f n) P)
    (h_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 c)) :
    ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |f n ω - c|}) atTop (𝓝 0) := by
  intro ε hε
  have hm : TendstoInMeasure P f atTop (fun _ ↦ c) :=
    MeasureTheory.tendstoInMeasure_of_tendsto_ae (fun n ↦ (hf n).aestronglyMeasurable) h_ae
  have hdist := (MeasureTheory.tendstoInMeasure_iff_dist.mp hm) ε hε
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hdist
  dsimp only [Function.comp_def] at hreal
  simpa only [ENNReal.toReal_zero, Real.dist_eq, ← Measure.real_def] using hreal

/-! ### 1. Covariance Matrix $\Sigma(\lambda)$ (`\eqref{eq:CLT-theta-A}`) -/

/-- Covariance matrix $\Sigma(\lambda) = \mathrm{Cov}(\boldsymbol{Z}_1(\lambda))$ of the
four-dimensional observation vector `fcfsObsVec lam` under service-time law $\mu_H$. -/
noncomputable def fcfsCovMatrix (μH : Measure ℝ) (lam : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  TauCeti.covMatrix (μH.map (fcfsObsVec lam))

/-- Unapplied characterization of `fcfsCovMatrix`. -/
theorem fcfsCovMatrix_def (μH : Measure ℝ) :
    fcfsCovMatrix μH = fun lam ↦ TauCeti.covMatrix (μH.map (fcfsObsVec lam)) := by rfl

/-- Pointwise evaluation of `fcfsCovMatrix`. -/
@[simp] theorem fcfsCovMatrix_eq (μH : Measure ℝ) (lam : ℝ) :
    fcfsCovMatrix μH lam = TauCeti.covMatrix (μH.map (fcfsObsVec lam)) := by rfl

/-- Entrywise covariance identity $\Sigma_{ab}(\lambda) = \mathrm{Cov}(Z_{a,1}(\lambda),
Z_{b,1}(\lambda))$ under $H \in L^4(\mu_H)$, $\mu_H((-\infty, 0)) = 0$, and $\lambda \ge 0$. -/
theorem fcfsCovMatrix_apply {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH) {lam : ℝ} (hlam : 0 ≤ lam)
    (a b : Fin 4) :
    fcfsCovMatrix μH lam a b =
      cov[fun h ↦ fcfsObsVec lam h a, fun h ↦ fcfsObsVec lam h b; μH] :=
  ProbabilityTheory.covMatrix_map_apply (memLp_two_fcfsObsVec hsupp hH4 hlam) a b

/-- Positive semidefiniteness of `fcfsCovMatrix μH lam`. -/
theorem posSemidef_fcfsCovMatrix {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH) {lam : ℝ} (hlam : 0 ≤ lam) :
    (fcfsCovMatrix μH lam).PosSemidef :=
  ProbabilityTheory.posSemidef_covMatrix_map (memLp_two_fcfsObsVec hsupp hH4 hlam)

/-- Integral representation of the quadratic form $J^\top \Sigma(\lambda) J =
\mathbb{E}[(\sum_a J_a (Z_{a,1}(\lambda) - \theta_{\lambda, a}))^2]$. -/
theorem quadForm_fcfsCovMatrix_eq_integral {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH) {lam : ℝ} (hlam : 0 ≤ lam)
    (J : EuclideanSpace ℝ (Fin 4)) :
    J.ofLp ⬝ᵥ (fcfsCovMatrix μH lam).mulVec J.ofLp =
      ∫ h, (∑ a : Fin 4, J a * (fcfsObsVec lam h a - fcfsTrueParam μH lam a)) ^ 2 ∂μH := by
  let Z : Fin 4 → ℝ → ℝ := fun a h ↦ fcfsObsVec lam h a
  let θ : Fin 4 → ℝ := fun a ↦ fcfsTrueParam μH lam a
  have hH2 : MemLp id 2 μH := hH4.mono_exponent (by norm_num)
  have hMem : ∀ a : Fin 4, MemLp (fun h ↦ J a * (Z a h - θ a)) 2 μH := fun a ↦
    ((memLp_fcfsObsVec_coord hsupp hH4 hlam a).sub (memLp_const (θ a))).const_mul (J a)
  have hMean : ∀ a : Fin 4, ∫ h, Z a h ∂μH = θ a :=
    fun a ↦ integral_fcfsObsVec_coord hsupp hH2 hlam a
  have hCov : ∀ a b : Fin 4, fcfsCovMatrix μH lam a b =
      ∫ h, (Z a h - θ a) * (Z b h - θ b) ∂μH := fun a b ↦ by
    rw [fcfsCovMatrix_apply hsupp hH4 hlam a b]
    change ∫ h, (Z a h - ∫ x, Z a x ∂μH) * (Z b h - ∫ x, Z b x ∂μH) ∂μH = _
    simp_rw [hMean]
  have hInt : ∀ a b : Fin 4,
      Integrable (fun h ↦ (J a * (Z a h - θ a)) * (J b * (Z b h - θ b))) μH :=
    fun a b ↦ (hMem a).integrable_mul (hMem b)
  simp only [dotProduct, Matrix.mulVec, hCov]
  calc ∑ a : Fin 4, J a * ∑ b : Fin 4, (∫ h, (Z a h - θ a) * (Z b h - θ b) ∂μH) * J b
      = ∑ a : Fin 4, ∑ b : Fin 4, ∫ h, (J a * (Z a h - θ a)) * (J b * (Z b h - θ b)) ∂μH := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← integral_mul_const, ← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun h ↦ by ring)
    _ = ∑ a : Fin 4, ∫ h, ∑ b : Fin 4, (J a * (Z a h - θ a)) * (J b * (Z b h - θ b)) ∂μH :=
        Finset.sum_congr rfl fun a _ ↦ integral_fin4_sum fun b ↦ hInt a b
    _ = ∫ h, ∑ a : Fin 4, ∑ b : Fin 4, (J a * (Z a h - θ a)) * (J b * (Z b h - θ b)) ∂μH :=
        integral_fin4_sum fun a ↦ by
          have heq : (fun h ↦ ∑ b : Fin 4, (J a * (Z a h - θ a)) * (J b * (Z b h - θ b))) =
              fun h ↦ (J a * (Z a h - θ a)) * (J 0 * (Z 0 h - θ 0)) +
                (J a * (Z a h - θ a)) * (J 1 * (Z 1 h - θ 1)) +
                (J a * (Z a h - θ a)) * (J 2 * (Z 2 h - θ 2)) +
                (J a * (Z a h - θ a)) * (J 3 * (Z 3 h - θ 3)) := by
            ext h; rw [Fin.sum_univ_four]
          rw [heq]
          exact (((hInt a 0).add (hInt a 1)).add (hInt a 2)).add (hInt a 3)
    _ = ∫ h, (∑ a : Fin 4, J a * (Z a h - θ a)) ^ 2 ∂μH := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
        dsimp only
        rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm

/-! ### 2. Multivariate Central Limit Theorem (`\eqref{eq:CLT-theta-A}`) -/

/-- **Multivariate CLT (`\eqref{eq:CLT-theta-A}`)**: for i.i.d. service times $H_k \sim \mu_H$
with $\mu_H((-\infty, 0)) = 0$ and $H \in L^4(\mu_H)$,
$\sqrt{n}(\hat{\boldsymbol{\theta}}_{\mathrm{raw}, n} - \boldsymbol{\theta}_\lambda)
\xrightarrow{d} \mathrm{N}(\mathbf{0}, \Sigma(\lambda))$. -/
theorem fcfs_rawEstimator_clt {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μH : Measure ℝ} [IsProbabilityMeasure μH] (hsupp : μH (Set.Iio 0) = 0)
    (hH4 : MemLp id 4 μH) {lam : ℝ} (hlam : 0 ≤ lam) {H : ℕ → Ω → ℝ}
    (hH_law : ∀ k, HasLaw (H k) μH P) (hH_indep : iIndepFun H P)
    {Z : Ω' → EuclideanSpace ℝ (Fin 4)}
    (hZ : HasLaw Z (multivariateGaussian 0 (fcfsCovMatrix μH lam)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) •
        (fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω) - fcfsTrueParam μH lam))
      atTop Z (fun _ ↦ P) P' := by
  let X : ℕ → Ω → EuclideanSpace ℝ (Fin 4) := fun k ω ↦ fcfsObsVec lam (H k ω)
  have hObs_meas : Measurable (fcfsObsVec lam) :=
    (continuous_fcfsObsVec.comp (continuous_const.prodMk continuous_id)).measurable
  have hX_indep : iIndepFun X P := hH_indep.comp (fun _ ↦ fcfsObsVec lam) (fun _ ↦ hObs_meas)
  have hX_ident : ∀ k, IdentDistrib (X k) (X 0) P P := fun k ↦
    ((hH_law k).identDistrib (hH_law 0)).comp hObs_meas
  have hX_memLp : MemLp (X 0) 2 P := by
    have hmap : MemLp (fcfsObsVec lam) 2 (P.map (H 0)) :=
      (hH_law 0).map_eq.symm ▸ memLp_two_fcfsObsVec hsupp hH4 hlam
    exact (memLp_map_measure_iff hObs_meas.aestronglyMeasurable (hH_law 0).aemeasurable).mp hmap
  have hmap_eq : P.map (X 0) = μH.map (fcfsObsVec lam) := by
    change P.map (fcfsObsVec lam ∘ H 0) = μH.map (fcfsObsVec lam)
    rw [← AEMeasurable.map_map_of_aemeasurable hObs_meas.aemeasurable (hH_law 0).aemeasurable,
      (hH_law 0).map_eq]
  have hZ' : HasLaw Z (multivariateGaussian 0 (TauCeti.covMatrix (P.map (X 0)))) P' := by
    rwa [hmap_eq, ← fcfsCovMatrix_eq]
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    hX_indep hX_ident hX_memLp hZ'
  have hmean : ∫ ω', X 0 ω' ∂P = fcfsTrueParam μH lam := by
    change ∫ ω', fcfsObsVec lam (H 0 ω') ∂P = fcfsTrueParam μH lam
    rw [← integral_map (hH_law 0).aemeasurable hObs_meas.aestronglyMeasurable, (hH_law 0).map_eq]
    exact (integral_fcfsObsVec_eq_trueParam hsupp (hH4.mono_exponent (by norm_num)) hlam).2.2.2.2
  have hraw_aem : ∀ n : ℕ, AEMeasurable (fun ω ↦ √(n : ℝ) •
      (fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω) - fcfsTrueParam μH lam)) P := fun n ↦
    (measurable_const_smul (√(n : ℝ))).comp_aemeasurable
      ((aemeasurable_fcfsRawEstimator (fun k ↦ (hH_law k).aemeasurable) n).sub_const _)
  refine hclt.congr' hraw_aem ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hmean_eq : fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω) =
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω := by
    rw [fcfsRawEstimator_apply, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]
    congr 1; exact Fin.sum_univ_eq_sum_range (fun k ↦ X k ω) n
  have hsqn : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hsc1 : (√(n : ℝ))⁻¹ = √(n : ℝ) * (n : ℝ)⁻¹ := by
    field_simp [hsqrt_pos.ne', hn_pos.ne']; exact hsqn.symm
  dsimp only
  rw [hmean, hmean_eq]
  simp only [smul_sub, smul_smul, hsc1, mul_assoc, inv_mul_cancel₀ hn_pos.ne', mul_one]

/-! ### 3. Asymptotic Inactivity of Truncation -/

/-- Whenever `fcfsRawEstimator lam H ∈ fcfsParamSpace lamMin lamMax K ε`, clamping is a no-op
and `fcfsTruncEstimator lamMin lamMax K ε lam H = fcfsRawEstimator lam H`. -/
theorem fcfsTruncEstimator_eq_raw_of_mem_fcfsParamSpace {lamMin lamMax K ε lam : ℝ} {n : ℕ}
    {H : Fin n → ℝ} (hmem : fcfsRawEstimator lam H ∈ fcfsParamSpace lamMin lamMax K ε) :
    fcfsTruncEstimator lamMin lamMax K ε lam H = fcfsRawEstimator lam H := by
  obtain ⟨h0, h1, h2, h3⟩ := mem_fcfsParamSpace_iff.mp hmem
  ext j
  fin_cases j
  · change fcfsTruncEstimator lamMin lamMax K ε lam H 0 = fcfsRawEstimator lam H 0
    rw [fcfsTruncEstimator_zero, ProbabilityTheory.projIcc_eq_self h0]
  · change fcfsTruncEstimator lamMin lamMax K ε lam H 1 = fcfsRawEstimator lam H 1
    rw [fcfsTruncEstimator_one, ProbabilityTheory.projIcc_eq_self h1]
  · change fcfsTruncEstimator lamMin lamMax K ε lam H 2 = fcfsRawEstimator lam H 2
    rw [fcfsTruncEstimator_two, ProbabilityTheory.projIcc_eq_self h2]
  · change fcfsTruncEstimator lamMin lamMax K ε lam H 3 = fcfsRawEstimator lam H 3
    rw [fcfsTruncEstimator_three, ProbabilityTheory.projIcc_eq_self h3]

/-- Asymptotic interior inclusion: under the strict margin condition
$\epsilon < \min\{\lambda_{\max}^{-1} - \mathbb{E}[H],\, K - \mathbb{E}[H^2],\,
f_H^*(\lambda_{\max})\}$, the probability $\mathbb{P}(\hat{\boldsymbol{\theta}}_{\mathrm{raw}, n}
\notin \Theta_\epsilon) \to 0$ as $n \to \infty$. -/
theorem tendsto_measureReal_fcfsRawEstimator_notMem_fcfsParamSpace {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH) {lamMin lamMax K ε lam : ℝ}
    (hlamMin : 0 < lamMin) (hl : lamMin ≤ lam) (hu : lam ≤ lamMax)
    (hε_lt : ε < min (lamMax⁻¹ - ∫ h, h ∂μH)
      (min (K - ∫ h, h ^ 2 ∂μH) (ProbabilityTheory.serviceLaplace μH lamMax)))
    {H : ℕ → Ω → ℝ} (hH_law : ∀ k, HasLaw (H k) μH P) (hH_indep : iIndepFun H P) :
    Tendsto (fun (n : ℕ) ↦ P.real {ω |
        fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω) ∉ fcfsParamSpace lamMin lamMax K ε})
      atTop (𝓝 0) := by
  have hlam_pos : 0 < lam := hlamMin.trans_le hl
  let δ : ℝ := min ((lamMax⁻¹ - ε) - ∫ h, h ∂μH)
    (min ((K - ε) - ∫ h, h ^ 2 ∂μH) (ProbabilityTheory.serviceLaplace μH lamMax - ε))
  have hε1 : ε < lamMax⁻¹ - ∫ h, h ∂μH := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε2 : ε < K - ∫ h, h ^ 2 ∂μH :=
    lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hε3 : ε < ProbabilityTheory.serviceLaplace μH lamMax :=
    lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_right _ _))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hclt := fcfs_rawEstimator_clt hsupp hH4 hlam_pos.le hH_law hH_indep
    (HasLaw.id (μ := multivariateGaussian 0 (fcfsCovMatrix μH lam)))
  have hnorm_tendsto := MeasureTheory.tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hclt hδ_pos
  have hae_nonneg : ∀ᵐ ω ∂P, ∀ k : ℕ, 0 ≤ H k ω := by
    rw [ae_all_iff]
    exact fun k ↦ ((hH_law k).ae_iff measurableSet_Ici.mem).mpr (ae_nonneg_of_Iio_zero hsupp)
  have hnull_neg : P.real {ω | ¬ ∀ k : ℕ, 0 ≤ H k ω} = 0 := by
    rw [measureReal_eq_zero_iff]; exact ae_iff.mp hae_nonneg
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [zero_add] using (tendsto_const_nhds (x := (0 : ℝ))).add hnorm_tendsto)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hsub : {ω : Ω | fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω) ∉
        fcfsParamSpace lamMin lamMax K ε} ⊆
      {ω | ¬ ∀ k : ℕ, 0 ≤ H k ω} ∪
        {ω | δ ≤ ‖fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω) -
          fcfsTrueParam μH lam‖} := by
    intro ω hnot
    by_cases hH : ∀ k : ℕ, 0 ≤ H k ω
    · right
      by_contra hmem
      have hlt : ‖fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω) - fcfsTrueParam μH lam‖ < δ :=
        not_le.mp hmem
      apply hnot
      rw [mem_fcfsParamSpace_iff]
      let raw := fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω)
      have hcoord_le (j : Fin 4) : |raw j - fcfsTrueParam μH lam j| ≤
          ‖raw - fcfsTrueParam μH lam‖ := by
        simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
          PiLp.norm_apply_le (raw - fcfsTrueParam μH lam) j
      have hd0 : |raw 0 - ∫ h, h ∂μH| < δ := by
        simpa only [fcfsTrueParam_zero] using (hcoord_le 0).trans_lt hlt
      have hd1 : |raw 1 - ∫ h, h ^ 2 ∂μH| < δ := by
        simpa only [fcfsTrueParam_one] using (hcoord_le 1).trans_lt hlt
      have hd2 : |raw 2 - ProbabilityTheory.serviceLaplace μH lam| < δ := by
        simpa only [fcfsTrueParam_two] using (hcoord_le 2).trans_lt hlt
      have hL_ge : ProbabilityTheory.serviceLaplace μH lamMax ≤
          ProbabilityTheory.serviceLaplace μH lam :=
        ProbabilityTheory.antitoneOn_serviceLaplace hsupp hlam_pos.le (hlam_pos.le.trans hu) hu
      have h0_nn : 0 ≤ raw 0 := by
        rw [fcfsRawEstimator_coord, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun i _ ↦ by rw [fcfsObsVec_zero]; exact hH i.1)
      have h1_nn : 0 ≤ raw 1 := by
        rw [fcfsRawEstimator_coord, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun i _ ↦ by rw [fcfsObsVec_one]; exact sq_nonneg _)
      have h2_le_one : raw 2 ≤ 1 := by
        rw [fcfsRawEstimator_coord, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul,
          Fintype.card_fin]
        calc (n : ℝ)⁻¹ * ∑ i : Fin n, fcfsObsVec lam (H i.1 ω) 2
            ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (1 : ℝ) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
                (inv_nonneg.mpr hn_pos.le)
              rw [fcfsObsVec_two, Real.exp_le_one_iff]
              nlinarith [hH i.1, hlam_pos]
          _ = 1 := by simp [hn_pos.ne']
      have h3_mem : raw 3 ∈ Set.Icc (-fcfsParamBound lamMin) 0 := by
        have h3eq := fcfsTruncEstimator_three_eq_raw (lamMax := lamMax) (K := K) (ε := ε)
          hlamMin hl (fun i : Fin n ↦ hH i.1)
        rw [fcfsTruncEstimator_three] at h3eq
        rw [← h3eq]
        exact ProbabilityTheory.projIcc_mem_Icc
          (neg_nonpos.mpr (fcfsParamBound_pos hlamMin).le) _
      refine ⟨⟨h0_nn, ?_⟩, ⟨h1_nn, ?_⟩, ⟨?_, h2_le_one⟩, h3_mem⟩
      · linarith [(abs_lt.mp hd0).2, min_le_left ((lamMax⁻¹ - ε) - ∫ h, h ∂μH)
          (min ((K - ε) - ∫ h, h ^ 2 ∂μH) (ProbabilityTheory.serviceLaplace μH lamMax - ε))]
      · linarith [(abs_lt.mp hd1).2, (min_le_right ((lamMax⁻¹ - ε) - ∫ h, h ∂μH) _).trans
          (min_le_left ((K - ε) - ∫ h, h ^ 2 ∂μH)
            (ProbabilityTheory.serviceLaplace μH lamMax - ε))]
      · linarith [(abs_lt.mp hd2).1, (min_le_right ((lamMax⁻¹ - ε) - ∫ h, h ∂μH) _).trans
          (min_le_right ((K - ε) - ∫ h, h ^ 2 ∂μH)
            (ProbabilityTheory.serviceLaplace μH lamMax - ε))]
    · exact Or.inl hH
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq
    (by rw [hnull_neg, zero_add]))

/-- Asymptotic inactivity of truncation: under the hypotheses of
`tendsto_measureReal_fcfsRawEstimator_notMem_fcfsParamSpace`,
$\mathbb{P}(\hat{\boldsymbol{\theta}}_{\mathrm{trunc}, n} \ne
\hat{\boldsymbol{\theta}}_{\mathrm{raw}, n}) \to 0$. -/
theorem tendsto_measureReal_fcfsTruncEstimator_ne_raw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH) {lamMin lamMax K ε lam : ℝ}
    (hlamMin : 0 < lamMin) (hl : lamMin ≤ lam) (hu : lam ≤ lamMax)
    (hε_lt : ε < min (lamMax⁻¹ - ∫ h, h ∂μH)
      (min (K - ∫ h, h ^ 2 ∂μH) (ProbabilityTheory.serviceLaplace μH lamMax)))
    {H : ℕ → Ω → ℝ} (hH_law : ∀ k, HasLaw (H k) μH P) (hH_indep : iIndepFun H P) :
    Tendsto (fun (n : ℕ) ↦ P.real {ω |
        fcfsTruncEstimator lamMin lamMax K ε lam (fun i : Fin n ↦ H i.1 ω) ≠
          fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω)})
      atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun n ↦ measureReal_mono
      (s₂ := {ω | fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω) ∉
        fcfsParamSpace lamMin lamMax K ε})
      fun _ hne hmem ↦ hne (fcfsTruncEstimator_eq_raw_of_mem_fcfsParamSpace hmem))
    (tendsto_measureReal_fcfsRawEstimator_notMem_fcfsParamSpace hsupp hH4 hlamMin hl hu
      hε_lt hH_law hH_indep)

/-! ### 4. Empirical Sample Covariance Matrix and Strong/Weak Consistency -/

/-- Empirical sample covariance matrix $\hat{\Sigma}_n(\lambda)$ of `fcfsObsVec lam (H i)`
normalized by $1/n$. -/
noncomputable def fcfsSampleCovMatrix (lam : ℝ) {n : ℕ} (H : Fin n → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun a b ↦ TauCeti.finiteMean ℝ (fun i : Fin n ↦
    (fcfsObsVec lam (H i) a - fcfsRawEstimator lam H a) *
      (fcfsObsVec lam (H i) b - fcfsRawEstimator lam H b))

/-- Unapplied characterization of `fcfsSampleCovMatrix`. -/
theorem fcfsSampleCovMatrix_def (lam : ℝ) {n : ℕ} :
    fcfsSampleCovMatrix lam (n := n) = fun H a b ↦ TauCeti.finiteMean ℝ (fun i : Fin n ↦
      (fcfsObsVec lam (H i) a - fcfsRawEstimator lam H a) *
        (fcfsObsVec lam (H i) b - fcfsRawEstimator lam H b)) := by rfl

/-- Entrywise evaluation of `fcfsSampleCovMatrix`. -/
theorem fcfsSampleCovMatrix_apply (lam : ℝ) {n : ℕ} (H : Fin n → ℝ) (a b : Fin 4) :
    fcfsSampleCovMatrix lam H a b = TauCeti.finiteMean ℝ (fun i : Fin n ↦
      (fcfsObsVec lam (H i) a - fcfsRawEstimator lam H a) *
        (fcfsObsVec lam (H i) b - fcfsRawEstimator lam H b)) := by rfl

/-- Positive semidefiniteness of `fcfsSampleCovMatrix lam H` for every sample size `n`. -/
theorem posSemidef_fcfsSampleCovMatrix (lam : ℝ) {n : ℕ} (H : Fin n → ℝ) :
    (fcfsSampleCovMatrix lam H).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
    intro a b
    simp only [fcfsSampleCovMatrix_apply, mul_comm]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, fcfsSampleCovMatrix_apply,
      TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul, Fintype.card_fin]
    let d : Fin n → Fin 4 → ℝ := fun i a ↦ fcfsObsVec lam (H i) a - fcfsRawEstimator lam H a
    have heq : ∑ a : Fin 4, v a * ∑ b : Fin 4, ((n : ℝ)⁻¹ * ∑ i : Fin n, d i a * d i b) * v b =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (∑ a : Fin 4, v a * d i a) ^ 2 := by
      have hLHS : ∑ a : Fin 4, v a * ∑ b : Fin 4,
            ((n : ℝ)⁻¹ * ∑ i : Fin n, d i a * d i b) * v b =
          (n : ℝ)⁻¹ * ∑ a : Fin 4, ∑ b : Fin 4, ∑ i : Fin n,
            (v a * d i a) * (v b * d i b) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hRHS : (n : ℝ)⁻¹ * ∑ i : Fin n, (∑ a : Fin 4, v a * d i a) ^ 2 =
          (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ a : Fin 4, ∑ b : Fin 4,
            (v a * d i a) * (v b * d i b) := by
        refine congr_arg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
      have hswap1 : ∑ a : Fin 4, ∑ b : Fin 4, ∑ i : Fin n, (v a * d i a) * (v b * d i b) =
          ∑ a : Fin 4, ∑ i : Fin n, ∑ b : Fin 4, (v a * d i a) * (v b * d i b) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hLHS, hRHS, hswap1, Finset.sum_comm]
    rw [heq]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `AE`-measurability of each entry of `fcfsSampleCovMatrix`. -/
theorem aemeasurable_fcfsSampleCovMatrix_entry {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam : ℝ} {H : ℕ → Ω → ℝ} (hH : ∀ k, AEMeasurable (H k) P) (n : ℕ)
    (a b : Fin 4) :
    AEMeasurable (fun ω ↦ fcfsSampleCovMatrix lam (fun i : Fin n ↦ H i.1 ω) a b) P := by
  have hObs : Measurable (fcfsObsVec lam) :=
    (continuous_fcfsObsVec.comp (continuous_const.prodMk continuous_id)).measurable
  have hRaw := aemeasurable_fcfsRawEstimator (lam := lam) hH n
  have haem (c : Fin 4) : ∀ i : Fin n, AEMeasurable (fun ω ↦
      fcfsObsVec lam (H i.1 ω) c - fcfsRawEstimator lam (fun j : Fin n ↦ H j.1 ω) c) P :=
    fun i ↦ ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) c).measurable.comp_aemeasurable
      (hObs.comp_aemeasurable (hH i.1))).sub
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) c).measurable.comp_aemeasurable hRaw)
  simp only [fcfsSampleCovMatrix_apply, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul,
    Fintype.card_fin]
  exact aemeasurable_const.mul
    (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ (haem a i).mul (haem b i))

/-- Strong law of large numbers for `fcfsRawEstimator`: almost surely,
$\hat{\boldsymbol{\theta}}_{\mathrm{raw}, n} \to \boldsymbol{\theta}_\lambda$. -/
theorem tendsto_ae_fcfsRawEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH) {lam : ℝ} (hlam : 0 ≤ lam)
    {H : ℕ → Ω → ℝ} (hH_law : ∀ k, HasLaw (H k) μH P) (hH_indep : iIndepFun H P) :
    ∀ᵐ ω ∂P, Tendsto (fun (n : ℕ) ↦ fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω))
      atTop (𝓝 (fcfsTrueParam μH lam)) := by
  have hObs : Measurable (fcfsObsVec lam) :=
    (continuous_fcfsObsVec.comp (continuous_const.prodMk continuous_id)).measurable
  have hH2 : MemLp id 2 μH := hH4.mono_exponent (by norm_num)
  have hcoord : ∀ j : Fin 4, ∀ᵐ ω ∂P, Tendsto
      (fun (n : ℕ) ↦ fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω) j)
      atTop (𝓝 (fcfsTrueParam μH lam j)) := fun j ↦ by
    have hm_j : Measurable (fun h ↦ fcfsObsVec lam h j) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable.comp hObs
    have hint : Integrable (fun ω ↦ fcfsObsVec lam (H 0 ω) j) P :=
      (hH_law 0).integrable_comp ((memLp_fcfsObsVec_coord hsupp hH4 hlam j).integrable one_le_two)
    have hind : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) (fun k ω ↦ fcfsObsVec lam (H k ω) j)) :=
      fun _ _ hij ↦ (hH_indep.indepFun hij).comp hm_j hm_j
    have hident : ∀ k, IdentDistrib (fun ω ↦ fcfsObsVec lam (H k ω) j)
        (fun ω ↦ fcfsObsVec lam (H 0 ω) j) P P := fun k ↦
      ((hH_law k).identDistrib (hH_law 0)).comp hm_j
    have hslln := ProbabilityTheory.strong_law_ae_real
      (fun k ω ↦ fcfsObsVec lam (H k ω) j) hint hind hident
    have hmean : ∫ ω, fcfsObsVec lam (H 0 ω) j ∂P = fcfsTrueParam μH lam j := by
      change ∫ ω, (fun h ↦ fcfsObsVec lam h j) (H 0 ω) ∂P = fcfsTrueParam μH lam j
      rw [← integral_map (hH_law 0).aemeasurable hm_j.aestronglyMeasurable, (hH_law 0).map_eq]
      exact integral_fcfsObsVec_coord hsupp hH2 hlam j
    filter_upwards [hslln] with ω hω
    rw [hmean] at hω
    refine hω.congr fun n ↦ ?_
    rw [fcfsRawEstimator_coord, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul, Fintype.card_fin,
      Fin.sum_univ_eq_sum_range (fun k ↦ fcfsObsVec lam (H k ω) j), div_eq_inv_mul]
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr hω)

/-- Strong law of large numbers for `fcfsTruncEstimator`: almost surely,
$\hat{\boldsymbol{\theta}}_n \to \boldsymbol{\theta}_\lambda$. -/
theorem tendsto_ae_fcfsTruncEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH) {lamMin lamMax K ε lam : ℝ}
    (hlamMin : 0 < lamMin) (hl : lamMin ≤ lam) (hu : lam ≤ lamMax)
    (hε1 : ε ≤ lamMax⁻¹ - ∫ h, h ∂μH) (hε2 : ε ≤ K - ∫ h, h ^ 2 ∂μH)
    (hε3 : ε ≤ ProbabilityTheory.serviceLaplace μH lamMax)
    {H : ℕ → Ω → ℝ} (hH_law : ∀ k, HasLaw (H k) μH P) (hH_indep : iIndepFun H P) :
    ∀ᵐ ω ∂P, Tendsto (fun (n : ℕ) ↦
        fcfsTruncEstimator lamMin lamMax K ε lam (fun i : Fin n ↦ H i.1 ω))
      atTop (𝓝 (fcfsTrueParam μH lam)) := by
  let clamp : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun θ ↦ WithLp.toLp 2 ![
    ProbabilityTheory.projIcc 0 (lamMax⁻¹ - ε) (θ 0),
    ProbabilityTheory.projIcc 0 (K - ε) (θ 1),
    ProbabilityTheory.projIcc ε 1 (θ 2),
    ProbabilityTheory.projIcc (-fcfsParamBound lamMin) 0 (θ 3)]
  have hclamp_cont : Continuous clamp := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
    fin_cases j
    · exact (ProbabilityTheory.lipschitzWith_one_projIcc 0 (lamMax⁻¹ - ε)).continuous.comp
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)
    · exact (ProbabilityTheory.lipschitzWith_one_projIcc 0 (K - ε)).continuous.comp
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)
    · exact (ProbabilityTheory.lipschitzWith_one_projIcc ε 1).continuous.comp
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2)
    · exact (ProbabilityTheory.lipschitzWith_one_projIcc (-fcfsParamBound lamMin) 0).continuous.comp
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 3)
  have hclamp_eq : ∀ (n : ℕ) (v : Fin n → ℝ),
      fcfsTruncEstimator lamMin lamMax K ε lam v = clamp (fcfsRawEstimator lam v) := by
    intro n v; ext j; fin_cases j <;> simp [clamp]
  have hclamp_true : clamp (fcfsTrueParam μH lam) = fcfsTrueParam μH lam := by
    have hH2 : MemLp id 2 μH := hH4.mono_exponent (by norm_num)
    obtain ⟨h0, h1, h2, h3⟩ := mem_fcfsParamSpace_iff.mp
      (fcfsTrueParam_mem_fcfsParamSpace hsupp hH2 hlamMin (mem_allowableInterval_iff.mpr ⟨hl, hu⟩)
        hε1 hε2 hε3)
    ext j
    fin_cases j
    · exact ProbabilityTheory.projIcc_eq_self h0
    · exact ProbabilityTheory.projIcc_eq_self h1
    · exact ProbabilityTheory.projIcc_eq_self h2
    · exact ProbabilityTheory.projIcc_eq_self h3
  filter_upwards [tendsto_ae_fcfsRawEstimator hsupp hH4 (hlamMin.trans_le hl).le hH_law hH_indep]
    with ω hω
  have hcomp := (hclamp_cont.continuousAt.tendsto.comp hω).congr fun n ↦
    (hclamp_eq n (fun i : Fin n ↦ H i.1 ω)).symm
  rwa [hclamp_true] at hcomp

/-- Strong consistency of the sample covariance matrix: almost surely,
$\hat{\Sigma}_n(\lambda) \to \Sigma(\lambda)$. -/
theorem tendsto_ae_fcfsSampleCovMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH) {lam : ℝ} (hlam : 0 ≤ lam)
    {H : ℕ → Ω → ℝ} (hH_law : ∀ k, HasLaw (H k) μH P) (hH_indep : iIndepFun H P) :
    ∀ᵐ ω ∂P, Tendsto (fun (n : ℕ) ↦ fcfsSampleCovMatrix lam (fun i : Fin n ↦ H i.1 ω))
      atTop (𝓝 (fcfsCovMatrix μH lam)) := by
  have hObs : Measurable (fcfsObsVec lam) :=
    (continuous_fcfsObsVec.comp (continuous_const.prodMk continuous_id)).measurable
  have hH2 : MemLp id 2 μH := hH4.mono_exponent (by norm_num)
  have hentry : ∀ a b : Fin 4, ∀ᵐ ω ∂P, Tendsto
      (fun (n : ℕ) ↦ fcfsSampleCovMatrix lam (fun i : Fin n ↦ H i.1 ω) a b)
      atTop (𝓝 (fcfsCovMatrix μH lam a b)) := fun a b ↦ by
    have hm_c (c : Fin 4) : Measurable (fun h ↦ fcfsObsVec lam h c) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) c).measurable.comp hObs
    have hm_ab : Measurable (fun h ↦ fcfsObsVec lam h a * fcfsObsVec lam h b) :=
      (hm_c a).mul (hm_c b)
    have hMem_a := memLp_fcfsObsVec_coord hsupp hH4 hlam a
    have hMem_b := memLp_fcfsObsVec_coord hsupp hH4 hlam b
    have hint_ab : Integrable (fun ω ↦ fcfsObsVec lam (H 0 ω) a * fcfsObsVec lam (H 0 ω) b) P :=
      (hH_law 0).integrable_comp (hMem_a.integrable_mul hMem_b)
    have hind_ab : Pairwise (Function.onFun (· ⟂ᵢ[P] ·)
        (fun k ω ↦ fcfsObsVec lam (H k ω) a * fcfsObsVec lam (H k ω) b)) :=
      fun _ _ hij ↦ (hH_indep.indepFun hij).comp hm_ab hm_ab
    have hident_ab : ∀ k, IdentDistrib
        (fun ω ↦ fcfsObsVec lam (H k ω) a * fcfsObsVec lam (H k ω) b)
        (fun ω ↦ fcfsObsVec lam (H 0 ω) a * fcfsObsVec lam (H 0 ω) b) P P := fun k ↦
      ((hH_law k).identDistrib (hH_law 0)).comp hm_ab
    have hslln_ab := ProbabilityTheory.strong_law_ae_real
      (fun k ω ↦ fcfsObsVec lam (H k ω) a * fcfsObsVec lam (H k ω) b) hint_ab hind_ab hident_ab
    have hslln_c (c : Fin 4) : ∀ᵐ ω ∂P, Tendsto
        (fun n ↦ (∑ k ∈ Finset.range n, fcfsObsVec lam (H k ω) c) / (n : ℝ))
        atTop (𝓝 (fcfsTrueParam μH lam c)) := by
      have hint_c := (hH_law 0).integrable_comp
        ((memLp_fcfsObsVec_coord hsupp hH4 hlam c).integrable one_le_two)
      have hind_c : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) (fun k ω ↦ fcfsObsVec lam (H k ω) c)) :=
        fun _ _ hij ↦ (hH_indep.indepFun hij).comp (hm_c c) (hm_c c)
      have hident_c : ∀ k, IdentDistrib (fun ω ↦ fcfsObsVec lam (H k ω) c)
          (fun ω ↦ fcfsObsVec lam (H 0 ω) c) P P := fun k ↦
        ((hH_law k).identDistrib (hH_law 0)).comp (hm_c c)
      have hmc : ∫ ω, fcfsObsVec lam (H 0 ω) c ∂P = fcfsTrueParam μH lam c := by
        change ∫ ω, (fun h ↦ fcfsObsVec lam h c) (H 0 ω) ∂P = fcfsTrueParam μH lam c
        rw [← integral_map (hH_law 0).aemeasurable (hm_c c).aestronglyMeasurable,
          (hH_law 0).map_eq]
        exact integral_fcfsObsVec_coord hsupp hH2 hlam c
      simpa only [hmc] using ProbabilityTheory.strong_law_ae_real
        (fun k ω ↦ fcfsObsVec lam (H k ω) c) hint_c hind_c hident_c
    have hmean_ab : ∫ ω, fcfsObsVec lam (H 0 ω) a * fcfsObsVec lam (H 0 ω) b ∂P =
        ∫ h, fcfsObsVec lam h a * fcfsObsVec lam h b ∂μH := by
      change ∫ ω, (fun h ↦ fcfsObsVec lam h a * fcfsObsVec lam h b) (H 0 ω) ∂P = _
      rw [← integral_map (hH_law 0).aemeasurable hm_ab.aestronglyMeasurable, (hH_law 0).map_eq]
    have hcov_eq : fcfsCovMatrix μH lam a b =
        (∫ h, fcfsObsVec lam h a * fcfsObsVec lam h b ∂μH) -
          fcfsTrueParam μH lam a * fcfsTrueParam μH lam b := by
      rw [fcfsCovMatrix_apply hsupp hH4 hlam a b, ProbabilityTheory.covariance_eq_sub hMem_a hMem_b,
        integral_fcfsObsVec_coord hsupp hH2 hlam a, integral_fcfsObsVec_coord hsupp hH2 hlam b]
      rfl
    filter_upwards [hslln_ab, hslln_c a, hslln_c b] with ω hab ha hb
    rw [hmean_ab] at hab
    rw [hcov_eq]
    refine (hab.sub (ha.mul hb)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [fcfsSampleCovMatrix_apply, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul,
      Fintype.card_fin]
    have hca : fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω) a =
        (∑ k ∈ Finset.range n, fcfsObsVec lam (H k ω) a) / (n : ℝ) := by
      rw [fcfsRawEstimator_coord, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul,
        Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun k ↦ fcfsObsVec lam (H k ω) a),
        div_eq_inv_mul]
    have hcb : fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω) b =
        (∑ k ∈ Finset.range n, fcfsObsVec lam (H k ω) b) / (n : ℝ) := by
      rw [fcfsRawEstimator_coord, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul,
        Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun k ↦ fcfsObsVec lam (H k ω) b),
        div_eq_inv_mul]
    rw [hca, hcb]
    have hsum_a : ∑ i : Fin n, fcfsObsVec lam (H i.1 ω) a =
        ∑ k ∈ Finset.range n, fcfsObsVec lam (H k ω) a :=
      Fin.sum_univ_eq_sum_range (fun k ↦ fcfsObsVec lam (H k ω) a) n
    have hsum_b : ∑ i : Fin n, fcfsObsVec lam (H i.1 ω) b =
        ∑ k ∈ Finset.range n, fcfsObsVec lam (H k ω) b :=
      Fin.sum_univ_eq_sum_range (fun k ↦ fcfsObsVec lam (H k ω) b) n
    have hsum_ab : ∑ i : Fin n, fcfsObsVec lam (H i.1 ω) a * fcfsObsVec lam (H i.1 ω) b =
        ∑ k ∈ Finset.range n, fcfsObsVec lam (H k ω) a * fcfsObsVec lam (H k ω) b :=
      Fin.sum_univ_eq_sum_range (fun k ↦ fcfsObsVec lam (H k ω) a * fcfsObsVec lam (H k ω) b) n
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_a, hsum_b, hsum_ab]
    field_simp [hn_pos.ne']
    ring
  have hcont : Continuous
      (fun f : Fin 4 → Fin 4 → ℝ ↦ (Matrix.of f : Matrix (Fin 4) (Fin 4) ℝ)) := by
    fun_prop
  filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr (hentry a)] with ω hω
  exact hcont.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr (hω a))

/-- Entrywise convergence in probability of `fcfsSampleCovMatrix` to `fcfsCovMatrix`. -/
theorem tendstoInMeasure_fcfsSampleCovMatrix_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH) {lam : ℝ} (hlam : 0 ≤ lam)
    {H : ℕ → Ω → ℝ} (hH_law : ∀ k, HasLaw (H k) μH P) (hH_indep : iIndepFun H P)
    (a b : Fin 4) :
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ fcfsSampleCovMatrix lam (fun i : Fin n ↦ H i.1 ω) a b)
      atTop (fun _ ↦ fcfsCovMatrix μH lam a b) := by
  have hae : ∀ᵐ ω ∂P, Tendsto
      (fun (n : ℕ) ↦ fcfsSampleCovMatrix lam (fun i : Fin n ↦ H i.1 ω) a b)
      atTop (𝓝 (fcfsCovMatrix μH lam a b)) := by
    have hcont : Continuous (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M a b) := by fun_prop
    filter_upwards [tendsto_ae_fcfsSampleCovMatrix hsupp hH4 hlam hH_law hH_indep] with ω hω
    exact hcont.continuousAt.tendsto.comp hω
  exact MeasureTheory.tendstoInMeasure_of_tendsto_ae
    (fun n ↦ (aemeasurable_fcfsSampleCovMatrix_entry
      (fun k ↦ (hH_law k).aemeasurable) n a b).aestronglyMeasurable) hae

/-- Weak consistency of `fcfsSampleCovMatrix`: for every `δ > 0` and `(a, b)`,
$\mathbb{P}(|\hat{\Sigma}_{n, ab}(\lambda) - \Sigma_{ab}(\lambda)| \ge \delta) \to 0$. -/
theorem tendsto_measureReal_fcfsSampleCovMatrix_entry {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH) {lam : ℝ} (hlam : 0 ≤ lam)
    {H : ℕ → Ω → ℝ} (hH_law : ∀ k, HasLaw (H k) μH P) (hH_indep : iIndepFun H P)
    (a b : Fin 4) :
    ∀ δ > 0, Tendsto (fun (n : ℕ) ↦ P.real {ω |
        δ ≤ |fcfsSampleCovMatrix lam (fun i : Fin n ↦ H i.1 ω) a b - fcfsCovMatrix μH lam a b|})
      atTop (𝓝 0) := by
  intro δ hδ
  have hm := tendstoInMeasure_fcfsSampleCovMatrix_entry hsupp hH4 hlam hH_law hH_indep a b
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    ((MeasureTheory.tendstoInMeasure_iff_dist.mp hm) δ hδ)
  dsimp only [Function.comp_def] at hreal
  simpa only [ENNReal.toReal_zero, Real.dist_eq, ← Measure.real_def] using hreal

end Papers.arxiv_2610_13142
