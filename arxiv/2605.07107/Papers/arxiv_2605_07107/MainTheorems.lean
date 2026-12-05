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

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2605_07107.Concentration
public import Papers.arxiv_2605_07107.Defs
public import Papers.arxiv_2605_07107.EntropicCLT
public import Papers.arxiv_2605_07107.KLBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# End-to-End Entropic CLT Theorems, Identifiability, and Source Counterexamples

Provides the top-level theorems for Barnes and Dytso (`arXiv:2605.07107v4`), proved under
standard Lean axioms:

1. `expectedLogLikelihood_lt_self_of_not_ae_eq` and
   `continuousOn_expectedLogLikelihood_of_hasSubGaussianLogLikLipschitz`: strict KL identifiability
   on general measurable spaces $(X, \mu)$ and Lipschitz continuity of $L(\theta)$ on $K$.
2. `tendsto_klDiv_smoothedLaw_zero_of_tendstoInDistribution` and
   `tendsto_klDiv_smoothedEstimator_of_isMLEOn`: measure-level and end-to-end Theorem 2 without
   assuming a Lebesgue density for $Z_n$.
3. `tendsto_klDiv_normalizedMLEError_of_isMLEOn`: end-to-end Corollary 1 from `IsMLEOn` and
Assumptions 1–3.
4. `counterexample_barron_prop2_nonunit_variance` and `counterexample_sup_density_le_deriv_bound`:
   counterexamples to Proposition 2 ($\sigma_n^2 \neq 1$) and `\eqref{eq:property2}` ($0 < R < 1$).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_07107

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. General-Base-Measure Strict Identifiability and Automatic Continuity -/

/-- Strict KL identifiability on an arbitrary measurable space `(X, μ)`: if `f θ₀` and `f θ`
are positive probability densities with respect to `μ`, `P₀ = μ.withDensity (ofReal ∘ f θ₀)`,
`log (f θ₀)` and `log (f θ)` are `P₀`-integrable, and `¬ (f θ =ᵐ[μ] f θ₀)`, then
`expectedLogLikelihood P₀ f θ < expectedLogLikelihood P₀ f θ₀`. -/
theorem expectedLogLikelihood_lt_self_of_not_ae_eq
    (X : Type*) [MeasurableSpace X] (μ : Measure X)
    {f : ℝ → X → ℝ} {θ₀ θ : ℝ} {P₀ : Measure X}
    (hP₀ : P₀ = μ.withDensity (fun x ↦ ENNReal.ofReal (f θ₀ x)))
    (hf₀_pos : ∀ x, 0 < f θ₀ x) (hf₀_int : Integrable (f θ₀) μ) (hf₀_mass : ∫ x, f θ₀ x ∂μ = 1)
    (hf_pos : ∀ x, 0 < f θ x) (hf_int : Integrable (f θ) μ) (hf_mass : ∫ x, f θ x ∂μ = 1)
    (h_ne : ¬ (f θ =ᵐ[μ] f θ₀))
    (h_int₀ : Integrable (fun x ↦ Real.log (f θ₀ x)) P₀)
    (h_int : Integrable (fun x ↦ Real.log (f θ x)) P₀) :
    expectedLogLikelihood P₀ f θ < expectedLogLikelihood P₀ f θ₀ := by
  have hm : AEMeasurable (fun x ↦ ENNReal.ofReal (f θ₀ x)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf₀_int.aemeasurable
  have h_sub_P₀ : Integrable (fun x ↦ Real.log (f θ x) - Real.log (f θ₀ x)) P₀ := h_int.sub h_int₀
  rw [hP₀, integrable_withDensity_iff_integrable_smul₀' hm
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h_sub_P₀
  have h_int_μ : Integrable (fun x ↦ f θ₀ x * (Real.log (f θ x) - Real.log (f θ₀ x))) μ :=
    h_sub_P₀.congr (ae_of_all _ fun x ↦ by
      dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hf₀_pos x).le])
  let diff : X → ℝ :=
    fun x ↦ (f θ x - f θ₀ x) - f θ₀ x * (Real.log (f θ x) - Real.log (f θ₀ x))
  have h_diff_nn : ∀ x, 0 ≤ diff x := fun x ↦ by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hf_pos x) (hf₀_pos x))
    rw [Real.log_div (hf_pos x).ne' (hf₀_pos x).ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (hf₀_pos x).le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ (hf₀_pos x).ne', mul_one] at hmul
    dsimp only [diff]; linarith
  have h_diff_eq :
      ∫ x, diff x ∂μ = expectedLogLikelihood P₀ f θ₀ - expectedLogLikelihood P₀ f θ := by
    have hL : expectedLogLikelihood P₀ f θ - expectedLogLikelihood P₀ f θ₀ =
        ∫ x, f θ₀ x * (Real.log (f θ x) - Real.log (f θ₀ x)) ∂μ := by
      rw [expectedLogLikelihood_def, expectedLogLikelihood_def, ← integral_sub h_int h_int₀, hP₀,
        integral_withDensity_eq_integral_toReal_smul₀ hm
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hf₀_pos x).le])
    rw [show ∫ x, diff x ∂μ = (∫ x, f θ x - f θ₀ x ∂μ) -
        ∫ x, f θ₀ x * (Real.log (f θ x) - Real.log (f θ₀ x)) ∂μ from
      integral_sub (hf_int.sub hf₀_int) h_int_μ,
      integral_sub hf_int hf₀_int, hf_mass, hf₀_mass, sub_self, zero_sub]
    linarith [hL]
  have h_int_pos : 0 < ∫ x, diff x ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg h_diff_nn) fun hzero ↦ ?_
    refine h_ne (((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ h_diff_nn)
      ((hf_int.sub hf₀_int).sub h_int_μ)).mp hzero.symm).mono fun x hx ↦ ?_)
    by_contra hne_x
    have hy_pos : 0 < f θ x / f θ₀ x := div_pos (hf_pos x) (hf₀_pos x)
    have hlog_ne : Real.log (f θ x / f θ₀ x) ≠ 0 := fun h0 ↦
      hne_x ((div_eq_one_iff_eq (hf₀_pos x).ne').mp (by rw [← Real.exp_log hy_pos, h0,
        Real.exp_zero]))
    have hlt := Real.add_one_lt_exp hlog_ne
    rw [Real.exp_log hy_pos, Real.log_div (hf_pos x).ne' (hf₀_pos x).ne'] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt (hf₀_pos x)
    rw [mul_add, mul_one, mul_div_cancel₀ _ (hf₀_pos x).ne'] at hmul
    have hx0 : diff x = 0 := hx
    dsimp only [diff] at hx0; linarith
  linarith

/-- Continuity of `expectedLogLikelihood P₀ f` on `K` derived automatically from
`HasSubGaussianLogLikLipschitz`, integrability of `log (f θ₀)`, and `AEMeasurable`
log-densities on `K`. -/
theorem continuousOn_expectedLogLikelihood_of_hasSubGaussianLogLikLipschitz
    {X : Type*} [MeasurableSpace X] {P₀ : Measure X} {K : Set ℝ}
    {f : ℝ → X → ℝ} {H : X → ℝ} {σ_H θ₀ : ℝ}
    (h_subg : HasSubGaussianLogLikLipschitz P₀ K f H σ_H) (hθ₀ : θ₀ ∈ K)
    (h_int₀ : Integrable (fun x ↦ Real.log (f θ₀ x)) P₀)
    (h_meas : ∀ θ ∈ K, AEMeasurable (fun x ↦ Real.log (f θ x)) P₀) :
    ContinuousOn (expectedLogLikelihood P₀ f) K := by
  obtain ⟨hH_nn, h_lip, _, hH_subg⟩ := h_subg
  have hH_int : Integrable H P₀ := hH_subg.integrable
  have h_int : ∀ θ ∈ K, Integrable (fun x ↦ Real.log (f θ x)) P₀ := fun θ hθ ↦
    (((hH_int.mul_const |θ - θ₀|).mono' ((h_meas θ hθ).sub (h_meas θ₀ hθ₀)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact h_lip θ hθ θ₀ hθ₀ x)).add
      h_int₀).congr (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
  let L : ℝ≥0 := ⟨∫ x, H x ∂P₀, integral_nonneg hH_nn⟩
  refine LipschitzOnWith.continuousOn (K := L) fun θ hθ θ' hθ' ↦ ?_
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg L)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.dist_eq, Real.dist_eq, expectedLogLikelihood_def, expectedLogLikelihood_def,
    ← integral_sub (h_int θ hθ) (h_int θ' hθ')]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (((h_int θ hθ).sub (h_int θ' hθ')).norm) (hH_int.mul_const |θ - θ'|)
    fun x ↦ h_lip θ hθ θ' hθ' x).trans_eq (integral_mul_const _ _))

/-! ### 2. Measure-Level and End-to-End Theorem 2 -/

private lemma klDiv_withDensity_eq_ofReal_densityKLDiv {q : ℝ → ℝ}
    (hq : IsProbabilityDensity q) (h_ent : Integrable (fun z ↦ q z * Real.log (q z)) volume)
    (h_sq : Integrable (fun z ↦ z ^ 2 * q z) volume) :
    InformationTheory.klDiv
      (volume.withDensity (fun z ↦ ENNReal.ofReal (q z))) (gaussianReal 0 1) =
      ENNReal.ofReal (densityKLDiv q stdNormalPDF) := by
  have hq_iff := (isProbabilityDensity_iff q).mp hq
  set P := volume.withDensity (fun z ↦ ENNReal.ofReal (q z))
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_withDensity_of_isProbabilityDensity hq
  have h2 : MemLp id 2 P := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    exact (integrable_real_withDensity_iff_of_isProbabilityDensity hq (fun z : ℝ ↦ z ^ 2)).mpr h_sq
  let f_nn : ℝ → ℝ≥0 := fun z ↦ (q z).toNNReal
  have hent_eq :
      InformationTheory.diffEntropy P = ((-(∫ z, q z * Real.log (q z)) : ℝ) : EReal) := by
    rw [InformationTheory.diffEntropy_def, InformationTheory.relDiffEntropy_def,
      show P = volume.withDensity (fun z ↦ (f_nn z : ℝ≥0∞)) from
        withDensity_congr_ae (ae_of_all _ fun z ↦ by dsimp only [f_nn, ENNReal.ofReal]),
      TauCeti.boltzmannEntropy_withDensity hq_iff.2.1.aemeasurable.real_toNNReal,
      show (fun z : ℝ ↦ (f_nn z : ℝ) * Real.log (f_nn z)) = fun z : ℝ ↦ q z * Real.log (q z) from
        funext fun z ↦ by simp [f_nn, hq_iff.1 z],
      TauCeti.potentialEnergy_of_integrable h_ent, EReal.coe_neg]
  have hbridge := InformationTheory.klDiv_gaussianReal_eq_neg_diffEntropy_add h2 0
    (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  simp only [NNReal.coe_one, mul_one, sub_zero] at hbridge
  rw [hent_eq, ← EReal.coe_neg, neg_neg, ← EReal.coe_add] at hbridge
  have hne : InformationTheory.klDiv P (gaussianReal 0 1) ≠ ∞ := fun hinf ↦ by
    rw [hinf, EReal.coe_ennreal_top] at hbridge; exact EReal.coe_ne_top _ hbridge.symm
  rw [← ENNReal.ofReal_toReal hne, toReal_klDiv_withDensity_eq_densityKLDiv hq h_ent h_sq]

private lemma aemeasurable_normalizedMLEError {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {θ_hat : ∀ n, Ω n → ℝ}
    (hθ_hat_meas : ∀ n, 1 ≤ n → AEMeasurable (θ_hat n) (P n)) (I₀ θ₀ : ℝ) (n : ℕ) :
    AEMeasurable (normalizedMLEError I₀ θ₀ n (θ_hat n)) (P n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show normalizedMLEError I₀ θ₀ 0 (θ_hat 0) = fun _ ↦ 0 by ext ω; simp]
    exact aemeasurable_const
  · exact ((hθ_hat_meas n hn).sub_const θ₀).const_mul (Real.sqrt (I₀ * (n : ℝ)))

private lemma integrable_pow_of_hasSubGaussianMoments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} {C : ℝ}
    (hX : HasSubGaussianMoments X P C) (hX_meas : AEMeasurable X P) (k : ℕ) :
    Integrable (fun ω ↦ (X ω) ^ k) P := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have h_abs := (hX.memLp_ofReal (Nat.one_le_cast.mpr hk)).integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr (Nat.cast_pos.mpr hk)).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (Nat.cast_nonneg k)] at h_abs
    exact h_abs.mono' (hX_meas.pow_const k).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs, Real.rpow_natCast])

private lemma integrable_pow_four_conv_gaussianReal {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ε B₄ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hμ4_int : Integrable (fun z : ℝ ↦ z ^ 4) μ) (hμ4_le : ∫ z, z ^ 4 ∂μ ≤ B₄) :
    let ν := μ.map (fun z ↦ Real.sqrt (1 - ε) * z)
    Integrable (fun z : ℝ ↦ z ^ 4) (ν ∗ gaussianReal 0 ε.toNNReal) ∧
      ∫ z, z ^ 4 ∂(ν ∗ gaussianReal 0 ε.toNNReal) ≤ 8 * B₄ + 24 := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
  set a := Real.sqrt (1 - ε); set ν := μ.map (fun z ↦ a * z); set G := gaussianReal 0 ε.toNNReal
  have _ : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hν4 : Integrable (fun x : ℝ ↦ x ^ 4) ν := by
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    exact (hμ4_int.const_mul (a ^ 4)).congr (ae_of_all _ fun z ↦ by dsimp [Function.comp]; ring)
  have hν4_le : ∫ x, x ^ 4 ∂ν ≤ B₄ := by
    rw [integral_map (by fun_prop) (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 4) ν),
      show (fun z : ℝ ↦ (a * z) ^ 4) = fun z : ℝ ↦ (1 - ε) ^ 2 * z ^ 4 from funext fun z ↦ by
        rw [mul_pow, show a ^ 4 = (a ^ 2) ^ 2 by ring, Real.sq_sqrt h1ε.le], integral_const_mul]
    exact (mul_le_of_le_one_left (integral_nonneg fun _ ↦ by positivity)
      (by nlinarith)).trans hμ4_le
  have hG4 : Integrable (fun y : ℝ ↦ y ^ 4) G := by
    have hLp := memLp_id_gaussianReal' (μ := 0) (v := ε.toNNReal) (4 : ℝ≥0∞) (by norm_num)
    exact ((hLp.norm_rpow (by norm_num) (by norm_num)).integrable le_rfl).mono' (by fun_prop)
      (ae_of_all _ fun y ↦ by
        simp only [id_eq, Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_ofNat]
        exact (abs_pow y 4).le)
  have hG4_le : ∫ y, y ^ 4 ∂G ≤ 3 := by
    have hmom := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 ε.toNNReal
    simp only [sub_zero, Real.coe_toNNReal _ hε₀.le] at hmom; rw [hmom]; nlinarith
  have h1c : Integrable (fun _ : ℝ ↦ (1 : ℝ)) G := integrable_const 1
  have h1c' : Integrable (fun _ : ℝ ↦ (1 : ℝ)) ν := integrable_const 1
  have hdom : Integrable (fun p : ℝ × ℝ ↦ 8 * (p.1 ^ 4 * 1) + 8 * ((1 : ℝ) * p.2 ^ 4))
      (ν.prod G) := ((hν4.mul_prod h1c).const_mul 8).add ((h1c'.mul_prod hG4).const_mul 8)
  have hpt (p : ℝ × ℝ) : (p.1 + p.2) ^ 4 ≤ 8 * (p.1 ^ 4 * 1) + 8 * ((1 : ℝ) * p.2 ^ 4) := by
    nlinarith [sq_nonneg ((p.1 + p.2) * (p.1 - p.2)), sq_nonneg ((p.1 - p.2) ^ 2)]
  have hint : Integrable (fun p : ℝ × ℝ ↦ (p.1 + p.2) ^ 4) (ν.prod G) :=
    hdom.mono' (by fun_prop)
      (ae_of_all _ fun p ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt p)
  refine ⟨by rw [Measure.conv, integrable_map_measure (by fun_prop) (by fun_prop)]; exact hint, ?_⟩
  rw [Measure.conv, integral_map (by fun_prop) (by fun_prop)]
  refine (integral_mono hint hdom hpt).trans ?_
  rw [integral_add ((hν4.mul_prod h1c).const_mul 8) ((h1c'.mul_prod hG4).const_mul 8),
    integral_const_mul, integral_const_mul,
    integral_prod_mul (f := fun x : ℝ ↦ x ^ 4) (g := fun _ ↦ (1 : ℝ)),
    integral_prod_mul (f := fun _ ↦ (1 : ℝ)) (g := fun y : ℝ ↦ y ^ 4)]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul]; linarith

/-- **Measure-level Theorem 2 without a density assumption on $\mu_n$**:
for any sequence of probability measures `μ n` on `ℝ` with uniformly bounded fourth moments and
pointwise characteristic functions converging to `charFun (gaussianReal 0 1)`, the
Ornstein–Uhlenbeck smoothed laws
`((μ n).map (z ↦ √(1 - ε) * z)) ∗ gaussianReal 0 ε.toNNReal` satisfy
`densityKLDiv q_n stdNormalPDF → 0` and `InformationTheory.klDiv Q_n (gaussianReal 0 1) → 0`. -/
theorem tendsto_klDiv_smoothedLaw_zero_of_tendstoInDistribution
    {μ : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (μ n)] {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (h_mom4 : ∃ B₄ ≥ 0, ∀ᶠ n in atTop,
      Integrable (fun z : ℝ ↦ z ^ 4) (μ n) ∧ ∫ z, z ^ 4 ∂(μ n) ≤ B₄)
    (hcf : ∀ t : ℝ,
      Tendsto (fun n ↦ charFun (μ n) t) atTop (𝓝 (charFun (gaussianReal 0 1) t))) :
    Tendsto
        (fun n ↦ densityKLDiv
          (ProbabilityTheory.gaussianSmoothedPDF
            ((μ n).map (fun z ↦ Real.sqrt (1 - ε) * z)) ε)
          stdNormalPDF)
        atTop (𝓝 0) ∧
      Tendsto
        (fun n ↦ InformationTheory.klDiv
          (((μ n).map (fun z ↦ Real.sqrt (1 - ε) * z)) ∗ gaussianReal 0 ε.toNNReal)
          (gaussianReal 0 1))
        atTop (𝓝 0) := by
  have hε₀ : 0 < ε := hε.1; have hε₁ : ε < 1 := hε.2; have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
  set a := Real.sqrt (1 - ε)
  let ν : ℕ → Measure ℝ := fun n ↦ (μ n).map (fun z ↦ a * z)
  have hν_prob (n : ℕ) : IsProbabilityMeasure (ν n) :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let q : ℕ → ℝ → ℝ := fun n ↦ ProbabilityTheory.gaussianSmoothedPDF (ν n) ε
  have hq_prob (n : ℕ) : IsProbabilityDensity (q n) :=
    ⟨fun z ↦ (ProbabilityTheory.gaussianSmoothedPDF_pos (ν n) hε₀ z).le,
      ProbabilityTheory.integrable_gaussianSmoothedPDF (ν n) hε₀,
      ProbabilityTheory.integral_gaussianSmoothedPDF_eq_one (ν n) hε₀⟩
  have hQ_eq (n : ℕ) :
      (ν n) ∗ gaussianReal 0 ε.toNNReal =
        volume.withDensity (fun z ↦ ENNReal.ofReal (q n z)) :=
    InformationTheory.conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF (P := ν n) hε₀
  obtain ⟨B₄, hB₄, hμ4⟩ := h_mom4
  have hq_mom4 : ∀ᶠ n in atTop,
      Integrable (fun z ↦ z ^ 4 * q n z) volume ∧ ∫ z, z ^ 4 * q n z ≤ 8 * B₄ + 24 := by
    filter_upwards [hμ4] with n ⟨hn4_int, hn4_le⟩
    obtain ⟨hconv_int, hconv_le⟩ := integrable_pow_four_conv_gaussianReal hε₀ hε₁ hn4_int hn4_le
    rw [hQ_eq n, integrable_real_withDensity_iff_of_isProbabilityDensity (hq_prob n)] at hconv_int
    rw [hQ_eq n, integral_real_withDensity_of_isProbabilityDensity (hq_prob n)] at hconv_le
    exact ⟨hconv_int, hconv_le⟩
  have hq_cf_eq (n : ℕ) (ω : ℝ) :
      densityCharFun (q n) ω =
        charFun (μ n) (a * (-2 * Real.pi * ω)) *
          densityCharFun stdNormalPDF (Real.sqrt ε * ω) := by
    rw [densityCharFun_eq_charFun_withDensity (hq_prob n) ω, ← hQ_eq n, charFun_conv]
    congr 1
    · dsimp only [ν]
      simpa only [id_eq, Measure.map_id] using
        charFun_map_mul_comp (μ := μ n) aemeasurable_id a (-2 * Real.pi * ω)
    · rw [charFun_gaussianReal, densityCharFun_stdNormalPDF_eq_ofReal, Complex.ofReal_exp]
      congr 1; simp only [Complex.ofReal_zero, Real.coe_toNNReal _ hε₀.le, mul_pow,
        Real.sq_sqrt hε₀.le]; push_cast; ring
  have hq_cf_lim (ω : ℝ) :
      Tendsto (fun n ↦ densityCharFun (q n) ω) atTop (𝓝 (densityCharFun stdNormalPDF ω)) := by
    have hlim_eq : charFun (gaussianReal 0 1) (a * (-2 * Real.pi * ω)) *
        densityCharFun stdNormalPDF (Real.sqrt ε * ω) = densityCharFun stdNormalPDF ω := by
      rw [charFun_gaussianReal, densityCharFun_stdNormalPDF, densityCharFun_stdNormalPDF,
        ← Complex.exp_add]
      congr 1; simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one]
      have hre : -(1 * (Real.sqrt (1 - ε) * (-2 * Real.pi * ω)) ^ 2 / 2) +
          -(2 * Real.pi ^ 2 * (Real.sqrt ε * ω) ^ 2) = -(2 * Real.pi ^ 2 * ω ^ 2) := by
        simp_rw [mul_pow]; rw [Real.sq_sqrt h1ε.le, Real.sq_sqrt hε₀.le]; ring
      dsimp only [a]; exact_mod_cast hre
    rw [← hlim_eq]
    simpa only [hq_cf_eq _ ω] using
      (hcf (a * (-2 * Real.pi * ω))).mul_const (densityCharFun stdNormalPDF (Real.sqrt ε * ω))
  have hq_high (M : ℝ) (n : ℕ) :
      ∫ ω in Set.Ici M, ‖densityCharFun (q n) ω - densityCharFun stdNormalPDF ω‖ ^ 2 ≤
        4 * ∫ ω in Set.Ici M, Real.exp (-4 * Real.pi ^ 2 * ε * ω ^ 2) := by
    let g : ℝ → ℝ := fun ω ↦ Real.exp (-2 * Real.pi ^ 2 * ε * ω ^ 2)
    have hg_sq : (fun ω ↦ g ω ^ 2) = fun ω ↦ Real.exp (-4 * Real.pi ^ 2 * ε * ω ^ 2) := by
      ext ω; dsimp only [g]; rw [sq, ← Real.exp_add]; congr 1; ring
    have hg_int : Integrable (fun ω ↦ g ω ^ 2) volume := by
      rw [hg_sq]
      exact (integrable_exp_neg_mul_sq (by positivity : 0 < 4 * Real.pi ^ 2 * ε)).congr
        (ae_of_all _ fun ω ↦ by dsimp only; ring_nf)
    rw [← hg_sq]
    refine setIntegral_Ici_norm_sub_sq_le_four_mul
      ((hq_prob n).2.1.ofReal.continuous_fourier.aestronglyMeasurable)
      (isProbabilityDensity_stdNormalPDF.2.1.ofReal.continuous_fourier.aestronglyMeasurable)
      (fun ω _ ↦ ?_) (fun ω _ ↦ ?_) hg_int.integrableOn
    · rw [hq_cf_eq n ω, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (norm_charFun_le_one _)).trans_eq ?_
      rw [norm_densityCharFun_stdNormalPDF, mul_pow, Real.sq_sqrt hε₀.le]; dsimp only [g]; ring_nf
    · rw [norm_densityCharFun_stdNormalPDF]; dsimp only [g]
      exact Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ 2 * Real.pi ^ 2 * ω ^ 2 by positivity])
  have hd_tendsto : Tendsto (fun n ↦ densityKLDiv (q n) stdNormalPDF) atTop (𝓝 0) :=
    tendsto_densityKLDiv_stdNormalPDF_zero_of_fourier_and_tails (Eventually.of_forall hq_prob)
      ⟨(Real.sqrt (2 * Real.pi * ε))⁻¹, by positivity,
        Eventually.of_forall fun n z ↦ ProbabilityTheory.gaussianSmoothedPDF_le (ν n) hε₀ z⟩
      ⟨8 * B₄ + 24, by positivity, hq_mom4⟩
      (fun M _ ↦ tendsto_setIntegral_Icc_norm_densityCharFun_sub_sq_zero hq_prob
        fun ω _ ↦ hq_cf_lim ω)
      ⟨fun M ↦ 4 * ∫ ω in Set.Ici M, Real.exp (-4 * Real.pi ^ 2 * ε * ω ^ 2),
        tendsto_four_mul_setIntegral_Ici_exp_zero hε₀, fun M _ ↦ Eventually.of_forall (hq_high M)⟩
  have hofReal_lim : Tendsto (fun n ↦ ENNReal.ofReal (densityKLDiv (q n) stdNormalPDF))
      atTop (𝓝 0) := by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hd_tendsto
  refine ⟨hd_tendsto, hofReal_lim.congr' ?_⟩
  filter_upwards [hq_mom4] with n ⟨hq4_int, _⟩
  have hq_sq := integrable_sq_mul_of_isProbabilityDensity_of_pow_four (hq_prob n) hq4_int
  have hq_ent := integrable_mul_log_of_isProbabilityDensity_of_le (hq_prob n)
    (fun z ↦ ProbabilityTheory.gaussianSmoothedPDF_le (ν n) hε₀ z) hq_sq
  rw [hQ_eq n, klDiv_withDensity_eq_ofReal_densityKLDiv (hq_prob n) hq_ent hq_sq]

/-- **End-to-End Theorem 2**: directly from `IsMLEOn` and Assumptions 1–2
(without assuming that $Z_n$ has a Lebesgue density), for $\varepsilon \in (0, 1)$ and independent
standard normal noise `Z_noise n`, the smoothed estimator
$\widetilde{Z}_n = \sqrt{1 - \varepsilon}\,Z_n + \sqrt{\varepsilon}\,Z$ satisfies
`klDiv ((P n).map (smoothedEstimator ε Z_n (Z_noise n))) (gaussianReal 0 1) → 0` and
`densityKLDiv (gaussianSmoothedPDF ((P n).map Z_n |>.map (z ↦ √(1 - ε) * z)) ε) stdNormalPDF → 0`.
-/
theorem tendsto_klDiv_smoothedEstimator_of_isMLEOn
    {X : Type*} [MeasurableSpace X] {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {K Θ : Set ℝ} {f : ℝ → X → ℝ} {H H_bar : X → ℝ} {σ_H K₁ K₂ θ₀ I₀ ε : ℝ}
    {samples : ∀ n, Ω n → Fin n → X} {θ_hat : ∀ n, Ω n → ℝ} {Z_noise : ∀ n, Ω n → ℝ}
    (hK_compact : IsCompact K) (hΘ_sub : Θ ⊆ K) (hΘ_open : IsOpen Θ) (hθ₀_Θ : θ₀ ∈ Θ)
    (hL_cont : ContinuousOn (expectedLogLikelihood P₀ f) K)
    (h_ident : ∀ θ ∈ K, θ ≠ θ₀ → expectedLogLikelihood P₀ f θ < expectedLogLikelihood P₀ f θ₀)
    (h_subg : HasSubGaussianLogLikLipschitz P₀ K f H σ_H)
    (h_sube : HasSubExponentialScoreDerivLipschitz P₀ K f θ₀ H_bar K₁ K₂)
    (h_log_meas : ∀ θ ∈ K, AEMeasurable (fun x ↦ Real.log (f θ x)) P₀)
    (h_log_diff : ∀ θ ∈ Θ, ∀ x, DifferentiableAt ℝ (fun u ↦ Real.log (f u x)) θ)
    (h_score_diff : ∀ θ ∈ Θ, ∀ x, DifferentiableAt ℝ (fun u ↦ scoreFun f u x) θ)
    (h_score_meas : AEMeasurable (scoreFun f θ₀) P₀) (h_score_mean : ∫ x, scoreFun f θ₀ x ∂P₀ = 0)
    (h_bartlett : ∫ x, (scoreDerivFun f θ₀ x + (scoreFun f θ₀ x) ^ 2) ∂P₀ = 0)
    (hI₀_eq : I₀ = modelFisherInfo P₀ f θ₀) (hI₀ : 0 < I₀)
    (h_mle : ∀ n, 1 ≤ n → IsMLEOn K f n (samples n) (θ_hat n))
    (hθ_hat_meas : ∀ n, 1 ≤ n → AEMeasurable (θ_hat n) (P n))
    (h_indep : ∀ n, 1 ≤ n → iIndepFun (fun (i : Fin n) ω ↦ samples n ω i) (P n))
    (h_law : ∀ n, 1 ≤ n → ∀ i : Fin n, HasLaw (fun ω ↦ samples n ω i) P₀ (P n))
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (h_indep_noise : ∀ n, 1 ≤ n →
      IndepFun (normalizedMLEError I₀ θ₀ n (θ_hat n)) (Z_noise n) (P n))
    (h_law_noise : ∀ n, 1 ≤ n → HasLaw (Z_noise n) (gaussianReal 0 1) (P n)) :
    Tendsto
        (fun n ↦ InformationTheory.klDiv
          ((P n).map (smoothedEstimator ε (normalizedMLEError I₀ θ₀ n (θ_hat n)) (Z_noise n)))
          (gaussianReal 0 1))
        atTop (𝓝 0) ∧
      Tendsto
        (fun n ↦ densityKLDiv
          (ProbabilityTheory.gaussianSmoothedPDF
            (((P n).map (normalizedMLEError I₀ θ₀ n (θ_hat n))).map
              (fun z ↦ Real.sqrt (1 - ε) * z)) ε)
          stdNormalPDF)
        atTop (𝓝 0) := by
  let Z_n : ∀ n, Ω n → ℝ := fun n ↦ normalizedMLEError I₀ θ₀ n (θ_hat n)
  have hZ_meas (n : ℕ) : AEMeasurable (Z_n n) (P n) :=
    aemeasurable_normalizedMLEError hθ_hat_meas I₀ θ₀ n
  let μ : ℕ → Measure ℝ := fun n ↦ (P n).map (Z_n n)
  have hμ_prob (n : ℕ) : IsProbabilityMeasure (μ n) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable (hZ_meas n) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  obtain ⟨h_unif, h_dist, _⟩ :=
    subGaussian_and_tendsto_moments_normalizedMLEError_of_isMLEOn hK_compact hΘ_sub hΘ_open hθ₀_Θ
      hL_cont h_ident h_subg h_sube h_log_meas h_log_diff h_score_diff h_score_meas h_score_mean
      h_bartlett hI₀_eq hI₀ h_mle hθ_hat_meas h_indep h_law (Z := id) ProbabilityTheory.HasLaw.id
  obtain ⟨C, _, hC⟩ := h_unif.integral_abs_pow_le
  obtain ⟨C', _, hC'_bd⟩ := (isUniformSubGaussianSeq_iff P Z_n).mp h_unif
  have h_mom4 : ∃ B₄ ≥ 0, ∀ᶠ n in atTop,
      Integrable (fun z : ℝ ↦ z ^ 4) (μ n) ∧ ∫ z, z ^ 4 ∂(μ n) ≤ B₄ := by
    refine ⟨(C * Real.sqrt 4) ^ 4, by positivity, (eventually_ge_atTop 1).mono fun n hn ↦ ⟨?_, ?_⟩⟩
    · dsimp only [μ]; rw [integrable_map_measure (by fun_prop) (hZ_meas n)]
      exact integrable_pow_of_hasSubGaussianMoments (hC'_bd n hn) (hZ_meas n) 4
    · dsimp only [μ]; rw [integral_map (hZ_meas n) (by fun_prop)]
      have h_eq : ∫ ω, (Z_n n ω) ^ 4 ∂(P n) = ∫ ω, |Z_n n ω| ^ 4 ∂(P n) :=
        integral_congr_ae (ae_of_all _ fun ω ↦ by
          dsimp only; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs])
      exact h_eq.trans_le (by simpa only [Nat.cast_ofNat] using hC n hn 4 (by norm_num))
  have hcf : ∀ t : ℝ, Tendsto (fun n ↦ charFun (μ n) t) atTop (𝓝 (charFun (gaussianReal 0 1) t)) :=
    fun t ↦ by simpa only [μ, Measure.map_id] using h_dist.tendsto_charFun t
  obtain ⟨hd_lim, hkl_lim⟩ := tendsto_klDiv_smoothedLaw_zero_of_tendstoInDistribution hε h_mom4 hcf
  refine ⟨hkl_lim.congr' ?_, hd_lim⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h_prod : (P n).map (fun ω ↦ (Real.sqrt (1 - ε) * Z_n n ω, Real.sqrt ε * Z_noise n ω)) =
      ((P n).map (fun ω ↦ Real.sqrt (1 - ε) * Z_n n ω)).prod
        ((P n).map (fun ω ↦ Real.sqrt ε * Z_noise n ω)) :=
    (indepFun_iff_map_prod_eq_prod_map_map ((hZ_meas n).const_mul _)
      ((h_law_noise n hn).aemeasurable.const_mul _)).mp
      ((h_indep_noise n hn).comp (by fun_prop) (by fun_prop))
  have h_sum : (P n).map (smoothedEstimator ε (Z_n n) (Z_noise n)) =
      ((P n).map (fun ω ↦ Real.sqrt (1 - ε) * Z_n n ω)) ∗
        ((P n).map (fun ω ↦ Real.sqrt ε * Z_noise n ω)) := by
    have hcomp : smoothedEstimator ε (Z_n n) (Z_noise n) = (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘
        fun ω ↦ (Real.sqrt (1 - ε) * Z_n n ω, Real.sqrt ε * Z_noise n ω) := by ext ω; rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable
      (((hZ_meas n).const_mul _).prodMk ((h_law_noise n hn).aemeasurable.const_mul _)),
      h_prod, Measure.conv]
  have h_map1 : (P n).map (fun ω ↦ Real.sqrt (1 - ε) * Z_n n ω) =
      (μ n).map (fun z ↦ Real.sqrt (1 - ε) * z) := by
    change (P n).map ((fun z ↦ Real.sqrt (1 - ε) * z) ∘ Z_n n) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hZ_meas n)]
  have h_map2 : (P n).map (fun ω ↦ Real.sqrt ε * Z_noise n ω) = gaussianReal 0 ε.toNNReal := by
    change (P n).map ((fun z ↦ Real.sqrt ε * z) ∘ Z_noise n) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (h_law_noise n hn).aemeasurable,
      (h_law_noise n hn).map_eq, gaussianReal_map_const_mul, mul_zero]
    congr 1; ext; simp [Real.sq_sqrt hε.1.le, Real.coe_toNNReal _ hε.1.le]
  rw [h_sum, h_map1, h_map2]

/-! ### 3. End-to-End Corollary 1 -/

/-- **End-to-End Corollary 1**: directly from `IsMLEOn`,
Assumptions 1–2, and Assumption 3 (`HasSmoothNormalizedDensity p` for densities `p n` of `Z_n`),
both `densityKLDiv (p n) stdNormalPDF → 0` and
`klDiv ((P n).map (normalizedMLEError I₀ θ₀ n (θ_hat n))) (gaussianReal 0 1) → 0`. -/
theorem tendsto_klDiv_normalizedMLEError_of_isMLEOn
    {X : Type*} [MeasurableSpace X] {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {K Θ : Set ℝ} {f : ℝ → X → ℝ} {H H_bar : X → ℝ} {σ_H K₁ K₂ θ₀ I₀ : ℝ}
    {samples : ∀ n, Ω n → Fin n → X} {θ_hat : ∀ n, Ω n → ℝ} {p : ℕ → ℝ → ℝ}
    (hK_compact : IsCompact K) (hΘ_sub : Θ ⊆ K) (hΘ_open : IsOpen Θ) (hθ₀_Θ : θ₀ ∈ Θ)
    (hL_cont : ContinuousOn (expectedLogLikelihood P₀ f) K)
    (h_ident : ∀ θ ∈ K, θ ≠ θ₀ → expectedLogLikelihood P₀ f θ < expectedLogLikelihood P₀ f θ₀)
    (h_subg : HasSubGaussianLogLikLipschitz P₀ K f H σ_H)
    (h_sube : HasSubExponentialScoreDerivLipschitz P₀ K f θ₀ H_bar K₁ K₂)
    (h_log_meas : ∀ θ ∈ K, AEMeasurable (fun x ↦ Real.log (f θ x)) P₀)
    (h_log_diff : ∀ θ ∈ Θ, ∀ x, DifferentiableAt ℝ (fun u ↦ Real.log (f u x)) θ)
    (h_score_diff : ∀ θ ∈ Θ, ∀ x, DifferentiableAt ℝ (fun u ↦ scoreFun f u x) θ)
    (h_score_meas : AEMeasurable (scoreFun f θ₀) P₀) (h_score_mean : ∫ x, scoreFun f θ₀ x ∂P₀ = 0)
    (h_bartlett : ∫ x, (scoreDerivFun f θ₀ x + (scoreFun f θ₀ x) ^ 2) ∂P₀ = 0)
    (hI₀_eq : I₀ = modelFisherInfo P₀ f θ₀) (hI₀ : 0 < I₀)
    (h_mle : ∀ n, 1 ≤ n → IsMLEOn K f n (samples n) (θ_hat n))
    (hθ_hat_meas : ∀ n, 1 ≤ n → AEMeasurable (θ_hat n) (P n))
    (h_indep : ∀ n, 1 ≤ n → iIndepFun (fun (i : Fin n) ω ↦ samples n ω i) (P n))
    (h_law : ∀ n, 1 ≤ n → ∀ i : Fin n, HasLaw (fun ω ↦ samples n ω i) P₀ (P n))
    (hp : ∀ n, IsProbabilityDensity (p n))
    (hp_law : ∀ᶠ n in atTop,
      (P n).map (normalizedMLEError I₀ θ₀ n (θ_hat n)) =
        volume.withDensity (fun z ↦ ENNReal.ofReal (p n z)))
    (hsmooth : HasSmoothNormalizedDensity p) :
    Tendsto (fun n ↦ densityKLDiv (p n) stdNormalPDF) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ InformationTheory.klDiv
        ((P n).map (normalizedMLEError I₀ θ₀ n (θ_hat n))) (gaussianReal 0 1)) atTop (𝓝 0) := by
  let Z_n : ∀ n, Ω n → ℝ := fun n ↦ normalizedMLEError I₀ θ₀ n (θ_hat n)
  have hZ_meas (n : ℕ) : AEMeasurable (Z_n n) (P n) :=
    aemeasurable_normalizedMLEError hθ_hat_meas I₀ θ₀ n
  obtain ⟨h_unif, _, _, _, h_mom_k⟩ :=
    subGaussian_and_tendsto_moments_normalizedMLEError_of_isMLEOn hK_compact hΘ_sub hΘ_open hθ₀_Θ
      hL_cont h_ident h_subg h_sube h_log_meas h_log_diff h_score_diff h_score_meas h_score_mean
      h_bartlett hI₀_eq hI₀ h_mle hθ_hat_meas h_indep h_law (Z := id) ProbabilityTheory.HasLaw.id
  obtain ⟨C, _, hC⟩ := (isUniformSubGaussianSeq_iff P Z_n).mp h_unif
  have hp_int : ∀ k : ℕ, ∀ᶠ n in atTop, Integrable (fun z ↦ z ^ k * p n z) volume := fun k ↦ by
    filter_upwards [eventually_ge_atTop 1, hp_law] with n hn hlaw_n
    rw [← integrable_real_withDensity_iff_of_isProbabilityDensity (hp n), ← hlaw_n,
      integrable_map_measure (by fun_prop) (hZ_meas n)]
    exact integrable_pow_of_hasSubGaussianMoments (hC n hn) (hZ_meas n) k
  have hmom : ∀ k : ℕ,
      Tendsto (fun n ↦ ∫ z, z ^ k * p n z) atTop (𝓝 (∫ z, z ^ k * stdNormalPDF z)) := fun k ↦ by
    rw [← integral_real_withDensity_of_isProbabilityDensity isProbabilityDensity_stdNormalPDF,
      withDensity_stdNormalPDF_eq_gaussianReal]
    have hlim := (h_mom_k k).1; rw [(h_mom_k k).2] at hlim
    refine hlim.congr' (hp_law.mono fun n hlaw_n ↦ ?_)
    have hm : ∫ z : ℝ, z ^ k ∂((P n).map (Z_n n)) = ∫ ω, (Z_n n ω) ^ k ∂(P n) :=
      integral_map (hZ_meas n) (by fun_prop)
    rw [← hm, hlaw_n, integral_real_withDensity_of_isProbabilityDensity (hp n)]
  have hd_lim := tendsto_densityKLDiv_stdNormalPDF_zero_of_hasSmoothNormalizedDensity_of_moments
    hp hp_int hmom hsmooth
  refine ⟨hd_lim, ?_⟩
  have hofReal_lim : Tendsto (fun n ↦ ENNReal.ofReal (densityKLDiv (p n) stdNormalPDF))
      atTop (𝓝 0) := by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hd_lim
  have h_ent_ev : ∀ᶠ n in atTop, Integrable (fun z ↦ p n z * Real.log (p n z)) volume := by
    rcases (hasSmoothNormalizedDensity_iff p).mp hsmooth with h_fisher | h_deriv
    · obtain ⟨N₀, _, _, hN₀⟩ := (hasUniformBoundedFisherInfo_iff p).mp h_fisher
      filter_upwards [eventually_ge_atTop N₀, hp_int 4] with n hn hn4
      have hpn := (isProbabilityDensity_iff (p n)).mp (hp n)
      obtain ⟨hdiff, hder_int, hJ_int, _⟩ := hN₀ n hn
      exact integrable_mul_log_of_hasLocationScore (hp n)
        (integrable_sq_mul_of_isProbabilityDensity_of_pow_four (hp n) hn4)
        (InformationTheory.hasLocationScore_withDensity_of_differentiable
          hdiff hpn.1 hpn.2.2 hder_int hJ_int)
    · obtain ⟨N₀, R, hR, hN₀⟩ := (hasUniformBoundedDensityDeriv_iff p).mp h_deriv
      filter_upwards [eventually_ge_atTop N₀, hp_int 4] with n hn hn4
      have hpn := (isProbabilityDensity_iff (p n)).mp (hp n)
      obtain ⟨hdiff, hder⟩ := hN₀ n hn
      exact integrable_mul_log_of_isProbabilityDensity_of_le (hp n)
        (fun z ↦ density_le_sqrt_of_abs_deriv_le hpn.1 hpn.2.1 hpn.2.2 hdiff hR hder z)
        (integrable_sq_mul_of_isProbabilityDensity_of_pow_four (hp n) hn4)
  refine hofReal_lim.congr' ?_
  filter_upwards [hp_law, hp_int 4, h_ent_ev] with n hlaw_n hn4 h_ent
  rw [hlaw_n, klDiv_withDensity_eq_ofReal_densityKLDiv (hp n) h_ent
    (integrable_sq_mul_of_isProbabilityDensity_of_pow_four (hp n) hn4)]

/-! ### 4. Source Counterexamples (`ITW_v3_extended.tex`, lines 727–736 and 750–752) -/

private lemma toReal_klDiv_gaussianReal_zero_eq {v : ℝ≥0} (hv : v ≠ 0) :
    (InformationTheory.klDiv (gaussianReal 0 v) (gaussianReal 0 1)).toReal =
      2⁻¹ * ((v : ℝ) - 1 - Real.log v) := by
  have hbridge := InformationTheory.klDiv_gaussianReal_eq_neg_diffEntropy_add
    (memLp_id_gaussianReal (μ := 0) (v := v) 2) 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  simp only [NNReal.coe_one, mul_one, sub_zero] at hbridge
  rw [InformationTheory.diffEntropy_gaussianReal 0 hv,
    show ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v = v by
      simpa using TauCeti.Probability.integral_sq_gaussianReal 0 v,
    ← EReal.coe_neg, ← EReal.coe_add] at hbridge
  have h_real := congrArg EReal.toReal hbridge
  rw [EReal.toReal_coe_ennreal, EReal.toReal_coe] at h_real
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hlog : Real.log (2 * Real.pi * Real.exp 1 * (v : ℝ)) =
      Real.log (2 * Real.pi) + 1 + Real.log (v : ℝ) := by
    rw [Real.log_mul (by positivity) hv_pos.ne',
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  rw [h_real, hlog]; ring

/-- Counterexample refuting Proposition 2 (`ITW_v3_extended.tex`, lines 727–736) when
$\sigma_n^2 \neq 1$: for $P = \mathcal{N}(0, 2)$ and $\varepsilon = 1/2$, $P$ is centered with
variance $2$, has Stein location score and standardized Fisher information $J(P) = 0$, yet the
Ornstein–Uhlenbeck smoothing drop exceeds $\frac{1}{2}\varepsilon J(P) = 0$. -/
theorem counterexample_barron_prop2_nonunit_variance :
    let P : Measure ℝ := gaussianReal 0 2
    let ε : ℝ := (1 / 2 : ℝ)
    IsProbabilityMeasure P ∧ (∫ z, z ∂P = 0) ∧ (Var[id; P] = 2) ∧
      InformationTheory.HasLocationScore P (InformationTheory.gaussianLocationScore 0 2) ∧
      standardizedFisherInfo P = 0 ∧
      (1 / 2) * ε * standardizedFisherInfo P <
        (InformationTheory.klDiv P (gaussianReal 0 1)).toReal -
          (InformationTheory.klDiv
            ((P.map (fun z ↦ Real.sqrt (1 - ε) * z)) ∗ gaussianReal 0 ε.toNNReal)
            (gaussianReal 0 1)).toReal := by
  intro P ε
  have hvar : Var[id; P] = 2 := by simp [P, variance_id_gaussianReal]
  have hJ : standardizedFisherInfo P = 0 := by
    rw [standardizedFisherInfo_def, hvar]
    simp only [P, InformationTheory.locationFisherInfo_gaussianReal]; norm_num
  have hsm_eq : (P.map (fun z ↦ Real.sqrt (1 - ε) * z)) ∗ gaussianReal 0 ε.toNNReal =
      gaussianReal 0 (3 / 2 : ℝ≥0) := by
    have hmap : P.map (fun z ↦ Real.sqrt (1 - ε) * z) = gaussianReal 0 1 := by
      dsimp only [P]; rw [gaussianReal_map_const_mul, mul_zero]; congr 1; ext
      simp only [ε, NNReal.coe_mul, NNReal.coe_ofNat,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)]; norm_num
    rw [hmap, gaussianReal_conv_gaussianReal, zero_add]; congr 1; ext; simp [ε]; norm_num
  refine ⟨inferInstance, by simp [P, integral_id_gaussianReal], hvar,
    InformationTheory.hasLocationScore_gaussianReal 0 (by norm_num), hJ, ?_⟩
  rw [hJ, mul_zero, show (InformationTheory.klDiv P (gaussianReal 0 1)).toReal =
      2⁻¹ * (2 - 1 - Real.log 2) from toReal_klDiv_gaussianReal_zero_eq (by norm_num), hsm_eq,
    show (InformationTheory.klDiv (gaussianReal 0 (3 / 2 : ℝ≥0)) (gaussianReal 0 1)).toReal =
      2⁻¹ * ((3 / 2 : ℝ) - 1 - Real.log (3 / 2 : ℝ)) by
      simpa using toReal_klDiv_gaussianReal_zero_eq (v := (3 / 2 : ℝ≥0)) (by norm_num)]
  have hlog : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
  have hlog_sub : Real.log 2 - Real.log (3 / 2 : ℝ) = Real.log (4 / 3 : ℝ) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Counterexample refuting `\eqref{eq:property2}` (`ITW_v3_extended.tex`, lines 750–752) for
$0 < R < 1$: the standard normal density $\phi$ satisfies $|\phi'(z)| < R$ everywhere for
$R = 1/4$, yet $\phi(0) = (2\pi)^{-1/2} > 1/3 > R$. -/
theorem counterexample_sup_density_le_deriv_bound :
    let p : ℝ → ℝ := stdNormalPDF
    let R : ℝ := (1 / 4 : ℝ)
    0 < R ∧ IsProbabilityDensity p ∧ Differentiable ℝ p ∧
      (∀ z, |deriv p z| < R) ∧ R < p 0 ∧ ¬ (∀ z, p z ≤ R) := by
  intro p R
  have hhasderiv (z : ℝ) : HasDerivAt p (-z * p z) z := by
    have h_eq : p = fun u : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) := by
      ext u; dsimp only [p]; rw [stdNormalPDF_apply, ProbabilityTheory.gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]
    rw [h_eq]
    have hq : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / 2) (-z) z :=
      ((((hasDerivAt_id z).pow 2).neg.div_const 2) :
        HasDerivAt (fun u : ℝ ↦ -u ^ 2 / 2) _ z).congr_deriv (by simp; ring)
    exact (hq.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv (by ring)
  have hderiv_lt (z : ℝ) : |deriv p z| < R := by
    rw [(hhasderiv z).deriv]
    have hp_sq : (p z) ^ 2 = (2 * Real.pi)⁻¹ * Real.exp (-z ^ 2) := by
      dsimp only [p]; rw [stdNormalPDF_apply, ProbabilityTheory.gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    have hsq : |-z * p z| ^ 2 ≤ (2 * Real.pi * Real.exp 1)⁻¹ := by
      rw [sq_abs, mul_pow, neg_sq, hp_sq]
      calc z ^ 2 * ((2 * Real.pi)⁻¹ * Real.exp (-z ^ 2))
          = (2 * Real.pi)⁻¹ * (z ^ 2 * Real.exp (-z ^ 2)) := by ring
        _ ≤ (2 * Real.pi)⁻¹ * (Real.exp (z ^ 2 - 1) * Real.exp (-z ^ 2)) := by
            have := Real.add_one_le_exp (z ^ 2 - 1); gcongr; linarith
        _ = (2 * Real.pi * Real.exp 1)⁻¹ := by
            rw [← Real.exp_add, show (z ^ 2 - 1) + -z ^ 2 = -1 by ring, Real.exp_neg]; ring
    have hprod_gt : (16 : ℝ) < 2 * Real.pi * Real.exp 1 := by
      have hpi := Real.pi_gt_three; have hexp := Real.exp_one_gt_d9; nlinarith
    have h1 := inv_strictAnti₀ (by positivity : (0 : ℝ) < 16) hprod_gt
    have h2 : (16 : ℝ)⁻¹ = R ^ 2 := by dsimp [R]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by dsimp [R]; positivity) (hsq.trans_lt (by linarith))
  have h0 : R < p 0 := by
    have hp0 : p 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by simp [p, stdNormalPDF_apply]
    have hsqrt_lt : Real.sqrt (2 * Real.pi) < 3 := by
      calc Real.sqrt (2 * Real.pi) < Real.sqrt ((3 : ℝ) ^ 2) :=
            Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.pi_lt_four])
        _ = 3 := Real.sqrt_sq (by norm_num)
    have hinv := inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)) hsqrt_lt
    rw [hp0]; dsimp [R]; linarith
  exact ⟨by norm_num, isProbabilityDensity_stdNormalPDF, fun z ↦ (hhasderiv z).differentiableAt,
    hderiv_lt, h0, fun h ↦ not_lt_of_ge (h 0) h0⟩

end Papers.arxiv_2605_07107
