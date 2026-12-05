module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Bell, Timothy Johnston, Antoine
   Luciano, Christian P Robert, "Bayesian Adversarial Privacy", arXiv:2603.04199 (v2),
   https://arxiv.org/abs/2603.04199. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_04199.GaussianAdvancedCases

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Bayesian Adversarial Privacy: Gaussian Null-Release Limits and Strict Max-Adversary Separation

Formalizes the $\sigma \to \infty$ null-release convergence theorems for the noisy-mean and
noisy-full Gaussian mechanisms, and the $n \ge 2$ strict maximum-adversary separation theorems at
$\sigma = 0$ and $\tau = 1 / 2$ in Section 5 and Supplementary Material Section S11 of
`arXiv:2603.04199v2` (`sections/gaussian_example_v5.tex:100, 178, 194, 199, 242`,
`supp_body.tex:1248-1250`), under standard Lean axioms.

## Main declarations

- Noisy-mean $\sigma \to \infty$ null-release limits:
  `gaussNoisyMean_bobBayesRiskReal_tendsto_null`,
  `gaussNoisyMean_eveMeanBayesRiskReal_tendsto_null`,
  `gaussNoisyMean_eveMaxBayesRiskReal_tendsto_null`,
  `gaussNoisyMean_aliceMeanBayesRiskReal_tendsto_null`,
  `gaussNoisyMean_aliceMaxBayesRiskReal_tendsto_null`.
- Noisy-full $\sigma \to \infty$ null-release limits:
  `gaussNoisyFull_bobBayesRiskReal_tendsto_null`,
  `gaussNoisyFull_eveMeanBayesRiskReal_tendsto_null`,
  `gaussNoisyFull_eveMaxBayesRiskReal_tendsto_null`,
  `gaussNoisyFull_aliceMeanBayesRiskReal_tendsto_null`,
  `gaussNoisyFull_aliceMaxBayesRiskReal_tendsto_null`.
- Strict $n \ge 2$ maximum-adversary separation:
  `gaussResidualLaw_real_max_le_mem_Ioo`,
  `gaussNoisyMean_zero_eveMaxBayesRiskReal_pos`,
  `gaussNoisyMean_zero_strict_dominates_full_max`,
  `gaussOneBit_half_eveMaxBayesRiskReal_pos`,
  `gaussOneBit_half_strict_dominates_full_max`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Function TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology Matrix

namespace Papers.arxiv_2603_04199

/-! ### Internal Analytic, Gaussian, and Blackwell Helpers -/

section PrivateHelpers

private lemma continuous_binaryBayesRiskFun : Continuous binaryBayesRiskFun := by
  rw [show binaryBayesRiskFun = fun p : ℝ ↦ min p (1 - p) from funext binaryBayesRiskFun_def]
  fun_prop

private lemma continuous_cdf_gaussianReal_zero_one : Continuous (cdf (gaussianReal 0 1)) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt

private lemma measurable_finMax_lp {n : ℕ} (hn : 0 < n) :
    Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp) := by
  have h : ∀ (s : Finset (Fin n)) (hs : s.Nonempty),
      Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ s.sup' hs x.ofLp) := fun s hs ↦ by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i =>
      simpa using (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ x i)
    | cons i t hi ht ih =>
      rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ (Finset.cons i t hi).sup' _ x.ofLp) =
        fun x ↦ max (x i) (t.sup' ht x.ofLp) from funext fun x ↦ Finset.sup'_cons ..]
      exact (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ x i).max ih
  exact h Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩

private lemma finMax_le_iff {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (c : ℝ) :
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x ≤ c ↔ ∀ i : Fin n, x i ≤ c :=
  ⟨fun h i ↦ (Finset.le_sup' x (Finset.mem_univ i)).trans h,
   fun h ↦ Finset.sup'_le _ _ fun _ _ ↦ h _⟩

private lemma measureReal_prob_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (s : Set Ω) : μ.real s ≤ 1 := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ) (s := s))

private lemma toReal_lintegral_prob_eq_integral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f : α → ℝ≥0∞} (hf : Measurable f) (h1 : ∀ a, f a ≤ 1) :
    (∫⁻ a, f a ∂μ).toReal = ∫ a, (f a).toReal ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
    hf.ennreal_toReal.aestronglyMeasurable]
  exact congrArg ENNReal.toReal <| lintegral_congr fun a ↦
    (ENNReal.ofReal_toReal ((h1 a).trans_lt ENNReal.one_lt_top).ne).symm

private lemma integral_gaussianReal_standardize (m : ℝ) {v : ℝ} (hv : 0 ≤ v) {f : ℝ → ℝ}
    (hf : Measurable f) :
    ∫ x, f x ∂(gaussianReal m (NNReal.mk v hv)) =
      ∫ z, f (m + √v * z) ∂(gaussianReal 0 1) := by
  have hmap : gaussianReal m (NNReal.mk v hv) =
      (gaussianReal 0 1).map (fun z : ℝ ↦ m + √v * z) := by
    rw [gaussianReal_map_const_add_const_mul, mul_zero, add_zero, mul_one]
    congr 1; exact NNReal.coe_injective (by simp [Real.sq_sqrt hv])
  rw [hmap, integral_map (by fun_prop) hf.aestronglyMeasurable]

private lemma norm_binaryBayesRiskFun_le_half {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖binaryBayesRiskFun p‖ ≤ 1 / 2 := by
  rw [Real.norm_of_nonneg (binaryBayesRiskFun_nonneg hp0 hp1)]
  exact binaryBayesRiskFun_le_half p

private lemma tendsto_const_add_sq_atTop (c : ℝ) :
    Tendsto (fun σ : ℝ ↦ c + σ ^ 2) atTop atTop :=
  tendsto_atTop_add_const_left atTop c (tendsto_pow_atTop (by norm_num : 2 ≠ 0))

private lemma tendsto_inv_const_add_sq_zero (c : ℝ) :
    Tendsto (fun σ : ℝ ↦ (c + σ ^ 2)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_const_add_sq_atTop c)

private lemma tendsto_const_div_const_add_sq_zero (a c : ℝ) :
    Tendsto (fun σ : ℝ ↦ a / (c + σ ^ 2)) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using (tendsto_inv_const_add_sq_zero c).const_mul a

private lemma tendsto_sqrt_const_add_sq_atTop (c : ℝ) :
    Tendsto (fun σ : ℝ ↦ √(c + σ ^ 2)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_const_add_sq_atTop c)

private lemma tendsto_inv_sqrt_const_add_sq_zero (c : ℝ) :
    Tendsto (fun σ : ℝ ↦ (√(c + σ ^ 2))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_sqrt_const_add_sq_atTop c)

private lemma tendsto_const_div_sqrt_const_add_sq_zero (a c : ℝ) :
    Tendsto (fun σ : ℝ ↦ a / √(c + σ ^ 2)) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using (tendsto_inv_sqrt_const_add_sq_zero c).const_mul a

private lemma residualMaxCdf_monotone {n : ℕ} (hn : 0 < n) :
    Monotone (fun t : ℝ ↦ (gaussResidualLaw n).real
      {r | Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r.ofLp ≤ t}) := by
  intro t₁ t₂ hle
  exact measureReal_mono fun r hr ↦ le_trans hr hle

private lemma residualMaxCdf_measurable {n : ℕ} (hn : 0 < n) :
    Measurable (fun t : ℝ ↦ (gaussResidualLaw n).real
      {r | Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r.ofLp ≤ t}) :=
  (residualMaxCdf_monotone hn).measurable

private lemma integral_residualMaxCdf_eq_null {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_E : ℝ) :
    ∫ w, (gaussResidualLaw n).real
        {r | Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r.ofLp ≤
          c_E - √(gaussMeanPredVar n σ₀) * w}
        ∂(gaussianReal 0 1) =
      ∫ θ, (cdf (gaussianReal 0 1) (c_E - θ)) ^ n ∂(gaussPrior σ₀) := by
  set vX := gaussMeanPredVar n σ₀
  have hvX : 0 < vX := gaussMeanPredVar_pos hn σ₀
  set A : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp ≤ c_E}
  have hA : MeasurableSet A := measurableSet_le (measurable_finMax_lp hn) measurable_const
  have h1 : (gaussDataKernel n ∘ₘ gaussPrior σ₀).real A =
      ∫ θ, (cdf (gaussianReal 0 1) (c_E - θ)) ^ n ∂(gaussPrior σ₀) := by
    rw [measureReal_def, Measure.bind_apply hA (Kernel.aemeasurable _),
      toReal_lintegral_prob_eq_integral _ (Kernel.measurable_coe _ hA) (fun _ ↦ prob_le_one)]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only; rw [← measureReal_def]; exact gaussDataKernel_real_max_le hn θ c_E
  have h2 : (gaussDataKernel n ∘ₘ gaussPrior σ₀).real A =
      ∫ η, (dataPosterior (gaussDataKernel n) (gaussNoisyMeanKernel n 0) (gaussPrior σ₀) η).real A
        ∂(gaussNoisyMeanKernel n 0 ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀) := by
    set μ := gaussDataKernel n ∘ₘ gaussPrior σ₀
    set q := gaussNoisyMeanKernel n 0
    have hdis := congrFun (congrArg DFunLike.coe (compProd_posterior_eq_map_swap (μ := μ) (κ := q)))
      (Set.univ ×ˢ A)
    rw [Measure.compProd_apply_prod MeasurableSet.univ hA, Measure.restrict_univ,
      Measure.map_apply measurable_swap (MeasurableSet.univ.prod hA), Set.preimage_swap_prod,
      Measure.compProd_apply_prod hA MeasurableSet.univ] at hdis
    have hones : ∀ x : EuclideanSpace ℝ (Fin n), q x Set.univ = 1 := fun x ↦ measure_univ
    simp_rw [hones] at hdis
    rw [setLIntegral_one] at hdis
    rw [measureReal_def, ← hdis, toReal_lintegral_prob_eq_integral _
      (Kernel.measurable_coe (q†μ) hA) (fun _ ↦ prob_le_one)]
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    dsimp only; rw [dataPosterior_apply, measureReal_def]
  have hae : ∀ᵐ η ∂(gaussNoisyMeanKernel n 0 ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀),
      (dataPosterior (gaussDataKernel n) (gaussNoisyMeanKernel n 0) (gaussPrior σ₀) η).real A =
        (gaussResidualLaw n).real
          {r | Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r.ofLp ≤ c_E - η} := by
    filter_upwards [gaussNoisyMean_dataPosterior_real_max_le hn σ₀ 0 c_E] with η hη
    rw [hη]
    have hdir : gaussianReal ((vX / (vX + (0 : ℝ) ^ 2)) * η)
        (NNReal.mk (vX * (1 - vX / (vX + (0 : ℝ) ^ 2)))
          (gaussCondVar_nonneg hvX (sq_nonneg 0))) = Measure.dirac η := by
      have hm : (vX / (vX + (0 : ℝ) ^ 2)) * η = η := by simp [div_self hvX.ne']
      have hv : NNReal.mk (vX * (1 - vX / (vX + (0 : ℝ) ^ 2)))
          (gaussCondVar_nonneg hvX (sq_nonneg 0)) = 0 := by
        apply NNReal.coe_injective; simp [div_self hvX.ne']
      rw [hm, hv, gaussianReal_zero_var]
    rw [hdir, integral_dirac]
  have hmarg : gaussNoisyMeanKernel n 0 ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀ =
      gaussianReal 0 (NNReal.mk vX hvX.le) := by
    rw [gaussNoisyMeanKernel_comp_prior hn hσ₀ 0]
    congr 1; apply NNReal.coe_injective
    simp [vX, gaussMeanPredVar_def, gaussNoisyMeanNoiseVar_def]
  have hstd := integral_gaussianReal_standardize 0 hvX.le
    (f := fun a : ℝ ↦ (gaussResidualLaw n).real
      {r | Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r.ofLp ≤ c_E - a})
    ((residualMaxCdf_measurable hn).comp (measurable_const.sub measurable_id))
  rw [← h1, h2, integral_congr_ae hae, hmarg, hstd]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only; rw [zero_add]

private lemma gaussNoisyFull_marginal_eq_map_prod (n : ℕ) (σ₀ σ : ℝ) :
    gaussNoisyFullKernel n σ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀ =
      ((gaussPrior σ₀).prod (gaussDataKernel n 0)).map
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
          WithLp.toLp 2 fun i : Fin n ↦ p.1 + √(1 + σ ^ 2) * p.2 i) := by
  have h1s : (0 : ℝ) ≤ 1 + σ ^ 2 := by positivity
  set g : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ WithLp.toLp 2 fun i : Fin n ↦ p.1 + √(1 + σ ^ 2) * p.2 i
  have hg_meas : Measurable g := by
    change Measurable fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 fun i : Fin n ↦ p.1 + √(1 + σ ^ 2) * p.2 i
    fun_prop
  have hker : ∀ θ₀ : ℝ, (gaussNoisyFullKernel n σ ∘ₖ gaussDataKernel n) θ₀ =
      (gaussDataKernel n 0).map (fun z ↦ g (θ₀, z)) := fun θ₀ ↦ by
    rw [gaussNoisyFullKernel_comp_dataKernel, gaussDataKernel_apply,
      show (WithLp.toLp 2 fun _ : Fin n ↦ (0 : ℝ)) = (0 : EuclideanSpace ℝ (Fin n)) by ext i; rfl]
    have haff := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      Matrix.PosSemidef.one (WithLp.toLp 2 fun _ : Fin n ↦ θ₀) (√(1 + σ ^ 2))
    rw [smul_zero, add_zero, Real.sq_sqrt h1s] at haff
    rw [← haff]
    congr 1
  ext A hA
  rw [Measure.comp_assoc, Measure.bind_apply hA (Kernel.aemeasurable _),
    Measure.map_apply hg_meas hA, Measure.prod_apply (hg_meas hA)]
  refine lintegral_congr fun θ₀ ↦ ?_
  have hfθ : Measurable (fun z ↦ g (θ₀, z)) := hg_meas.comp (measurable_const.prodMk measurable_id)
  rw [hker θ₀, Measure.map_apply hfθ hA]; rfl

private lemma centeringMatrix_idemp_and_psd {n : ℕ} (hn : 0 < n) :
    let C : Matrix (Fin n) (Fin n) ℝ :=
      (1 : Matrix (Fin n) (Fin n) ℝ) - (1 / (n : ℝ)) • Matrix.of fun _ _ ↦ (1 : ℝ)
    Cᵀ = C ∧ C * C = C ∧ C.PosSemidef := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  dsimp only
  set C : Matrix (Fin n) (Fin n) ℝ :=
    (1 : Matrix (Fin n) (Fin n) ℝ) - (1 / (n : ℝ)) • Matrix.of fun _ _ ↦ (1 : ℝ)
  have hCt : Cᵀ = C := by ext i j; simp [C, Matrix.one_apply, eq_comm]
  have hCC : C * C = C := by
    ext i j
    simp only [C, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, mul_one, mul_sub, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hn_pos.ne']; ring
  have hpsd : C.PosSemidef := by
    rw [show C = C * 1 * Cᴴ by
      rw [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial, hCt, hCC]]
    exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same C
  exact ⟨hCt, hCC, hpsd⟩

private lemma gaussResidualLaw_eq_map_pi {n : ℕ} (hn : 0 < n) :
    gaussResidualLaw n =
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
        (fun x : Fin n → ℝ ↦ WithLp.toLp 2 (centerVec x)) := by
  obtain ⟨hCt, hCC, _⟩ := centeringMatrix_idemp_and_psd hn
  set C : Matrix (Fin n) (Fin n) ℝ :=
    (1 : Matrix (Fin n) (Fin n) ℝ) - (1 / (n : ℝ)) • Matrix.of fun _ _ ↦ (1 : ℝ)
  have haff := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
    Matrix.PosSemidef.one C 0
  rw [map_zero, add_zero, Matrix.mul_one, hCt, hCC] at haff
  rw [gaussResidualLaw_def, ← haff, multivariateGaussian_one_eq_map_pi,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext x; ext i
  simp only [Function.comp_apply, add_zero, C, centerVec_apply, sampleMean_apply,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum, Fintype.card_fin]
  ring

private lemma gaussEveMaxLoss_le_one {n : ℕ} (hn : 0 < n) (c_E : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (d : Bool) : gaussEveMaxLoss hn c_E x d ≤ 1 := by
  rw [gaussEveMaxLoss_def]; exact binaryZeroOneLoss_le_one _ _

private lemma bayesRisk_le_one_ne_top {Ω H D : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace D] [Nonempty D] (L : Ω → D → ℝ) (κ : Kernel Ω H) [IsMarkovKernel κ]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hL_bd : ∀ ω d, L ω d ≤ 1) :
    bayesRisk (fun ω d ↦ ENNReal.ofReal (L ω d)) κ μ ≠ ⊤ := by
  obtain ⟨d₀⟩ := ‹Nonempty D›
  have hle := bayesRisk_le_avgRisk (fun ω d ↦ ENNReal.ofReal (L ω d)) κ
    (Kernel.const H (Measure.dirac d₀)) μ
  have havg : avgRisk (fun ω d ↦ ENNReal.ofReal (L ω d)) κ
      (Kernel.const H (Measure.dirac d₀)) μ ≤ μ Set.univ := by
    rw [avgRisk]
    calc ∫⁻ ω, ∫⁻ d, ENNReal.ofReal (L ω d) ∂((Kernel.const H (Measure.dirac d₀) ∘ₖ κ) ω) ∂μ
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂μ := lintegral_mono fun ω ↦ by
          calc ∫⁻ d, ENNReal.ofReal (L ω d) ∂((Kernel.const H (Measure.dirac d₀) ∘ₖ κ) ω)
              ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂((Kernel.const H (Measure.dirac d₀) ∘ₖ κ) ω) :=
                lintegral_mono fun d ↦ by simpa using ENNReal.ofReal_le_ofReal (hL_bd ω d)
            _ = 1 := by simp
      _ = μ Set.univ := by simp
  exact ((hle.trans havg).trans_lt (measure_lt_top μ Set.univ)).ne

private lemma eveBayesRiskReal_mono_of_blackwell {Θ X H₁ H₂ D : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] [MeasurableSpace H₁] [MeasurableSpace H₂] [MeasurableSpace D]
    [Nonempty D] (L_E : X → D → ℝ) (p : Kernel Θ X) [IsMarkovKernel p]
    {q₁ : Kernel X H₁} {q₂ : Kernel X H₂} [IsMarkovKernel q₂]
    (hB : IsBlackwellSufficient q₁ q₂) (π : Measure Θ) [IsFiniteMeasure π]
    (hL_bd : ∀ x d, L_E x d ≤ 1) :
    eveBayesRiskReal L_E p q₁ π ≤ eveBayesRiskReal L_E p q₂ π := by
  rw [eveBayesRiskReal_def, eveBayesRiskReal_def]
  exact ENNReal.toReal_mono (bayesRisk_le_one_ne_top L_E q₂ (p ∘ₘ π) hL_bd)
    (hB.bayesRisk_le _ (p ∘ₘ π))

end PrivateHelpers

/-! ### Part 1: Null-Release Limits as $\sigma \to \infty$
(`sections/gaussian_example_v5.tex:100, 194`, `supp_body.tex:1248-1250`) -/

section NoisyMeanLimits

/-- Noisy-mean release recovers the null-release Bob Bayes risk as $\sigma \to \infty$
(`sections/gaussian_example_v5.tex:100, 194`, `supp_body.tex:1248-1250`). -/
theorem gaussNoisyMean_bobBayesRiskReal_tendsto_null {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B : ℝ) :
    Tendsto
      (fun σ ↦ bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (gaussNoisyMeanKernel n σ) (gaussPrior σ₀))
      atTop
      (𝓝 (bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀))) := by
  have hrewrite : ∀ σ : ℝ,
      bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
          (gaussNoisyMeanKernel n σ) (gaussPrior σ₀) =
        ∫ z, binaryBayesRiskFun (cdf (gaussianReal 0 1)
          ((gaussPostMeanNoisyMean n σ₀ σ (√(σ₀ ^ 2 + gaussNoisyMeanNoiseVar n σ) * z) - c_B) /
            √(gaussPostVarNoisyMean n σ₀ σ)))
          ∂(gaussianReal 0 1) := fun σ ↦ by
    rw [gaussNoisyMean_bobBayesRiskReal hn hσ₀ σ c_B]
    have hstd := integral_gaussianReal_standardize 0
      (add_nonneg (sq_nonneg σ₀) (gaussNoisyMeanNoiseVar_pos hn σ).le)
      (f := fun η ↦ binaryBayesRiskFun (cdf (gaussianReal 0 1)
        ((gaussPostMeanNoisyMean n σ₀ σ η - c_B) / √(gaussPostVarNoisyMean n σ₀ σ))))
      (continuous_binaryBayesRiskFun.comp (continuous_cdf_gaussianReal_zero_one.comp
        (by simp only [gaussPostMeanNoisyMean_def]; fun_prop))).measurable
    rw [hstd]; simp only [zero_add]
  simp_rw [hrewrite]
  rw [gaussNull_bobBayesRiskReal n hσ₀ c_B]
  have hconst : binaryBayesRiskFun (cdf (gaussianReal 0 1) (-c_B / σ₀)) =
      ∫ _z, binaryBayesRiskFun (cdf (gaussianReal 0 1) (-c_B / σ₀)) ∂(gaussianReal 0 1) := by
    simp
  rw [hconst]
  have hvpost : Tendsto (fun σ ↦ gaussPostVarNoisyMean n σ₀ σ) atTop (𝓝 (σ₀ ^ 2)) := by
    simp_rw [gaussPostVarNoisyMean_def, gaussNoisyMeanNoiseVar_def]
    have h1 : Tendsto (fun σ : ℝ ↦ σ₀⁻¹ ^ 2 + (1 / (n : ℝ) + σ ^ 2)⁻¹) atTop
        (𝓝 (σ₀⁻¹ ^ 2 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_const_add_sq_zero (1 / (n : ℝ)))
    have h2 : (σ₀⁻¹ ^ 2 + (0 : ℝ))⁻¹ = σ₀ ^ 2 := by rw [add_zero, inv_pow, inv_inv]
    rw [← h2]
    exact h1.inv₀ (by positivity)
  have hsqrt_vpost : Tendsto (fun σ ↦ √(gaussPostVarNoisyMean n σ₀ σ)) atTop (𝓝 σ₀) := by
    simpa [Function.comp_def, Real.sqrt_sq hσ₀.le] using
      (Real.continuous_sqrt.tendsto (σ₀ ^ 2)).comp hvpost
  have hratio : Tendsto (fun σ ↦ √(σ₀ ^ 2 + gaussNoisyMeanNoiseVar n σ) /
      gaussNoisyMeanNoiseVar n σ) atTop (𝓝 0) := by
    have heq : ∀ σ : ℝ, √(σ₀ ^ 2 + gaussNoisyMeanNoiseVar n σ) / gaussNoisyMeanNoiseVar n σ =
        √(σ₀ ^ 2 / gaussNoisyMeanNoiseVar n σ + 1) * (√(gaussNoisyMeanNoiseVar n σ))⁻¹ := by
      intro σ
      have hv : 0 < gaussNoisyMeanNoiseVar n σ := gaussNoisyMeanNoiseVar_pos hn σ
      have hsq : 0 < √(gaussNoisyMeanNoiseVar n σ) := Real.sqrt_pos.mpr hv
      rw [show σ₀ ^ 2 / gaussNoisyMeanNoiseVar n σ + 1 =
          (σ₀ ^ 2 + gaussNoisyMeanNoiseVar n σ) / gaussNoisyMeanNoiseVar n σ by
          field_simp [hv.ne'],
        Real.sqrt_div (by positivity), div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hv.le]
    simp_rw [heq, gaussNoisyMeanNoiseVar_def]
    have hnum : Tendsto (fun σ : ℝ ↦ √(σ₀ ^ 2 / (1 / (n : ℝ) + σ ^ 2) + 1)) atTop (𝓝 (√1)) := by
      have h1 : Tendsto (fun σ : ℝ ↦ σ₀ ^ 2 / (1 / (n : ℝ) + σ ^ 2) + 1) atTop (𝓝 (0 + 1)) :=
        (tendsto_const_div_const_add_sq_zero (σ₀ ^ 2) (1 / (n : ℝ))).add tendsto_const_nhds
      rw [zero_add] at h1
      exact (Real.continuous_sqrt.tendsto 1).comp h1
    simpa using hnum.mul (tendsto_inv_sqrt_const_add_sq_zero (1 / (n : ℝ)))
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 / 2 : ℝ)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun σ ↦
      (continuous_binaryBayesRiskFun.comp (continuous_cdf_gaussianReal_zero_one.comp
        (by simp only [gaussPostMeanNoisyMean_def]; fun_prop))).aestronglyMeasurable
  · exact Eventually.of_forall fun σ ↦ ae_of_all _ fun z ↦
      norm_binaryBayesRiskFun_le_half (cdf_nonneg _ _) (cdf_le_one _ _)
  · exact integrable_const _
  · refine ae_of_all _ fun z ↦ ?_
    have hmean : Tendsto
        (fun σ ↦ gaussPostMeanNoisyMean n σ₀ σ (√(σ₀ ^ 2 + gaussNoisyMeanNoiseVar n σ) * z))
        atTop (𝓝 0) := by
      have heq : ∀ σ : ℝ,
          gaussPostMeanNoisyMean n σ₀ σ (√(σ₀ ^ 2 + gaussNoisyMeanNoiseVar n σ) * z) =
            gaussPostVarNoisyMean n σ₀ σ *
              ((√(σ₀ ^ 2 + gaussNoisyMeanNoiseVar n σ) / gaussNoisyMeanNoiseVar n σ) * z) := by
        intro σ; simp only [gaussPostMeanNoisyMean_def]; ring
      simp_rw [heq]
      simpa using hvpost.mul (hratio.mul_const z)
    have harg : Tendsto (fun σ ↦
        (gaussPostMeanNoisyMean n σ₀ σ (√(σ₀ ^ 2 + gaussNoisyMeanNoiseVar n σ) * z) - c_B) /
          √(gaussPostVarNoisyMean n σ₀ σ)) atTop (𝓝 (-c_B / σ₀)) := by
      have h := (hmean.sub (tendsto_const_nhds (x := c_B))).div hsqrt_vpost hσ₀.ne'
      rw [zero_sub] at h
      exact h
    exact (continuous_binaryBayesRiskFun.comp
      continuous_cdf_gaussianReal_zero_one).continuousAt.tendsto.comp harg

/-- Noisy-mean release recovers the null-release Eve mean-adversary Bayes risk as
$\sigma \to \infty$ (`sections/gaussian_example_v5.tex:100, 194`, `supp_body.tex:1248-1250`). -/
theorem gaussNoisyMean_eveMeanBayesRiskReal_tendsto_null {n : ℕ} (hn : 0 < n) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) (c_E : ℝ) :
    Tendsto
      (fun σ ↦ eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussNoisyMeanKernel n σ) (gaussPrior σ₀))
      atTop
      (𝓝 (eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀))) := by
  set vX := gaussMeanPredVar n σ₀
  have hvX : 0 < vX := gaussMeanPredVar_pos hn σ₀
  have hsqvX : 0 < √vX := Real.sqrt_pos.mpr hvX
  have hvar_eq : ∀ σ : ℝ, σ₀ ^ 2 + gaussNoisyMeanNoiseVar n σ = vX + σ ^ 2 := fun σ ↦ by
    simp only [vX, gaussMeanPredVar_def, gaussNoisyMeanNoiseVar_def]; ring
  set F : ℝ → ℝ → ℝ := fun σ z ↦
    binaryBayesRiskFun (cdf (gaussianReal 0 1)
      (((vX / (vX + σ ^ 2)) * (√(vX + σ ^ 2) * z) - c_E) /
        √(vX * (1 - vX / (vX + σ ^ 2)))))
  have hev : (fun σ ↦ eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussNoisyMeanKernel n σ) (gaussPrior σ₀)) =ᶠ[atTop]
      fun σ ↦ ∫ z, F σ z ∂(gaussianReal 0 1) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
    rw [gaussNoisyMean_eveMeanBayesRiskReal hn hσ₀ hσ c_E]
    have hstd := integral_gaussianReal_standardize 0
      (add_nonneg (sq_nonneg σ₀) (gaussNoisyMeanNoiseVar_pos hn σ).le)
      (f := fun η : ℝ ↦ binaryBayesRiskFun (cdf (gaussianReal 0 1)
        (((vX / (vX + σ ^ 2)) * η - c_E) / √(vX * (1 - vX / (vX + σ ^ 2))))))
      (continuous_binaryBayesRiskFun.comp (continuous_cdf_gaussianReal_zero_one.comp
        (by fun_prop))).measurable
    rw [hstd]; simp only [zero_add, hvar_eq, F]
  rw [tendsto_congr' hev, gaussNull_eveMeanBayesRiskReal hn σ₀ c_E]
  have hconst : binaryBayesRiskFun (cdf (gaussianReal 0 1) (-c_E / √vX)) =
      ∫ _z, binaryBayesRiskFun (cdf (gaussianReal 0 1) (-c_E / √vX)) ∂(gaussianReal 0 1) := by
    simp
  rw [hconst]
  have ha : Tendsto (fun σ : ℝ ↦ vX / (vX + σ ^ 2)) atTop (𝓝 0) :=
    tendsto_const_div_const_add_sq_zero vX vX
  have hdenom : Tendsto (fun σ : ℝ ↦ √(vX * (1 - vX / (vX + σ ^ 2)))) atTop (𝓝 (√vX)) := by
    have h1 : Tendsto (fun σ : ℝ ↦ vX * (1 - vX / (vX + σ ^ 2))) atTop (𝓝 vX) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ha).const_mul vX
    exact (Real.continuous_sqrt.tendsto vX).comp h1
  have hcoeff : Tendsto (fun σ : ℝ ↦ (vX / (vX + σ ^ 2)) * √(vX + σ ^ 2)) atTop (𝓝 0) := by
    have heq : ∀ σ : ℝ, (vX / (vX + σ ^ 2)) * √(vX + σ ^ 2) = vX / √(vX + σ ^ 2) := fun σ ↦ by
      have hp : 0 < vX + σ ^ 2 := by positivity
      have hsq : 0 < √(vX + σ ^ 2) := Real.sqrt_pos.mpr hp
      rw [div_mul_eq_mul_div, div_eq_div_iff hp.ne' hsq.ne', mul_assoc, Real.mul_self_sqrt hp.le]
    simp_rw [heq]
    exact tendsto_const_div_sqrt_const_add_sq_zero vX vX
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 / 2 : ℝ)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun σ ↦
      (continuous_binaryBayesRiskFun.comp (continuous_cdf_gaussianReal_zero_one.comp
        (by fun_prop))).aestronglyMeasurable
  · exact Eventually.of_forall fun σ ↦ ae_of_all _ fun z ↦
      norm_binaryBayesRiskFun_le_half (cdf_nonneg _ _) (cdf_le_one _ _)
  · exact integrable_const _
  · refine ae_of_all _ fun z ↦ ?_
    have harg : Tendsto (fun σ : ℝ ↦
        ((vX / (vX + σ ^ 2)) * (√(vX + σ ^ 2) * z) - c_E) /
          √(vX * (1 - vX / (vX + σ ^ 2)))) atTop (𝓝 (-c_E / √vX)) := by
      have hnum : Tendsto (fun σ : ℝ ↦
          (vX / (vX + σ ^ 2)) * (√(vX + σ ^ 2) * z) - c_E) atTop (𝓝 (-c_E)) := by
        simp_rw [← mul_assoc]
        simpa using (hcoeff.mul_const z).sub tendsto_const_nhds
      exact hnum.div hdenom hsqvX.ne'
    exact (continuous_binaryBayesRiskFun.comp
      continuous_cdf_gaussianReal_zero_one).continuousAt.tendsto.comp harg

/-- Noisy-mean release recovers the null-release Eve maximum-adversary Bayes risk as
$\sigma \to \infty$ (`sections/gaussian_example_v5.tex:100, 194`, `supp_body.tex:1248-1250`). -/
theorem gaussNoisyMean_eveMaxBayesRiskReal_tendsto_null {n : ℕ} (hn : 0 < n) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) (c_E : ℝ) :
    Tendsto
      (fun σ ↦ eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (gaussNoisyMeanKernel n σ) (gaussPrior σ₀))
      atTop
      (𝓝 (eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀))) := by
  set vX := gaussMeanPredVar n σ₀
  have hvX : 0 < vX := gaussMeanPredVar_pos hn σ₀
  have hsqvX : 0 < √vX := Real.sqrt_pos.mpr hvX
  set F_R : ℝ → ℝ := fun t ↦ (gaussResidualLaw n).real
    {r | Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r.ofLp ≤ t}
  have hFR_mono : Monotone F_R := residualMaxCdf_monotone hn
  have hFR_meas : Measurable F_R := residualMaxCdf_measurable hn
  have hvar_eq : ∀ σ : ℝ, σ₀ ^ 2 + gaussNoisyMeanNoiseVar n σ = vX + σ ^ 2 := fun σ ↦ by
    simp only [vX, gaussMeanPredVar_def, gaussNoisyMeanNoiseVar_def]; ring
  set u : ℝ → ℝ → ℝ → ℝ := fun σ z w ↦
    (vX / (vX + σ ^ 2)) * (√(vX + σ ^ 2) * z) + √(vX * (1 - vX / (vX + σ ^ 2))) * w
  set inner : ℝ → ℝ → ℝ := fun σ z ↦ ∫ w, F_R (c_E - u σ z w) ∂(gaussianReal 0 1)
  have hinner_meas : ∀ σ : ℝ, Measurable (inner σ) := fun σ ↦ by
    have hjoint : Measurable (fun p : ℝ × ℝ ↦ F_R (c_E - u σ p.1 p.2)) :=
      hFR_meas.comp (measurable_const.sub (by simp only [u]; fun_prop))
    exact hjoint.stronglyMeasurable.integral_prod_right.measurable
  have hrewrite : ∀ σ : ℝ,
      eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
          (gaussNoisyMeanKernel n σ) (gaussPrior σ₀) =
        ∫ z, binaryBayesRiskFun (1 - inner σ z) ∂(gaussianReal 0 1) := fun σ ↦ by
    rw [gaussNoisyMean_eveMaxBayesRiskReal hn hσ₀ σ c_E]
    have hinner_eq : ∀ η : ℝ,
        ∫ x, F_R (c_E - x)
            ∂(gaussianReal ((vX / (vX + σ ^ 2)) * η)
              (NNReal.mk (vX * (1 - vX / (vX + σ ^ 2)))
                (gaussCondVar_nonneg hvX (sq_nonneg σ)))) =
          ∫ w, F_R (c_E - ((vX / (vX + σ ^ 2)) * η +
            √(vX * (1 - vX / (vX + σ ^ 2))) * w)) ∂(gaussianReal 0 1) := fun η ↦
      integral_gaussianReal_standardize _ (gaussCondVar_nonneg hvX (sq_nonneg σ))
        (f := fun x ↦ F_R (c_E - x)) (hFR_meas.comp (measurable_const.sub measurable_id))
    have houter_meas : Measurable (fun η : ℝ ↦ binaryBayesRiskFun
        (1 - ∫ w, F_R (c_E - ((vX / (vX + σ ^ 2)) * η +
          √(vX * (1 - vX / (vX + σ ^ 2))) * w)) ∂(gaussianReal 0 1))) := by
      refine continuous_binaryBayesRiskFun.measurable.comp (measurable_const.sub ?_)
      have hjoint : Measurable (fun p : ℝ × ℝ ↦ F_R (c_E - ((vX / (vX + σ ^ 2)) * p.1 +
          √(vX * (1 - vX / (vX + σ ^ 2))) * p.2))) :=
        hFR_meas.comp (measurable_const.sub (by fun_prop))
      exact hjoint.stronglyMeasurable.integral_prod_right.measurable
    have hcongr : ∫ η, binaryBayesRiskFun
          (1 - ∫ x, F_R (c_E - x)
              ∂(gaussianReal ((vX / (vX + σ ^ 2)) * η)
                (NNReal.mk (vX * (1 - vX / (vX + σ ^ 2)))
                  (gaussCondVar_nonneg hvX (sq_nonneg σ)))))
          ∂(gaussianReal 0 (NNReal.mk (σ₀ ^ 2 + gaussNoisyMeanNoiseVar n σ)
            (add_nonneg (sq_nonneg σ₀) (gaussNoisyMeanNoiseVar_pos hn σ).le))) =
        ∫ η, binaryBayesRiskFun
          (1 - ∫ w, F_R (c_E - ((vX / (vX + σ ^ 2)) * η +
            √(vX * (1 - vX / (vX + σ ^ 2))) * w)) ∂(gaussianReal 0 1))
          ∂(gaussianReal 0 (NNReal.mk (σ₀ ^ 2 + gaussNoisyMeanNoiseVar n σ)
            (add_nonneg (sq_nonneg σ₀) (gaussNoisyMeanNoiseVar_pos hn σ).le))) :=
      integral_congr_ae (ae_of_all _ fun η ↦ by dsimp only; rw [hinner_eq η])
    rw [hcongr, integral_gaussianReal_standardize 0
      (add_nonneg (sq_nonneg σ₀) (gaussNoisyMeanNoiseVar_pos hn σ).le) houter_meas]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [inner, u]
    rw [zero_add, hvar_eq σ]
  simp_rw [hrewrite]
  rw [gaussNull_eveMaxBayesRiskReal hn σ₀ c_E, ← integral_residualMaxCdf_eq_null hn hσ₀ c_E]
  set L : ℝ := ∫ w, F_R (c_E - √vX * w) ∂(gaussianReal 0 1)
  have hconst : binaryBayesRiskFun (1 - L) =
      ∫ _z, binaryBayesRiskFun (1 - L) ∂(gaussianReal 0 1) := by simp
  rw [hconst]
  have ha : Tendsto (fun σ : ℝ ↦ vX / (vX + σ ^ 2)) atTop (𝓝 0) :=
    tendsto_const_div_const_add_sq_zero vX vX
  have hsd : Tendsto (fun σ : ℝ ↦ √(vX * (1 - vX / (vX + σ ^ 2)))) atTop (𝓝 (√vX)) :=
    (Real.continuous_sqrt.tendsto vX).comp
      (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ha).const_mul vX)
  have hcoeff : Tendsto (fun σ : ℝ ↦ (vX / (vX + σ ^ 2)) * √(vX + σ ^ 2)) atTop (𝓝 0) := by
    have heq : ∀ σ : ℝ, (vX / (vX + σ ^ 2)) * √(vX + σ ^ 2) = vX / √(vX + σ ^ 2) := fun σ ↦ by
      have hp : 0 < vX + σ ^ 2 := by positivity
      have hsq : 0 < √(vX + σ ^ 2) := Real.sqrt_pos.mpr hp
      rw [div_mul_eq_mul_div, div_eq_div_iff hp.ne' hsq.ne', mul_assoc, Real.mul_self_sqrt hp.le]
    simp_rw [heq]
    exact tendsto_const_div_sqrt_const_add_sq_zero vX vX
  have hinner_bounds : ∀ σ z, 0 ≤ inner σ z ∧ inner σ z ≤ 1 := fun σ z ↦ by
    have hint : Integrable (fun w ↦ F_R (c_E - u σ z w)) (gaussianReal 0 1) :=
      Integrable.of_bound
        (hFR_meas.comp (measurable_const.sub (by simp only [u]; fun_prop))).aestronglyMeasurable 1
        (ae_of_all _ fun w ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_prob_le_one _)
    refine ⟨integral_nonneg fun w ↦ measureReal_nonneg, ?_⟩
    calc inner σ z ≤ ∫ _w, (1 : ℝ) ∂(gaussianReal 0 1) :=
          integral_mono hint (integrable_const 1) fun w ↦ measureReal_prob_le_one _
      _ = 1 := by simp
  have hae_cont : ∀ᵐ w ∂(gaussianReal 0 1), ContinuousAt F_R (c_E - √vX * w) := by
    set D : Set ℝ := {t : ℝ | ¬ ContinuousAt F_R t}
    have hD : D.Countable := hFR_mono.countable_not_continuousAt
    have hinj : Function.Injective (fun w : ℝ ↦ c_E - √vX * w) := fun w₁ w₂ h ↦
      mul_left_cancel₀ hsqvX.ne' (by linarith)
    have hpre : ((fun w : ℝ ↦ c_E - √vX * w) ⁻¹' D).Countable := hD.preimage hinj
    have hnull : gaussianReal 0 1 ((fun w : ℝ ↦ c_E - √vX * w) ⁻¹' D) = 0 :=
      gaussianReal_absolutelyContinuous 0 one_ne_zero (hpre.measure_zero volume)
    rw [ae_iff]
    exact hnull
  have hinner_tendsto : ∀ z : ℝ, Tendsto (fun σ ↦ inner σ z) atTop (𝓝 L) := fun z ↦ by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun σ ↦
        (hFR_meas.comp (measurable_const.sub (by simp only [u]; fun_prop))).aestronglyMeasurable
    · exact Eventually.of_forall fun σ ↦ ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_prob_le_one _
    · exact integrable_const _
    · filter_upwards [hae_cont] with w hw
      have hu_lim : Tendsto (fun σ ↦ c_E - u σ z w) atTop (𝓝 (c_E - √vX * w)) := by
        have h1 : Tendsto (fun σ ↦ (vX / (vX + σ ^ 2)) * (√(vX + σ ^ 2) * z)) atTop (𝓝 0) := by
          simp_rw [← mul_assoc]; simpa using hcoeff.mul_const z
        have h2 : Tendsto (fun σ ↦ u σ z w) atTop (𝓝 (√vX * w)) := by
          simpa [u] using h1.add (hsd.mul_const w)
        exact tendsto_const_nhds.sub h2
      exact hw.tendsto.comp hu_lim
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 / 2 : ℝ)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun σ ↦
      (continuous_binaryBayesRiskFun.measurable.comp
        (measurable_const.sub (hinner_meas σ))).aestronglyMeasurable
  · exact Eventually.of_forall fun σ ↦ ae_of_all _ fun z ↦
      norm_binaryBayesRiskFun_le_half (sub_nonneg.mpr (hinner_bounds σ z).2)
        (sub_le_self 1 (hinner_bounds σ z).1)
  · exact integrable_const _
  · exact ae_of_all _ fun z ↦
      continuous_binaryBayesRiskFun.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub (hinner_tendsto z))

/-- Noisy-mean release recovers the null-release Alice risk against the sample mean as
$\sigma \to \infty$ (`sections/gaussian_example_v5.tex:100, 194`, `supp_body.tex:1248-1250`). -/
theorem gaussNoisyMean_aliceMeanBayesRiskReal_tendsto_null {n : ℕ} (hn : 0 < n) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) (c_B c_E lam : ℝ) :
    Tendsto
      (fun σ ↦ aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussNoisyMeanKernel n σ) lam (gaussPrior σ₀))
      atTop
      (𝓝 (aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) lam (gaussPrior σ₀))) := by
  simp_rw [aliceBayesRiskReal_def]
  exact (gaussNoisyMean_bobBayesRiskReal_tendsto_null hn hσ₀ c_B).sub
    ((gaussNoisyMean_eveMeanBayesRiskReal_tendsto_null hn hσ₀ c_E).const_mul lam)

/-- Noisy-mean release recovers the null-release Alice risk against the sample maximum as
$\sigma \to \infty$ (`sections/gaussian_example_v5.tex:100, 194`, `supp_body.tex:1248-1250`). -/
theorem gaussNoisyMean_aliceMaxBayesRiskReal_tendsto_null {n : ℕ} (hn : 0 < n) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) (c_B c_E lam : ℝ) :
    Tendsto
      (fun σ ↦ aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (gaussNoisyMeanKernel n σ) lam (gaussPrior σ₀))
      atTop
      (𝓝 (aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) lam (gaussPrior σ₀))) := by
  simp_rw [aliceBayesRiskReal_def]
  exact (gaussNoisyMean_bobBayesRiskReal_tendsto_null hn hσ₀ c_B).sub
    ((gaussNoisyMean_eveMaxBayesRiskReal_tendsto_null hn hσ₀ c_E).const_mul lam)

end NoisyMeanLimits

section NoisyFullLimits

/-- Noisy-full release recovers the null-release Bob Bayes risk as $\sigma \to \infty$
(`sections/gaussian_example_v5.tex:100, 194`, `supp_body.tex:1248-1250`). -/
theorem gaussNoisyFull_bobBayesRiskReal_tendsto_null {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B : ℝ) :
    Tendsto
      (fun σ ↦ bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (gaussNoisyFullKernel n σ) (gaussPrior σ₀))
      atTop
      (𝓝 (bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀))) := by
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  simp_rw [gaussNoisyFull_bobBayesRiskReal_eq_noisyMean hn hσ₀ _ c_B]
  exact (gaussNoisyMean_bobBayesRiskReal_tendsto_null hn hσ₀ c_B).comp
    (tendsto_id.atTop_div_const hsq)

/-- Noisy-full release recovers the null-release Eve mean-adversary Bayes risk as
$\sigma \to \infty$ (`sections/gaussian_example_v5.tex:100, 194`, `supp_body.tex:1248-1250`). -/
theorem gaussNoisyFull_eveMeanBayesRiskReal_tendsto_null {n : ℕ} (hn : 0 < n) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) (c_E : ℝ) :
    Tendsto
      (fun σ ↦ eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussNoisyFullKernel n σ) (gaussPrior σ₀))
      atTop
      (𝓝 (eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀))) := by
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hev : (fun σ ↦ eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussNoisyFullKernel n σ) (gaussPrior σ₀)) =ᶠ[atTop]
      fun σ ↦ eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussNoisyMeanKernel n (σ / √(n : ℝ))) (gaussPrior σ₀) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with σ hσ
    exact gaussNoisyFull_eveMeanBayesRiskReal_eq_noisyMean hn hσ₀ hσ c_E
  rw [tendsto_congr' hev]
  exact (gaussNoisyMean_eveMeanBayesRiskReal_tendsto_null hn hσ₀ c_E).comp
    (tendsto_id.atTop_div_const hsq)

/-- Noisy-full release recovers the null-release Alice risk against the sample mean as
$\sigma \to \infty$ (`sections/gaussian_example_v5.tex:100, 194`, `supp_body.tex:1248-1250`). -/
theorem gaussNoisyFull_aliceMeanBayesRiskReal_tendsto_null {n : ℕ} (hn : 0 < n) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) (c_B c_E lam : ℝ) :
    Tendsto
      (fun σ ↦ aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussNoisyFullKernel n σ) lam (gaussPrior σ₀))
      atTop
      (𝓝 (aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) lam (gaussPrior σ₀))) := by
  simp_rw [aliceBayesRiskReal_def]
  exact (gaussNoisyFull_bobBayesRiskReal_tendsto_null hn hσ₀ c_B).sub
    ((gaussNoisyFull_eveMeanBayesRiskReal_tendsto_null hn hσ₀ c_E).const_mul lam)

/-- Noisy-full release recovers the null-release Eve maximum-adversary Bayes risk as
$\sigma \to \infty$ (`sections/gaussian_example_v5.tex:100, 194`, `supp_body.tex:1248-1250`). -/
theorem gaussNoisyFull_eveMaxBayesRiskReal_tendsto_null {n : ℕ} (hn : 0 < n) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) (c_E : ℝ) :
    Tendsto
      (fun σ ↦ eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (gaussNoisyFullKernel n σ) (gaussPrior σ₀))
      atTop
      (𝓝 (eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set μProd : Measure (ℝ × EuclideanSpace ℝ (Fin n)) := (gaussPrior σ₀).prod (gaussDataKernel n 0)
  set yMap : ℝ → ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun σ p ↦ WithLp.toLp 2 fun i : Fin n ↦ p.1 + √(1 + σ ^ 2) * p.2 i
  set θMap : ℝ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun σ p u ↦ gaussPostMeanNoisyFull n σ₀ σ (sampleMean (yMap σ p).ofLp) +
      √(gaussPostVarNoisyFull n σ₀ σ) * u
  set prodCdf : ℝ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun σ p u ↦ ∏ i : Fin n, cdf (gaussianReal 0 1)
      ((c_E - (yMap σ p i + (σ ^ 2 / (1 + σ ^ 2)) * (θMap σ p u - yMap σ p i))) /
        √(σ ^ 2 / (1 + σ ^ 2)))
  set inner : ℝ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun σ p ↦ ∫ u, prodCdf σ p u ∂(gaussianReal 0 1)
  have hprod_meas : ∀ σ : ℝ,
      Measurable (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ ↦ prodCdf σ q.1 q.2) := fun σ ↦ by
    refine Finset.measurable_prod Finset.univ fun i _ ↦
      continuous_cdf_gaussianReal_zero_one.measurable.comp ?_
    have hsm : Measurable (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ ↦
        sampleMean (yMap σ q.1).ofLp) :=
      (measurable_sampleMean_euclidean n).comp (by simp only [yMap]; fun_prop)
    have hθm : Measurable (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ ↦ θMap σ q.1 q.2) := by
      simp only [θMap, gaussPostMeanNoisyFull_def]; fun_prop
    have hym : Measurable (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ ↦ yMap σ q.1 i) := by
      simp only [yMap]; fun_prop
    fun_prop
  have hinner_meas : ∀ σ : ℝ, Measurable (inner σ) := fun σ ↦
    (hprod_meas σ).stronglyMeasurable.integral_prod_right.measurable
  have hprod_bounds : ∀ σ p u, 0 ≤ prodCdf σ p u ∧ prodCdf σ p u ≤ 1 := fun σ p u ↦
    Finset.prod_induction _ (fun x : ℝ ↦ 0 ≤ x ∧ x ≤ 1)
      (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1, by nlinarith⟩)
      ⟨zero_le_one, le_rfl⟩ (fun _ _ ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
  have hinner_bounds : ∀ σ p, 0 ≤ inner σ p ∧ inner σ p ≤ 1 := fun σ p ↦ by
    have hint : Integrable (fun u ↦ prodCdf σ p u) (gaussianReal 0 1) :=
      Integrable.of_bound
        ((hprod_meas σ).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
        (ae_of_all _ fun u ↦ by
          rw [Real.norm_of_nonneg (hprod_bounds σ p u).1]; exact (hprod_bounds σ p u).2)
    refine ⟨integral_nonneg fun u ↦ (hprod_bounds σ p u).1, ?_⟩
    calc inner σ p ≤ ∫ _u, (1 : ℝ) ∂(gaussianReal 0 1) :=
          integral_mono hint (integrable_const 1) fun u ↦ (hprod_bounds σ p u).2
      _ = 1 := by simp
  have hev : (fun σ ↦ eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (gaussNoisyFullKernel n σ) (gaussPrior σ₀)) =ᶠ[atTop]
      fun σ ↦ ∫ p, binaryBayesRiskFun (1 - inner σ p) ∂μProd := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
    rw [gaussNoisyFull_eveMaxBayesRiskReal hn hσ₀ hσ c_E,
      gaussNoisyFull_marginal_eq_map_prod n σ₀ σ]
    have houter_meas : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
        binaryBayesRiskFun (1 - ∫ θ, (∏ i : Fin n, cdf (gaussianReal 0 1)
          ((c_E - (y i + (σ ^ 2 / (1 + σ ^ 2)) * (θ - y i))) / √(σ ^ 2 / (1 + σ ^ 2))))
          ∂(gaussianReal (gaussPostMeanNoisyFull n σ₀ σ (sampleMean y.ofLp))
            (NNReal.mk (gaussPostVarNoisyFull n σ₀ σ)
              (gaussPostVarNoisyFull_pos hn hσ₀ σ).le)))) := by
      have hstd : ∀ y : EuclideanSpace ℝ (Fin n),
          ∫ θ, (∏ i : Fin n, cdf (gaussianReal 0 1)
              ((c_E - (y i + (σ ^ 2 / (1 + σ ^ 2)) * (θ - y i))) / √(σ ^ 2 / (1 + σ ^ 2))))
            ∂(gaussianReal (gaussPostMeanNoisyFull n σ₀ σ (sampleMean y.ofLp))
              (NNReal.mk (gaussPostVarNoisyFull n σ₀ σ)
                (gaussPostVarNoisyFull_pos hn hσ₀ σ).le)) =
          ∫ u, (∏ i : Fin n, cdf (gaussianReal 0 1)
              ((c_E - (y i + (σ ^ 2 / (1 + σ ^ 2)) *
                ((gaussPostMeanNoisyFull n σ₀ σ (sampleMean y.ofLp) +
                  √(gaussPostVarNoisyFull n σ₀ σ) * u) - y i))) / √(σ ^ 2 / (1 + σ ^ 2))))
            ∂(gaussianReal 0 1) := fun y ↦
        integral_gaussianReal_standardize _ (gaussPostVarNoisyFull_pos hn hσ₀ σ).le
          (Finset.measurable_prod Finset.univ fun i _ ↦
            continuous_cdf_gaussianReal_zero_one.measurable.comp (by fun_prop))
      simp_rw [hstd]
      refine continuous_binaryBayesRiskFun.measurable.comp (measurable_const.sub ?_)
      have hj : Measurable (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
          ∏ i : Fin n, cdf (gaussianReal 0 1)
            ((c_E - (q.1 i + (σ ^ 2 / (1 + σ ^ 2)) *
              ((gaussPostMeanNoisyFull n σ₀ σ (sampleMean q.1.ofLp) +
                √(gaussPostVarNoisyFull n σ₀ σ) * q.2) - q.1 i))) / √(σ ^ 2 / (1 + σ ^ 2)))) := by
        refine Finset.measurable_prod Finset.univ fun i _ ↦
          continuous_cdf_gaussianReal_zero_one.measurable.comp ?_
        have hsm : Measurable (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ sampleMean q.1.ofLp) :=
          (measurable_sampleMean_euclidean n).comp measurable_fst
        simp only [gaussPostMeanNoisyFull_def]; fun_prop
      exact hj.stronglyMeasurable.integral_prod_right.measurable
    rw [integral_map (by simp only [yMap]; fun_prop : Measurable (yMap σ)).aemeasurable
      houter_meas.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    congr 2
    exact integral_gaussianReal_standardize _ (gaussPostVarNoisyFull_pos hn hσ₀ σ).le
      (Finset.measurable_prod Finset.univ fun i _ ↦
        continuous_cdf_gaussianReal_zero_one.measurable.comp (by fun_prop))
  rw [tendsto_congr' hev, gaussNull_eveMaxBayesRiskReal hn σ₀ c_E]
  have hprior_std : ∫ θ, (cdf (gaussianReal 0 1) (c_E - θ)) ^ n ∂(gaussPrior σ₀) =
      ∫ u, (cdf (gaussianReal 0 1) (c_E - σ₀ * u)) ^ n ∂(gaussianReal 0 1) := by
    rw [gaussPrior_def]
    have hstd := integral_gaussianReal_standardize 0 (sq_nonneg σ₀)
      (f := fun θ : ℝ ↦ (cdf (gaussianReal 0 1) (c_E - θ)) ^ n)
      ((continuous_cdf_gaussianReal_zero_one.comp (by fun_prop)).pow n).measurable
    rw [hstd]; simp only [zero_add, Real.sqrt_sq hσ₀.le]
  rw [hprior_std]
  set L : ℝ := ∫ u, (cdf (gaussianReal 0 1) (c_E - σ₀ * u)) ^ n ∂(gaussianReal 0 1)
  have hconst : binaryBayesRiskFun (1 - L) = ∫ _p, binaryBayesRiskFun (1 - L) ∂μProd := by simp
  rw [hconst]
  have hvpost : Tendsto (fun σ : ℝ ↦ gaussPostVarNoisyFull n σ₀ σ) atTop (𝓝 (σ₀ ^ 2)) := by
    simp_rw [gaussPostVarNoisyFull_def]
    have h1 : Tendsto (fun σ : ℝ ↦ σ₀⁻¹ ^ 2 + (n : ℝ) / (1 + σ ^ 2)) atTop (𝓝 (σ₀⁻¹ ^ 2 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_const_add_sq_zero (n : ℝ) 1)
    have h2 : (σ₀⁻¹ ^ 2 + (0 : ℝ))⁻¹ = σ₀ ^ 2 := by rw [add_zero, inv_pow, inv_inv]
    rw [← h2]; exact h1.inv₀ (by positivity)
  have hsqrt_vpost : Tendsto (fun σ : ℝ ↦ √(gaussPostVarNoisyFull n σ₀ σ)) atTop (𝓝 σ₀) := by
    simpa [Function.comp_def, Real.sqrt_sq hσ₀.le] using
      (Real.continuous_sqrt.tendsto (σ₀ ^ 2)).comp hvpost
  have hs2 : Tendsto (fun σ : ℝ ↦ σ ^ 2 / (1 + σ ^ 2)) atTop (𝓝 1) := by
    have heq : ∀ σ : ℝ, σ ^ 2 / (1 + σ ^ 2) = 1 - 1 / (1 + σ ^ 2) := fun σ ↦ by
      have hp : (1 : ℝ) + σ ^ 2 ≠ 0 := by positivity
      field_simp [hp]; ring
    simp_rw [heq]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_const_add_sq_zero 1 1)
  have hs : Tendsto (fun σ : ℝ ↦ √(σ ^ 2 / (1 + σ ^ 2))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp hs2
  have hinner_tendsto : ∀ p : ℝ × EuclideanSpace ℝ (Fin n),
      Tendsto (fun σ ↦ inner σ p) atTop (𝓝 L) := fun p ↦ by
    have hybar : ∀ σ : ℝ, sampleMean (yMap σ p).ofLp = p.1 + √(1 + σ ^ 2) * sampleMean p.2.ofLp :=
      fun σ ↦ by
        simp only [yMap, sampleMean_apply, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        field_simp [hn_pos.ne']
    have hpost_mean : Tendsto
        (fun σ : ℝ ↦ gaussPostMeanNoisyFull n σ₀ σ (sampleMean (yMap σ p).ofLp)) atTop (𝓝 0) := by
      have heq : ∀ σ : ℝ, gaussPostMeanNoisyFull n σ₀ σ (sampleMean (yMap σ p).ofLp) =
          gaussPostVarNoisyFull n σ₀ σ *
            ((n : ℝ) * p.1 / (1 + σ ^ 2) +
              (n : ℝ) * sampleMean p.2.ofLp / √(1 + σ ^ 2)) := fun σ ↦ by
        have hp : 0 < 1 + σ ^ 2 := by positivity
        have hsq : 0 < √(1 + σ ^ 2) := Real.sqrt_pos.mpr hp
        rw [gaussPostMeanNoisyFull_def, hybar σ]
        have hmul : (n : ℝ) / (1 + σ ^ 2) * (p.1 + √(1 + σ ^ 2) * sampleMean p.2.ofLp) =
            (n : ℝ) * p.1 / (1 + σ ^ 2) + (n : ℝ) * sampleMean p.2.ofLp / √(1 + σ ^ 2) := by
          rw [mul_add, div_mul_eq_mul_div, ← mul_assoc, div_mul_eq_mul_div]
          congr 1
          rw [div_mul_eq_mul_div, div_eq_div_iff hp.ne' hsq.ne']
          calc (n : ℝ) * √(1 + σ ^ 2) * sampleMean p.2.ofLp * √(1 + σ ^ 2)
              = (n : ℝ) * sampleMean p.2.ofLp * (√(1 + σ ^ 2) * √(1 + σ ^ 2)) := by ring
            _ = (n : ℝ) * sampleMean p.2.ofLp * (1 + σ ^ 2) := by rw [Real.mul_self_sqrt hp.le]
        rw [mul_assoc, hmul]
      simp_rw [heq]
      have hterm1 := tendsto_const_div_const_add_sq_zero ((n : ℝ) * p.1) 1
      have hterm2 := tendsto_const_div_sqrt_const_add_sq_zero ((n : ℝ) * sampleMean p.2.ofLp) 1
      simpa using hvpost.mul (hterm1.add hterm2)
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun σ ↦
        ((hprod_meas σ).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · exact Eventually.of_forall fun σ ↦ ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (hprod_bounds σ p u).1]; exact (hprod_bounds σ p u).2
    · exact integrable_const _
    · refine ae_of_all _ fun u ↦ ?_
      have hθ : Tendsto (fun σ : ℝ ↦ θMap σ p u) atTop (𝓝 (σ₀ * u)) := by
        simpa [θMap] using hpost_mean.add (hsqrt_vpost.mul_const u)
      have hfac : ∀ i : Fin n, Tendsto (fun σ : ℝ ↦ cdf (gaussianReal 0 1)
          ((c_E - (yMap σ p i + (σ ^ 2 / (1 + σ ^ 2)) * (θMap σ p u - yMap σ p i))) /
            √(σ ^ 2 / (1 + σ ^ 2)))) atTop (𝓝 (cdf (gaussianReal 0 1) (c_E - σ₀ * u))) :=
        fun i ↦ by
          have hμ : Tendsto (fun σ : ℝ ↦
              yMap σ p i + (σ ^ 2 / (1 + σ ^ 2)) * (θMap σ p u - yMap σ p i))
              atTop (𝓝 (σ₀ * u)) := by
            have heq : ∀ σ : ℝ,
                yMap σ p i + (σ ^ 2 / (1 + σ ^ 2)) * (θMap σ p u - yMap σ p i) =
                  p.1 / (1 + σ ^ 2) + p.2 i / √(1 + σ ^ 2) +
                    (σ ^ 2 / (1 + σ ^ 2)) * θMap σ p u := fun σ ↦ by
              have hp : 0 < 1 + σ ^ 2 := by positivity
              have hsq : 0 < √(1 + σ ^ 2) := Real.sqrt_pos.mpr hp
              have hyi : yMap σ p i = p.1 + √(1 + σ ^ 2) * p.2 i := rfl
              rw [hyi]
              have hdiv : (p.1 + √(1 + σ ^ 2) * p.2 i) / (1 + σ ^ 2) =
                  p.1 / (1 + σ ^ 2) + p.2 i / √(1 + σ ^ 2) := by
                rw [add_div]; congr 1
                rw [div_eq_div_iff hp.ne' hsq.ne']
                calc √(1 + σ ^ 2) * p.2 i * √(1 + σ ^ 2)
                    = p.2 i * (√(1 + σ ^ 2) * √(1 + σ ^ 2)) := by ring
                  _ = p.2 i * (1 + σ ^ 2) := by rw [Real.mul_self_sqrt hp.le]
              rw [← hdiv]; field_simp [hp.ne']; ring
            simp_rw [heq]
            have h1 := tendsto_const_div_const_add_sq_zero p.1 1
            have h2 := tendsto_const_div_sqrt_const_add_sq_zero (p.2 i) 1
            simpa using (h1.add h2).add (hs2.mul hθ)
          have harg : Tendsto (fun σ : ℝ ↦
              (c_E - (yMap σ p i + (σ ^ 2 / (1 + σ ^ 2)) * (θMap σ p u - yMap σ p i))) /
                √(σ ^ 2 / (1 + σ ^ 2))) atTop (𝓝 (c_E - σ₀ * u)) := by
            have h := ((tendsto_const_nhds (x := c_E)).sub hμ).div hs one_ne_zero
            rw [div_one] at h
            exact h
          exact continuous_cdf_gaussianReal_zero_one.continuousAt.tendsto.comp harg
      have hprod_lim : ∀ s : Finset (Fin n),
          Tendsto (fun σ : ℝ ↦ ∏ i ∈ s, cdf (gaussianReal 0 1)
            ((c_E - (yMap σ p i + (σ ^ 2 / (1 + σ ^ 2)) * (θMap σ p u - yMap σ p i))) /
              √(σ ^ 2 / (1 + σ ^ 2)))) atTop
            (𝓝 (∏ _i ∈ s, cdf (gaussianReal 0 1) (c_E - σ₀ * u))) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a t ha ih =>
          simp_rw [Finset.prod_cons]
          exact (hfac a).mul ih
      simpa [prodCdf] using hprod_lim Finset.univ
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 / 2 : ℝ)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun σ ↦
      (continuous_binaryBayesRiskFun.measurable.comp
        (measurable_const.sub (hinner_meas σ))).aestronglyMeasurable
  · exact Eventually.of_forall fun σ ↦ ae_of_all _ fun p ↦
      norm_binaryBayesRiskFun_le_half (sub_nonneg.mpr (hinner_bounds σ p).2)
        (sub_le_self 1 (hinner_bounds σ p).1)
  · exact integrable_const _
  · exact ae_of_all _ fun p ↦
      continuous_binaryBayesRiskFun.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub (hinner_tendsto p))

/-- Noisy-full release recovers the null-release Alice risk against the sample maximum as
$\sigma \to \infty$ (`sections/gaussian_example_v5.tex:100, 194`, `supp_body.tex:1248-1250`). -/
theorem gaussNoisyFull_aliceMaxBayesRiskReal_tendsto_null {n : ℕ} (hn : 0 < n) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) (c_B c_E lam : ℝ) :
    Tendsto
      (fun σ ↦ aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (gaussNoisyFullKernel n σ) lam (gaussPrior σ₀))
      atTop
      (𝓝 (aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) lam (gaussPrior σ₀))) := by
  simp_rw [aliceBayesRiskReal_def]
  exact (gaussNoisyFull_bobBayesRiskReal_tendsto_null hn hσ₀ c_B).sub
    ((gaussNoisyFull_eveMaxBayesRiskReal_tendsto_null hn hσ₀ c_E).const_mul lam)

end NoisyFullLimits

/-! ### Part 2: Strict Max-Adversary Separation at $\sigma = 0$ and $\tau = 1 / 2$ for $n \ge 2$
(`sections/gaussian_example_v5.tex:178, 194, 199, 242`) -/

section StrictMaxSeparation

/-- For $n \ge 2$ and every $t > 0$, the centered Gaussian residual maximum satisfies
$0 < \mathbb{P}(\max_{1 \le i \le n} R_i \le t) < 1$. -/
theorem gaussResidualLaw_real_max_le_mem_Ioo {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) :
    (gaussResidualLaw n).real
        {r | Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ r.ofLp ≤ t} ∈
      Set.Ioo (0 : ℝ) 1 := by
  have hn0 : 0 < n := by omega
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  constructor
  · rw [gaussResidualLaw_eq_map_pi hn0,
      map_measureReal_apply (by simp only [centerVec_def, sampleMean_def]; fun_prop)
        (measurableSet_le (measurable_finMax_lp hn0) measurable_const)]
    set B : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Set.Ioo (-(t / 2)) (t / 2)
    have hsub : B ⊆ (fun x : Fin n → ℝ ↦ WithLp.toLp 2 (centerVec x)) ⁻¹'
        {r | Finset.univ.sup' ⟨⟨0, hn0⟩, Finset.mem_univ _⟩ r.ofLp ≤ t} := by
      intro x hx
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, finMax_le_iff hn0]
      intro i
      have hxi : x i < t / 2 := (hx i (Set.mem_univ i)).2
      have hsum : (n : ℝ) * (-(t / 2)) < ∑ j : Fin n, x j := by
        calc (n : ℝ) * (-(t / 2))
            = ∑ _j : Fin n, -(t / 2) := by simp
          _ < ∑ j : Fin n, x j :=
            Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn0⟩, Finset.mem_univ _⟩ fun j _ ↦
              (hx j (Set.mem_univ j)).1
      have hmean : -(t / 2) < sampleMean x := by
        rw [sampleMean_apply, Fintype.card_fin, lt_div_iff₀ hn_pos]; linarith
      rw [centerVec_apply]; linarith
    have hB_pos : 0 < (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real B := by
      rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
      refine Finset.prod_pos fun _ _ ↦ ?_
      rw [← measureReal_def, measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
        (by linarith : -(t / 2) ≤ t / 2) Set.Subset.rfl Set.Ioo_subset_Icc_self]
      simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one]
      exact sub_pos.mpr (strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith))
    exact hB_pos.trans_le (measureReal_mono hsub)
  · obtain ⟨_, _, hC_psd⟩ := centeringMatrix_idemp_and_psd hn0
    set C : Matrix (Fin n) (Fin n) ℝ :=
      (1 : Matrix (Fin n) (Fin n) ℝ) - (1 / (n : ℝ)) • Matrix.of fun _ _ ↦ (1 : ℝ)
    set i0 : Fin n := ⟨0, hn0⟩
    have hdiag : 0 < C i0 i0 := by
      have hdiv : 1 / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by linarith)
      simp only [C, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, mul_one]
      linarith
    have hv_ne : (C i0 i0).toNNReal ≠ 0 := fun h ↦ by
      have := congrArg NNReal.toReal h
      rw [Real.coe_toNNReal _ hdiag.le, NNReal.coe_zero] at this
      exact hdiag.ne' this
    have hsub : {r : EuclideanSpace ℝ (Fin n) |
          Finset.univ.sup' ⟨i0, Finset.mem_univ _⟩ r.ofLp ≤ t} ⊆
        (fun r : EuclideanSpace ℝ (Fin n) ↦ r i0) ⁻¹' Set.Iic t := fun r hr ↦
      (Finset.le_sup' r.ofLp (Finset.mem_univ i0)).trans hr
    calc (gaussResidualLaw n).real
          {r | Finset.univ.sup' ⟨i0, Finset.mem_univ _⟩ r.ofLp ≤ t}
        ≤ (gaussResidualLaw n).real
          ((fun r : EuclideanSpace ℝ (Fin n) ↦ r i0) ⁻¹' Set.Iic t) := measureReal_mono hsub
      _ = ((gaussResidualLaw n).map (fun r : EuclideanSpace ℝ (Fin n) ↦ r i0)).real
          (Set.Iic t) :=
        (map_measureReal_apply (by fun_prop) measurableSet_Iic).symm
      _ = (gaussianReal 0 (C i0 i0).toNNReal).real (Set.Iic t) := by
        rw [gaussResidualLaw_def,
          (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin n)))
            hC_psd (i := i0)).map_eq]
        simp
      _ = cdf (gaussianReal 0 (C i0 i0).toNNReal) t := (cdf_eq_real _ t).symm
      _ < 1 := cdf_gaussianReal_lt_one 0 hv_ne t

/-- Strict positive privacy risk under noiseless mean release for $n \ge 2$
(`sections/gaussian_example_v5.tex:178, 194`):
$R_E^{\max}(\pi, q_0^{\mathrm{mean}}) > 0$. -/
theorem gaussNoisyMean_zero_eveMaxBayesRiskReal_pos {n : ℕ} (hn : 2 ≤ n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_E : ℝ) :
    0 < eveBayesRiskReal (gaussEveMaxLoss (by omega) c_E) (gaussDataKernel n)
        (gaussNoisyMeanKernel n 0) (gaussPrior σ₀) := by
  have hn0 : 0 < n := by omega
  set vX := gaussMeanPredVar n σ₀
  have hvX : 0 < vX := gaussMeanPredVar_pos hn0 σ₀
  set F_R : ℝ → ℝ := fun t ↦ (gaussResidualLaw n).real
    {r | Finset.univ.sup' ⟨⟨0, hn0⟩, Finset.mem_univ _⟩ r.ofLp ≤ t}
  set μ : Measure ℝ := gaussianReal 0 (NNReal.mk (σ₀ ^ 2 + gaussNoisyMeanNoiseVar n 0)
    (add_nonneg (sq_nonneg σ₀) (gaussNoisyMeanNoiseVar_pos hn0 0).le))
  rw [gaussNoisyMean_eveMaxBayesRiskReal hn0 hσ₀ 0 c_E]
  have hdir : ∀ η : ℝ,
      ∫ u, F_R (c_E - u)
          ∂(gaussianReal ((vX / (vX + (0 : ℝ) ^ 2)) * η)
            (NNReal.mk (vX * (1 - vX / (vX + (0 : ℝ) ^ 2)))
              (gaussCondVar_nonneg hvX (sq_nonneg 0)))) = F_R (c_E - η) := fun η ↦ by
    have hm : (vX / (vX + (0 : ℝ) ^ 2)) * η = η := by simp [div_self hvX.ne']
    have hv : NNReal.mk (vX * (1 - vX / (vX + (0 : ℝ) ^ 2)))
        (gaussCondVar_nonneg hvX (sq_nonneg 0)) = 0 := by
      apply NNReal.coe_injective; simp [div_self hvX.ne']
    rw [hm, hv, gaussianReal_zero_var, integral_dirac]
  have hcongr : ∫ η, binaryBayesRiskFun
        (1 - ∫ u, F_R (c_E - u)
            ∂(gaussianReal ((vX / (vX + (0 : ℝ) ^ 2)) * η)
              (NNReal.mk (vX * (1 - vX / (vX + (0 : ℝ) ^ 2)))
                (gaussCondVar_nonneg hvX (sq_nonneg 0))))) ∂μ =
      ∫ η, binaryBayesRiskFun (1 - F_R (c_E - η)) ∂μ :=
    integral_congr_ae (ae_of_all _ fun η ↦ by dsimp only; rw [hdir η])
  rw [hcongr]
  set f : ℝ → ℝ := fun η ↦ binaryBayesRiskFun (1 - F_R (c_E - η))
  have hf_nn : 0 ≤ f := fun η ↦
    binaryBayesRiskFun_nonneg (sub_nonneg.mpr (measureReal_prob_le_one _))
      (sub_le_self 1 measureReal_nonneg)
  have hf_meas : Measurable f :=
    continuous_binaryBayesRiskFun.measurable.comp
      (measurable_const.sub ((residualMaxCdf_measurable hn0).comp
        (measurable_const.sub measurable_id)))
  have hf_int : Integrable f μ := Integrable.of_bound hf_meas.aestronglyMeasurable (1 / 2)
    (ae_of_all _ fun η ↦ norm_binaryBayesRiskFun_le_half
      (sub_nonneg.mpr (measureReal_prob_le_one _)) (sub_le_self 1 measureReal_nonneg))
  have hsub : Set.Iic (c_E - 1) ⊆ Function.support f := fun η hη ↦ by
    have ht : 0 < c_E - η := by
      have : η ≤ c_E - 1 := hη
      linarith
    have hmem := gaussResidualLaw_real_max_le_mem_Ioo hn ht
    have hpos : 0 < f η := by
      rw [show f η = min (1 - F_R (c_E - η)) (1 - (1 - F_R (c_E - η))) from
        binaryBayesRiskFun_def _]
      exact lt_min (sub_pos.mpr hmem.2) (by linarith [hmem.1])
    exact hpos.ne'
  have hv_ne : NNReal.mk (σ₀ ^ 2 + gaussNoisyMeanNoiseVar n 0)
      (add_nonneg (sq_nonneg σ₀) (gaussNoisyMeanNoiseVar_pos hn0 0).le) ≠ 0 := fun h ↦ by
    have := congrArg NNReal.toReal h
    have hpos : 0 < σ₀ ^ 2 + gaussNoisyMeanNoiseVar n 0 :=
      add_pos (sq_pos_of_pos hσ₀) (gaussNoisyMeanNoiseVar_pos hn0 0)
    exact hpos.ne' this
  have hmeas_pos : 0 < μ (Set.Iic (c_E - 1)) := by
    have hreal : 0 < μ.real (Set.Iic (c_E - 1)) := by
      rw [← cdf_eq_real]; exact cdf_gaussianReal_pos 0 hv_ne (c_E - 1)
    exact pos_iff_ne_zero.mpr fun h0 ↦ by simp [measureReal_def, h0] at hreal
  exact (integral_pos_iff_support_of_nonneg hf_nn hf_int).mpr
    (hmeas_pos.trans_le (measure_mono hsub))

/-- Strict Alice dominance of noiseless mean release over full release against the sample maximum
for $n \ge 2$ and $\lambda > 0$ (`sections/gaussian_example_v5.tex:178, 194, 242`):
$R_A(\pi, q_0^{\mathrm{mean}}) < R_A(\pi, q^{\mathrm{full}})$. -/
theorem gaussNoisyMean_zero_strict_dominates_full_max {n : ℕ} (hn : 2 ≤ n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B c_E : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMaxLoss (by omega) c_E) (gaussDataKernel n)
        (gaussNoisyMeanKernel n 0) lam (gaussPrior σ₀) <
      aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMaxLoss (by omega) c_E) (gaussDataKernel n)
        (fullRelease (EuclideanSpace ℝ (Fin n))) lam (gaussPrior σ₀) := by
  have hn0 : 0 < n := by omega
  have hbob := (gaussNoisyMean_zero_dominates_full_max hn0 σ₀ c_B c_E hlam.le).1
  have heve_pos := gaussNoisyMean_zero_eveMaxBayesRiskReal_pos hn hσ₀ c_E
  rw [aliceBayesRiskReal_def, aliceBayesRiskReal_def, hbob,
    gaussFull_eveMaxBayesRiskReal hn0 σ₀ c_E]
  nlinarith

/-- Strict positive privacy risk under the $\tau = 1 / 2$ one-bit release against the sample
maximum for $n \ge 2$ (`sections/gaussian_example_v5.tex:178, 199, 242`):
$R_E^{\max}(\pi, q_{1/2}^{1\mathrm{bit}}) > 0$. -/
theorem gaussOneBit_half_eveMaxBayesRiskReal_pos {n : ℕ} (hn : 2 ≤ n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B c_E : ℝ) :
    0 < eveBayesRiskReal (gaussEveMaxLoss (by omega) c_E) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ c_B (1 / 2)) (gaussPrior σ₀) := by
  have hn0 : 0 < n := by omega
  have hmeas_g : Measurable (fun xbar : ℝ ↦
      decide ((1 / 2 : ℝ) < gaussFullBobSuccessProb n σ₀ c_B xbar)) :=
    measurable_decide_lt (continuous_gaussFullBobSuccessProb n σ₀ c_B).measurable (1 / 2)
  have hfac : gaussOneBitKernel n σ₀ c_B (1 / 2) =
      Kernel.deterministic
        (fun xbar : ℝ ↦ decide ((1 / 2 : ℝ) < gaussFullBobSuccessProb n σ₀ c_B xbar))
        hmeas_g ∘ₖ gaussNoisyMeanKernel n 0 := by
    ext x s hs
    rw [gaussNoisyMeanKernel_zero, Kernel.comp_apply' _ _ _ hs, Kernel.deterministic_apply,
      lintegral_dirac, Kernel.deterministic_apply, gaussOneBitKernel_apply]
  have hB : IsBlackwellSufficient (gaussNoisyMeanKernel n 0)
      (gaussOneBitKernel n σ₀ c_B (1 / 2)) :=
    isBlackwellSufficient_iff.mpr ⟨_, inferInstance, hfac⟩
  exact (gaussNoisyMean_zero_eveMaxBayesRiskReal_pos hn hσ₀ c_E).trans_le
    (eveBayesRiskReal_mono_of_blackwell (gaussEveMaxLoss hn0 c_E) (gaussDataKernel n)
      hB (gaussPrior σ₀) (gaussEveMaxLoss_le_one hn0 c_E))

/-- Strict Alice dominance of the $\tau = 1 / 2$ one-bit release over full release against the
sample maximum for $n \ge 2$ and $\lambda > 0$
(`sections/gaussian_example_v5.tex:178, 199, 242`):
$R_A(\pi, q_{1/2}^{1\mathrm{bit}}) < R_A(\pi, q^{\mathrm{full}})$. -/
theorem gaussOneBit_half_strict_dominates_full_max {n : ℕ} (hn : 2 ≤ n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B c_E : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMaxLoss (by omega) c_E) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ c_B (1 / 2)) lam (gaussPrior σ₀) <
      aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMaxLoss (by omega) c_E) (gaussDataKernel n)
        (fullRelease (EuclideanSpace ℝ (Fin n))) lam (gaussPrior σ₀) := by
  have hn0 : 0 < n := by omega
  have hbob := (gaussOneBit_half_dominates_full_max hn0 hσ₀ c_B c_E hlam.le).1
  have heve_pos := gaussOneBit_half_eveMaxBayesRiskReal_pos hn hσ₀ c_B c_E
  rw [aliceBayesRiskReal_def, aliceBayesRiskReal_def, hbob,
    gaussFull_eveMaxBayesRiskReal hn0 σ₀ c_E]
  nlinarith

end StrictMaxSeparation

end Papers.arxiv_2603_04199
