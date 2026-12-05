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

public import Papers.arxiv_2603_04199.GaussianConjugate

import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Bayesian Adversarial Privacy: Gaussian Benchmark Cases 1–4

Formalizes Supplementary Material Sections S2–S5 (Cases 1–4: full, null, noisy-full, and
noisy-mean releases), the Section 5 noisy-full vs. noisy-mean equivalence, Blackwell noise
monotonicity, $\sigma = 0$ noisy-mean dominance over full release, correlated prior predictive
covariance in Case 3, and non-equivalence/overestimation of the naive $\theta \mid \eta$
marginalisation in Case 4 of `arXiv:2603.04199v2` (`supp_body.tex:109-647`,
`sections/gaussian_example_v5.tex:100, 123, 194`, `sections/agents_v5.tex:280-281`), under
standard Lean axioms.

## Main declarations

- Section S2 (Case 1: Full release): `gaussFull_bobBayesRiskReal`,
  `gaussFull_bobBayesRiskReal_compl`, `gaussFull_eveMeanBayesRiskReal`,
  `gaussFull_eveMaxBayesRiskReal`, `gaussFull_aliceMeanBayesRiskReal`,
  `gaussFull_aliceMaxBayesRiskReal`.
- Section S3 (Case 2: Null release): `gaussNull_bobBayesRiskReal`, `gaussNull_eveMeanBayesRiskReal`,
  `gaussDataKernel_real_max_le`, `gaussNull_eveMaxBayesRiskReal`.
- Section S4 (Case 3: Noisy full release): `gaussNoisyFull_bobBayesRiskReal`,
  `gaussNoisyFull_dataPosterior_map_sampleMean`, `gaussNoisyFull_eveMeanBayesRiskReal`,
  `gaussNoisyFull_zero_eveMeanBayesRiskReal`, `gaussNoisyFull_eveMaxBayesRiskReal`,
  `gaussNoisyFull_marginal_covMatrix`, `gaussNoisyFull_marginal_ne_diagonal`.
- Section S5 (Case 4: Noisy mean release, equivalence, monotonicity & naive check):
  `gaussNoisyMean_bobBayesRiskReal`, `gaussResidualLaw_map_sampleMean`,
  `gaussNoisyMean_dataPosterior_map_sampleMean`, `gaussNoisyMean_eveMeanBayesRiskReal`,
  `gaussNoisyMean_zero_eveMeanBayesRiskReal`, `gaussNoisyFull_bobBayesRiskReal_eq_noisyMean`,
  `gaussNoisyFull_eveMeanBayesRiskReal_eq_noisyMean`,
  `gaussNoisyFull_aliceMeanBayesRiskReal_eq_noisyMean`, `gaussNoisyMeanKernel_comp_shift`,
  `gaussNoisyFullKernel_comp_noise`, `gaussNoisyMean_*_mono`, `gaussNoisyFull_*_mono`,
  `gaussNoisyMeanKernel_zero`, `gaussNoisyMean_zero_dominates_full_{mean,max}`,
  `gaussNoisyMeanMaxProbNaive`, `integral_cdf_sub_gaussianReal`,
  `gaussNoisyMean_max_naive_overestimates`, `gaussNoisyMean_eveMaxBayesRiskReal`.

## Formalization notes

None.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Function TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Matrix

namespace Papers.arxiv_2603_04199

/-! ### Reusable Measurability, Kernel, and Gaussian Helpers -/

/-- Measurability of the sample mean on `EuclideanSpace ℝ (Fin n)`. -/
lemma measurable_sampleMean_euclidean (n : ℕ) :
    Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ sampleMean x.ofLp) := by
  simp only [sampleMean_def]; fun_prop

section PrivateHelpers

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

private lemma measureReal_gt_eq_one_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (c : ℝ) :
    μ.real {ω | c < f ω} = 1 - μ.real {ω | f ω ≤ c} := by
  have hcompl : ({ω | c < f ω} : Set Ω) = {ω | f ω ≤ c}ᶜ := by
    ext ω; simp [not_le]
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_le hf measurable_const)]

private lemma toReal_lintegral_prob_eq_integral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f : α → ℝ≥0∞} (hf : Measurable f) (h1 : ∀ a, f a ≤ 1) :
    (∫⁻ a, f a ∂μ).toReal = ∫ a, (f a).toReal ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
    hf.ennreal_toReal.aestronglyMeasurable]
  exact congrArg ENNReal.toReal <| lintegral_congr fun a ↦
    (ENNReal.ofReal_toReal ((h1 a).trans_lt ENNReal.one_lt_top).ne).symm

private lemma nnreal_mk_ne_zero {v : ℝ} (hv : 0 < v) : NNReal.mk v hv.le ≠ 0 :=
  fun h ↦ hv.ne' (congrArg NNReal.toReal h)

private lemma continuous_binaryBayesRiskFun : Continuous binaryBayesRiskFun := by
  rw [show binaryBayesRiskFun = fun p : ℝ ↦ min p (1 - p) from funext binaryBayesRiskFun_def]
  fun_prop

private lemma continuous_cdf_gaussianReal_zero_one : Continuous (cdf (gaussianReal 0 1)) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt

private lemma nullRelease_comp_prob {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    nullRelease α ∘ₘ μ = Measure.dirac () := by
  ext s hs; simp [nullRelease_def]

private lemma ae_dirac_unit_eval {P : Unit → Prop} (h : ∀ᵐ u ∂(Measure.dirac ()), P u) : P () := by
  by_contra hnot
  have h0 : Measure.dirac () {u : Unit | ¬ P u} = 0 := h
  rw [Measure.dirac_apply_of_mem hnot] at h0
  exact one_ne_zero h0

private lemma nullRelease_paramPosterior {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [StandardBorelSpace Θ] [Nonempty Θ] (p : Kernel Θ X) [IsMarkovKernel p]
    (π : Measure Θ) [IsProbabilityMeasure π] :
    paramPosterior p (nullRelease X) π () = π := by
  have hcomp : (nullRelease X ∘ₖ p) ∘ₘ π = Measure.dirac () := by
    rw [← Measure.comp_assoc]; exact nullRelease_comp_prob (p ∘ₘ π)
  have hcp : ((nullRelease X ∘ₖ p) ∘ₘ π) ⊗ₘ Kernel.const Unit π =
      (π ⊗ₘ (nullRelease X ∘ₖ p)).map Prod.swap := by
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    rw [Measure.compProd_apply_prod hs ht, Measure.map_apply measurable_swap (hs.prod ht),
      Set.preimage_swap_prod, Measure.compProd_apply_prod ht hs, hcomp]
    have hq : ∀ θ : Θ, (nullRelease X ∘ₖ p) θ s = s.indicator 1 () := fun θ ↦ by
      rw [Kernel.comp_apply' _ _ _ hs]
      simp [nullRelease_apply, Measure.dirac_apply' () hs]
    simp_rw [hq]
    simp only [Kernel.const_apply, lintegral_const, Measure.restrict_apply_univ,
      Measure.dirac_apply' () hs, mul_comm]
  have hae := ae_eq_posterior_of_compProd_eq hcp
  rw [hcomp] at hae
  rw [paramPosterior_apply]; exact (ae_dirac_unit_eval hae).symm

private lemma nullRelease_dataPosterior {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] (p : Kernel Θ X) [IsMarkovKernel p]
    (π : Measure Θ) [IsProbabilityMeasure π] :
    dataPosterior p (nullRelease X) π () = p ∘ₘ π := by
  have hcomp : nullRelease X ∘ₘ p ∘ₘ π = Measure.dirac () := nullRelease_comp_prob (p ∘ₘ π)
  have hcp : (nullRelease X ∘ₘ p ∘ₘ π) ⊗ₘ Kernel.const Unit (p ∘ₘ π) =
      ((p ∘ₘ π) ⊗ₘ nullRelease X).map Prod.swap := by
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    rw [Measure.compProd_apply_prod hs ht, Measure.map_apply measurable_swap (hs.prod ht),
      Set.preimage_swap_prod, Measure.compProd_apply_prod ht hs, hcomp]
    simp only [Kernel.const_apply, nullRelease_apply, lintegral_const,
      Measure.restrict_apply_univ, Measure.dirac_apply' () hs, mul_comm]
  have hae := ae_eq_posterior_of_compProd_eq hcp
  rw [hcomp] at hae
  rw [dataPosterior_apply]; exact (ae_dirac_unit_eval hae).symm

private lemma posterior_ae_eq_of_kernel_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace α] [Nonempty α] (μ : Measure α) [IsFiniteMeasure μ]
    {κ₁ κ₂ : Kernel α β} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (hκ : κ₁ = κ₂) {f : β → Measure α}
    (h : ∀ᵐ b ∂(κ₁ ∘ₘ μ), (κ₁†μ) b = f b) : ∀ᵐ b ∂(κ₂ ∘ₘ μ), (κ₂†μ) b = f b := hκ ▸ h

private lemma fullRelease_comp_measure {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    fullRelease α ∘ₘ μ = μ := by
  ext s hs; simp [fullRelease_def]

private lemma gaussBobLoss_le_one (c_B θ : ℝ) (d : Bool) : gaussBobLoss c_B θ d ≤ 1 := by
  rw [gaussBobLoss_def]; exact binaryZeroOneLoss_le_one _ _

private lemma gaussEveMeanLoss_le_one {n : ℕ} (c_E : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (d : Bool) : gaussEveMeanLoss c_E x d ≤ 1 := by
  rw [gaussEveMeanLoss_def]; exact binaryZeroOneLoss_le_one _ _

private lemma gaussEveMaxLoss_le_one {n : ℕ} (hn : 0 < n) (c_E : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (d : Bool) : gaussEveMaxLoss hn c_E x d ≤ 1 := by
  rw [gaussEveMaxLoss_def]; exact binaryZeroOneLoss_le_one _ _

private lemma eveBayesRiskReal_full_indicator_eq_zero {Θ X : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (p : Kernel Θ X) (π : Measure Θ) [IsFiniteMeasure π] [IsMarkovKernel p]
    {S_E : X → Bool} (hS : Measurable S_E) :
    eveBayesRiskReal (fun x d ↦ binaryZeroOneLoss (S_E x) d) p (fullRelease X) π = 0 := by
  rw [eveBayesRiskReal_indicator_eq_integral p (fullRelease X) π hS, fullRelease_comp_measure]
  have hpost : ∀ᵐ x ∂(p ∘ₘ π), dataPosterior p (fullRelease X) π x = Measure.dirac x := by
    have hid : (Kernel.id : Kernel X X) ∘ₘ (p ∘ₘ π) = p ∘ₘ π := by ext s hs; simp
    have h := posterior_ae_eq_of_kernel_eq (p ∘ₘ π) (fullRelease_def X).symm
      (f := fun x ↦ Measure.dirac x) (by
        rw [hid]
        filter_upwards [posterior_id (p ∘ₘ π)] with x hx; rw [hx, Kernel.id_apply])
    rw [fullRelease_comp_measure] at h
    simpa only [dataPosterior_apply] using h
  have hae : ∀ᵐ x ∂(p ∘ₘ π),
      binaryBayesRiskFun
        ((dataPosterior p (fullRelease X) π x).real {y | S_E y = true}) = 0 := by
    filter_upwards [hpost] with x hx
    have hset : ({y : X | S_E y = true} : Set X) = S_E ⁻¹' {true} := rfl
    rw [hx, hset, measureReal_def, Measure.dirac_apply' x (hS (measurableSet_singleton true))]
    by_cases hmem : x ∈ S_E ⁻¹' {true}
    · simp [Set.indicator_of_mem hmem, binaryBayesRiskFun_def]
    · simp [Set.indicator_of_notMem hmem, binaryBayesRiskFun_def]
  rw [integral_congr_ae hae, integral_zero]

private lemma bind_gaussianReal_affine (m₁ : ℝ) (v₁ : ℝ≥0) (c b : ℝ) (v₂ : ℝ≥0) :
    (gaussianReal m₁ v₁).bind (fun θ ↦ gaussianReal (c + b * θ) v₂) =
      gaussianReal (c + b * m₁) (NNReal.mk (b ^ 2) (sq_nonneg b) * v₁ + v₂) := by
  have hconv : ((gaussianReal m₁ v₁).map (fun θ ↦ c + b * θ)) ∗ gaussianReal 0 v₂ =
      gaussianReal (c + b * m₁) (NNReal.mk (b ^ 2) (sq_nonneg b) * v₁ + v₂) := by
    rw [gaussianReal_map_const_add_const_mul, gaussianReal_conv_gaussianReal, add_zero]
  rw [← hconv]
  ext s hs
  have hmeas_g : Measurable (fun θ : ℝ ↦ gaussianReal (c + b * θ) v₂) :=
    measurable_gaussianReal.comp ((by fun_prop : Measurable fun θ : ℝ ↦ c + b * θ).prodMk
      measurable_const)
  rw [Measure.bind_apply hs hmeas_g.aemeasurable, Measure.conv,
    Measure.map_apply measurable_add hs, Measure.prod_apply (hs.preimage measurable_add),
    lintegral_map (measurable_measure_prodMk_left (hs.preimage measurable_add)) (by fun_prop)]
  refine lintegral_congr fun θ ↦ ?_
  rw [show gaussianReal (c + b * θ) v₂ = (gaussianReal 0 v₂).map (fun x ↦ c + b * θ + x) by
    rw [gaussianReal_map_const_add, zero_add],
    Measure.map_apply (measurable_const_add _) hs]; rfl

private lemma bayesRisk_le_one_ne_top {Ω H D : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace D] [Nonempty D] (L : Ω → D → ℝ) (κ : Kernel Ω H) [IsMarkovKernel κ]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hL_bd : ∀ ω d, L ω d ≤ 1) :
    bayesRisk (fun ω d ↦ ENNReal.ofReal (L ω d)) κ μ ≠ ⊤ := by
  obtain ⟨d₀⟩ := ‹Nonempty D›
  have hle : bayesRisk (fun ω d ↦ ENNReal.ofReal (L ω d)) κ μ ≤
      avgRisk (fun ω d ↦ ENNReal.ofReal (L ω d)) κ (Kernel.const H (Measure.dirac d₀)) μ :=
    bayesRisk_le_avgRisk _ κ _ μ
  have havg : avgRisk (fun ω d ↦ ENNReal.ofReal (L ω d)) κ
      (Kernel.const H (Measure.dirac d₀)) μ ≤ μ Set.univ := by
    rw [avgRisk]
    calc ∫⁻ ω, ∫⁻ d, ENNReal.ofReal (L ω d) ∂((Kernel.const H (Measure.dirac d₀) ∘ₖ κ) ω) ∂μ
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂μ := by
          refine lintegral_mono fun ω ↦ ?_
          calc ∫⁻ d, ENNReal.ofReal (L ω d) ∂((Kernel.const H (Measure.dirac d₀) ∘ₖ κ) ω)
              ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂((Kernel.const H (Measure.dirac d₀) ∘ₖ κ) ω) :=
                lintegral_mono fun d ↦ by
                  simpa using ENNReal.ofReal_le_ofReal (hL_bd ω d)
            _ = 1 := by simp
      _ = μ Set.univ := by simp
  exact ((hle.trans havg).trans_lt (measure_lt_top μ Set.univ)).ne

private lemma bobBayesRiskReal_mono_of_blackwell {Θ X H₁ H₂ D : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] [MeasurableSpace H₁] [MeasurableSpace H₂] [MeasurableSpace D]
    [Nonempty D] (L_B : Θ → D → ℝ) (p : Kernel Θ X) [IsMarkovKernel p]
    {q₁ : Kernel X H₁} {q₂ : Kernel X H₂} [IsMarkovKernel q₂]
    (hB : IsBlackwellSufficient q₁ q₂) (π : Measure Θ) [IsFiniteMeasure π]
    (hL_bd : ∀ θ d, L_B θ d ≤ 1) :
    bobBayesRiskReal L_B p q₁ π ≤ bobBayesRiskReal L_B p q₂ π := by
  rw [bobBayesRiskReal_def, bobBayesRiskReal_def]
  obtain ⟨M, hM, hq₂⟩ := isBlackwellSufficient_iff.mp hB
  have hcomp : q₂ ∘ₖ p = M ∘ₖ (q₁ ∘ₖ p) := by rw [hq₂, Kernel.comp_assoc]
  have hle : bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (q₁ ∘ₖ p) π ≤
      bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (q₂ ∘ₖ p) π := by
    rw [hcomp]; exact bayesRisk_le_bayesRisk_comp _ (q₁ ∘ₖ p) π M
  exact ENNReal.toReal_mono (bayesRisk_le_one_ne_top L_B (q₂ ∘ₖ p) π hL_bd) hle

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

private def rowMeanMat (n : ℕ) : Matrix Unit (Fin n) ℝ := Matrix.of fun _ _ ↦ 1 / (n : ℝ)

private lemma rowMeanMat_toEuclideanLin (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (rowMeanMat n).toEuclideanLin x = WithLp.toLp 2 (fun _ : Unit ↦ sampleMean x.ofLp) := by
  ext u; cases u
  simp [rowMeanMat, sampleMean_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    ← Finset.mul_sum]; ring

private lemma allOnesMat_posSemidef (n : ℕ) :
    (Matrix.of fun _ _ : Fin n ↦ (1 : ℝ)).PosSemidef := by
  let r : Matrix Unit (Fin n) ℝ := Matrix.of fun _ _ ↦ 1
  have heq : (Matrix.of fun _ _ : Fin n ↦ (1 : ℝ)) = rᵀ * (1 : Matrix Unit Unit ℝ) * rᵀᴴ := by
    ext i j; simp [r, Matrix.mul_apply]
  rw [heq]; exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same rᵀ

private lemma gaussNoisyFull_dataPosterior_ae_eq (n : ℕ) (σ₀ σ : ℝ) :
    ∀ᵐ y ∂(gaussNoisyFullKernel n σ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀),
      dataPosterior (gaussDataKernel n) (gaussNoisyFullKernel n σ) (gaussPrior σ₀) y =
        (gaussXGivenThetaYKernel n σ ∘ₖ
          (paramPosterior (gaussDataKernel n) (gaussNoisyFullKernel n σ) (gaussPrior σ₀) ×ₖ
            Kernel.id)) y := by
  set p := gaussDataKernel n; set q := gaussNoisyFullKernel n σ; set π := gaussPrior σ₀
  set K : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    gaussXGivenThetaYKernel n σ ∘ₖ (paramPosterior p q π ×ₖ Kernel.id)
  have hK : ∀ (y : EuclideanSpace ℝ (Fin n)) {A : Set (EuclideanSpace ℝ (Fin n))},
      MeasurableSet A →
      K y A = ∫⁻ θ, gaussXGivenThetaYKernel n σ (θ, y) A ∂(paramPosterior p q π y) :=
    fun y A hA ↦ by
      rw [Kernel.comp_apply' _ _ _ hA, Kernel.prod_apply, Kernel.id_apply,
        lintegral_prod_symm _ (Kernel.measurable_coe _ hA).aemeasurable, lintegral_dirac]
  let g₁ : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) → _ :=
    fun z ↦ ((z.1.1, z.2), z.1.2)
  let g₂ : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) → _ := fun z ↦ (z.1.2, z.2)
  have hdis := congrArg (Measure.map g₂) (gaussNoisyFull_joint_disintegration n σ₀ σ)
  rw [show (((π ⊗ₘ p) ⊗ₘ q.prodMkLeft ℝ).map g₁).map g₂ = ((p ∘ₘ π) ⊗ₘ q).map Prod.swap by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]; ext s hs
      rw [Measure.map_apply (by fun_prop) hs, Measure.map_apply measurable_swap hs,
        Measure.compProd_apply (hs.preimage (by fun_prop)),
        Measure.compProd_apply (measurable_swap hs), ← Measure.snd_compProd, Measure.snd,
        lintegral_map (Kernel.measurable_kernel_prodMk_left (measurable_swap hs)) measurable_snd]
      rfl,
    show ((π ⊗ₘ (q ∘ₖ p)) ⊗ₘ gaussXGivenThetaYKernel n σ).map g₂ = (q ∘ₘ p ∘ₘ π) ⊗ₘ K by
      ext s hs; have hpre : MeasurableSet (g₂ ⁻¹' s) := hs.preimage (by fun_prop)
      rw [Measure.map_apply (by fun_prop) hs, Measure.compProd_apply hpre,
        Measure.compProd_apply hs,
        show π ⊗ₘ (q ∘ₖ p) = ((q ∘ₘ p ∘ₘ π) ⊗ₘ paramPosterior p q π).map Prod.swap by
          rw [Measure.comp_assoc, paramPosterior_def, compProd_posterior_eq_map_swap,
            Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id],
        lintegral_map (Kernel.measurable_kernel_prodMk_left hpre) measurable_swap,
        Measure.lintegral_compProd (f := fun a : EuclideanSpace ℝ (Fin n) × ℝ ↦
          gaussXGivenThetaYKernel n σ a.swap (Prod.mk a.swap ⁻¹' (g₂ ⁻¹' s)))
          ((Kernel.measurable_kernel_prodMk_left hpre).comp measurable_swap)]
      exact lintegral_congr fun y ↦ (hK y (measurable_prodMk_left hs)).symm] at hdis
  filter_upwards [ae_eq_posterior_of_compProd_eq hdis.symm] with y hy
  rw [dataPosterior_apply, ← hy]

end PrivateHelpers

/-! ### Section S2 (Case 1): Full Release (`supp_body.tex:109-185`) -/

section Case1FullRelease

/-- Section S2 (Case 1, full release, Bob, `supp_body.tex:118-169`): Bob's integrated $0$-$1$
Bayes risk reduces to a 1D Gaussian expectation over $\bar X \sim \mathcal{N}(0, v_{\bar X})$. -/
theorem gaussFull_bobBayesRiskReal {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (c_B : ℝ) :
    bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (fullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) =
      ∫ xbar, binaryBayesRiskFun
        (cdf (gaussianReal 0 1)
          ((gaussPostMeanFull n σ₀ xbar - c_B) / √(gaussPostVarFull n σ₀)))
        ∂(gaussianReal 0 (NNReal.mk (gaussMeanPredVar n σ₀)
          (gaussMeanPredVar_pos hn σ₀).le)) := by
  rw [gaussBobBayesRiskReal_eq_integral, fullRelease_comp_measure]
  have hpost : ∀ᵐ x ∂(gaussDataKernel n ∘ₘ gaussPrior σ₀),
      paramPosterior (gaussDataKernel n) (fullRelease (EuclideanSpace ℝ (Fin n)))
        (gaussPrior σ₀) x =
      gaussianReal (gaussPostMeanFull n σ₀ (sampleMean x.ofLp))
        (NNReal.mk (gaussPostVarFull n σ₀) (gaussPostVarFull_pos hn hσ₀).le) := by
    have hcomp_k : gaussDataKernel n = fullRelease (EuclideanSpace ℝ (Fin n)) ∘ₖ
        gaussDataKernel n := by rw [fullRelease_def, Kernel.id_comp]
    have h := posterior_ae_eq_of_kernel_eq (gaussPrior σ₀) hcomp_k
      (gaussDataKernel_posterior hn hσ₀)
    rw [← Measure.comp_assoc, fullRelease_comp_measure] at h
    simpa only [paramPosterior_apply] using h
  have hv_ne := nnreal_mk_ne_zero (gaussPostVarFull_pos hn hσ₀)
  have hae : ∀ᵐ x ∂(gaussDataKernel n ∘ₘ gaussPrior σ₀),
      binaryBayesRiskFun
        ((paramPosterior (gaussDataKernel n) (fullRelease (EuclideanSpace ℝ (Fin n)))
          (gaussPrior σ₀) x).real (Set.Ioi c_B)) =
        binaryBayesRiskFun (cdf (gaussianReal 0 1)
          ((gaussPostMeanFull n σ₀ (sampleMean x.ofLp) - c_B) / √(gaussPostVarFull n σ₀))) := by
    filter_upwards [hpost] with x hx
    rw [hx, measureReal_Ioi_gaussianReal_eq_cdf _ hv_ne]; rfl
  rw [integral_congr_ae hae, ← gaussDataKernel_comp_prior_map_sampleMean hn σ₀]
  have hcont : Continuous (fun xbar : ℝ ↦ binaryBayesRiskFun (cdf (gaussianReal 0 1)
      ((gaussPostMeanFull n σ₀ xbar - c_B) / √(gaussPostVarFull n σ₀)))) := by
    refine continuous_binaryBayesRiskFun.comp (continuous_cdf_gaussianReal_zero_one.comp ?_)
    simp only [gaussPostMeanFull_def]; fun_prop
  exact (integral_map (measurable_sampleMean_euclidean n).aemeasurable
    hcont.aestronglyMeasurable).symm

/-- Section S2 (Case 1, full release, Bob): equivalent complementary-CDF form
$\bar\Phi((c_B - m_X(\bar X)) / \sqrt{v_X}) = 1 - \Phi((c_B - m_X(\bar X)) / \sqrt{v_X})$
matching `supp_body.tex:153-167`. -/
theorem gaussFull_bobBayesRiskReal_compl {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (c_B : ℝ) :
    bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (fullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) =
      ∫ xbar, binaryBayesRiskFun
        (1 - cdf (gaussianReal 0 1)
          ((c_B - gaussPostMeanFull n σ₀ xbar) / √(gaussPostVarFull n σ₀)))
        ∂(gaussianReal 0 (NNReal.mk (gaussMeanPredVar n σ₀)
          (gaussMeanPredVar_pos hn σ₀).le)) := by
  rw [gaussFull_bobBayesRiskReal hn hσ₀ c_B]
  refine integral_congr_ae (ae_of_all _ fun xbar ↦ ?_)
  dsimp only
  rw [← cdf_gaussianReal_zero_one_neg, ← neg_div, neg_sub]

/-- Section S2 (Case 1, full release, Eve mean adversary, `supp_body.tex:173-185`):
$R_E(\pi, q^{\mathrm{full}}) = 0$. -/
theorem gaussFull_eveMeanBayesRiskReal (n : ℕ) (σ₀ c_E : ℝ) :
    eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (fullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) = 0 := by
  rw [show gaussEveMeanLoss (n := n) c_E =
      fun x d ↦ binaryZeroOneLoss (decide (c_E < sampleMean x.ofLp)) d from
      funext fun x ↦ funext fun d ↦ gaussEveMeanLoss_def c_E x d]
  exact eveBayesRiskReal_full_indicator_eq_zero (gaussDataKernel n) (gaussPrior σ₀)
    (measurable_decide_lt (measurable_sampleMean_euclidean n) c_E)

/-- Section S2 (Case 1, full release, Eve maximum adversary, `supp_body.tex:173-185`):
$R_E(\pi, q^{\mathrm{full}}) = 0$. -/
theorem gaussFull_eveMaxBayesRiskReal {n : ℕ} (hn : 0 < n) (σ₀ c_E : ℝ) :
    eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (fullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) = 0 := by
  rw [show gaussEveMaxLoss hn c_E = fun x d ↦
      binaryZeroOneLoss (decide (c_E < Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp)) d
      from funext fun x ↦ funext fun d ↦ gaussEveMaxLoss_def hn c_E x d]
  exact eveBayesRiskReal_full_indicator_eq_zero (gaussDataKernel n) (gaussPrior σ₀)
    (measurable_decide_lt (measurable_finMax_lp hn) c_E)

/-- Section S2 (Case 1, full release, Alice against mean adversary):
$R_A(\pi, q^{\mathrm{full}}) = R_B(\pi, q^{\mathrm{full}})$. -/
theorem gaussFull_aliceMeanBayesRiskReal (n : ℕ) (σ₀ c_B c_E lam : ℝ) :
    aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (fullRelease (EuclideanSpace ℝ (Fin n))) lam (gaussPrior σ₀) =
      bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (fullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) := by
  rw [aliceBayesRiskReal_def, gaussFull_eveMeanBayesRiskReal, mul_zero, sub_zero]

/-- Section S2 (Case 1, full release, Alice against maximum adversary):
$R_A(\pi, q^{\mathrm{full}}) = R_B(\pi, q^{\mathrm{full}})$. -/
theorem gaussFull_aliceMaxBayesRiskReal {n : ℕ} (hn : 0 < n) (σ₀ c_B c_E lam : ℝ) :
    aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (fullRelease (EuclideanSpace ℝ (Fin n))) lam (gaussPrior σ₀) =
      bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (fullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) := by
  rw [aliceBayesRiskReal_def, gaussFull_eveMaxBayesRiskReal, mul_zero, sub_zero]

end Case1FullRelease

/-! ### Section S3 (Case 2): Null Release (`supp_body.tex:195-295`) -/

section Case2NullRelease

/-- Section S3 (Case 2, null release, Bob, `supp_body.tex:206-230`): closed-form risk
$R_B(\pi, q^\dagger) = r(\bar\Phi(c_B / \sigma_0)) = r(\Phi(-c_B / \sigma_0))$. -/
theorem gaussNull_bobBayesRiskReal (n : ℕ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (c_B : ℝ) :
    bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) =
      binaryBayesRiskFun (cdf (gaussianReal 0 1) (-c_B / σ₀)) := by
  rw [gaussBobBayesRiskReal_eq_integral, nullRelease_comp_prob, integral_dirac,
    nullRelease_paramPosterior, gaussPrior_def,
    measureReal_Ioi_gaussianReal_eq_cdf _ (nnreal_mk_ne_zero (sq_pos_of_pos hσ₀))]
  simp only [zero_sub, NNReal.coe_mk, Real.sqrt_sq hσ₀.le]

/-- Section S3 (Case 2, null release, Eve mean adversary, `supp_body.tex:236-260`): closed-form
risk $R_E(\pi, q^\dagger) = r(\bar\Phi(c_E / \sqrt{v_{\bar X}}))
= r(\Phi(-c_E / \sqrt{v_{\bar X}}))$. -/
theorem gaussNull_eveMeanBayesRiskReal {n : ℕ} (hn : 0 < n) (σ₀ c_E : ℝ) :
    eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) =
      binaryBayesRiskFun (cdf (gaussianReal 0 1) (-c_E / √(gaussMeanPredVar n σ₀))) := by
  rw [gaussEveMeanBayesRiskReal_eq_integral, nullRelease_comp_prob, integral_dirac,
    nullRelease_dataPosterior]
  have hpre : {x : EuclideanSpace ℝ (Fin n) | c_E < sampleMean x.ofLp} =
      (fun x : EuclideanSpace ℝ (Fin n) ↦ sampleMean x.ofLp) ⁻¹' Set.Ioi c_E := rfl
  rw [hpre, ← map_measureReal_apply (measurable_sampleMean_euclidean n) measurableSet_Ioi,
    gaussDataKernel_comp_prior_map_sampleMean hn σ₀,
    measureReal_Ioi_gaussianReal_eq_cdf _ (nnreal_mk_ne_zero (gaussMeanPredVar_pos hn σ₀))]
  simp only [zero_sub, NNReal.coe_mk]

/-- Conditional maximum CDF (`supp_body.tex:270-277`):
$\mathbb{P}(\max_{1 \le i \le n} X_i \le c_E \mid \theta) = \Phi(c_E - \theta)^n$. -/
theorem gaussDataKernel_real_max_le {n : ℕ} (hn : 0 < n) (θ c_E : ℝ) :
    (gaussDataKernel n θ).real
        {x | Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp ≤ c_E} =
      (cdf (gaussianReal 0 1) (c_E - θ)) ^ n := by
  rw [gaussDataKernel_eq_map_pi,
    map_measureReal_apply (by fun_prop)
      (measurableSet_le (measurable_finMax_lp hn) measurable_const),
    show (WithLp.toLp 2) ⁻¹' {x : EuclideanSpace ℝ (Fin n) |
        Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp ≤ c_E} =
      Set.univ.pi (fun _ : Fin n ↦ Set.Iic c_E) by
      ext x; simpa only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Iic] using
        finMax_le_iff hn x c_E,
    measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  have hfac : ((gaussianReal θ 1) (Set.Iic c_E)).toReal =
      cdf (gaussianReal 0 1) (c_E - θ) := by
    rw [← measureReal_def, ← cdf_eq_real, cdf_gaussianReal_eq_cdf_zero_one _ one_ne_zero]
    simp
  simp [hfac]

/-- Section S3 (Case 2, null release, Eve maximum adversary, `supp_body.tex:262-295`):
$R_E(\pi, q^\dagger) = r(1 - \mathbb{E}_\theta[\Phi(c_E - \theta)^n])$. -/
theorem gaussNull_eveMaxBayesRiskReal {n : ℕ} (hn : 0 < n) (σ₀ c_E : ℝ) :
    eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) =
      binaryBayesRiskFun
        (1 - ∫ θ, (cdf (gaussianReal 0 1) (c_E - θ)) ^ n ∂(gaussPrior σ₀)) := by
  rw [gaussEveMaxBayesRiskReal_eq_integral, nullRelease_comp_prob, integral_dirac,
    nullRelease_dataPosterior,
    measureReal_gt_eq_one_sub_le _ (measurable_finMax_lp hn) c_E]
  set A : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp ≤ c_E}
  have hA : MeasurableSet A := measurableSet_le (measurable_finMax_lp hn) measurable_const
  have hbind : (gaussDataKernel n ∘ₘ gaussPrior σ₀).real A =
      ∫ θ, (cdf (gaussianReal 0 1) (c_E - θ)) ^ n ∂(gaussPrior σ₀) := by
    rw [measureReal_def, Measure.bind_apply hA (Kernel.aemeasurable _),
      toReal_lintegral_prob_eq_integral _ (Kernel.measurable_coe _ hA) (fun _ ↦ prob_le_one)]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only; rw [← measureReal_def]; exact gaussDataKernel_real_max_le hn θ c_E
  rw [hbind]

end Case2NullRelease

/-! ### Section S4 (Case 3): Noisy Full Release and Prior Predictive Marginal
(`supp_body.tex:297-486`) -/

section Case3NoisyFullRelease

/-- Section S4 (Case 3, noisy full release, Bob, `supp_body.tex:311-372`): Bob's integrated
$0$-$1$ Bayes risk reduces to a 1D Gaussian expectation over
$\bar Y \sim \mathcal{N}(0, v_{\bar Y})$. -/
theorem gaussNoisyFull_bobBayesRiskReal {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (σ c_B : ℝ) :
    bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (gaussNoisyFullKernel n σ) (gaussPrior σ₀) =
      ∫ ybar, binaryBayesRiskFun
        (cdf (gaussianReal 0 1)
          ((gaussPostMeanNoisyFull n σ₀ σ ybar - c_B) / √(gaussPostVarNoisyFull n σ₀ σ)))
        ∂(gaussianReal 0 (NNReal.mk (gaussMeanPredVarNoisy n σ₀ σ)
          (gaussMeanPredVarNoisy_pos hn σ₀ σ).le)) := by
  rw [gaussBobBayesRiskReal_eq_integral]
  have hv_ne := nnreal_mk_ne_zero (gaussPostVarNoisyFull_pos hn hσ₀ σ)
  have hae : ∀ᵐ y ∂(gaussNoisyFullKernel n σ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀),
      binaryBayesRiskFun
        ((paramPosterior (gaussDataKernel n) (gaussNoisyFullKernel n σ) (gaussPrior σ₀) y).real
          (Set.Ioi c_B)) =
      binaryBayesRiskFun (cdf (gaussianReal 0 1)
        ((gaussPostMeanNoisyFull n σ₀ σ (sampleMean y.ofLp) - c_B) /
          √(gaussPostVarNoisyFull n σ₀ σ))) := by
    filter_upwards [gaussNoisyFull_paramPosterior hn hσ₀ σ] with y hy
    rw [hy, measureReal_Ioi_gaussianReal_eq_cdf _ hv_ne]; rfl
  rw [integral_congr_ae hae, ← gaussNoisyFullKernel_map_sampleMean hn σ₀ σ]
  have hcont : Continuous (fun ybar : ℝ ↦ binaryBayesRiskFun (cdf (gaussianReal 0 1)
      ((gaussPostMeanNoisyFull n σ₀ σ ybar - c_B) / √(gaussPostVarNoisyFull n σ₀ σ)))) := by
    refine continuous_binaryBayesRiskFun.comp (continuous_cdf_gaussianReal_zero_one.comp ?_)
    simp only [gaussPostMeanNoisyFull_def]; fun_prop
  exact (integral_map (measurable_sampleMean_euclidean n).aemeasurable
    hcont.aestronglyMeasurable).symm

/-- Conditional law of $\bar X \mid Y$ under noisy full release
(`supp_body.tex:378-394`):
$\bar X \mid Y \sim \mathcal{N}(a \bar Y, v_{\bar X}(1 - a))$ with
$a = v_{\bar X} / (v_{\bar X} + \sigma^2 / n)$. -/
theorem gaussNoisyFull_dataPosterior_map_sampleMean {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (σ : ℝ) :
    ∀ᵐ y ∂(gaussNoisyFullKernel n σ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀),
      (dataPosterior (gaussDataKernel n) (gaussNoisyFullKernel n σ) (gaussPrior σ₀) y).map
          (fun x ↦ sampleMean x.ofLp) =
        gaussianReal
          ((gaussMeanPredVar n σ₀ / (gaussMeanPredVar n σ₀ + σ ^ 2 / (n : ℝ))) *
            sampleMean y.ofLp)
          (NNReal.mk
            (gaussMeanPredVar n σ₀ *
              (1 - gaussMeanPredVar n σ₀ / (gaussMeanPredVar n σ₀ + σ ^ 2 / (n : ℝ))))
            (gaussCondVar_nonneg (gaussMeanPredVar_pos hn σ₀) (by positivity))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1s : (0 : ℝ) < 1 + σ ^ 2 := by positivity
  set s2 : ℝ := σ ^ 2 / (1 + σ ^ 2)
  have hs2 : 0 ≤ s2 := by positivity
  have hmap_x : ∀ (θ : ℝ) (y : EuclideanSpace ℝ (Fin n)),
      (gaussXGivenThetaYKernel n σ (θ, y)).map (fun x ↦ sampleMean x.ofLp) =
        gaussianReal ((1 - s2) * sampleMean y.ofLp + s2 * θ)
          (NNReal.mk (s2 / (n : ℝ)) (by positivity)) := fun θ y ↦ by
    rw [gaussXGivenThetaYKernel_apply,
      show (fun x : EuclideanSpace ℝ (Fin n) ↦ sampleMean x.ofLp) =
        (fun u : EuclideanSpace ℝ Unit ↦ u ()) ∘ (fun x ↦ (rowMeanMat n).toEuclideanLin x + 0) by
        funext x; simp [rowMeanMat_toEuclideanLin],
      ← Measure.map_map (by fun_prop) (by fun_prop),
      map_affine_multivariateGaussian _ (Matrix.PosSemidef.one.smul hs2) (rowMeanMat n) 0]
    have hLS_psd : (rowMeanMat n * (s2 • (1 : Matrix (Fin n) (Fin n) ℝ)) *
        (rowMeanMat n)ᵀ).PosSemidef := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.PosSemidef.one.smul hs2).mul_mul_conjTranspose_same _
    rw [(measurePreserving_eval_multivariateGaussian hLS_psd (i := ())).map_eq]
    have hmean : ((rowMeanMat n).toEuclideanLin
        (WithLp.toLp 2 fun i : Fin n ↦ y i + s2 * (θ - y i)) + 0) () =
        (1 - s2) * sampleMean y.ofLp + s2 * θ := by
      rw [add_zero, rowMeanMat_toEuclideanLin]
      simp only [sampleMean_apply, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']; ring
    have hvar : (rowMeanMat n * (s2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * (rowMeanMat n)ᵀ) () () =
        s2 / (n : ℝ) := by
      simp only [rowMeanMat, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    rw [hmean, hvar]
    congr 1; exact NNReal.coe_injective (by simp [Real.coe_toNNReal _ (by positivity : 0 ≤ s2 / n)])
  filter_upwards [gaussNoisyFull_dataPosterior_ae_eq n σ₀ σ,
      gaussNoisyFull_paramPosterior hn hσ₀ σ] with y hy hpost
  rw [hy]
  have hcomp_map : ((gaussXGivenThetaYKernel n σ ∘ₖ
      (paramPosterior (gaussDataKernel n) (gaussNoisyFullKernel n σ) (gaussPrior σ₀) ×ₖ
        Kernel.id)) y).map (fun x ↦ sampleMean x.ofLp) =
      (paramPosterior (gaussDataKernel n) (gaussNoisyFullKernel n σ) (gaussPrior σ₀) y).bind
        (fun θ ↦ (gaussXGivenThetaYKernel n σ (θ, y)).map (fun x ↦ sampleMean x.ofLp)) := by
    ext A hA
    have hmeas_g : Measurable (fun θ : ℝ ↦
        (gaussXGivenThetaYKernel n σ (θ, y)).map (fun x ↦ sampleMean x.ofLp)) :=
      (Measure.measurable_map _ (measurable_sampleMean_euclidean n)).comp
        ((gaussXGivenThetaYKernel n σ).measurable.comp (measurable_id.prodMk measurable_const))
    rw [Measure.map_apply (measurable_sampleMean_euclidean n) hA,
      Kernel.comp_apply' _ _ _ (measurable_sampleMean_euclidean n hA),
      Kernel.prod_apply, Kernel.id_apply,
      lintegral_prod_symm _
        (Kernel.measurable_coe _ (measurable_sampleMean_euclidean n hA)).aemeasurable,
      lintegral_dirac, Measure.bind_apply hA hmeas_g.aemeasurable]
    refine lintegral_congr fun θ ↦ ?_
    rw [Measure.map_apply (measurable_sampleMean_euclidean n) hA]
  rw [hcomp_map, hpost]
  simp_rw [hmap_x]
  rw [bind_gaussianReal_affine]
  have hvX := gaussMeanPredVar_pos hn σ₀
  have hden1 : 0 < σ₀⁻¹ ^ 2 + (n : ℝ) / (1 + σ ^ 2) := by positivity
  have hden2 : 0 < gaussMeanPredVar n σ₀ + σ ^ 2 / (n : ℝ) := by positivity
  have hmean_eq : (1 - s2) * sampleMean y.ofLp +
      s2 * gaussPostMeanNoisyFull n σ₀ σ (sampleMean y.ofLp) =
      (gaussMeanPredVar n σ₀ / (gaussMeanPredVar n σ₀ + σ ^ 2 / (n : ℝ))) *
        sampleMean y.ofLp := by
    simp only [s2, gaussPostMeanNoisyFull_def, gaussPostVarNoisyFull_def, gaussMeanPredVar_def]
    have hden2' : σ₀ ^ 2 + 1 / (n : ℝ) + σ ^ 2 / (n : ℝ) ≠ 0 := by
      simpa [gaussMeanPredVar_def] using hden2.ne'
    field_simp [hσ₀.ne', hn_pos.ne', h1s.ne', hden1.ne', hden2']; ring
  have hvar_eq : NNReal.mk (s2 ^ 2) (sq_nonneg s2) *
      NNReal.mk (gaussPostVarNoisyFull n σ₀ σ) (gaussPostVarNoisyFull_pos hn hσ₀ σ).le +
      NNReal.mk (s2 / (n : ℝ)) (by positivity) =
      NNReal.mk (gaussMeanPredVar n σ₀ *
        (1 - gaussMeanPredVar n σ₀ / (gaussMeanPredVar n σ₀ + σ ^ 2 / (n : ℝ))))
        (gaussCondVar_nonneg hvX (by positivity)) := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, s2, gaussPostVarNoisyFull_def,
      gaussMeanPredVar_def]
    have hden2' : σ₀ ^ 2 + 1 / (n : ℝ) + σ ^ 2 / (n : ℝ) ≠ 0 := by
      simpa [gaussMeanPredVar_def] using hden2.ne'
    field_simp [hσ₀.ne', hn_pos.ne', h1s.ne', hden1.ne', hden2']; ring
  rw [hmean_eq, hvar_eq]

/-- Section S4 (Case 3, noisy full release, Eve mean adversary, $\sigma > 0$,
`supp_body.tex:376-412`): 1D Gaussian integral reduction over $\bar Y$. -/
theorem gaussNoisyFull_eveMeanBayesRiskReal {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {σ : ℝ} (hσ : 0 < σ) (c_E : ℝ) :
    eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussNoisyFullKernel n σ) (gaussPrior σ₀) =
      ∫ ybar, binaryBayesRiskFun
        (cdf (gaussianReal 0 1)
          (((gaussMeanPredVar n σ₀ / (gaussMeanPredVar n σ₀ + σ ^ 2 / (n : ℝ))) * ybar - c_E) /
            √(gaussMeanPredVar n σ₀ *
              (1 - gaussMeanPredVar n σ₀ / (gaussMeanPredVar n σ₀ + σ ^ 2 / (n : ℝ))))))
        ∂(gaussianReal 0 (NNReal.mk (gaussMeanPredVarNoisy n σ₀ σ)
          (gaussMeanPredVarNoisy_pos hn σ₀ σ).le)) := by
  rw [gaussEveMeanBayesRiskReal_eq_integral]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hvX := gaussMeanPredVar_pos hn σ₀
  set vX := gaussMeanPredVar n σ₀
  set a := vX / (vX + σ ^ 2 / (n : ℝ))
  have hcond_pos : 0 < vX * (1 - a) := by
    have hlt : a < 1 := (div_lt_one (by positivity)).mpr (by
      have : 0 < σ ^ 2 / (n : ℝ) := by positivity
      linarith)
    exact mul_pos hvX (sub_pos.mpr hlt)
  have hcond_ne : NNReal.mk (vX * (1 - a))
      (gaussCondVar_nonneg hvX (by positivity)) ≠ 0 :=
    fun h ↦ hcond_pos.ne' (congrArg NNReal.toReal h)
  have hae : ∀ᵐ y ∂(gaussNoisyFullKernel n σ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀),
      binaryBayesRiskFun
        ((dataPosterior (gaussDataKernel n) (gaussNoisyFullKernel n σ) (gaussPrior σ₀) y).real
          {x | c_E < sampleMean x.ofLp}) =
      binaryBayesRiskFun (cdf (gaussianReal 0 1)
        ((a * sampleMean y.ofLp - c_E) / √(vX * (1 - a)))) := by
    filter_upwards [gaussNoisyFull_dataPosterior_map_sampleMean hn hσ₀ σ] with y hy
    have hpre : {x : EuclideanSpace ℝ (Fin n) | c_E < sampleMean x.ofLp} =
        (fun x : EuclideanSpace ℝ (Fin n) ↦ sampleMean x.ofLp) ⁻¹' Set.Ioi c_E := rfl
    rw [hpre, ← map_measureReal_apply (measurable_sampleMean_euclidean n) measurableSet_Ioi, hy,
      measureReal_Ioi_gaussianReal_eq_cdf _ hcond_ne]; rfl
  rw [integral_congr_ae hae, ← gaussNoisyFullKernel_map_sampleMean hn σ₀ σ]
  have hcont : Continuous (fun ybar : ℝ ↦ binaryBayesRiskFun (cdf (gaussianReal 0 1)
      ((a * ybar - c_E) / √(vX * (1 - a))))) :=
    continuous_binaryBayesRiskFun.comp (continuous_cdf_gaussianReal_zero_one.comp (by fun_prop))
  exact (integral_map (measurable_sampleMean_euclidean n).aemeasurable
    hcont.aestronglyMeasurable).symm

/-- Section S4 (Case 3, noisy full release, Eve mean adversary at $\sigma = 0$): recovers
$R_E(\pi, q_0^{\mathrm{full}}) = 0$. -/
theorem gaussNoisyFull_zero_eveMeanBayesRiskReal (n : ℕ) (σ₀ c_E : ℝ) :
    eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussNoisyFullKernel n 0) (gaussPrior σ₀) = 0 := by
  rw [gaussNoisyFullKernel_zero]; exact gaussFull_eveMeanBayesRiskReal n σ₀ c_E

/-- Section S4 (Case 3, noisy full release, Eve maximum adversary, $\sigma > 0$,
`supp_body.tex:414-486`): exact nested integral representation. -/
theorem gaussNoisyFull_eveMaxBayesRiskReal {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {σ : ℝ} (hσ : 0 < σ) (c_E : ℝ) :
    eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (gaussNoisyFullKernel n σ) (gaussPrior σ₀) =
      ∫ y, binaryBayesRiskFun
        (1 - ∫ θ, (∏ i : Fin n, cdf (gaussianReal 0 1)
            ((c_E - (y i + (σ ^ 2 / (1 + σ ^ 2)) * (θ - y i))) / √(σ ^ 2 / (1 + σ ^ 2))))
          ∂(gaussianReal (gaussPostMeanNoisyFull n σ₀ σ (sampleMean y.ofLp))
            (NNReal.mk (gaussPostVarNoisyFull n σ₀ σ)
              (gaussPostVarNoisyFull_pos hn hσ₀ σ).le)))
        ∂(gaussNoisyFullKernel n σ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀) := by
  rw [gaussEveMaxBayesRiskReal_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [gaussNoisyFull_dataPosterior_real_max_le hn σ₀ hσ c_E,
      gaussNoisyFull_paramPosterior hn hσ₀ σ] with y hmax hparam
  rw [measureReal_gt_eq_one_sub_le _ (measurable_finMax_lp hn) c_E, hmax, hparam]

/-- Exact covariance matrix of the prior predictive marginal of $Y$ under noisy full release:
$(1 + \sigma^2) I_n + \sigma_0^2 \mathbf{1}_n \mathbf{1}_n^\top$ (`supp_body.tex:486`),
complementing `gaussNoisyFullKernel_comp_dataKernel_comp_prior`. -/
theorem gaussNoisyFull_marginal_covMatrix (n : ℕ) (σ₀ σ : ℝ) :
    TauCeti.covMatrix (gaussNoisyFullKernel n σ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀) =
      (1 + σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        σ₀ ^ 2 • Matrix.of fun _ _ ↦ (1 : ℝ) := by
  rw [gaussNoisyFullKernel_comp_dataKernel_comp_prior n σ₀ σ]
  have hpsd : ((1 + σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) +
      σ₀ ^ 2 • Matrix.of fun _ _ ↦ (1 : ℝ)).PosSemidef :=
    (Matrix.PosSemidef.one.smul (by positivity)).add
      ((allOnesMat_posSemidef n).smul (sq_nonneg σ₀))
  exact covMatrix_multivariateGaussian 0 hpsd

/-- Correlated coordinates under noisy full release (`supp_body.tex:486`): for every $n \ge 2$,
$\sigma_0 > 0$, and $\sigma \in \mathbb{R}$, the prior predictive marginal of $Y$ is strictly
non-diagonal and differs from $\mathcal{N}(0, (\sigma_0^2 + 1 + \sigma^2) I_n)$. -/
theorem gaussNoisyFull_marginal_ne_diagonal {n : ℕ} (hn : 2 ≤ n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (σ : ℝ) :
    gaussNoisyFullKernel n σ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀ ≠
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        ((σ₀ ^ 2 + 1 + σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  intro heq
  have hcov := congrArg TauCeti.covMatrix heq
  rw [gaussNoisyFull_marginal_covMatrix n σ₀ σ,
    covMatrix_multivariateGaussian 0 (Matrix.PosSemidef.one.smul (by positivity))] at hcov
  have h01 := congrFun (congrFun hcov ⟨0, by omega⟩) ⟨1, by omega⟩
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h; exact absurd (congrArg Fin.val h) (by norm_num)
  have h0 : σ₀ ^ 2 = 0 := by simpa [hne] using h01
  exact hσ₀.ne' (sq_eq_zero_iff.mp h0)

/-- Concrete witness of off-diagonal correlation at $n = 2$, $\sigma_0 = 1$, $\sigma = 1$. -/
theorem gaussNoisyFull_marginal_ne_diagonal_witness :
    gaussNoisyFullKernel 2 1 ∘ₘ gaussDataKernel 2 ∘ₘ gaussPrior 1 ≠
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
        (((1 : ℝ) ^ 2 + 1 + 1 ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  gaussNoisyFull_marginal_ne_diagonal le_rfl zero_lt_one 1

end Case3NoisyFullRelease

/-! ### Section S5 (Case 4): Noisy Mean Release, Equivalence, Monotonicity, and Residual
Decomposition (`supp_body.tex:488-647`) -/

section Case4NoisyMeanRelease

/-- Section S5 (Case 4, noisy mean release, Bob, `supp_body.tex:516-558`): Bob's integrated
$0$-$1$ Bayes risk reduces to a 1D Gaussian expectation over
$\eta \sim \mathcal{N}(0, \sigma_0^2 + v_\eta)$. -/
theorem gaussNoisyMean_bobBayesRiskReal {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (σ c_B : ℝ) :
    bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (gaussNoisyMeanKernel n σ) (gaussPrior σ₀) =
      ∫ η, binaryBayesRiskFun
        (cdf (gaussianReal 0 1)
          ((gaussPostMeanNoisyMean n σ₀ σ η - c_B) / √(gaussPostVarNoisyMean n σ₀ σ)))
        ∂(gaussianReal 0 (NNReal.mk (σ₀ ^ 2 + gaussNoisyMeanNoiseVar n σ)
          (add_nonneg (sq_nonneg σ₀) (gaussNoisyMeanNoiseVar_pos hn σ).le))) := by
  rw [gaussBobBayesRiskReal_eq_integral]
  have hv_ne := nnreal_mk_ne_zero (gaussPostVarNoisyMean_pos hn hσ₀ σ)
  have hae : ∀ᵐ η ∂(gaussNoisyMeanKernel n σ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀),
      binaryBayesRiskFun
        ((paramPosterior (gaussDataKernel n) (gaussNoisyMeanKernel n σ) (gaussPrior σ₀) η).real
          (Set.Ioi c_B)) =
      binaryBayesRiskFun (cdf (gaussianReal 0 1)
        ((gaussPostMeanNoisyMean n σ₀ σ η - c_B) / √(gaussPostVarNoisyMean n σ₀ σ))) := by
    filter_upwards [gaussNoisyMean_paramPosterior hn hσ₀ σ] with η hη
    rw [hη, measureReal_Ioi_gaussianReal_eq_cdf _ hv_ne]; rfl
  rw [integral_congr_ae hae, gaussNoisyMeanKernel_comp_prior hn hσ₀ σ]

/-- The centered residual vector $R \sim \mathrm{gaussResidualLaw}\,n$ has sample mean $0$
almost surely. -/
theorem gaussResidualLaw_map_sampleMean {n : ℕ} (hn : 0 < n) :
    (gaussResidualLaw n).map (fun r : EuclideanSpace ℝ (Fin n) ↦ sampleMean r.ofLp) =
      Measure.dirac 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set C : Matrix (Fin n) (Fin n) ℝ :=
    (1 : Matrix (Fin n) (Fin n) ℝ) - (1 / (n : ℝ)) • Matrix.of fun _ _ ↦ (1 : ℝ)
  have hC_psd : C.PosSemidef := by
    have hCt : Cᵀ = C := by ext i j; simp [C, Matrix.one_apply, eq_comm]
    have hCC : C * C = C := by
      ext i j
      simp only [C, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul, mul_one, mul_sub, sub_mul, Finset.sum_sub_distrib,
        ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hn_pos.ne']; ring
    rw [show C = C * 1 * Cᴴ by rw [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial,
      hCt, hCC]]
    exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same C
  have hzero_mat : rowMeanMat n * C * (rowMeanMat n)ᵀ = 0 := by
    ext u v; cases u; cases v
    have hrow : ∀ j : Fin n, (rowMeanMat n * C) () j = 0 := fun j ↦ by
      simp only [rowMeanMat, C, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, mul_sub, Finset.sum_sub_distrib,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']; ring
    simp [Matrix.mul_apply, hrow]
  rw [gaussResidualLaw_def,
    show (fun r : EuclideanSpace ℝ (Fin n) ↦ sampleMean r.ofLp) =
      (fun u : EuclideanSpace ℝ Unit ↦ u ()) ∘ (fun r ↦ (rowMeanMat n).toEuclideanLin r + 0) by
      funext r; simp [rowMeanMat_toEuclideanLin],
    ← Measure.map_map (by fun_prop) (by fun_prop),
    map_affine_multivariateGaussian 0 hC_psd (rowMeanMat n) 0, map_zero, add_zero, hzero_mat,
    multivariateGaussian_zero_right]
  rw [Measure.map_dirac' (by fun_prop)]
  rfl

/-- Conditional law of $\bar X \mid \eta$ under noisy mean release
(`supp_body.tex:567-580`):
$\bar X \mid \eta \sim \mathcal{N}(\tilde a \eta, v_{\bar X}(1 - \tilde a))$ with
$\tilde a = v_{\bar X} / (v_{\bar X} + \sigma^2)$. -/
theorem gaussNoisyMean_dataPosterior_map_sampleMean {n : ℕ} (hn : 0 < n) (σ₀ σ : ℝ) :
    ∀ᵐ η ∂(gaussNoisyMeanKernel n σ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀),
      (dataPosterior (gaussDataKernel n) (gaussNoisyMeanKernel n σ) (gaussPrior σ₀) η).map
          (fun x ↦ sampleMean x.ofLp) =
        gaussianReal ((gaussMeanPredVar n σ₀ / (gaussMeanPredVar n σ₀ + σ ^ 2)) * η)
          (NNReal.mk
            (gaussMeanPredVar n σ₀ *
              (1 - gaussMeanPredVar n σ₀ / (gaussMeanPredVar n σ₀ + σ ^ 2)))
            (gaussCondVar_nonneg (gaussMeanPredVar_pos hn σ₀) (sq_nonneg σ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmean_add : ∀ (r : EuclideanSpace ℝ (Fin n)) (u : ℝ),
      sampleMean (r + WithLp.toLp 2 fun _ : Fin n ↦ u).ofLp = sampleMean r.ofLp + u := by
    intro r u
    simp only [sampleMean_apply, WithLp.ofLp_add, Pi.add_apply, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  filter_upwards [gaussNoisyMean_dataPosterior hn σ₀ σ] with η hη
  rw [hη, Measure.map_map (measurable_sampleMean_euclidean n) (by fun_prop),
    show (fun x ↦ sampleMean x.ofLp) ∘
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.1 + WithLp.toLp 2 fun _ : Fin n ↦ p.2) =
      (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘
        Prod.map (fun r : EuclideanSpace ℝ (Fin n) ↦ sampleMean r.ofLp) id by
      funext ⟨r, u⟩; exact hmean_add r u,
    ← Measure.map_map (by fun_prop)
      ((measurable_sampleMean_euclidean n).prodMap measurable_id),
    ← Measure.map_prod_map _ _ (measurable_sampleMean_euclidean n) measurable_id,
    Measure.map_id, gaussResidualLaw_map_sampleMean hn]
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, Measure.prod_apply (hs.preimage (by fun_prop)),
    lintegral_dirac]
  simp [Set.preimage]

/-- Section S5 (Case 4, noisy mean release, Eve mean adversary, $\sigma > 0$,
`supp_body.tex:564-601`): 1D Gaussian integral reduction over $\eta$. -/
theorem gaussNoisyMean_eveMeanBayesRiskReal {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {σ : ℝ} (hσ : 0 < σ) (c_E : ℝ) :
    eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussNoisyMeanKernel n σ) (gaussPrior σ₀) =
      ∫ η, binaryBayesRiskFun
        (cdf (gaussianReal 0 1)
          (((gaussMeanPredVar n σ₀ / (gaussMeanPredVar n σ₀ + σ ^ 2)) * η - c_E) /
            √(gaussMeanPredVar n σ₀ *
              (1 - gaussMeanPredVar n σ₀ / (gaussMeanPredVar n σ₀ + σ ^ 2)))))
        ∂(gaussianReal 0 (NNReal.mk (σ₀ ^ 2 + gaussNoisyMeanNoiseVar n σ)
          (add_nonneg (sq_nonneg σ₀) (gaussNoisyMeanNoiseVar_pos hn σ).le))) := by
  rw [gaussEveMeanBayesRiskReal_eq_integral]
  have hvX := gaussMeanPredVar_pos hn σ₀
  set vX := gaussMeanPredVar n σ₀
  set a := vX / (vX + σ ^ 2)
  have hcond_pos : 0 < vX * (1 - a) := by
    have hlt : a < 1 := (div_lt_one (by positivity)).mpr (by nlinarith [sq_pos_of_pos hσ])
    exact mul_pos hvX (sub_pos.mpr hlt)
  have hcond_ne : NNReal.mk (vX * (1 - a)) (gaussCondVar_nonneg hvX (sq_nonneg σ)) ≠ 0 :=
    fun h ↦ hcond_pos.ne' (congrArg NNReal.toReal h)
  have hae : ∀ᵐ η ∂(gaussNoisyMeanKernel n σ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀),
      binaryBayesRiskFun
        ((dataPosterior (gaussDataKernel n) (gaussNoisyMeanKernel n σ) (gaussPrior σ₀) η).real
          {x | c_E < sampleMean x.ofLp}) =
      binaryBayesRiskFun (cdf (gaussianReal 0 1)
        ((a * η - c_E) / √(vX * (1 - a)))) := by
    filter_upwards [gaussNoisyMean_dataPosterior_map_sampleMean hn σ₀ σ] with η hη
    have hpre : {x : EuclideanSpace ℝ (Fin n) | c_E < sampleMean x.ofLp} =
        (fun x : EuclideanSpace ℝ (Fin n) ↦ sampleMean x.ofLp) ⁻¹' Set.Ioi c_E := rfl
    rw [hpre, ← map_measureReal_apply (measurable_sampleMean_euclidean n) measurableSet_Ioi, hη,
      measureReal_Ioi_gaussianReal_eq_cdf _ hcond_ne]; rfl
  rw [integral_congr_ae hae, gaussNoisyMeanKernel_comp_prior hn hσ₀ σ]

/-- Section S5 (Case 4, noisy mean release, Eve mean adversary at $\sigma = 0$,
`sections/gaussian_example_v5.tex:123, 194`, `supp_body.tex:566-601`): releasing $\bar X$
noiselessly gives Eve full knowledge of $\bar X$, so $R_E(\pi, q_0^{\mathrm{mean}}) = 0$. -/
theorem gaussNoisyMean_zero_eveMeanBayesRiskReal {n : ℕ} (hn : 0 < n) (σ₀ c_E : ℝ) :
    eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussNoisyMeanKernel n 0) (gaussPrior σ₀) = 0 := by
  rw [gaussEveMeanBayesRiskReal_eq_integral]
  have hvX := gaussMeanPredVar_pos hn σ₀
  have hae : ∀ᵐ η ∂(gaussNoisyMeanKernel n 0 ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀),
      binaryBayesRiskFun
        ((dataPosterior (gaussDataKernel n) (gaussNoisyMeanKernel n 0) (gaussPrior σ₀) η).real
          {x | c_E < sampleMean x.ofLp}) = 0 := by
    filter_upwards [gaussNoisyMean_dataPosterior_map_sampleMean hn σ₀ 0] with η hη
    have hpre : {x : EuclideanSpace ℝ (Fin n) | c_E < sampleMean x.ofLp} =
        (fun x : EuclideanSpace ℝ (Fin n) ↦ sampleMean x.ofLp) ⁻¹' Set.Ioi c_E := rfl
    rw [hpre, ← map_measureReal_apply (measurable_sampleMean_euclidean n) measurableSet_Ioi, hη]
    have hdir : gaussianReal ((gaussMeanPredVar n σ₀ / (gaussMeanPredVar n σ₀ + (0 : ℝ) ^ 2)) * η)
        (NNReal.mk (gaussMeanPredVar n σ₀ *
          (1 - gaussMeanPredVar n σ₀ / (gaussMeanPredVar n σ₀ + (0 : ℝ) ^ 2)))
          (gaussCondVar_nonneg hvX (sq_nonneg 0))) = Measure.dirac η := by
      have hm : (gaussMeanPredVar n σ₀ / (gaussMeanPredVar n σ₀ + (0 : ℝ) ^ 2)) * η = η := by
        simp [div_self hvX.ne']
      have hv : NNReal.mk (gaussMeanPredVar n σ₀ *
          (1 - gaussMeanPredVar n σ₀ / (gaussMeanPredVar n σ₀ + (0 : ℝ) ^ 2)))
          (gaussCondVar_nonneg hvX (sq_nonneg 0)) = 0 := by
        apply NNReal.coe_injective; simp [div_self hvX.ne']
      rw [hm, hv, gaussianReal_zero_var]
    rw [hdir, measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi]
    by_cases hmem : η ∈ Set.Ioi c_E
    · simp [Set.indicator_of_mem hmem, binaryBayesRiskFun_def]
    · simp [Set.indicator_of_notMem hmem, binaryBayesRiskFun_def]
  rw [integral_congr_ae hae, integral_zero]

/-! #### Exact Equivalence $q_\sigma^{\mathrm{full}}$ vs. $q_{\sigma / \sqrt{n}}^{\mathrm{mean}}$
(`sections/gaussian_example_v5.tex:123`) -/

/-- Bob's exact equivalence: $R_B(\pi, q_\sigma^{\mathrm{full}})
= R_B(\pi, q_{\sigma / \sqrt{n}}^{\mathrm{mean}})$. -/
theorem gaussNoisyFull_bobBayesRiskReal_eq_noisyMean {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (σ c_B : ℝ) :
    bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (gaussNoisyFullKernel n σ) (gaussPrior σ₀) =
      bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (gaussNoisyMeanKernel n (σ / √(n : ℝ))) (gaussPrior σ₀) := by
  rw [gaussNoisyFull_bobBayesRiskReal hn hσ₀ σ c_B,
    gaussNoisyMean_bobBayesRiskReal hn hσ₀ (σ / √(n : ℝ)) c_B]
  simp_rw [gaussPostVarNoisyFull_eq_noisyMean hn σ₀ σ,
    gaussPostMeanNoisyFull_eq_noisyMean hn σ₀ σ]
  congr 1; congr 1
  exact NNReal.coe_injective (gaussMeanPredVarNoisy_eq_noisyMean hn σ₀ σ)

/-- Eve's exact equivalence against the sample mean: $R_E(\pi, q_\sigma^{\mathrm{full}})
= R_E(\pi, q_{\sigma / \sqrt{n}}^{\mathrm{mean}})$. -/
theorem gaussNoisyFull_eveMeanBayesRiskReal_eq_noisyMean {n : ℕ} (hn : 0 < n)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) {σ : ℝ} (hσ : 0 ≤ σ) (c_E : ℝ) :
    eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussNoisyFullKernel n σ) (gaussPrior σ₀) =
      eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussNoisyMeanKernel n (σ / √(n : ℝ))) (gaussPrior σ₀) := by
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · simp [gaussNoisyFull_zero_eveMeanBayesRiskReal, gaussNoisyMean_zero_eveMeanBayesRiskReal hn]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hσn : 0 < σ / √(n : ℝ) := div_pos hσ_pos (Real.sqrt_pos.mpr hn_pos)
    rw [gaussNoisyFull_eveMeanBayesRiskReal hn hσ₀ hσ_pos c_E,
      gaussNoisyMean_eveMeanBayesRiskReal hn hσ₀ hσn c_E]
    have hsq : (σ / √(n : ℝ)) ^ 2 = σ ^ 2 / (n : ℝ) := by
      rw [div_pow, Real.sq_sqrt hn_pos.le]
    simp_rw [hsq]
    congr 1; congr 1
    exact NNReal.coe_injective (gaussMeanPredVarNoisy_eq_noisyMean hn σ₀ σ)

/-- Alice's exact equivalence against the sample mean (`sections/gaussian_example_v5.tex:123`):
$R_A(\pi, q_\sigma^{\mathrm{full}}) = R_A(\pi, q_{\sigma / \sqrt{n}}^{\mathrm{mean}})$. -/
theorem gaussNoisyFull_aliceMeanBayesRiskReal_eq_noisyMean {n : ℕ} (hn : 0 < n)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) {σ : ℝ} (hσ : 0 ≤ σ) (c_B c_E lam : ℝ) :
    aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussNoisyFullKernel n σ) lam (gaussPrior σ₀) =
      aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussNoisyMeanKernel n (σ / √(n : ℝ))) lam (gaussPrior σ₀) := by
  rw [aliceBayesRiskReal_def, aliceBayesRiskReal_def,
    gaussNoisyFull_bobBayesRiskReal_eq_noisyMean hn hσ₀ σ c_B,
    gaussNoisyFull_eveMeanBayesRiskReal_eq_noisyMean hn hσ₀ hσ c_E]

/-! #### Blackwell Noise Monotonicity and $\sigma = 0$ Noisy-Mean Dominance
(`sections/gaussian_example_v5.tex:123, 194`, `sections/agents_v5.tex:280-281`) -/

/-- Additive Gaussian factorization of `gaussNoisyMeanKernel` for $0 \le \sigma_1 \le \sigma_2$. -/
theorem gaussNoisyMeanKernel_comp_shift (n : ℕ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (h : σ₁ ≤ σ₂) :
    gaussNoisyMeanKernel n σ₂ =
      gaussShiftKernel (NNReal.mk (σ₂ ^ 2 - σ₁ ^ 2) (by nlinarith)) ∘ₖ
        gaussNoisyMeanKernel n σ₁ := by
  ext x s hs
  rw [Kernel.comp_apply, gaussNoisyMeanKernel_apply, gaussNoisyMeanKernel_apply,
    gaussShiftKernel_def]
  have h' := bind_gaussianReal_affine (sampleMean x.ofLp) (NNReal.mk (σ₁ ^ 2) (sq_nonneg σ₁))
    0 1 (NNReal.mk (σ₂ ^ 2 - σ₁ ^ 2) (by nlinarith))
  simp only [zero_add, one_mul, one_pow] at h'
  have hbind : (gaussianReal (sampleMean x.ofLp) (NNReal.mk (σ₁ ^ 2) (sq_nonneg σ₁))).bind
      (fun θ ↦ gaussianReal θ (NNReal.mk (σ₂ ^ 2 - σ₁ ^ 2) (by nlinarith))) =
      gaussianReal (sampleMean x.ofLp) (NNReal.mk (σ₂ ^ 2) (sq_nonneg σ₂)) := by
    rw [h']; congr 1; apply NNReal.coe_injective; simp
  exact congrFun (congrArg DFunLike.coe hbind.symm) s

/-- Additive Gaussian factorization of `gaussNoisyFullKernel` for $0 \le \sigma_1 \le \sigma_2$. -/
theorem gaussNoisyFullKernel_comp_noise (n : ℕ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (h : σ₁ ≤ σ₂) :
    gaussNoisyFullKernel n σ₂ =
      gaussNoisyFullKernel n (√(σ₂ ^ 2 - σ₁ ^ 2)) ∘ₖ gaussNoisyFullKernel n σ₁ := by
  have hd : 0 ≤ σ₂ ^ 2 - σ₁ ^ 2 := by nlinarith
  set τ : ℝ := √(σ₂ ^ 2 - σ₁ ^ 2)
  have hτ2 : τ ^ 2 = σ₂ ^ 2 - σ₁ ^ 2 := Real.sq_sqrt hd
  ext x s hs
  rw [Kernel.comp_apply, gaussNoisyFullKernel_apply, gaussNoisyFullKernel_apply,
    Measure.bind_apply hs (Kernel.aemeasurable _)]
  have hconv : (multivariateGaussian x (σ₁ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) ∗
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (τ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) =
      multivariateGaussian x (σ₂ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [multivariateGaussian_conv_multivariateGaussian _ _
      (Matrix.PosSemidef.one.smul (sq_nonneg σ₁)) (Matrix.PosSemidef.one.smul (sq_nonneg τ)),
      add_zero, ← add_smul, hτ2, add_sub_cancel]
  rw [← hconv, Measure.conv, Measure.map_apply measurable_add hs,
    Measure.prod_apply (hs.preimage measurable_add)]
  refine lintegral_congr fun y ↦ ?_
  rw [gaussNoisyFullKernel_apply,
    show multivariateGaussian y (τ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (τ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))).map (fun z ↦ y + z) by
      simpa using (map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Matrix.PosSemidef.one.smul (sq_nonneg τ)) y 1).symm,
    Measure.map_apply (measurable_const_add y) hs]; rfl

/-- Blackwell sufficiency in noise level for `gaussNoisyMeanKernel`. -/
theorem isBlackwellSufficient_gaussNoisyMeanKernel (n : ℕ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁)
    (h : σ₁ ≤ σ₂) :
    IsBlackwellSufficient (gaussNoisyMeanKernel n σ₁) (gaussNoisyMeanKernel n σ₂) :=
  isBlackwellSufficient_iff.mpr ⟨gaussShiftKernel (NNReal.mk (σ₂ ^ 2 - σ₁ ^ 2) (by nlinarith)),
    inferInstance, gaussNoisyMeanKernel_comp_shift n hσ₁ h⟩

/-- Blackwell sufficiency in noise level for `gaussNoisyFullKernel`. -/
theorem isBlackwellSufficient_gaussNoisyFullKernel (n : ℕ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁)
    (h : σ₁ ≤ σ₂) :
    IsBlackwellSufficient (gaussNoisyFullKernel n σ₁) (gaussNoisyFullKernel n σ₂) :=
  isBlackwellSufficient_iff.mpr ⟨gaussNoisyFullKernel n (√(σ₂ ^ 2 - σ₁ ^ 2)),
    inferInstance, gaussNoisyFullKernel_comp_noise n hσ₁ h⟩

/-- Bob's Bayes risk under `gaussNoisyMeanKernel` is monotone nondecreasing in $\sigma \ge 0$. -/
theorem gaussNoisyMean_bobBayesRiskReal_mono (n : ℕ) (σ₀ c_B : ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁)
    (h : σ₁ ≤ σ₂) :
    bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (gaussNoisyMeanKernel n σ₁) (gaussPrior σ₀) ≤
      bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (gaussNoisyMeanKernel n σ₂) (gaussPrior σ₀) :=
  bobBayesRiskReal_mono_of_blackwell (gaussBobLoss c_B) (gaussDataKernel n)
    (isBlackwellSufficient_gaussNoisyMeanKernel n hσ₁ h) (gaussPrior σ₀) (gaussBobLoss_le_one c_B)

/-- Eve's mean-adversary risk under `gaussNoisyMeanKernel` is monotone nondecreasing in
$\sigma \ge 0$. -/
theorem gaussNoisyMean_eveMeanBayesRiskReal_mono (n : ℕ) (σ₀ c_E : ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁)
    (h : σ₁ ≤ σ₂) :
    eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussNoisyMeanKernel n σ₁) (gaussPrior σ₀) ≤
      eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussNoisyMeanKernel n σ₂) (gaussPrior σ₀) :=
  eveBayesRiskReal_mono_of_blackwell (gaussEveMeanLoss c_E) (gaussDataKernel n)
    (isBlackwellSufficient_gaussNoisyMeanKernel n hσ₁ h) (gaussPrior σ₀)
    (gaussEveMeanLoss_le_one c_E)

/-- Eve's max-adversary risk under `gaussNoisyMeanKernel` is monotone nondecreasing in
$\sigma \ge 0$. -/
theorem gaussNoisyMean_eveMaxBayesRiskReal_mono {n : ℕ} (hn : 0 < n) (σ₀ c_E : ℝ) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (h : σ₁ ≤ σ₂) :
    eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (gaussNoisyMeanKernel n σ₁) (gaussPrior σ₀) ≤
      eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (gaussNoisyMeanKernel n σ₂) (gaussPrior σ₀) :=
  eveBayesRiskReal_mono_of_blackwell (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
    (isBlackwellSufficient_gaussNoisyMeanKernel n hσ₁ h) (gaussPrior σ₀)
    (gaussEveMaxLoss_le_one hn c_E)

/-- Bob's Bayes risk under `gaussNoisyFullKernel` is monotone nondecreasing in $\sigma \ge 0$. -/
theorem gaussNoisyFull_bobBayesRiskReal_mono (n : ℕ) (σ₀ c_B : ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁)
    (h : σ₁ ≤ σ₂) :
    bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (gaussNoisyFullKernel n σ₁) (gaussPrior σ₀) ≤
      bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (gaussNoisyFullKernel n σ₂) (gaussPrior σ₀) :=
  bobBayesRiskReal_mono_of_blackwell (gaussBobLoss c_B) (gaussDataKernel n)
    (isBlackwellSufficient_gaussNoisyFullKernel n hσ₁ h) (gaussPrior σ₀) (gaussBobLoss_le_one c_B)

/-- Eve's mean-adversary risk under `gaussNoisyFullKernel` is monotone nondecreasing in
$\sigma \ge 0$. -/
theorem gaussNoisyFull_eveMeanBayesRiskReal_mono (n : ℕ) (σ₀ c_E : ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁)
    (h : σ₁ ≤ σ₂) :
    eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussNoisyFullKernel n σ₁) (gaussPrior σ₀) ≤
      eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussNoisyFullKernel n σ₂) (gaussPrior σ₀) :=
  eveBayesRiskReal_mono_of_blackwell (gaussEveMeanLoss c_E) (gaussDataKernel n)
    (isBlackwellSufficient_gaussNoisyFullKernel n hσ₁ h) (gaussPrior σ₀)
    (gaussEveMeanLoss_le_one c_E)

/-- Eve's max-adversary risk under `gaussNoisyFullKernel` is monotone nondecreasing in
$\sigma \ge 0$. -/
theorem gaussNoisyFull_eveMaxBayesRiskReal_mono {n : ℕ} (hn : 0 < n) (σ₀ c_E : ℝ) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (h : σ₁ ≤ σ₂) :
    eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (gaussNoisyFullKernel n σ₁) (gaussPrior σ₀) ≤
      eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (gaussNoisyFullKernel n σ₂) (gaussPrior σ₀) :=
  eveBayesRiskReal_mono_of_blackwell (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
    (isBlackwellSufficient_gaussNoisyFullKernel n hσ₁ h) (gaussPrior σ₀)
    (gaussEveMaxLoss_le_one hn c_E)

/-- Zero-noise mean release $q_0^{\mathrm{mean}}$ equals deterministic release of $\bar X$. -/
theorem gaussNoisyMeanKernel_zero (n : ℕ) :
    gaussNoisyMeanKernel n 0 =
      Kernel.deterministic (fun x : EuclideanSpace ℝ (Fin n) ↦ sampleMean x.ofLp)
        (measurable_sampleMean_euclidean n) := by
  ext x s hs
  rw [gaussNoisyMeanKernel_apply, Kernel.deterministic_apply,
    show NNReal.mk ((0 : ℝ) ^ 2) (sq_nonneg 0) = 0 by apply NNReal.coe_injective; simp,
    gaussianReal_zero_var]

/-- $\sigma = 0$ noisy-mean release (`sections/gaussian_example_v5.tex:123, 194`,
`sections/agents_v5.tex:280-281`, `supp_body.tex:566-601`): for the mean adversary,
$q_0^{\mathrm{mean}}$ preserves Bob's full-release risk and yields identical $R_E = 0$ and $R_A$ to
full release. -/
theorem gaussNoisyMean_zero_dominates_full_mean {n : ℕ} (hn : 0 < n) (σ₀ c_B c_E : ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (gaussNoisyMeanKernel n 0) (gaussPrior σ₀) =
      bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (fullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) ∧
    eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussNoisyMeanKernel n 0) (gaussPrior σ₀) =
      eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (fullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) ∧
    aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussNoisyMeanKernel n 0) lam (gaussPrior σ₀) =
      aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (fullRelease (EuclideanSpace ℝ (Fin n))) lam (gaussPrior σ₀) := by
  have hdom := sufficiency_weak_dominance (gaussBobLoss c_B) (gaussEveMeanLoss c_E)
    (gaussDataKernel n) (measurable_sampleMean_euclidean n)
    (isSufficientStatistic_sampleMean_gaussDataKernel hn) (gaussPrior σ₀) hlam
    (bayesRisk_le_one_ne_top (gaussEveMeanLoss c_E) _ _ (gaussEveMeanLoss_le_one c_E))
  rw [← gaussNoisyMeanKernel_zero n] at hdom
  have hE : eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
      (gaussNoisyMeanKernel n 0) (gaussPrior σ₀) =
      eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (fullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) := by
    rw [gaussNoisyMean_zero_eveMeanBayesRiskReal hn, gaussFull_eveMeanBayesRiskReal]
  refine ⟨hdom.1, hE, ?_⟩
  rw [aliceBayesRiskReal_def, aliceBayesRiskReal_def, hdom.1, hE]

/-- $\sigma = 0$ noisy-mean dominance over full release (`sections/gaussian_example_v5.tex:194`,
`sections/agents_v5.tex:280-281`): for the maximum adversary, releasing $\bar X$ preserves Bob's
full-release risk while weakly dominating full release for Eve and Alice. -/
theorem gaussNoisyMean_zero_dominates_full_max {n : ℕ} (hn : 0 < n) (σ₀ c_B c_E : ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (gaussNoisyMeanKernel n 0) (gaussPrior σ₀) =
      bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (fullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) ∧
    eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (fullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) ≤
      eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (gaussNoisyMeanKernel n 0) (gaussPrior σ₀) ∧
    aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (gaussNoisyMeanKernel n 0) lam (gaussPrior σ₀) ≤
      aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (fullRelease (EuclideanSpace ℝ (Fin n))) lam (gaussPrior σ₀) := by
  have hdom := sufficiency_weak_dominance (gaussBobLoss c_B) (gaussEveMaxLoss hn c_E)
    (gaussDataKernel n) (measurable_sampleMean_euclidean n)
    (isSufficientStatistic_sampleMean_gaussDataKernel hn) (gaussPrior σ₀) hlam
    (bayesRisk_le_one_ne_top (gaussEveMaxLoss hn c_E) _ _ (gaussEveMaxLoss_le_one hn c_E))
  rwa [← gaussNoisyMeanKernel_zero n] at hdom

/-! #### Noisy-Mean Maximum Adversary: Naive Marginalisation Check and Exact Residual Formula
(`supp_body.tex:607-643`) -/

/-- The naive $\theta \mid \eta$ marginalisation formula discussed and refuted in
`supp_body.tex:607-614`:
$p_E^{\mathrm{naive}}(\eta) = 1 - \mathbb{E}_{\theta \mid \eta}[\Phi(c_E - \theta)^n]$. -/
def gaussNoisyMeanMaxProbNaive (n : ℕ) (σ₀ σ c_E η : ℝ) : ℝ :=
  1 - ∫ θ, (cdf (gaussianReal 0 1) (c_E - θ)) ^ n
    ∂(paramPosterior (gaussDataKernel n) (gaussNoisyMeanKernel n σ) (gaussPrior σ₀) η)

lemma gaussNoisyMeanMaxProbNaive_def (n : ℕ) (σ₀ σ c_E η : ℝ) :
    gaussNoisyMeanMaxProbNaive n σ₀ σ c_E η =
      1 - ∫ θ, (cdf (gaussianReal 0 1) (c_E - θ)) ^ n
        ∂(paramPosterior (gaussDataKernel n) (gaussNoisyMeanKernel n σ) (gaussPrior σ₀) η) := by
  rfl

/-- Exact Normal–Normal CDF expectation identity:
$\int \Phi(c - \theta)\,\mathcal{N}(m, v)(\mathrm{d}\theta) = \Phi((c - m) / \sqrt{v + 1})$. -/
theorem integral_cdf_sub_gaussianReal (m : ℝ) {v : ℝ} (hv : 0 ≤ v) (c : ℝ) :
    ∫ θ, cdf (gaussianReal 0 1) (c - θ) ∂(gaussianReal m (NNReal.mk v hv)) =
      cdf (gaussianReal 0 1) ((c - m) / √(v + 1)) := by
  have hbind : (gaussianReal m (NNReal.mk v hv)).bind (fun θ ↦ gaussianReal θ 1) =
      gaussianReal m (NNReal.mk v hv + 1) := by
    simpa using bind_gaussianReal_affine m (NNReal.mk v hv) 0 1 1
  have h1ne : (NNReal.mk v hv + 1 : ℝ≥0) ≠ 0 := by
    intro h
    have h0 : v + 1 = 0 := by simpa using congrArg NNReal.toReal h
    linarith
  have hmeas_g : Measurable (fun θ : ℝ ↦ gaussianReal θ 1) :=
    measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)
  have hreal : ((gaussianReal m (NNReal.mk v hv)).bind (fun θ ↦ gaussianReal θ 1)).real
      (Set.Iic c) = ∫ θ, cdf (gaussianReal 0 1) (c - θ) ∂(gaussianReal m (NNReal.mk v hv)) := by
    rw [measureReal_def, Measure.bind_apply measurableSet_Iic hmeas_g.aemeasurable,
      toReal_lintegral_prob_eq_integral _ (f := fun θ ↦ (gaussianReal θ 1) (Set.Iic c))
        ((Measure.measurable_coe measurableSet_Iic).comp hmeas_g) (fun _ ↦ prob_le_one)]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only
    rw [← measureReal_def, ← cdf_eq_real, cdf_gaussianReal_eq_cdf_zero_one _ one_ne_zero]
    simp
  rw [← hreal, hbind, ← cdf_eq_real, cdf_gaussianReal_eq_cdf_zero_one _ h1ne]
  simp

/-- **Strict overestimation of naive $\theta \mid \eta$ marginalisation**
(`supp_body.tex:607-614`, `arXiv:2603.04199v2`): at $n = 1$, $\sigma_0 = 1$, $\sigma = 1$,
$c_E = 0$, the naive formula $p_E^{\mathrm{naive}}(\eta) = \Phi(\eta / \sqrt{15})$ disagrees a.e.
for $\eta \neq 0$ with the true posterior probability $p_E(\eta) = \Phi(\sqrt{2 / 3}\,\eta)$, and
strictly overestimates Eve's integrated Bayes risk:
$R_E(\pi, q_1^{\mathrm{mean}}) < \int r(p_E^{\mathrm{naive}}(\eta))\,\mathrm{d}\eta$. -/
theorem gaussNoisyMean_max_naive_overestimates :
    (∀ᵐ η ∂(gaussNoisyMeanKernel 1 1 ∘ₘ gaussDataKernel 1 ∘ₘ gaussPrior 1),
      (dataPosterior (gaussDataKernel 1) (gaussNoisyMeanKernel 1 1) (gaussPrior 1) η).real
          {x | (0 : ℝ) < Finset.univ.sup' ⟨⟨0, Nat.zero_lt_one⟩, Finset.mem_univ _⟩ x.ofLp} =
        cdf (gaussianReal 0 1) (√(2 / 3 : ℝ) * η) ∧
      gaussNoisyMeanMaxProbNaive 1 1 1 0 η =
        cdf (gaussianReal 0 1) (η / √(15 : ℝ)) ∧
      (η ≠ 0 →
        (dataPosterior (gaussDataKernel 1) (gaussNoisyMeanKernel 1 1) (gaussPrior 1) η).real
            {x | (0 : ℝ) < Finset.univ.sup' ⟨⟨0, Nat.zero_lt_one⟩, Finset.mem_univ _⟩ x.ofLp} ≠
          gaussNoisyMeanMaxProbNaive 1 1 1 0 η)) ∧
    eveBayesRiskReal (gaussEveMaxLoss Nat.zero_lt_one 0) (gaussDataKernel 1)
        (gaussNoisyMeanKernel 1 1) (gaussPrior 1) <
      ∫ η, binaryBayesRiskFun (gaussNoisyMeanMaxProbNaive 1 1 1 0 η)
        ∂(gaussNoisyMeanKernel 1 1 ∘ₘ gaussDataKernel 1 ∘ₘ gaussPrior 1) := by
  have h1_max_eq_mean : ∀ x : EuclideanSpace ℝ (Fin 1),
      Finset.univ.sup' ⟨⟨0, Nat.zero_lt_one⟩, Finset.mem_univ _⟩ x.ofLp = sampleMean x.ofLp := by
    intro x; simp [sampleMean_apply]
  have hcoeff : (1 : ℝ) / √(15 : ℝ) < √(2 / 3 : ℝ) := by
    have hsq : ((1 : ℝ) / √(15 : ℝ)) ^ 2 < (√(2 / 3 : ℝ)) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (2 / 3 : ℝ),
      div_nonneg zero_le_one (Real.sqrt_nonneg (15 : ℝ))]
  have hpoint_lt : ∀ η : ℝ, η ≠ 0 →
      cdf (gaussianReal 0 1) (√(2 / 3 : ℝ) * η) ≠ cdf (gaussianReal 0 1) (η / √(15 : ℝ)) ∧
      binaryBayesRiskFun (cdf (gaussianReal 0 1) (√(2 / 3 : ℝ) * η)) <
        binaryBayesRiskFun (cdf (gaussianReal 0 1) (η / √(15 : ℝ))) := fun η hη ↦ by
    have hsm := strictMono_cdf_gaussianReal 0 one_ne_zero
    have hhalf : cdf (gaussianReal 0 1) 0 = 1 / 2 := cdf_gaussianReal_self 0 one_ne_zero
    rcases lt_or_gt_of_ne hη with hneg | hpos
    · have h1 : √(2 / 3 : ℝ) * η < η / √(15 : ℝ) := by
        rw [show η / √(15 : ℝ) = (1 / √(15 : ℝ)) * η by ring]
        exact mul_lt_mul_of_neg_right hcoeff hneg
      have h2 : η / √(15 : ℝ) < 0 := div_neg_of_neg_of_pos hneg (Real.sqrt_pos.mpr (by norm_num))
      have hc1 : cdf (gaussianReal 0 1) (√(2 / 3 : ℝ) * η) <
          cdf (gaussianReal 0 1) (η / √(15 : ℝ)) := hsm h1
      have hc2 : cdf (gaussianReal 0 1) (η / √(15 : ℝ)) < 1 / 2 := hhalf ▸ hsm h2
      refine ⟨hc1.ne, ?_⟩
      rw [binaryBayesRiskFun_def, binaryBayesRiskFun_def, min_eq_left (by linarith),
        min_eq_left (by linarith)]
      exact hc1
    · have h1 : η / √(15 : ℝ) < √(2 / 3 : ℝ) * η := by
        rw [show η / √(15 : ℝ) = (1 / √(15 : ℝ)) * η by ring]
        exact mul_lt_mul_of_pos_right hcoeff hpos
      have h2 : 0 < η / √(15 : ℝ) := div_pos hpos (Real.sqrt_pos.mpr (by norm_num))
      have hc1 : cdf (gaussianReal 0 1) (η / √(15 : ℝ)) <
          cdf (gaussianReal 0 1) (√(2 / 3 : ℝ) * η) := hsm h1
      have hc2 : 1 / 2 < cdf (gaussianReal 0 1) (η / √(15 : ℝ)) := hhalf ▸ hsm h2
      refine ⟨hc1.ne', ?_⟩
      rw [binaryBayesRiskFun_def, binaryBayesRiskFun_def, min_eq_right (by linarith),
        min_eq_right (by linarith)]
      linarith
  have hae_eval : ∀ᵐ η ∂(gaussNoisyMeanKernel 1 1 ∘ₘ gaussDataKernel 1 ∘ₘ gaussPrior 1),
      (dataPosterior (gaussDataKernel 1) (gaussNoisyMeanKernel 1 1) (gaussPrior 1) η).real
          {x | (0 : ℝ) < Finset.univ.sup' ⟨⟨0, Nat.zero_lt_one⟩, Finset.mem_univ _⟩ x.ofLp} =
        cdf (gaussianReal 0 1) (√(2 / 3 : ℝ) * η) ∧
      gaussNoisyMeanMaxProbNaive 1 1 1 0 η =
        cdf (gaussianReal 0 1) (η / √(15 : ℝ)) := by
    filter_upwards [gaussNoisyMean_dataPosterior_map_sampleMean Nat.zero_lt_one 1 1,
        gaussNoisyMean_paramPosterior Nat.zero_lt_one zero_lt_one 1] with η hdata hparam
    constructor
    · have hset : {x : EuclideanSpace ℝ (Fin 1) |
          (0 : ℝ) < Finset.univ.sup' ⟨⟨0, Nat.zero_lt_one⟩, Finset.mem_univ _⟩ x.ofLp} =
          (fun x : EuclideanSpace ℝ (Fin 1) ↦ sampleMean x.ofLp) ⁻¹' Set.Ioi 0 := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, h1_max_eq_mean x]
      rw [hset,
        ← map_measureReal_apply (measurable_sampleMean_euclidean 1) measurableSet_Ioi, hdata]
      have hvar_eq : gaussMeanPredVar 1 1 *
          (1 - gaussMeanPredVar 1 1 / (gaussMeanPredVar 1 1 + (1 : ℝ) ^ 2)) = 2 / 3 := by
        simp [gaussMeanPredVar_def]; norm_num
      have hmean_eq : (gaussMeanPredVar 1 1 / (gaussMeanPredVar 1 1 + (1 : ℝ) ^ 2)) * η =
          (2 / 3 : ℝ) * η := by
        simp [gaussMeanPredVar_def]; norm_num
      have hne : NNReal.mk (gaussMeanPredVar 1 1 *
          (1 - gaussMeanPredVar 1 1 / (gaussMeanPredVar 1 1 + (1 : ℝ) ^ 2)))
          (gaussCondVar_nonneg (gaussMeanPredVar_pos Nat.zero_lt_one 1) (sq_nonneg 1)) ≠ 0 := by
        intro h; have := congrArg NNReal.toReal h; rw [NNReal.coe_mk, hvar_eq] at this
        norm_num at this
      rw [measureReal_Ioi_gaussianReal_eq_cdf _ hne, NNReal.coe_mk, hvar_eq, hmean_eq, sub_zero]
      congr 1
      have hsq : √(2 / 3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      rw [div_eq_iff hsq, mul_assoc, mul_comm η, ← mul_assoc, Real.mul_self_sqrt (by norm_num)]
    · rw [gaussNoisyMeanMaxProbNaive_def, hparam]
      simp_rw [pow_one]
      rw [integral_cdf_sub_gaussianReal]
      have hv_eq : gaussPostVarNoisyMean 1 1 1 = 2 / 3 := by
        simp [gaussPostVarNoisyMean_def, gaussNoisyMeanNoiseVar_def]; norm_num
      have hm_eq : gaussPostMeanNoisyMean 1 1 1 η = η / 3 := by
        simp [gaussPostMeanNoisyMean_def, gaussNoisyMeanNoiseVar_def, hv_eq]; ring
      rw [hv_eq, hm_eq, zero_sub,
        show -(η / 3) / √((2 / 3 : ℝ) + 1) = -(η / √(15 : ℝ)) by
          have h15 : (3 : ℝ) * √((2 / 3 : ℝ) + 1) = √(15 : ℝ) := by
            calc (3 : ℝ) * √((2 / 3 : ℝ) + 1)
                = √((3 : ℝ) ^ 2) * √((2 / 3 : ℝ) + 1) := by rw [Real.sqrt_sq (by norm_num)]
              _ = √((3 : ℝ) ^ 2 * ((2 / 3 : ℝ) + 1)) := (Real.sqrt_mul (by norm_num) _).symm
              _ = √(15 : ℝ) := by norm_num
          rw [neg_div, div_div, h15],
        cdf_gaussianReal_zero_one_neg, sub_sub_cancel]
  refine ⟨?_, ?_⟩
  · filter_upwards [hae_eval] with η ⟨hact, hpr⟩
    exact ⟨hact, hpr, fun hη ↦ by rw [hact, hpr]; exact (hpoint_lt η hη).1⟩
  · rw [gaussEveMaxBayesRiskReal_eq_integral]
    have hact_int : ∫ η, binaryBayesRiskFun
        ((dataPosterior (gaussDataKernel 1) (gaussNoisyMeanKernel 1 1) (gaussPrior 1) η).real
          {x | (0 : ℝ) < Finset.univ.sup' ⟨⟨0, Nat.zero_lt_one⟩, Finset.mem_univ _⟩ x.ofLp})
        ∂(gaussNoisyMeanKernel 1 1 ∘ₘ gaussDataKernel 1 ∘ₘ gaussPrior 1) =
        ∫ η, binaryBayesRiskFun (cdf (gaussianReal 0 1) (√(2 / 3 : ℝ) * η))
          ∂(gaussianReal 0 (NNReal.mk ((1 : ℝ) ^ 2 + gaussNoisyMeanNoiseVar 1 1)
            (add_nonneg (sq_nonneg 1) (gaussNoisyMeanNoiseVar_pos Nat.zero_lt_one 1).le))) := by
      rw [integral_congr_ae (hae_eval.mono fun η ⟨hact, _⟩ ↦ congrArg binaryBayesRiskFun hact),
        gaussNoisyMeanKernel_comp_prior Nat.zero_lt_one zero_lt_one 1]
    have hpr_int : ∫ η, binaryBayesRiskFun (gaussNoisyMeanMaxProbNaive 1 1 1 0 η)
        ∂(gaussNoisyMeanKernel 1 1 ∘ₘ gaussDataKernel 1 ∘ₘ gaussPrior 1) =
        ∫ η, binaryBayesRiskFun (cdf (gaussianReal 0 1) (η / √(15 : ℝ)))
          ∂(gaussianReal 0 (NNReal.mk ((1 : ℝ) ^ 2 + gaussNoisyMeanNoiseVar 1 1)
            (add_nonneg (sq_nonneg 1) (gaussNoisyMeanNoiseVar_pos Nat.zero_lt_one 1).le))) := by
      rw [integral_congr_ae (hae_eval.mono fun η ⟨_, hpr⟩ ↦ congrArg binaryBayesRiskFun hpr),
        gaussNoisyMeanKernel_comp_prior Nat.zero_lt_one zero_lt_one 1]
    rw [hact_int, hpr_int]
    set μ := gaussianReal 0 (NNReal.mk ((1 : ℝ) ^ 2 + gaussNoisyMeanNoiseVar 1 1)
      (add_nonneg (sq_nonneg 1) (gaussNoisyMeanNoiseVar_pos Nat.zero_lt_one 1).le))
    set f : ℝ → ℝ := fun η ↦ binaryBayesRiskFun (cdf (gaussianReal 0 1) (√(2 / 3 : ℝ) * η))
    set g : ℝ → ℝ := fun η ↦ binaryBayesRiskFun (cdf (gaussianReal 0 1) (η / √(15 : ℝ)))
    have hf_cont : Continuous f :=
      continuous_binaryBayesRiskFun.comp (continuous_cdf_gaussianReal_zero_one.comp (by fun_prop))
    have hg_cont : Continuous g :=
      continuous_binaryBayesRiskFun.comp (continuous_cdf_gaussianReal_zero_one.comp (by fun_prop))
    have hf_int : Integrable f μ := Integrable.of_bound hf_cont.aestronglyMeasurable (1 / 2)
      (ae_of_all _ fun η ↦ by
        rw [Real.norm_of_nonneg (binaryBayesRiskFun_nonneg (cdf_nonneg _ _) (cdf_le_one _ _))]
        exact binaryBayesRiskFun_le_half _)
    have hg_int : Integrable g μ := Integrable.of_bound hg_cont.aestronglyMeasurable (1 / 2)
      (ae_of_all _ fun η ↦ by
        rw [Real.norm_of_nonneg (binaryBayesRiskFun_nonneg (cdf_nonneg _ _) (cdf_le_one _ _))]
        exact binaryBayesRiskFun_le_half _)
    have hdiff_nn : 0 ≤ fun η ↦ g η - f η := fun η ↦ by
      by_cases hη : η = 0
      · subst hη; simp [f, g]
      · exact (sub_pos.mpr (hpoint_lt η hη).2).le
    have hsupp_pos : 0 < μ (Function.support (fun η ↦ g η - f η)) := by
      have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (fun η ↦ g η - f η) := fun η hη ↦
        (sub_pos.mpr (hpoint_lt η (ne_of_gt hη)).2).ne'
      have hv_ne : NNReal.mk ((1 : ℝ) ^ 2 + gaussNoisyMeanNoiseVar 1 1)
          (add_nonneg (sq_nonneg 1) (gaussNoisyMeanNoiseVar_pos Nat.zero_lt_one 1).le) ≠ 0 := by
        intro h; have := congrArg NNReal.toReal h
        simp [gaussNoisyMeanNoiseVar_def] at this; norm_num at this
      have hioi : 0 < μ.real (Set.Ioi (0 : ℝ)) := by
        rw [measureReal_Ioi_gaussianReal_eq_cdf _ hv_ne, sub_self, zero_div,
          cdf_gaussianReal_self 0 one_ne_zero]
        norm_num
      have hioi_pos : 0 < μ (Set.Ioi (0 : ℝ)) :=
        pos_iff_ne_zero.mpr fun h0 ↦ by simp [measureReal_def, h0] at hioi
      exact hioi_pos.trans_le (measure_mono hsub)
    have hpos : 0 < ∫ η, (g η - f η) ∂μ :=
      (integral_pos_iff_support_of_nonneg hdiff_nn (hg_int.sub hf_int)).mpr hsupp_pos
    rw [integral_sub hg_int hf_int] at hpos
    linarith

/-- Exact 1D outer integral for Eve's maximum-adversary Bayes risk under noisy mean release
(`supp_body.tex:616-643`) for all $n > 0$, $\sigma_0 > 0$, $\sigma \in \mathbb{R}$, and $c_E$,
using the residual decomposition $X = R + \bar X \mathbf{1}_n$ from
`gaussNoisyMean_dataPosterior_real_max_le`. -/
theorem gaussNoisyMean_eveMaxBayesRiskReal {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (σ c_E : ℝ) :
    eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (gaussNoisyMeanKernel n σ) (gaussPrior σ₀) =
      ∫ η, binaryBayesRiskFun
        (1 - ∫ u, (gaussResidualLaw n).real
            {r | Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r.ofLp ≤ c_E - u}
          ∂(gaussianReal
            ((gaussMeanPredVar n σ₀ / (gaussMeanPredVar n σ₀ + σ ^ 2)) * η)
            (NNReal.mk
              (gaussMeanPredVar n σ₀ *
                (1 - gaussMeanPredVar n σ₀ / (gaussMeanPredVar n σ₀ + σ ^ 2)))
              (gaussCondVar_nonneg (gaussMeanPredVar_pos hn σ₀) (sq_nonneg σ)))))
        ∂(gaussianReal 0 (NNReal.mk (σ₀ ^ 2 + gaussNoisyMeanNoiseVar n σ)
          (add_nonneg (sq_nonneg σ₀) (gaussNoisyMeanNoiseVar_pos hn σ).le))) := by
  rw [gaussEveMaxBayesRiskReal_eq_integral]
  have hae : ∀ᵐ η ∂(gaussNoisyMeanKernel n σ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀),
      binaryBayesRiskFun
        ((dataPosterior (gaussDataKernel n) (gaussNoisyMeanKernel n σ) (gaussPrior σ₀) η).real
          {x | c_E < Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp}) =
      binaryBayesRiskFun
        (1 - ∫ u, (gaussResidualLaw n).real
            {r | Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r.ofLp ≤ c_E - u}
          ∂(gaussianReal
            ((gaussMeanPredVar n σ₀ / (gaussMeanPredVar n σ₀ + σ ^ 2)) * η)
            (NNReal.mk
              (gaussMeanPredVar n σ₀ *
                (1 - gaussMeanPredVar n σ₀ / (gaussMeanPredVar n σ₀ + σ ^ 2)))
              (gaussCondVar_nonneg (gaussMeanPredVar_pos hn σ₀) (sq_nonneg σ))))) := by
    filter_upwards [gaussNoisyMean_dataPosterior_real_max_le hn σ₀ σ c_E] with η hη
    rw [measureReal_gt_eq_one_sub_le _ (measurable_finMax_lp hn) c_E, hη]
  rw [integral_congr_ae hae, gaussNoisyMeanKernel_comp_prior hn hσ₀ σ]

end Case4NoisyMeanRelease

end Papers.arxiv_2603_04199
