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

public import Papers.arxiv_2603_04199.Framework
public import PaperLib.Statistics.Clustering.Standardization
public import PaperLib.Statistics.Nonparametric.SampleMedian
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import TauCeti.Probability.Distributions.Gaussian.LowDimension
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Bayesian Adversarial Privacy: Conjugate Gaussian Model and Conditional Laws

Formalizes the conjugate Normal–Normal model, posterior formulas, sufficiency of $\bar X$,
joint and conditional Gaussian laws for full, noisy-full, and noisy-mean mechanisms, and
$0$-$1$ Bayes risk reductions (Section 5, Sections S1–S5) of `arXiv:2603.04199v2`
(`sections/gaussian_example_v5.tex:1-49`, `supp_body.tex:1-647`), under standard Lean axioms.

## Main declarations

- Model & parameters: `gaussPrior`, `gaussDataKernel`, `gaussShiftKernel`, `gaussNoisyFullKernel`,
  `gaussNoisyMeanKernel`, `gaussXGivenThetaYKernel`, `gaussResidualLaw`, `gaussPostVar*`,
  `gaussPostMean*`, `gaussMeanPredVar*`, `gaussNoisyMeanNoiseVar`.
- Conjugacy, sufficiency & conditional laws: `normalNormal_*`, `bivariateGaussian_noise_*`,
  `gaussDataKernel_*`, `isSufficientStatistic_sampleMean_gaussDataKernel`, `gaussNoisyFull_*`,
  `indepFun_gaussResidual_theta_mean_noisyMean`, `gaussNoisyMean_*`.
- $0$-$1$ losses & Bayes risk reductions: `gaussBobLoss`, `gaussEveMeanLoss`, `gaussEveMaxLoss`,
  `isArgminEstimator_binaryMajorityRule`, `{bob,eve}BayesRiskReal_indicator_eq_integral`.

## Formalization notes

None.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Function TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Matrix

namespace Papers.arxiv_2603_04199

/-! ### Internal Gaussian Linear-Algebra and Kernel Helpers -/

section PrivateHelpers

private lemma measurable_sampleMean_lp (n : ℕ) :
    Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ sampleMean x.ofLp) := by
  simp only [sampleMean_def]; fun_prop
private lemma measurable_centerVec_lp (n : ℕ) :
    Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (centerVec x.ofLp)) := by
  rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (centerVec x.ofLp)) =
    fun x ↦ x - WithLp.toLp 2 (fun _ : Fin n ↦ sampleMean x.ofLp) by funext x; ext i; rfl]
  have := measurable_sampleMean_lp n; fun_prop
private lemma measurable_finMax_lp {n : ℕ} (hn : 0 < n) :
    Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp) := by
  have h : ∀ (s : Finset (Fin n)) (hs : s.Nonempty),
      Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ s.sup' hs x.ofLp) := fun s hs ↦ by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i => simpa using (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ x i)
    | cons i t hi ht ih =>
      rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ (Finset.cons i t hi).sup' _ x.ofLp) =
        fun x ↦ max (x i) (t.sup' ht x.ofLp) from funext fun x ↦ Finset.sup'_cons ..]
      exact (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ x i).max ih
  exact h Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
private lemma finMax_le_iff {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (c : ℝ) :
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x ≤ c ↔ ∀ i : Fin n, x i ≤ c :=
  ⟨fun h i ↦ (Finset.le_sup' x (Finset.mem_univ i)).trans h,
   fun h ↦ Finset.sup'_le _ _ fun _ _ ↦ h _⟩
private lemma gaussianReal_toNNReal (m : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    gaussianReal m v.toNNReal = gaussianReal m (NNReal.mk v hv) := by
  congr 1; exact NNReal.coe_injective (by simp [Real.coe_toNNReal _ hv])
private lemma toReal_lintegral_prob_eq_integral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f : α → ℝ≥0∞} (hf : Measurable f) (h1 : ∀ a, f a ≤ 1) :
    (∫⁻ a, f a ∂μ).toReal = ∫ a, (f a).toReal ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
    hf.ennreal_toReal.aestronglyMeasurable]
  exact congrArg ENNReal.toReal <| lintegral_congr fun a ↦
    (ENNReal.ofReal_toReal ((h1 a).trans_lt ENNReal.one_lt_top).ne).symm
private lemma comp_eq_map_snd {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} [IsFiniteMeasure μ] {K : Kernel α β} [IsMarkovKernel K]
    {ν : Measure γ} {f : γ → α × β} (hf : Measurable f) (h : μ ⊗ₘ K = ν.map f) :
    K ∘ₘ μ = ν.map (Prod.snd ∘ f) := by
  have hsnd := congrArg (Measure.map Prod.snd) h
  rw [← Measure.snd, Measure.snd_compProd, Measure.map_map measurable_snd hf] at hsnd; exact hsnd
private lemma compProd_map_kernel_eq_map_prod {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (μ : Measure α) [IsFiniteMeasure μ] (ν : Measure γ)
    [IsFiniteMeasure ν] {f : α → γ → β} (hf : Measurable (uncurry f)) (κ : Kernel α β)
    [IsFiniteKernel κ] (hκ : ∀ a, κ a = ν.map (f a)) :
    μ ⊗ₘ κ = (μ.prod ν).map (fun p : α × γ ↦ (p.1, f p.1 p.2)) := by
  have hm : Measurable (fun p : α × γ ↦ (p.1, f p.1 p.2)) := measurable_fst.prodMk hf
  ext s hs; rw [Measure.compProd_apply hs, Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  refine lintegral_congr fun a ↦ ?_
  have hfa : Measurable (f a) := hf.comp (measurable_const.prodMk measurable_id)
  rw [hκ a, Measure.map_apply hfa (measurable_prodMk_left hs)]; rfl
private lemma compProd_map_prod_equiv {α α' β β' : Type*} [MeasurableSpace α] [MeasurableSpace α']
    [MeasurableSpace β] [MeasurableSpace β'] (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α β)
    [IsFiniteKernel κ] (e₁ : α ≃ᵐ α') (e₂ : β ≃ᵐ β') :
    (μ ⊗ₘ κ).map (Prod.map e₁ e₂) =
      (μ.map e₁) ⊗ₘ ((κ.comap e₁.symm e₁.symm.measurable).map e₂) := by
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.map_apply (e₁.measurable.prodMap e₂.measurable) (hs.prod ht),
    Measure.compProd_apply_prod hs ht]
  change (μ ⊗ₘ κ) ((e₁ ⁻¹' s) ×ˢ (e₂ ⁻¹' t)) = _
  rw [Measure.compProd_apply_prod (e₁.measurable hs) (e₂.measurable ht),
    setLIntegral_map hs (Kernel.measurable_coe _ ht) e₁.measurable]
  refine setLIntegral_congr_fun (e₁.measurable hs) fun a _ ↦ ?_
  rw [Kernel.map_apply' _ e₂.measurable _ ht, Kernel.comap_apply, e₁.symm_apply_apply]
private def unitEquivReal : EuclideanSpace ℝ Unit ≃ᵐ ℝ where
  toFun x := x (); invFun r := EuclideanSpace.single () r
  left_inv x := by ext u; cases u; simp
  right_inv r := by simp
  measurable_toFun := by change Measurable (fun x : EuclideanSpace ℝ Unit ↦ x ()); fun_prop
  measurable_invFun := by
    change Measurable (EuclideanSpace.single () : ℝ → EuclideanSpace ℝ Unit)
    rw [show (EuclideanSpace.single () : ℝ → EuclideanSpace ℝ Unit) =
      fun r ↦ WithLp.toLp 2 (fun _ : Unit ↦ r) by funext r; ext u; cases u; simp]; fun_prop
private lemma map_unitEquivReal_gaussian (m : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    (multivariateGaussian (WithLp.toLp 2 fun _ : Unit ↦ m) (v • 1)).map unitEquivReal =
      gaussianReal m (NNReal.mk v hv) := by
  change (multivariateGaussian _ _).map (fun x : EuclideanSpace ℝ Unit ↦ x ()) = _
  rw [(measurePreserving_eval_multivariateGaussian
    (Matrix.PosSemidef.one.smul hv) (i := ())).map_eq]
  simpa using gaussianReal_toNNReal m hv
private def sumUnitFinEquiv (n : ℕ) :
    EuclideanSpace ℝ (Unit ⊕ Fin n) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin n) where
  toEquiv := EuclideanSpace.sumEquivProd.toEquiv.trans (unitEquivReal.toEquiv.prodCongr (.refl _))
  measurable_toFun := (unitEquivReal.measurable.prodMap measurable_id).comp
    EuclideanSpace.sumEquivProd.continuous.measurable
  measurable_invFun := EuclideanSpace.sumEquivProd.symm.continuous.measurable.comp
    (unitEquivReal.symm.measurable.prodMap measurable_id)
private lemma sumUnitFinEquiv_symm_eq (n : ℕ) :
    (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 (Sum.elim (fun _ : Unit ↦ p.1) p.2.ofLp)) = (sumUnitFinEquiv n).symm := by
  funext p; ext (u | i) <;> [cases u; skip] <;>
    simp [sumUnitFinEquiv, unitEquivReal, EuclideanSpace.sumEquivProd]
private lemma posSemidef_fromBlocks_zero {ι κ : Type*} [Finite ι] [Finite κ]
    {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ} (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    (Matrix.fromBlocks S₁ 0 0 S₂).PosSemidef := by
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite κ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext (i | i) (j | j) <;>
    [simpa using h₁.isHermitian.apply i j; simp; simp; simpa using h₂.isHermitian.apply i j],
    fun x ↦ ?_⟩
  rw [show star x ⬝ᵥ (Matrix.fromBlocks S₁ 0 0 S₂ *ᵥ x) =
    star (x ∘ Sum.inl) ⬝ᵥ (S₁ *ᵥ (x ∘ Sum.inl)) + star (x ∘ Sum.inr) ⬝ᵥ (S₂ *ᵥ (x ∘ Sum.inr))
    by simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks]]
  exact add_nonneg ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h₁).2 _)
    ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h₂).2 _)
private lemma map_sumEquivProd_multivariateGaussian_fromBlocks {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (m : EuclideanSpace ℝ (ι ⊕ κ)) {S₁ : Matrix ι ι ℝ}
    {S₂ : Matrix κ κ ℝ} (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    (multivariateGaussian m (Matrix.fromBlocks S₁ 0 0 S₂)).map EuclideanSpace.sumEquivProd =
      (multivariateGaussian (EuclideanSpace.sumEquivProd m).1 S₁).prod
        (multivariateGaussian (EuclideanSpace.sumEquivProd m).2 S₂) := by
  have h := EuclideanSpace.map_snd_fst_multivariateGaussian m (posSemidef_fromBlocks_zero h₁ h₂)
  rw [show (Matrix.fromBlocks S₁ 0 0 S₂).submatrix Sum.inr Sum.inr = S₂ from rfl,
    show m.gaussianCondKernel (Matrix.fromBlocks S₁ 0 0 S₂) =
      Kernel.const _ (multivariateGaussian (EuclideanSpace.sumEquivProd m).1 S₁) by
      ext x₂ s hs; simp only [EuclideanSpace.gaussianCondKernel_apply, Kernel.const_apply]
      rw [EuclideanSpace.gaussianCondMean_def, Matrix.gaussianCondCov_def,
        show (Matrix.fromBlocks S₁ 0 0 S₂).submatrix Sum.inl Sum.inl = S₁ from rfl,
        show (Matrix.fromBlocks S₁ 0 0 S₂).submatrix Sum.inl Sum.inr = 0 from rfl,
        show (Matrix.fromBlocks S₁ 0 0 S₂).submatrix Sum.inr Sum.inl = 0 from rfl]; simp,
    Measure.compProd_const] at h
  have hsw := congrArg (Measure.map Prod.swap) h
  rw [Measure.map_map measurable_swap (by fun_prop), Measure.prod_swap] at hsw; exact hsw
private lemma compProd_multivariateGaussian_affine {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (m₁ : EuclideanSpace ℝ ι) {S₁ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (A : Matrix κ ι ℝ) (c : EuclideanSpace ℝ κ) {S₂ : Matrix κ κ ℝ}
    (hS₂ : S₂.PosSemidef) (K : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)) [IsFiniteKernel K]
    (hK : ∀ x, K x = multivariateGaussian (A.toEuclideanLin x + c) S₂) :
    (Matrix.fromBlocks S₁ (S₁ * Aᵀ) (A * S₁) (A * S₁ * Aᵀ + S₂)).PosSemidef ∧
    (multivariateGaussian m₁ S₁ ⊗ₘ K) =
      (multivariateGaussian (WithLp.toLp 2 (Sum.elim m₁.ofLp (A.toEuclideanLin m₁ + c).ofLp))
        (Matrix.fromBlocks S₁ (S₁ * Aᵀ) (A * S₁) (A * S₁ * Aᵀ + S₂))).map
          EuclideanSpace.sumEquivProd := by
  let S₀ : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks S₁ 0 0 S₂
  let B : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks 1 0 A 1
  let m₀ : EuclideanSpace ℝ (ι ⊕ κ) := WithLp.toLp 2 (Sum.elim m₁.ofLp (0 : κ → ℝ))
  let c₀ : EuclideanSpace ℝ (ι ⊕ κ) := WithLp.toLp 2 (Sum.elim (0 : ι → ℝ) c.ofLp)
  have hS₀ := posSemidef_fromBlocks_zero hS₁ hS₂
  have hBSB : B * S₀ * Bᵀ = Matrix.fromBlocks S₁ (S₁ * Aᵀ) (A * S₁) (A * S₁ * Aᵀ + S₂) := by
    rw [show Bᵀ = Matrix.fromBlocks (1 : Matrix ι ι ℝ) Aᵀ 0 1 by
      ext (i | i) (j | j) <;> simp [B, Matrix.one_apply, eq_comm]]
    simp [B, S₀, Matrix.fromBlocks_multiply]
  refine ⟨by rw [← hBSB, ← Matrix.conjTranspose_eq_transpose_of_trivial]
             exact hS₀.mul_mul_conjTranspose_same B, ?_⟩
  have haff := map_affine_multivariateGaussian m₀ hS₀ B c₀
  rw [show B.toEuclideanLin m₀ + c₀ =
      WithLp.toLp 2 (Sum.elim m₁.ofLp (A.toEuclideanLin m₁ + c).ofLp) by
    ext (i | j) <;> simp [B, m₀, c₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.one_apply], hBSB] at haff
  have hcp := compProd_map_kernel_eq_map_prod (μ := multivariateGaussian m₁ S₁)
    (ν := multivariateGaussian (0 : EuclideanSpace ℝ κ) S₂)
    (f := fun x ε ↦ A.toEuclideanLin x + c + ε) (by fun_prop) K fun x ↦ by
      rw [hK x]; simpa using (map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ κ) hS₂ (A.toEuclideanLin x + c) 1).symm
  have hse := map_sumEquivProd_multivariateGaussian_fromBlocks m₀ hS₁ hS₂
  rw [show (EuclideanSpace.sumEquivProd m₀).1 = m₁ by ext i; rfl,
    show (EuclideanSpace.sumEquivProd m₀).2 = 0 by ext j; rfl] at hse
  rw [← haff, hcp, ← hse, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext z; apply Prod.ext <;> [ext i; ext j] <;>
    simp [B, c₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.one_apply]; ring
private def linearGaussKernel {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix κ ι ℝ) (S₂ : Matrix κ κ ℝ) : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ) :=
  Kernel.mk (fun x ↦ multivariateGaussian (A.toEuclideanLin x) S₂) <|
    measurable_multivariateGaussian.comp
      ((by fun_prop : Measurable A.toEuclideanLin).prodMk measurable_const)
private instance instIsMarkovKernelLinearGauss {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix κ ι ℝ) (S₂ : Matrix κ κ ℝ) :
    IsMarkovKernel (linearGaussKernel A S₂) :=
  ⟨fun _ ↦ by change IsProbabilityMeasure (multivariateGaussian _ _); infer_instance⟩
private lemma compProd_multivariateGaussian_equiv {ι κ α β : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [MeasurableSpace α] [MeasurableSpace β]
    (e₁ : EuclideanSpace ℝ ι ≃ᵐ α) (e₂ : EuclideanSpace ℝ κ ≃ᵐ β)
    {S₁ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (A : Matrix κ ι ℝ)
    {S₂ : Matrix κ κ ℝ} (hS₂ : S₂.PosSemidef) {μ : Measure α} {K : Kernel α β}
    (hμ : (multivariateGaussian (0 : EuclideanSpace ℝ ι) S₁).map e₁ = μ)
    (hK : ∀ a, (multivariateGaussian (A.toEuclideanLin (e₁.symm a)) S₂).map e₂ = K a) :
    (Matrix.fromBlocks S₁ (S₁ * Aᵀ) (A * S₁) (A * S₁ * Aᵀ + S₂)).PosSemidef ∧
    μ ⊗ₘ K = (multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ κ))
      (Matrix.fromBlocks S₁ (S₁ * Aᵀ) (A * S₁) (A * S₁ * Aᵀ + S₂))).map
        (Prod.map e₁ e₂ ∘ EuclideanSpace.sumEquivProd) := by
  have ⟨hpsd, hcp⟩ := compProd_multivariateGaussian_affine (0 : EuclideanSpace ℝ ι) hS₁ A 0 hS₂
    (linearGaussKernel A S₂) fun x ↦ by change multivariateGaussian _ _ = _; simp
  rw [show WithLp.toLp 2 (Sum.elim (0 : EuclideanSpace ℝ ι).ofLp (A.toEuclideanLin 0 + 0).ofLp) =
      (0 : EuclideanSpace ℝ (ι ⊕ κ)) by ext (i | j) <;> simp] at hcp
  refine ⟨hpsd, ?_⟩
  have hpush := congrArg (Measure.map (Prod.map (e₁ : _ → α) (e₂ : _ → β))) hcp
  rw [compProd_map_prod_equiv, Measure.map_map (by fun_prop) (by fun_prop), hμ,
    show ((linearGaussKernel A S₂).comap e₁.symm e₁.symm.measurable).map e₂ = K by
      ext a s hs; rw [Kernel.map_apply _ e₂.measurable, Kernel.comap_apply, ← hK a]; rfl] at hpush
  exact hpush
private lemma posterior_of_joint_gaussian_equiv {ι κ α β : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace α]
    [Nonempty α] (e₁ : EuclideanSpace ℝ ι ≃ᵐ α) (e₂ : EuclideanSpace ℝ κ ≃ᵐ β)
    {μ : Measure α} [IsFiniteMeasure μ] {K : Kernel α β} [IsMarkovKernel K]
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosSemidef)
    (hjoint : μ ⊗ₘ K = (multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ κ)) S).map
      (Prod.map e₁ e₂ ∘ EuclideanSpace.sumEquivProd)) :
    ∀ᵐ b ∂(K ∘ₘ μ), (K†μ) b =
      (multivariateGaussian ((0 : EuclideanSpace ℝ (ι ⊕ κ)).gaussianCondMean S (e₂.symm b))
        S.gaussianCondCov).map e₁ := by
  have hpush := congrArg (Measure.map (Prod.map (e₂ : _ → β) (e₁ : _ → α)))
    (EuclideanSpace.map_snd_fst_multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ κ)) hS)
  rw [compProd_map_prod_equiv] at hpush
  have : IsMarkovKernel (((0 : EuclideanSpace ℝ (ι ⊕ κ)).gaussianCondKernel S).comap
      e₂.symm e₂.symm.measurable |>.map e₁) := ⟨fun _ ↦ ⟨by
    rw [Kernel.map_apply _ e₁.measurable, Measure.map_apply e₁.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩⟩
  have hlhs : ((multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ κ)) S).map
        (fun x ↦ ((EuclideanSpace.sumEquivProd x).2, (EuclideanSpace.sumEquivProd x).1))).map
          (Prod.map (e₂ : _ → β) (e₁ : _ → α)) = (μ ⊗ₘ K).map Prod.swap := by
    rw [hjoint, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map measurable_swap (by fun_prop)]; rfl
  have hmarg : (multivariateGaussian (EuclideanSpace.sumEquivProd
        (0 : EuclideanSpace ℝ (ι ⊕ κ))).2 (S.submatrix Sum.inr Sum.inr)).map e₂ = K ∘ₘ μ := by
    have hfst := congrArg (Measure.map Prod.fst) hpush
    rw [hlhs, Measure.map_map measurable_fst measurable_swap,
      show Prod.fst ∘ Prod.swap = (Prod.snd : α × β → β) from rfl,
      ← Measure.snd, Measure.snd_compProd, ← Measure.fst, Measure.fst_compProd] at hfst
    exact hfst.symm
  rw [hlhs, hmarg] at hpush
  filter_upwards [ae_eq_posterior_of_compProd_eq hpush.symm] with b hb
  rw [← hb, Kernel.map_apply _ e₁.measurable, Kernel.comap_apply,
    EuclideanSpace.gaussianCondKernel_apply]
private def allOnes (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1
private def rowOnes (n : ℕ) : Matrix Unit (Fin n) ℝ := Matrix.of fun _ _ ↦ 1
private def rowMean (n : ℕ) : Matrix Unit (Fin n) ℝ := Matrix.of fun _ _ ↦ 1 / (n : ℝ)
private def centeringMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := 1 - (1 / (n : ℝ)) • allOnes n
private lemma allOnes_eq_mul (n : ℕ) : allOnes n = (rowOnes n)ᵀ * rowOnes n := by
  ext i j; simp [allOnes, rowOnes, Matrix.mul_apply]
private lemma allOnes_posSemidef (n : ℕ) : (allOnes n).PosSemidef := by
  rw [allOnes_eq_mul, show (rowOnes n)ᵀ * rowOnes n = (rowOnes n)ᵀ * (1 : Matrix Unit Unit ℝ) *
    (rowOnes n)ᵀᴴ by simp]; exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same (rowOnes n)ᵀ
private lemma allOnes_mul_allOnes (n : ℕ) : allOnes n * allOnes n = (n : ℝ) • allOnes n := by
  ext i j; simp [allOnes, Matrix.mul_apply]
private lemma rowOnes_mul_allOnes (n : ℕ) : rowOnes n * allOnes n = (n : ℝ) • rowOnes n := by
  ext i j; simp [rowOnes, allOnes, Matrix.mul_apply]
private lemma rowOnes_mul_transpose (n : ℕ) :
    rowOnes n * (rowOnes n)ᵀ = (n : ℝ) • (1 : Matrix Unit Unit ℝ) := by
  ext i j; cases i; cases j; simp [rowOnes, Matrix.mul_apply]
private lemma rowMean_eq_smul_rowOnes (n : ℕ) :
    rowMean n = (1 / (n : ℝ)) • rowOnes n := by ext i j; simp [rowMean, rowOnes]
private lemma rowMean_toEuclideanLin_eq (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (rowMean n).toEuclideanLin x = WithLp.toLp 2 (fun _ : Unit ↦ sampleMean x.ofLp) := by
  ext u; cases u
  simp [rowMean, sampleMean_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    ← Finset.mul_sum]; ring
private lemma rowMean_mul_smul_one_add_allOnes {n : ℕ} (hn : 0 < n) (a b : ℝ) :
    (rowMean n * (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • allOnes n) * (rowMean n)ᵀ) () () =
      b + a / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [rowMean_eq_smul_rowOnes, Matrix.transpose_smul]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
    rowOnes_mul_allOnes, rowOnes_mul_transpose, smul_smul, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one]; field_simp [hn_pos.ne']; ring
private lemma smul_one_add_smul_allOnes_posDef {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • allOnes n).PosDef :=
  (Matrix.PosDef.one.smul ha).add_posSemidef ((allOnes_posSemidef n).smul hb)
private lemma inv_smul_one_add_smul_allOnes {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • allOnes n)⁻¹ =
      a⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) - (b / (a * (a + (n : ℝ) * b))) • allOnes n := by
  have hden : 0 < a + (n : ℝ) * b := by positivity
  refine Matrix.inv_eq_right_inv ?_
  simp only [add_mul, mul_sub, smul_mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
    allOnes_mul_allOnes, mul_inv_cancel₀ ha.ne', one_smul, smul_smul]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, allOnes,
    Matrix.of_apply, smul_eq_mul, mul_one]; field_simp [ha.ne', hden.ne']; ring
private lemma centeringMatrix_mul_allOnes {n : ℕ} (hn : 0 < n) :
    centeringMatrix n * allOnes n = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [centeringMatrix, sub_mul, Matrix.one_mul, Matrix.smul_mul, allOnes_mul_allOnes, smul_smul,
    one_div_mul_cancel hn_pos.ne', one_smul, sub_self]
private lemma centeringMatrix_posSemidef {n : ℕ} (hn : 0 < n) : (centeringMatrix n).PosSemidef := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [show centeringMatrix n = centeringMatrix n * 1 * (centeringMatrix n)ᴴ by
    rw [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial,
      show (centeringMatrix n)ᵀ = centeringMatrix n by
        ext i j; simp [centeringMatrix, allOnes, Matrix.one_apply, eq_comm],
      centeringMatrix, sub_mul, mul_sub, mul_sub]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
      allOnes_mul_allOnes, smul_smul]
    rw [show 1 / (n : ℝ) * (1 / (n : ℝ) * (n : ℝ)) = 1 / (n : ℝ) by field_simp [hn_pos.ne'],
      sub_self, sub_zero]]
  exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same (centeringMatrix n)
private lemma map_sampleMean_multivariateGaussian {n : ℕ} (hn : 0 < n) (θ : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (multivariateGaussian (WithLp.toLp 2 fun _ : Fin n ↦ θ)
        (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • allOnes n)).map (fun x ↦ sampleMean x.ofLp) =
      gaussianReal θ (NNReal.mk (b + a / (n : ℝ)) (by positivity)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set S : Matrix (Fin n) (Fin n) ℝ := a • 1 + b • allOnes n
  have hS_psd : S.PosSemidef := (Matrix.PosSemidef.one.smul ha).add ((allOnes_posSemidef n).smul hb)
  have hLS_psd : (rowMean n * S * (rowMean n)ᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS_psd.mul_mul_conjTranspose_same _
  rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ sampleMean x.ofLp) =
      (fun y : EuclideanSpace ℝ Unit ↦ y ()) ∘ (fun x ↦ (rowMean n).toEuclideanLin x + 0) by
      funext x; simp [rowMean_toEuclideanLin_eq],
    ← Measure.map_map (by fun_prop) (by fun_prop),
    map_affine_multivariateGaussian _ hS_psd (rowMean n) 0,
    (measurePreserving_eval_multivariateGaussian hLS_psd (i := ())).map_eq,
    show ((rowMean n).toEuclideanLin (WithLp.toLp 2 fun _ : Fin n ↦ θ) + 0) () = θ by
      rw [add_zero, rowMean_toEuclideanLin_eq n (WithLp.toLp 2 fun _ : Fin n ↦ θ)]
      simp [sampleMean_apply, hn_pos.ne'],
    rowMean_mul_smul_one_add_allOnes hn a b]
  exact gaussianReal_toNNReal θ (by positivity)
private lemma map_add_residual_gaussianReal {n : ℕ} (hn : 0 < n) (m : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (centeringMatrix n)).prod
        (gaussianReal m (NNReal.mk v hv))).map
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.1 + WithLp.toLp 2 fun _ : Fin n ↦ p.2) =
      multivariateGaussian (WithLp.toLp 2 fun _ : Fin n ↦ m)
        (centeringMatrix n + v • allOnes n) := by
  let mU : EuclideanSpace ℝ (Fin n ⊕ Unit) := WithLp.toLp 2 (Sum.elim (0 : Fin n → ℝ) fun _ ↦ m)
  have hmap := congrArg (Measure.map (Prod.map id (unitEquivReal : _ → ℝ)))
    (map_sumEquivProd_multivariateGaussian_fromBlocks mU (centeringMatrix_posSemidef hn)
      (Matrix.PosSemidef.one.smul hv))
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ measurable_id unitEquivReal.measurable, Measure.map_id,
    show (EuclideanSpace.sumEquivProd mU).1 = 0 by ext i; rfl,
    show (EuclideanSpace.sumEquivProd mU).2 = WithLp.toLp 2 (fun _ : Unit ↦ m) by ext u; rfl,
    map_unitEquivReal_gaussian m hv] at hmap
  let A : Matrix (Fin n) (Fin n ⊕ Unit) ℝ := Matrix.fromCols 1 (rowOnes n)ᵀ
  rw [← hmap, Measure.map_map (by fun_prop) (by fun_prop),
    show (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.1 + WithLp.toLp 2 fun _ : Fin n ↦ p.2) ∘
      (Prod.map id (unitEquivReal : _ → ℝ) ∘ EuclideanSpace.sumEquivProd) =
      fun z ↦ A.toEuclideanLin z + 0 by
      funext z; ext i; simp [A, rowOnes, unitEquivReal, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct],
    map_affine_multivariateGaussian mU
      (posSemidef_fromBlocks_zero (centeringMatrix_posSemidef hn) (Matrix.PosSemidef.one.smul hv))
      A 0,
    show A.toEuclideanLin mU + 0 = WithLp.toLp 2 (fun _ : Fin n ↦ m) by
      ext i; simp [A, mU, rowOnes, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct],
    show A * Matrix.fromBlocks (centeringMatrix n) 0 0 (v • (1 : Matrix Unit Unit ℝ)) * Aᵀ =
      centeringMatrix n + v • allOnes n by
      rw [show Aᵀ = Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℝ) (rowOnes n) by
        ext (j | j) i <;> simp [A, rowOnes, Matrix.one_apply, eq_comm]]
      simp only [A, Matrix.fromCols_mul_fromBlocks, Matrix.one_mul, Matrix.mul_zero, add_zero,
        zero_add, Matrix.mul_smul, Matrix.mul_one, Matrix.fromCols_mul_fromRows, allOnes_eq_mul,
        Matrix.smul_mul]]
private lemma posterior_ae_eq_of_kernel_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace α] [Nonempty α] (μ : Measure α) [IsFiniteMeasure μ]
    {κ₁ κ₂ : Kernel α β} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (hκ : κ₁ = κ₂) {f : β → Measure α}
    (h : ∀ᵐ b ∂(κ₁ ∘ₘ μ), (κ₁†μ) b = f b) : ∀ᵐ b ∂(κ₂ ∘ₘ μ), (κ₂†μ) b = f b := hκ ▸ h

end PrivateHelpers

/-! ### Gaussian Model Carriers and Posterior Parameter Formulas -/

section ModelAndParameters

/-- Prior distribution $\theta \sim \mathcal{N}(0, \sigma_0^2)$. -/
def gaussPrior (σ₀ : ℝ) : Measure ℝ := gaussianReal 0 (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))
lemma gaussPrior_def (σ₀ : ℝ) :
    gaussPrior σ₀ = gaussianReal 0 (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)) := by rfl
instance instIsProbabilityMeasureGaussPrior (σ₀ : ℝ) : IsProbabilityMeasure (gaussPrior σ₀) := by
  rw [gaussPrior_def]; infer_instance
/-- Sampling kernel $X \mid \theta \sim \mathcal{N}(\theta \mathbf{1}_n, I_n)$. -/
def gaussDataKernel (n : ℕ) : Kernel ℝ (EuclideanSpace ℝ (Fin n)) :=
  Kernel.mk (fun θ ↦ multivariateGaussian (WithLp.toLp 2 (fun _ : Fin n ↦ θ)) 1) <|
    measurable_multivariateGaussian.comp
      ((by fun_prop : Measurable fun θ : ℝ ↦ WithLp.toLp 2 (fun _ : Fin n ↦ θ)).prodMk
        measurable_const)
lemma gaussDataKernel_def (n : ℕ) :
    (gaussDataKernel n : ℝ → Measure (EuclideanSpace ℝ (Fin n))) =
      fun θ ↦ multivariateGaussian (WithLp.toLp 2 (fun _ : Fin n ↦ θ)) 1 := by rfl
@[simp] lemma gaussDataKernel_apply (n : ℕ) (θ : ℝ) :
    gaussDataKernel n θ = multivariateGaussian (WithLp.toLp 2 (fun _ : Fin n ↦ θ)) 1 := by rfl
instance instIsMarkovKernelGaussDataKernel (n : ℕ) : IsMarkovKernel (gaussDataKernel n) :=
  ⟨fun _ ↦ by rw [gaussDataKernel_apply]; infer_instance⟩
/-- Product-measure bridge for `gaussDataKernel n θ`. -/
theorem gaussDataKernel_eq_map_pi (n : ℕ) (θ : ℝ) :
    gaussDataKernel n θ = (Measure.pi fun _ : Fin n ↦ gaussianReal θ 1).map (WithLp.toLp 2) := by
  rw [gaussDataKernel_apply, multivariateGaussian_one_eq_map_pi]
/-- Under `gaussDataKernel n θ`, `WithLp.ofLp` has i.i.d. $\mathcal{N}(\theta, 1)$ product law. -/
theorem hasLaw_ofLp_gaussDataKernel (n : ℕ) (θ : ℝ) :
    HasLaw (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)
      (Measure.pi fun _ : Fin n ↦ gaussianReal θ 1) (gaussDataKernel n θ) where
  aemeasurable := (by fun_prop : Measurable (WithLp.ofLp :
    EuclideanSpace ℝ (Fin n) → _)).aemeasurable
  map_eq := by
    rw [gaussDataKernel_eq_map_pi, Measure.map_map (by fun_prop) (by fun_prop),
      show (WithLp.ofLp ∘ WithLp.toLp 2 : (Fin n → ℝ) → _) = id by funext _; rfl, Measure.map_id]
/-- Conditional law of the sample mean $\bar X \mid \theta \sim \mathcal{N}(\theta, 1 / n)$. -/
theorem gaussDataKernel_map_sampleMean {n : ℕ} (hn : 0 < n) (θ : ℝ) :
    (gaussDataKernel n θ).map (fun x : EuclideanSpace ℝ (Fin n) ↦ sampleMean x.ofLp) =
      gaussianReal θ (NNReal.mk (1 / (n : ℝ)) (by positivity)) := by
  simpa using map_sampleMean_multivariateGaussian hn θ zero_le_one le_rfl
/-- One-dimensional additive Gaussian kernel $x \mapsto \mathcal{N}(x, v)$. -/
def gaussShiftKernel (v : ℝ≥0) : Kernel ℝ ℝ :=
  Kernel.mk (fun x ↦ gaussianReal x v) <|
    measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)
lemma gaussShiftKernel_def (v : ℝ≥0) :
    (gaussShiftKernel v : ℝ → Measure ℝ) = (gaussianReal · v) := by rfl
@[simp] lemma gaussShiftKernel_apply (v : ℝ≥0) (x : ℝ) :
    gaussShiftKernel v x = gaussianReal x v := by rfl
instance instIsMarkovKernelGaussShiftKernel (v : ℝ≥0) : IsMarkovKernel (gaussShiftKernel v) :=
  ⟨fun _ ↦ by rw [gaussShiftKernel_apply]; infer_instance⟩
/-- Noisy full release $q_\sigma^{\mathrm{full}}(\cdot \mid x) = \mathcal{N}(x, \sigma^2 I_n)$. -/
def gaussNoisyFullKernel (n : ℕ) (σ : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  Kernel.mk (fun x ↦ multivariateGaussian x (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) <|
    measurable_multivariateGaussian.comp (measurable_id.prodMk measurable_const)
lemma gaussNoisyFullKernel_def (n : ℕ) (σ : ℝ) :
    (gaussNoisyFullKernel n σ : EuclideanSpace ℝ (Fin n) → Measure (EuclideanSpace ℝ (Fin n))) =
      fun x ↦ multivariateGaussian x (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) := by rfl
@[simp] lemma gaussNoisyFullKernel_apply (n : ℕ) (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gaussNoisyFullKernel n σ x =
      multivariateGaussian x (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) := by rfl
instance instIsMarkovKernelGaussNoisyFullKernel (n : ℕ) (σ : ℝ) :
    IsMarkovKernel (gaussNoisyFullKernel n σ) :=
  ⟨fun _ ↦ by rw [gaussNoisyFullKernel_apply]; infer_instance⟩
/-- Zero-noise full release recovers the deterministic full release $q^{\mathrm{full}}$. -/
theorem gaussNoisyFullKernel_zero (n : ℕ) :
    gaussNoisyFullKernel n 0 = fullRelease (EuclideanSpace ℝ (Fin n)) := by
  ext x s hs; simp [multivariateGaussian_zero_right]
/-- Noisy mean release $q_\sigma^{\mathrm{mean}}(\cdot \mid x) = \mathcal{N}(\bar x, \sigma^2)$. -/
def gaussNoisyMeanKernel (n : ℕ) (σ : ℝ) : Kernel (EuclideanSpace ℝ (Fin n)) ℝ :=
  Kernel.mk (fun x ↦ gaussianReal (sampleMean x.ofLp) (NNReal.mk (σ ^ 2) (sq_nonneg σ))) <|
    measurable_gaussianReal.comp ((measurable_sampleMean_lp n).prodMk measurable_const)
lemma gaussNoisyMeanKernel_def (n : ℕ) (σ : ℝ) :
    (gaussNoisyMeanKernel n σ : EuclideanSpace ℝ (Fin n) → Measure ℝ) =
      fun x ↦ gaussianReal (sampleMean x.ofLp) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := by rfl
@[simp] lemma gaussNoisyMeanKernel_apply (n : ℕ) (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gaussNoisyMeanKernel n σ x =
      gaussianReal (sampleMean x.ofLp) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := by rfl
instance instIsMarkovKernelGaussNoisyMeanKernel (n : ℕ) (σ : ℝ) :
    IsMarkovKernel (gaussNoisyMeanKernel n σ) :=
  ⟨fun _ ↦ by rw [gaussNoisyMeanKernel_apply]; infer_instance⟩

/-- Full-data posterior variance $v_X = (\sigma_0^{-2} + n)^{-1}$. -/
def gaussPostVarFull (n : ℕ) (σ₀ : ℝ) : ℝ := (σ₀⁻¹ ^ 2 + (n : ℝ))⁻¹
lemma gaussPostVarFull_def (n : ℕ) (σ₀ : ℝ) :
    gaussPostVarFull n σ₀ = (σ₀⁻¹ ^ 2 + (n : ℝ))⁻¹ := by rfl
lemma gaussPostVarFull_pos {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    0 < gaussPostVarFull n σ₀ := by rw [gaussPostVarFull_def]; positivity
/-- Full-data posterior mean $m_X(\bar X) = v_X \, n \, \bar X$. -/
def gaussPostMeanFull (n : ℕ) (σ₀ xbar : ℝ) : ℝ := gaussPostVarFull n σ₀ * (n : ℝ) * xbar
lemma gaussPostMeanFull_def (n : ℕ) (σ₀ xbar : ℝ) :
    gaussPostMeanFull n σ₀ xbar = gaussPostVarFull n σ₀ * (n : ℝ) * xbar := by rfl
/-- Prior predictive variance of $\bar X$: $v_{\bar X} = \sigma_0^2 + 1 / n$. -/
def gaussMeanPredVar (n : ℕ) (σ₀ : ℝ) : ℝ := σ₀ ^ 2 + 1 / (n : ℝ)
lemma gaussMeanPredVar_def (n : ℕ) (σ₀ : ℝ) : gaussMeanPredVar n σ₀ = σ₀ ^ 2 + 1 / (n : ℝ) := by
  rfl
lemma gaussMeanPredVar_pos {n : ℕ} (hn : 0 < n) (σ₀ : ℝ) : 0 < gaussMeanPredVar n σ₀ := by
  rw [gaussMeanPredVar_def]; positivity
/-- Noisy-full posterior variance $(\sigma_0^{-2} + n/(1+\sigma^2))^{-1}$. -/
def gaussPostVarNoisyFull (n : ℕ) (σ₀ σ : ℝ) : ℝ := (σ₀⁻¹ ^ 2 + (n : ℝ) / (1 + σ ^ 2))⁻¹
lemma gaussPostVarNoisyFull_def (n : ℕ) (σ₀ σ : ℝ) :
    gaussPostVarNoisyFull n σ₀ σ = (σ₀⁻¹ ^ 2 + (n : ℝ) / (1 + σ ^ 2))⁻¹ := by rfl
lemma gaussPostVarNoisyFull_pos {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (σ : ℝ) :
    0 < gaussPostVarNoisyFull n σ₀ σ := by rw [gaussPostVarNoisyFull_def]; positivity
/-- Noisy-full posterior mean $m_\sigma^{\mathrm{full}}(\bar Y)$. -/
def gaussPostMeanNoisyFull (n : ℕ) (σ₀ σ ybar : ℝ) : ℝ :=
  gaussPostVarNoisyFull n σ₀ σ * ((n : ℝ) / (1 + σ ^ 2)) * ybar
lemma gaussPostMeanNoisyFull_def (n : ℕ) (σ₀ σ ybar : ℝ) :
    gaussPostMeanNoisyFull n σ₀ σ ybar =
      gaussPostVarNoisyFull n σ₀ σ * ((n : ℝ) / (1 + σ ^ 2)) * ybar := by rfl
/-- Prior predictive variance of $\bar Y$: $v_{\bar Y} = \sigma_0^2 + (1 + \sigma^2) / n$. -/
def gaussMeanPredVarNoisy (n : ℕ) (σ₀ σ : ℝ) : ℝ := σ₀ ^ 2 + (1 + σ ^ 2) / (n : ℝ)
lemma gaussMeanPredVarNoisy_def (n : ℕ) (σ₀ σ : ℝ) :
    gaussMeanPredVarNoisy n σ₀ σ = σ₀ ^ 2 + (1 + σ ^ 2) / (n : ℝ) := by rfl
lemma gaussMeanPredVarNoisy_pos {n : ℕ} (hn : 0 < n) (σ₀ σ : ℝ) :
    0 < gaussMeanPredVarNoisy n σ₀ σ := by rw [gaussMeanPredVarNoisy_def]; positivity
/-- Conditional variance of the noisy mean release given $\theta$: $v_\eta = 1 / n + \sigma^2$. -/
def gaussNoisyMeanNoiseVar (n : ℕ) (σ : ℝ) : ℝ := 1 / (n : ℝ) + σ ^ 2
lemma gaussNoisyMeanNoiseVar_def (n : ℕ) (σ : ℝ) :
    gaussNoisyMeanNoiseVar n σ = 1 / (n : ℝ) + σ ^ 2 := by rfl
lemma gaussNoisyMeanNoiseVar_pos {n : ℕ} (hn : 0 < n) (σ : ℝ) : 0 < gaussNoisyMeanNoiseVar n σ := by
  rw [gaussNoisyMeanNoiseVar_def]; positivity
/-- Noisy-mean posterior variance $(\sigma_0^{-2} + v_\eta^{-1})^{-1}$. -/
def gaussPostVarNoisyMean (n : ℕ) (σ₀ σ : ℝ) : ℝ := (σ₀⁻¹ ^ 2 + (gaussNoisyMeanNoiseVar n σ)⁻¹)⁻¹
lemma gaussPostVarNoisyMean_def (n : ℕ) (σ₀ σ : ℝ) :
    gaussPostVarNoisyMean n σ₀ σ = (σ₀⁻¹ ^ 2 + (gaussNoisyMeanNoiseVar n σ)⁻¹)⁻¹ := by rfl
lemma gaussPostVarNoisyMean_pos {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (σ : ℝ) :
    0 < gaussPostVarNoisyMean n σ₀ σ := by
  have hv := gaussNoisyMeanNoiseVar_pos hn σ; rw [gaussPostVarNoisyMean_def]; positivity
/-- Noisy-mean posterior mean $m_\sigma^{\mathrm{mean}}(\eta)$. -/
def gaussPostMeanNoisyMean (n : ℕ) (σ₀ σ η : ℝ) : ℝ :=
  gaussPostVarNoisyMean n σ₀ σ * (η / gaussNoisyMeanNoiseVar n σ)
lemma gaussPostMeanNoisyMean_def (n : ℕ) (σ₀ σ η : ℝ) :
    gaussPostMeanNoisyMean n σ₀ σ η =
      gaussPostVarNoisyMean n σ₀ σ * (η / gaussNoisyMeanNoiseVar n σ) := by rfl
/-- Nonnegativity of bivariate Gaussian conditional variance $a (1 - a / (a + b))$. -/
lemma gaussCondVar_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) : 0 ≤ a * (1 - a / (a + b)) :=
  mul_nonneg ha.le (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith)))
@[simp] lemma gaussPostVarNoisyFull_zero (n : ℕ) (σ₀ : ℝ) :
    gaussPostVarNoisyFull n σ₀ 0 = gaussPostVarFull n σ₀ := by
  simp [gaussPostVarNoisyFull_def, gaussPostVarFull_def]
@[simp] lemma gaussPostMeanNoisyFull_zero (n : ℕ) (σ₀ xbar : ℝ) :
    gaussPostMeanNoisyFull n σ₀ 0 xbar = gaussPostMeanFull n σ₀ xbar := by
  simp [gaussPostMeanNoisyFull_def, gaussPostMeanFull_def]
@[simp] lemma gaussMeanPredVarNoisy_zero (n : ℕ) (σ₀ : ℝ) :
    gaussMeanPredVarNoisy n σ₀ 0 = gaussMeanPredVar n σ₀ := by
  simp [gaussMeanPredVarNoisy_def, gaussMeanPredVar_def]
@[simp] lemma gaussPostVarNoisyMean_zero (n : ℕ) (σ₀ : ℝ) :
    gaussPostVarNoisyMean n σ₀ 0 = gaussPostVarFull n σ₀ := by
  simp [gaussPostVarNoisyMean_def, gaussNoisyMeanNoiseVar_def, gaussPostVarFull_def]
@[simp] lemma gaussPostMeanNoisyMean_zero (n : ℕ) (σ₀ xbar : ℝ) :
    gaussPostMeanNoisyMean n σ₀ 0 xbar = gaussPostMeanFull n σ₀ xbar := by
  simp [gaussPostMeanNoisyMean_def, gaussNoisyMeanNoiseVar_def, gaussPostMeanFull_def]; ring

/-- Variance equivalence: $q_\sigma^{\mathrm{full}}$ vs $q_{\sigma/\sqrt{n}}^{\mathrm{mean}}$. -/
theorem gaussPostVarNoisyFull_eq_noisyMean {n : ℕ} (hn : 0 < n) (σ₀ σ : ℝ) :
    gaussPostVarNoisyFull n σ₀ σ = gaussPostVarNoisyMean n σ₀ (σ / √(n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [gaussPostVarNoisyFull_def, gaussPostVarNoisyMean_def, gaussNoisyMeanNoiseVar_def, div_pow,
    Real.sq_sqrt hn_pos.le]; congr 2; field_simp [hn_pos.ne']
/-- Mean equivalence: $q_\sigma^{\mathrm{full}}$ vs $q_{\sigma/\sqrt{n}}^{\mathrm{mean}}$. -/
theorem gaussPostMeanNoisyFull_eq_noisyMean {n : ℕ} (hn : 0 < n) (σ₀ σ ybar : ℝ) :
    gaussPostMeanNoisyFull n σ₀ σ ybar = gaussPostMeanNoisyMean n σ₀ (σ / √(n : ℝ)) ybar := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : (1 : ℝ) + σ ^ 2 ≠ 0 := by positivity
  rw [gaussPostMeanNoisyFull_def, gaussPostMeanNoisyMean_def,
    gaussPostVarNoisyFull_eq_noisyMean hn σ₀ σ, gaussNoisyMeanNoiseVar_def, div_pow,
    Real.sq_sqrt hn_pos.le, show (1 : ℝ) / n + σ ^ 2 / n = (1 + σ ^ 2) / n by ring]
  field_simp [hn_pos.ne', h1]
/-- Predictive variance equivalence: $\bar Y$ ($q_\sigma^{\mathrm{full}}$) vs $\eta$. -/
theorem gaussMeanPredVarNoisy_eq_noisyMean {n : ℕ} (hn : 0 < n) (σ₀ σ : ℝ) :
    gaussMeanPredVarNoisy n σ₀ σ = σ₀ ^ 2 + gaussNoisyMeanNoiseVar n (σ / √(n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [gaussMeanPredVarNoisy_def, gaussNoisyMeanNoiseVar_def, div_pow, Real.sq_sqrt hn_pos.le]; ring

end ModelAndParameters

/-! ### General 1D Normal–Normal Conjugacy and Bivariate Gaussian Conditioning -/

section ConjugacyAndConditioning

private def bivariateAddCov (v₁ v₂ : ℝ) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ :=
  Matrix.fromBlocks (v₁ • 1) (v₁ • 1) (v₁ • 1) ((v₁ + v₂) • 1)
private lemma gaussian_add_noise_joint {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) :
    (bivariateAddCov v₁ v₂).PosSemidef ∧
    (gaussianReal 0 (NNReal.mk v₁ hv₁) ⊗ₘ gaussShiftKernel (NNReal.mk v₂ hv₂)) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Unit ⊕ Unit)) (bivariateAddCov v₁ v₂)).map
        (Prod.map (unitEquivReal : _ → ℝ) (unitEquivReal : _ → ℝ) ∘
          EuclideanSpace.sumEquivProd) := by
  have h := compProd_multivariateGaussian_equiv unitEquivReal unitEquivReal
    (Matrix.PosSemidef.one.smul hv₁) (1 : Matrix Unit Unit ℝ) (Matrix.PosSemidef.one.smul hv₂)
    (μ := gaussianReal 0 (NNReal.mk v₁ hv₁)) (K := gaussShiftKernel (NNReal.mk v₂ hv₂))
    (by rw [show (0 : EuclideanSpace ℝ Unit) = WithLp.toLp 2 (fun _ ↦ 0) by ext u; rfl]
        exact map_unitEquivReal_gaussian 0 hv₁)
    (fun x ↦ by
      rw [show (1 : Matrix Unit Unit ℝ).toEuclideanLin (unitEquivReal.symm x) =
        WithLp.toLp 2 (fun _ : Unit ↦ x) by ext u; cases u; simp [unitEquivReal]]
      exact map_unitEquivReal_gaussian x hv₂)
  simpa [bivariateAddCov, add_smul] using h
/-- Marginal law of $\eta = X + \xi$ for $X \sim \mathcal{N}(0, v_1)$,
$\xi \sim \mathcal{N}(0, v_2)$ ($v_1 > 0, v_2 \ge 0$). -/
theorem bivariateGaussian_noise_marginal {vBarX vNoise : ℝ} (hvX : 0 < vBarX) (hvN : 0 ≤ vNoise) :
    gaussShiftKernel (NNReal.mk vNoise hvN) ∘ₘ gaussianReal 0 (NNReal.mk vBarX hvX.le) =
      gaussianReal 0 (NNReal.mk (vBarX + vNoise) (by positivity)) := by
  have ⟨hS_psd, hjoint⟩ := gaussian_add_noise_joint hvX.le hvN
  rw [comp_eq_map_snd (by fun_prop) hjoint]
  change (multivariateGaussian _ _).map (fun x : EuclideanSpace ℝ _ ↦ x (Sum.inr ())) = _
  rw [(measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Unit ⊕ Unit))) hS_psd (i := Sum.inr ())).map_eq]
  simp only [PiLp.zero_apply, bivariateAddCov, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one]
  exact gaussianReal_toNNReal 0 (add_nonneg hvX.le hvN)
/-- Bivariate Gaussian conditioning for $\eta = \bar X + \xi$:
$\bar X \mid \eta \sim \mathcal{N}(a \eta, v_{\bar X}(1 - a))$,
$a = v_{\bar X} / (v_{\bar X} + v_{\mathrm{noise}})$. -/
theorem bivariateGaussian_noise_posterior {vBarX vNoise : ℝ} (hvX : 0 < vBarX) (hvN : 0 ≤ vNoise) :
    ∀ᵐ η ∂(gaussShiftKernel (NNReal.mk vNoise hvN) ∘ₘ gaussianReal 0 (NNReal.mk vBarX hvX.le)),
      ((gaussShiftKernel (NNReal.mk vNoise hvN))†(gaussianReal 0 (NNReal.mk vBarX hvX.le))) η =
        gaussianReal ((vBarX / (vBarX + vNoise)) * η)
          (NNReal.mk (vBarX * (1 - vBarX / (vBarX + vNoise))) (gaussCondVar_nonneg hvX hvN)) := by
  have ⟨hS_psd, hjoint⟩ := gaussian_add_noise_joint hvX.le hvN
  set S := bivariateAddCov vBarX vNoise
  filter_upwards [posterior_of_joint_gaussian_equiv unitEquivReal unitEquivReal hS_psd hjoint]
    with η hη
  rw [hη]; change (multivariateGaussian _ _).map (fun x : EuclideanSpace ℝ Unit ↦ x ()) = _
  rw [(measurePreserving_eval_multivariateGaussian hS_psd.gaussianCondCov (i := ())).map_eq,
    show (0 : EuclideanSpace ℝ (Unit ⊕ Unit)).gaussianCondMean S (unitEquivReal.symm η) () =
      (vBarX / (vBarX + vNoise)) * η by
      rw [EuclideanSpace.gaussianCondMean_apply_of_unique _ (hS_psd.submatrix Sum.inr)]
      simp [S, bivariateAddCov, unitEquivReal],
    show S.gaussianCondCov () () = vBarX * (1 - vBarX / (vBarX + vNoise)) by
      rw [Matrix.gaussianCondCov_apply_of_unique (hS_psd.submatrix Sum.inr)]
      simp [S, bivariateAddCov]; ring]
  exact gaussianReal_toNNReal _ (gaussCondVar_nonneg hvX hvN)
/-- 1D Normal–Normal marginal predictive law: $\eta \sim \mathcal{N}(0, \sigma_0^2 + v_\eta)$. -/
theorem normalNormal_marginal {σ₀ v_η : ℝ} (hσ₀ : 0 < σ₀) (hv : 0 < v_η) :
    gaussShiftKernel (NNReal.mk v_η hv.le) ∘ₘ gaussPrior σ₀ =
      gaussianReal 0 (NNReal.mk (σ₀ ^ 2 + v_η) (by positivity)) := by
  rw [gaussPrior_def]; exact bivariateGaussian_noise_marginal (sq_pos_of_pos hσ₀) hv.le
/-- General 1D Normal–Normal conjugate posterior:
$\theta \mid \eta \sim \mathcal{N}(v_{\mathrm{post}} (\eta / v_\eta), v_{\mathrm{post}})$. -/
theorem normalNormal_posterior {σ₀ v_η : ℝ} (hσ₀ : 0 < σ₀) (hv : 0 < v_η) :
    ∀ᵐ η ∂(gaussShiftKernel (NNReal.mk v_η hv.le) ∘ₘ gaussPrior σ₀),
      ((gaussShiftKernel (NNReal.mk v_η hv.le))†(gaussPrior σ₀)) η =
        gaussianReal ((σ₀⁻¹ ^ 2 + v_η⁻¹)⁻¹ * (η / v_η))
          (NNReal.mk (σ₀⁻¹ ^ 2 + v_η⁻¹)⁻¹ (by positivity)) := by
  filter_upwards [bivariateGaussian_noise_posterior (sq_pos_of_pos hσ₀) hv.le] with η hη
  change ((gaussShiftKernel _)†(gaussianReal 0 (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)))) η = _
  rw [hη]; have hden : σ₀ ^ 2 + v_η ≠ 0 := by positivity
  rw [show σ₀ ^ 2 / (σ₀ ^ 2 + v_η) * η = (σ₀⁻¹ ^ 2 + v_η⁻¹)⁻¹ * (η / v_η) by
    field_simp [hσ₀.ne', hv.ne', hden]; ring]
  congr 1; apply NNReal.coe_injective; simp only [NNReal.coe_mk]
  field_simp [hσ₀.ne', hv.ne', hden]; ring

end ConjugacyAndConditioning

/-! ### Joint Gaussian $(\theta, X)$ Law, Full-Data Posterior, and Sufficiency of $\bar X$ -/

section JointLawAndSufficiency

private def gaussVecCov (n : ℕ) (σ₀ v : ℝ) : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (σ₀ ^ 2 • 1) (σ₀ ^ 2 • rowOnes n) (σ₀ ^ 2 • (rowOnes n)ᵀ)
    (v • (1 : Matrix (Fin n) (Fin n) ℝ) + σ₀ ^ 2 • allOnes n)
private def gaussVecKernel (n : ℕ) (v : ℝ) : Kernel ℝ (EuclideanSpace ℝ (Fin n)) :=
  Kernel.mk (fun θ ↦ multivariateGaussian (WithLp.toLp 2 (fun _ : Fin n ↦ θ)) (v • 1)) <|
    measurable_multivariateGaussian.comp
      ((by fun_prop : Measurable fun θ : ℝ ↦ WithLp.toLp 2 (fun _ : Fin n ↦ θ)).prodMk
        measurable_const)
private instance instIsMarkovKernelGaussVecKernel (n : ℕ) (v : ℝ) :
    IsMarkovKernel (gaussVecKernel n v) where
  isProbabilityMeasure _ := by
    change IsProbabilityMeasure (multivariateGaussian _ _); infer_instance
private lemma gaussVecCov_posSemidef_and_prod (n : ℕ) (σ₀ : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    (gaussVecCov n σ₀ v).PosSemidef ∧
    (gaussPrior σ₀ ⊗ₘ gaussVecKernel n v) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Unit ⊕ Fin n)) (gaussVecCov n σ₀ v)).map
        (Prod.map (unitEquivReal : _ → ℝ) (MeasurableEquiv.refl _) ∘
          EuclideanSpace.sumEquivProd) := by
  have h := compProd_multivariateGaussian_equiv unitEquivReal (MeasurableEquiv.refl _)
    (Matrix.PosSemidef.one.smul (sq_nonneg σ₀)) (rowOnes n)ᵀ (Matrix.PosSemidef.one.smul hv)
    (μ := gaussPrior σ₀) (K := gaussVecKernel n v)
    (by rw [show (0 : EuclideanSpace ℝ Unit) = WithLp.toLp 2 (fun _ ↦ 0) by ext u; rfl]
        exact map_unitEquivReal_gaussian 0 (sq_nonneg σ₀))
    (fun θ ↦ by
      rw [show ⇑(MeasurableEquiv.refl (EuclideanSpace ℝ (Fin n))) = id from rfl, Measure.map_id]
      change multivariateGaussian _ _ = multivariateGaussian _ _
      congr 1; ext i; simp [rowOnes, unitEquivReal, Matrix.toLpLin_apply])
  rwa [show Matrix.fromBlocks (σ₀ ^ 2 • (1 : Matrix Unit Unit ℝ))
      ((σ₀ ^ 2 • (1 : Matrix Unit Unit ℝ)) * (rowOnes n)ᵀᵀ)
      ((rowOnes n)ᵀ * (σ₀ ^ 2 • (1 : Matrix Unit Unit ℝ)))
      ((rowOnes n)ᵀ * (σ₀ ^ 2 • (1 : Matrix Unit Unit ℝ)) * (rowOnes n)ᵀᵀ + v • 1) =
      gaussVecCov n σ₀ v by
    ext (i | i) (j | j)
    · cases i; cases j; simp [gaussVecCov]
    · cases i; simp [gaussVecCov, rowOnes]
    · cases j; simp [gaussVecCov, rowOnes]
    · simp [gaussVecCov, rowOnes, allOnes, Matrix.mul_apply]; ring] at h
private lemma gaussVecKernel_comp_prior (n : ℕ) (σ₀ : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    gaussVecKernel n v ∘ₘ gaussPrior σ₀ =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (v • (1 : Matrix (Fin n) (Fin n) ℝ) + σ₀ ^ 2 • allOnes n) := by
  have ⟨hS_psd, hjoint⟩ := gaussVecCov_posSemidef_and_prod n σ₀ hv
  rw [comp_eq_map_snd (by fun_prop) hjoint]; exact map_comp_multivariateGaussian _ hS_psd Sum.inr
private lemma gaussVecKernel_comp_prior_map_sampleMean {n : ℕ} (hn : 0 < n) (σ₀ : ℝ) {v : ℝ}
    (hv : 0 ≤ v) :
    (gaussVecKernel n v ∘ₘ gaussPrior σ₀).map (fun x ↦ sampleMean x.ofLp) =
      gaussianReal 0 (NNReal.mk (σ₀ ^ 2 + v / (n : ℝ)) (by positivity)) := by
  rw [gaussVecKernel_comp_prior n σ₀ hv,
    show (0 : EuclideanSpace ℝ (Fin n)) = WithLp.toLp 2 (fun _ : Fin n ↦ 0) by ext i; rfl]
  exact map_sampleMean_multivariateGaussian hn 0 hv (sq_nonneg σ₀)
private lemma gaussVecKernel_posterior {n : ℕ} (hn : 0 < n) {σ₀ v : ℝ} (hσ₀ : 0 < σ₀) (hv : 0 < v) :
    ∀ᵐ x ∂(gaussVecKernel n v ∘ₘ gaussPrior σ₀),
      ((gaussVecKernel n v)†(gaussPrior σ₀)) x =
        gaussianReal ((σ₀⁻¹ ^ 2 + (n : ℝ) / v)⁻¹ * ((n : ℝ) / v) * sampleMean x.ofLp)
          (NNReal.mk (σ₀⁻¹ ^ 2 + (n : ℝ) / v)⁻¹ (by positivity)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have ⟨hS_psd, hjoint⟩ := gaussVecCov_posSemidef_and_prod n σ₀ hv.le
  set S := gaussVecCov n σ₀ v
  have hS22_pd : (S.submatrix Sum.inr Sum.inr).PosDef :=
    smul_one_add_smul_allOnes_posDef hv (sq_nonneg σ₀)
  have hden : 0 < v + (n : ℝ) * σ₀ ^ 2 := by positivity
  have hrow_mat : S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹ =
      ((σ₀⁻¹ ^ 2 + (n : ℝ) / v)⁻¹ / v) • rowOnes n := by
    rw [show S.submatrix Sum.inl Sum.inr = σ₀ ^ 2 • rowOnes n from rfl,
      show S.submatrix Sum.inr Sum.inr = v • (1 : Matrix (Fin n) (Fin n) ℝ) + σ₀ ^ 2 • allOnes n
        from rfl, inv_smul_one_add_smul_allOnes hv (sq_nonneg σ₀), Matrix.smul_mul, Matrix.mul_sub,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, rowOnes_mul_allOnes, smul_smul, smul_sub,
      smul_smul, smul_smul, ← sub_smul]; congr 1; field_simp [hσ₀.ne', hv.ne', hden.ne']; ring
  filter_upwards [posterior_of_joint_gaussian_equiv unitEquivReal (MeasurableEquiv.refl _) hS_psd
    hjoint] with x hx
  rw [hx]; change (multivariateGaussian ((0 : EuclideanSpace ℝ (Unit ⊕ Fin n)).gaussianCondMean S x)
    S.gaussianCondCov).map (fun u : EuclideanSpace ℝ Unit ↦ u ()) = _
  rw [(measurePreserving_eval_multivariateGaussian hS_psd.gaussianCondCov (i := ())).map_eq,
    show (0 : EuclideanSpace ℝ (Unit ⊕ Fin n)).gaussianCondMean S x () =
      (σ₀⁻¹ ^ 2 + (n : ℝ) / v)⁻¹ * ((n : ℝ) / v) * sampleMean x.ofLp by
      rw [EuclideanSpace.gaussianCondMean_of_posDef _ hS22_pd, hrow_mat]
      simp [EuclideanSpace.sumEquivProd, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, rowOnes,
        sampleMean_apply, ← Finset.mul_sum]; field_simp [hn_pos.ne', hv.ne'],
    show S.gaussianCondCov () () = (σ₀⁻¹ ^ 2 + (n : ℝ) / v)⁻¹ by
      rw [Matrix.gaussianCondCov_of_posDef hS22_pd, hrow_mat,
        show S.submatrix Sum.inl Sum.inl = σ₀ ^ 2 • (1 : Matrix Unit Unit ℝ) from rfl,
        show S.submatrix Sum.inr Sum.inl = σ₀ ^ 2 • (rowOnes n)ᵀ from rfl,
        Matrix.smul_mul, Matrix.mul_smul, rowOnes_mul_transpose, smul_smul, smul_smul]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      field_simp [hσ₀.ne', hv.ne']; ring]
  exact gaussianReal_toNNReal _ (by positivity)
/-- Joint covariance matrix of $(\theta, X)$ on `Unit ⊕ Fin n`. -/
def gaussJointCov (n : ℕ) (σ₀ : ℝ) : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ := gaussVecCov n σ₀ 1
lemma gaussJointCov_def (n : ℕ) (σ₀ : ℝ) :
    gaussJointCov n σ₀ = Matrix.fromBlocks (Matrix.of fun _ _ ↦ σ₀ ^ 2)
      (Matrix.of fun _ _ ↦ σ₀ ^ 2) (Matrix.of fun _ _ ↦ σ₀ ^ 2)
      ((1 : Matrix (Fin n) (Fin n) ℝ) + σ₀ ^ 2 • Matrix.of fun _ _ ↦ (1 : ℝ)) := by
  ext (i | i) (j | j) <;>
    simp [gaussJointCov, gaussVecCov, rowOnes, allOnes, Matrix.one_apply]
lemma gaussJointCov_posSemidef (n : ℕ) (σ₀ : ℝ) : (gaussJointCov n σ₀).PosSemidef :=
  (gaussVecCov_posSemidef_and_prod n σ₀ zero_le_one).1
private lemma gaussDataKernel_eq_vec (n : ℕ) : gaussDataKernel n = gaussVecKernel n 1 := by
  ext θ s hs; simp [gaussVecKernel]
/-- Joint Gaussian law of $(\theta, X)$ on `EuclideanSpace ℝ (Unit ⊕ Fin n)`. -/
theorem gaussPrior_compProd_dataKernel_map (n : ℕ) (σ₀ : ℝ) :
    (gaussPrior σ₀ ⊗ₘ gaussDataKernel n).map
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        WithLp.toLp 2 (Sum.elim (fun _ : Unit ↦ p.1) p.2.ofLp)) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Unit ⊕ Fin n)) (gaussJointCov n σ₀) := by
  rw [sumUnitFinEquiv_symm_eq, gaussDataKernel_eq_vec, gaussJointCov,
    (gaussVecCov_posSemidef_and_prod n σ₀ zero_le_one).2,
    Measure.map_map (sumUnitFinEquiv n).symm.measurable (by fun_prop)]
  convert Measure.map_id; funext z
  ext (u | i) <;> [cases u; skip] <;> simp [sumUnitFinEquiv, unitEquivReal]
/-- Marginal prior predictive $X \sim \mathcal{N}(0, I_n + \sigma_0^2 J_n)$. -/
theorem gaussDataKernel_comp_prior (n : ℕ) (σ₀ : ℝ) :
    gaussDataKernel n ∘ₘ gaussPrior σ₀ =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        ((1 : Matrix (Fin n) (Fin n) ℝ) + σ₀ ^ 2 • Matrix.of fun _ _ ↦ (1 : ℝ)) := by
  rw [gaussDataKernel_eq_vec]
  simpa only [one_smul, allOnes] using gaussVecKernel_comp_prior n σ₀ zero_le_one
/-- Marginal prior predictive law $\bar X \sim \mathcal{N}(0, \sigma_0^2 + 1 / n)$. -/
theorem gaussDataKernel_comp_prior_map_sampleMean {n : ℕ} (hn : 0 < n) (σ₀ : ℝ) :
    (gaussDataKernel n ∘ₘ gaussPrior σ₀).map (fun x ↦ sampleMean x.ofLp) =
      gaussianReal 0 (NNReal.mk (gaussMeanPredVar n σ₀) (gaussMeanPredVar_pos hn σ₀).le) := by
  rw [gaussDataKernel_eq_vec]; exact gaussVecKernel_comp_prior_map_sampleMean hn σ₀ zero_le_one
/-- Full-data conjugate posterior $\theta \mid X \sim \mathcal{N}(m_X(\bar X), v_X)$. -/
theorem gaussDataKernel_posterior {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    ∀ᵐ x ∂(gaussDataKernel n ∘ₘ gaussPrior σ₀),
      ((gaussDataKernel n)†(gaussPrior σ₀)) x =
        gaussianReal (gaussPostMeanFull n σ₀ (sampleMean x.ofLp))
          (NNReal.mk (gaussPostVarFull n σ₀) (gaussPostVarFull_pos hn hσ₀).le) := by
  refine posterior_ae_eq_of_kernel_eq (gaussPrior σ₀) (gaussDataKernel_eq_vec n).symm ?_
  filter_upwards [gaussVecKernel_posterior hn hσ₀ zero_lt_one] with x hx
  simpa only [div_one, gaussPostMeanFull_def, gaussPostVarFull_def] using hx
/-- Sufficiency of $\bar X$ for $X \mid \theta \sim \mathcal{N}(\theta \mathbf{1}_n, I_n)$. -/
theorem isSufficientStatistic_sampleMean_gaussDataKernel {n : ℕ} (hn : 0 < n) :
    IsSufficientStatistic (fun θ ↦ gaussDataKernel n θ)
      (fun x : EuclideanSpace ℝ (Fin n) ↦ sampleMean x.ofLp) := by
  rw [isSufficientStatistic_iff]
  let κ : Kernel ℝ (EuclideanSpace ℝ (Fin n)) :=
    (linearGaussKernel (rowOnes n)ᵀ (centeringMatrix n)).comap
      unitEquivReal.symm unitEquivReal.symm.measurable
  refine ⟨κ, inferInstance, fun θ ↦ ?_⟩
  rw [gaussDataKernel_map_sampleMean hn θ, gaussDataKernel_apply]
  have hκm : ∀ m : ℝ, κ m = (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (centeringMatrix n)).map (fun r ↦ WithLp.toLp 2 (fun _ : Fin n ↦ m) + r) := fun m ↦ by
    rw [show κ m = multivariateGaussian (WithLp.toLp 2 fun _ : Fin n ↦ m) (centeringMatrix n) by
      change multivariateGaussian _ _ = _; congr 1; ext i
      simp [rowOnes, unitEquivReal, Matrix.toLpLin_apply]]
    simpa using (map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (centeringMatrix_posSemidef hn) (WithLp.toLp 2 fun _ : Fin n ↦ m) 1).symm
  rw [comp_eq_map_snd (by fun_prop) (compProd_map_kernel_eq_map_prod
    (μ := gaussianReal θ (NNReal.mk (1 / (n : ℝ)) (by positivity)))
    (ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (centeringMatrix n))
    (f := fun m r ↦ WithLp.toLp 2 (fun _ : Fin n ↦ m) + r) (by fun_prop) κ hκm),
    ← Measure.prod_swap, Measure.map_map (by fun_prop) measurable_swap,
    show (Prod.snd ∘ fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        (p.1, WithLp.toLp 2 (fun _ : Fin n ↦ p.1) + p.2)) ∘ Prod.swap =
      fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.1 + WithLp.toLp 2 fun _ : Fin n ↦ p.2 by
      funext p; exact add_comm _ _,
    map_add_residual_gaussianReal hn θ (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)),
    centeringMatrix, sub_add_cancel]

end JointLawAndSufficiency

/-! ### Noisy Mechanisms, Conditional Laws, and Residual Decomposition -/

section NoisyMechanismsAndConditionalLaws

/-- Conditional law of $X \mid (\theta, Y)$ under noisy full release $Y = X + \varepsilon$,
$\varepsilon \sim \mathcal{N}(0, \sigma^2 I_n)$ (`supp_body.tex:437-450`). -/
def gaussXGivenThetaYKernel (n : ℕ) (σ : ℝ) :
    Kernel (ℝ × EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  Kernel.mk (fun p ↦ multivariateGaussian
    (WithLp.toLp 2 fun i : Fin n ↦ p.2 i + (σ ^ 2 / (1 + σ ^ 2)) * (p.1 - p.2 i))
    ((σ ^ 2 / (1 + σ ^ 2)) • (1 : Matrix (Fin n) (Fin n) ℝ))) <|
    measurable_multivariateGaussian.comp
      ((by fun_prop : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        WithLp.toLp 2 fun i : Fin n ↦ p.2 i + (σ ^ 2 / (1 + σ ^ 2)) * (p.1 - p.2 i)).prodMk
        measurable_const)
lemma gaussXGivenThetaYKernel_def (n : ℕ) (σ : ℝ) :
    (gaussXGivenThetaYKernel n σ :
      ℝ × EuclideanSpace ℝ (Fin n) → Measure (EuclideanSpace ℝ (Fin n))) =
    fun p ↦ multivariateGaussian
      (WithLp.toLp 2 fun i : Fin n ↦ p.2 i + (σ ^ 2 / (1 + σ ^ 2)) * (p.1 - p.2 i))
      ((σ ^ 2 / (1 + σ ^ 2)) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by rfl
@[simp] lemma gaussXGivenThetaYKernel_apply (n : ℕ) (σ : ℝ) (θ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    gaussXGivenThetaYKernel n σ (θ, y) = multivariateGaussian
      (WithLp.toLp 2 fun i : Fin n ↦ y i + (σ ^ 2 / (1 + σ ^ 2)) * (θ - y i))
      ((σ ^ 2 / (1 + σ ^ 2)) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by rfl
instance instIsMarkovKernelGaussXGivenThetaYKernel (n : ℕ) (σ : ℝ) :
    IsMarkovKernel (gaussXGivenThetaYKernel n σ) where
  isProbabilityMeasure p := by
    rw [gaussXGivenThetaYKernel_def]
    change IsProbabilityMeasure (multivariateGaussian _ _); infer_instance
private lemma gaussNoisyFull_given_theta_joint (n : ℕ) (σ θ : ℝ) :
    let S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      Matrix.fromBlocks 1 1 1 ((1 + σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
    let m : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
      WithLp.toLp 2 (Sum.elim (fun _ : Fin n ↦ θ) (fun _ : Fin n ↦ θ))
    S.PosSemidef ∧ (gaussDataKernel n θ ⊗ₘ gaussNoisyFullKernel n σ) =
      (multivariateGaussian m S).map EuclideanSpace.sumEquivProd := by
  have ⟨hpsd, hcp⟩ := compProd_multivariateGaussian_affine (WithLp.toLp 2 fun _ : Fin n ↦ θ)
    Matrix.PosSemidef.one (1 : Matrix (Fin n) (Fin n) ℝ) 0
    (Matrix.PosSemidef.one.smul (sq_nonneg σ)) (gaussNoisyFullKernel n σ) fun _ ↦ by simp
  simp only [Matrix.transpose_one, Matrix.mul_one,
    show (1 : Matrix (Fin n) (Fin n) ℝ) + σ ^ 2 • 1 = (1 + σ ^ 2) • 1 by rw [add_smul, one_smul]]
    at hpsd hcp
  rw [show WithLp.toLp 2 (Sum.elim (WithLp.toLp 2 fun _ : Fin n ↦ θ).ofLp
      (((1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (WithLp.toLp 2 fun _ : Fin n ↦ θ) + 0).ofLp))
      = WithLp.toLp 2 (Sum.elim (fun _ : Fin n ↦ θ) (fun _ : Fin n ↦ θ)) by ext (i | i) <;> simp]
    at hcp; exact ⟨hpsd, hcp⟩
/-- Conditional law $Y \mid \theta \sim \mathcal{N}(\theta \mathbf{1}_n, (1 + \sigma^2) I_n)$. -/
theorem gaussNoisyFullKernel_comp_dataKernel (n : ℕ) (σ θ : ℝ) :
    (gaussNoisyFullKernel n σ ∘ₖ gaussDataKernel n) θ =
      multivariateGaussian (WithLp.toLp 2 fun _ : Fin n ↦ θ)
        ((1 + σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have ⟨hS_psd, hjoint⟩ := gaussNoisyFull_given_theta_joint n σ θ
  rw [Kernel.comp_apply, comp_eq_map_snd (by fun_prop) hjoint]
  exact map_comp_multivariateGaussian _ hS_psd Sum.inr
private lemma gaussNoisyFull_comp_eq_vec (n : ℕ) (σ : ℝ) :
    gaussNoisyFullKernel n σ ∘ₖ gaussDataKernel n = gaussVecKernel n (1 + σ ^ 2) := by
  ext θ s hs; rw [gaussNoisyFullKernel_comp_dataKernel]; rfl
/-- Marginal prior predictive $Y \sim \mathcal{N}(0, (1+\sigma^2)I_n + \sigma_0^2 J_n)$. -/
theorem gaussNoisyFullKernel_comp_dataKernel_comp_prior (n : ℕ) (σ₀ σ : ℝ) :
    gaussNoisyFullKernel n σ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀ =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        ((1 + σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) + σ₀ ^ 2 • Matrix.of fun _ _ ↦ (1 : ℝ)) := by
  rw [Measure.comp_assoc, gaussNoisyFull_comp_eq_vec]
  exact gaussVecKernel_comp_prior n σ₀ (by positivity)
/-- Marginal prior predictive $\bar Y \sim \mathcal{N}(0, \sigma_0^2 + (1 + \sigma^2) / n)$. -/
theorem gaussNoisyFullKernel_map_sampleMean {n : ℕ} (hn : 0 < n) (σ₀ σ : ℝ) :
    (gaussNoisyFullKernel n σ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).map
        (fun y ↦ sampleMean y.ofLp) =
      gaussianReal 0
        (NNReal.mk (gaussMeanPredVarNoisy n σ₀ σ) (gaussMeanPredVarNoisy_pos hn σ₀ σ).le) := by
  rw [Measure.comp_assoc, gaussNoisyFull_comp_eq_vec]
  exact gaussVecKernel_comp_prior_map_sampleMean hn σ₀ (by positivity)
/-- Bob's noisy-full posterior (`\eqref{eq:noisy_posterior}`) for $\theta \mid Y$. -/
theorem gaussNoisyFull_paramPosterior {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (σ : ℝ) :
    ∀ᵐ y ∂(gaussNoisyFullKernel n σ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀),
      paramPosterior (gaussDataKernel n) (gaussNoisyFullKernel n σ) (gaussPrior σ₀) y =
        gaussianReal (gaussPostMeanNoisyFull n σ₀ σ (sampleMean y.ofLp))
          (NNReal.mk (gaussPostVarNoisyFull n σ₀ σ) (gaussPostVarNoisyFull_pos hn hσ₀ σ).le) := by
  rw [Measure.comp_assoc]; simp only [paramPosterior_apply]
  refine posterior_ae_eq_of_kernel_eq (gaussPrior σ₀) (gaussNoisyFull_comp_eq_vec n σ).symm ?_
  filter_upwards [gaussVecKernel_posterior hn hσ₀ (by positivity : (0 : ℝ) < 1 + σ ^ 2)] with y hy
  simpa only [gaussPostMeanNoisyFull_def, gaussPostVarNoisyFull_def] using hy
/-- Joint disintegration of $(\theta, X, Y)$ into $(\theta, Y)$ and $X \mid (\theta, Y)$. -/
theorem gaussNoisyFull_joint_disintegration (n : ℕ) (σ₀ σ : ℝ) :
    ((gaussPrior σ₀ ⊗ₘ gaussDataKernel n) ⊗ₘ (gaussNoisyFullKernel n σ).prodMkLeft ℝ).map
        (fun z ↦ ((z.1.1, z.2), z.1.2)) =
      (gaussPrior σ₀ ⊗ₘ (gaussNoisyFullKernel n σ ∘ₖ gaussDataKernel n)) ⊗ₘ
        gaussXGivenThetaYKernel n σ := by
  have hθ : ∀ θ : ℝ, (gaussDataKernel n θ ⊗ₘ gaussNoisyFullKernel n σ).map Prod.swap =
      ((gaussNoisyFullKernel n σ ∘ₖ gaussDataKernel n) θ) ⊗ₘ
        ((gaussXGivenThetaYKernel n σ).comap (Prod.mk θ) (measurable_const.prodMk measurable_id)) :=
    fun θ ↦ by
      have ⟨hS_psd, hjoint⟩ := gaussNoisyFull_given_theta_joint n σ θ
      set S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
        Matrix.fromBlocks 1 1 1 ((1 + σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
      set m : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
        WithLp.toLp 2 (Sum.elim (fun _ : Fin n ↦ θ) (fun _ : Fin n ↦ θ))
      rw [hjoint, Measure.map_map measurable_swap (by fun_prop),
        show Prod.swap ∘ (EuclideanSpace.sumEquivProd : EuclideanSpace ℝ (Fin n ⊕ Fin n) → _) =
          fun x ↦ ((EuclideanSpace.sumEquivProd x).2, (EuclideanSpace.sumEquivProd x).1) from rfl,
        EuclideanSpace.map_snd_fst_multivariateGaussian m hS_psd,
        gaussNoisyFullKernel_comp_dataKernel,
        show (EuclideanSpace.sumEquivProd m).2 = WithLp.toLp 2 (fun _ : Fin n ↦ θ) by ext i; rfl,
        show S.submatrix Sum.inr Sum.inr = (1 + σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) from rfl]
      congr 1; ext y s hs; rw [EuclideanSpace.gaussianCondKernel_apply, Kernel.comap_apply,
        gaussXGivenThetaYKernel_apply]
      have h1s : (0 : ℝ) < 1 + σ ^ 2 := by positivity
      have hpd : (S.submatrix Sum.inr Sum.inr).PosDef := Matrix.PosDef.one.smul h1s
      have hinv : (S.submatrix Sum.inr Sum.inr)⁻¹ = (1 + σ ^ 2)⁻¹ • 1 := Matrix.inv_eq_right_inv (by
        change ((1 + σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) * _ = _
        rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ h1s.ne', one_smul])
      rw [show m.gaussianCondMean S y =
          WithLp.toLp 2 fun i : Fin n ↦ y i + (σ ^ 2 / (1 + σ ^ 2)) * (θ - y i) by
        rw [EuclideanSpace.gaussianCondMean_of_posDef m hpd, hinv,
          show S.submatrix Sum.inl Sum.inr = 1 from rfl, one_mul]; ext i
        simp only [WithLp.ofLp_add, Pi.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_one, mul_ite, mul_zero, ite_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        change θ + (1 + σ ^ 2)⁻¹ * (y i - θ) = _; field_simp [h1s.ne']; ring,
        show S.gaussianCondCov = (σ ^ 2 / (1 + σ ^ 2)) • (1 : Matrix (Fin n) (Fin n) ℝ) by
        rw [Matrix.gaussianCondCov_of_posDef hpd, hinv,
          show S.submatrix Sum.inl Sum.inl = 1 from rfl,
          show S.submatrix Sum.inl Sum.inr = 1 from rfl,
          show S.submatrix Sum.inr Sum.inl = 1 from rfl, one_mul, mul_one]
        ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> field_simp [h1s.ne'] <;> ring]
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, Measure.compProd_apply (hs.preimage (by fun_prop)),
    Measure.compProd_apply hs,
    Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left (hs.preimage (by fun_prop))),
    Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left hs)]
  refine lintegral_congr fun θ ↦ ?_
  have hset : MeasurableSet {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      ((θ, p.1), p.2) ∈ s} :=
    hs.preimage ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hsw := congrArg (fun μ : Measure _ ↦ μ {p | ((θ, p.1), p.2) ∈ s}) (hθ θ)
  rw [Measure.map_apply measurable_swap hset, Measure.compProd_apply (measurable_swap hset),
    Measure.compProd_apply hset] at hsw; exact hsw
/-- Coordinates of `gaussXGivenThetaYKernel n σ (θ, y)` are independent Gaussians. -/
theorem gaussXGivenThetaYKernel_eq_map_pi (n : ℕ) (σ θ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    gaussXGivenThetaYKernel n σ (θ, y) =
      (Measure.pi fun i : Fin n ↦
        gaussianReal (y i + (σ ^ 2 / (1 + σ ^ 2)) * (θ - y i))
          (NNReal.mk (σ ^ 2 / (1 + σ ^ 2)) (by positivity))).map (WithLp.toLp 2) := by
  set s2 : ℝ := σ ^ 2 / (1 + σ ^ 2); have hs2 : 0 ≤ s2 := by positivity
  set μ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ y i + s2 * (θ - y i)
  rw [gaussXGivenThetaYKernel_apply,
    show multivariateGaussian μ (s2 • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1).map (fun z ↦ μ + √s2 • z) by
      rw [map_add_smul_multivariateGaussian _ Matrix.PosSemidef.one, smul_zero, add_zero,
        Real.sq_sqrt hs2],
    multivariateGaussian_one_eq_map_pi, Measure.map_map (by fun_prop) (by fun_prop),
    show (Measure.pi fun i : Fin n ↦ gaussianReal (μ i) (NNReal.mk s2 hs2)) =
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map (fun z i ↦ μ i + √s2 * z i) by
      rw [Measure.pi_map_pi (f := fun i z ↦ μ i + √s2 * z)
        (fun _ ↦ (by fun_prop : Measurable _).aemeasurable)]
      congr 1; funext i
      rw [gaussianReal_map_const_add_const_mul, mul_zero, add_zero, mul_one]
      exact congrArg (gaussianReal _) (NNReal.coe_injective (by simp [Real.sq_sqrt hs2])),
    Measure.map_map (by fun_prop) (by fun_prop)]; congr 1
/-- Conditional probability $\mathbb{P}(\max_i X_i \le c_E \mid \theta, Y)$. -/
theorem gaussXGivenThetaYKernel_real_max_le {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ)
    (θ : ℝ) (y : EuclideanSpace ℝ (Fin n)) (c_E : ℝ) :
    (gaussXGivenThetaYKernel n σ (θ, y)).real
        {x | Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp ≤ c_E} =
      ∏ i : Fin n, cdf (gaussianReal 0 1)
        ((c_E - (y i + (σ ^ 2 / (1 + σ ^ 2)) * (θ - y i))) / √(σ ^ 2 / (1 + σ ^ 2))) := by
  have hs2_pos : 0 < σ ^ 2 / (1 + σ ^ 2) := by positivity
  have hs2_ne : NNReal.mk (σ ^ 2 / (1 + σ ^ 2)) hs2_pos.le ≠ 0 :=
    fun h ↦ hs2_pos.ne' (congrArg NNReal.toReal h)
  rw [gaussXGivenThetaYKernel_eq_map_pi,
    map_measureReal_apply (by fun_prop)
      (measurableSet_le (measurable_finMax_lp hn) measurable_const),
    show (WithLp.toLp 2) ⁻¹' {x : EuclideanSpace ℝ (Fin n) |
        Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp ≤ c_E} =
      Set.univ.pi (fun _ : Fin n ↦ Set.Iic c_E) by
      ext x; simpa only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Iic] using
        finMax_le_iff hn x c_E,
    measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← measureReal_def, ← cdf_eq_real, cdf_gaussianReal_eq_cdf_zero_one _ hs2_ne]; rfl
/-- Eve's conditional maximum-event probability under noisy full release. -/
theorem gaussNoisyFull_dataPosterior_real_max_le {n : ℕ} (hn : 0 < n) (σ₀ : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (c_E : ℝ) :
    ∀ᵐ y ∂(gaussNoisyFullKernel n σ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀),
      (dataPosterior (gaussDataKernel n) (gaussNoisyFullKernel n σ) (gaussPrior σ₀) y).real
          {x | Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp ≤ c_E} =
        ∫ θ, (∏ i : Fin n, cdf (gaussianReal 0 1)
            ((c_E - (y i + (σ ^ 2 / (1 + σ ^ 2)) * (θ - y i))) / √(σ ^ 2 / (1 + σ ^ 2))))
          ∂(paramPosterior (gaussDataKernel n) (gaussNoisyFullKernel n σ) (gaussPrior σ₀) y) := by
  set p := gaussDataKernel n; set q := gaussNoisyFullKernel n σ; set π := gaussPrior σ₀
  set K : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    gaussXGivenThetaYKernel n σ ∘ₖ (paramPosterior p q π ×ₖ Kernel.id)
  have hK : ∀ (y : EuclideanSpace ℝ (Fin n)) {A : Set (EuclideanSpace ℝ (Fin n))},
      MeasurableSet A →
      K y A = ∫⁻ θ, gaussXGivenThetaYKernel n σ (θ, y) A ∂(paramPosterior p q π y) :=
    fun y A hA ↦ by rw [Kernel.comp_apply' _ _ _ hA, Kernel.prod_apply, Kernel.id_apply,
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
  set A : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp ≤ c_E}
  have hset : MeasurableSet A := measurableSet_le (measurable_finMax_lp hn) measurable_const
  filter_upwards [ae_eq_posterior_of_compProd_eq hdis.symm] with y hy
  have hfm : Measurable (fun θ : ℝ ↦ gaussXGivenThetaYKernel n σ (θ, y) A) :=
    (Kernel.measurable_coe _ hset).comp (by fun_prop)
  rw [dataPosterior_apply, ← hy, measureReal_def, hK y hset,
    toReal_lintegral_prob_eq_integral _ hfm (fun _ ↦ prob_le_one)]
  exact integral_congr_ae (ae_of_all _ fun θ ↦ gaussXGivenThetaYKernel_real_max_le hn hσ θ y c_E)
/-- Conditional law $\eta \mid \theta \sim \mathcal{N}(\theta, 1 / n + \sigma^2)$. -/
theorem gaussNoisyMeanKernel_comp_dataKernel {n : ℕ} (hn : 0 < n) (σ θ : ℝ) :
    (gaussNoisyMeanKernel n σ ∘ₖ gaussDataKernel n) θ =
      gaussianReal θ (NNReal.mk (gaussNoisyMeanNoiseVar n σ)
        (gaussNoisyMeanNoiseVar_pos hn σ).le) := by
  have hcm : gaussNoisyMeanKernel n σ ∘ₘ gaussDataKernel n θ =
      gaussShiftKernel (NNReal.mk (σ ^ 2) (sq_nonneg σ)) ∘ₘ
        (gaussDataKernel n θ).map (fun x ↦ sampleMean x.ofLp) := by
    ext s hs; rw [Measure.bind_apply hs (Kernel.aemeasurable _),
      Measure.bind_apply hs (Kernel.aemeasurable _),
      lintegral_map (Kernel.measurable_coe _ hs) (measurable_sampleMean_lp n)]; rfl
  rw [Kernel.comp_apply, hcm, gaussDataKernel_map_sampleMean hn θ,
    show gaussianReal θ (NNReal.mk (1 / (n : ℝ)) (by positivity)) =
      (gaussianReal 0 (NNReal.mk (1 / (n : ℝ)) (by positivity))).map (fun u ↦ θ + u) by
      rw [gaussianReal_map_const_add, zero_add]]
  ext s hs; rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hs) (by fun_prop)]
  simp_rw [show ∀ u : ℝ, gaussShiftKernel (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (θ + u) s =
      gaussShiftKernel (NNReal.mk (σ ^ 2) (sq_nonneg σ)) u ((fun y ↦ θ + y) ⁻¹' s) from
    fun u ↦ by rw [gaussShiftKernel_apply, gaussShiftKernel_apply,
      ← Measure.map_apply (by fun_prop) hs, gaussianReal_map_const_add, add_comm]]
  rw [← Measure.bind_apply (hs.preimage (by fun_prop)) (Kernel.aemeasurable _),
    ← Measure.map_apply (by fun_prop) hs,
    bivariateGaussian_noise_marginal (by positivity : (0 : ℝ) < 1 / (n : ℝ)) (sq_nonneg σ),
    gaussianReal_map_const_add, zero_add]; rfl
private lemma gaussNoisyMean_comp_eq_shift {n : ℕ} (hn : 0 < n) (σ : ℝ) :
    gaussNoisyMeanKernel n σ ∘ₖ gaussDataKernel n =
      gaussShiftKernel (NNReal.mk (gaussNoisyMeanNoiseVar n σ)
        (gaussNoisyMeanNoiseVar_pos hn σ).le) := by
  ext θ s hs; rw [gaussNoisyMeanKernel_comp_dataKernel hn σ θ, gaussShiftKernel_apply]
/-- Marginal prior predictive $\eta \sim \mathcal{N}(0, \sigma_0^2 + 1 / n + \sigma^2)$. -/
theorem gaussNoisyMeanKernel_comp_prior {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (σ : ℝ) :
    gaussNoisyMeanKernel n σ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀ =
      gaussianReal 0 (NNReal.mk (σ₀ ^ 2 + gaussNoisyMeanNoiseVar n σ)
        (add_nonneg (sq_nonneg σ₀) (gaussNoisyMeanNoiseVar_pos hn σ).le)) := by
  rw [Measure.comp_assoc, gaussNoisyMean_comp_eq_shift hn σ]
  exact normalNormal_marginal hσ₀ (gaussNoisyMeanNoiseVar_pos hn σ)
/-- Bob's noisy-mean posterior (`\eqref{eq:noisy_mean_posterior}`) for $\theta \mid \eta$. -/
theorem gaussNoisyMean_paramPosterior {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (σ : ℝ) :
    ∀ᵐ η ∂(gaussNoisyMeanKernel n σ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀),
      paramPosterior (gaussDataKernel n) (gaussNoisyMeanKernel n σ) (gaussPrior σ₀) η =
        gaussianReal (gaussPostMeanNoisyMean n σ₀ σ η)
          (NNReal.mk (gaussPostVarNoisyMean n σ₀ σ) (gaussPostVarNoisyMean_pos hn hσ₀ σ).le) := by
  rw [Measure.comp_assoc]; simp only [paramPosterior_apply]
  refine posterior_ae_eq_of_kernel_eq (gaussPrior σ₀) (gaussNoisyMean_comp_eq_shift hn σ).symm ?_
  filter_upwards [normalNormal_posterior hσ₀ (gaussNoisyMeanNoiseVar_pos hn σ)] with η hη
  simpa only [gaussPostMeanNoisyMean_def, gaussPostVarNoisyMean_def] using hη
/-- Centered residual law $R \sim \mathcal{N}(0, I_n - n^{-1} \mathbf{1}_n \mathbf{1}_n^\top)$. -/
def gaussResidualLaw (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian 0 (centeringMatrix n)
lemma gaussResidualLaw_def (n : ℕ) :
    gaussResidualLaw n = multivariateGaussian 0
      ((1 : Matrix (Fin n) (Fin n) ℝ) - (1 / (n : ℝ)) • Matrix.of fun _ _ ↦ (1 : ℝ)) := by rfl
instance instIsProbabilityMeasureGaussResidualLaw (n : ℕ) :
    IsProbabilityMeasure (gaussResidualLaw n) := by rw [gaussResidualLaw_def]; infer_instance
/-- Residual independence: $(X - \bar X \mathbf{1}_n) \perp (\theta, \bar X, \eta)$. -/
theorem indepFun_gaussResidual_theta_mean_noisyMean {n : ℕ} (hn : 0 < n) (σ₀ σ : ℝ) :
    IndepFun
      (fun z : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ ↦ WithLp.toLp 2 (centerVec z.1.2.ofLp))
      (fun z : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ ↦ (z.1.1, sampleMean z.1.2.ofLp, z.2))
      ((gaussPrior σ₀ ⊗ₘ gaussDataKernel n) ⊗ₘ (gaussNoisyMeanKernel n σ).prodMkLeft ℝ) := by
  let A : Matrix Unit (Unit ⊕ Fin n) ℝ := Matrix.fromCols 0 (rowMean n)
  have ⟨hS_psd, hpush⟩ := compProd_multivariateGaussian_equiv (sumUnitFinEquiv n) unitEquivReal
    (gaussJointCov_posSemidef n σ₀) A (Matrix.PosSemidef.one.smul (sq_nonneg σ))
    (μ := gaussPrior σ₀ ⊗ₘ gaussDataKernel n) (K := (gaussNoisyMeanKernel n σ).prodMkLeft ℝ)
    (by rw [← gaussPrior_compProd_dataKernel_map n σ₀, sumUnitFinEquiv_symm_eq,
          Measure.map_map (sumUnitFinEquiv n).measurable (sumUnitFinEquiv n).symm.measurable]
        convert Measure.map_id; funext p; exact (sumUnitFinEquiv n).apply_symm_apply p)
    (fun p ↦ by
      rw [show A.toEuclideanLin ((sumUnitFinEquiv n).symm p) = (rowMean n).toEuclideanLin p.2 by
        ext u; cases u; simp [A, sumUnitFinEquiv, unitEquivReal, EuclideanSpace.sumEquivProd,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct],
        rowMean_toEuclideanLin_eq, map_unitEquivReal_gaussian _ (sq_nonneg σ)]; rfl)
  set S := Matrix.fromBlocks (gaussJointCov n σ₀) (gaussJointCov n σ₀ * Aᵀ)
    (A * gaussJointCov n σ₀) (A * gaussJointCov n σ₀ * Aᵀ + σ ^ 2 • 1)
  let M₁ : Matrix (Fin n) ((Unit ⊕ Fin n) ⊕ Unit) ℝ :=
    Matrix.fromCols (Matrix.fromCols 0 (centeringMatrix n)) 0
  let M₂ : Matrix (Fin 3) ((Unit ⊕ Fin n) ⊕ Unit) ℝ := Matrix.of fun r c ↦ match r, c with
    | 0, Sum.inl (Sum.inl ()) => 1 | 1, Sum.inl (Sum.inr _) => 1 / (n : ℝ)
    | 2, Sum.inr () => 1 | _, _ => 0
  let M : Matrix (Fin n ⊕ Fin 3) ((Unit ⊕ Fin n) ⊕ Unit) ℝ := Matrix.fromRows M₁ M₂
  have hMS_psd : (M * S * Mᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS_psd.mul_mul_conjTranspose_same M
  have hcm_r : centeringMatrix n * (rowOnes n)ᵀ = 0 := by
    ext i u; cases u; simpa [allOnes, rowOnes, Matrix.mul_apply] using
      congrFun (congrFun (centeringMatrix_mul_allOnes hn) i) ⟨0, hn⟩
  have hM1S : M₁ * S = M₁ := by
    have hcm_A : centeringMatrix n * (rowMean n)ᵀ = 0 := by
      rw [rowMean_eq_smul_rowOnes, Matrix.transpose_smul, Matrix.mul_smul, hcm_r, smul_zero]
    simp only [M₁, S, Matrix.fromCols_mul_fromBlocks, Matrix.zero_mul, add_zero, zero_add,
      gaussJointCov, gaussVecCov, Matrix.mul_smul, hcm_r, smul_zero, Matrix.mul_add, Matrix.mul_one,
      one_smul, centeringMatrix_mul_allOnes hn, ← Matrix.mul_assoc]
    congr 1; rw [show Aᵀ = Matrix.fromRows (0 : Matrix Unit Unit ℝ) (rowMean n)ᵀ by
      ext (i | i) j <;> simp [A], Matrix.fromCols_mul_fromRows, Matrix.zero_mul, zero_add, hcm_A]
  have hcross : (M * S * Mᵀ).submatrix Sum.inl Sum.inr = 0 := by
    rw [show (M * S * Mᵀ).submatrix Sum.inl Sum.inr = M₁ * M₂ᵀ by
      rw [show Mᵀ = Matrix.fromCols M₁ᵀ M₂ᵀ by ext c (r | r) <;> simp [M]]
      simp only [M, Matrix.fromRows_mul, hM1S]; ext a b; rfl]
    ext i k; rw [Matrix.mul_apply]; fin_cases k
    · simp [M₁, M₂, Fintype.sum_sum_type]
    · have h0 : ∑ j : Fin n, centeringMatrix n i j = 0 := by
        simpa [rowOnes, Matrix.mul_apply] using congrFun (congrFun hcm_r i) ()
      simp [M₁, M₂, Fintype.sum_sum_type, ← Finset.sum_mul, h0]
    · simp [M₁, M₂, Fintype.sum_sum_type]
  have hind_G := (indepFun_sumEquivProd_multivariateGaussian_iff 0 hMS_psd).mpr hcross
  let f₁ : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ WithLp.toLp 2 (centerVec z.1.2.ofLp)
  let f₂ : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun z ↦ WithLp.toLp 2 (![z.1.1, sampleMean z.1.2.ofLp, z.2] : Fin 3 → ℝ)
  have hmc : Measurable f₁ := (measurable_centerVec_lp n).comp (measurable_snd.comp measurable_fst)
  have hm3 : Measurable f₂ := (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp <|
    measurable_pi_iff.mpr fun k ↦ by
      fin_cases k <;> [exact measurable_fst.comp measurable_fst;
        exact (measurable_sampleMean_lp n).comp (measurable_snd.comp measurable_fst);
        exact measurable_snd]
  have hlaw : ((gaussPrior σ₀ ⊗ₘ gaussDataKernel n) ⊗ₘ
        (gaussNoisyMeanKernel n σ).prodMkLeft ℝ).map (fun z ↦ (f₁ z, f₂ z)) =
      (multivariateGaussian 0 (M * S * Mᵀ)).map EuclideanSpace.sumEquivProd := by
    have haff := map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ ((Unit ⊕ Fin n) ⊕ Unit)) hS_psd M 0
    simp only [map_zero, add_zero] at haff
    rw [hpush, ← haff, Measure.map_map (hmc.prodMk hm3) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext w; apply Prod.ext
    · ext i; simp [f₁, centerVec_apply, sampleMean_apply, sumUnitFinEquiv, unitEquivReal,
        EuclideanSpace.sumEquivProd, M, M₁, centeringMatrix, allOnes, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply, sub_mul,
        Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    · ext k; fin_cases k <;>
        simp [f₂, M, M₂, sumUnitFinEquiv, unitEquivReal, EuclideanSpace.sumEquivProd,
          sampleMean_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          ← Finset.mul_sum]; ring
  have hind : IndepFun f₁ f₂
      ((gaussPrior σ₀ ⊗ₘ gaussDataKernel n) ⊗ₘ (gaussNoisyMeanKernel n σ).prodMkLeft ℝ) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hmc.aemeasurable hm3.aemeasurable]
    have h1 := congrArg (Measure.map Prod.fst) hlaw; have h2 := congrArg (Measure.map Prod.snd) hlaw
    rw [Measure.map_map measurable_fst (hmc.prodMk hm3),
      Measure.map_map measurable_fst (by fun_prop)] at h1
    rw [Measure.map_map measurable_snd (hmc.prodMk hm3),
      Measure.map_map measurable_snd (by fun_prop)] at h2
    rw [hlaw]; change _ = (Measure.map (Prod.fst ∘ fun z ↦ (f₁ z, f₂ z)) _).prod
      (Measure.map (Prod.snd ∘ fun z ↦ (f₁ z, f₂ z)) _); rw [h1, h2]
    exact (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_fst.comp EuclideanSpace.sumEquivProd.continuous.measurable).aemeasurable
      (measurable_snd.comp EuclideanSpace.sumEquivProd.continuous.measurable).aemeasurable).mp
      hind_G
  exact hind.comp measurable_id
    (show Measurable (fun v : EuclideanSpace ℝ (Fin 3) ↦ (v 0, v 1, v 2)) by fun_prop)
/-- Conditional law of $X \mid \eta$ under $q_\sigma^{\mathrm{mean}}$:
$X \mid \eta \stackrel{d}{=} R + U \mathbf{1}_n$ for independent $R \sim \mathrm{gaussResidualLaw}$
and $U \sim \mathcal{N}(\tilde a \eta, v_{\bar X} (1 - \tilde a))$. -/
theorem gaussNoisyMean_dataPosterior {n : ℕ} (hn : 0 < n) (σ₀ σ : ℝ) :
    ∀ᵐ η ∂(gaussNoisyMeanKernel n σ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀),
      dataPosterior (gaussDataKernel n) (gaussNoisyMeanKernel n σ) (gaussPrior σ₀) η =
        ((gaussResidualLaw n).prod (gaussianReal
          ((gaussMeanPredVar n σ₀ / (gaussMeanPredVar n σ₀ + σ ^ 2)) * η)
          (NNReal.mk (gaussMeanPredVar n σ₀ *
            (1 - gaussMeanPredVar n σ₀ / (gaussMeanPredVar n σ₀ + σ ^ 2)))
            (gaussCondVar_nonneg (gaussMeanPredVar_pos hn σ₀) (sq_nonneg σ))))).map
          (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.1 + WithLp.toLp 2 fun _ : Fin n ↦ p.2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hvX := gaussMeanPredVar_pos hn σ₀
  set vX := gaussMeanPredVar n σ₀; set a := vX / (vX + σ ^ 2)
  set S_X : Matrix (Fin n) (Fin n) ℝ := 1 + σ₀ ^ 2 • allOnes n
  have hSX_psd : S_X.PosSemidef :=
    Matrix.PosSemidef.one.add ((allOnes_posSemidef n).smul (sq_nonneg σ₀))
  have ⟨hS_psd, hjoint⟩ := compProd_multivariateGaussian_equiv (MeasurableEquiv.refl _)
    unitEquivReal hSX_psd (rowMean n) (Matrix.PosSemidef.one.smul (sq_nonneg σ))
    (μ := gaussDataKernel n ∘ₘ gaussPrior σ₀) (K := gaussNoisyMeanKernel n σ)
    (by rw [show ⇑(MeasurableEquiv.refl (EuclideanSpace ℝ (Fin n))) = id from rfl, Measure.map_id,
          gaussDataKernel_comp_prior]; rfl)
    (fun x ↦ by
      rw [show (MeasurableEquiv.refl _).symm x = x from rfl, rowMean_toEuclideanLin_eq,
        map_unitEquivReal_gaussian _ (sq_nonneg σ)]; rfl)
  set S := Matrix.fromBlocks S_X (S_X * (rowMean n)ᵀ) (rowMean n * S_X)
    (rowMean n * S_X * (rowMean n)ᵀ + σ ^ 2 • 1)
  have hS12 : ∀ i : Fin n, S (Sum.inl i) (Sum.inr ()) = vX := fun i ↦ by
    have hmul : S_X * (rowOnes n)ᵀ = (1 + (n : ℝ) * σ₀ ^ 2) • (rowOnes n)ᵀ := by
      simp [S_X, Matrix.add_mul, allOnes_eq_mul, Matrix.mul_assoc, rowOnes_mul_transpose,
        Matrix.mul_smul, add_smul, smul_smul, mul_comm]
    change (S_X * (rowMean n)ᵀ) i () = vX
    rw [rowMean_eq_smul_rowOnes, Matrix.transpose_smul, Matrix.mul_smul, hmul]
    simp only [Matrix.smul_apply, Matrix.transpose_apply, rowOnes, Matrix.of_apply, smul_eq_mul,
      mul_one, vX, gaussMeanPredVar_def]; field_simp [hn_pos.ne']; ring
  have hS22 : S (Sum.inr ()) (Sum.inr ()) = vX + σ ^ 2 := by
    change (rowMean n * S_X * (rowMean n)ᵀ) () () + (σ ^ 2 • (1 : Matrix Unit Unit ℝ)) () () =
      vX + σ ^ 2
    rw [show S_X = (1 : ℝ) • 1 + σ₀ ^ 2 • allOnes n by simp [S_X],
      rowMean_mul_smul_one_add_allOnes hn 1 (σ₀ ^ 2)]; simp [vX, gaussMeanPredVar_def]
  filter_upwards [posterior_of_joint_gaussian_equiv (MeasurableEquiv.refl _) unitEquivReal hS_psd
    hjoint] with η hη
  rw [dataPosterior_apply, hη,
    show ⇑(MeasurableEquiv.refl (EuclideanSpace ℝ (Fin n))) = id from rfl, Measure.map_id,
    show (0 : EuclideanSpace ℝ (Fin n ⊕ Unit)).gaussianCondMean S (unitEquivReal.symm η) =
      WithLp.toLp 2 (fun _ : Fin n ↦ a * η) by
      ext i; rw [EuclideanSpace.gaussianCondMean_apply_of_unique _ (hS_psd.submatrix Sum.inr)]
      simp [hS12 i, hS22, unitEquivReal, a],
    show S.gaussianCondCov = centeringMatrix n + (vX * (1 - a)) • allOnes n by
      ext i j; rw [Matrix.gaussianCondCov_apply_of_unique (hS_psd.submatrix Sum.inr)]
      have hS21 : S (Sum.inr ()) (Sum.inl j) = vX := by
        simpa [hS12 j] using hS_psd.isHermitian.apply (Sum.inl j) (Sum.inr ())
      rw [show S (Sum.inl i) (Sum.inl j) = S_X i j from rfl, hS12 i, hS21, hS22]
      simp only [S_X, centeringMatrix, allOnes, Matrix.add_apply, Matrix.sub_apply,
        Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, vX, a,
        gaussMeanPredVar_def]; ring,
    gaussResidualLaw,
    ← map_add_residual_gaussianReal hn (a * η) (gaussCondVar_nonneg hvX (sq_nonneg σ))]
/-- Conditional factorization for $\mathbb{P}(\max_i X_i \le c_E \mid \eta)$ under
$q_\sigma^{\mathrm{mean}}$ via $X_i = (X_i - \bar X) + \bar X$. -/
theorem gaussNoisyMean_dataPosterior_real_max_le {n : ℕ} (hn : 0 < n) (σ₀ σ c_E : ℝ) :
    ∀ᵐ η ∂(gaussNoisyMeanKernel n σ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀),
      (dataPosterior (gaussDataKernel n) (gaussNoisyMeanKernel n σ) (gaussPrior σ₀) η).real
          {x | Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp ≤ c_E} =
        ∫ u, (gaussResidualLaw n).real
            {r | Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r.ofLp ≤ c_E - u}
          ∂(gaussianReal ((gaussMeanPredVar n σ₀ / (gaussMeanPredVar n σ₀ + σ ^ 2)) * η)
            (NNReal.mk (gaussMeanPredVar n σ₀ *
              (1 - gaussMeanPredVar n σ₀ / (gaussMeanPredVar n σ₀ + σ ^ 2)))
              (gaussCondVar_nonneg (gaussMeanPredVar_pos hn σ₀) (sq_nonneg σ)))) := by
  set A : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp ≤ c_E}
  set g : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ p.1 + WithLp.toLp 2 fun _ : Fin n ↦ p.2
  have hset : MeasurableSet A := measurableSet_le (measurable_finMax_lp hn) measurable_const
  filter_upwards [gaussNoisyMean_dataPosterior hn σ₀ σ] with η hη
  rw [hη, map_measureReal_apply (by fun_prop) hset, measureReal_def]
  have hpre_meas : MeasurableSet (g ⁻¹' A) := hset.preimage (by fun_prop)
  have hpre_eq : ∀ u : ℝ, (fun r : EuclideanSpace ℝ (Fin n) ↦ (r, u)) ⁻¹' (g ⁻¹' A) =
      {r | Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r.ofLp ≤ c_E - u} := fun u ↦ by
    ext r; simp only [Set.mem_preimage, Set.mem_ofPred_eq, A, g, finMax_le_iff hn]
    exact forall_congr' fun i ↦ le_sub_iff_add_le.symm
  rw [Measure.prod_apply_symm hpre_meas]; simp_rw [hpre_eq]
  exact toReal_lintegral_prob_eq_integral _
    (by simpa only [hpre_eq] using measurable_measure_prodMk_right hpre_meas) (fun _ ↦ prob_le_one)

end NoisyMechanismsAndConditionalLaws

/-! ### Example 2 Losses, Posterior Majority Optimality, and 0–1 Bayes Risk Reduction -/

section HypothesisTestingLossesAndBayesRisk

/-- Bob's $0$-$1$ hypothesis testing loss (`sections/gaussian_example_v5.tex:31-34`). -/
def gaussBobLoss (c_B θ : ℝ) (d : Bool) : ℝ := binaryZeroOneLoss (decide (c_B < θ)) d
lemma gaussBobLoss_def (c_B θ : ℝ) (d : Bool) :
    gaussBobLoss c_B θ d = binaryZeroOneLoss (decide (c_B < θ)) d := by rfl
/-- Eve's $0$-$1$ hypothesis testing loss for $T(x) = \bar x$. -/
def gaussEveMeanLoss {n : ℕ} (c_E : ℝ) (x : EuclideanSpace ℝ (Fin n)) (d : Bool) : ℝ :=
  binaryZeroOneLoss (decide (c_E < sampleMean x.ofLp)) d
lemma gaussEveMeanLoss_def {n : ℕ} (c_E : ℝ) (x : EuclideanSpace ℝ (Fin n)) (d : Bool) :
    gaussEveMeanLoss c_E x d = binaryZeroOneLoss (decide (c_E < sampleMean x.ofLp)) d := by rfl
/-- Eve's $0$-$1$ hypothesis testing loss for $T(x) = \max_i x_i$. -/
def gaussEveMaxLoss {n : ℕ} (hn : 0 < n) (c_E : ℝ) (x : EuclideanSpace ℝ (Fin n)) (d : Bool) :
    ℝ := binaryZeroOneLoss (decide (c_E < Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp)) d
lemma gaussEveMaxLoss_def {n : ℕ} (hn : 0 < n) (c_E : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (d : Bool) : gaussEveMaxLoss hn c_E x d =
      binaryZeroOneLoss (decide (c_E < Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp))
        d := by rfl
lemma measurable_binaryMajorityRule : Measurable binaryMajorityRule :=
  measurable_to_countable' fun b ↦ by
    cases b <;> [exact (show binaryMajorityRule ⁻¹' {false} = Set.Iic (1 / 2 : ℝ) by
      ext p; simp [binaryMajorityRule_def]) ▸ measurableSet_Iic;
      exact (show binaryMajorityRule ⁻¹' {true} = Set.Ioi (1 / 2 : ℝ) by
        ext p; simp [binaryMajorityRule_def]) ▸ measurableSet_Ioi]
lemma measurable_decide_lt {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ} (hf : Measurable f)
    (c : ℝ) : Measurable (fun ω ↦ decide (c < f ω)) :=
  measurable_to_countable' fun b ↦ by
    cases b <;> [exact (show (fun ω ↦ decide (c < f ω)) ⁻¹' {false} = f ⁻¹' Set.Iic c by
      ext ω; simp) ▸ hf measurableSet_Iic;
      exact (show (fun ω ↦ decide (c < f ω)) ⁻¹' {true} = f ⁻¹' Set.Ioi c by
        ext ω; simp) ▸ hf measurableSet_Ioi]
private lemma set_decide_lt_eq {Ω : Type*} (f : Ω → ℝ) (c : ℝ) :
    {ω | decide (c < f ω) = true} = {ω | c < f ω} := by ext ω; simp
private lemma measurable_uncurry_binaryZeroOneLoss {Ω : Type*} [MeasurableSpace Ω]
    {S : Ω → Bool} (hS : Measurable S) :
    Measurable (uncurry fun ω d ↦ binaryZeroOneLoss (S ω) d) :=
  (Measurable.of_discrete (f := uncurry binaryZeroOneLoss)).comp
    ((hS.comp measurable_fst).prodMk measurable_snd)
private lemma integrable_binaryZeroOneLoss_joint {Ω H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace H] (μ : Measure (Ω × H)) [IsFiniteMeasure μ]
    {S : Ω → Bool} (hS : Measurable S) {δ : H → Bool} (hδ : Measurable δ) :
    Integrable (fun z : Ω × H ↦ binaryZeroOneLoss (S z.1) (δ z.2)) μ :=
  Integrable.of_bound ((measurable_uncurry_binaryZeroOneLoss hS).comp
    (measurable_fst.prodMk (hδ.comp measurable_snd))).aestronglyMeasurable 1
    (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg (binaryZeroOneLoss_nonneg _ _)]; exact binaryZeroOneLoss_le_one _ _)
lemma measurable_gaussBobLoss (c_B : ℝ) : Measurable (uncurry (gaussBobLoss c_B)) :=
  measurable_uncurry_binaryZeroOneLoss (measurable_decide_lt (f := fun θ : ℝ ↦ θ) measurable_id c_B)
lemma measurable_gaussEveMeanLoss {n : ℕ} (c_E : ℝ) :
    Measurable (uncurry (gaussEveMeanLoss (n := n) c_E)) :=
  measurable_uncurry_binaryZeroOneLoss (measurable_decide_lt (measurable_sampleMean_lp n) c_E)
lemma measurable_gaussEveMaxLoss {n : ℕ} (hn : 0 < n) (c_E : ℝ) :
    Measurable (uncurry (gaussEveMaxLoss hn c_E)) :=
  measurable_uncurry_binaryZeroOneLoss (measurable_decide_lt (measurable_finMax_lp hn) c_E)
/-- Posterior majority rule is Bayes-optimal (`IsArgminEstimator`) under $0$-$1$ loss. -/
theorem isArgminEstimator_binaryMajorityRule {Ω H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace H] [StandardBorelSpace Ω] [Nonempty Ω]
    (κ : Kernel Ω H) [IsFiniteKernel κ] (μ : Measure Ω) [IsFiniteMeasure μ]
    {S : Ω → Bool} (hS : Measurable S) :
    IsArgminEstimator (fun ω d ↦ ENNReal.ofReal (binaryZeroOneLoss (S ω) d)) κ μ
      (fun η ↦ binaryMajorityRule (((κ†μ) η).real {ω | S ω = true})) where
  measurable := measurable_binaryMajorityRule.comp
    (Kernel.measurable_coe (κ†μ) (hS (measurableSet_singleton true))).ennreal_toReal
  property := ae_of_all _ fun η ↦ by
    have hconv : ∀ d : Bool, ∫⁻ ω, ENNReal.ofReal (binaryZeroOneLoss (S ω) d) ∂((κ†μ) η) =
        ENNReal.ofReal (∫ ω, binaryZeroOneLoss (S ω) d ∂((κ†μ) η)) := fun d ↦
      (ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound
        ((Measurable.of_discrete (f := fun b ↦ binaryZeroOneLoss b d)).comp hS).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ by
          dsimp only [Function.comp_apply]
          rw [Real.norm_of_nonneg (binaryZeroOneLoss_nonneg _ _)]
          exact binaryZeroOneLoss_le_one _ _))
        (ae_of_all _ fun _ ↦ binaryZeroOneLoss_nonneg _ _)).symm
    refine le_antisymm (le_iInf fun d ↦ ?_) (iInf_le _ _)
    rw [hconv, hconv, integral_indicator_loss_majority ((κ†μ) η) hS]
    exact ENNReal.ofReal_le_ofReal (binaryBayesRiskFun_le_integral_indicator_loss ((κ†μ) η) hS d)
/-- General $0$-$1$ Bayes risk formula for Bob (`\eqref{eq:integrated_risk}`). -/
theorem bobBayesRiskReal_indicator_eq_integral {Θ X H : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] [MeasurableSpace H] [StandardBorelSpace Θ] [Nonempty Θ]
    (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ) [IsFiniteMeasure π] [IsMarkovKernel p]
    [IsMarkovKernel q] {S_B : Θ → Bool} (hS : Measurable S_B) :
    bobBayesRiskReal (fun θ d ↦ binaryZeroOneLoss (S_B θ) d) p q π =
      ∫ η, binaryBayesRiskFun ((paramPosterior p q π η).real {θ | S_B θ = true})
        ∂(q ∘ₘ p ∘ₘ π) := by
  have harg := isArgminEstimator_binaryMajorityRule (q ∘ₖ p) π hS
  have hL := measurable_uncurry_binaryZeroOneLoss hS
  rw [bobBayesRiskReal_def, ← harg.isBayesEstimator hL.ennreal_ofReal,
    ← bobIntegratedRisk_eq_toReal_avgRisk _ p q π harg.measurable hL
      (fun _ _ ↦ binaryZeroOneLoss_nonneg _ _) (fun _ _ ↦ binaryZeroOneLoss_le_one _ _),
    bobIntegratedRisk_eq_postRisk _ p q π _
      (integrable_binaryZeroOneLoss_joint _ hS harg.measurable)]
  exact integral_congr_ae <| ae_of_all _ fun η ↦ by
    rw [bobPostRisk_def]; simp only [paramPosterior_apply]
    exact integral_indicator_loss_majority (((q ∘ₖ p)†π) η) hS
/-- General $0$-$1$ Bayes risk formula for Eve (`\eqref{eq:integrated_risk}`). -/
theorem eveBayesRiskReal_indicator_eq_integral {Θ X H : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] [MeasurableSpace H] [StandardBorelSpace X] [Nonempty X]
    (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ) [IsFiniteMeasure π] [IsMarkovKernel p]
    [IsMarkovKernel q] {S_E : X → Bool} (hS : Measurable S_E) :
    eveBayesRiskReal (fun x d ↦ binaryZeroOneLoss (S_E x) d) p q π =
      ∫ η, binaryBayesRiskFun ((dataPosterior p q π η).real {x | S_E x = true})
        ∂(q ∘ₘ p ∘ₘ π) := by
  have harg := isArgminEstimator_binaryMajorityRule q (p ∘ₘ π) hS
  have hL := measurable_uncurry_binaryZeroOneLoss hS
  rw [eveBayesRiskReal_def, ← harg.isBayesEstimator hL.ennreal_ofReal,
    ← eveIntegratedRisk_eq_toReal_avgRisk _ p q π harg.measurable hL
      (fun _ _ ↦ binaryZeroOneLoss_nonneg _ _) (fun _ _ ↦ binaryZeroOneLoss_le_one _ _),
    eveIntegratedRisk_eq_postRisk _ p q π _
      (integrable_binaryZeroOneLoss_joint _ hS harg.measurable)]
  exact integral_congr_ae <| ae_of_all _ fun η ↦ by
    rw [evePostRisk_def]; simp only [dataPosterior_apply]
    exact integral_indicator_loss_majority ((q†(p ∘ₘ π)) η) hS
/-- Bob's posterior majority rule is an `IsArgminEstimator` for `gaussBobLoss c_B`. -/
theorem gaussBob_isArgminEstimator {H : Type*} [MeasurableSpace H]
    (n : ℕ) (σ₀ c_B : ℝ) (q : Kernel (EuclideanSpace ℝ (Fin n)) H) [IsMarkovKernel q] :
    IsArgminEstimator (fun θ d ↦ ENNReal.ofReal (gaussBobLoss c_B θ d))
      (q ∘ₖ gaussDataKernel n) (gaussPrior σ₀) (fun η ↦ binaryMajorityRule
        ((paramPosterior (gaussDataKernel n) q (gaussPrior σ₀) η).real (Set.Ioi c_B))) := by
  simpa only [gaussBobLoss_def, paramPosterior_apply,
    show {θ : ℝ | decide (c_B < θ) = true} = Set.Ioi c_B by ext θ; simp] using
    isArgminEstimator_binaryMajorityRule (q ∘ₖ gaussDataKernel n) (gaussPrior σ₀)
      (measurable_decide_lt (f := fun θ : ℝ ↦ θ) measurable_id c_B)
/-- Eve's posterior majority rule is an `IsArgminEstimator` for `gaussEveMeanLoss c_E`. -/
theorem gaussEveMean_isArgminEstimator {H : Type*} [MeasurableSpace H]
    (n : ℕ) (σ₀ c_E : ℝ) (q : Kernel (EuclideanSpace ℝ (Fin n)) H) [IsMarkovKernel q] :
    IsArgminEstimator (fun x d ↦ ENNReal.ofReal (gaussEveMeanLoss c_E x d))
      q (gaussDataKernel n ∘ₘ gaussPrior σ₀) (fun η ↦ binaryMajorityRule
        ((dataPosterior (gaussDataKernel n) q (gaussPrior σ₀) η).real
          {x | c_E < sampleMean x.ofLp})) := by
  simpa only [gaussEveMeanLoss_def, dataPosterior_apply, set_decide_lt_eq] using
    isArgminEstimator_binaryMajorityRule q (gaussDataKernel n ∘ₘ gaussPrior σ₀)
      (measurable_decide_lt (measurable_sampleMean_lp n) c_E)
/-- Eve's posterior majority rule is an `IsArgminEstimator` for `gaussEveMaxLoss hn c_E`. -/
theorem gaussEveMax_isArgminEstimator {H : Type*} [MeasurableSpace H]
    {n : ℕ} (hn : 0 < n) (σ₀ c_E : ℝ) (q : Kernel (EuclideanSpace ℝ (Fin n)) H)
    [IsMarkovKernel q] :
    IsArgminEstimator (fun x d ↦ ENNReal.ofReal (gaussEveMaxLoss hn c_E x d))
      q (gaussDataKernel n ∘ₘ gaussPrior σ₀) (fun η ↦ binaryMajorityRule
        ((dataPosterior (gaussDataKernel n) q (gaussPrior σ₀) η).real
          {x | c_E < Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp})) := by
  simpa only [gaussEveMaxLoss_def, dataPosterior_apply, set_decide_lt_eq] using
    isArgminEstimator_binaryMajorityRule q (gaussDataKernel n ∘ₘ gaussPrior σ₀)
      (measurable_decide_lt (measurable_finMax_lp hn) c_E)
/-- Bob's ex-ante Bayes risk in Example 2 as an integral of `binaryBayesRiskFun`. -/
theorem gaussBobBayesRiskReal_eq_integral {H : Type*} [MeasurableSpace H]
    (n : ℕ) (σ₀ c_B : ℝ) (q : Kernel (EuclideanSpace ℝ (Fin n)) H) [IsMarkovKernel q] :
    bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n) q (gaussPrior σ₀) =
      ∫ η, binaryBayesRiskFun
        ((paramPosterior (gaussDataKernel n) q (gaussPrior σ₀) η).real (Set.Ioi c_B))
        ∂(q ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀) := by
  rw [show gaussBobLoss c_B = fun θ d ↦ binaryZeroOneLoss (decide (c_B < θ)) d by funext θ d; rfl]
  simpa only [show {θ : ℝ | decide (c_B < θ) = true} = Set.Ioi c_B by ext θ; simp] using
    bobBayesRiskReal_indicator_eq_integral (gaussDataKernel n) q (gaussPrior σ₀)
      (measurable_decide_lt (f := fun θ : ℝ ↦ θ) measurable_id c_B)
/-- Eve's ex-ante Bayes risk against $\bar X$ as an integral of `binaryBayesRiskFun`. -/
theorem gaussEveMeanBayesRiskReal_eq_integral {H : Type*} [MeasurableSpace H]
    (n : ℕ) (σ₀ c_E : ℝ) (q : Kernel (EuclideanSpace ℝ (Fin n)) H) [IsMarkovKernel q] :
    eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n) q (gaussPrior σ₀) =
      ∫ η, binaryBayesRiskFun
        ((dataPosterior (gaussDataKernel n) q (gaussPrior σ₀) η).real
          {x | c_E < sampleMean x.ofLp})
        ∂(q ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀) := by
  rw [show gaussEveMeanLoss (n := n) c_E =
    fun x d ↦ binaryZeroOneLoss (decide (c_E < sampleMean x.ofLp)) d by funext x d; rfl]
  simpa only [set_decide_lt_eq] using
    eveBayesRiskReal_indicator_eq_integral (gaussDataKernel n) q (gaussPrior σ₀)
      (measurable_decide_lt (measurable_sampleMean_lp n) c_E)
/-- Eve's ex-ante Bayes risk against $\max_i X_i$ as an integral of `binaryBayesRiskFun`. -/
theorem gaussEveMaxBayesRiskReal_eq_integral {H : Type*} [MeasurableSpace H]
    {n : ℕ} (hn : 0 < n) (σ₀ c_E : ℝ) (q : Kernel (EuclideanSpace ℝ (Fin n)) H)
    [IsMarkovKernel q] :
    eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n) q (gaussPrior σ₀) =
      ∫ η, binaryBayesRiskFun
        ((dataPosterior (gaussDataKernel n) q (gaussPrior σ₀) η).real
          {x | c_E < Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp})
        ∂(q ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀) := by
  rw [show gaussEveMaxLoss hn c_E = fun x d ↦
    binaryZeroOneLoss (decide (c_E < Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp)) d by
    funext x d; rfl]
  simpa only [set_decide_lt_eq] using
    eveBayesRiskReal_indicator_eq_integral (gaussDataKernel n) q (gaussPrior σ₀)
      (measurable_decide_lt (measurable_finMax_lp hn) c_E)

end HypothesisTestingLossesAndBayesRisk

end Papers.arxiv_2603_04199
