module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Geng, Wenyi Zhang, "Sensing with Random
   Signals: The Role of Time Sharing", arXiv:2605.31353 (v1), https://arxiv.org/abs/2605.31353v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_31353.BPSKDefs
public import Papers.arxiv_2605_31353.GaussianMI
public import PaperLib.Probability.Distributions.MonotonePushforward
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic

import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Rayleigh-Fading and i.i.d. SIMO-BPSK Gaussian Channel Reductions (§IV-A–B, App. C)

Reduction of the scalar Rayleigh-fading BPSK and i.i.d. SIMO-BPSK communication and sensing
mutual informations of `arXiv:2605.31353v1` (*Sensing with Random Signals: The Role of Time
Sharing*) to expectations of the scalar real BPSK-AWGN kernel `bpskAWGNMI` against exponential
and Gamma post-combining SNR laws:

1. **Complex scalar BPSK-AWGN reduction** (`mutualInfoRV_complex_bpsk_awgn_eq_bpskAWGNNats`):
   $I(X; h X + N) = J_{\mathrm{nats}}(p, 2 P |h|^2 / \sigma^2)$ for $X = \sqrt{P} B$ and
   $N \sim \mathcal{CN}(0, \sigma^2)$.
2. **Scalar Rayleigh communication and sensing** (`rayleighCommMI_eq_integral_expMeasure`,
   `rayleighCommMI_eq_integral`, `rayleighSensMI_input_output_indep`,
   `rayleighSensMI_eq_sub_integral`): App. C derivations of $R(p)$ and $G(p)$.
3. **i.i.d. SIMO-BPSK communication and sensing** (`simoCommMI_eq_integral_gammaMeasure`,
   `simoCommMI_eq_integral`, `simoSensMI_input_output_indep`, `simoSensMI_eq_sub_integral`):
   §IV-B MRC reduction to Gamma SNR distributions.

All results are proved under standard Lean axioms.

## Source correspondence

`full_v1.tex` (`arXiv:2605.31353v1`):
- §IV-A (L351–405) and App. C (L985–1110): scalar Rayleigh-fading BPSK formulas for `R(p)` and
  `G(p)`.
- §IV-B (L609–632): i.i.d. SIMO-BPSK MRC reduction and Gamma SNR laws.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_31353

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder
open MeasureTheory ProbabilityTheory InformationTheory TauCeti TauCeti.Probability

/-! ### 1. Private BPSK-AWGN Kernel Bounds and Measurability Helpers -/

section BPSKHelpers

private lemma kernelCondMutualInfoRV_congr_measure {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [StandardBorelSpace α] [StandardBorelSpace β] [Nonempty α] [Nonempty β]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P Q : Measure Ω} (hPQ : P = Q) :
    InformationTheory.kernelCondMutualInfoRV X Y Z P =
      InformationTheory.kernelCondMutualInfoRV X Y Z Q := by
  subst hPQ; rfl

private lemma kernelCondMutualInfoRV_map {Ω Ω' α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [StandardBorelSpace α] [StandardBorelSpace β] [Nonempty α] [Nonempty β]
    {Q : Measure Ω'} [IsFiniteMeasure Q] {φ : Ω' → Ω} (hφ : AEMeasurable φ Q)
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    InformationTheory.kernelCondMutualInfoRV X Y Z (Q.map φ) =
      InformationTheory.kernelCondMutualInfoRV (X ∘ φ) (Y ∘ φ) (Z ∘ φ) Q := by
  have hρ : (Q.map φ).map (fun ω ↦ (Z ω, (X ω, Y ω))) =
      Q.map (fun ω' ↦ ((Z ∘ φ) ω', ((X ∘ φ) ω', (Y ∘ φ) ω'))) :=
    AEMeasurable.map_map_of_aemeasurable (hZ.prodMk (hX.prodMk hY)).aemeasurable hφ
  have hcongr : ∀ (μ ν : Measure (γ × α × β)) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      μ = ν → (∫⁻ z, mutualInfo (μ.condKernel z) ∂μ.fst) =
        ∫⁻ z, mutualInfo (ν.condKernel z) ∂ν.fst := by
    rintro μ ν _ _ rfl; rfl
  rw [InformationTheory.kernelCondMutualInfoRV_def, InformationTheory.kernelCondMutualInfoRV_def]
  exact hcongr _ _ hρ

private lemma kernelCondMutualInfoRV_prod_right_eq_lintegral {Ω₁ Ω₂ α β : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace α] [StandardBorelSpace β] [Nonempty α] [Nonempty β]
    {μ : Measure Ω₁} {ν : Measure Ω₂} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω₁ × Ω₂ → α} {Y : Ω₁ × Ω₂ → β} (hX : Measurable X) (hY : Measurable Y) :
    InformationTheory.kernelCondMutualInfoRV X Y Prod.fst (μ.prod ν) =
      ∫⁻ z, mutualInfoRV (fun ω₂ ↦ X (z, ω₂)) (fun ω₂ ↦ Y (z, ω₂)) ν ∂μ := by
  let P := μ.prod ν
  let ρ := P.map fun p ↦ (p.1, (X p, Y p))
  have hfst : ρ.fst = μ := by
    rw [Measure.fst, Measure.map_map measurable_fst (measurable_fst.prodMk (hX.prodMk hY))]
    change P.map Prod.fst = μ
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  let κ : Kernel Ω₁ (α × β) :=
    (Kernel.prod (Kernel.deterministic id measurable_id) (Kernel.const Ω₁ ν)).map
      (fun p ↦ (X p, Y p))
  have hκ : ∀ z : Ω₁, κ z = ν.map (fun ω₂ ↦ (X (z, ω₂), Y (z, ω₂))) := fun z ↦ by
    dsimp [κ]
    rw [Kernel.map_apply _ (hX.prodMk hY), Kernel.prod_apply, Kernel.deterministic_apply,
      Kernel.const_apply]
    ext s hs
    rw [Measure.map_apply (hX.prodMk hY) hs, Measure.map_apply (by fun_prop) hs,
      Measure.prod_apply ((hX.prodMk hY) hs)]
    simp only [id_eq, lintegral_dirac' z (measurable_measure_prodMk_left ((hX.prodMk hY) hs))]; rfl
  have hcomp : ρ = ρ.fst ⊗ₘ κ := by
    rw [hfst]; ext s hs
    rw [Measure.map_apply (measurable_fst.prodMk (hX.prodMk hY)) hs,
      Measure.prod_apply ((measurable_fst.prodMk (hX.prodMk hY)) hs), Measure.compProd_apply hs]
    refine lintegral_congr fun z ↦ ?_
    rw [hκ z, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]; rfl
  have hae := eq_condKernel_of_measure_eq_compProd κ hcomp
  rw [InformationTheory.kernelCondMutualInfoRV_def]
  change ∫⁻ z, mutualInfo (ρ.condKernel z) ∂ρ.fst = _
  rw [hfst]
  refine lintegral_congr_ae ?_
  filter_upwards [hfst ▸ hae] with z hz
  rw [← hz, hκ z, mutualInfoRV_def]

private lemma kernelCondMutualInfoRV_prod_mid_eq_lintegral {Ω₁ Ω₂ Ω₃ α β : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃] [MeasurableSpace α]
    [MeasurableSpace β] [StandardBorelSpace α] [StandardBorelSpace β] [Nonempty α] [Nonempty β]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {μ₃ : Measure Ω₃}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃]
    {X : Ω₁ × Ω₂ × Ω₃ → α} {Y : Ω₁ × Ω₂ × Ω₃ → β} (hX : Measurable X) (hY : Measurable Y) :
    InformationTheory.kernelCondMutualInfoRV X Y (fun p ↦ p.2.1) (μ₁.prod (μ₂.prod μ₃)) =
      ∫⁻ z, mutualInfoRV (fun q : Ω₁ × Ω₃ ↦ X (q.1, z, q.2))
        (fun q : Ω₁ × Ω₃ ↦ Y (q.1, z, q.2)) (μ₁.prod μ₃) ∂μ₂ := by
  let φ : Ω₂ × (Ω₁ × Ω₃) → Ω₁ × Ω₂ × Ω₃ := fun q ↦ (q.2.1, (q.1, q.2.2))
  have hmap : (μ₂.prod (μ₁.prod μ₃)).map φ = μ₁.prod (μ₂.prod μ₃) :=
    ((measurePreserving_prodAssoc μ₁ μ₂ μ₃).comp
      (((Measure.measurePreserving_swap (μ := μ₂) (ν := μ₁)).prod
        (MeasurePreserving.id μ₃)).comp (measurePreserving_prodAssoc μ₂ μ₁ μ₃).symm)).map_eq
  rw [← kernelCondMutualInfoRV_congr_measure hmap,
    kernelCondMutualInfoRV_map (by fun_prop : Measurable φ).aemeasurable hX hY (by fun_prop)]
  exact kernelCondMutualInfoRV_prod_right_eq_lintegral
    (hX.comp (by fun_prop)) (hY.comp (by fun_prop))

private lemma lintegral_pmf_bool (q : PMF Bool) (f : Bool → ℝ≥0∞) :
    ∫⁻ b : Bool, f b ∂q.toMeasure = q true * f true + q false * f false := by
  rw [MeasureTheory.lintegral_fintype]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), Fintype.sum_bool]
  ring

private lemma exponentialPDFReal_eq_of_pos {r x : ℝ} (hx : 0 < x) :
    exponentialPDFReal r x = r * Real.exp (-(r * x)) := by
  rw [exponentialPDFReal, gammaPDFReal_of_nonneg hx.le]
  simp

private def complexToRealPair : ℂ ≃ᵐ ℝ × ℝ where
  toFun z := (z.re, z.im)
  invFun p := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  left_inv z := Complex.re_add_im z
  right_inv p := by ext <;> simp
  measurable_toFun := Complex.continuous_re.measurable.prodMk Complex.continuous_im.measurable
  measurable_invFun :=
    ((Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).measurable

private lemma smul_one_posSemidef {ι : Type*} [DecidableEq ι] {v : ℝ} (hv : 0 ≤ v) :
    ((v : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
  have hdiag : (v : ℂ) • (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ ↦ (v : ℂ)) := by
    ext i j; simp [Matrix.one_apply, Matrix.diagonal]
  rw [hdiag]
  exact Matrix.posSemidef_diagonal_iff.2 fun _ ↦ Complex.zero_le_real.mpr hv

private lemma map_complexToRealPair_complexCSCG {v : ℝ} (hv : 0 ≤ v) :
    (complexCSCG v).map complexToRealPair =
      (gaussianReal 0 (v / 2).toNNReal).prod (gaussianReal 0 (v / 2).toNNReal) := by
  have h := map_re_im_sub_eval_properComplexGaussianMeasure (0 : Fin 1 → ℂ)
    (smul_one_posSemidef (ι := Fin 1) hv) 0
  rw [complexCSCG_def, Measure.map_map complexToRealPair.measurable (measurable_pi_apply 0)]
  simpa [complexToRealPair, sub_zero, Function.comp_def] using h

private lemma bpskSign_sq (b : Bool) : bpskSign b * bpskSign b = 1 := by
  cases b <;> simp [bpskSign_def]

private lemma norm_mul_bpskSign {P : ℝ} (hP : 0 < P) (b : Bool) :
    ‖(Real.sqrt P : ℂ) * bpskSign b‖ ^ 2 = P := by
  cases b <;> simp [bpskSign_def, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg P),
    Real.sq_sqrt hP.le]

private lemma bpskJointLaw_eq_map (p γ : ℝ) :
    bpskJointLaw p γ =
      ((bpskInputPMF p).toMeasure.prod (gaussianReal 0 1)).map
        (fun q : Bool × ℝ ↦ (q.1, (if q.1 then Real.sqrt γ else -Real.sqrt γ) + q.2)) := by
  have hf : Measurable (fun q : Bool × ℝ ↦
      (q.1, (if q.1 then Real.sqrt γ else -Real.sqrt γ) + q.2)) :=
    measurable_fst.prodMk
      (((measurable_of_countable fun b : Bool ↦ if b then Real.sqrt γ else -Real.sqrt γ).comp
        measurable_fst).add measurable_snd)
  ext s hs
  rw [bpskJointLaw_def, Measure.map_apply hf hs, Measure.prod_apply (hf hs)]
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.prod_apply hs,
    lintegral_dirac' _ (measurable_measure_prodMk_left hs)]
  rw [lintegral_pmf_bool]
  congr 1
  · congr 1
    have hpre : Prod.mk true ⁻¹' ((fun q : Bool × ℝ ↦
        (q.1, (if q.1 then Real.sqrt γ else -Real.sqrt γ) + q.2)) ⁻¹' s) =
        (fun x : ℝ ↦ Real.sqrt γ + x) ⁻¹' (Prod.mk true ⁻¹' s) := by
      ext x; simp
    rw [hpre, ← Measure.map_apply (measurable_const_add _) (measurable_prodMk_left hs),
      gaussianReal_map_const_add, zero_add]
  · congr 1
    have hpre : Prod.mk false ⁻¹' ((fun q : Bool × ℝ ↦
        (q.1, (if q.1 then Real.sqrt γ else -Real.sqrt γ) + q.2)) ⁻¹' s) =
        (fun x : ℝ ↦ -Real.sqrt γ + x) ⁻¹' (Prod.mk false ⁻¹' s) := by
      ext x; simp
    rw [hpre, ← Measure.map_apply (measurable_const_add _) (measurable_prodMk_left hs),
      gaussianReal_map_const_add, zero_add]

private lemma bpskJointLaw_eq_compProd (p γ : ℝ) :
    let κ : Kernel Bool ℝ :=
      ⟨fun b ↦ gaussianReal (if b then Real.sqrt γ else -Real.sqrt γ) 1,
        measurable_of_countable _⟩
    bpskJointLaw p γ = (bpskInputPMF p).toMeasure ⊗ₘ κ := by
  intro κ
  have : IsMarkovKernel κ := ⟨fun b ↦ by dsimp [κ]; infer_instance⟩
  ext s hs
  rw [bpskJointLaw_def, Measure.compProd_apply hs]
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.prod_apply hs,
    lintegral_dirac' _ (measurable_measure_prodMk_left hs)]
  rw [lintegral_pmf_bool]
  simp [κ]

private lemma mutualInfo_bpskJointLaw_le (p γ : ℝ) :
    mutualInfo (bpskJointLaw p γ) ≤ ENNReal.ofReal ((Real.sqrt γ) ^ 2 / 2) := by
  let μ := (bpskInputPMF p).toMeasure
  let κ : Kernel Bool ℝ :=
    ⟨fun b ↦ gaussianReal (if b then Real.sqrt γ else -Real.sqrt γ) 1, measurable_of_countable _⟩
  have hκ : IsMarkovKernel κ := ⟨fun b ↦ by dsimp [κ]; infer_instance⟩
  have hcomp : bpskJointLaw p γ = μ ⊗ₘ κ := bpskJointLaw_eq_compProd p γ
  have hfst : (bpskJointLaw p γ).fst = μ := by rw [hcomp, Measure.fst_compProd]
  calc mutualInfo (bpskJointLaw p γ)
    _ ≤ klDiv (bpskJointLaw p γ) ((bpskJointLaw p γ).fst.prod (gaussianReal 0 1)) :=
        mutualInfo_le_klDiv_fst_prod (bpskJointLaw p γ) (gaussianReal 0 1)
    _ = klDiv (μ ⊗ₘ κ) (μ ⊗ₘ Kernel.const Bool (gaussianReal 0 1)) := by
        rw [hfst, hcomp, Measure.compProd_const]
    _ = ∫⁻ b, klDiv (κ b) (gaussianReal 0 1) ∂μ := TauCeti.klDiv_compProd_right
    _ = ∫⁻ _ : Bool, ENNReal.ofReal ((Real.sqrt γ) ^ 2 / 2) ∂μ := by
        refine lintegral_congr fun b ↦ ?_
        cases b <;> simp [κ, klDiv_gaussianReal_same_var]
    _ = ENNReal.ofReal ((Real.sqrt γ) ^ 2 / 2) := by
        rw [lintegral_const, measure_univ, mul_one]

private lemma mutualInfo_bpskJointLaw_ne_top (p γ : ℝ) :
    mutualInfo (bpskJointLaw p γ) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (mutualInfo_bpskJointLaw_le p γ)

private lemma ofReal_bpskAWGNNats (p γ : ℝ) :
    ENNReal.ofReal (bpskAWGNNats p γ) = mutualInfo (bpskJointLaw p γ) := by
  rw [bpskAWGNNats_def, ENNReal.ofReal_toReal (mutualInfo_bpskJointLaw_ne_top p γ)]

private lemma bpskAWGNNats_le_half_sq_sqrt (p γ : ℝ) :
    bpskAWGNNats p γ ≤ (Real.sqrt γ) ^ 2 / 2 := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (mutualInfo_bpskJointLaw_le p γ)
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  rw [bpskAWGNNats_def]
  exact h

private lemma bpskAWGNNats_zero_right (p : ℝ) : bpskAWGNNats p 0 = 0 := by
  have h1 := bpskAWGNNats_nonneg p 0
  have h2 := bpskAWGNNats_le_half_sq_sqrt p 0
  simp at h2
  linarith

private lemma measurable_bpskAWGNNats (p : ℝ) : Measurable (fun γ : ℝ ↦ bpskAWGNNats p γ) := by
  have hκ_meas : Measurable (fun γ : ℝ ↦ bpskJointLaw p γ) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hfun : (fun γ : ℝ ↦ bpskJointLaw p γ s) = fun γ : ℝ ↦
        (bpskInputPMF p true : ℝ≥0∞) *
          gaussianReal (Real.sqrt γ) 1 (Prod.mk true ⁻¹' s) +
        (bpskInputPMF p false : ℝ≥0∞) *
          gaussianReal (-Real.sqrt γ) 1 (Prod.mk false ⁻¹' s) := by
      ext γ
      rw [bpskJointLaw_def]
      simp only [add_apply, smul_apply, smul_eq_mul, Measure.prod_apply hs,
        lintegral_dirac' _ (measurable_measure_prodMk_left hs)]
    rw [hfun]
    have h1 : Measurable (fun γ : ℝ ↦ gaussianReal (Real.sqrt γ) 1) :=
      measurable_gaussianReal.comp (Real.continuous_sqrt.measurable.prodMk measurable_const)
    have h2 : Measurable (fun γ : ℝ ↦ gaussianReal (-Real.sqrt γ) 1) :=
      measurable_gaussianReal.comp (Real.continuous_sqrt.neg.measurable.prodMk measurable_const)
    exact ((Measure.measurable_coe (measurable_prodMk_left hs)).comp h1 |>.const_mul _).add
      ((Measure.measurable_coe (measurable_prodMk_left hs)).comp h2 |>.const_mul _)
  let κ : Kernel ℝ (Bool × ℝ) := ⟨fun γ ↦ bpskJointLaw p γ, hκ_meas⟩
  have : IsMarkovKernel κ := ⟨fun γ ↦ by dsimp [κ]; infer_instance⟩
  have hmi : Measurable fun γ : ℝ ↦ mutualInfo (bpskJointLaw p γ) := by
    rw [show (fun γ : ℝ ↦ mutualInfo (bpskJointLaw p γ)) =
        fun γ ↦ klDiv (κ γ) (Kernel.prod (Kernel.fst κ) (Kernel.snd κ) γ) from by
      ext γ; rw [mutualInfo_def, Kernel.prod_apply, Kernel.fst_apply, Kernel.snd_apply]; rfl]
    exact Kernel.measurable_klDiv κ (Kernel.prod (Kernel.fst κ) (Kernel.snd κ))
  have heq : (fun γ : ℝ ↦ bpskAWGNNats p γ) =
      ENNReal.toReal ∘ fun γ ↦ mutualInfo (bpskJointLaw p γ) := by
    ext γ; exact bpskAWGNNats_def p γ
  rw [heq]
  exact ENNReal.measurable_toReal.comp hmi

private lemma integrable_bpskAWGNNats_expMeasure (p : ℝ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun γ : ℝ ↦ bpskAWGNNats p γ) (expMeasure r) := by
  have hid : Integrable (fun γ : ℝ ↦ γ / 2) (expMeasure r) := by
    simpa only [pow_one] using (integrable_pow_expMeasure hr 1).div_const 2
  refine hid.mono' (measurable_bpskAWGNNats p).aestronglyMeasurable ?_
  filter_upwards [ae_pos_expMeasure r] with γ hγ
  rw [Real.norm_of_nonneg (bpskAWGNNats_nonneg p γ)]
  simpa [Real.sq_sqrt hγ.le] using bpskAWGNNats_le_half_sq_sqrt p γ

private lemma integrable_bpskAWGNNats_gammaMeasure (p : ℝ) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable (fun γ : ℝ ↦ bpskAWGNNats p γ) (gammaMeasure a r) := by
  have hid : Integrable (fun γ : ℝ ↦ γ / 2) (gammaMeasure a r) := by
    simpa only [pow_one] using (integrable_pow_gammaMeasure ha hr 1).div_const 2
  refine hid.mono' (measurable_bpskAWGNNats p).aestronglyMeasurable ?_
  filter_upwards [ae_pos_gammaMeasure a r] with γ hγ
  rw [Real.norm_of_nonneg (bpskAWGNNats_nonneg p γ)]
  simpa [Real.sq_sqrt hγ.le] using bpskAWGNNats_le_half_sq_sqrt p γ

private lemma bpskSign_leftInverse {P : ℝ} (hP : 0 < P) :
    ∃ g : ℂ → Bool, Measurable g ∧
      Function.LeftInverse g (fun b : Bool ↦ (Real.sqrt P : ℂ) * bpskSign b) := by
  refine ⟨fun z ↦ if 0 ≤ z.re then true else false,
    Measurable.ite (measurableSet_Ici.preimage Complex.continuous_re.measurable)
      measurable_const measurable_const, fun b ↦ ?_⟩
  cases b with
  | true => simp [bpskSign_def, Real.sqrt_nonneg P]
  | false =>
    have hneg : ¬ (0 : ℝ) ≤ -Real.sqrt P := by linarith [Real.sqrt_pos.mpr hP]
    simp [bpskSign_def, hneg]

end BPSKHelpers

/-! ### 2. Complex Scalar BPSK-AWGN Mutual Information Reduction -/

section ComplexBPSKAWGN

private lemma mutualInfoRV_real_bpsk_scale {σ a : ℝ} (hσ : 0 < σ) (ha : 0 ≤ a) (p : ℝ) :
    mutualInfoRV Prod.fst (fun q : Bool × ℝ ↦ (if q.1 then a else -a) + q.2)
        ((bpskInputPMF p).toMeasure.prod (gaussianReal 0 (σ ^ 2 / 2).toNNReal)) =
      ENNReal.ofReal (bpskAWGNNats p (2 * a ^ 2 / σ ^ 2)) := by
  let μ := (bpskInputPMF p).toMeasure
  let ν := gaussianReal 0 (σ ^ 2 / 2).toNNReal
  let c : ℝ := Real.sqrt 2 / σ
  have hc : 0 < c := by positivity
  let e_scale : ℝ ≃ᵐ ℝ :=
    { toEquiv := Equiv.mulLeft₀ c hc.ne'
      measurable_toFun := measurable_const_mul c
      measurable_invFun := measurable_const_mul c⁻¹ }
  have hscale_gauss : ν.map (fun x : ℝ ↦ c * x) = gaussianReal 0 1 := by
    dsimp only [ν]
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1; apply NNReal.coe_injective
    rw [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, Real.coe_toNNReal _ (by positivity)]
    dsimp only [c]; rw [div_pow, Real.sq_sqrt (by norm_num)]; field_simp [hσ.ne']
  have hca : c * a = Real.sqrt (2 * a ^ 2 / σ ^ 2) := by
    have hca_nonneg : 0 ≤ c * a := by positivity
    rw [← Real.sqrt_sq hca_nonneg]; congr 1
    dsimp only [c]; rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
  have hprod_scale : (μ.prod ν).map (Prod.map id (fun x ↦ c * x)) = μ.prod (gaussianReal 0 1) := by
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_const_mul c), Measure.map_id,
      hscale_gauss]
  have hY3_meas : Measurable (fun q : Bool × ℝ ↦ (if q.1 then a else -a) + q.2) :=
    ((measurable_of_countable fun b : Bool ↦ if b then a else -a).comp measurable_fst).add
      measurable_snd
  have hY4_meas : Measurable (fun q : Bool × ℝ ↦
      (if q.1 then Real.sqrt (2 * a ^ 2 / σ ^ 2) else -Real.sqrt (2 * a ^ 2 / σ ^ 2)) + q.2) :=
    ((measurable_of_countable fun b : Bool ↦
      if b then Real.sqrt (2 * a ^ 2 / σ ^ 2) else -Real.sqrt (2 * a ^ 2 / σ ^ 2)).comp
      measurable_fst).add measurable_snd
  rw [← mutualInfoRV_comp_right_of_leftInverse (P := μ.prod ν) measurable_fst.aemeasurable
    hY3_meas.aemeasurable e_scale.measurable e_scale.symm.measurable e_scale.left_inv]
  have hscale_eq : mutualInfoRV Prod.fst
      (⇑e_scale ∘ fun q : Bool × ℝ ↦ (if q.1 then a else -a) + q.2) (μ.prod ν) =
      mutualInfoRV Prod.fst
        (fun q : Bool × ℝ ↦
          (if q.1 then Real.sqrt (2 * a ^ 2 / σ ^ 2) else -Real.sqrt (2 * a ^ 2 / σ ^ 2)) + q.2)
        (μ.prod (gaussianReal 0 1)) := by
    rw [← hprod_scale,
      mutualInfoRV_map (Q := μ.prod ν) (φ := Prod.map id (fun x ↦ c * x))
        (measurable_id.prodMap (measurable_const_mul c)).aemeasurable measurable_fst hY4_meas]
    congr 1; ext ⟨b, x⟩
    change c * ((if b then a else -a) + x) =
      (if b then Real.sqrt (2 * a ^ 2 / σ ^ 2) else -Real.sqrt (2 * a ^ 2 / σ ^ 2)) + c * x
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true, mul_add, mul_neg, hca]
  rw [hscale_eq, mutualInfoRV_def, ← bpskJointLaw_eq_map, ofReal_bpskAWGNNats]

/-- For a complex scalar BPSK-AWGN channel $Y = h(\sqrt{P} B) + N$ with $N \sim \mathcal{CN}(0,
\sigma^2)$ independent of $B$, the mutual information equals the real BPSK-AWGN kernel evaluated at
the effective SNR $2 P |h|^2 / \sigma^2$. -/
theorem mutualInfoRV_complex_bpsk_awgn_eq_bpskAWGNNats {P σ : ℝ} (hP : 0 < P) (hσ : 0 < σ)
    (h : ℂ) (p : ℝ) :
    mutualInfoRV (fun q : Bool × ℂ ↦ (Real.sqrt P : ℂ) * bpskSign q.1)
        (fun q : Bool × ℂ ↦ h * ((Real.sqrt P : ℂ) * bpskSign q.1) + q.2)
        ((bpskInputPMF p).toMeasure.prod (complexCSCG (σ ^ 2))) =
      ENNReal.ofReal (bpskAWGNNats p (2 * P * ‖h‖ ^ 2 / σ ^ 2)) := by
  let μ := (bpskInputPMF p).toMeasure
  let P_meas := μ.prod (complexCSCG (σ ^ 2))
  obtain ⟨g₁, hg₁, hinv₁⟩ := bpskSign_leftInverse hP
  have hf₁ : Measurable (fun b : Bool ↦ (Real.sqrt P : ℂ) * bpskSign b) :=
    measurable_of_countable _
  have hY_meas : Measurable (fun q : Bool × ℂ ↦ h * ((Real.sqrt P : ℂ) * bpskSign q.1) + q.2) :=
    ((measurable_const_mul h).comp (hf₁.comp measurable_fst)).add measurable_snd
  have hdropX : mutualInfoRV (fun q : Bool × ℂ ↦ (Real.sqrt P : ℂ) * bpskSign q.1)
      (fun q : Bool × ℂ ↦ h * ((Real.sqrt P : ℂ) * bpskSign q.1) + q.2) P_meas =
      mutualInfoRV Prod.fst
        (fun q : Bool × ℂ ↦ h * ((Real.sqrt P : ℂ) * bpskSign q.1) + q.2) P_meas :=
    mutualInfoRV_comp_left_of_leftInverse measurable_fst.aemeasurable hY_meas.aemeasurable
      hf₁ hg₁ hinv₁
  rw [hdropX]
  by_cases hh : h = 0
  · subst hh
    simp only [zero_mul, zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_div, bpskAWGNNats_zero_right, ENNReal.ofReal_zero]
    exact (mutualInfoRV_eq_zero_iff_indepFun measurable_fst.aemeasurable
      measurable_snd.aemeasurable).2 (indepFun_prod measurable_id measurable_id)
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  let u : ℂ := star h / (‖h‖ : ℂ)
  have hu : ‖u‖ = 1 := by simp [u, hh_pos.ne']
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have huh : u * h = (‖h‖ : ℂ) := by
    dsimp only [u]
    rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul',
      show ((‖h‖ : ℂ) ^ 2) = (‖h‖ : ℂ) * (‖h‖ : ℂ) from sq _]
    exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hh_pos.ne')
  -- Step 1: Rotate observation by unit-modulus `u = conj h / ‖h‖` and absorb rotation into `N`.
  let a : ℝ := ‖h‖ * Real.sqrt P
  let e_rot : ℂ ≃ᵐ ℂ :=
    { toEquiv := Equiv.mulLeft₀ u hu_ne
      measurable_toFun := measurable_const_mul u
      measurable_invFun := measurable_const_mul u⁻¹ }
  have hP_rot : P_meas.map (Prod.map id (fun z ↦ u * z)) = P_meas := by
    dsimp only [P_meas]
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_const_mul u), Measure.map_id,
      complexCSCG_rotation (σ ^ 2) hu]
  have hY2_meas : Measurable (fun q : Bool × ℂ ↦ (a : ℂ) * bpskSign q.1 + q.2) :=
    ((measurable_const_mul (a : ℂ)).comp
      ((measurable_of_countable bpskSign).comp measurable_fst)).add measurable_snd
  have hrot_step : mutualInfoRV Prod.fst
      (fun q : Bool × ℂ ↦ h * ((Real.sqrt P : ℂ) * bpskSign q.1) + q.2) P_meas =
      mutualInfoRV Prod.fst (fun q : Bool × ℂ ↦ (a : ℂ) * bpskSign q.1 + q.2) P_meas := by
    rw [← mutualInfoRV_comp_right_of_leftInverse (P := P_meas) measurable_fst.aemeasurable
      hY_meas.aemeasurable e_rot.measurable e_rot.symm.measurable e_rot.left_inv]
    conv_rhs => rw [← hP_rot]
    rw [mutualInfoRV_map (Q := P_meas) (φ := Prod.map id (fun z ↦ u * z))
      (measurable_id.prodMap (measurable_const_mul u)).aemeasurable measurable_fst hY2_meas]
    congr 1
    ext ⟨b, z⟩
    change u * (h * ((Real.sqrt P : ℂ) * bpskSign b) + z) = (a : ℂ) * bpskSign b + u * z
    rw [mul_add, ← mul_assoc, ← mul_assoc, huh, Complex.ofReal_mul]
  rw [hrot_step]
  -- Step 2: Split `ℂ ≃ᵐ ℝ × ℝ` and drop the independent imaginary noise component.
  let ν := gaussianReal 0 (σ ^ 2 / 2).toNNReal
  let Q := μ.prod (ν.prod ν)
  have hP_to_Q : P_meas.map (Prod.map id complexToRealPair) = Q := by
    dsimp only [P_meas, Q, ν]
    rw [← Measure.map_prod_map _ _ measurable_id complexToRealPair.measurable, Measure.map_id,
      map_complexToRealPair_complexCSCG (sq_nonneg σ)]
  have hY_re_meas : Measurable (fun q : Bool × ℝ × ℝ ↦ (if q.1 then a else -a) + q.2.1) :=
    ((measurable_of_countable fun b : Bool ↦ if b then a else -a).comp measurable_fst).add
      measurable_snd.fst
  have hreal_step : mutualInfoRV Prod.fst
      (fun q : Bool × ℂ ↦ (a : ℂ) * bpskSign q.1 + q.2) P_meas =
      mutualInfoRV Prod.fst
        (fun q : Bool × ℝ × ℝ ↦ ((if q.1 then a else -a) + q.2.1, q.2.2)) Q := by
    rw [← mutualInfoRV_comp_right_of_leftInverse (P := P_meas) measurable_fst.aemeasurable
      hY2_meas.aemeasurable complexToRealPair.measurable complexToRealPair.symm.measurable
      complexToRealPair.left_inv]
    rw [← hP_to_Q,
      mutualInfoRV_map (Q := P_meas) (φ := Prod.map id complexToRealPair)
        (measurable_id.prodMap complexToRealPair.measurable).aemeasurable measurable_fst
        (hY_re_meas.prodMk measurable_snd.snd)]
    congr 1
    ext ⟨b, z⟩ <;> dsimp [complexToRealPair] <;> cases b <;> simp [bpskSign_def]
  rw [hreal_step]
  have hind_im : (fun q : Bool × ℝ × ℝ ↦ q.2.2) ⟂ᵢ[Q]
      (fun q : Bool × ℝ × ℝ ↦ (q.1, (if q.1 then a else -a) + q.2.1)) := by
    have hbase := indepFun_snd_comp_prod (μ := μ) (ν := ν.prod ν)
      measurable_fst.aemeasurable measurable_snd.aemeasurable
      (indepFun_prod measurable_id measurable_id)
    exact hbase.comp measurable_id
      (measurable_fst.prodMk
        (((measurable_of_countable fun b : Bool ↦ if b then a else -a).comp measurable_fst).add
          measurable_snd))
  rw [mutualInfoRV_eq_of_indepFun_snd (X := Prod.fst)
    (Y := fun q : Bool × ℝ × ℝ ↦ (if q.1 then a else -a) + q.2.1)
    (U := fun q : Bool × ℝ × ℝ ↦ q.2.2)
    measurable_fst.aemeasurable hY_re_meas.aemeasurable measurable_snd.snd.aemeasurable hind_im]
  -- Step 3: Marginalize out the unused imaginary noise coordinate and rescale by `√2 / σ`.
  have hQ_fst : Q.map (Prod.map id Prod.fst) = μ.prod ν := by
    dsimp only [Q]
    rw [← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hY3_meas : Measurable (fun q : Bool × ℝ ↦ (if q.1 then a else -a) + q.2) :=
    ((measurable_of_countable fun b : Bool ↦ if b then a else -a).comp measurable_fst).add
      measurable_snd
  have hdrop_im : mutualInfoRV Prod.fst
      (fun q : Bool × ℝ × ℝ ↦ (if q.1 then a else -a) + q.2.1) Q =
      mutualInfoRV Prod.fst (fun q : Bool × ℝ ↦ (if q.1 then a else -a) + q.2) (μ.prod ν) := by
    rw [← hQ_fst,
      mutualInfoRV_map (Q := Q) (φ := Prod.map id Prod.fst)
        (measurable_id.prodMap measurable_fst).aemeasurable measurable_fst hY3_meas]; rfl
  rw [hdrop_im, mutualInfoRV_real_bpsk_scale hσ (by positivity : 0 ≤ a) p]
  congr 2; dsimp only [a]; rw [mul_pow, Real.sq_sqrt hP.le]; ring

end ComplexBPSKAWGN

/-! ### 3. Exponential and Gamma SNR Pushforward Laws -/

section SNRLaws

private lemma map_snr_complexCSCG {P Ω σ : ℝ} (hP : 0 < P) (hΩ : 0 < Ω) (hσ : 0 < σ) :
    (complexCSCG Ω).map (fun h : ℂ ↦ 2 * P * ‖h‖ ^ 2 / σ ^ 2) =
      expMeasure (rayleighAvgSNR P Ω σ)⁻¹ := by
  have hnorm : (complexCSCG Ω).map (fun h : ℂ ↦ ‖h‖ ^ 2) = expMeasure (1 / Ω) := by
    have hmod := map_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin 1 → ℂ)
      (smul_one_posSemidef (ι := Fin 1) hΩ.le) 0
    rw [complexCSCG_def,
      Measure.map_map (by fun_prop : Measurable fun h : ℂ ↦ ‖h‖ ^ 2) (measurable_pi_apply 0)]
    simpa [sub_zero, Function.comp_def, expMeasure_map_const_mul hΩ] using hmod
  have hmul : (fun h : ℂ ↦ 2 * P * ‖h‖ ^ 2 / σ ^ 2) =
      (fun t : ℝ ↦ (2 * P / σ ^ 2) * t) ∘ (fun h : ℂ ↦ ‖h‖ ^ 2) := by
    ext h; dsimp only [Function.comp_apply]; ring
  rw [hmul, ← Measure.map_map (by fun_prop) (by fun_prop), hnorm,
    expMeasure_map_const_mul (by positivity : 0 < 2 * P / σ ^ 2)]
  congr 1; rw [rayleighAvgSNR_def]; field_simp [hP.ne', hΩ.ne', hσ.ne']

private lemma map_snr_properComplexGaussianMeasure {N : ℕ} (hN : 0 < N) {P Ω σ : ℝ}
    (hP : 0 < P) (hΩ : 0 < Ω) (hσ : 0 < σ) :
    (properComplexGaussianMeasure (0 : Fin N → ℂ)
        ((Ω : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))).map
      (fun h : Fin N → ℂ ↦ 2 * P * (∑ i, ‖h i‖ ^ 2) / σ ^ 2) =
      gammaMeasure (N : ℝ) (rayleighAvgSNR P Ω σ)⁻¹ := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let L : Matrix (Fin N) (Fin N) ℂ := ((Real.sqrt Ω : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))
  have hcov : L * (1 : Matrix (Fin N) (Fin N) ℂ) * Lᴴ =
      ((Ω : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
    dsimp only [L]
    rw [Matrix.mul_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hΩ.le]
  have haff := map_affine_properComplexGaussianMeasure (0 : Fin N → ℂ)
    (Matrix.PosSemidef.one (n := Fin N) (R := ℂ)) L 0
  simp only [Matrix.mulVec_zero, add_zero] at haff
  rw [hcov] at haff
  rw [← haff, Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : ((fun h : Fin N → ℂ ↦ 2 * P * (∑ i, ‖h i‖ ^ 2) / σ ^ 2) ∘ fun z ↦ L *ᵥ z) =
      (fun t : ℝ ↦ rayleighAvgSNR P Ω σ * t) ∘ (fun z : Fin N → ℂ ↦ ∑ i, ‖z i‖ ^ 2) := by
    ext z
    simp only [Function.comp_apply, L, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg Ω),
      mul_pow, Real.sq_sqrt hΩ.le, ← Finset.mul_sum, rayleighAvgSNR_def]
    ring
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_sum_norm_sq_properComplexGaussianMeasure (Fin N), Fintype.card_fin,
    gammaMeasure_map_const_mul (rayleighAvgSNR_pos hP hΩ hσ), one_div]

end SNRLaws

/-! ### 4. Scalar Rayleigh Communication and Sensing Mutual Information (§IV-A, App. C) -/

section ScalarRayleigh

private lemma condMutualInfo_scalar_bpsk_eq_ofReal_integral {P Ω σ : ℝ}
    (hP : 0 < P) (hΩ : 0 < Ω) (hσ : 0 < σ) (p : ℝ) :
    InformationTheory.kernelCondMutualInfoRV
        (fun ω : Bool × ℂ × ℂ ↦ (Real.sqrt P : ℂ) * bpskSign ω.1)
        (fun ω : Bool × ℂ × ℂ ↦ ω.2.1 * ((Real.sqrt P : ℂ) * bpskSign ω.1) + ω.2.2)
        (fun ω : Bool × ℂ × ℂ ↦ ω.2.1)
        (scalarComplexLinkLaw Ω σ p) =
      ENNReal.ofReal
        (∫ γ, bpskAWGNNats p γ ∂expMeasure (rayleighAvgSNR P Ω σ)⁻¹) := by
  have hfX : Measurable (fun ω : Bool × ℂ × ℂ ↦ (Real.sqrt P : ℂ) * bpskSign ω.1) :=
    (measurable_of_countable fun b : Bool ↦ (Real.sqrt P : ℂ) * bpskSign b).comp measurable_fst
  have hfY : Measurable
      (fun ω : Bool × ℂ × ℂ ↦ ω.2.1 * ((Real.sqrt P : ℂ) * bpskSign ω.1) + ω.2.2) :=
    (measurable_snd.fst.mul hfX).add measurable_snd.snd
  rw [kernelCondMutualInfoRV_congr_measure (scalarComplexLinkLaw_def Ω σ p),
    kernelCondMutualInfoRV_prod_mid_eq_lintegral hfX hfY]
  simp_rw [mutualInfoRV_complex_bpsk_awgn_eq_bpskAWGNNats hP hσ]
  have hsnr : Measurable (fun h : ℂ ↦ 2 * P * ‖h‖ ^ 2 / σ ^ 2) := by fun_prop
  rw [show (∫⁻ h : ℂ, ENNReal.ofReal (bpskAWGNNats p (2 * P * ‖h‖ ^ 2 / σ ^ 2)) ∂complexCSCG Ω) =
      ∫⁻ γ : ℝ, ENNReal.ofReal (bpskAWGNNats p γ)
        ∂((complexCSCG Ω).map (fun h : ℂ ↦ 2 * P * ‖h‖ ^ 2 / σ ^ 2)) from
    (lintegral_map (ENNReal.measurable_ofReal.comp (measurable_bpskAWGNNats p)) hsnr).symm,
    map_snr_complexCSCG hP hΩ hσ,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_bpskAWGNNats_expMeasure p (inv_pos.mpr (rayleighAvgSNR_pos hP hΩ hσ)))
      (ae_of_all _ fun γ ↦ bpskAWGNNats_nonneg p γ)]

/-- Scalar Rayleigh-fading communication mutual information as an expectation against
`expMeasure (rayleighAvgSNR P Ω_H σ₁)⁻¹`. -/
theorem rayleighCommMI_eq_integral_expMeasure {P Ω_H σ₁ : ℝ}
    (hP : 0 < P) (hΩ : 0 < Ω_H) (hσ : 0 < σ₁) (p : ℝ) :
    rayleighCommMI P Ω_H σ₁ p =
      ∫ γ, bpskAWGNMI p γ ∂expMeasure (rayleighAvgSNR P Ω_H σ₁)⁻¹ := by
  rw [rayleighCommMI_def, condMutualInfo_scalar_bpsk_eq_ofReal_integral hP hΩ hσ p,
    ENNReal.toReal_ofReal (integral_nonneg fun γ ↦ bpskAWGNNats_nonneg p γ),
    ← integral_div]
  simp_rw [bpskAWGNMI_def]

/-- Scalar Rayleigh-fading communication mutual information $R(p) = \int_0^\infty J(p, \gamma)
w_c(\gamma)\,d\gamma$ (App. C, eq. (R_bpsk)). -/
theorem rayleighCommMI_eq_integral {P Ω_H σ₁ : ℝ}
    (hP : 0 < P) (hΩ : 0 < Ω_H) (hσ : 0 < σ₁) (p : ℝ) :
    rayleighCommMI P Ω_H σ₁ p =
      ∫ γ in Set.Ioi (0 : ℝ),
        bpskAWGNMI p γ * exponentialPDFReal (rayleighAvgSNR P Ω_H σ₁)⁻¹ γ := by
  rw [rayleighCommMI_eq_integral_expMeasure hP hΩ hσ p,
    integral_expMeasure_eq_integral_Ioi (inv_pos.mpr (rayleighAvgSNR_pos hP hΩ hσ))]
  refine setIntegral_congr_fun measurableSet_Ioi fun γ hγ ↦ ?_
  rw [exponentialPDFReal_eq_of_pos (Set.mem_Ioi.mp hγ), smul_eq_mul, mul_comm]

private lemma scalarComplexLinkLaw_map_signFlip (Ω σ p : ℝ) :
    (scalarComplexLinkLaw Ω σ p).map
        (fun ω : Bool × ℂ × ℂ ↦ (ω.1, (bpskSign ω.1 * ω.2.1, ω.2.2))) =
      scalarComplexLinkLaw Ω σ p := by
  let φ : Bool × ℂ × ℂ → Bool × ℂ × ℂ := fun ω ↦ (ω.1, (bpskSign ω.1 * ω.2.1, ω.2.2))
  have hφ : Measurable φ :=
    measurable_fst.prodMk
      ((((measurable_of_countable bpskSign).comp measurable_fst).mul measurable_snd.fst).prodMk
        measurable_snd.snd)
  ext t ht
  rw [Measure.map_apply hφ ht, scalarComplexLinkLaw_def, Measure.prod_apply (hφ ht),
    Measure.prod_apply ht]
  refine lintegral_congr fun b ↦ ?_
  have hmap_b : ((complexCSCG Ω).prod (complexCSCG (σ ^ 2))).map
      (Prod.map (fun s : ℂ ↦ bpskSign b * s) id) =
      (complexCSCG Ω).prod (complexCSCG (σ ^ 2)) := by
    rw [← Measure.map_prod_map _ _ (measurable_const_mul _) measurable_id, Measure.map_id]
    cases b with
    | true => simp [bpskSign_def]
    | false =>
      have hneg : (fun s : ℂ ↦ bpskSign false * s) = fun s ↦ -s := by ext s; simp [bpskSign_def]
      rw [hneg, complexCSCG_neg]
  conv_rhs => rw [← hmap_b]
  rw [Measure.map_apply ((measurable_const_mul _).prodMap measurable_id)
    (measurable_prodMk_left ht)]
  rfl

/-- For the scalar Rayleigh sensing link $V = S(\sqrt{P} B) + N_2$ with circularly symmetric
$S \sim \mathcal{CN}(0, \Omega_S)$, the transmitted symbol $X = \sqrt{P} B$ and the observation
$V$ are independent, so $I(X; V) = 0$. -/
theorem rayleighSensMI_input_output_indep (P Ω_S σ₂ p : ℝ) :
    mutualInfoRV
      (fun ω : Bool × ℂ × ℂ ↦ (Real.sqrt P : ℂ) * bpskSign ω.1)
      (fun ω : Bool × ℂ × ℂ ↦ ω.2.1 * ((Real.sqrt P : ℂ) * bpskSign ω.1) + ω.2.2)
      (scalarComplexLinkLaw Ω_S σ₂ p) = 0 := by
  let φ : Bool × ℂ × ℂ → Bool × ℂ × ℂ := fun ω ↦ (ω.1, (bpskSign ω.1 * ω.2.1, ω.2.2))
  have hφ : Measurable φ :=
    measurable_fst.prodMk
      ((((measurable_of_countable bpskSign).comp measurable_fst).mul measurable_snd.fst).prodMk
        measurable_snd.snd)
  have hX : Measurable (fun ω : Bool × ℂ × ℂ ↦ (Real.sqrt P : ℂ) * bpskSign ω.1) :=
    (measurable_of_countable fun b : Bool ↦ (Real.sqrt P : ℂ) * bpskSign b).comp measurable_fst
  have hV : Measurable
      (fun ω : Bool × ℂ × ℂ ↦ ω.2.1 * ((Real.sqrt P : ℂ) * bpskSign ω.1) + ω.2.2) :=
    (measurable_snd.fst.mul hX).add measurable_snd.snd
  rw [← scalarComplexLinkLaw_map_signFlip Ω_S σ₂ p, mutualInfoRV_map hφ.aemeasurable hX hV]
  have hV_comp : ((fun ω : Bool × ℂ × ℂ ↦ ω.2.1 * ((Real.sqrt P : ℂ) * bpskSign ω.1) + ω.2.2) ∘ φ) =
      (fun q : ℂ × ℂ ↦ q.1 * (Real.sqrt P : ℂ) + q.2) ∘ Prod.snd := by
    ext ⟨b, s, n⟩
    simp only [Function.comp_apply, φ]
    calc bpskSign b * s * ((Real.sqrt P : ℂ) * bpskSign b) + n
      _ = (bpskSign b * bpskSign b) * (s * (Real.sqrt P : ℂ)) + n := by ring
      _ = s * (Real.sqrt P : ℂ) + n := by rw [bpskSign_sq, one_mul]
  have hX_comp : ((fun ω : Bool × ℂ × ℂ ↦ (Real.sqrt P : ℂ) * bpskSign ω.1) ∘ φ) =
      (fun b : Bool ↦ (Real.sqrt P : ℂ) * bpskSign b) ∘ Prod.fst := rfl
  have hV_snd : Measurable (fun q : ℂ × ℂ ↦ q.1 * (Real.sqrt P : ℂ) + q.2) :=
    (measurable_fst.mul measurable_const).add measurable_snd
  rw [hX_comp, hV_comp,
    mutualInfoRV_eq_zero_iff_indepFun
      ((measurable_of_countable _).comp measurable_fst).aemeasurable
      (hV_snd.comp measurable_snd).aemeasurable,
    scalarComplexLinkLaw_def]
  exact (indepFun_prod measurable_id measurable_id).comp (measurable_of_countable _) hV_snd

/-- Scalar Rayleigh-fading symbol-unaware sensing mutual information
$G(p) = \log_2(1 + P \Omega_S / \sigma_2^2) - \int_0^\infty J(p, \gamma) w_s(\gamma)\,d\gamma$
(§IV-A eq. (G_bpsk), App. C). -/
theorem rayleighSensMI_eq_sub_integral {P Ω_S σ₂ : ℝ}
    (hP : 0 < P) (hΩ : 0 < Ω_S) (hσ : 0 < σ₂) (p : ℝ) :
    rayleighSensMI P Ω_S σ₂ p =
      Real.logb 2 (1 + P * Ω_S / σ₂ ^ 2) -
        ∫ γ in Set.Ioi (0 : ℝ),
          bpskAWGNMI p γ * exponentialPDFReal (rayleighAvgSNR P Ω_S σ₂)⁻¹ γ := by
  let P_law := scalarComplexLinkLaw Ω_S σ₂ p
  let X : Bool × ℂ × ℂ → ℂ := fun ω ↦ (Real.sqrt P : ℂ) * bpskSign ω.1
  let S : Bool × ℂ × ℂ → ℂ := fun ω ↦ ω.2.1
  let V : Bool × ℂ × ℂ → ℂ := fun ω ↦ ω.2.1 * ((Real.sqrt P : ℂ) * bpskSign ω.1) + ω.2.2
  have hX : Measurable X :=
    (measurable_of_countable fun b : Bool ↦ (Real.sqrt P : ℂ) * bpskSign b).comp measurable_fst
  have hS : Measurable S := measurable_snd.fst
  have hV : Measurable V := (hS.mul hX).add measurable_snd.snd
  -- Chain rule: `I(S; V) + I(B; V | S) = I((S, B); V) = I(B; V) + I(S; V | B)`.
  have hchain1 := InformationTheory.kernelMutualInfoRV_prod_left S Prod.fst V P_law
    hS.aemeasurable measurable_fst.aemeasurable hV.aemeasurable
  have hchain2 := InformationTheory.kernelMutualInfoRV_prod_left Prod.fst S V P_law
    measurable_fst.aemeasurable hS.aemeasurable hV.aemeasurable
  have hswap : mutualInfoRV (fun ω ↦ (S ω, ω.1)) V P_law =
      mutualInfoRV (fun ω ↦ (ω.1, S ω)) V P_law :=
    (mutualInfoRV_comp_left_of_leftInverse (P := P_law)
      (hS.prodMk measurable_fst).aemeasurable hV.aemeasurable
      measurable_swap measurable_swap Prod.swap_swap).symm
  have hchain : mutualInfoRV S V P_law +
    InformationTheory.kernelCondMutualInfoRV Prod.fst V S P_law =
      mutualInfoRV Prod.fst V P_law +
        InformationTheory.kernelCondMutualInfoRV S V Prod.fst P_law := by
    rw [← hchain1, hswap, hchain2]
  -- Evaluate `I(B; V) = 0`.
  obtain ⟨g₁, hg₁, hinv₁⟩ := bpskSign_leftInverse hP
  have hBV : mutualInfoRV Prod.fst V P_law = 0 := by
    rw [← mutualInfoRV_comp_left_of_leftInverse (P := P_law) measurable_fst.aemeasurable
      hV.aemeasurable (measurable_of_countable fun b ↦ (Real.sqrt P : ℂ) * bpskSign b) hg₁ hinv₁]
    exact rayleighSensMI_input_output_indep P Ω_S σ₂ p
  -- Evaluate `I(B; V | S) = I(X; V | S)`.
  have hBVS : InformationTheory.kernelCondMutualInfoRV Prod.fst V S P_law =
      ENNReal.ofReal (∫ γ, bpskAWGNNats p γ ∂expMeasure (rayleighAvgSNR P Ω_S σ₂)⁻¹) := by
    rw [← condMutualInfo_scalar_bpsk_eq_ofReal_integral hP hΩ hσ p]
    rw [kernelCondMutualInfoRV_congr_measure (scalarComplexLinkLaw_def Ω_S σ₂ p),
      kernelCondMutualInfoRV_congr_measure (scalarComplexLinkLaw_def Ω_S σ₂ p),
      kernelCondMutualInfoRV_prod_mid_eq_lintegral measurable_fst hV,
      kernelCondMutualInfoRV_prod_mid_eq_lintegral hX hV]
    refine lintegral_congr fun s ↦ ?_
    exact (mutualInfoRV_comp_left_of_leftInverse measurable_fst.aemeasurable
      (((measurable_const_mul s).comp
        ((measurable_of_countable fun b ↦ (Real.sqrt P : ℂ) * bpskSign b).comp measurable_fst)).add
        measurable_snd).aemeasurable
      (measurable_of_countable fun b ↦ (Real.sqrt P : ℂ) * bpskSign b) hg₁ hinv₁).symm
  -- Evaluate `I(S; V | B) = log(1 + P Ω_S / σ₂^2)`.
  have hSVB : InformationTheory.kernelCondMutualInfoRV S V Prod.fst P_law =
      ENNReal.ofReal (Real.log (1 + P * Ω_S / σ₂ ^ 2)) := by
    rw [kernelCondMutualInfoRV_congr_measure (scalarComplexLinkLaw_def Ω_S σ₂ p),
      kernelCondMutualInfoRV_prod_right_eq_lintegral hS hV]
    have hpt : ∀ b : Bool,
        mutualInfoRV (fun q : ℂ × ℂ ↦ q.1)
          (fun q : ℂ × ℂ ↦ q.1 * ((Real.sqrt P : ℂ) * bpskSign b) + q.2)
          ((complexCSCG Ω_S).prod (complexCSCG (σ₂ ^ 2))) =
        ENNReal.ofReal (Real.log (1 + P * Ω_S / σ₂ ^ 2)) := fun b ↦ by
      have hcomm : (fun q : ℂ × ℂ ↦ q.1 * ((Real.sqrt P : ℂ) * bpskSign b) + q.2) =
          fun q : ℂ × ℂ ↦ ((Real.sqrt P : ℂ) * bpskSign b) * q.1 + q.2 := by ext q; ring
      rw [hcomm, mutualInfoRV_complexCSCG_awgn hΩ.le hσ ((Real.sqrt P : ℂ) * bpskSign b),
        norm_mul_bpskSign hP b]
    rw [lintegral_congr hpt, lintegral_const, measure_univ, mul_one]
  -- Combine in `ℝ≥0∞` and convert to `ℝ`.
  rw [hBV, zero_add, hBVS, hSVB] at hchain
  have hSV_ne : mutualInfoRV S V P_law ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hchain ▸ le_self_add)
  have hlog_nonneg : 0 ≤ Real.log (1 + P * Ω_S / σ₂ ^ 2) :=
    Real.log_nonneg (by linarith [show 0 ≤ P * Ω_S / σ₂ ^ 2 by positivity])
  have hreal := congrArg ENNReal.toReal hchain
  rw [ENNReal.toReal_add hSV_ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (integral_nonneg fun γ ↦ bpskAWGNNats_nonneg p γ),
    ENNReal.toReal_ofReal hlog_nonneg] at hreal
  have hsub : (mutualInfoRV S V P_law).toReal =
      Real.log (1 + P * Ω_S / σ₂ ^ 2) -
        ∫ γ, bpskAWGNNats p γ ∂expMeasure (rayleighAvgSNR P Ω_S σ₂)⁻¹ := by
    linarith
  rw [rayleighSensMI_def]
  change (mutualInfoRV S V P_law).toReal / Real.log 2 =
    Real.log (1 + P * Ω_S / σ₂ ^ 2) / Real.log 2 -
      ∫ γ in Set.Ioi (0 : ℝ),
        bpskAWGNMI p γ * exponentialPDFReal (rayleighAvgSNR P Ω_S σ₂)⁻¹ γ
  rw [hsub, sub_div, ← integral_div]
  congr 1
  simp_rw [← bpskAWGNMI_def]
  rw [integral_expMeasure_eq_integral_Ioi (inv_pos.mpr (rayleighAvgSNR_pos hP hΩ hσ))]
  refine setIntegral_congr_fun measurableSet_Ioi fun γ hγ ↦ ?_
  rw [exponentialPDFReal_eq_of_pos (Set.mem_Ioi.mp hγ), smul_eq_mul, mul_comm]

end ScalarRayleigh

/-! ### 5. i.i.d. SIMO-BPSK Communication and Sensing Mutual Information (§IV-B) -/

section SIMOReduction

private lemma condMutualInfo_simo_bpsk_eq_ofReal_integral {N : ℕ} (hN : 0 < N)
    {P Ω σ : ℝ} (hP : 0 < P) (hΩ : 0 < Ω) (hσ : 0 < σ) (p : ℝ) :
    InformationTheory.kernelCondMutualInfoRV
        (fun ω : Bool × (Fin N → ℂ) × (Fin N → ℂ) ↦ (Real.sqrt P : ℂ) * bpskSign ω.1)
        (fun ω : Bool × (Fin N → ℂ) × (Fin N → ℂ) ↦
          fun i ↦ ω.2.1 i * ((Real.sqrt P : ℂ) * bpskSign ω.1) + ω.2.2 i)
        (fun ω : Bool × (Fin N → ℂ) × (Fin N → ℂ) ↦ ω.2.1)
        (simoComplexLinkLaw N Ω σ p) =
      ENNReal.ofReal
        (∫ γ, bpskAWGNNats p γ ∂gammaMeasure (N : ℝ) (rayleighAvgSNR P Ω σ)⁻¹) := by
  have hfX0 : Measurable (fun b : Bool ↦ (Real.sqrt P : ℂ) * bpskSign b) :=
    measurable_of_countable _
  have hfX : Measurable
      (fun ω : Bool × (Fin N → ℂ) × (Fin N → ℂ) ↦ (Real.sqrt P : ℂ) * bpskSign ω.1) :=
    hfX0.comp measurable_fst
  have hfY : Measurable (fun ω : Bool × (Fin N → ℂ) × (Fin N → ℂ) ↦
      fun i ↦ ω.2.1 i * ((Real.sqrt P : ℂ) * bpskSign ω.1) + ω.2.2 i) :=
    Measurable.of_eval fun i ↦
      (((measurable_pi_apply i).comp measurable_snd.fst).mul hfX).add
        ((measurable_pi_apply i).comp measurable_snd.snd)
  rw [kernelCondMutualInfoRV_congr_measure (simoComplexLinkLaw_def N Ω σ p),
    kernelCondMutualInfoRV_prod_mid_eq_lintegral hfX hfY]
  have hpt : ∀ h : Fin N → ℂ,
      mutualInfoRV (fun q : Bool × (Fin N → ℂ) ↦ (Real.sqrt P : ℂ) * bpskSign q.1)
        (fun q i ↦ h i * ((Real.sqrt P : ℂ) * bpskSign q.1) + q.2 i)
        ((bpskInputPMF p).toMeasure.prod
          (properComplexGaussianMeasure (0 : Fin N → ℂ)
            (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)))) =
      ENNReal.ofReal (bpskAWGNNats p (2 * P * (∑ i, ‖h i‖ ^ 2) / σ ^ 2)) := fun h ↦ by
    rw [mutualInfoRV_simo_awgn_eq_scalar h σ hfX0,
      mutualInfoRV_complex_bpsk_awgn_eq_bpskAWGNNats hP hσ
        (Real.sqrt (∑ i, ‖h i‖ ^ 2) : ℂ) p]
    have hsum_nonneg : 0 ≤ ∑ i : Fin N, ‖h i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hsum_nonneg]
  simp_rw [hpt]
  have hsnr : Measurable (fun h : Fin N → ℂ ↦ 2 * P * (∑ i, ‖h i‖ ^ 2) / σ ^ 2) := by fun_prop
  rw [show (∫⁻ h : Fin N → ℂ, ENNReal.ofReal (bpskAWGNNats p (2 * P * (∑ i, ‖h i‖ ^ 2) / σ ^ 2))
        ∂properComplexGaussianMeasure (0 : Fin N → ℂ) ((Ω : ℂ) • 1)) =
      ∫⁻ γ : ℝ, ENNReal.ofReal (bpskAWGNNats p γ)
        ∂((properComplexGaussianMeasure (0 : Fin N → ℂ) ((Ω : ℂ) • 1)).map
          (fun h : Fin N → ℂ ↦ 2 * P * (∑ i, ‖h i‖ ^ 2) / σ ^ 2)) from
    (lintegral_map (ENNReal.measurable_ofReal.comp (measurable_bpskAWGNNats p)) hsnr).symm,
    map_snr_properComplexGaussianMeasure hN hP hΩ hσ,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_bpskAWGNNats_gammaMeasure p (Nat.cast_pos.mpr hN)
        (inv_pos.mpr (rayleighAvgSNR_pos hP hΩ hσ)))
      (ae_of_all _ fun γ ↦ bpskAWGNNats_nonneg p γ)]

/-- i.i.d. SIMO-BPSK communication mutual information as an expectation against
`gammaMeasure (N_c : ℝ) (rayleighAvgSNR P Ω_c σ)⁻¹`. -/
theorem simoCommMI_eq_integral_gammaMeasure {N_c : ℕ} (hN : 0 < N_c) {P Ω_c σ : ℝ}
    (hP : 0 < P) (hΩ : 0 < Ω_c) (hσ : 0 < σ) (p : ℝ) :
    simoCommMI N_c P Ω_c σ p =
      ∫ γ, bpskAWGNMI p γ ∂gammaMeasure (N_c : ℝ) (rayleighAvgSNR P Ω_c σ)⁻¹ := by
  rw [simoCommMI_def, condMutualInfo_simo_bpsk_eq_ofReal_integral hN hP hΩ hσ p,
    ENNReal.toReal_ofReal (integral_nonneg fun γ ↦ bpskAWGNNats_nonneg p γ),
    ← integral_div]
  simp_rw [bpskAWGNMI_def]

/-- i.i.d. SIMO-BPSK communication mutual information
$R(p) = \int_0^\infty J(p, \gamma)\,f_{\mathrm{Gamma}(N_c, \theta_c^{-1})}(\gamma)\,d\gamma$
(§IV-B). -/
theorem simoCommMI_eq_integral {N_c : ℕ} (hN : 0 < N_c) {P Ω_c σ : ℝ}
    (hP : 0 < P) (hΩ : 0 < Ω_c) (hσ : 0 < σ) (p : ℝ) :
    simoCommMI N_c P Ω_c σ p =
      ∫ γ in Set.Ioi (0 : ℝ),
        bpskAWGNMI p γ * gammaPDFReal (N_c : ℝ) (rayleighAvgSNR P Ω_c σ)⁻¹ γ := by
  rw [simoCommMI_eq_integral_gammaMeasure hN hP hΩ hσ p,
    integral_gammaMeasure_eq_integral_Ioi (Nat.cast_pos.mpr hN)
      (inv_pos.mpr (rayleighAvgSNR_pos hP hΩ hσ))]
  refine setIntegral_congr_fun measurableSet_Ioi fun γ hγ ↦ ?_
  rw [gammaPDFReal_of_nonneg (Set.mem_Ioi.mp hγ).le, smul_eq_mul, mul_comm]

private lemma simoComplexLinkLaw_map_signFlip (N : ℕ) (Ω σ p : ℝ) :
    (simoComplexLinkLaw N Ω σ p).map
        (fun ω : Bool × (Fin N → ℂ) × (Fin N → ℂ) ↦ (ω.1, (bpskSign ω.1 • ω.2.1, ω.2.2))) =
      simoComplexLinkLaw N Ω σ p := by
  let μS := properComplexGaussianMeasure (0 : Fin N → ℂ)
    ((Ω : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))
  let μN := properComplexGaussianMeasure (0 : Fin N → ℂ)
    (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))
  let φ : Bool × (Fin N → ℂ) × (Fin N → ℂ) → Bool × (Fin N → ℂ) × (Fin N → ℂ) :=
    fun ω ↦ (ω.1, (bpskSign ω.1 • ω.2.1, ω.2.2))
  have hφ : Measurable φ :=
    measurable_fst.prodMk
      ((Measurable.of_eval fun i ↦
          ((measurable_of_countable bpskSign).comp measurable_fst).mul
            ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk
        measurable_snd.snd)
  ext t ht
  rw [Measure.map_apply hφ ht, simoComplexLinkLaw_def, Measure.prod_apply (hφ ht),
    Measure.prod_apply ht]
  refine lintegral_congr fun b ↦ ?_
  have hrot_b : μS.map (fun s : Fin N → ℂ ↦ bpskSign b • s) = μS := by
    cases b with
    | true => simp [bpskSign_def]
    | false =>
      have hneg : (fun s : Fin N → ℂ ↦ bpskSign false • s) = fun s ↦ (-1 : ℂ) • s := by
        ext s i; simp [bpskSign_def]
      rw [hneg]
      exact properComplexGaussianMeasure_centered_rotation
        ((Ω : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) (u := -1) (by simp)
  have hsmul_meas : Measurable (fun s : Fin N → ℂ ↦ bpskSign b • s) :=
    Measurable.of_eval fun i ↦ (measurable_const_mul (bpskSign b)).comp (measurable_pi_apply i)
  have hmap_b : (μS.prod μN).map (Prod.map (fun s : Fin N → ℂ ↦ bpskSign b • s) id) =
      μS.prod μN := by
    rw [← Measure.map_prod_map _ _ hsmul_meas measurable_id, Measure.map_id, hrot_b]
  conv_rhs => rw [← hmap_b]
  rw [Measure.map_apply (hsmul_meas.prodMap measurable_id) (measurable_prodMk_left ht)]
  rfl

/-- For the i.i.d. SIMO-BPSK sensing link $\bm{V} = \bm{S}(\sqrt{P} B) + \bm{N}_2$ with centered
circularly symmetric $\bm{S} \sim \mathcal{CN}(0, \Omega_s I_{N_s})$, the transmitted symbol
$X = \sqrt{P} B$ and the observation $\bm{V}$ are independent, so $I(X; \bm{V}) = 0$. -/
theorem simoSensMI_input_output_indep (N_s : ℕ) (P Ω_s σ p : ℝ) :
    mutualInfoRV
      (fun ω : Bool × (Fin N_s → ℂ) × (Fin N_s → ℂ) ↦ (Real.sqrt P : ℂ) * bpskSign ω.1)
      (fun ω : Bool × (Fin N_s → ℂ) × (Fin N_s → ℂ) ↦
        fun i ↦ ω.2.1 i * ((Real.sqrt P : ℂ) * bpskSign ω.1) + ω.2.2 i)
      (simoComplexLinkLaw N_s Ω_s σ p) = 0 := by
  let φ : Bool × (Fin N_s → ℂ) × (Fin N_s → ℂ) → Bool × (Fin N_s → ℂ) × (Fin N_s → ℂ) :=
    fun ω ↦ (ω.1, (bpskSign ω.1 • ω.2.1, ω.2.2))
  have hφ : Measurable φ :=
    measurable_fst.prodMk
      ((Measurable.of_eval fun i ↦
          ((measurable_of_countable bpskSign).comp measurable_fst).mul
            ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk
        measurable_snd.snd)
  have hX : Measurable
      (fun ω : Bool × (Fin N_s → ℂ) × (Fin N_s → ℂ) ↦ (Real.sqrt P : ℂ) * bpskSign ω.1) :=
    (measurable_of_countable fun b : Bool ↦ (Real.sqrt P : ℂ) * bpskSign b).comp measurable_fst
  have hV : Measurable (fun ω : Bool × (Fin N_s → ℂ) × (Fin N_s → ℂ) ↦
      fun i ↦ ω.2.1 i * ((Real.sqrt P : ℂ) * bpskSign ω.1) + ω.2.2 i) :=
    Measurable.of_eval fun i ↦
      (((measurable_pi_apply i).comp measurable_snd.fst).mul hX).add
        ((measurable_pi_apply i).comp measurable_snd.snd)
  rw [← simoComplexLinkLaw_map_signFlip N_s Ω_s σ p, mutualInfoRV_map hφ.aemeasurable hX hV]
  have hV_comp : ((fun ω : Bool × (Fin N_s → ℂ) × (Fin N_s → ℂ) ↦
      fun i ↦ ω.2.1 i * ((Real.sqrt P : ℂ) * bpskSign ω.1) + ω.2.2 i) ∘ φ) =
      (fun q : (Fin N_s → ℂ) × (Fin N_s → ℂ) ↦ fun i ↦ q.1 i * (Real.sqrt P : ℂ) + q.2 i) ∘
        Prod.snd := by
    ext ⟨b, s, n⟩ i
    simp only [Function.comp_apply, φ, Pi.smul_apply, smul_eq_mul]
    calc bpskSign b * s i * ((Real.sqrt P : ℂ) * bpskSign b) + n i
      _ = (bpskSign b * bpskSign b) * (s i * (Real.sqrt P : ℂ)) + n i := by ring
      _ = s i * (Real.sqrt P : ℂ) + n i := by rw [bpskSign_sq, one_mul]
  have hX_comp : ((fun ω : Bool × (Fin N_s → ℂ) × (Fin N_s → ℂ) ↦
      (Real.sqrt P : ℂ) * bpskSign ω.1) ∘ φ) =
      (fun b : Bool ↦ (Real.sqrt P : ℂ) * bpskSign b) ∘ Prod.fst := rfl
  have hV_snd : Measurable (fun q : (Fin N_s → ℂ) × (Fin N_s → ℂ) ↦
      fun i ↦ q.1 i * (Real.sqrt P : ℂ) + q.2 i) :=
    Measurable.of_eval fun i ↦
      (((measurable_pi_apply i).comp measurable_fst).mul measurable_const).add
        ((measurable_pi_apply i).comp measurable_snd)
  rw [hX_comp, hV_comp,
    mutualInfoRV_eq_zero_iff_indepFun
      ((measurable_of_countable _).comp measurable_fst).aemeasurable
      (hV_snd.comp measurable_snd).aemeasurable,
    simoComplexLinkLaw_def]
  exact (indepFun_prod measurable_id measurable_id).comp (measurable_of_countable _) hV_snd

/-- i.i.d. SIMO-BPSK symbol-unaware sensing mutual information
$G(p) = N_s \log_2(1 + P \Omega_s / \sigma^2) - \int_0^\infty J(p, \gamma)\,
f_{\mathrm{Gamma}(N_s, \theta_s^{-1})}(\gamma)\,d\gamma$ (§IV-B). -/
theorem simoSensMI_eq_sub_integral {N_s : ℕ} (hN : 0 < N_s) {P Ω_s σ : ℝ}
    (hP : 0 < P) (hΩ : 0 < Ω_s) (hσ : 0 < σ) (p : ℝ) :
    simoSensMI N_s P Ω_s σ p =
      (N_s : ℝ) * Real.logb 2 (1 + P * Ω_s / σ ^ 2) -
        ∫ γ in Set.Ioi (0 : ℝ),
          bpskAWGNMI p γ * gammaPDFReal (N_s : ℝ) (rayleighAvgSNR P Ω_s σ)⁻¹ γ := by
  let P_law := simoComplexLinkLaw N_s Ω_s σ p
  let X : Bool × (Fin N_s → ℂ) × (Fin N_s → ℂ) → ℂ :=
    fun ω ↦ (Real.sqrt P : ℂ) * bpskSign ω.1
  let S : Bool × (Fin N_s → ℂ) × (Fin N_s → ℂ) → Fin N_s → ℂ := fun ω ↦ ω.2.1
  let V : Bool × (Fin N_s → ℂ) × (Fin N_s → ℂ) → Fin N_s → ℂ :=
    fun ω i ↦ ω.2.1 i * ((Real.sqrt P : ℂ) * bpskSign ω.1) + ω.2.2 i
  have hX : Measurable X :=
    (measurable_of_countable fun b : Bool ↦ (Real.sqrt P : ℂ) * bpskSign b).comp measurable_fst
  have hS : Measurable S := measurable_snd.fst
  have hV : Measurable V :=
    Measurable.of_eval fun i ↦
      (((measurable_pi_apply i).comp hS).mul hX).add
        ((measurable_pi_apply i).comp measurable_snd.snd)
  -- Chain rule: `I(S; V) + I(B; V | S) = I((S, B); V) = I(B; V) + I(S; V | B)`.
  have hchain1 := InformationTheory.kernelMutualInfoRV_prod_left S Prod.fst V P_law
    hS.aemeasurable measurable_fst.aemeasurable hV.aemeasurable
  have hchain2 := InformationTheory.kernelMutualInfoRV_prod_left Prod.fst S V P_law
    measurable_fst.aemeasurable hS.aemeasurable hV.aemeasurable
  have hswap : mutualInfoRV (fun ω ↦ (S ω, ω.1)) V P_law =
      mutualInfoRV (fun ω ↦ (ω.1, S ω)) V P_law :=
    (mutualInfoRV_comp_left_of_leftInverse (P := P_law)
      (hS.prodMk measurable_fst).aemeasurable hV.aemeasurable
      measurable_swap measurable_swap Prod.swap_swap).symm
  have hchain : mutualInfoRV S V P_law +
    InformationTheory.kernelCondMutualInfoRV Prod.fst V S P_law =
      mutualInfoRV Prod.fst V P_law +
        InformationTheory.kernelCondMutualInfoRV S V Prod.fst P_law := by
    rw [← hchain1, hswap, hchain2]
  -- Evaluate `I(B; V) = 0`.
  obtain ⟨g₁, hg₁, hinv₁⟩ := bpskSign_leftInverse hP
  have hBV : mutualInfoRV Prod.fst V P_law = 0 := by
    rw [← mutualInfoRV_comp_left_of_leftInverse (P := P_law) measurable_fst.aemeasurable
      hV.aemeasurable (measurable_of_countable fun b ↦ (Real.sqrt P : ℂ) * bpskSign b) hg₁ hinv₁]
    exact simoSensMI_input_output_indep N_s P Ω_s σ p
  -- Evaluate `I(B; V | S) = I(X; V | S)`.
  have hBVS : InformationTheory.kernelCondMutualInfoRV Prod.fst V S P_law =
      ENNReal.ofReal
        (∫ γ, bpskAWGNNats p γ ∂gammaMeasure (N_s : ℝ) (rayleighAvgSNR P Ω_s σ)⁻¹) := by
    rw [← condMutualInfo_simo_bpsk_eq_ofReal_integral hN hP hΩ hσ p]
    rw [kernelCondMutualInfoRV_congr_measure (simoComplexLinkLaw_def N_s Ω_s σ p),
      kernelCondMutualInfoRV_congr_measure (simoComplexLinkLaw_def N_s Ω_s σ p),
      kernelCondMutualInfoRV_prod_mid_eq_lintegral measurable_fst hV,
      kernelCondMutualInfoRV_prod_mid_eq_lintegral hX hV]
    refine lintegral_congr fun s ↦ ?_
    have hVs : Measurable (fun q : Bool × (Fin N_s → ℂ) ↦
        fun i ↦ s i * ((Real.sqrt P : ℂ) * bpskSign q.1) + q.2 i) :=
      Measurable.of_eval fun i ↦
        ((measurable_const_mul (s i)).comp
          ((measurable_of_countable fun b ↦ (Real.sqrt P : ℂ) * bpskSign b).comp
            measurable_fst)).add ((measurable_pi_apply i).comp measurable_snd)
    exact (mutualInfoRV_comp_left_of_leftInverse measurable_fst.aemeasurable hVs.aemeasurable
      (measurable_of_countable fun b ↦ (Real.sqrt P : ℂ) * bpskSign b) hg₁ hinv₁).symm
  -- Evaluate `I(S; V | B) = N_s * log(1 + P Ω_s / σ^2)`.
  have hSVB : InformationTheory.kernelCondMutualInfoRV S V Prod.fst P_law =
      ENNReal.ofReal ((N_s : ℝ) * Real.log (1 + P * Ω_s / σ ^ 2)) := by
    rw [kernelCondMutualInfoRV_congr_measure (simoComplexLinkLaw_def N_s Ω_s σ p),
      kernelCondMutualInfoRV_prod_right_eq_lintegral hS hV]
    have hpt : ∀ b : Bool,
        mutualInfoRV (fun q : (Fin N_s → ℂ) × (Fin N_s → ℂ) ↦ q.1)
          (fun q i ↦ q.1 i * ((Real.sqrt P : ℂ) * bpskSign b) + q.2 i)
          ((properComplexGaussianMeasure (0 : Fin N_s → ℂ)
              ((Ω_s : ℂ) • (1 : Matrix (Fin N_s) (Fin N_s) ℂ))).prod
            (properComplexGaussianMeasure (0 : Fin N_s → ℂ)
              (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N_s) (Fin N_s) ℂ)))) =
        ENNReal.ofReal ((N_s : ℝ) * Real.log (1 + P * Ω_s / σ ^ 2)) := fun b ↦ by
      have hcomm : (fun q : (Fin N_s → ℂ) × (Fin N_s → ℂ) ↦
          fun i ↦ q.1 i * ((Real.sqrt P : ℂ) * bpskSign b) + q.2 i) =
          fun q i ↦ ((Real.sqrt P : ℂ) * bpskSign b) * q.1 i + q.2 i := by ext q i; ring
      rw [hcomm, mutualInfoRV_properComplexGaussianMeasure_smul_one_awgn N_s hΩ.le hσ
        ((Real.sqrt P : ℂ) * bpskSign b), norm_mul_bpskSign hP b]
    rw [lintegral_congr hpt, lintegral_const, measure_univ, mul_one]
  -- Combine in `ℝ≥0∞` and convert to `ℝ`.
  rw [hBV, zero_add, hBVS, hSVB] at hchain
  have hSV_ne : mutualInfoRV S V P_law ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hchain ▸ le_self_add)
  have hlog_nonneg : 0 ≤ (N_s : ℝ) * Real.log (1 + P * Ω_s / σ ^ 2) :=
    mul_nonneg (Nat.cast_nonneg N_s)
      (Real.log_nonneg (by linarith [show 0 ≤ P * Ω_s / σ ^ 2 by positivity]))
  have hreal := congrArg ENNReal.toReal hchain
  rw [ENNReal.toReal_add hSV_ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (integral_nonneg fun γ ↦ bpskAWGNNats_nonneg p γ),
    ENNReal.toReal_ofReal hlog_nonneg] at hreal
  have hsub : (mutualInfoRV S V P_law).toReal =
      (N_s : ℝ) * Real.log (1 + P * Ω_s / σ ^ 2) -
        ∫ γ, bpskAWGNNats p γ ∂gammaMeasure (N_s : ℝ) (rayleighAvgSNR P Ω_s σ)⁻¹ := by
    linarith
  rw [simoSensMI_def]
  change (mutualInfoRV S V P_law).toReal / Real.log 2 =
    (N_s : ℝ) * (Real.log (1 + P * Ω_s / σ ^ 2) / Real.log 2) -
      ∫ γ in Set.Ioi (0 : ℝ),
        bpskAWGNMI p γ * gammaPDFReal (N_s : ℝ) (rayleighAvgSNR P Ω_s σ)⁻¹ γ
  rw [hsub, sub_div, mul_div_assoc, ← integral_div]
  congr 1
  simp_rw [← bpskAWGNMI_def]
  rw [integral_gammaMeasure_eq_integral_Ioi (Nat.cast_pos.mpr hN)
    (inv_pos.mpr (rayleighAvgSNR_pos hP hΩ hσ))]
  refine setIntegral_congr_fun measurableSet_Ioi fun γ hγ ↦ ?_
  rw [gammaPDFReal_of_nonneg (Set.mem_Ioi.mp hγ).le, smul_eq_mul, mul_comm]

end SIMOReduction

end Papers.arxiv_2605_31353

end
