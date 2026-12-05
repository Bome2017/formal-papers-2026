module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rianne de Heide, "Statistical reduction
   before the target is known: two boundary results", arXiv:2609.05286,
   https://arxiv.org/abs/2609.05286. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Papers.arxiv_2609_05286.SequentialModels

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Information-Theoretic Lower Bounds for Adaptive Gaussian Streams

Formalization of Corollary 4 (`\label{cor:kl-bound}`, Section 3) of Rianne de Heide,
*"Statistical reduction before the target is known: two boundary results"* (`arXiv:2609.05286`),
under standard Lean axioms: binary KL monotonicity (`binaryKL_mono_of_le`,
`binaryKL_one_sub_le_of_le`, `binaryKL_one_sub_real_pos`), Gaussian Radon–Nikodym step identity
(`gaussianStep_eq_withDensity`), one- and `m`-coordinate stopped likelihood-ratio KL bounds, and
Corollary 4 lower bounds for `oneCoordSampleComplexity` and `postSampleComplexity`.

## Main declarations

* `Papers.«arxiv-2609.05286».binaryKL_mono_of_le`,
  `Papers.«arxiv-2609.05286».binaryKL_one_sub_le_of_le`,
  `Papers.«arxiv-2609.05286».gaussianStep_eq_withDensity`
* `Papers.«arxiv-2609.05286».oneCoordStoppedLLR`,
  `Papers.«arxiv-2609.05286».integral_oneCoordStoppedLLR`,
  `Papers.«arxiv-2609.05286».oneCoord_binaryKL_le`
* `Papers.«arxiv-2609.05286».multiCoordStoppedLLR`,
  `Papers.«arxiv-2609.05286».integral_multiCoordStoppedLLR`,
  `Papers.«arxiv-2609.05286».multiCoord_binaryKL_le`
* `Papers.«arxiv-2609.05286».expectedSampleSize_ge_of_isAlphaCorrect`,
  `Papers.«arxiv-2609.05286».oneCoordSampleComplexity_ge_kl`,
  `Papers.«arxiv-2609.05286».expectedStoppingTime_ge_of_isUniformAlphaCorrect`,
  `Papers.«arxiv-2609.05286».postSampleComplexity_ge_kl`,
  `Papers.«arxiv-2609.05286».fixedSampleOneCoordTest_kl_lower_bound_witness`

## Source correspondence

* Section 3, Corollary 4 (`\label{cor:kl-bound}`, lines 341–432) in
  `statistical_reduction_boundary_results_v4.tex`.
-/

@[expose] public section

open Filter Finset InformationTheory MeasureTheory Preorder ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_05286

attribute [local instance]
  OneCoordSeqTest.mΞ OneCoordSeqTest.hρ
  MultiCoordSeqProc.mΞ MultiCoordSeqProc.hρ MultiCoordSeqProc.hSampling MultiCoordSeqProc.mS

universe u

private lemma oneCoordMeasure_eq (Ξ : Type u) [MeasurableSpace Ξ] (ρ : Measure Ξ) (Δ : ℝ)
    (σ : Bool) :
    oneCoordMeasure Ξ ρ Δ σ = ρ.prod (Measure.infinitePi fun _ : ℕ ↦ gaussianStep Δ σ) := rfl

private lemma testMeasure_eq {Δ : ℝ} (T : OneCoordSeqTest.{u} Δ) (σ : Bool) :
    T.measure σ = oneCoordMeasure T.Ξ T.ρ Δ σ := rfl

private lemma oneCoordPrefixProj_eq (Ξ : Type u) (n : ℕ) (ω : Ξ × (ℕ → ℝ)) :
    oneCoordPrefixProj Ξ n ω = (ω.1, fun k : Fin n ↦ ω.2 k) := rfl

private lemma expectedSampleSize_eq {Δ : ℝ} (T : OneCoordSeqTest.{u} Δ) (σ : Bool) :
    T.expectedSampleSize σ = ∫⁻ ω, ENat.toENNReal (T.stoppingTime ω) ∂(T.measure σ) := rfl

private lemma procMeasure_eq {m : ℕ} {Δ : ℝ} (P : MultiCoordSeqProc.{u} m Δ) (σ : Fin m → Bool) :
    P.measure σ = multiCoordMeasure P.Ξ P.ρ P.samplingRule Δ σ := rfl

private lemma multiCoordMeasure_eq (Ξ : Type u) [MeasurableSpace Ξ] {m : ℕ} (ρ : Measure Ξ)
    (samplingRule : (n : ℕ) → Kernel (Π i : Iic n, MultiCoordStep Ξ m i) (Fin m))
    [∀ n, IsMarkovKernel (samplingRule n)] (Δ : ℝ) (σ : Fin m → Bool) :
    multiCoordMeasure Ξ ρ samplingRule Δ σ =
      Kernel.trajMeasure ρ (multiCoordStepKernel Ξ m samplingRule Δ σ) := rfl

private lemma multiCoordStepKernel_eq (Ξ : Type u) [MeasurableSpace Ξ] (m : ℕ)
    (samplingRule : (n : ℕ) → Kernel (Π i : Iic n, MultiCoordStep Ξ m i) (Fin m))
    (Δ : ℝ) (σ : Fin m → Bool) (n : ℕ) :
    multiCoordStepKernel Ξ m samplingRule Δ σ n = Kernel.map (samplingRule n ⊗ₖ
      (multiCoordObsKernel Δ σ).prodMkLeft (Π i : Iic n, MultiCoordStep Ξ m i)) ULift.up := rfl

private lemma expectedCoordSamples_eq {m : ℕ} {Δ : ℝ} (P : MultiCoordSeqProc.{u} m Δ)
    (j : Fin m) (σ : Fin m → Bool) : P.expectedCoordSamples j σ =
      ∫⁻ ω, ENat.toENNReal (coordSampleCount j P.stoppingTime ω) ∂(P.measure σ) := rfl

private lemma symAvgSampleSize_eq {m : ℕ} {Δ : ℝ} (P : MultiCoordSeqProc.{u} m Δ) :
    P.symAvgSampleSize = (∑ σ : Fin m → Bool, P.expectedStoppingTime σ) / (2 ^ m : ℝ≥0∞) := rfl

/-! ### Binary Kullback–Leibler monotonicity -/

private lemma bernoulliMeasure_bind_kernel_apply_true
    (K : Kernel Bool Bool) (a b : unitInterval)
    (hKa : K true {true} = (unitInterval.toNNReal a : ℝ≥0∞))
    (hKb : K false {true} = (unitInterval.toNNReal b : ℝ≥0∞)) (x : unitInterval) :
    (K ∘ₘ bernoulliMeasure true false x) {true} =
      ENNReal.ofReal ((x : ℝ) * a + (1 - (x : ℝ)) * b) := by
  rw [Measure.bind_apply (measurableSet_singleton true) K.aemeasurable, bernoulliMeasure_def,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, hKa, hKb]
  have hx0 : 0 ≤ (x : ℝ) := unitInterval.nonneg x
  have hx1 : 0 ≤ 1 - (x : ℝ) := sub_nonneg.mpr (unitInterval.le_one x)
  simp only [ENNReal.smul_def, smul_eq_mul, ← ENNReal.ofReal_coe_nnreal,
    unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  rw [← ENNReal.ofReal_mul hx0, ← ENNReal.ofReal_mul hx1, ← ENNReal.ofReal_add
    (mul_nonneg hx0 (unitInterval.nonneg a)) (mul_nonneg hx1 (unitInterval.nonneg b))]

private lemma bernoulliMeasure_eq_of_apply_true_eq {μ ν : Measure Bool}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (htrue : μ {true} = ν {true}) :
    μ = ν := by
  refine Measure.ext_iff_singleton.mpr ?_; rintro (_ | _)
  · rw [show ({false} : Set Bool) = ({true} : Set Bool)ᶜ by ext b; cases b <;> simp,
      prob_compl_eq_one_sub (measurableSet_singleton true),
      prob_compl_eq_one_sub (measurableSet_singleton true), htrue]
  · exact htrue

/-- Monotonicity of binary KL divergence under `q₁ ≤ q₂ ≤ p₂ ≤ p₁` and `q₁ < p₁`. -/
theorem binaryKL_mono_of_le (p₁ q₁ p₂ q₂ : unitInterval)
    (hq₁₂ : (q₁ : ℝ) ≤ q₂) (hq₂p₂ : (q₂ : ℝ) ≤ p₂)
    (hp₂₁ : (p₂ : ℝ) ≤ p₁) (hq₁p₁ : (q₁ : ℝ) < p₁) :
    binaryKL p₂ q₂ ≤ binaryKL p₁ q₁ := by
  let d : ℝ := (p₁ : ℝ) - q₁
  have hd_pos : 0 < d := sub_pos.mpr hq₁p₁
  let b : ℝ := ((q₂ : ℝ) * ((p₁ : ℝ) - p₂) + (p₂ : ℝ) * ((q₂ : ℝ) - q₁)) / d
  let a : ℝ := b + ((p₂ : ℝ) - q₂) / d
  have hb_nn : 0 ≤ b := div_nonneg (add_nonneg (mul_nonneg (unitInterval.nonneg q₂)
    (sub_nonneg.mpr hp₂₁)) (mul_nonneg (unitInterval.nonneg p₂) (sub_nonneg.mpr hq₁₂))) hd_pos.le
  have ha_ge_b : b ≤ a := by dsimp [a]; linarith [div_nonneg (sub_nonneg.mpr hq₂p₂) hd_pos.le]
  have ha_le : a ≤ 1 := sub_nonneg.mp <| by
    rw [show 1 - a = ((1 - (q₂ : ℝ)) * ((p₁ : ℝ) - p₂) +
      (1 - (p₂ : ℝ)) * ((q₂ : ℝ) - q₁)) / d by dsimp [a, b, d]; field_simp; ring]
    exact div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr (unitInterval.le_one q₂))
      (sub_nonneg.mpr hp₂₁)) (mul_nonneg (sub_nonneg.mpr (unitInterval.le_one p₂))
      (sub_nonneg.mpr hq₁₂))) hd_pos.le
  let aI : unitInterval := ⟨a, ⟨hb_nn.trans ha_ge_b, ha_le⟩⟩
  let bI : unitInterval := ⟨b, ⟨hb_nn, ha_ge_b.trans ha_le⟩⟩
  let K : Kernel Bool Bool :=
    { toFun := fun u ↦ bernoulliMeasure true false (if u then aI else bI)
      measurable' := Measurable.of_discrete }
  have hK : IsMarkovKernel K := ⟨fun u ↦ by dsimp [K]; split_ifs <;> infer_instance⟩
  have hmap : ∀ x y : unitInterval, (x : ℝ) * a + (1 - (x : ℝ)) * b = y →
      K ∘ₘ bernoulliMeasure true false x = bernoulliMeasure true false y := fun x y hxy ↦
    bernoulliMeasure_eq_of_apply_true_eq <| by
      rw [bernoulliMeasure_bind_kernel_apply_true K aI bI (by simp [K]) (by simp [K]) x,
        bernoulliMeasure_apply_of_mem_of_notMem y (measurableSet_singleton true) rfl (by simp),
        ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, hxy]
  rw [binaryKL_def, binaryKL_def, ← hmap p₁ p₂ (by dsimp [a, b, d]; field_simp; ring),
    ← hmap q₁ q₂ (by dsimp [a, b, d]; field_simp; ring)]
  exact klDiv_comp_right_le (bernoulliMeasure true false p₁) (bernoulliMeasure true false q₁) K

/-- Specialization of binary KL monotonicity for `α ∈ (0, 1/2)`. -/
theorem binaryKL_one_sub_le_of_le {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (p q : unitInterval) (hp : 1 - α ≤ (p : ℝ)) (hq : (q : ℝ) ≤ α) :
    binaryKL ⟨1 - α, ⟨by linarith [hα.2], by linarith [hα.1]⟩⟩
        ⟨α, ⟨hα.1.le, by linarith [hα.2]⟩⟩ ≤ binaryKL p q :=
  binaryKL_mono_of_le p q ⟨1 - α, ⟨by linarith [hα.2], by linarith [hα.1]⟩⟩
    ⟨α, ⟨hα.1.le, by linarith [hα.2]⟩⟩ hq (by dsimp; linarith [hα.2]) hp (by linarith [hα.1, hα.2])

/-- Closed-form evaluation of `binaryKL (1 - α) α` for `α ∈ (0, 1/2)`. -/
private lemma binaryKL_one_sub_eq_ofReal {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    binaryKL ⟨1 - α, ⟨by linarith [hα.2], by linarith [hα.1]⟩⟩
        ⟨α, ⟨hα.1.le, by linarith [hα.2]⟩⟩ =
      ENNReal.ofReal ((1 - α) * Real.log ((1 - α) / α) + α * Real.log (α / (1 - α))) := by
  rw [binaryKL_of_pos_of_lt_one _ hα.1 (by linarith [hα.2])]; simp [sub_sub_cancel]

/-- Positivity of `(1 - α) log((1 - α)/α) + α log(α/(1 - α))` for `α ∈ (0, 1/2)`. -/
theorem binaryKL_one_sub_real_pos {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < (1 - α) * Real.log ((1 - α) / α) + α * Real.log (α / (1 - α)) := by
  let p : unitInterval := ⟨1 - α, ⟨by linarith [hα.2], by linarith [hα.1]⟩⟩
  let q : unitInterval := ⟨α, ⟨hα.1.le, by linarith [hα.2]⟩⟩
  have hpinsker := ofReal_two_mul_sq_sub_le_binaryKL p q
  rw [binaryKL_one_sub_eq_ofReal hα] at hpinsker
  have hpos : 0 < 2 * ((p : ℝ) - (q : ℝ)) ^ 2 := by
    rw [show (p : ℝ) - (q : ℝ) = 1 - 2 * α by dsimp [p, q]; ring]
    have hne : 1 - 2 * α ≠ 0 := by linarith [hα.2]
    positivity
  exact ENNReal.ofReal_pos.mp (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hpos) hpinsker)

/-! ### Gaussian Radon–Nikodym step identity -/

/-- Radon–Nikodym density identity for unit-variance Gaussian steps:
`gaussianStep Δ s = (gaussianStep Δ (!s)).withDensity (fun y ↦ ofReal (exp (2 s Δ y)))`. -/
theorem gaussianStep_eq_withDensity (Δ : ℝ) (s : Bool) :
    gaussianStep Δ s =
      (gaussianStep Δ (!s)).withDensity
        (fun y ↦ ENNReal.ofReal (Real.exp (2 * signReal s * Δ * y))) := by
  have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [gaussianStep_def, gaussianStep_def, gaussianReal_of_var_ne_zero (signReal s * Δ) hv,
    gaussianReal_of_var_ne_zero (signReal (!s) * Δ) hv,
    ← withDensity_mul volume (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1; ext y
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1; rw [gaussianPDFReal, gaussianPDFReal, mul_assoc _ (Real.exp _) (Real.exp _),
    ← Real.exp_add, signReal_not]
  congr 2; simp only [NNReal.coe_one, mul_one]; ring

private lemma lintegral_enorm_gaussianStep_ne_top (Δ : ℝ) (s : Bool) :
    (∫⁻ y : ℝ, ‖2 * signReal s * Δ * y‖ₑ ∂(gaussianStep Δ s)) ≠ ⊤ := by
  have hint : Integrable (fun y : ℝ ↦ 2 * signReal s * Δ * y) (gaussianStep Δ s) := by
    rw [gaussianStep_def]; exact ((memLp_id_gaussianReal 2).integrable one_le_two).const_mul _
  exact hint.2.ne

/-! ### General stopped-filtration Radon–Nikodym and KL upper bound -/

private lemma measurable_stopped_sum {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℕ mΩ) (τ : Ω → WithTop ℕ) (hτ : IsStoppingTime ℱ τ)
    (Z : ℕ → Ω → ℝ) (hZ_meas : ∀ N, Measurable[ℱ N] (fun ω ↦ ∑ t ∈ Finset.range N, Z t ω)) :
    Measurable[hτ.measurableSpace]
      (fun ω ↦ if h : τ ω = ⊤ then 0 else ∑ t ∈ Finset.range (WithTop.untop (τ ω) h), Z t ω) := by
  classical
  let L : Ω → ℕ → ℝ := fun ω N ↦ ∑ t ∈ Finset.range N, Z t ω
  let L_stop : Ω → ℝ := fun ω ↦ if h : τ ω = ⊤ then 0 else L ω (WithTop.untop (τ ω) h)
  let term : ℕ → Ω → ℝ := fun N ω ↦ if τ ω = (N : WithTop ℕ) then L ω N else 0
  have hterm_meas : ∀ N : ℕ, Measurable[hτ.measurableSpace] (term N) := fun N s hs ↦ by
    rw [show term N ⁻¹' s = ((fun ω ↦ L ω N) ⁻¹' s ∩ {ω | τ ω = (N : WithTop ℕ)}) ∪
        (if (0 : ℝ) ∈ s then {ω | τ ω = (N : WithTop ℕ)}ᶜ else ∅) by
      ext ω; simp only [term, Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      by_cases hω : τ ω = (N : WithTop ℕ) <;> by_cases h0 : (0 : ℝ) ∈ s <;> simp [hω, h0]]
    refine MeasurableSet.union ((IsStoppingTime.measurableSet_inter_eq_iff hτ _ N).mpr
      (((hZ_meas N) hs).inter (hτ.measurableSet_eq N))) ?_
    split_ifs
    · exact (hτ.measurableSet_eq' N).compl
    · exact @MeasurableSet.empty _ hτ.measurableSpace
  let sumMeas (m₀ : MeasurableSpace Ω) (s : Finset ℕ) (f : ℕ → Ω → ℝ) (hf : ∀ n ∈ s,
      Measurable[m₀] (f n)) : Measurable[m₀] (fun ω ↦ ∑ n ∈ s, f n ω) :=
    Finset.measurable_fun_sum s hf
  let tendstoMeas (m₀ : MeasurableSpace Ω) (f : ℕ → Ω → ℝ) (g : Ω → ℝ) (hf : ∀ i,
      Measurable[m₀] (f i)) (hlim : ∀ ω, Tendsto (fun i ↦ f i ω) atTop (𝓝 (g ω))) :
      Measurable[m₀] g := measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr hlim)
  refine tendstoMeas hτ.measurableSpace (fun K ω ↦ ∑ N ∈ Finset.range K, term N ω) L_stop
    (fun K ↦ sumMeas hτ.measurableSpace (Finset.range K) term fun N _ ↦ hterm_meas N) fun ω ↦ ?_
  cases hω : τ ω with
  | top =>
    rw [show (fun K : ℕ ↦ ∑ N ∈ Finset.range K, term N ω) = fun _ ↦ 0 from
      funext fun K ↦ Finset.sum_eq_zero fun N _ ↦ by simp [term, hω],
      show L_stop ω = 0 by simp [L_stop, hω]]; exact tendsto_const_nhds
  | coe M =>
    have hne : τ ω ≠ ⊤ := by rw [hω]; exact WithTop.coe_ne_top
    rw [show L_stop ω = L ω M by dsimp [L_stop]; rw [dite_eq_right hne,
      show WithTop.untop (τ ω) hne = M by rw [← WithTop.coe_eq_coe, WithTop.coe_untop, hω]]]
    refine tendsto_atTop_of_eventually_const (i₀ := M + 1) fun K hK ↦ ?_
    rw [Finset.sum_eq_single M]
    · simp [term, hω]
    · intro N _ hNM; simp [term, hω, hNM.symm]
    · intro hM; exact absurd (Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self M) hK)) hM

private lemma klDiv_trim_helper {Ω : Type*} (m₀ : MeasurableSpace Ω)
    (μ₀ ν₀ : Measure Ω) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀]
    (τ : Ω → WithTop ℕ) (hμ₀_top : μ₀ {ω | τ ω = ⊤} = 0)
    (L_stop : Ω → ℝ) (hL_int : Integrable L_stop μ₀) (c : ℝ) (hL_val : ∫ ω, L_stop ω ∂μ₀ = c)
    (ρ : Ω → ℝ≥0∞) (hρ_m₀ : Measurable ρ)
    (hρ_eq : ∀ ω, τ ω ≠ ⊤ → ρ ω = ENNReal.ofReal (Real.exp (L_stop ω)))
    (htrim : μ₀ = ν₀.withDensity ρ) (B : Set Ω) (hB : MeasurableSet B) :
    binaryKL ⟨μ₀.real B, ⟨measureReal_nonneg, measureReal_le_one⟩⟩
        ⟨ν₀.real B, ⟨measureReal_nonneg, measureReal_le_one⟩⟩ ≤ ENNReal.ofReal c := by
  have hμ₀_ac : μ₀ ≪ ν₀ := by rw [htrim]; exact withDensity_absolutelyContinuous ν₀ ρ
  have hrn : μ₀.rnDeriv ν₀ =ᵐ[μ₀] ρ :=
    hμ₀_ac.ae_le (by rw [htrim]; exact Measure.rnDeriv_withDensity ν₀ hρ_m₀)
  have hae : ∀ᵐ ω ∂μ₀, τ ω ≠ ⊤ := by rw [ae_iff]; simpa only [not_not] using hμ₀_top
  have hllr_ae : llr μ₀ ν₀ =ᵐ[μ₀] L_stop := by
    filter_upwards [hrn, hae] with ω hω_rn hω_ne
    simp only [llr_def, hω_rn, hρ_eq ω hω_ne, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      Real.log_exp]
  refine (binaryKL_measureReal_le_klDiv μ₀ ν₀ hB).trans ?_
  rw [klDiv_of_ac_of_integrable hμ₀_ac (hL_int.congr hllr_ae.symm),
    integral_congr_ae hllr_ae, hL_val, probReal_univ, probReal_univ, add_sub_cancel_right]

private lemma integrable_tsum_of_lintegral_enorm_ne_top {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (g : ℕ → Ω → ℝ) (hg_meas : ∀ t, Measurable (g t))
    (hae_fin : ∀ᵐ ω ∂μ, ∃ M : ℕ, ∀ t, M ≤ t → g t ω = 0)
    (hsum_ne_top : ∑' t : ℕ, ∫⁻ ω, ‖g t ω‖ₑ ∂μ ≠ ⊤) :
    Integrable (fun ω ↦ ∑' t : ℕ, g t ω) μ := by
  have hlint_lt : ∫⁻ ω, ∑' t : ℕ, ‖g t ω‖ₑ ∂μ < ⊤ := by
    rw [lintegral_tsum fun t ↦ (hg_meas t).eNorm.aemeasurable]
    exact lt_top_iff_ne_top.mpr hsum_ne_top
  have hae_sum : ∀ᵐ ω ∂μ, Summable fun t : ℕ ↦ g t ω :=
    hae_fin.mono fun ω ⟨M, hM⟩ ↦
      summable_of_ne_finset_zero (s := Finset.range M) fun t ht ↦
        hM t (not_lt.mp (Finset.mem_range.not.mp ht))
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (fun N ↦ (Finset.measurable_fun_sum (Finset.range N) fun t _ ↦ hg_meas t).aestronglyMeasurable)
    (hae_sum.mono fun ω hω ↦ hω.hasSum.tendsto_sum_nat), ?_⟩
  rw [HasFiniteIntegral]; refine lt_of_le_of_lt (lintegral_mono_ae ?_) hlint_lt
  filter_upwards [hae_fin] with ω ⟨M, hM⟩
  rw [tsum_eq_sum (s := Finset.range M) fun t ht ↦ hM t (not_lt.mp (Finset.mem_range.not.mp ht))]
  exact (eNorm_sum_le (Finset.range M) fun t ↦ g t ω).trans (sum_le_tsum (Finset.range M))

private lemma stopped_trim_integrable_and_klDiv_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℕ mΩ) (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (τ : Ω → WithTop ℕ) (hτ : IsStoppingTime ℱ τ) (hτ_ae : μ {ω | τ ω = ⊤} = 0)
    (Z : ℕ → Ω → ℝ) (hZ_meas : ∀ N, Measurable[ℱ N] (fun ω ↦ ∑ t ∈ Finset.range N, Z t ω))
    (hZ_ae_meas : ∀ t, Measurable (Z t))
    (hRN : ∀ N : ℕ, ∀ A : Set Ω, MeasurableSet[ℱ N] A →
      μ A = ∫⁻ ω in A, ENNReal.ofReal (Real.exp (∑ t ∈ Finset.range N, Z t ω)) ∂ν)
    (hZ_sum_enorm :
      ∑' t : ℕ, ∫⁻ ω, ‖if (t : WithTop ℕ) < τ ω then Z t ω else 0‖ₑ ∂μ ≠ ⊤)
    (c : ℝ) (hZ_int : ∑' t : ℕ, ∫ ω, (if (t : WithTop ℕ) < τ ω then Z t ω else 0) ∂μ = c) :
    let L_stop : Ω → ℝ := fun ω ↦
      if h : τ ω = ⊤ then 0 else ∑ t ∈ Finset.range (WithTop.untop (τ ω) h), Z t ω
    Integrable L_stop μ ∧ ∫ ω, L_stop ω ∂μ = c ∧
      ∀ B : Set Ω, MeasurableSet[hτ.measurableSpace] B →
        binaryKL ⟨μ.real B, ⟨measureReal_nonneg, measureReal_le_one⟩⟩
          ⟨ν.real B, ⟨measureReal_nonneg, measureReal_le_one⟩⟩ ≤ ENNReal.ofReal c := by
  intro L_stop
  let g : ℕ → Ω → ℝ := fun t ω ↦ if (t : WithTop ℕ) < τ ω then Z t ω else 0
  have hg_meas : ∀ t : ℕ, Measurable (g t) := fun t ↦
    Measurable.ite (ℱ.le t _ (hτ.measurableSet_gt t)) (hZ_ae_meas t) measurable_const
  have hae : ∀ᵐ ω ∂μ, τ ω ≠ ⊤ := by rw [ae_iff]; simpa only [not_not] using hτ_ae
  have hω_fin : ∀ ω, τ ω ≠ ⊤ →
      (∑' t : ℕ, g t ω) = L_stop ω ∧ ∃ M : ℕ, ∀ t, M ≤ t → g t ω = 0 := by
    intro ω hω
    obtain ⟨M, hM⟩ : ∃ M : ℕ, τ ω = (M : WithTop ℕ) := Option.ne_none_iff_exists'.mp hω
    have huntop : WithTop.untop (τ ω) hω = M := by
      rw [← WithTop.coe_eq_coe, WithTop.coe_untop, hM]; simp
    refine ⟨?_, M, fun t ht ↦ by
      have hnlt : ¬ ((t : WithTop ℕ) < τ ω) := by rw [hM]; simpa using not_lt.mpr ht
      simp [g, hnlt]⟩
    dsimp [L_stop]; rw [dite_eq_right hω, huntop, tsum_eq_sum (s := Finset.range M) fun t ht ↦ by
      have hnlt : ¬ ((t : WithTop ℕ) < τ ω) := by rw [hM]; simpa using Finset.mem_range.not.mp ht
      simp [g, hnlt]]
    exact Finset.sum_congr rfl fun t ht ↦ by
      have hlt : (t : WithTop ℕ) < τ ω := by rw [hM]; simpa using Finset.mem_range.mp ht
      simp [g, hlt]
  have hL_ae_tsum : L_stop =ᵐ[μ] fun ω ↦ ∑' t : ℕ, g t ω := hae.mono fun ω hω ↦ (hω_fin ω hω).1.symm
  have hL_int : Integrable L_stop μ := (integrable_tsum_of_lintegral_enorm_ne_top μ g hg_meas
    (hae.mono fun ω hω ↦ (hω_fin ω hω).2) hZ_sum_enorm).congr hL_ae_tsum.symm
  have hL_int_val : ∫ ω, L_stop ω ∂μ = c := by
    rw [integral_congr_ae hL_ae_tsum,
      integral_tsum (fun t ↦ (hg_meas t).aestronglyMeasurable) hZ_sum_enorm, hZ_int]
  refine ⟨hL_int, hL_int_val, fun B hB ↦ ?_⟩
  let ρ : Ω → ℝ≥0∞ := fun ω ↦ if τ ω = ⊤ then 0 else ENNReal.ofReal (Real.exp (L_stop ω))
  have htop_stop : MeasurableSet[hτ.measurableSpace] {ω : Ω | τ ω = ⊤} := by
    rw [show {ω : Ω | τ ω = ⊤} = (⋃ N : ℕ, {ω | τ ω = (N : WithTop ℕ)})ᶜ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      cases τ ω <;> simp]
    exact (MeasurableSet.iUnion fun N ↦ hτ.measurableSet_eq' N).compl
  have hL_meas : Measurable[hτ.measurableSpace] L_stop := measurable_stopped_sum ℱ τ hτ Z hZ_meas
  have hρ_meas : Measurable[hτ.measurableSpace] ρ :=
    Measurable.ite htop_stop measurable_const (hL_meas.exp).ennreal_ofReal
  have htrim : μ.trim hτ.measurableSpace_le = (ν.trim hτ.measurableSpace_le).withDensity ρ := by
    refine @Measure.ext Ω hτ.measurableSpace _ _ fun A hA ↦ ?_
    rw [@withDensity_apply Ω hτ.measurableSpace _ ρ A hA,
      setLIntegral_trim hτ.measurableSpace_le hρ_meas hA,
      trim_measurableSet_eq hτ.measurableSpace_le hA]
    have hN_mΩ : ∀ N : ℕ, MeasurableSet (A ∩ {ω : Ω | τ ω = (N : WithTop ℕ)}) := fun N ↦
      hτ.measurableSpace_le _ (hA.inter (hτ.measurableSet_eq' N))
    have hpart : A = (A ∩ {ω : Ω | τ ω = ⊤}) ∪ (⋃ N : ℕ, A ∩ {ω : Ω | τ ω = (N : WithTop ℕ)}) := by
      ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
      cases hω : τ ω with
      | top => simp
      | coe M => exact ⟨fun hωA ↦ Or.inr ⟨M, hωA, rfl⟩, by rintro (⟨h, _⟩ | ⟨_, h, _⟩) <;> exact h⟩
    have hdisj_union : Disjoint (A ∩ {ω : Ω | τ ω = ⊤})
        (⋃ N : ℕ, A ∩ {ω : Ω | τ ω = (N : WithTop ℕ)}) := Set.disjoint_left.mpr fun _ h1 h2 ↦
      let ⟨_, _, hN⟩ := Set.mem_iUnion.mp h2; WithTop.top_ne_coe (h1.2.symm.trans hN)
    have hdisj_N : Pairwise fun M N : ℕ ↦
        Disjoint (A ∩ {ω : Ω | τ ω = (M : WithTop ℕ)}) (A ∩ {ω : Ω | τ ω = (N : WithTop ℕ)}) :=
      fun _ _ hMN ↦ Set.disjoint_left.mpr fun _ hM hN ↦
        hMN (WithTop.coe_injective (hM.2.symm.trans hN.2))
    have hν_top : ∫⁻ ω in A ∩ {ω : Ω | τ ω = ⊤}, ρ ω ∂ν = 0 := by
      rw [setLIntegral_congr_fun (g := fun _ ↦ 0)
        ((hτ.measurableSpace_le A hA).inter (hτ.measurableSpace_le _ htop_stop)) fun ω hω ↦ by
        have htop : τ ω = ⊤ := hω.2; simp [ρ, htop]]; simp
    have hN_eq : ∀ N : ℕ, μ (A ∩ {ω : Ω | τ ω = (N : WithTop ℕ)}) =
        ∫⁻ ω in A ∩ {ω : Ω | τ ω = (N : WithTop ℕ)}, ρ ω ∂ν := fun N ↦ by
      have hAN_FN : MeasurableSet[ℱ N] (A ∩ {ω : Ω | τ ω = (N : WithTop ℕ)}) := by
        simpa using (IsStoppingTime.measurableSet_inter_eq_iff hτ A N).mp
          (by simpa using hA.inter (hτ.measurableSet_eq' N))
      rw [hRN N _ hAN_FN]
      refine setLIntegral_congr_fun (hN_mΩ N) fun ω (hω : ω ∈ A ∩ {ω | τ ω = (N : WithTop ℕ)}) ↦ ?_
      have hωN : τ ω = (N : WithTop ℕ) := hω.2
      have hne : τ ω ≠ ⊤ := by rw [hωN]; exact WithTop.coe_ne_top
      have huntop : WithTop.untop (τ ω) hne = N := by
        rw [← WithTop.coe_eq_coe, WithTop.coe_untop, hωN]; simp
      simp only [ρ, L_stop, ite_eq_right hne, dite_eq_right hne, huntop]
    conv_lhs => rw [hpart]
    rw [measure_union hdisj_union (MeasurableSet.iUnion hN_mΩ), measure_iUnion hdisj_N hN_mΩ,
      measure_mono_null Set.inter_subset_right hτ_ae, zero_add]
    conv_rhs => rw [hpart]
    rw [lintegral_union (MeasurableSet.iUnion hN_mΩ) hdisj_union,
      lintegral_iUnion hN_mΩ hdisj_N, hν_top, zero_add]; exact tsum_congr hN_eq
  have hμ₀ : @IsProbabilityMeasure Ω hτ.measurableSpace (μ.trim hτ.measurableSpace_le) := ⟨by
    rw [trim_measurableSet_eq hτ.measurableSpace_le (@MeasurableSet.univ _ hτ.measurableSpace),
      measure_univ]⟩
  have hν₀ : @IsProbabilityMeasure Ω hτ.measurableSpace (ν.trim hτ.measurableSpace_le) := ⟨by
    rw [trim_measurableSet_eq hτ.measurableSpace_le (@MeasurableSet.univ _ hτ.measurableSpace),
      measure_univ]⟩
  simpa only [measureReal_def, trim_measurableSet_eq hτ.measurableSpace_le hB] using
    @klDiv_trim_helper Ω hτ.measurableSpace
      (μ.trim hτ.measurableSpace_le) (ν.trim hτ.measurableSpace_le) hμ₀ hν₀
      τ (by rw [trim_measurableSet_eq hτ.measurableSpace_le htop_stop]; exact hτ_ae)
      L_stop (hL_int.trim hτ.measurableSpace_le hL_meas.stronglyMeasurable) c
      ((integral_trim hτ.measurableSpace_le hL_meas.stronglyMeasurable).symm.trans hL_int_val)
      ρ hρ_meas (fun ω hω ↦ by simp [ρ, hω]) htrim B hB

/-! ### One-coordinate stopped likelihood-ratio and KL bound -/

/-- Partial log-likelihood ratio `L_1(ω, N) = ∑_{t < N} 2 s Δ z_t` for the one-coordinate
sequential model. -/
def oneCoordPartialLLR (Ξ : Type u) (Δ : ℝ) (s : Bool) (ω : Ξ × (ℕ → ℝ)) (N : ℕ) : ℝ :=
  ∑ t ∈ Finset.range N, 2 * signReal s * Δ * ω.2 t

/-- Stopped log-likelihood ratio `L_1(ω, ν(ω))` (equal to `0` on `{ν = ⊤}`) for a
one-coordinate sequential test `T`. -/
noncomputable def oneCoordStoppedLLR {Δ : ℝ} (T : OneCoordSeqTest.{u} Δ) (s : Bool)
    (ω : T.Ξ × (ℕ → ℝ)) : ℝ :=
  if h : T.stoppingTime ω = ⊤ then 0
  else oneCoordPartialLLR T.Ξ Δ s ω (WithTop.untop (T.stoppingTime ω) h)

private lemma measurable_oneCoordPartialLLR (Ξ : Type u) [MeasurableSpace Ξ]
    (Δ : ℝ) (s : Bool) (N : ℕ) :
    Measurable[oneCoordFiltration Ξ N] (fun ω ↦ oneCoordPartialLLR Ξ Δ s ω N) := by
  let g : Ξ × (Fin N → ℝ) → ℝ := fun p ↦ ∑ t : Fin N, 2 * signReal s * Δ * p.2 t
  have hcomp : (fun ω : Ξ × (ℕ → ℝ) ↦ oneCoordPartialLLR Ξ Δ s ω N) =
      g ∘ oneCoordPrefixProj Ξ N := by
    ext ω; dsimp [g, oneCoordPartialLLR]
    exact (Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ 2 * signReal s * Δ * ω.2 t) N).symm
  rw [oneCoordFiltration_apply, hcomp]
  exact (Finset.measurable_fun_sum Finset.univ fun t _ ↦
    measurable_const.mul ((measurable_pi_apply t).comp measurable_snd)).comp
    (comap_measurable (oneCoordPrefixProj Ξ N))

private noncomputable def oneCoordPrefixMeasure (Ξ : Type u) [MeasurableSpace Ξ]
    (ρ : Measure Ξ) (Δ : ℝ) (s : Bool) (N : ℕ) : Measure (Ξ × (Fin N → ℝ)) :=
  ρ.prod (Measure.pi fun _ : Fin N ↦ gaussianStep Δ s)

private lemma map_oneCoordPrefixProj_eq (Ξ : Type u) [MeasurableSpace Ξ]
    (ρ : Measure Ξ) (Δ : ℝ) (s : Bool) (N : ℕ) :
    (oneCoordMeasure Ξ ρ Δ s).map (oneCoordPrefixProj Ξ N) =
      oneCoordPrefixMeasure Ξ ρ Δ s N := by
  have hproj : oneCoordPrefixProj Ξ N = Prod.map id (fun (z : ℕ → ℝ) (k : Fin N) ↦ z k) := rfl
  rw [oneCoordMeasure_eq, oneCoordPrefixMeasure, hproj, ← Measure.map_prod_map, Measure.map_id]
  · congr 1; refine (Measure.pi_eq fun t ht ↦ ?_).symm
    rw [Measure.map_apply (by fun_prop) (.univ_pi ht)]
    have hpre : (fun (z : ℕ → ℝ) (k : Fin N) ↦ z k) ⁻¹' (Set.univ.pi t) =
        Set.pi (Finset.range N) (fun u ↦ if hu : u < N then t ⟨u, hu⟩ else Set.univ) := by
      ext z; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
        Finset.mem_coe, Finset.mem_range]
      exact ⟨fun hz u hu ↦ by simp [hu, hz ⟨u, hu⟩], fun hz k ↦ by simpa [k.isLt] using hz k.1 k.2⟩
    rw [hpre, Measure.infinitePi_pi _ fun u hu ↦ by simp [Finset.mem_range.mp hu, ht],
      ← Fin.prod_univ_eq_prod_range
        (fun u ↦ gaussianStep Δ s (if hu : u < N then t ⟨u, hu⟩ else Set.univ)) N]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [i.isLt]
  · fun_prop
  · fun_prop

private lemma lintegral_fin_nat_prod_eq_prod' {n : ℕ} {E : Fin n → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : Fin n) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    {f : (i : Fin n) → E i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : Fin n) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
    have hprod_meas : Measurable (fun y : (i : Fin n) → E (Fin.succ i) ↦
        ∏ i : Fin n, f (Fin.succ i) (y i)) :=
      Finset.measurable_fun_prod Finset.univ fun i _ ↦
        (hf (Fin.succ i)).comp (measurable_pi_apply i)
    have hmeas : Measurable (fun x : E 0 × ((i : Fin n) → E (Fin.succ i)) ↦
        f 0 x.1 * ∏ i : Fin n, f (Fin.succ i) (x.2 i)) :=
      (hf 0).comp measurable_fst |>.mul (hprod_meas.comp measurable_snd)
    calc ∫⁻ x : (i : Fin (n + 1)) → E i, ∏ i, f i (x i) ∂(Measure.pi μ)
        = ∫⁻ x : E 0 × ((i : Fin n) → E (Fin.succ i)),
            f 0 x.1 * ∏ i : Fin n, f (Fin.succ i) (x.2 i)
            ∂((μ 0).prod (Measure.pi fun i ↦ μ i.succ)) := by
          rw [← hmp.map_eq, lintegral_map (f := fun x : (i : Fin (n + 1)) → E i ↦ ∏ i, f i (x i))
            (Finset.measurable_fun_prod Finset.univ fun i _ ↦ (hf i).comp (measurable_pi_apply i))
            (MeasurableEquiv.piFinSuccAbove E 0).symm.measurable]
          refine lintegral_congr fun ⟨x₀, x'⟩ ↦ ?_; rw [Fin.prod_univ_succ]; rfl
      _ = (∫⁻ x, f 0 x ∂μ 0) * ∫⁻ x' : (i : Fin n) → E (Fin.succ i),
            ∏ i : Fin n, f (Fin.succ i) (x' i) ∂(Measure.pi fun i ↦ μ i.succ) := by
          rw [lintegral_prod _ hmeas.aemeasurable]
          simp_rw [lintegral_const_mul _ hprod_meas, lintegral_mul_const _ (hf 0)]
      _ = ∏ i, ∫⁻ x, f i x ∂(μ i) := by rw [ih (fun i ↦ hf (Fin.succ i)), Fin.prod_univ_succ]

private lemma pi_withDensity_eq {n : ℕ} {E : Fin n → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} (μ ν : (i : Fin n) → Measure (E i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    {f : (i : Fin n) → E i → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    (hν : ∀ i, ν i = (μ i).withDensity (f i)) :
    Measure.pi ν = (Measure.pi μ).withDensity (fun x ↦ ∏ i, f i (x i)) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator (fun x : (i : Fin n) → E i ↦ ∏ i, f i (x i)) =
      fun x ↦ ∏ i, (s i).indicator (f i) (x i) := by
    ext x; by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨i₀, hi₀⟩ := not_forall.mp (by simpa using hx)
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs), hind,
    lintegral_fin_nat_prod_eq_prod' (fun i ↦ (hf i).indicator (hs i))]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [lintegral_indicator (hs i), ← withDensity_apply _ (hs i), ← hν i]

private lemma oneCoordPrefixMeasure_eq_withDensity (Ξ : Type u) [MeasurableSpace Ξ]
    (ρ : Measure Ξ) (Δ : ℝ) (s : Bool) (N : ℕ) :
    oneCoordPrefixMeasure Ξ ρ Δ s N =
      (oneCoordPrefixMeasure Ξ ρ Δ (!s) N).withDensity
        (fun p ↦ ENNReal.ofReal (Real.exp (∑ k : Fin N, 2 * signReal s * Δ * p.2 k))) := by
  let w : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (2 * signReal s * Δ * y))
  have hw_prod : Measurable (fun x : Fin N → ℝ ↦ ∏ k : Fin N, w (x k)) :=
    Finset.measurable_fun_prod Finset.univ fun k _ ↦ (by fun_prop : Measurable w).comp
      (measurable_pi_apply k)
  have hpi : Measure.pi (fun _ : Fin N ↦ gaussianStep Δ s) = (Measure.pi fun _ : Fin N ↦
      gaussianStep Δ (!s)).withDensity (fun x : Fin N → ℝ ↦ ∏ k : Fin N, w (x k)) :=
    pi_withDensity_eq (fun _ : Fin N ↦ gaussianStep Δ (!s))
      (fun _ : Fin N ↦ gaussianStep Δ s) (fun _ ↦ by fun_prop)
      (fun _ ↦ gaussianStep_eq_withDensity Δ s)
  rw [oneCoordPrefixMeasure, oneCoordPrefixMeasure, hpi, prod_withDensity_right hw_prod]
  congr 1; ext ⟨ξ, x⟩
  suffices ∀ (n : ℕ) (y : Fin n → ℝ), (∏ k : Fin n, w (y k)) =
      ENNReal.ofReal (Real.exp (∑ k : Fin n, 2 * signReal s * Δ * y k)) from this N x
  intro n; induction n with
  | zero => intro y; simp
  | succ n ih =>
    intro y; rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le, ih (fun k : Fin n ↦ y k.castSucc)]

private lemma oneCoord_filtration_measure_eq {Δ : ℝ} (T : OneCoordSeqTest.{u} Δ) (s : Bool)
    (N : ℕ) {A : Set (T.Ξ × (ℕ → ℝ))} (hA : MeasurableSet[oneCoordFiltration T.Ξ N] A) :
    T.measure s A =
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (oneCoordPartialLLR T.Ξ Δ s ω N))
        ∂(T.measure (!s)) := by
  rw [oneCoordFiltration_apply] at hA; obtain ⟨B, hB, rfl⟩ := hA
  rw [testMeasure_eq, testMeasure_eq,
    ← Measure.map_apply (measurable_oneCoordPrefixProj T.Ξ N) hB, map_oneCoordPrefixProj_eq,
    oneCoordPrefixMeasure_eq_withDensity, withDensity_apply _ hB, ← map_oneCoordPrefixProj_eq,
    setLIntegral_map hB (by fun_prop) (measurable_oneCoordPrefixProj T.Ξ N)]
  refine setLIntegral_congr_fun (measurable_oneCoordPrefixProj T.Ξ N hB) fun ω _ ↦ ?_
  dsimp only [oneCoordPartialLLR]; rw [oneCoordPrefixProj_eq]
  rw [Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ 2 * signReal s * Δ * ω.2 t) N]

private lemma map_oneCoordPrefix_pair_eq (Ξ : Type u) [MeasurableSpace Ξ]
    (ρ : Measure Ξ) [IsProbabilityMeasure ρ] (Δ : ℝ) (s : Bool) (t : ℕ) :
    (oneCoordMeasure Ξ ρ Δ s).map (fun ω ↦ (oneCoordPrefixProj Ξ t ω, ω.2 t)) =
      (oneCoordPrefixMeasure Ξ ρ Δ s t).prod (gaussianStep Δ s) := by
  let e : (Ξ × (Fin t → ℝ)) × ℝ ≃ᵐ Ξ × (Fin (t + 1) → ℝ) :=
    (MeasurableEquiv.prodAssoc.trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Ξ) MeasurableEquiv.prodComm)).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Ξ)
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ ℝ) (Fin.last t)).symm)
  have hcomp : e ∘ (fun ω : Ξ × (ℕ → ℝ) ↦ (oneCoordPrefixProj Ξ t ω, ω.2 t)) =
      oneCoordPrefixProj Ξ (t + 1) := by
    ext ω k
    · rfl
    · change ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ ℝ) (Fin.last t)).symm
        (ω.2 t, fun j : Fin t ↦ ω.2 j.castSucc)) k = ω.2 k
      exact Fin.lastCases (by simp) (fun j ↦ by simp) k
  have hmp_e : MeasurePreserving e
      ((oneCoordPrefixMeasure Ξ ρ Δ s t).prod (gaussianStep Δ s))
      (oneCoordPrefixMeasure Ξ ρ Δ s (t + 1)) := by
    rw [oneCoordPrefixMeasure, oneCoordPrefixMeasure]
    exact ((MeasurePreserving.id ρ).prod
      (measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ gaussianStep Δ s)
        (Fin.last t)).symm).comp
      (((MeasurePreserving.id ρ).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc ρ (Measure.pi fun _ : Fin t ↦ gaussianStep Δ s)
          (gaussianStep Δ s)))
  refine e.map_measurableEquiv_injective ?_
  rw [Measure.map_map e.measurable (by fun_prop), hcomp, map_oneCoordPrefixProj_eq, hmp_e.map_eq]

private lemma oneCoord_gt_prefix_set {Ξ : Type u} [MeasurableSpace Ξ]
    (τ : Ξ × (ℕ → ℝ) → WithTop ℕ) (hτ : IsStoppingTime (oneCoordFiltration Ξ) τ) (t : ℕ) :
    ∃ B : Set (Ξ × (Fin t → ℝ)),
      MeasurableSet B ∧ oneCoordPrefixProj Ξ t ⁻¹' B = {ω | (t : WithTop ℕ) < τ ω} := by
  have hgt : MeasurableSet[oneCoordFiltration Ξ t] {ω | (t : WithTop ℕ) < τ ω} :=
    hτ.measurableSet_gt t
  rwa [oneCoordFiltration_apply] at hgt

private lemma oneCoord_lintegral_enorm_step {Δ : ℝ} (T : OneCoordSeqTest.{u} Δ) (s : Bool)
    (t : ℕ) :
    ∫⁻ ω, ‖if (t : WithTop ℕ) < T.stoppingTime ω then 2 * signReal s * Δ * ω.2 t else 0‖ₑ
        ∂(T.measure s) =
      T.measure s {ω | (t : WithTop ℕ) < T.stoppingTime ω} *
        ∫⁻ y, ‖2 * signReal s * Δ * y‖ₑ ∂(gaussianStep Δ s) := by
  classical
  obtain ⟨B, hB, hBeq⟩ := oneCoord_gt_prefix_set T.stoppingTime T.isStoppingTime t
  have hmem : ∀ ω, (t : WithTop ℕ) < T.stoppingTime ω ↔ oneCoordPrefixProj T.Ξ t ω ∈ B := fun ω ↦ by
    rw [← Set.mem_preimage, hBeq]; rfl
  have hpre_eq : T.measure s {ω | (t : WithTop ℕ) < T.stoppingTime ω} =
      oneCoordPrefixMeasure T.Ξ T.ρ Δ s t B := by
    rw [← hBeq, testMeasure_eq,
      ← Measure.map_apply (measurable_oneCoordPrefixProj T.Ξ t) hB, map_oneCoordPrefixProj_eq]
  let F : (T.Ξ × (Fin t → ℝ)) × ℝ → ℝ≥0∞ :=
    fun p ↦ if p.1 ∈ B then ‖2 * signReal s * Δ * p.2‖ₑ else 0
  have hF_meas : Measurable F :=
    Measurable.ite (hB.preimage measurable_fst) (by fun_prop) measurable_const
  have hfun : (fun ω : T.Ξ × (ℕ → ℝ) ↦
      ‖if (t : WithTop ℕ) < T.stoppingTime ω then 2 * signReal s * Δ * ω.2 t else 0‖ₑ) =
      fun ω ↦ F (oneCoordPrefixProj T.Ξ t ω, ω.2 t) := by
    ext ω; by_cases h : (t : WithTop ℕ) < T.stoppingTime ω
    · simp [F, h, (hmem ω).mp h]
    · simp [F, h, mt (hmem ω).mpr h]
  rw [hfun, hpre_eq, testMeasure_eq, ← lintegral_map hF_meas (by fun_prop),
    map_oneCoordPrefix_pair_eq, lintegral_prod _ hF_meas.aemeasurable]
  have hinner : ∀ x : T.Ξ × (Fin t → ℝ), (∫⁻ y : ℝ, F (x, y) ∂(gaussianStep Δ s)) =
      B.indicator (fun _ ↦ ∫⁻ y : ℝ, ‖2 * signReal s * Δ * y‖ₑ ∂(gaussianStep Δ s)) x := by
    intro x; by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]; exact lintegral_congr fun y ↦ ite_eq_left hx
    · rw [Set.indicator_of_notMem hx,
        show (fun y : ℝ ↦ F (x, y)) = fun _ ↦ 0 from funext fun _ ↦ ite_eq_right hx, lintegral_zero]
  simp_rw [hinner, lintegral_indicator hB, setLIntegral_const, mul_comm]

private lemma oneCoord_integral_step {Δ : ℝ} (T : OneCoordSeqTest.{u} Δ) (s : Bool) (t : ℕ) :
    ∫ ω, (if (t : WithTop ℕ) < T.stoppingTime ω then 2 * signReal s * Δ * ω.2 t else 0)
        ∂(T.measure s) =
      2 * Δ ^ 2 * (T.measure s).real {ω | (t : WithTop ℕ) < T.stoppingTime ω} := by
  classical
  obtain ⟨B, hB, hBeq⟩ := oneCoord_gt_prefix_set T.stoppingTime T.isStoppingTime t
  have hmem : ∀ ω, (t : WithTop ℕ) < T.stoppingTime ω ↔ oneCoordPrefixProj T.Ξ t ω ∈ B := fun ω ↦ by
    rw [← Set.mem_preimage, hBeq]; rfl
  have hpre_eq : (T.measure s).real {ω | (t : WithTop ℕ) < T.stoppingTime ω} =
      (oneCoordPrefixMeasure T.Ξ T.ρ Δ s t).real B := by
    rw [← hBeq, testMeasure_eq, measureReal_def,
      ← Measure.map_apply (measurable_oneCoordPrefixProj T.Ξ t) hB,
      map_oneCoordPrefixProj_eq, ← measureReal_def]
  let F : (T.Ξ × (Fin t → ℝ)) × ℝ → ℝ :=
    fun p ↦ B.indicator (fun _ ↦ (1 : ℝ)) p.1 * (2 * signReal s * Δ * p.2)
  have hF_meas : Measurable F :=
    (measurable_const.indicator hB).comp measurable_fst |>.mul (measurable_const.mul measurable_snd)
  have hfun : (fun ω : T.Ξ × (ℕ → ℝ) ↦
      if (t : WithTop ℕ) < T.stoppingTime ω then 2 * signReal s * Δ * ω.2 t else 0) =
      fun ω ↦ F (oneCoordPrefixProj T.Ξ t ω, ω.2 t) := by
    ext ω; by_cases h : (t : WithTop ℕ) < T.stoppingTime ω
    · simp [F, h, (hmem ω).mp h]
    · simp [F, h, mt (hmem ω).mpr h]
  have hprob : IsProbabilityMeasure (oneCoordPrefixMeasure T.Ξ T.ρ Δ s t) := by
    dsimp [oneCoordPrefixMeasure]; infer_instance
  rw [hfun, testMeasure_eq, ← integral_map (by fun_prop)
      (by rw [map_oneCoordPrefix_pair_eq]; exact hF_meas.aestronglyMeasurable),
    map_oneCoordPrefix_pair_eq]
  change ∫ p, B.indicator (fun _ ↦ (1 : ℝ)) p.1 * (2 * signReal s * Δ * p.2)
      ∂((oneCoordPrefixMeasure T.Ξ T.ρ Δ s t).prod (gaussianStep Δ s)) =
    2 * Δ ^ 2 * (T.measure s).real {ω | (t : WithTop ℕ) < T.stoppingTime ω}
  rw [integral_prod_mul (f := B.indicator (fun _ ↦ (1 : ℝ))) (g := fun y ↦ 2 * signReal s * Δ * y),
    integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one, ← hpre_eq,
    gaussianStep_def, integral_const_mul, integral_id_gaussianReal]
  calc (T.measure s).real {ω | (t : WithTop ℕ) < T.stoppingTime ω} *
        (2 * signReal s * Δ * (signReal s * Δ))
      = (T.measure s).real {ω | (t : WithTop ℕ) < T.stoppingTime ω} *
          (2 * (signReal s * signReal s) * Δ ^ 2) := by ring
    _ = 2 * Δ ^ 2 * (T.measure s).real {ω | (t : WithTop ℕ) < T.stoppingTime ω} := by
          rw [signReal_mul_self s]; ring

private lemma toENNReal_eq_tsum_lt (τ : WithTop ℕ) :
    ENat.toENNReal τ = ∑' t : ℕ, if (t : WithTop ℕ) < τ then (1 : ℝ≥0∞) else 0 := by
  by_cases htop : τ = ⊤
  · subst htop
    have h1 : (fun t : ℕ ↦ if (t : WithTop ℕ) < (⊤ : WithTop ℕ) then (1 : ℝ≥0∞) else 0) =
        fun _ ↦ 1 := by ext t; simp
    change ENat.toENNReal (⊤ : ENat) = _
    rw [ENat.toENNReal_top, h1, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, τ = (k : WithTop ℕ) := Option.ne_none_iff_exists'.mp htop
    change ENat.toENNReal (k : ENat) = _
    rw [ENat.toENNReal_coe, tsum_eq_sum (s := Finset.range k)]
    · have hsum : (∑ t ∈ Finset.range k,
          if (t : WithTop ℕ) < (k : WithTop ℕ) then (1 : ℝ≥0∞) else 0) =
          ∑ _t ∈ Finset.range k, (1 : ℝ≥0∞) :=
        Finset.sum_congr rfl fun t ht ↦ by simp [Finset.mem_range.mp ht]
      rw [hsum]; simp
    · intro t ht; simp [Finset.mem_range.not.mp ht]

private lemma expectedSampleSize_eq_tsum_measure {Δ : ℝ} (T : OneCoordSeqTest.{u} Δ) (s : Bool) :
    T.expectedSampleSize s =
      ∑' t : ℕ, T.measure s {ω | (t : WithTop ℕ) < T.stoppingTime ω} := by
  rw [expectedSampleSize_eq]; simp_rw [toENNReal_eq_tsum_lt]
  have hmeas : ∀ t : ℕ, Measurable (fun ω : T.Ξ × (ℕ → ℝ) ↦
      if (t : WithTop ℕ) < T.stoppingTime ω then (1 : ℝ≥0∞) else 0) := fun t ↦
    Measurable.ite (oneCoordFiltration T.Ξ |>.le t _ (T.isStoppingTime.measurableSet_gt t))
      measurable_const measurable_const
  rw [lintegral_tsum fun t ↦ (hmeas t).aemeasurable]; refine tsum_congr fun t ↦ ?_
  have hgt : MeasurableSet {ω : T.Ξ × (ℕ → ℝ) | (t : WithTop ℕ) < T.stoppingTime ω} :=
    (oneCoordFiltration T.Ξ).le t _ (T.isStoppingTime.measurableSet_gt t)
  rw [show (fun ω : T.Ξ × (ℕ → ℝ) ↦ if (t : WithTop ℕ) < T.stoppingTime ω then (1 : ℝ≥0∞) else 0) =
      {ω | (t : WithTop ℕ) < T.stoppingTime ω}.indicator 1 from
      funext fun ω ↦ by by_cases h : (t : WithTop ℕ) < T.stoppingTime ω <;> simp [h],
    lintegral_indicator_one hgt]

private lemma oneCoord_stopped_summary {Δ : ℝ} (T : OneCoordSeqTest.{u} Δ) (s : Bool)
    (hfin : T.expectedSampleSize s ≠ ⊤) :
    Integrable (oneCoordStoppedLLR T s) (T.measure s) ∧
      ∫ ω, oneCoordStoppedLLR T s ω ∂(T.measure s) =
        2 * Δ ^ 2 * (T.expectedSampleSize s).toReal ∧
      binaryKL
          ⟨(T.measure s).real {ω | T.decision ω = s}, ⟨measureReal_nonneg, measureReal_le_one⟩⟩
          ⟨(T.measure (!s)).real {ω | T.decision ω = s}, ⟨measureReal_nonneg, measureReal_le_one⟩⟩ ≤
        ENNReal.ofReal (2 * Δ ^ 2 * (T.expectedSampleSize s).toReal) := by
  have hτ_ae : T.measure s {ω | T.stoppingTime ω = ⊤} = 0 := by
    have hmeas : Measurable (fun ω ↦ ENat.toENNReal (T.stoppingTime ω)) := by
      simp_rw [toENNReal_eq_tsum_lt]
      exact Measurable.tsum fun t ↦ Measurable.ite
        ((oneCoordFiltration T.Ξ).le t _ (T.isStoppingTime.measurableSet_gt t))
        measurable_const measurable_const
    have hae : ∀ᵐ ω ∂(T.measure s), T.stoppingTime ω ≠ ⊤ := by
      filter_upwards [ae_lt_top hmeas (lt_top_iff_ne_top.mpr hfin).ne] with ω hω htop
      change ENat.toENNReal (T.stoppingTime ω) < ⊤ at hω; rw [htop] at hω
      change ENat.toENNReal (⊤ : ENat) < ⊤ at hω
      rw [ENat.toENNReal_top] at hω; exact (lt_irrefl ⊤) hω
    rw [ae_iff] at hae; simpa only [not_not] using hae
  let Z : ℕ → (T.Ξ × (ℕ → ℝ)) → ℝ := fun t ω ↦ 2 * signReal s * Δ * ω.2 t
  have hZ_sum_enorm : ∑' t : ℕ, ∫⁻ ω, ‖if (t : WithTop ℕ) < T.stoppingTime ω then Z t ω else 0‖ₑ
      ∂(T.measure s) ≠ ⊤ := by
    simp_rw [Z, oneCoord_lintegral_enorm_step T s, ENNReal.tsum_mul_right,
      ← expectedSampleSize_eq_tsum_measure T s]
    exact ENNReal.mul_ne_top hfin (lintegral_enorm_gaussianStep_ne_top Δ s)
  have hZ_int : ∑' t : ℕ, ∫ ω, (if (t : WithTop ℕ) < T.stoppingTime ω then Z t ω else 0)
      ∂(T.measure s) = 2 * Δ ^ 2 * (T.expectedSampleSize s).toReal := by
    simp_rw [Z, oneCoord_integral_step T s, tsum_mul_left]
    congr 1; rw [expectedSampleSize_eq_tsum_measure T s,
      ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _]; rfl
  obtain ⟨hint, hint_val, hkl⟩ := stopped_trim_integrable_and_klDiv_le (oneCoordFiltration T.Ξ)
    (T.measure s) (T.measure (!s)) T.stoppingTime T.isStoppingTime hτ_ae Z
    (measurable_oneCoordPartialLLR T.Ξ Δ s)
    (fun t ↦ measurable_const.mul ((measurable_pi_apply t).comp measurable_snd))
    (oneCoord_filtration_measure_eq T s) hZ_sum_enorm
    (2 * Δ ^ 2 * (T.expectedSampleSize s).toReal) hZ_int
  exact ⟨hint, hint_val, hkl {ω | T.decision ω = s}
    (T.measurable_decision (measurableSet_singleton s))⟩

/-- Integrability of `oneCoordStoppedLLR T s` under `T.measure s`. -/
theorem integrable_oneCoordStoppedLLR {Δ : ℝ} (T : OneCoordSeqTest.{u} Δ) (s : Bool)
    (hfin : T.expectedSampleSize s ≠ ⊤) : Integrable (oneCoordStoppedLLR T s) (T.measure s) :=
  (oneCoord_stopped_summary T s hfin).1

/-- Wald-type expectation identity `E_s[L_1(ω, ν)] = 2 Δ^2 E_s[ν]`. -/
theorem integral_oneCoordStoppedLLR {Δ : ℝ} (T : OneCoordSeqTest.{u} Δ) (s : Bool)
    (hfin : T.expectedSampleSize s ≠ ⊤) :
    ∫ ω, oneCoordStoppedLLR T s ω ∂(T.measure s) = 2 * Δ ^ 2 * (T.expectedSampleSize s).toReal :=
  (oneCoord_stopped_summary T s hfin).2.1

/-- Binary KL upper bound for any one-coordinate sequential test `T`. -/
theorem oneCoord_binaryKL_le {Δ : ℝ} (T : OneCoordSeqTest.{u} Δ) (s : Bool)
    (hfin : T.expectedSampleSize s ≠ ⊤) :
    binaryKL
        ⟨(T.measure s).real {ω | T.decision ω = s}, ⟨measureReal_nonneg, measureReal_le_one⟩⟩
        ⟨(T.measure (!s)).real {ω | T.decision ω = s}, ⟨measureReal_nonneg, measureReal_le_one⟩⟩ ≤
      ENNReal.ofReal (2 * Δ ^ 2 * (T.expectedSampleSize s).toReal) :=
  (oneCoord_stopped_summary T s hfin).2.2

/-! ### `m`-coordinate stopped likelihood-ratio and KL bound -/

/-- Partial log-likelihood ratio
`L_m(ω, N) = ∑_{t < N} 1{A_t(ω) = j} 2 s_j Δ Y_t(ω)` comparing `s` against `s^(j)`. -/
def multiCoordPartialLLR {Ξ : Type u} {m : ℕ} (Δ : ℝ) (j : Fin m) (s : Fin m → Bool)
    (ω : Π n, MultiCoordStep Ξ m n) (N : ℕ) : ℝ :=
  ∑ t ∈ Finset.range N,
    if trajAction ω t = j then 2 * signReal (s j) * Δ * trajObs ω t else 0

/-- Stopped log-likelihood ratio `L_m(ω, τ(ω))` (equal to `0` on `{τ = ⊤}`) for an
`m`-coordinate adaptive procedure `P`. -/
noncomputable def multiCoordStoppedLLR {m : ℕ} {Δ : ℝ} (P : MultiCoordSeqProc.{u} m Δ)
    (j : Fin m) (s : Fin m → Bool) (ω : Π n, MultiCoordStep P.Ξ m n) : ℝ :=
  if h : P.stoppingTime ω = ⊤ then 0
  else multiCoordPartialLLR Δ j s ω (WithTop.untop (P.stoppingTime ω) h)

private lemma measurable_multiCoordPartialLLR (Ξ : Type u) [MeasurableSpace Ξ] {m : ℕ}
    (Δ : ℝ) (j : Fin m) (s : Fin m → Bool) (N : ℕ) :
    Measurable[Filtration.piLE N]
      (fun ω : Π n, MultiCoordStep Ξ m n ↦ multiCoordPartialLLR Δ j s ω N) := by
  let g : (Π i : Iic N, MultiCoordStep Ξ m i) → ℝ := fun h ↦
    ∑ t : Fin N, if histAction h t = j then 2 * signReal (s j) * Δ * histObs h t else 0
  have hcomp : (fun ω : Π n, MultiCoordStep Ξ m n ↦ multiCoordPartialLLR Δ j s ω N) =
      g ∘ frestrictLe N := by
    ext ω; dsimp [g, multiCoordPartialLLR]
    exact (Fin.sum_univ_eq_sum_range
      (fun t : ℕ ↦ if trajAction ω t = j then 2 * signReal (s j) * Δ * trajObs ω t else 0) N).symm
  rw [Filtration.piLE_eq_comap_frestrictLe N, hcomp]
  exact (Finset.measurable_fun_sum Finset.univ fun t _ ↦
    Measurable.ite ((measurable_histAction Ξ m N t) (measurableSet_singleton j))
      (measurable_const.mul (measurable_histObs Ξ m N t)) measurable_const).comp
    (comap_measurable (frestrictLe N))

private def multiCoordPrefixSuccToFun (Ξ : Type u) (m N : ℕ)
    (p : (Π i : Iic N, MultiCoordStep Ξ m i) × MultiCoordStep Ξ m (N + 1))
    (i : Iic (N + 1)) : MultiCoordStep Ξ m i :=
  match i with
  | ⟨0, _⟩ => p.1 ⟨0, Finset.mem_Iic.mpr (Nat.zero_le N)⟩
  | ⟨k + 1, _⟩ => if h : k + 1 ≤ N then p.1 ⟨k + 1, Finset.mem_Iic.mpr h⟩ else p.2

private def multiCoordPrefixSuccInvFun (Ξ : Type u) (m N : ℕ)
    (h : Π i : Iic (N + 1), MultiCoordStep Ξ m i) :
    (Π i : Iic N, MultiCoordStep Ξ m i) × MultiCoordStep Ξ m (N + 1) :=
  (fun i ↦ h ⟨i.1, Finset.mem_Iic.mpr (Nat.le_succ_of_le (Finset.mem_Iic.mp i.2))⟩,
   h ⟨N + 1, Finset.mem_Iic.mpr le_rfl⟩)

private lemma measurable_multiCoordPrefixSuccToFun (Ξ : Type u) [MeasurableSpace Ξ] (m N : ℕ) :
    Measurable (multiCoordPrefixSuccToFun Ξ m N) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_; obtain ⟨_ | k, hk⟩ := i
  · exact (measurable_pi_apply _).comp measurable_fst
  · by_cases hkN : k + 1 ≤ N
    · rw [show (fun p : (Π i : Iic N, MultiCoordStep Ξ m i) × MultiCoordStep Ξ m (N + 1) ↦
          multiCoordPrefixSuccToFun Ξ m N p ⟨k + 1, hk⟩) = fun p ↦ p.1 ⟨k + 1,
          Finset.mem_Iic.mpr hkN⟩ from funext fun _ ↦ dite_eq_left hkN]
      exact (measurable_pi_apply _).comp measurable_fst
    · rw [show (fun p : (Π i : Iic N, MultiCoordStep Ξ m i) × MultiCoordStep Ξ m (N + 1) ↦
          multiCoordPrefixSuccToFun Ξ m N p ⟨k + 1, hk⟩) = fun p ↦ p.2 from
          funext fun _ ↦ dite_eq_right hkN]
      exact measurable_snd

private lemma multiCoordPrefixSuccToFun_invFun (Ξ : Type u) (m N : ℕ)
    (h : Π i : Iic (N + 1), MultiCoordStep Ξ m i) :
    multiCoordPrefixSuccToFun Ξ m N (multiCoordPrefixSuccInvFun Ξ m N h) = h := by
  funext i; obtain ⟨_ | k, hk⟩ := i
  · rfl
  · by_cases hkN : k + 1 ≤ N
    · exact dite_eq_left hkN
    · have hk_eq : k = N := by have hk1 : k + 1 ≤ N + 1 := Finset.mem_Iic.mp hk; omega
      subst hk_eq; exact dite_eq_right (Nat.not_succ_le_self k)

private def multiCoordPrefixSuccEquiv (Ξ : Type u) [MeasurableSpace Ξ] (m N : ℕ) :
    ((Π i : Iic N, MultiCoordStep Ξ m i) × MultiCoordStep Ξ m (N + 1)) ≃ᵐ
      (Π i : Iic (N + 1), MultiCoordStep Ξ m i) where
  toFun := multiCoordPrefixSuccToFun Ξ m N
  invFun := multiCoordPrefixSuccInvFun Ξ m N
  left_inv := by
    rintro ⟨h, x⟩; refine Prod.ext (funext fun i ↦ ?_) (dite_eq_right (Nat.not_succ_le_self N))
    obtain ⟨_ | k, hk⟩ := i
    · rfl
    · exact dite_eq_left (Finset.mem_Iic.mp hk)
  right_inv := multiCoordPrefixSuccToFun_invFun Ξ m N
  measurable_toFun := measurable_multiCoordPrefixSuccToFun Ξ m N
  measurable_invFun :=
    Measurable.prodMk (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _) (measurable_pi_apply _)

private lemma multiCoordPrefixSuccEquiv_frestrictLe (Ξ : Type u) [MeasurableSpace Ξ] (m N : ℕ)
    (ω : Π n, MultiCoordStep Ξ m n) :
    multiCoordPrefixSuccEquiv Ξ m N (frestrictLe N ω, ω (N + 1)) = frestrictLe (N + 1) ω :=
  multiCoordPrefixSuccToFun_invFun Ξ m N (frestrictLe (N + 1) ω)

private lemma histAction_obs_castSucc (Ξ : Type u) [MeasurableSpace Ξ] (m N : ℕ)
    (h : Π i : Iic N, MultiCoordStep Ξ m i) (x : MultiCoordStep Ξ m (N + 1)) (t : Fin N) :
    histAction (multiCoordPrefixSuccEquiv Ξ m N (h, x)) t.castSucc = histAction h t ∧
      histObs (multiCoordPrefixSuccEquiv Ξ m N (h, x)) t.castSucc = histObs h t :=
  ⟨congrArg (fun z : MultiCoordStep Ξ m (t.1 + 1) ↦ z.down.1)
    (dite_eq_left (Nat.succ_le_of_lt t.isLt)),
   congrArg (fun z : MultiCoordStep Ξ m (t.1 + 1) ↦ z.down.2)
    (dite_eq_left (Nat.succ_le_of_lt t.isLt))⟩

private lemma histAction_obs_last (Ξ : Type u) [MeasurableSpace Ξ] (m N : ℕ)
    (h : Π i : Iic N, MultiCoordStep Ξ m i) (x : MultiCoordStep Ξ m (N + 1)) :
    histAction (multiCoordPrefixSuccEquiv Ξ m N (h, x)) (Fin.last N) = x.down.1 ∧
      histObs (multiCoordPrefixSuccEquiv Ξ m N (h, x)) (Fin.last N) = x.down.2 :=
  ⟨congrArg (fun z : MultiCoordStep Ξ m (N + 1) ↦ z.down.1)
    (dite_eq_right (Nat.not_succ_le_self N)),
   congrArg (fun z : MultiCoordStep Ξ m (N + 1) ↦ z.down.2)
    (dite_eq_right (Nat.not_succ_le_self N))⟩

private noncomputable def multiCoordPrefixWeight (Ξ : Type u) {m : ℕ} (Δ : ℝ) (j : Fin m)
    (s : Fin m → Bool) (N : ℕ) (h : Π i : Iic N, MultiCoordStep Ξ m i) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (∑ t : Fin N,
    if histAction h t = j then 2 * signReal (s j) * Δ * histObs h t else 0))

private noncomputable def multiCoordStepWeight (Ξ : Type u) {m : ℕ} (Δ : ℝ) (j : Fin m)
    (s : Fin m → Bool) (N : ℕ) (x : MultiCoordStep Ξ m (N + 1)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (if x.down.1 = j then 2 * signReal (s j) * Δ * x.down.2 else 0))

private lemma measurable_multiCoordPrefixWeight (Ξ : Type u) [MeasurableSpace Ξ] {m : ℕ}
    (Δ : ℝ) (j : Fin m) (s : Fin m → Bool) (N : ℕ) :
    Measurable (multiCoordPrefixWeight Ξ Δ j s N) :=
  Measurable.ennreal_ofReal (Measurable.exp (Finset.measurable_fun_sum Finset.univ fun t _ ↦
    Measurable.ite ((measurable_histAction Ξ m N t) (measurableSet_singleton j))
      (measurable_const.mul (measurable_histObs Ξ m N t)) measurable_const))

private lemma measurable_multiCoordStepWeight (Ξ : Type u) {m : ℕ}
    (Δ : ℝ) (j : Fin m) (s : Fin m → Bool) (N : ℕ) :
    Measurable (multiCoordStepWeight Ξ Δ j s N) :=
  Measurable.ennreal_ofReal (Measurable.exp (Measurable.ite
    ((measurable_fst.comp measurable_down) (measurableSet_singleton j))
    (measurable_const.mul (measurable_snd.comp measurable_down)) measurable_const))

private lemma multiCoordPrefixWeight_succ_eq (Ξ : Type u) [MeasurableSpace Ξ] {m : ℕ}
    (Δ : ℝ) (j : Fin m) (s : Fin m → Bool) (N : ℕ)
    (p : (Π i : Iic N, MultiCoordStep Ξ m i) × MultiCoordStep Ξ m (N + 1)) :
    multiCoordPrefixWeight Ξ Δ j s N p.1 * multiCoordStepWeight Ξ Δ j s N p.2 =
      multiCoordPrefixWeight Ξ Δ j s (N + 1) (multiCoordPrefixSuccEquiv Ξ m N p) := by
  rcases p with ⟨h, x⟩
  rw [multiCoordPrefixWeight, multiCoordStepWeight, multiCoordPrefixWeight,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2; rw [Fin.sum_univ_castSucc]
  have hsum1 :
      (∑ t : Fin N,
        if histAction (multiCoordPrefixSuccEquiv Ξ m N (h, x)) t.castSucc = j
        then 2 * signReal (s j) * Δ *
          histObs (multiCoordPrefixSuccEquiv Ξ m N (h, x)) t.castSucc else 0) =
      ∑ t : Fin N, if histAction h t = j then 2 * signReal (s j) * Δ * histObs h t else 0 :=
    Finset.sum_congr rfl fun t _ ↦ by
      rw [(histAction_obs_castSucc Ξ m N h x t).1, (histAction_obs_castSucc Ξ m N h x t).2]
  rw [hsum1, (histAction_obs_last Ξ m N h x).1, (histAction_obs_last Ξ m N h x).2]

private lemma multiCoordStepKernel_eq_withDensity {Ξ : Type u} [MeasurableSpace Ξ] {m : ℕ}
    (samplingRule : (n : ℕ) → Kernel (Π i : Iic n, MultiCoordStep Ξ m i) (Fin m))
    [∀ n, IsMarkovKernel (samplingRule n)]
    (Δ : ℝ) (j : Fin m) (s : Fin m → Bool) (N : ℕ)
    (h : Π i : Iic N, MultiCoordStep Ξ m i) :
    multiCoordStepKernel Ξ m samplingRule Δ s N h =
      (multiCoordStepKernel Ξ m samplingRule Δ (flipCoord s j) N h).withDensity
        (multiCoordStepWeight Ξ Δ j s N) := by
  refine Measure.ext fun E hE ↦ ?_
  have hind : E.indicator (multiCoordStepWeight Ξ Δ j s N) =
      multiCoordStepWeight Ξ Δ j s N * E.indicator 1 := by
    ext x; simp only [Pi.mul_apply]; by_cases hx : x ∈ E <;> simp [hx]
  rw [← lintegral_indicator_one hE, withDensity_apply _ hE, ← lintegral_indicator hE, hind,
    lintegral_multiCoordStepKernel _ Δ s N h (measurable_one.indicator hE),
    lintegral_multiCoordStepKernel _ Δ (flipCoord s j) N h
      ((measurable_multiCoordStepWeight Ξ Δ j s N).mul (measurable_one.indicator hE))]
  refine lintegral_congr fun a ↦ ?_
  by_cases haj : a = j
  · subst haj
    rw [flipCoord_self s a, gaussianStep_eq_withDensity Δ (s a),
      lintegral_withDensity_eq_lintegral_mul _ (g := fun y : ℝ ↦ E.indicator 1 (ULift.up (a, y)))
        (by fun_prop) (by fun_prop)]
    exact lintegral_congr fun y ↦ by simp [multiCoordStepWeight]
  · rw [flipCoord_of_ne s haj]; exact lintegral_congr fun y ↦ by simp [multiCoordStepWeight, haj]

private lemma compProd_withDensity_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (κ η : Kernel α β) [IsSFiniteKernel κ] [IsSFiniteKernel η]
    (w₁ : α → ℝ≥0∞) (hw₁ : Measurable w₁) (w₂ : β → ℝ≥0∞) (hw₂ : Measurable w₂)
    (hκ : ∀ a, κ a = (η a).withDensity w₂) :
    (μ.withDensity w₁) ⊗ₘ κ = (μ ⊗ₘ η).withDensity (fun p ↦ w₁ p.1 * w₂ p.2) := by
  refine Measure.ext fun E hE ↦ ?_
  have hmk : ∀ (ρ : Kernel α β) (a : α),
      (ρ a) (Prod.mk a ⁻¹' E) = ∫⁻ b, E.indicator 1 (a, b) ∂(ρ a) := fun ρ a ↦ by
    rw [← lintegral_indicator_one (measurable_prodMk_left hE)]; rfl
  have hf_prod : Measurable (fun p : α × β ↦ w₁ p.1 * w₂ p.2) :=
    (hw₁.comp measurable_fst).mul (hw₂.comp measurable_snd)
  have hκ_meas : Measurable (fun a : α ↦ ∫⁻ b : β, E.indicator 1 (a, b) ∂(κ a)) :=
    Kernel.measurable_lintegral_indicator_const (κ := κ) hE 1
  rw [Measure.compProd_apply hE, withDensity_apply _ hE, ← lintegral_indicator hE,
    Measure.lintegral_compProd (hf_prod.indicator hE)]
  simp_rw [hmk κ]; rw [lintegral_withDensity_eq_lintegral_mul _ hw₁ hκ_meas]
  refine lintegral_congr fun a ↦ ?_
  rw [Pi.mul_apply, ← hmk κ a, hκ a, withDensity_apply _ (measurable_prodMk_left hE),
    ← lintegral_indicator (measurable_prodMk_left hE),
    ← lintegral_const_mul _ (hw₂.indicator (measurable_prodMk_left hE))]
  refine lintegral_congr fun b ↦ ?_; by_cases hab : (a, b) ∈ E <;> simp [hab]

private lemma multiCoord_map_frestrictLe_succ {m : ℕ} {Δ : ℝ} (P : MultiCoordSeqProc.{u} m Δ)
    (s : Fin m → Bool) (n : ℕ) :
    (P.measure s).map (frestrictLe (n + 1)) =
      ((P.measure s).map (frestrictLe n) ⊗ₘ multiCoordStepKernel P.Ξ m P.samplingRule Δ s n).map
        (multiCoordPrefixSuccEquiv P.Ξ m n) := by
  rw [procMeasure_eq, multiCoordMeasure_eq,
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
    Measure.map_map (multiCoordPrefixSuccEquiv P.Ξ m n).measurable (by fun_prop)]
  congr 1; funext ω; exact (multiCoordPrefixSuccEquiv_frestrictLe P.Ξ m n ω).symm

private lemma multiCoord_map_frestrictLe_eq_withDensity {m : ℕ} {Δ : ℝ}
    (P : MultiCoordSeqProc.{u} m Δ) (j : Fin m) (s : Fin m → Bool) (N : ℕ) :
    (P.measure s).map (frestrictLe N) =
      ((P.measure (flipCoord s j)).map (frestrictLe N)).withDensity
        (multiCoordPrefixWeight P.Ξ Δ j s N) := by
  induction N with
  | zero =>
    have hmap_eq : (P.measure s).map (frestrictLe 0) =
        (P.measure (flipCoord s j)).map (frestrictLe 0) := by
      rw [procMeasure_eq, procMeasure_eq, multiCoordMeasure_eq, multiCoordMeasure_eq,
        Kernel.trajMeasure, Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
        Measure.map_comp _ _ (measurable_frestrictLe 0),
        Kernel.traj_map_frestrictLe_of_le le_rfl, Kernel.traj_map_frestrictLe_of_le le_rfl]
    have hw_one : multiCoordPrefixWeight P.Ξ Δ j s 0 = 1 := by ext h; simp [multiCoordPrefixWeight]
    rw [hmap_eq, hw_one, withDensity_one]
  | succ n ih =>
    let e := multiCoordPrefixSuccEquiv P.Ξ m n
    rw [multiCoord_map_frestrictLe_succ P s n, multiCoord_map_frestrictLe_succ P (flipCoord s j) n,
      ih, compProd_withDensity_eq ((P.measure (flipCoord s j)).map (frestrictLe n))
        (multiCoordStepKernel P.Ξ m P.samplingRule Δ s n)
        (multiCoordStepKernel P.Ξ m P.samplingRule Δ (flipCoord s j) n)
        (multiCoordPrefixWeight P.Ξ Δ j s n) (measurable_multiCoordPrefixWeight P.Ξ Δ j s n)
        (multiCoordStepWeight P.Ξ Δ j s n) (measurable_multiCoordStepWeight P.Ξ Δ j s n)
        (multiCoordStepKernel_eq_withDensity P.samplingRule Δ j s n)]
    refine Measure.ext fun E hE ↦ ?_
    have heE : MeasurableSet (e ⁻¹' E) := e.measurable hE
    rw [Measure.map_apply e.measurable hE, withDensity_apply _ heE, withDensity_apply _ hE,
      setLIntegral_map hE (measurable_multiCoordPrefixWeight P.Ξ Δ j s (n + 1)) e.measurable]
    exact setLIntegral_congr_fun heE fun p _ ↦ multiCoordPrefixWeight_succ_eq P.Ξ Δ j s n p

private lemma multiCoord_filtration_measure_eq {m : ℕ} {Δ : ℝ} (P : MultiCoordSeqProc.{u} m Δ)
    (j : Fin m) (s : Fin m → Bool) (N : ℕ)
    {A : Set (Π n, MultiCoordStep P.Ξ m n)} (hA : MeasurableSet[Filtration.piLE N] A) :
    P.measure s A =
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (multiCoordPartialLLR Δ j s ω N))
        ∂(P.measure (flipCoord s j)) := by
  rw [Filtration.piLE_eq_comap_frestrictLe N] at hA; obtain ⟨B, hB, rfl⟩ := hA
  rw [← Measure.map_apply (measurable_frestrictLe N) hB,
    multiCoord_map_frestrictLe_eq_withDensity P j s N, withDensity_apply _ hB,
    setLIntegral_map hB (measurable_multiCoordPrefixWeight P.Ξ Δ j s N) (measurable_frestrictLe N)]
  refine setLIntegral_congr_fun (measurable_frestrictLe N hB) fun ω _ ↦ ?_
  have hact : ∀ t : Fin N, histAction (frestrictLe N ω) t = trajAction ω t := fun _ ↦ rfl
  have hobs : ∀ t : Fin N, histObs (frestrictLe N ω) t = trajObs ω t := fun _ ↦ rfl
  dsimp only [multiCoordPartialLLR, multiCoordPrefixWeight]; simp_rw [hact, hobs]
  rw [Fin.sum_univ_eq_sum_range
    (fun t : ℕ ↦ if trajAction ω t = j then 2 * signReal (s j) * Δ * trajObs ω t else 0) N]

private lemma multiCoord_gt_prefix_set {Ξ : Type u} [MeasurableSpace Ξ] {m : ℕ}
    (τ : (Π n, MultiCoordStep Ξ m n) → WithTop ℕ) (hτ : IsStoppingTime Filtration.piLE τ)
    (t : ℕ) : ∃ B : Set (Π i : Iic t, MultiCoordStep Ξ m i),
      MeasurableSet B ∧ frestrictLe t ⁻¹' B = {ω | (t : WithTop ℕ) < τ ω} := by
  have hgt : MeasurableSet[Filtration.piLE t] {ω | (t : WithTop ℕ) < τ ω} := hτ.measurableSet_gt t
  rwa [Filtration.piLE_eq_comap_frestrictLe t] at hgt

private lemma multiCoord_measure_lt_and_action_eq {m : ℕ} {Δ : ℝ}
    (P : MultiCoordSeqProc.{u} m Δ) (j : Fin m) (s : Fin m → Bool) (t : ℕ)
    {B : Set (Π i : Iic t, MultiCoordStep P.Ξ m i)} (hB : MeasurableSet B)
    (hBeq : frestrictLe t ⁻¹' B = {ω | (t : WithTop ℕ) < P.stoppingTime ω}) :
    P.measure s {ω | (t : WithTop ℕ) < P.stoppingTime ω ∧ trajAction ω t = j} =
      ∫⁻ h in B, P.samplingRule t h {j} ∂((P.measure s).map (frestrictLe t)) := by
  have hmem : ∀ ω, (t : WithTop ℕ) < P.stoppingTime ω ↔ frestrictLe t ω ∈ B := fun ω ↦ by
    rw [← Set.mem_preimage, hBeq]; rfl
  let S : Set ((Π i : Iic t, MultiCoordStep P.Ξ m i) × MultiCoordStep P.Ξ m (t + 1)) :=
    {p | p.1 ∈ B ∧ p.2.down.1 = j}
  have hset : {ω : Π n, MultiCoordStep P.Ξ m n |
      (t : WithTop ℕ) < P.stoppingTime ω ∧ trajAction ω t = j} =
      (fun ω ↦ (frestrictLe t ω, ω (t + 1))) ⁻¹' S := by ext ω; simp [S, hmem]
  have hS : MeasurableSet S := (hB.preimage measurable_fst).inter
    ((measurable_fst.comp measurable_down).comp measurable_snd (measurableSet_singleton j))
  rw [hset, procMeasure_eq, multiCoordMeasure_eq, ← Measure.map_apply (by fun_prop) hS,
    ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
    ← lintegral_indicator_one hS, Measure.lintegral_compProd (measurable_one.indicator hS),
    ← lintegral_indicator hB]
  refine lintegral_congr fun h ↦ ?_; by_cases hh : h ∈ B
  · rw [Set.indicator_of_mem hh, lintegral_multiCoordStepKernel _ Δ s t h (by fun_prop)]
    have hinner : ∀ a : Fin m, (∫⁻ y : ℝ, S.indicator 1 (h, ULift.up (a, y))
        ∂(gaussianStep Δ (s a))) = ({j} : Set (Fin m)).indicator 1 a := fun a ↦ by
      by_cases haj : a = j
      · subst haj
        rw [lintegral_congr fun y ↦ (Set.indicator_of_mem
            (show (h, ULift.up (a, y)) ∈ S from ⟨hh, rfl⟩) 1).trans (Pi.one_apply _),
          lintegral_const, measure_univ, mul_one, Set.indicator_of_mem (Set.mem_singleton a)]; rfl
      · rw [lintegral_congr fun y ↦ Set.indicator_of_notMem
            (show (h, ULift.up (a, y)) ∉ S from fun hp ↦ haj hp.2) 1,
          lintegral_zero, Set.indicator_of_notMem haj]
    simp_rw [hinner, lintegral_indicator_one (measurableSet_singleton j)]
  · rw [Set.indicator_of_notMem hh, lintegral_congr fun x ↦
      Set.indicator_of_notMem (show (h, x) ∉ S from fun hp ↦ hh hp.1) 1, lintegral_zero]

private lemma multiCoord_lintegral_enorm_step {m : ℕ} {Δ : ℝ} (P : MultiCoordSeqProc.{u} m Δ)
    (j : Fin m) (s : Fin m → Bool) (t : ℕ) :
    ∫⁻ ω, ‖if (t : WithTop ℕ) < P.stoppingTime ω
        then (if trajAction ω t = j then 2 * signReal (s j) * Δ * trajObs ω t else 0)
        else 0‖ₑ ∂(P.measure s) =
      P.measure s {ω | (t : WithTop ℕ) < P.stoppingTime ω ∧ trajAction ω t = j} *
        ∫⁻ y, ‖2 * signReal (s j) * Δ * y‖ₑ ∂(gaussianStep Δ (s j)) := by
  classical
  obtain ⟨B, hB, hBeq⟩ := multiCoord_gt_prefix_set P.stoppingTime P.isStoppingTime t
  have hmem : ∀ ω, (t : WithTop ℕ) < P.stoppingTime ω ↔ frestrictLe t ω ∈ B := fun ω ↦ by
    rw [← Set.mem_preimage, hBeq]; rfl
  let F : (Π i : Iic t, MultiCoordStep P.Ξ m i) × MultiCoordStep P.Ξ m (t + 1) → ℝ≥0∞ :=
    fun p ↦ if p.1 ∈ B
      then (if p.2.down.1 = j then ‖2 * signReal (s j) * Δ * p.2.down.2‖ₑ else 0) else 0
  have hfun : (fun ω : Π n, MultiCoordStep P.Ξ m n ↦
      ‖if (t : WithTop ℕ) < P.stoppingTime ω
        then (if trajAction ω t = j then 2 * signReal (s j) * Δ * trajObs ω t else 0)
        else 0‖ₑ) = fun ω ↦ F (frestrictLe t ω, ω (t + 1)) := by
    ext ω; by_cases hBω : frestrictLe t ω ∈ B <;> by_cases hact : (ω (t + 1)).down.1 = j <;>
      simp [F, hmem, hBω, hact]
  have hf_meas : Measurable F := Measurable.ite (hB.preimage measurable_fst) (Measurable.ite
    (((measurable_fst.comp measurable_down).comp measurable_snd) (measurableSet_singleton j))
    (measurable_const.mul ((measurable_snd.comp measurable_down).comp measurable_snd)).eNorm
    measurable_const) measurable_const
  rw [hfun, multiCoord_measure_lt_and_action_eq P j s t hB hBeq, procMeasure_eq,
    multiCoordMeasure_eq, ← lintegral_map hf_meas (by fun_prop),
    ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
    Measure.lintegral_compProd hf_meas, ← lintegral_mul_const _
      (Kernel.measurable_coe (P.samplingRule t) (measurableSet_singleton j)),
    ← lintegral_indicator hB]
  refine lintegral_congr fun h ↦ ?_
  by_cases hh : h ∈ B
  · rw [Set.indicator_of_mem hh]
    have hinner_meas : Measurable (fun x : MultiCoordStep P.Ξ m (t + 1) ↦
        if x.down.1 = j then ‖2 * signReal (s j) * Δ * x.down.2‖ₑ else 0) :=
      Measurable.ite ((measurable_fst.comp measurable_down) (measurableSet_singleton j))
        (measurable_const.mul (measurable_snd.comp measurable_down)).eNorm measurable_const
    rw [show (fun x : MultiCoordStep P.Ξ m (t + 1) ↦ F (h, x)) =
        fun x ↦ if x.down.1 = j then ‖2 * signReal (s j) * Δ * x.down.2‖ₑ else 0 from
        funext fun _ ↦ ite_eq_left hh, lintegral_multiCoordStepKernel _ Δ s t h hinner_meas]
    have hinner : ∀ a : Fin m, (∫⁻ y : ℝ,
        (if a = j then ‖2 * signReal (s j) * Δ * y‖ₑ else 0) ∂(gaussianStep Δ (s a))) =
        ({j} : Set (Fin m)).indicator
          (fun _ ↦ ∫⁻ y : ℝ, ‖2 * signReal (s j) * Δ * y‖ₑ ∂(gaussianStep Δ (s j))) a := by
      intro a; by_cases haj : a = j
      · subst haj
        rw [show (fun y : ℝ ↦ if a = a then ‖2 * signReal (s a) * Δ * y‖ₑ else 0) =
            fun y ↦ ‖2 * signReal (s a) * Δ * y‖ₑ from funext fun _ ↦ ite_eq_left rfl,
          Set.indicator_of_mem (Set.mem_singleton a)]
      · rw [show (fun y : ℝ ↦ if a = j then ‖2 * signReal (s j) * Δ * y‖ₑ else 0) =
            fun _ ↦ 0 from funext fun _ ↦ ite_eq_right haj,
          lintegral_zero, Set.indicator_of_notMem haj]
    simp_rw [hinner, lintegral_indicator (measurableSet_singleton j), setLIntegral_const, mul_comm]
  · rw [Set.indicator_of_notMem hh, show (fun x : MultiCoordStep P.Ξ m (t + 1) ↦ F (h, x)) =
      fun _ ↦ 0 from funext fun _ ↦ ite_eq_right hh, lintegral_zero]

private lemma multiCoordStepKernel_integral_eq {Ξ : Type u} [MeasurableSpace Ξ] {m : ℕ}
    (samplingRule : (n : ℕ) → Kernel (Π i : Iic n, MultiCoordStep Ξ m i) (Fin m))
    [∀ n, IsMarkovKernel (samplingRule n)]
    (Δ : ℝ) (j : Fin m) (s : Fin m → Bool) (t : ℕ) (h : Π i : Iic t, MultiCoordStep Ξ m i) :
    ∫ x : MultiCoordStep Ξ m (t + 1),
        (if x.down.1 = j then 2 * signReal (s j) * Δ * x.down.2 else 0)
        ∂(multiCoordStepKernel Ξ m samplingRule Δ s t h) =
      (samplingRule t h).real {j} * (2 * Δ ^ 2) := by
  let g_pair : Fin m × ℝ → ℝ := fun p ↦ if p.1 = j then 2 * signReal (s j) * Δ * p.2 else 0
  have hg_pair_meas : Measurable g_pair := Measurable.ite
    (measurable_fst (measurableSet_singleton j)) (measurable_const.mul measurable_snd)
    measurable_const
  have hf_meas : Measurable (fun x : MultiCoordStep Ξ m (t + 1) ↦
      if x.down.1 = j then 2 * signReal (s j) * Δ * x.down.2 else 0) :=
    hg_pair_meas.comp measurable_down
  have hg_pair_int : Integrable g_pair ((samplingRule t ⊗ₖ
      (multiCoordObsKernel Δ s).prodMkLeft (Π i : Iic t, MultiCoordStep Ξ m i)) h) := by
    refine ⟨hg_pair_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, Kernel.lintegral_compProd _ _ h hg_pair_meas.eNorm]
    calc ∫⁻ a, ∫⁻ y, ‖g_pair (a, y)‖ₑ ∂(gaussianStep Δ (s a)) ∂(samplingRule t h)
        ≤ ∫⁻ _a, ∫⁻ y, ‖2 * signReal (s j) * Δ * y‖ₑ ∂(gaussianStep Δ (s j))
            ∂(samplingRule t h) := lintegral_mono fun a ↦ by
          by_cases haj : a = j
          · subst haj; simp [g_pair]
          · simp only [g_pair, ite_eq_right haj, eNorm_zero, lintegral_zero, zero_le]
      _ = ∫⁻ y, ‖2 * signReal (s j) * Δ * y‖ₑ ∂(gaussianStep Δ (s j)) := by simp
      _ < ⊤ := lt_top_iff_ne_top.mpr (lintegral_enorm_gaussianStep_ne_top Δ (s j))
  rw [multiCoordStepKernel_eq, Kernel.map_apply _ measurable_up h,
    integral_map measurable_up.aemeasurable hf_meas.aestronglyMeasurable]
  change ∫ p, g_pair p ∂((samplingRule t ⊗ₖ
      (multiCoordObsKernel Δ s).prodMkLeft (Π i : Iic t, MultiCoordStep Ξ m i)) h) =
    (samplingRule t h).real {j} * (2 * Δ ^ 2)
  have hobs_eq : ∀ a : Fin m, multiCoordObsKernel Δ s a = gaussianStep Δ (s a) := fun _ ↦ rfl
  rw [ProbabilityTheory.integral_compProd hg_pair_int]
  simp only [Kernel.prodMkLeft_apply, hobs_eq]
  have hinner_a : ∀ a : Fin m, (∫ y, g_pair (a, y) ∂(gaussianStep Δ (s a))) =
      ({j} : Set (Fin m)).indicator (fun _ ↦ 2 * Δ ^ 2) a := fun a ↦ by
    by_cases haj : a = j
    · subst haj
      rw [show (fun y : ℝ ↦ g_pair (a, y)) = fun y ↦ (2 * signReal (s a) * Δ) * y from
          funext fun _ ↦ ite_eq_left rfl, gaussianStep_def, integral_const_mul,
        integral_id_gaussianReal, Set.indicator_of_mem (Set.mem_singleton a)]
      calc 2 * signReal (s a) * Δ * (signReal (s a) * Δ)
          = 2 * (signReal (s a) * signReal (s a)) * Δ ^ 2 := by ring
        _ = 2 * Δ ^ 2 := by rw [signReal_mul_self (s a)]; ring
    · rw [show (fun y : ℝ ↦ g_pair (a, y)) = fun _ ↦ 0 from funext fun _ ↦ ite_eq_right haj,
        @integral_zero ℝ ℝ _ _ _ _, Set.indicator_of_notMem haj]
  rw [integral_congr_ae (ae_of_all _ hinner_a), integral_indicator (measurableSet_singleton j),
    setIntegral_const, smul_eq_mul, mul_comm]

private lemma multiCoord_integral_step {m : ℕ} {Δ : ℝ} (P : MultiCoordSeqProc.{u} m Δ)
    (j : Fin m) (s : Fin m → Bool) (t : ℕ) : ∫ ω, (if (t : WithTop ℕ) < P.stoppingTime ω
        then (if trajAction ω t = j then 2 * signReal (s j) * Δ * trajObs ω t else 0) else 0)
      ∂(P.measure s) = 2 * Δ ^ 2 *
        (P.measure s).real {ω | (t : WithTop ℕ) < P.stoppingTime ω ∧ trajAction ω t = j} := by
  classical
  obtain ⟨B, hB, hBeq⟩ := multiCoord_gt_prefix_set P.stoppingTime P.isStoppingTime t
  have hmem : ∀ ω, (t : WithTop ℕ) < P.stoppingTime ω ↔ frestrictLe t ω ∈ B := fun ω ↦ by
    rw [← Set.mem_preimage, hBeq]; rfl
  let C₁ : ℝ≥0∞ := ∫⁻ y, ‖2 * signReal (s j) * Δ * y‖ₑ ∂(gaussianStep Δ (s j))
  have hmeas_step : (P.measure s).real {ω | (t : WithTop ℕ) < P.stoppingTime ω ∧
      trajAction ω t = j} =
      ∫ h in B, (P.samplingRule t h).real {j} ∂((P.measure s).map (frestrictLe t)) := by
    have henn : P.measure s {ω | (t : WithTop ℕ) < P.stoppingTime ω ∧ trajAction ω t = j} =
        ENNReal.ofReal (∫ h in B, (P.samplingRule t h).real {j}
          ∂((P.measure s).map (frestrictLe t))) := by
      rw [multiCoord_measure_lt_and_action_eq P j s t hB hBeq, ofReal_integral_eq_lintegral_ofReal]
      · exact setLIntegral_congr_fun hB fun h _ ↦ by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      · refine Integrable.integrableOn (Integrable.of_bound ((Kernel.measurable_coe
            (P.samplingRule t) (measurableSet_singleton j)).ennreal_toReal.aestronglyMeasurable)
          1 (ae_of_all _ fun h ↦ ?_))
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
      · exact ae_of_all _ fun _ ↦ measureReal_nonneg
    rw [measureReal_def, henn, ENNReal.toReal_ofReal (setIntegral_nonneg hB fun _ _ ↦
      measureReal_nonneg)]
  let F : (Π i : Iic t, MultiCoordStep P.Ξ m i) × MultiCoordStep P.Ξ m (t + 1) → ℝ := fun p ↦
    if p.1 ∈ B then (if p.2.down.1 = j then 2 * signReal (s j) * Δ * p.2.down.2 else 0) else 0
  have hF_meas : Measurable F := Measurable.ite (hB.preimage measurable_fst) (Measurable.ite
    (((measurable_fst.comp measurable_down).comp measurable_snd) (measurableSet_singleton j))
    (measurable_const.mul ((measurable_snd.comp measurable_down).comp measurable_snd))
    measurable_const) measurable_const
  have hF_int : Integrable F (((Kernel.trajMeasure P.ρ (multiCoordStepKernel P.Ξ m
      P.samplingRule Δ s)).map (frestrictLe t)) ⊗ₘ
      multiCoordStepKernel P.Ξ m P.samplingRule Δ s t) := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, Measure.lintegral_compProd hF_meas.eNorm]
    have hinner_le : ∀ h : Π i : Iic t, MultiCoordStep P.Ξ m i,
        (∫⁻ x, ‖F (h, x)‖ₑ ∂(multiCoordStepKernel P.Ξ m P.samplingRule Δ s t h)) ≤ C₁ := fun h ↦ by
      have hmx : Measurable (fun x : MultiCoordStep P.Ξ m (t + 1) ↦ ‖F (h, x)‖ₑ) :=
        (hF_meas.comp measurable_prodMk_left).eNorm
      rw [lintegral_multiCoordStepKernel _ Δ s t h hmx]
      calc ∫⁻ a, ∫⁻ y, ‖F (h, ULift.up (a, y))‖ₑ ∂(gaussianStep Δ (s a)) ∂(P.samplingRule t h)
          ≤ ∫⁻ _a, C₁ ∂(P.samplingRule t h) := lintegral_mono fun a ↦ by
            by_cases hh : h ∈ B <;> by_cases haj : a = j <;> simp [F, hh, haj, C₁]
        _ = C₁ := by simp
    exact lt_of_le_of_lt (lintegral_mono hinner_le) (by
      simpa only [lintegral_const, measure_univ, mul_one] using
        lt_top_iff_ne_top.mpr (lintegral_enorm_gaussianStep_ne_top Δ (s j)))
  have hfun : (fun ω : Π n, MultiCoordStep P.Ξ m n ↦ if (t : WithTop ℕ) < P.stoppingTime ω
      then (if trajAction ω t = j then 2 * signReal (s j) * Δ * trajObs ω t else 0) else 0) =
      fun ω ↦ F (frestrictLe t ω, ω (t + 1)) := by
    ext ω; by_cases hBω : frestrictLe t ω ∈ B <;> by_cases hact : (ω (t + 1)).down.1 = j <;>
      simp [F, hmem, hBω, hact]
  have hF_map_aesm : AEStronglyMeasurable F
      ((P.measure s).map (fun ω ↦ (frestrictLe t ω, ω (t + 1)))) := by
    rw [procMeasure_eq, multiCoordMeasure_eq,
      ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
    exact hF_meas.aestronglyMeasurable
  rw [hfun, ← integral_map (by fun_prop) hF_map_aesm, procMeasure_eq, multiCoordMeasure_eq,
    ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
    Measure.integral_compProd hF_int]
  change (∫ h, ∫ x, F (h, x) ∂(multiCoordStepKernel P.Ξ m P.samplingRule Δ s t h)
      ∂((P.measure s).map (frestrictLe t))) =
    2 * Δ ^ 2 * (P.measure s).real {ω | (t : WithTop ℕ) < P.stoppingTime ω ∧ trajAction ω t = j}
  rw [hmeas_step]
  have hinner_int : ∀ h : Π i : Iic t, MultiCoordStep P.Ξ m i,
      (∫ x, F (h, x) ∂(multiCoordStepKernel P.Ξ m P.samplingRule Δ s t h)) =
        B.indicator (fun h ↦ (P.samplingRule t h).real {j} * (2 * Δ ^ 2)) h := fun h ↦ by
    by_cases hh : h ∈ B
    · rw [Set.indicator_of_mem hh, show (fun x : MultiCoordStep P.Ξ m (t + 1) ↦ F (h, x)) =
          fun x ↦ if x.down.1 = j then 2 * signReal (s j) * Δ * x.down.2 else 0 from
          funext fun _ ↦ ite_eq_left hh]
      exact multiCoordStepKernel_integral_eq P.samplingRule Δ j s t h
    · rw [Set.indicator_of_notMem hh, show (fun x : MultiCoordStep P.Ξ m (t + 1) ↦ F (h, x)) =
          fun _ ↦ 0 from funext fun _ ↦ ite_eq_right hh]
      exact @integral_zero (MultiCoordStep P.Ξ m (t + 1)) ℝ _ _ _ _
  simp_rw [hinner_int, integral_indicator hB, integral_mul_const]; rw [mul_comm]

private lemma expectedCoordSamples_eq_tsum_measure {m : ℕ} {Δ : ℝ}
    (P : MultiCoordSeqProc.{u} m Δ) (j : Fin m) (s : Fin m → Bool) :
    P.expectedCoordSamples j s =
      ∑' t : ℕ, P.measure s {ω | (t : WithTop ℕ) < P.stoppingTime ω ∧ trajAction ω t = j} := by
  have hS : ∀ t : ℕ, MeasurableSet {ω : Π n, MultiCoordStep P.Ξ m n |
      (t : WithTop ℕ) < P.stoppingTime ω ∧ trajAction ω t = j} := fun t ↦
    (measurableSet_lt measurable_const P.isStoppingTime.measurable').inter
      (measurable_trajAction P.Ξ m t (measurableSet_singleton j))
  rw [expectedCoordSamples_eq]; simp_rw [toENNReal_coordSampleCount_eq_tsum]
  rw [lintegral_tsum fun t ↦ (Measurable.ite (hS t) measurable_const measurable_const).aemeasurable]
  refine tsum_congr fun t ↦ ?_
  rw [show (fun ω : Π n, MultiCoordStep P.Ξ m n ↦
        if (t : WithTop ℕ) < P.stoppingTime ω ∧ trajAction ω t = j then (1 : ℝ≥0∞) else 0) =
      {ω | (t : WithTop ℕ) < P.stoppingTime ω ∧ trajAction ω t = j}.indicator 1 from
      funext fun ω ↦ by simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> rfl,
    lintegral_indicator_one (hS t)]

private lemma multiCoord_stopped_summary {m : ℕ} {Δ : ℝ} (P : MultiCoordSeqProc.{u} m Δ)
    (j : Fin m) (s : Fin m → Bool) (hfin : P.expectedCoordSamples j s ≠ ⊤) :
    Integrable (multiCoordStoppedLLR P j s) (P.measure s) ∧ ∫ ω, multiCoordStoppedLLR P j s ω
        ∂(P.measure s) = 2 * Δ ^ 2 * (P.expectedCoordSamples j s).toReal ∧
      binaryKL ⟨(P.measure s).real {ω | P.decodedSign j ω = s j}, ⟨measureReal_nonneg,
        measureReal_le_one⟩⟩ ⟨(P.measure (flipCoord s j)).real {ω | P.decodedSign j ω = s j},
        ⟨measureReal_nonneg, measureReal_le_one⟩⟩ ≤
        ENNReal.ofReal (2 * Δ ^ 2 * (P.expectedCoordSamples j s).toReal) := by
  have hτ_ae : P.measure s {ω | P.stoppingTime ω = ⊤} = 0 := by
    have hae : ∀ᵐ ω ∂(P.measure s), P.stoppingTime ω ≠ ⊤ := P.ae_finite s
    rw [ae_iff] at hae; simpa only [not_not] using hae
  let Z : ℕ → (Π n, MultiCoordStep P.Ξ m n) → ℝ := fun t ω ↦
    if trajAction ω t = j then 2 * signReal (s j) * Δ * trajObs ω t else 0
  have hZ_sum_enorm : ∑' t : ℕ, ∫⁻ ω, ‖if (t : WithTop ℕ) < P.stoppingTime ω then Z t ω else 0‖ₑ
      ∂(P.measure s) ≠ ⊤ := by
    simp_rw [Z, multiCoord_lintegral_enorm_step P j s, ENNReal.tsum_mul_right,
      ← expectedCoordSamples_eq_tsum_measure P j s]
    exact ENNReal.mul_ne_top hfin (lintegral_enorm_gaussianStep_ne_top Δ (s j))
  have hZ_int : ∑' t : ℕ, ∫ ω, (if (t : WithTop ℕ) < P.stoppingTime ω then Z t ω else 0)
      ∂(P.measure s) = 2 * Δ ^ 2 * (P.expectedCoordSamples j s).toReal := by
    simp_rw [Z, multiCoord_integral_step P j s, tsum_mul_left]; congr 1
    rw [expectedCoordSamples_eq_tsum_measure P j s, ENNReal.tsum_toReal_eq fun _ ↦
      measure_ne_top _ _]; rfl
  obtain ⟨hint, hint_val, hkl⟩ := stopped_trim_integrable_and_klDiv_le Filtration.piLE
    (P.measure s) (P.measure (flipCoord s j)) P.stoppingTime P.isStoppingTime hτ_ae Z
    (measurable_multiCoordPartialLLR P.Ξ Δ j s)
    (fun t ↦ Measurable.ite ((measurable_trajAction P.Ξ m t) (measurableSet_singleton j))
      (measurable_const.mul (measurable_trajObs P.Ξ m t)) measurable_const)
    (multiCoord_filtration_measure_eq P j s) hZ_sum_enorm
    (2 * Δ ^ 2 * (P.expectedCoordSamples j s).toReal) hZ_int
  exact ⟨hint, hint_val, hkl {ω | P.decodedSign j ω = s j}
    (P.measurable_stopped_decodedSign j (measurableSet_singleton (s j)))⟩

/-- Integrability of `multiCoordStoppedLLR P j s` under `P.measure s`. -/
theorem integrable_multiCoordStoppedLLR {m : ℕ} {Δ : ℝ} (P : MultiCoordSeqProc.{u} m Δ)
    (j : Fin m) (s : Fin m → Bool) (hfin : P.expectedCoordSamples j s ≠ ⊤) : Integrable
    (multiCoordStoppedLLR P j s) (P.measure s) := (multiCoord_stopped_summary P j s hfin).1

/-- Predictable-sum expectation identity `E_s[L_m(ω, τ)] = 2 Δ^2 E_s[N_j(τ)]`. -/
theorem integral_multiCoordStoppedLLR {m : ℕ} {Δ : ℝ} (P : MultiCoordSeqProc.{u} m Δ)
    (j : Fin m) (s : Fin m → Bool) (hfin : P.expectedCoordSamples j s ≠ ⊤) :
    ∫ ω, multiCoordStoppedLLR P j s ω ∂(P.measure s) = 2 * Δ ^ 2 *
      (P.expectedCoordSamples j s).toReal := (multiCoord_stopped_summary P j s hfin).2.1

/-- Binary KL upper bound for any `m`-coordinate adaptive procedure `P`. -/
theorem multiCoord_binaryKL_le {m : ℕ} {Δ : ℝ} (P : MultiCoordSeqProc.{u} m Δ)
    (j : Fin m) (s : Fin m → Bool) (hfin : P.expectedCoordSamples j s ≠ ⊤) :
    binaryKL ⟨(P.measure s).real {ω | P.decodedSign j ω = s j}, ⟨measureReal_nonneg,
      measureReal_le_one⟩⟩ ⟨(P.measure (flipCoord s j)).real {ω | P.decodedSign j ω = s j},
      ⟨measureReal_nonneg, measureReal_le_one⟩⟩ ≤
      ENNReal.ofReal (2 * Δ ^ 2 * (P.expectedCoordSamples j s).toReal) :=
  (multiCoord_stopped_summary P j s hfin).2.2

/-! ### Information lower bounds (Corollary 4) -/

private lemma one_sub_le_measureReal_eq_of_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → Bool} (hf : Measurable f)
    (b : Bool) {α : ℝ} (hα_nn : 0 ≤ α) (herr : μ {ω | f ω ≠ b} ≤ ENNReal.ofReal α) :
    1 - α ≤ μ.real {ω | f ω = b} := by
  have hcompl_prob : μ.real {ω | f ω ≠ b} = 1 - μ.real {ω | f ω = b} := by
    rw [show {ω | f ω ≠ b} = ({ω | f ω = b} : Set Ω)ᶜ by ext ω; simp]
    exact probReal_compl_eq_one_sub (hf (measurableSet_singleton b))
  have hreal : μ.real {ω | f ω ≠ b} ≤ α := ENNReal.toReal_le_of_le_ofReal hα_nn herr; linarith

private lemma measureReal_eq_le_of_ne {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {f : Ω → Bool} (b : Bool) {α : ℝ} (hα_nn : 0 ≤ α)
    (herr : μ {ω | f ω ≠ !b} ≤ ENNReal.ofReal α) : μ.real {ω | f ω = b} ≤ α := by
  rw [show {ω | f ω = b} = {ω | f ω ≠ !b} by ext ω; cases f ω <;> cases b <;> simp]
  exact ENNReal.toReal_le_of_le_ofReal hα_nn herr

private lemma ennreal_div_le_of_binaryKL_le {Δ α : ℝ} (hΔ : 0 < Δ)
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) {E : ℝ≥0∞} (hfin : E ≠ ⊤)
    (p q : unitInterval) (hp : 1 - α ≤ (p : ℝ)) (hq : (q : ℝ) ≤ α)
    (hkl : binaryKL p q ≤ ENNReal.ofReal (2 * Δ ^ 2 * E.toReal)) :
    ENNReal.ofReal (((1 - α) * Real.log ((1 - α) / α) +
      α * Real.log (α / (1 - α))) / (2 * Δ ^ 2)) ≤ E := by
  have hkl_mono := binaryKL_one_sub_le_of_le hα p q hp hq
  rw [binaryKL_one_sub_eq_ofReal hα] at hkl_mono
  refine (ENNReal.ofReal_le_iff_le_toReal hfin).mpr ((div_le_iff₀' (by positivity)).mpr ?_)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hkl_mono.trans hkl)

/-- Unified one-coordinate information lower bound: `E_s[ν] ≥ kl(1 - α, α) / (2 Δ^2)`. -/
theorem expectedSampleSize_ge_of_isAlphaCorrect {Δ α : ℝ} (hΔ : 0 < Δ)
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (T : OneCoordSeqTest.{u} Δ)
    (hT : T.IsAlphaCorrect α) (s : Bool) :
    ENNReal.ofReal (((1 - α) * Real.log ((1 - α) / α) +
      α * Real.log (α / (1 - α))) / (2 * Δ ^ 2)) ≤ T.expectedSampleSize s := by
  by_cases hfin : T.expectedSampleSize s = ⊤
  · rw [hfin]; exact le_top
  rw [OneCoordSeqTest.isAlphaCorrect_iff_forall] at hT
  exact ennreal_div_le_of_binaryKL_le hΔ hα hfin
    ⟨(T.measure s).real {ω | T.decision ω = s}, ⟨measureReal_nonneg, measureReal_le_one⟩⟩
    ⟨(T.measure (!s)).real {ω | T.decision ω = s}, ⟨measureReal_nonneg, measureReal_le_one⟩⟩
    (one_sub_le_measureReal_eq_of_le (T.measure s)
      (T.measurable_decision.mono T.isStoppingTime.measurableSpace_le le_rfl) s hα.1.le (hT s))
    (measureReal_eq_le_of_ne (T.measure (!s)) s hα.1.le (hT (!s)))
    (oneCoord_binaryKL_le T s hfin)

/-- One-coordinate information lower bound under `s = +1` (`true`). -/
theorem expectedSampleSize_true_ge_of_isAlphaCorrect {Δ α : ℝ} (hΔ : 0 < Δ)
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (T : OneCoordSeqTest.{u} Δ) (hT : T.IsAlphaCorrect α) :
    ENNReal.ofReal (((1 - α) * Real.log ((1 - α) / α) +
      α * Real.log (α / (1 - α))) / (2 * Δ ^ 2)) ≤ T.expectedSampleSize true :=
  expectedSampleSize_ge_of_isAlphaCorrect hΔ hα T hT true

/-- One-coordinate information lower bound under `s = -1` (`false`). -/
theorem expectedSampleSize_false_ge_of_isAlphaCorrect {Δ α : ℝ} (hΔ : 0 < Δ)
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (T : OneCoordSeqTest.{u} Δ) (hT : T.IsAlphaCorrect α) :
    ENNReal.ofReal (((1 - α) * Real.log ((1 - α) / α) +
      α * Real.log (α / (1 - α))) / (2 * Δ ^ 2)) ≤ T.expectedSampleSize false :=
  expectedSampleSize_ge_of_isAlphaCorrect hΔ hα T hT false

/-- Information lower bound `C_1(α, Δ) ≥ kl(1 - α, α) / (2 Δ^2)`. -/
theorem oneCoordSampleComplexity_ge_kl {Δ α : ℝ} (hΔ : 0 < Δ) (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ENNReal.ofReal (((1 - α) * Real.log ((1 - α) / α) +
      α * Real.log (α / (1 - α))) / (2 * Δ ^ 2)) ≤ oneCoordSampleComplexity α Δ := by
  refine le_oneCoordSampleComplexity fun T hT ↦ ?_
  let c : ℝ≥0∞ := ENNReal.ofReal (((1 - α) * Real.log ((1 - α) / α) +
    α * Real.log (α / (1 - α))) / (2 * Δ ^ 2))
  calc c = c / 2 + c / 2 := (ENNReal.add_halves c).symm
    _ = (c + c) / 2 := ENNReal.div_add_div_same
    _ ≤ (T.expectedSampleSize true + T.expectedSampleSize false) / 2 := ENNReal.div_le_div_right
        (add_le_add (expectedSampleSize_true_ge_of_isAlphaCorrect hΔ hα T hT)
          (expectedSampleSize_false_ge_of_isAlphaCorrect hΔ hα T hT)) 2
    _ = T.symAvgSampleSize := rfl

/-- Pointwise per-coordinate information lower bound: `E_s[N_j(τ)] ≥ kl(1 - α, α) / (2 Δ^2)`. -/
theorem expectedCoordSamples_ge_of_isUniformAlphaCorrect {m : ℕ} {Δ α : ℝ} (hΔ : 0 < Δ)
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (P : MultiCoordSeqProc.{u} m Δ)
    (hP : P.IsUniformAlphaCorrect α) (s : Fin m → Bool) (j : Fin m) :
    ENNReal.ofReal (((1 - α) * Real.log ((1 - α) / α) +
      α * Real.log (α / (1 - α))) / (2 * Δ ^ 2)) ≤ P.expectedCoordSamples j s := by
  by_cases hfin : P.expectedCoordSamples j s = ⊤
  · rw [hfin]; exact le_top
  exact ennreal_div_le_of_binaryKL_le hΔ hα hfin
    ⟨(P.measure s).real {ω | P.decodedSign j ω = s j}, ⟨measureReal_nonneg, measureReal_le_one⟩⟩
    ⟨(P.measure (flipCoord s j)).real {ω | P.decodedSign j ω = s j},
      ⟨measureReal_nonneg, measureReal_le_one⟩⟩
    (one_sub_le_measureReal_eq_of_le (P.measure s) (P.measurable_decodedSign j) (s j)
      hα.1.le (hP j s))
    (measureReal_eq_le_of_ne (P.measure (flipCoord s j)) (s j) hα.1.le
      (by simpa only [flipCoord_self] using hP j (flipCoord s j)))
    (multiCoord_binaryKL_le P j s hfin)

/-- Pointwise total stopping-time information lower bound: `E_s[τ] ≥ m kl(1 - α, α) / (2 Δ^2)`. -/
theorem expectedStoppingTime_ge_of_isUniformAlphaCorrect {m : ℕ} {Δ α : ℝ} (hΔ : 0 < Δ)
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (P : MultiCoordSeqProc.{u} m Δ)
    (hP : P.IsUniformAlphaCorrect α) (s : Fin m → Bool) :
    ENNReal.ofReal ((m : ℝ) * ((1 - α) * Real.log ((1 - α) / α) +
      α * Real.log (α / (1 - α))) / (2 * Δ ^ 2)) ≤ P.expectedStoppingTime s := by
  let q : ℝ := ((1 - α) * Real.log ((1 - α) / α) + α * Real.log (α / (1 - α))) / (2 * Δ ^ 2)
  have hq_nn : 0 ≤ q := div_nonneg (binaryKL_one_sub_real_pos hα).le (by positivity)
  rw [show (m : ℝ) * ((1 - α) * Real.log ((1 - α) / α) +
      α * Real.log (α / (1 - α))) / (2 * Δ ^ 2) = ∑ _j : Fin m, q by simp [q, mul_div_assoc],
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hq_nn),
    P.expectedStoppingTime_eq_sum_expectedCoordSamples s]
  exact Finset.sum_le_sum fun j _ ↦ expectedCoordSamples_ge_of_isUniformAlphaCorrect hΔ hα P hP s j

/-- Information lower bound `C_m^{post}(α, Δ) ≥ m kl(1 - α, α) / (2 Δ^2)`. -/
theorem postSampleComplexity_ge_kl {m : ℕ} {Δ α : ℝ} (hΔ : 0 < Δ)
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ENNReal.ofReal ((m : ℝ) * ((1 - α) * Real.log ((1 - α) / α) +
      α * Real.log (α / (1 - α))) / (2 * Δ ^ 2)) ≤ postSampleComplexity m α Δ := by
  refine le_postSampleComplexity fun P hP ↦ ?_
  let c : ℝ≥0∞ := ENNReal.ofReal ((m : ℝ) * ((1 - α) * Real.log ((1 - α) / α) +
    α * Real.log (α / (1 - α))) / (2 * Δ ^ 2))
  have hc_sum : (2 ^ m : ℝ≥0∞) * c ≤ ∑ s : Fin m → Bool, P.expectedStoppingTime s := by
    calc (2 ^ m : ℝ≥0∞) * c = ∑ _s : Fin m → Bool, c := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ ∑ s : Fin m → Bool, P.expectedStoppingTime s :=
          Finset.sum_le_sum fun s _ ↦ expectedStoppingTime_ge_of_isUniformAlphaCorrect hΔ hα P hP s
  rw [symAvgSampleSize_eq,
    ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)), mul_comm]
  exact hc_sum

/-! ### Real-valued (`.toReal`) information lower bounds and concrete witness -/

/-- Real-valued one-coordinate information lower bound under `s`. -/
theorem toReal_expectedSampleSize_ge_of_isAlphaCorrect {Δ α : ℝ} (hΔ : 0 < Δ)
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (T : OneCoordSeqTest.{u} Δ) (hT : T.IsAlphaCorrect α)
    (s : Bool) (hfin : T.expectedSampleSize s ≠ ⊤) : ((1 - α) * Real.log ((1 - α) / α) +
      α * Real.log (α / (1 - α))) / (2 * Δ ^ 2) ≤ (T.expectedSampleSize s).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp (expectedSampleSize_ge_of_isAlphaCorrect hΔ hα T hT s)

/-- Real-valued one-coordinate information lower bound under `s = +1` (`true`). -/
theorem toReal_expectedSampleSize_true_ge_of_isAlphaCorrect {Δ α : ℝ} (hΔ : 0 < Δ)
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (T : OneCoordSeqTest.{u} Δ) (hT : T.IsAlphaCorrect α)
    (hfin : T.expectedSampleSize true ≠ ⊤) : ((1 - α) * Real.log ((1 - α) / α) +
      α * Real.log (α / (1 - α))) / (2 * Δ ^ 2) ≤ (T.expectedSampleSize true).toReal :=
  toReal_expectedSampleSize_ge_of_isAlphaCorrect hΔ hα T hT true hfin

/-- Real-valued one-coordinate information lower bound under `s = -1` (`false`). -/
theorem toReal_expectedSampleSize_false_ge_of_isAlphaCorrect {Δ α : ℝ} (hΔ : 0 < Δ)
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (T : OneCoordSeqTest.{u} Δ) (hT : T.IsAlphaCorrect α)
    (hfin : T.expectedSampleSize false ≠ ⊤) : ((1 - α) * Real.log ((1 - α) / α) +
      α * Real.log (α / (1 - α))) / (2 * Δ ^ 2) ≤ (T.expectedSampleSize false).toReal :=
  toReal_expectedSampleSize_ge_of_isAlphaCorrect hΔ hα T hT false hfin

/-- Real-valued information lower bound on `C_1(α, Δ)`. -/
theorem toReal_oneCoordSampleComplexity_ge_kl {Δ α : ℝ} (hΔ : 0 < Δ)
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) : ((1 - α) * Real.log ((1 - α) / α) +
      α * Real.log (α / (1 - α))) / (2 * Δ ^ 2) ≤ (oneCoordSampleComplexity α Δ).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal (oneCoordSampleComplexity_ne_top hΔ hα)).mp
    (oneCoordSampleComplexity_ge_kl hΔ hα)

/-- Real-valued per-coordinate information lower bound on `E_s[N_j(τ)]`. -/
theorem toReal_expectedCoordSamples_ge_of_isUniformAlphaCorrect {m : ℕ} {Δ α : ℝ} (hΔ : 0 < Δ)
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (P : MultiCoordSeqProc.{u} m Δ)
    (hP : P.IsUniformAlphaCorrect α) (s : Fin m → Bool) (j : Fin m)
    (hfin : P.expectedCoordSamples j s ≠ ⊤) : ((1 - α) * Real.log ((1 - α) / α) +
      α * Real.log (α / (1 - α))) / (2 * Δ ^ 2) ≤ (P.expectedCoordSamples j s).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp
    (expectedCoordSamples_ge_of_isUniformAlphaCorrect hΔ hα P hP s j)

/-- Real-valued total stopping-time information lower bound on `E_s[τ]`. -/
theorem toReal_expectedStoppingTime_ge_of_isUniformAlphaCorrect {m : ℕ} {Δ α : ℝ} (hΔ : 0 < Δ)
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (P : MultiCoordSeqProc.{u} m Δ)
    (hP : P.IsUniformAlphaCorrect α) (s : Fin m → Bool) (hfin : P.expectedStoppingTime s ≠ ⊤) :
    (m : ℝ) * ((1 - α) * Real.log ((1 - α) / α) + α * Real.log (α / (1 - α))) / (2 * Δ ^ 2) ≤
      (P.expectedStoppingTime s).toReal := (ENNReal.ofReal_le_iff_le_toReal hfin).mp
  (expectedStoppingTime_ge_of_isUniformAlphaCorrect hΔ hα P hP s)

/-- Concrete positive lower-bound witness on `fixedSampleOneCoordTest 4 1`. -/
theorem fixedSampleOneCoordTest_kl_lower_bound_witness :
    0 < ((1 - (1 / 4 : ℝ)) * Real.log ((1 - (1 / 4 : ℝ)) / (1 / 4)) +
      (1 / 4 : ℝ) * Real.log ((1 / 4 : ℝ) / (1 - (1 / 4)))) / (2 * (1 : ℝ) ^ 2) ∧
    ((1 - (1 / 4 : ℝ)) * Real.log ((1 - (1 / 4 : ℝ)) / (1 / 4)) +
      (1 / 4 : ℝ) * Real.log ((1 / 4 : ℝ) / (1 - (1 / 4)))) / (2 * (1 : ℝ) ^ 2) ≤
      ((fixedSampleOneCoordTest.{0} 4 1).expectedSampleSize true).toReal := by
  have hα : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hfin : (fixedSampleOneCoordTest.{0} 4 1).expectedSampleSize true ≠ ⊤ := by
    rw [fixedSampleOneCoordTest_expectedSampleSize]; exact ENNReal.natCast_ne_top 4
  exact ⟨div_pos (binaryKL_one_sub_real_pos hα) (by norm_num),
    toReal_expectedSampleSize_true_ge_of_isAlphaCorrect zero_lt_one hα
      (fixedSampleOneCoordTest.{0} 4 1)
      (fixedSampleOneCoordTest_isAlphaCorrect (by norm_num) zero_lt_one (by norm_num)) hfin⟩

end Papers.arxiv_2609_05286
