module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Bi, Michèle Wigger, "Necessity of
   Cooperative Transmissions for Wireless MapReduce", arXiv:2601.11844 (v1),
   https://arxiv.org/abs/2601.11844. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11844.CoopChannelDefs

import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Cooperative Cut-Set and AWGN Capacity Upper Bounds

Single-block Fano and complex AWGN cut-set converse bounds for `CoopBlockCode` under bounded
fading `IsBoundedFadingLaw`, yielding `BddAbove` for `achievableCoopRates`, `sdof K r μ ≤ K`,
and `Filter.IsBoundedUnder` for the SDoF ratio.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_11844

open MeasureTheory ProbabilityTheory InformationTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal BigOperators ComplexOrder

/-! ### 1. Complex AWGN Relative Entropy Upper Bounds -/

private def complexNoiseRef (v : ℝ) : Measure ℂ :=
  (properComplexGaussianMeasure (0 : Unit → ℂ)
    (((1 + v : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ))).map
    (MeasurableEquiv.funUnique Unit ℂ)

private lemma isProbabilityMeasure_map_of_meas {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β}
    (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma isProbabilityMeasure_complexNoiseRef (v : ℝ) :
    IsProbabilityMeasure (complexNoiseRef v) := by
  unfold complexNoiseRef
  exact isProbabilityMeasure_map_of_meas _ (MeasurableEquiv.funUnique Unit ℂ).measurable

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma klDiv_map_add_stdComplexGaussian_complexNoiseRef (z₀ : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    klDiv (stdComplexGaussian.map (fun z ↦ z₀ + z)) (complexNoiseRef v) =
      ENNReal.ofReal (Real.log (1 + v) - 1 + 1 / (1 + v) + ‖z₀‖ ^ 2 / (1 + v)) := by
  let e1 : ℂ ≃ᵐ (Unit → ℂ) := (MeasurableEquiv.funUnique Unit ℂ).symm
  let e2 : (Unit → ℂ) ≃ᵐ EuclideanSpace ℝ (Unit ⊕ Unit) :=
    (complexToRealEuclidean Unit).toHomeomorph.toMeasurableEquiv
  let e : ℂ ≃ᵐ EuclideanSpace ℝ (Unit ⊕ Unit) := e1.trans e2
  have h1 : (stdComplexGaussian.map (fun z ↦ z₀ + z)).map e =
      multivariateGaussian (complexToRealEuclidean Unit (fun _ : Unit ↦ z₀))
        (complexGaussianRealCovariance (1 : Matrix Unit Unit ℂ)) := by
    have hcomp :
        (fun x : Unit → ℂ ↦ e1 (z₀ + MeasurableEquiv.funUnique Unit ℂ x)) =
          fun x ↦ Matrix.mulVec (1 : Matrix Unit Unit ℂ) x + (fun _ : Unit ↦ z₀) := by
      ext x u
      simp [e1, Matrix.one_mulVec, add_comm]
    have hstep1 :
        ((properComplexGaussianMeasure (0 : Unit → ℂ) (1 : Matrix Unit Unit ℂ)).map
          (MeasurableEquiv.funUnique Unit ℂ)).map (fun z ↦ z₀ + z) =
          (properComplexGaussianMeasure (0 : Unit → ℂ) (1 : Matrix Unit Unit ℂ)).map
            (fun x ↦ z₀ + MeasurableEquiv.funUnique Unit ℂ x) := by
      rw [Measure.map_map (by fun_prop) (MeasurableEquiv.funUnique Unit ℂ).measurable]
      rfl
    have hstep2 :
        ((properComplexGaussianMeasure (0 : Unit → ℂ) (1 : Matrix Unit Unit ℂ)).map
          (fun x ↦ z₀ + MeasurableEquiv.funUnique Unit ℂ x)).map e1 =
          properComplexGaussianMeasure (fun _ : Unit ↦ z₀) (1 : Matrix Unit Unit ℂ) := by
      rw [Measure.map_map e1.measurable (by fun_prop)]
      change (properComplexGaussianMeasure (0 : Unit → ℂ) (1 : Matrix Unit Unit ℂ)).map
        (fun x ↦ e1 (z₀ + MeasurableEquiv.funUnique Unit ℂ x)) = _
      rw [hcomp]
      simpa using map_affine_properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.PosDef.one (n := Unit) (R := ℂ)).posSemidef (1 : Matrix Unit Unit ℂ)
        (fun _ : Unit ↦ z₀)
    have hstep3 :
        ((stdComplexGaussian.map (fun z ↦ z₀ + z)).map e1).map e2 =
          multivariateGaussian (complexToRealEuclidean Unit (fun _ : Unit ↦ z₀))
            (complexGaussianRealCovariance (1 : Matrix Unit Unit ℂ)) := by
      rw [stdComplexGaussian_def, hstep1, hstep2]
      exact map_complexToRealEuclidean_properComplexGaussianMeasure (fun _ : Unit ↦ z₀)
        (1 : Matrix Unit Unit ℂ)
    rw [Measure.map_map e2.measurable e1.measurable] at hstep3
    exact hstep3
  have h2 : (complexNoiseRef v).map e =
      multivariateGaussian 0
        (complexGaussianRealCovariance (((1 + v : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ))) := by
    have hecomp : ((complexNoiseRef v).map e1).map e2 = (complexNoiseRef v).map e := by
      rw [Measure.map_map e2.measurable e1.measurable]
      rfl
    rw [← hecomp, complexNoiseRef, MeasurableEquiv.map_symm_map]
    change (properComplexGaussianMeasure (0 : Unit → ℂ)
        (((1 + v : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ))).map (complexToRealEuclidean Unit) = _
    rw [map_complexToRealEuclidean_properComplexGaussianMeasure]
    simp
  have hS1_eq : complexGaussianRealCovariance (1 : Matrix Unit Unit ℂ) =
      (2⁻¹ : ℝ) • (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ) := by
    ext i j
    cases i <;> cases j <;> simp
  have hS2_eq :
      complexGaussianRealCovariance (((1 + v : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ)) =
        (((1 + v) / 2 : ℝ)) • (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ) := by
    ext i j
    cases i <;> cases j <;> simp
  have h1v : 0 < 1 + v := by linarith
  have hS1 : (complexGaussianRealCovariance (1 : Matrix Unit Unit ℂ)).PosDef := by
    rw [hS1_eq]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hS2 :
      (complexGaussianRealCovariance (((1 + v : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ))).PosDef := by
    rw [hS2_eq]
    exact Matrix.PosDef.one.smul (by linarith)
  let _ : IsProbabilityMeasure (stdComplexGaussian.map (fun z ↦ z₀ + z)) :=
    isProbabilityMeasure_map_of_meas _ (by fun_prop)
  let _ : IsProbabilityMeasure (complexNoiseRef v) := isProbabilityMeasure_complexNoiseRef v
  rw [← klDiv_map_measurableEquiv _ _ e, h1, h2, klDiv_multivariateGaussian _ _ hS1 hS2]
  congr 1
  have hcard : (Fintype.card (Unit ⊕ Unit) : ℝ) = 2 := by
    simp [Fintype.card_sum]
  have hdet1 : (complexGaussianRealCovariance (1 : Matrix Unit Unit ℂ)).det = (2⁻¹ : ℝ) ^ 2 := by
    rw [hS1_eq, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_sum, Fintype.card_unique]
  have hdet2 :
      (complexGaussianRealCovariance (((1 + v : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ))).det =
        ((1 + v) / 2 : ℝ) ^ 2 := by
    rw [hS2_eq, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_sum, Fintype.card_unique]
  have hS2_inv :
      (complexGaussianRealCovariance (((1 + v : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ)))⁻¹ =
        ((2 / (1 + v) : ℝ)) • (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ) := by
    rw [hS2_eq]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    have hmul : ((1 + v) / 2) * (2 / (1 + v)) = 1 := by field_simp [h1v.ne']
    rw [hmul, one_smul]
  have htr :
      ((complexGaussianRealCovariance (((1 + v : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ)))⁻¹ *
        complexGaussianRealCovariance (1 : Matrix Unit Unit ℂ)).trace = 2 / (1 + v) := by
    rw [hS2_inv, hS1_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_sum]
    norm_num
    ring
  have hquad :
      inner ℝ ((0 : EuclideanSpace ℝ (Unit ⊕ Unit)) -
          complexToRealEuclidean Unit (fun _ : Unit ↦ z₀))
        ((Matrix.toEuclideanLin (complexGaussianRealCovariance
          (((1 + v : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ)))⁻¹)
          ((0 : EuclideanSpace ℝ (Unit ⊕ Unit)) -
            complexToRealEuclidean Unit (fun _ : Unit ↦ z₀))) =
        (2 / (1 + v)) * ‖z₀‖ ^ 2 := by
    have hlin : ∀ x : EuclideanSpace ℝ (Unit ⊕ Unit),
        (Matrix.toEuclideanLin (complexGaussianRealCovariance
          (((1 + v : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ)))⁻¹) x =
          ((2 / (1 + v) : ℝ)) • x := fun x ↦ by
      rw [hS2_inv, map_smul, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
      rfl
    rw [zero_sub, hlin, smul_neg, inner_neg_left, inner_neg_right, neg_neg, inner_smul_right,
      inner_complexToRealEuclidean]
    simp only [dotProduct, Fintype.sum_unique, Pi.star_apply, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hlog : Real.log (((1 + v) / 2 : ℝ) ^ 2 / (2⁻¹ : ℝ) ^ 2) = 2 * Real.log (1 + v) := by
    have hdiv : ((1 + v) / 2 : ℝ) ^ 2 / (2⁻¹ : ℝ) ^ 2 = (1 + v) ^ 2 := by ring
    rw [hdiv, Real.log_pow]
    ring
  rw [hdet1, hdet2, hcard, htr, hquad, hlog]
  ring

private def noiseVecMeasure (n : ℕ) : Measure (Fin n → ℂ) :=
  Measure.pi (fun _ : Fin n ↦ stdComplexGaussian)

private lemma isProbabilityMeasure_noiseVecMeasure (n : ℕ) :
    IsProbabilityMeasure (noiseVecMeasure n) := by
  unfold noiseVecMeasure
  infer_instance

private def refVecMeasure {n : ℕ} (v : Fin n → ℝ) : Measure (Fin n → ℂ) :=
  Measure.pi (fun t : Fin n ↦ complexNoiseRef (v t))

private lemma isProbabilityMeasure_refVecMeasure {n : ℕ} (v : Fin n → ℝ) :
    IsProbabilityMeasure (refVecMeasure v) := by
  let _ : ∀ t, IsProbabilityMeasure (complexNoiseRef (v t)) := fun t ↦
    isProbabilityMeasure_complexNoiseRef (v t)
  unfold refVecMeasure
  infer_instance

private lemma map_add_noiseVecMeasure {n : ℕ} (m₀ : Fin n → ℂ) :
    (noiseVecMeasure n).map (fun z t ↦ m₀ t + z t) =
      Measure.pi (fun t : Fin n ↦ stdComplexGaussian.map (fun z ↦ m₀ t + z)) := by
  let _ : IsProbabilityMeasure (noiseVecMeasure n) := isProbabilityMeasure_noiseVecMeasure n
  let _ : ∀ t : Fin n, IsProbabilityMeasure (stdComplexGaussian.map (fun z ↦ m₀ t + z)) :=
    fun t ↦ isProbabilityMeasure_map_of_meas _ (by fun_prop)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  have hpre : (fun z : Fin n → ℂ ↦ fun t ↦ m₀ t + z t) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun t ↦ (fun z ↦ m₀ t + z) ⁻¹' s t) := by
    ext z
    simp [Set.mem_pi]
  rw [hpre, noiseVecMeasure, Measure.pi_pi]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [Measure.map_apply (by fun_prop) (hs t)]

private lemma klDiv_map_add_noiseVecMeasure {n : ℕ} (m₀ : Fin n → ℂ) {v : Fin n → ℝ}
    (hv : ∀ t, 0 ≤ v t) :
    klDiv ((noiseVecMeasure n).map (fun z t ↦ m₀ t + z t)) (refVecMeasure v) =
      ∑ t : Fin n, ENNReal.ofReal
        (Real.log (1 + v t) - 1 + 1 / (1 + v t) + ‖m₀ t‖ ^ 2 / (1 + v t)) := by
  let _ : ∀ t : Fin n, IsProbabilityMeasure (stdComplexGaussian.map (fun z ↦ m₀ t + z)) :=
    fun t ↦ isProbabilityMeasure_map_of_meas _ (by fun_prop)
  let _ : ∀ t : Fin n, IsProbabilityMeasure (complexNoiseRef (v t)) :=
    fun t ↦ isProbabilityMeasure_complexNoiseRef (v t)
  rw [map_add_noiseVecMeasure, refVecMeasure, klDiv_pi_eq_multiInfo_add_sum, multiInfo_pi,
    zero_add]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have heval :
      (Measure.pi fun i : Fin n ↦ stdComplexGaussian.map (fun z ↦ m₀ i + z)).map
          (Function.eval t) =
        stdComplexGaussian.map (fun z ↦ m₀ t + z) :=
    (measurePreserving_eval (fun i : Fin n ↦ stdComplexGaussian.map (fun z ↦ m₀ i + z)) t).map_eq
  rw [heval, klDiv_map_add_stdComplexGaussian_complexNoiseRef (m₀ t) (hv t)]

/-! ### 2. Bounded-Fading Mean Power & Helpers -/

private lemma integrable_sum_of_forall {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hsub : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        ext ω
        exact Finset.sum_insert ha
      rw [hsub]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_of_forall {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hsub : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        ext ω
        exact Finset.sum_insert ha
      rw [hsub, integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_sum_of_forall fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma ae_norm_sq_complexFading_le {H_max : ℕ} {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) :
    ∀ᵐ z ∂complexFadingMeasure μ, ‖z‖ ^ 2 ≤ 2 * (H_max : ℝ) ^ 2 := by
  let _ : IsProbabilityMeasure μ := hμ.isProb
  let I : Set ℝ := Set.Icc (-(H_max : ℝ)) (H_max : ℝ)
  have hprod_null : (μ.prod μ) (I ×ˢ I)ᶜ = 0 := by
    have hsub : (I ×ˢ I)ᶜ ⊆ (Iᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Iᶜ) := by
      rintro ⟨x, y⟩ hxy
      simp only [Set.mem_compl_iff, Set.mem_prod, not_and] at hxy
      by_cases hx : x ∈ I
      · exact Or.inr ⟨Set.mem_univ x, hxy hx⟩
      · exact Or.inl ⟨hx, Set.mem_univ y⟩
    have h1 : (μ.prod μ) (Iᶜ ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod, hμ.support_subset, zero_mul]
    have h2 : (μ.prod μ) (Set.univ ×ˢ Iᶜ) = 0 := by
      rw [Measure.prod_prod, hμ.support_subset, mul_zero]
    exact measure_mono_null hsub (measure_union_null h1 h2)
  have hprod_ae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p ∈ I ×ˢ I := ae_iff.mpr hprod_null
  rw [complexFadingMeasure_def,
    ae_map_iff Complex.equivRealProdCLM.symm.toHomeomorph.toMeasurableEquiv.measurable.aemeasurable
      (measurableSet_le (by fun_prop) measurable_const)]
  filter_upwards [hprod_ae] with p hp
  have hre : (Complex.equivRealProdCLM.symm.toHomeomorph.toMeasurableEquiv p).re = p.1 := rfl
  have him : (Complex.equivRealProdCLM.symm.toHomeomorph.toMeasurableEquiv p).im = p.2 := rfl
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  have hre_sq : p.1 ^ 2 ≤ (H_max : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hp.1) 2
  have him_sq : p.2 ^ 2 ≤ (H_max : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hp.2) 2
  linarith

private lemma ae_norm_sq_channelFading_le (K n : ℕ) {H_max : ℕ} {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) :
    ∀ᵐ H ∂channelFadingMeasure K n μ,
      ∀ (t : Fin n) (p : OffDiagPair K), ‖H t p‖ ^ 2 ≤ 2 * (H_max : ℝ) ^ 2 := by
  let _ : IsProbabilityMeasure μ := hμ.isProb
  let _ : IsProbabilityMeasure (complexFadingMeasure μ) :=
    isProbabilityMeasure_complexFadingMeasure
  let _ : ∀ t : Fin n, IsProbabilityMeasure (Measure.pi fun _ : OffDiagPair K ↦
      complexFadingMeasure μ) := fun _ ↦ inferInstance
  rw [channelFadingMeasure_def, ae_all_iff]
  intro t
  have h1 : ∀ᵐ f ∂Measure.pi (fun _ : OffDiagPair K ↦ complexFadingMeasure μ),
      ∀ p : OffDiagPair K, ‖f p‖ ^ 2 ≤ 2 * (H_max : ℝ) ^ 2 := by
    rw [ae_all_iff]
    intro p
    exact (measurePreserving_eval (fun _ : OffDiagPair K ↦ complexFadingMeasure μ)
      p).quasiMeasurePreserving.ae (ae_norm_sq_complexFading_le hμ)
  exact (measurePreserving_eval
    (fun _ : Fin n ↦ Measure.pi fun _ : OffDiagPair K ↦ complexFadingMeasure μ)
    t).quasiMeasurePreserving.ae h1

private def coopRxMean {K r n : ℕ} {L : CoopMsgIdx K r → ℕ}
    (code : CoopBlockCode K r n L) (k : Fin K)
    (msg : ∀ m : CoopMsgIdx K r, Fin (L m)) (H : ChannelRealization K n) (t : Fin n) : ℂ :=
  ∑ k' : {k' : Fin K // k' ≠ k},
    H t ⟨(k, k'.1), k'.2.symm⟩ * code.enc k'.1 (fun m ↦ msg m.1) H t

private lemma measurable_from_prod_countable {α β γ : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSpace γ]
    (f : α → β → γ) (hf : ∀ a, Measurable (f a)) :
    Measurable (fun p : α × β ↦ f p.1 p.2) := by
  intro s hs
  have hpre : (fun p : α × β ↦ f p.1 p.2) ⁻¹' s =
      ⋃ a : α, ({a} : Set α) ×ˢ ((f a) ⁻¹' s) := by
    ext ⟨a, b⟩
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun a ↦ (measurableSet_singleton a).prod (hf a hs)

private lemma measurable_coopRxMean {K r n : ℕ} {L : CoopMsgIdx K r → ℕ}
    (code : CoopBlockCode K r n L) (k : Fin K) :
    Measurable (fun p : (∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n ↦
      coopRxMean code k p.1 p.2) := by
  refine Measurable.of_eval fun t ↦ Finset.measurable_sum _ fun k' _ ↦ ?_
  have hH : Measurable (fun p : (∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n ↦
      p.2 t ⟨(k, k'.1), k'.2.symm⟩) := by
    fun_prop
  have henc : Measurable (fun p : (∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n ↦
      code.enc k'.1 (fun m ↦ p.1 m.1) p.2 t) :=
    measurable_from_prod_countable
      (fun (msg : ∀ m : CoopMsgIdx K r, Fin (L m)) (H : ChannelRealization K n) ↦
        code.enc k'.1 (fun m ↦ msg m.1) H t)
      fun msg ↦ (measurable_pi_apply t).comp (code.measurable_enc k'.1 _)
  exact hH.mul henc

private lemma coopRxMean_norm_sq_ae_le {K r n H_max : ℕ} {L : CoopMsgIdx K r → ℕ}
    (hL : ∀ m, 1 ≤ L m) {μ : Measure ℝ} (hμ : IsBoundedFadingLaw H_max μ)
    (code : CoopBlockCode K r n L) (k : Fin K) (t : Fin n) :
    ∀ᵐ ω ∂coopSampleMeasure n L hL μ,
      ‖coopRxMean code k ω.1 ω.2.1 t‖ ^ 2 ≤
        2 * ((K - 1 : ℕ) : ℝ) * (H_max : ℝ) ^ 2 *
          ∑ k' : {k' : Fin K // k' ≠ k}, ‖code.txSignal ω k'.1 t‖ ^ 2 := by
  let _ : IsProbabilityMeasure μ := hμ.isProb
  let _ : IsProbabilityMeasure (coopSampleMeasure n L hL μ) :=
    isProbabilityMeasure_coopSampleMeasure n L hL
  have hH_ae : ∀ᵐ ω ∂coopSampleMeasure n L hL μ,
      ∀ (t' : Fin n) (p : OffDiagPair K), ‖ω.2.1 t' p‖ ^ 2 ≤ 2 * (H_max : ℝ) ^ 2 := by
    rw [coopSampleMeasure_def]
    exact Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_norm_sq_channelFading_le K n hμ))
  filter_upwards [hH_ae] with ω hH
  have h1 : ‖coopRxMean code k ω.1 ω.2.1 t‖ ≤
      ∑ k' : {k' : Fin K // k' ≠ k},
        ‖ω.2.1 t (⟨(k, k'.1), k'.2.symm⟩ : OffDiagPair K) * code.txSignal ω k'.1 t‖ := by
    have hsum := norm_sum_le (Finset.univ : Finset {k' : Fin K // k' ≠ k})
      (fun k' ↦ ω.2.1 t (⟨(k, k'.1), k'.2.symm⟩ : OffDiagPair K) *
        code.enc k'.1 (fun m ↦ ω.1 m.1) ω.2.1 t)
    simpa [coopRxMean, CoopBlockCode.txSignal_apply] using hsum
  have h2 : ‖coopRxMean code k ω.1 ω.2.1 t‖ ^ 2 ≤
      (∑ k' : {k' : Fin K // k' ≠ k},
        ‖ω.2.1 t (⟨(k, k'.1), k'.2.symm⟩ : OffDiagPair K) * code.txSignal ω k'.1 t‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hcard : (Finset.univ : Finset {k' : Fin K // k' ≠ k}).card = K - 1 := by
    rw [Finset.card_univ, Fintype.card_subtype_compl]
    simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (s := (Finset.univ : Finset {k' : Fin K // k' ≠ k}))
    (f := fun k' ↦
      ‖ω.2.1 t (⟨(k, k'.1), k'.2.symm⟩ : OffDiagPair K) * code.txSignal ω k'.1 t‖)
    (g := fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, hcard, nsmul_eq_mul] at hcs
  have h4 :
      (∑ k' : {k' : Fin K // k' ≠ k},
        ‖ω.2.1 t (⟨(k, k'.1), k'.2.symm⟩ : OffDiagPair K) * code.txSignal ω k'.1 t‖ ^ 2) ≤
        2 * (H_max : ℝ) ^ 2 * ∑ k' : {k' : Fin K // k' ≠ k}, ‖code.txSignal ω k'.1 t‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k' _ ↦ ?_
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (hH t ⟨(k, k'.1), k'.2.symm⟩) (sq_nonneg _)
  calc
    ‖coopRxMean code k ω.1 ω.2.1 t‖ ^ 2
        ≤ (∑ k' : {k' : Fin K // k' ≠ k},
            ‖ω.2.1 t (⟨(k, k'.1), k'.2.symm⟩ : OffDiagPair K) * code.txSignal ω k'.1 t‖ ^ 2) *
            ((K - 1 : ℕ) : ℝ) := h2.trans hcs
    _ = ((K - 1 : ℕ) : ℝ) * ∑ k' : {k' : Fin K // k' ≠ k},
            ‖ω.2.1 t (⟨(k, k'.1), k'.2.symm⟩ : OffDiagPair K) * code.txSignal ω k'.1 t‖ ^ 2 :=
          mul_comm _ _
    _ ≤ ((K - 1 : ℕ) : ℝ) *
          (2 * (H_max : ℝ) ^ 2 * ∑ k' : {k' : Fin K // k' ≠ k}, ‖code.txSignal ω k'.1 t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
    _ = 2 * ((K - 1 : ℕ) : ℝ) * (H_max : ℝ) ^ 2 *
          ∑ k' : {k' : Fin K // k' ≠ k}, ‖code.txSignal ω k'.1 t‖ ^ 2 := by ring

private lemma integrable_coopRxMean_norm_sq {K r n H_max : ℕ} {L : CoopMsgIdx K r → ℕ}
    (hL : ∀ m, 1 ≤ L m) {μ : Measure ℝ} (hμ : IsBoundedFadingLaw H_max μ) {P : ℝ}
    (code : CoopBlockCode K r n L) (hPow : code.SatisfiesPower hL μ P) (k : Fin K) (t : Fin n) :
    Integrable (fun ω ↦ ‖coopRxMean code k ω.1 ω.2.1 t‖ ^ 2) (coopSampleMeasure n L hL μ) := by
  have hP := (code.satisfiesPower_iff hL μ P).mp hPow
  have hint :
      Integrable (fun ω ↦ 2 * ((K - 1 : ℕ) : ℝ) * (H_max : ℝ) ^ 2 *
          ∑ k' : {k' : Fin K // k' ≠ k}, ‖code.txSignal ω k'.1 t‖ ^ 2)
        (coopSampleMeasure n L hL μ) :=
    Integrable.const_mul (integrable_sum_of_forall fun k' _ ↦ hP.2.1 k'.1 t) _
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖coopRxMean code k ω.1 ω.2.1 t‖ ^ 2)
      (coopSampleMeasure n L hL μ) := by
    have hm : Measurable (fun ω : (∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n ×
        (Fin n → Fin K → ℂ) ↦ ‖coopRxMean code k ω.1 ω.2.1 t‖ ^ 2) :=
      ((continuous_pow 2).comp continuous_norm).measurable.comp
        ((measurable_pi_apply t).comp
          ((measurable_coopRxMean code k).comp
            (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))
    exact hm.aestronglyMeasurable
  refine hint.mono' hmeas ?_
  filter_upwards [coopRxMean_norm_sq_ae_le hL hμ code k t] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hω

private lemma sum_integral_coopRxMean_norm_sq_le {K r n H_max : ℕ} {L : CoopMsgIdx K r → ℕ}
    (hL : ∀ m, 1 ≤ L m) {μ : Measure ℝ} (hμ : IsBoundedFadingLaw H_max μ) {P : ℝ}
    (code : CoopBlockCode K r n L) (hPow : code.SatisfiesPower hL μ P) (k : Fin K) :
    (∑ t : Fin n, ∫ ω, ‖coopRxMean code k ω.1 ω.2.1 t‖ ^ 2 ∂coopSampleMeasure n L hL μ) ≤
      2 * ((K - 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) * P * (H_max : ℝ) ^ 2 := by
  have hP := (code.satisfiesPower_iff hL μ P).mp hPow
  have hstep1 :
      (∑ t : Fin n, ∫ ω, ‖coopRxMean code k ω.1 ω.2.1 t‖ ^ 2 ∂coopSampleMeasure n L hL μ) ≤
        ∑ t : Fin n, ∫ ω, (2 * ((K - 1 : ℕ) : ℝ) * (H_max : ℝ) ^ 2 *
          ∑ k' : {k' : Fin K // k' ≠ k}, ‖code.txSignal ω k'.1 t‖ ^ 2)
          ∂coopSampleMeasure n L hL μ := by
    refine Finset.sum_le_sum fun t _ ↦ integral_mono_ae
      (integrable_coopRxMean_norm_sq hL hμ code hPow k t) ?_
      (coopRxMean_norm_sq_ae_le hL hμ code k t)
    exact Integrable.const_mul (integrable_sum_of_forall fun k' _ ↦ hP.2.1 k'.1 t) _
  have hstep2 :
      (∑ t : Fin n, ∫ ω, (2 * ((K - 1 : ℕ) : ℝ) * (H_max : ℝ) ^ 2 *
          ∑ k' : {k' : Fin K // k' ≠ k}, ‖code.txSignal ω k'.1 t‖ ^ 2)
          ∂coopSampleMeasure n L hL μ) =
        2 * ((K - 1 : ℕ) : ℝ) * (H_max : ℝ) ^ 2 *
          ∑ k' : {k' : Fin K // k' ≠ k},
            ∑ t : Fin n, ∫ ω, ‖code.txSignal ω k'.1 t‖ ^ 2 ∂coopSampleMeasure n L hL μ := by
    simp_rw [integral_const_mul, ← Finset.mul_sum]
    congr 1
    have hintsum : ∀ t : Fin n,
        ∫ ω, (∑ k' : {k' : Fin K // k' ≠ k}, ‖code.txSignal ω k'.1 t‖ ^ 2)
            ∂coopSampleMeasure n L hL μ =
          ∑ k' : {k' : Fin K // k' ≠ k},
            ∫ ω, ‖code.txSignal ω k'.1 t‖ ^ 2 ∂coopSampleMeasure n L hL μ :=
      fun t ↦ integral_sum_of_forall fun k' _ ↦ hP.2.1 k'.1 t
    simp_rw [hintsum]
    exact Finset.sum_comm
  have hstep3 :
      (∑ k' : {k' : Fin K // k' ≠ k},
          ∑ t : Fin n, ∫ ω, ‖code.txSignal ω k'.1 t‖ ^ 2 ∂coopSampleMeasure n L hL μ) ≤
        ((K - 1 : ℕ) : ℝ) * ((n : ℝ) * P) := by
    have hcard : (Finset.univ : Finset {k' : Fin K // k' ≠ k}).card = K - 1 := by
      rw [Finset.card_univ, Fintype.card_subtype_compl]
      simp
    calc
      (∑ k' : {k' : Fin K // k' ≠ k},
          ∑ t : Fin n, ∫ ω, ‖code.txSignal ω k'.1 t‖ ^ 2 ∂coopSampleMeasure n L hL μ)
          ≤ ∑ _k' : {k' : Fin K // k' ≠ k}, (n : ℝ) * P :=
            Finset.sum_le_sum fun k' _ ↦ hP.2.2 k'.1
      _ = ((K - 1 : ℕ) : ℝ) * ((n : ℝ) * P) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
  calc
    (∑ t : Fin n, ∫ ω, ‖coopRxMean code k ω.1 ω.2.1 t‖ ^ 2 ∂coopSampleMeasure n L hL μ)
        ≤ 2 * ((K - 1 : ℕ) : ℝ) * (H_max : ℝ) ^ 2 *
            ∑ k' : {k' : Fin K // k' ≠ k},
              ∑ t : Fin n, ∫ ω, ‖code.txSignal ω k'.1 t‖ ^ 2 ∂coopSampleMeasure n L hL μ :=
          hstep1.trans_eq hstep2
    _ ≤ 2 * ((K - 1 : ℕ) : ℝ) * (H_max : ℝ) ^ 2 * (((K - 1 : ℕ) : ℝ) * ((n : ℝ) * P)) :=
          mul_le_mul_of_nonneg_left hstep3 (by positivity)
    _ = 2 * ((K - 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) * P * (H_max : ℝ) ^ 2 := by ring

/-! ### 3. Single-Block Mutual Information AWGN & Fano Bounds -/

private lemma sum_real_log_one_add_le {n : ℕ} {v : Fin n → ℝ} (hv : ∀ t, 0 ≤ v t) {V : ℝ}
    (hV : 0 ≤ V) (hsum : (∑ t : Fin n, v t) ≤ (n : ℝ) * V) :
    (∑ t : Fin n, Real.log (1 + v t)) ≤ (n : ℝ) * Real.log (1 + V) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hpos : 0 < 1 + V := by linarith
    have hpt : ∀ t : Fin n, Real.log (1 + v t) ≤ Real.log (1 + V) + (v t - V) / (1 + V) := by
      intro t
      have ht : 0 < 1 + v t := by linarith [hv t]
      have hlog := Real.log_le_sub_one_of_pos (div_pos ht hpos)
      rw [Real.log_div ht.ne' hpos.ne'] at hlog
      have hrhs : (1 + v t) / (1 + V) - 1 = (v t - V) / (1 + V) := by
        field_simp [hpos.ne']
        ring
      linarith
    calc
      ∑ t : Fin n, Real.log (1 + v t)
          ≤ ∑ t : Fin n, (Real.log (1 + V) + (v t - V) / (1 + V)) :=
            Finset.sum_le_sum fun t _ ↦ hpt t
      _ = (n : ℝ) * Real.log (1 + V) + ((∑ t : Fin n, v t) - (n : ℝ) * V) / (1 + V) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
              nsmul_eq_mul]
      _ ≤ (n : ℝ) * Real.log (1 + V) + 0 := by
            gcongr
            exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsum) hpos.le
      _ = (n : ℝ) * Real.log (1 + V) := add_zero _

private lemma channelNoiseMeasure_map_coord {K n : ℕ} (k : Fin K) :
    (channelNoiseMeasure K n).map (fun z : Fin n → Fin K → ℂ ↦ fun t ↦ z t k) =
      noiseVecMeasure n := by
  let _ : ∀ t : Fin n, IsProbabilityMeasure (Measure.pi fun _ : Fin K ↦ stdComplexGaussian) :=
    fun _ ↦ inferInstance
  let _ : IsProbabilityMeasure (noiseVecMeasure n) := isProbabilityMeasure_noiseVecMeasure n
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  have hpre : (fun z : Fin n → Fin K → ℂ ↦ fun t ↦ z t k) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun t : Fin n ↦ Function.eval k ⁻¹' s t) := by
    ext z
    simp [Set.mem_pi]
  rw [hpre, channelNoiseMeasure_def, Measure.pi_pi]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [← Measure.map_apply (measurable_pi_apply k) (hs t),
    (measurePreserving_eval (fun _ : Fin K ↦ stdComplexGaussian) k).map_eq]

private lemma prod_map_add_eq_compProd {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]
    [AddCommMonoid E] [MeasurableAdd₂ E] (σ : Measure α) (ν : Measure E)
    [IsProbabilityMeasure σ] [IsProbabilityMeasure ν] {m : α → E} (hm : Measurable m) :
    (σ.prod ν).map (fun p : α × E ↦ (p.1, m p.1 + p.2)) =
      σ ⊗ₘ ((ProbabilityTheory.Kernel.id ×ₖ ProbabilityTheory.Kernel.const E ν).map
        (fun p : E × E ↦ p.1 + p.2)).comap m hm := by
  let κ0 : ProbabilityTheory.Kernel E E :=
    (ProbabilityTheory.Kernel.id ×ₖ ProbabilityTheory.Kernel.const E ν).map
      (fun p : E × E ↦ p.1 + p.2)
  let κ : ProbabilityTheory.Kernel α E := κ0.comap m hm
  have hκ : ∀ x (t : Set E), MeasurableSet t → κ x t = ν ((fun z ↦ m x + z) ⁻¹' t) := by
    intro x t ht
    rw [ProbabilityTheory.Kernel.comap_apply,
      ProbabilityTheory.Kernel.map_apply' _ (by fun_prop) (m x) ht,
      ProbabilityTheory.Kernel.prod_apply' _ _ _ (measurable_add ht)]
    simp only [ProbabilityTheory.Kernel.id_apply, ProbabilityTheory.Kernel.const_apply]
    rw [lintegral_dirac' (m x) (measurable_measure_prodMk_left (measurable_add ht))]
    rfl
  have hf_meas : Measurable (fun p : α × E ↦ (p.1, m p.1 + p.2)) :=
    measurable_fst.prodMk ((hm.comp measurable_fst).add measurable_snd)
  refine (Measure.ext_prod fun {s t} hs ht ↦ ?_).symm
  rw [Measure.compProd_apply_prod hs ht, Measure.map_apply hf_meas (hs.prod ht)]
  have hmeas_set : MeasurableSet ((fun p : α × E ↦ (p.1, m p.1 + p.2)) ⁻¹' (s ×ˢ t)) :=
    hf_meas (hs.prod ht)
  rw [Measure.prod_apply hmeas_set, ← lintegral_indicator hs]
  refine lintegral_congr fun a ↦ ?_
  by_cases has : a ∈ s
  · have hpre : Prod.mk a ⁻¹' ((fun p : α × E ↦ (p.1, m p.1 + p.2)) ⁻¹' (s ×ˢ t)) =
        (fun z ↦ m a + z) ⁻¹' t := by
      ext z
      simp [Set.mem_prod, has]
    rw [Set.indicator_of_mem has, hpre, hκ a t ht]
  · have hpre : Prod.mk a ⁻¹' ((fun p : α × E ↦ (p.1, m p.1 + p.2)) ⁻¹' (s ×ˢ t)) = ∅ := by
      ext z
      simp [Set.mem_prod, has]
    rw [Set.indicator_of_notMem has, hpre, measure_empty]

private lemma mutualInfoRV_receiver_le {K r n H_max : ℕ} {L : CoopMsgIdx K r → ℕ}
    (hL : ∀ m, 1 ≤ L m) {μ : Measure ℝ} (hμ : IsBoundedFadingLaw H_max μ) {P : ℝ}
    (code : CoopBlockCode K r n L) (hPow : code.SatisfiesPower hL μ P) (k : Fin K) :
    mutualInfoRV
      (fun ω : (∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n ×
          (Fin n → Fin K → ℂ) ↦
        (fun m : {m : CoopMsgIdx K r // m.1.1 = k} ↦ ω.1 m.1))
      (fun ω ↦ ((fun m' : {m' : CoopMsgIdx K r // k ∈ m'.1.2} ↦ ω.1 m'.1),
        code.rxSignal ω k, ω.2.1))
      (coopSampleMeasure n L hL μ) ≤
      ENNReal.ofReal
        ((n : ℝ) * Real.log (1 + 2 * ((K - 1 : ℕ) : ℝ) ^ 2 * P * (H_max : ℝ) ^ 2)) := by
  let _ : IsProbabilityMeasure μ := hμ.isProb
  let P0 := coopSampleMeasure n L hL μ
  let _ : IsProbabilityMeasure P0 := isProbabilityMeasure_coopSampleMeasure n L hL
  let _ : IsProbabilityMeasure (coopMsgMeasure L hL) := isProbabilityMeasure_coopMsgMeasure L hL
  let _ : IsProbabilityMeasure (channelFadingMeasure K n μ) :=
    isProbabilityMeasure_channelFadingMeasure K n
  let _ : IsProbabilityMeasure (noiseVecMeasure n) := isProbabilityMeasure_noiseVecMeasure n
  let U : ((∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n × (Fin n → Fin K → ℂ)) →
      (∀ m : {m : CoopMsgIdx K r // m.1.1 = k}, Fin (L m.1)) :=
    fun ω m ↦ ω.1 m.1
  let Mrest : ((∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n ×
      (Fin n → Fin K → ℂ)) → (∀ m : {m : CoopMsgIdx K r // ¬ m.1.1 = k}, Fin (L m.1)) :=
    fun ω m ↦ ω.1 m.1
  let S : ((∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n × (Fin n → Fin K → ℂ)) →
      (∀ m' : {m' : CoopMsgIdx K r // k ∈ m'.1.2}, Fin (L m'.1)) :=
    fun ω m' ↦ ω.1 m'.1
  let projS :
      (∀ m : {m : CoopMsgIdx K r // ¬ m.1.1 = k}, Fin (L m.1)) ×
        (Fin n → ℂ) × ChannelRealization K n →
      (∀ m' : {m' : CoopMsgIdx K r // k ∈ m'.1.2}, Fin (L m'.1)) ×
        (Fin n → ℂ) × ChannelRealization K n :=
    fun p ↦ ((fun m' ↦ p.1 ⟨m'.1, fun heq ↦ m'.1.2.2 (heq.symm ▸ m'.2)⟩), p.2)
  have hprojS_meas : Measurable projS :=
    ((Measurable.of_discrete :
        Measurable (fun x : ∀ m : {m : CoopMsgIdx K r // ¬ m.1.1 = k}, Fin (L m.1) ↦
          fun m' : {m' : CoopMsgIdx K r // k ∈ m'.1.2} ↦
            x ⟨m'.1, fun heq ↦ m'.1.2.2 (heq.symm ▸ m'.2)⟩)).comp
      measurable_fst).prodMk measurable_snd
  have hU_meas : Measurable U :=
    (Measurable.of_discrete :
      Measurable (fun msg : ∀ m : CoopMsgIdx K r, Fin (L m) ↦
        fun m : {m : CoopMsgIdx K r // m.1.1 = k} ↦ msg m.1)).comp measurable_fst
  have hMrest_meas : Measurable Mrest :=
    (Measurable.of_discrete :
      Measurable (fun msg : ∀ m : CoopMsgIdx K r, Fin (L m) ↦
        fun m : {m : CoopMsgIdx K r // ¬ m.1.1 = k} ↦ msg m.1)).comp measurable_fst
  have hH_meas : Measurable (fun ω : (∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n ×
      (Fin n → Fin K → ℂ) ↦ ω.2.1) := measurable_fst.comp measurable_snd
  have hZ_meas : Measurable (fun ω : (∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n ×
      (Fin n → Fin K → ℂ) ↦ (fun t : Fin n ↦ ω.2.2 t k)) := by
    fun_prop
  have hY_meas : Measurable (fun ω : (∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n ×
      (Fin n → Fin K → ℂ) ↦ code.rxSignal ω k) := by
    have hsum :
        (fun ω : (∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n ×
            (Fin n → Fin K → ℂ) ↦ code.rxSignal ω k) =
          fun ω t ↦ coopRxMean code k ω.1 ω.2.1 t + ω.2.2 t k := by
      ext ω t
      simp [CoopBlockCode.rxSignal_apply, channelOutput_apply, coopRxMean,
        CoopBlockCode.txSignal_apply]
    rw [hsum]
    exact ((measurable_coopRxMean code k).comp
      (measurable_fst.prodMk hH_meas)).add hZ_meas
  have hdpi :
      mutualInfoRV U (fun ω ↦ (S ω, code.rxSignal ω k, ω.2.1)) P0 ≤
        mutualInfoRV U (fun ω ↦ (Mrest ω, code.rxSignal ω k, ω.2.1)) P0 :=
    mutualInfoRV_comp_le hU_meas.aemeasurable
      ((hMrest_meas.prodMk (hY_meas.prodMk hH_meas)).aemeasurable) measurable_id hprojS_meas
  let v : Fin n → ℝ := fun t ↦ ∫ ω, ‖coopRxMean code k ω.1 ω.2.1 t‖ ^ 2 ∂P0
  have hv_nn : ∀ t, 0 ≤ v t := fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd
    (fun m : CoopMsgIdx K r ↦ Fin (L m)) (fun m ↦ m.1.1 = k)
  let X := fun ω : (∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n ×
      (Fin n → Fin K → ℂ) ↦
    (U ω, (Mrest ω, ω.2.1))
  have hX_meas : Measurable X := hU_meas.prodMk (hMrest_meas.prodMk hH_meas)
  let meanX :
      ((∀ m : {m : CoopMsgIdx K r // m.1.1 = k}, Fin (L m.1)) ×
        ((∀ m : {m : CoopMsgIdx K r // ¬ m.1.1 = k}, Fin (L m.1)) × ChannelRealization K n)) →
      Fin n → ℂ :=
    fun x ↦ coopRxMean code k (eSplit.symm (x.1, x.2.1)) x.2.2
  have hmeanX_meas : Measurable meanX := by
    have hpair_disc :
        Measurable (fun x :
            ((∀ m : {m : CoopMsgIdx K r // m.1.1 = k}, Fin (L m.1)) ×
              ((∀ m : {m : CoopMsgIdx K r // ¬ m.1.1 = k}, Fin (L m.1)) ×
                ChannelRealization K n)) ↦
            eSplit.symm (x.1, x.2.1)) :=
      (Measurable.of_discrete (α :=
        (∀ m : {m : CoopMsgIdx K r // m.1.1 = k}, Fin (L m.1)) ×
        (∀ m : {m : CoopMsgIdx K r // ¬ m.1.1 = k}, Fin (L m.1)))).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    exact (measurable_coopRxMean code k).comp
      (hpair_disc.prodMk (measurable_snd.comp measurable_snd))
  let κ0 : ProbabilityTheory.Kernel (Fin n → ℂ) (Fin n → ℂ) :=
    (ProbabilityTheory.Kernel.id ×ₖ ProbabilityTheory.Kernel.const (Fin n → ℂ)
      (noiseVecMeasure n)).map (fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦ p.1 + p.2)
  let κ : ProbabilityTheory.Kernel _ (Fin n → ℂ) := κ0.comap meanX hmeanX_meas
  have hκ_eval : ∀ x, κ x = (noiseVecMeasure n).map (fun z t ↦ meanX x t + z t) := by
    intro x
    ext s hs
    rw [ProbabilityTheory.Kernel.comap_apply, ProbabilityTheory.Kernel.map_apply' _
        (by fun_prop) (meanX x) hs,
      ProbabilityTheory.Kernel.prod_apply' _ _ _ (measurable_add hs),
      ProbabilityTheory.Kernel.id_apply, ProbabilityTheory.Kernel.const_apply,
      lintegral_dirac' (meanX x) (measurable_measure_prodMk_left (measurable_add hs)),
      Measure.map_apply (by fun_prop) hs]
    rfl
  have hXZ_eq :
      P0.map (fun ω ↦ (X ω, (fun t : Fin n ↦ ω.2.2 t k))) =
        (P0.map X).prod (noiseVecMeasure n) := by
    let eSwap :
        ((∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n × (Fin n → Fin K → ℂ)) ≃ᵐ
        ((∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n) × (Fin n → Fin K → ℂ) :=
      { toFun := fun ω ↦ ((ω.1, ω.2.1), ω.2.2)
        invFun := fun p ↦ (p.1.1, p.1.2, p.2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        measurable_toFun := (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)
        measurable_invFun := (measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd) }
    have hP0_swap :
        P0.map eSwap = ((coopMsgMeasure L hL).prod (channelFadingMeasure K n μ)).prod
          (channelNoiseMeasure K n) := by
      have hid : (@MeasurableEquiv.prodAssoc
          (∀ m : CoopMsgIdx K r, Fin (L m)) (ChannelRealization K n)
          (Fin n → Fin K → ℂ)).symm = eSwap := rfl
      dsimp only [P0]
      rw [coopSampleMeasure_def, ← hid, ← Measure.prodAssoc_prod, MeasurableEquiv.map_symm_map]
    let fL : ((∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n) →
        ((∀ m : {m : CoopMsgIdx K r // m.1.1 = k}, Fin (L m.1)) ×
          ((∀ m : {m : CoopMsgIdx K r // ¬ m.1.1 = k}, Fin (L m.1)) × ChannelRealization K n)) :=
      fun p ↦ ((eSplit p.1).1, ((eSplit p.1).2, p.2))
    let fR : (Fin n → Fin K → ℂ) → (Fin n → ℂ) := fun z t ↦ z t k
    have hfL : Measurable fL :=
      ((measurable_fst.comp eSplit.measurable).comp measurable_fst).prodMk
        (((measurable_snd.comp eSplit.measurable).comp measurable_fst).prodMk measurable_snd)
    have hfR : Measurable fR :=
      Measurable.of_eval fun t ↦ (measurable_pi_apply k).comp (measurable_pi_apply t)
    have hcomp1 : (fun ω ↦ (X ω, (fun t : Fin n ↦ ω.2.2 t k))) = Prod.map fL fR ∘ eSwap := by
      ext ω <;> rfl
    have hcomp2 : X = fL ∘ Prod.fst ∘ eSwap := by
      ext ω <;> rfl
    rw [hcomp1, ← Measure.map_map (hfL.prodMap hfR) eSwap.measurable, hP0_swap,
      ← Measure.map_prod_map _ _ hfL hfR, channelNoiseMeasure_map_coord k]
    congr 1
    rw [hcomp2, ← Measure.map_map hfL (measurable_fst.comp eSwap.measurable),
      ← Measure.map_map measurable_fst eSwap.measurable, hP0_swap,
      Measure.map_fst_prod, measure_univ, one_smul]
  have heSplit_id :
      ∀ ω : (∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n × (Fin n → Fin K → ℂ),
        eSplit.symm (U ω, Mrest ω) = ω.1 :=
    fun ω ↦ eSplit.symm_apply_apply ω.1
  have hXY_eq :
      P0.map (fun ω ↦ (X ω, code.rxSignal ω k)) = (P0.map X) ⊗ₘ κ := by
    have hcomp :
        (fun ω ↦ (X ω, code.rxSignal ω k)) =
          (fun p : _ × (Fin n → ℂ) ↦ (p.1, meanX p.1 + p.2)) ∘
            (fun ω ↦ (X ω, (fun t : Fin n ↦ ω.2.2 t k))) := by
      funext ω
      refine Prod.ext rfl (funext fun t ↦ ?_)
      dsimp only [Function.comp_apply, Pi.add_apply, meanX, X]
      rw [heSplit_id ω, CoopBlockCode.rxSignal_apply, channelOutput_apply, coopRxMean]
      simp [CoopBlockCode.txSignal_apply]
    have hadd_meas : Measurable (fun p :
        ((∀ m : {m : CoopMsgIdx K r // m.1.1 = k}, Fin (L m.1)) ×
          ((∀ m : {m : CoopMsgIdx K r // ¬ m.1.1 = k}, Fin (L m.1)) × ChannelRealization K n)) ×
          (Fin n → ℂ) ↦ (p.1, meanX p.1 + p.2)) :=
      measurable_fst.prodMk (Measurable.add (hmeanX_meas.comp measurable_fst) measurable_snd)
    rw [hcomp, ← Measure.map_map hadd_meas (hX_meas.prodMk hZ_meas), hXZ_eq]
    exact prod_map_add_eq_compProd (P0.map X) (noiseVecMeasure n) hmeanX_meas
  have hX_split :
      P0.map X = (P0.map U).prod (P0.map (fun ω ↦ (Mrest ω, ω.2.1))) := by
    have hsplit_pi :=
      (measurePreserving_piEquivPiSubtypeProd
        (fun m : CoopMsgIdx K r ↦ (@PMF.uniformFintype (Fin (L m)) inferInstance
          ⟨⟨0, hL m⟩⟩).toMeasure) (fun m ↦ m.1.1 = k)).map_eq
    have hmsg : P0.map (fun ω ↦ ω.1) = coopMsgMeasure L hL := by
      dsimp only [P0]
      rw [coopSampleMeasure_def]
      change ((coopMsgMeasure L hL).prod
        ((channelFadingMeasure K n μ).prod (channelNoiseMeasure K n))).map Prod.fst = _
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hU_pi :
        P0.map U =
          Measure.pi (fun m : {m : CoopMsgIdx K r // m.1.1 = k} ↦
            (@PMF.uniformFintype (Fin (L m.1)) inferInstance ⟨⟨0, hL m.1⟩⟩).toMeasure) := by
      have hU_eq : U = Prod.fst ∘ (fun x ↦ eSplit x) ∘ (fun ω ↦ ω.1) := rfl
      rw [hU_eq, ← Measure.map_map measurable_fst (eSplit.measurable.comp measurable_fst),
        ← Measure.map_map eSplit.measurable measurable_fst, hmsg]
      change ((coopMsgMeasure L hL).map eSplit).map Prod.fst = _
      rw [coopMsgMeasure_def] at *
      rw [hsplit_pi, Measure.map_fst_prod, measure_univ, one_smul]
    have h12 :
        P0.map (fun ω ↦ (ω.1, ω.2.1)) =
          (coopMsgMeasure L hL).prod (channelFadingMeasure K n μ) := by
      have hcomp12 :
          (fun ω : (∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n ×
              (Fin n → Fin K → ℂ) ↦ (ω.1, ω.2.1)) =
            Prod.map id Prod.fst := rfl
      dsimp only [P0]
      rw [hcomp12, coopSampleMeasure_def, ← Measure.map_prod_map _ _ measurable_id measurable_fst,
        Measure.map_id, Measure.map_fst_prod, measure_univ, one_smul]
    have hMH_pi :
        P0.map (fun ω ↦ (Mrest ω, ω.2.1)) =
          (Measure.pi (fun m : {m : CoopMsgIdx K r // ¬ m.1.1 = k} ↦
            (@PMF.uniformFintype (Fin (L m.1)) inferInstance ⟨⟨0, hL m.1⟩⟩).toMeasure)).prod
            (channelFadingMeasure K n μ) := by
      have hMH_eq :
          (fun ω ↦ (Mrest ω, ω.2.1)) =
            Prod.map (Prod.snd ∘ eSplit) id ∘ (fun ω ↦ (ω.1, ω.2.1)) := rfl
      rw [hMH_eq, ← Measure.map_map ((measurable_snd.comp eSplit.measurable).prodMap measurable_id)
          (measurable_fst.prodMk hH_meas), h12,
        ← Measure.map_prod_map _ _ (measurable_snd.comp eSplit.measurable) measurable_id,
        Measure.map_id, ← Measure.map_map measurable_snd eSplit.measurable]
      rw [coopMsgMeasure_def] at *
      rw [hsplit_pi, Measure.map_snd_prod, measure_univ, one_smul]
    let eAssoc :
        ((∀ m : {m : CoopMsgIdx K r // m.1.1 = k}, Fin (L m.1)) ×
          (∀ m : {m : CoopMsgIdx K r // ¬ m.1.1 = k}, Fin (L m.1))) ×
          ChannelRealization K n ≃ᵐ
        (∀ m : {m : CoopMsgIdx K r // m.1.1 = k}, Fin (L m.1)) ×
          ((∀ m : {m : CoopMsgIdx K r // ¬ m.1.1 = k}, Fin (L m.1)) × ChannelRealization K n) :=
      MeasurableEquiv.prodAssoc
    have hX_eq : X = eAssoc ∘ Prod.map eSplit id ∘ (fun ω ↦ (ω.1, ω.2.1)) := rfl
    rw [hX_eq, ← Measure.map_map eAssoc.measurable
        ((eSplit.measurable.prodMap measurable_id).comp (measurable_fst.prodMk hH_meas)),
      ← Measure.map_map (eSplit.measurable.prodMap measurable_id) (measurable_fst.prodMk hH_meas),
      h12, ← Measure.map_prod_map _ _ eSplit.measurable measurable_id, Measure.map_id]
    rw [coopMsgMeasure_def] at *
    rw [hsplit_pi]
    change (((Measure.pi _).prod (Measure.pi _)).prod
      (channelFadingMeasure K n μ)).map eAssoc = _
    dsimp only [eAssoc]
    rw [Measure.prodAssoc_prod, hU_pi, hMH_pi]
  let eOut :
      ((∀ m : {m : CoopMsgIdx K r // m.1.1 = k}, Fin (L m.1)) ×
        ((∀ m : {m : CoopMsgIdx K r // ¬ m.1.1 = k}, Fin (L m.1)) × ChannelRealization K n)) ×
        (Fin n → ℂ) ≃ᵐ
      (∀ m : {m : CoopMsgIdx K r // m.1.1 = k}, Fin (L m.1)) ×
        ((∀ m : {m : CoopMsgIdx K r // ¬ m.1.1 = k}, Fin (L m.1)) ×
          (Fin n → ℂ) × ChannelRealization K n) :=
    { toFun := fun p ↦ (p.1.1, (p.1.2.1, p.2, p.1.2.2))
      invFun := fun q ↦ ((q.1, (q.2.1, q.2.2.2)), q.2.2.1)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun :=
        (measurable_fst.comp measurable_fst).prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
            (measurable_snd.prodMk
              (measurable_snd.comp (measurable_snd.comp measurable_fst))))
      measurable_invFun :=
        (measurable_fst.prodMk
          ((measurable_fst.comp measurable_snd).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_snd)))).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_snd)) }
  let _ : IsProbabilityMeasure (refVecMeasure v) := isProbabilityMeasure_refVecMeasure v
  let _ : IsProbabilityMeasure (P0.map X) := isProbabilityMeasure_map_of_meas P0 hX_meas
  let _ : IsProbabilityMeasure (P0.map U) := isProbabilityMeasure_map_of_meas P0 hU_meas
  let _ : IsProbabilityMeasure (P0.map (fun ω ↦ (Mrest ω, ω.2.1))) :=
    isProbabilityMeasure_map_of_meas P0 (hMrest_meas.prodMk hH_meas)
  let _ : IsProbabilityMeasure (P0.map (fun ω ↦ (Mrest ω, code.rxSignal ω k, ω.2.1))) :=
    isProbabilityMeasure_map_of_meas P0 (hMrest_meas.prodMk (hY_meas.prodMk hH_meas))
  let ν2 : Measure ((∀ m : {m : CoopMsgIdx K r // ¬ m.1.1 = k}, Fin (L m.1)) ×
      (Fin n → ℂ) × ChannelRealization K n) :=
    ((P0.map (fun ω ↦ (Mrest ω, ω.2.1))).prod (refVecMeasure v)).map
      (fun p : ((∀ m : {m : CoopMsgIdx K r // ¬ m.1.1 = k}, Fin (L m.1)) ×
          ChannelRealization K n) × (Fin n → ℂ) ↦ (p.1.1, p.2, p.1.2))
  let _ : IsProbabilityMeasure ν2 :=
    isProbabilityMeasure_map_of_meas _
      ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have heOut_left :
      ((P0.map X) ⊗ₘ κ).map eOut =
        P0.map (fun ω ↦ (U ω, (Mrest ω, code.rxSignal ω k, ω.2.1))) := by
    rw [← hXY_eq, Measure.map_map eOut.measurable (hX_meas.prodMk hY_meas)]
    rfl
  have heOut_right :
      ((P0.map X) ⊗ₘ ProbabilityTheory.Kernel.const _ (refVecMeasure v)).map eOut =
        (P0.map U).prod ν2 := by
    rw [Measure.compProd_const, hX_split]
    let eMid :
        ((∀ m : {m : CoopMsgIdx K r // m.1.1 = k}, Fin (L m.1)) ×
          ((∀ m : {m : CoopMsgIdx K r // ¬ m.1.1 = k}, Fin (L m.1)) × ChannelRealization K n)) ×
          (Fin n → ℂ) ≃ᵐ
        (∀ m : {m : CoopMsgIdx K r // m.1.1 = k}, Fin (L m.1)) ×
          (((∀ m : {m : CoopMsgIdx K r // ¬ m.1.1 = k}, Fin (L m.1)) × ChannelRealization K n) ×
            (Fin n → ℂ)) :=
      MeasurableEquiv.prodAssoc
    let fMid : ((∀ m : {m : CoopMsgIdx K r // ¬ m.1.1 = k}, Fin (L m.1)) ×
        ChannelRealization K n) × (Fin n → ℂ) →
      (∀ m : {m : CoopMsgIdx K r // ¬ m.1.1 = k}, Fin (L m.1)) ×
        (Fin n → ℂ) × ChannelRealization K n :=
      fun p ↦ (p.1.1, p.2, p.1.2)
    have hfMid : Measurable fMid :=
      (measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    have heOut_comp : (eOut : _ → _) = Prod.map id fMid ∘ eMid := by
      ext p <;> rfl
    rw [heOut_comp, ← Measure.map_map (measurable_id.prodMap hfMid) eMid.measurable]
    change (((((P0.map U).prod (P0.map (fun ω ↦ (Mrest ω, ω.2.1)))).prod
      (refVecMeasure v)).map eMid).map (Prod.map id fMid)) = _
    dsimp only [eMid]
    rw [Measure.prodAssoc_prod, ← Measure.map_prod_map _ _ measurable_id hfMid, Measure.map_id]
  have hfst :
      (P0.map (fun ω ↦ (U ω, (Mrest ω, code.rxSignal ω k, ω.2.1)))).fst = P0.map U := by
    rw [Measure.fst, Measure.map_map measurable_fst
      (hU_meas.prodMk (hMrest_meas.prodMk (hY_meas.prodMk hH_meas)))]
    rfl
  have hkl_le :
      mutualInfoRV U (fun ω ↦ (Mrest ω, code.rxSignal ω k, ω.2.1)) P0 ≤
        ∫⁻ ω, klDiv (κ (X ω)) (refVecMeasure v) ∂P0 := by
    have hkl_meas :
        Measurable (fun x ↦ klDiv (κ x) (refVecMeasure v)) :=
      ProbabilityTheory.Kernel.measurable_klDiv κ
        (ProbabilityTheory.Kernel.const _ (refVecMeasure v))
    calc
      mutualInfoRV U (fun ω ↦ (Mrest ω, code.rxSignal ω k, ω.2.1)) P0
          ≤ klDiv (P0.map (fun ω ↦ (U ω, (Mrest ω, code.rxSignal ω k, ω.2.1))))
              ((P0.map U).prod ν2) := by
            rw [mutualInfoRV_def, ← hfst]
            exact mutualInfo_le_klDiv_fst_prod _ ν2
      _ = klDiv (((P0.map X) ⊗ₘ κ).map eOut)
            (((P0.map X) ⊗ₘ ProbabilityTheory.Kernel.const _ (refVecMeasure v)).map eOut) := by
            rw [heOut_left, heOut_right]
      _ = klDiv ((P0.map X) ⊗ₘ κ)
            ((P0.map X) ⊗ₘ ProbabilityTheory.Kernel.const _ (refVecMeasure v)) :=
            klDiv_map_measurableEquiv _ _ eOut
      _ = ∫⁻ x, klDiv (κ x) (refVecMeasure v) ∂(P0.map X) := klDiv_compProd_right
      _ = ∫⁻ ω, klDiv (κ (X ω)) (refVecMeasure v) ∂P0 :=
            lintegral_map hkl_meas hX_meas
  have hkl_int :
      (∫⁻ ω, klDiv (κ (X ω)) (refVecMeasure v) ∂P0) =
        ∑ t : Fin n, ENNReal.ofReal (Real.log (1 + v t)) := by
    have hpt : ∀ ω, klDiv (κ (X ω)) (refVecMeasure v) =
        ∑ t : Fin n, ENNReal.ofReal
          (Real.log (1 + v t) - 1 + 1 / (1 + v t) +
            ‖coopRxMean code k ω.1 ω.2.1 t‖ ^ 2 / (1 + v t)) := fun ω ↦ by
      rw [hκ_eval (X ω)]
      have hmean_eq : meanX (X ω) = coopRxMean code k ω.1 ω.2.1 := by
        dsimp only [meanX, X]
        rw [heSplit_id ω]
      rw [hmean_eq]
      exact klDiv_map_add_noiseVecMeasure _ hv_nn
    simp_rw [hpt]
    rw [lintegral_finsetSum _ fun t _ ↦ by
      have hm : Measurable (fun ω : (∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n ×
          (Fin n → Fin K → ℂ) ↦
          Real.log (1 + v t) - 1 + 1 / (1 + v t) +
            ‖coopRxMean code k ω.1 ω.2.1 t‖ ^ 2 / (1 + v t)) :=
        measurable_const.add (((((continuous_pow 2).comp continuous_norm).measurable.comp
          ((measurable_pi_apply t).comp
            ((measurable_coopRxMean code k).comp
              (measurable_fst.prodMk hH_meas))))).div_const _)
      exact hm.ennreal_ofReal]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hint_t :
        Integrable (fun ω ↦ Real.log (1 + v t) - 1 + 1 / (1 + v t) +
            ‖coopRxMean code k ω.1 ω.2.1 t‖ ^ 2 / (1 + v t)) P0 :=
      (integrable_const _).add
        ((integrable_coopRxMean_norm_sq hL hμ code hPow k t).div_const _)
    have hnn_t :
        0 ≤ᵐ[P0] (fun ω ↦ Real.log (1 + v t) - 1 + 1 / (1 + v t) +
            ‖coopRxMean code k ω.1 ω.2.1 t‖ ^ 2 / (1 + v t)) := by
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      dsimp only [Pi.zero_apply]
      have h1v : 0 < 1 + v t := by linarith [hv_nn t]
      have hlog : 1 - 1 / (1 + v t) ≤ Real.log (1 + v t) := by
        have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1v)
        rw [Real.log_inv, ← one_div] at h
        linarith
      have hsq : 0 ≤ ‖coopRxMean code k ω.1 ω.2.1 t‖ ^ 2 / (1 + v t) :=
        div_nonneg (sq_nonneg _) h1v.le
      linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t hnn_t,
      integral_add (integrable_const _)
        ((integrable_coopRxMean_norm_sq hL hμ code hPow k t).div_const _),
      integral_const, probReal_univ, one_smul, integral_div]
    have heq_t :
        Real.log (1 + v t) - 1 + 1 / (1 + v t) + v t / (1 + v t) = Real.log (1 + v t) := by
      have h1v : (1 + v t) ≠ 0 := by linarith [hv_nn t]
      field_simp [h1v]
      ring
    rw [heq_t]
  have hP_nn : 0 ≤ P := ((code.satisfiesPower_iff hL μ P).mp hPow).1
  have hV_nn : 0 ≤ 2 * ((K - 1 : ℕ) : ℝ) ^ 2 * P * (H_max : ℝ) ^ 2 := by positivity
  have hsum_v :
      (∑ t : Fin n, v t) ≤ (n : ℝ) * (2 * ((K - 1 : ℕ) : ℝ) ^ 2 * P * (H_max : ℝ) ^ 2) :=
    (sum_integral_coopRxMean_norm_sq_le hL hμ code hPow k).trans_eq (by ring)
  have hsum_log :
      (∑ t : Fin n, Real.log (1 + v t)) ≤
        (n : ℝ) * Real.log (1 + 2 * ((K - 1 : ℕ) : ℝ) ^ 2 * P * (H_max : ℝ) ^ 2) :=
    sum_real_log_one_add_le hv_nn hV_nn hsum_v
  have hlog_nn : ∀ t : Fin n, 0 ≤ Real.log (1 + v t) := fun t ↦
    Real.log_nonneg (by linarith [hv_nn t])
  calc
    mutualInfoRV U (fun ω ↦ (S ω, code.rxSignal ω k, ω.2.1)) P0
        ≤ ∑ t : Fin n, ENNReal.ofReal (Real.log (1 + v t)) := (hdpi.trans hkl_le).trans_eq hkl_int
    _ = ENNReal.ofReal (∑ t : Fin n, Real.log (1 + v t)) :=
          (ENNReal.ofReal_sum_of_nonneg fun t _ ↦ hlog_nn t).symm
    _ ≤ ENNReal.ofReal
          ((n : ℝ) * Real.log (1 + 2 * ((K - 1 : ℕ) : ℝ) ^ 2 * P * (H_max : ℝ) ^ 2)) :=
          ENNReal.ofReal_le_ofReal hsum_log

/-! ### 4. Public Single-Block Fano + AWGN Bound, `BddAbove`, and `sdof ≤ K` -/

/-- Single-block Fano and complex AWGN cut-set bound for a cooperative block code under bounded
fading `IsBoundedFadingLaw H_max μ`. -/
theorem coopBlockCode_fano_awgn_bound {K r n H_max : ℕ} {L : CoopMsgIdx K r → ℕ}
    (hL : ∀ m, 1 ≤ L m) {μ : Measure ℝ} (hμ : IsBoundedFadingLaw H_max μ) {P : ℝ}
    (code : CoopBlockCode K r n L) (hPow : code.SatisfiesPower hL μ P) :
    (∑ m : CoopMsgIdx K r, Real.log (L m)) * (1 - code.errorProb hL μ) -
        (K : ℝ) * Real.log 2 ≤
      (n : ℝ) * (K : ℝ) *
        Real.log (1 + 2 * ((K - 1 : ℕ) : ℝ) ^ 2 * P * (H_max : ℝ) ^ 2) := by
  let _ : IsProbabilityMeasure μ := hμ.isProb
  let P0 := coopSampleMeasure n L hL μ
  let _ : IsProbabilityMeasure P0 := isProbabilityMeasure_coopSampleMeasure n L hL
  let _ : IsProbabilityMeasure (coopMsgMeasure L hL) := isProbabilityMeasure_coopMsgMeasure L hL
  let _ : IsProbabilityMeasure (channelFadingMeasure K n μ) :=
    isProbabilityMeasure_channelFadingMeasure K n
  have hperK : ∀ k : Fin K,
      (∑ m : {m : CoopMsgIdx K r // m.1.1 = k}, Real.log (L m.1)) * (1 - code.errorProb hL μ) -
          Real.log 2 ≤
        (n : ℝ) * Real.log (1 + 2 * ((K - 1 : ℕ) : ℝ) ^ 2 * P * (H_max : ℝ) ^ 2) := by
    intro k
    let U : ((∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n × (Fin n → Fin K → ℂ)) →
        (∀ m : {m : CoopMsgIdx K r // m.1.1 = k}, Fin (L m.1)) :=
      fun ω m ↦ ω.1 m.1
    let S : ((∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n × (Fin n → Fin K → ℂ)) →
        (∀ m' : {m' : CoopMsgIdx K r // k ∈ m'.1.2}, Fin (L m'.1)) :=
      fun ω m' ↦ ω.1 m'.1
    let decK :
        (∀ m' : {m' : CoopMsgIdx K r // k ∈ m'.1.2}, Fin (L m'.1)) ×
          (Fin n → ℂ) × ChannelRealization K n →
        (∀ m : {m : CoopMsgIdx K r // m.1.1 = k}, Fin (L m.1)) :=
      fun p m ↦
        code.dec m.1
          (fun m' ↦
            let S' : Finset (Fin K) := m'.1.1.2
            p.1 ⟨m'.1,
              (fun x (hx : x = k) (hmem : x ∈ S') ↦ hx ▸ hmem) m.1.1.1 m.2 m'.2⟩)
          p.2.1 p.2.2
    let V := fun ω ↦ decK (S ω, code.rxSignal ω k, ω.2.1)
    have hU_meas : Measurable U :=
      (Measurable.of_discrete :
        Measurable (fun msg : ∀ m : CoopMsgIdx K r, Fin (L m) ↦
          fun m : {m : CoopMsgIdx K r // m.1.1 = k} ↦ msg m.1)).comp measurable_fst
    have hS_meas : Measurable S :=
      (Measurable.of_discrete :
        Measurable (fun msg : ∀ m : CoopMsgIdx K r, Fin (L m) ↦
          fun m' : {m' : CoopMsgIdx K r // k ∈ m'.1.2} ↦ msg m'.1)).comp measurable_fst
    have hH_meas : Measurable (fun ω : (∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n ×
        (Fin n → Fin K → ℂ) ↦ ω.2.1) := measurable_fst.comp measurable_snd
    have hZ_meas : Measurable (fun ω : (∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n ×
        (Fin n → Fin K → ℂ) ↦ (fun t : Fin n ↦ ω.2.2 t k)) := by
      fun_prop
    have hY_meas : Measurable (fun ω : (∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n ×
        (Fin n → Fin K → ℂ) ↦ code.rxSignal ω k) := by
      have hsum :
          (fun ω : (∀ m : CoopMsgIdx K r, Fin (L m)) × ChannelRealization K n ×
              (Fin n → Fin K → ℂ) ↦ code.rxSignal ω k) =
            fun ω t ↦ coopRxMean code k ω.1 ω.2.1 t + ω.2.2 t k := by
        ext ω t
        simp [CoopBlockCode.rxSignal_apply, channelOutput_apply, coopRxMean,
          CoopBlockCode.txSignal_apply]
      rw [hsum]
      exact ((measurable_coopRxMean code k).comp
        (measurable_fst.prodMk hH_meas)).add hZ_meas
    have hdecK_meas : Measurable decK := by
      refine measurable_from_prod_countable
        (fun (s : ∀ m' : {m' : CoopMsgIdx K r // k ∈ m'.1.2}, Fin (L m'.1))
             (p : (Fin n → ℂ) × ChannelRealization K n)
             (m : {m : CoopMsgIdx K r // m.1.1 = k}) ↦
          code.dec m.1
            (fun m' ↦
              let S' : Finset (Fin K) := m'.1.1.2
              s ⟨m'.1,
                (fun x (hx : x = k) (hmem : x ∈ S') ↦ hx ▸ hmem) m.1.1.1 m.2 m'.2⟩)
            p.1 p.2)
        fun s ↦ ?_
      refine Measurable.of_eval fun m ↦ ?_
      exact code.measurable_dec m.1 _
    have hV_meas : Measurable V := hdecK_meas.comp (hS_meas.prodMk (hY_meas.prodMk hH_meas))
    have hcard_eq :
        Fintype.card (∀ m : {m : CoopMsgIdx K r // m.1.1 = k}, Fin (L m.1)) =
          ∏ m : {m : CoopMsgIdx K r // m.1.1 = k}, L m.1 := by
      simp [Fintype.card_pi]
    have hlog_card :
        Real.log (Fintype.card (∀ m : {m : CoopMsgIdx K r // m.1.1 = k}, Fin (L m.1))) =
          ∑ m : {m : CoopMsgIdx K r // m.1.1 = k}, Real.log (L m.1) := by
      rw [hcard_eq, Nat.cast_prod, Real.log_prod]
      intro m _
      exact (Nat.cast_pos.mpr (hL m.1)).ne'
    rcases le_or_gt
        (Fintype.card (∀ m : {m : CoopMsgIdx K r // m.1.1 = k}, Fin (L m.1))) 1 with
        hcard1 | hcard2
    · have hsum0 : ∑ m : {m : CoopMsgIdx K r // m.1.1 = k}, Real.log (L m.1) = 0 := by
        rw [← hlog_card]
        have hpos : 0 < Fintype.card (∀ m : {m : CoopMsgIdx K r // m.1.1 = k}, Fin (L m.1)) := by
          rw [hcard_eq]
          exact Finset.prod_pos fun m _ ↦ hL m.1
        have heq1 : Fintype.card (∀ m : {m : CoopMsgIdx K r // m.1.1 = k}, Fin (L m.1)) = 1 := by
          omega
        rw [heq1, Nat.cast_one, Real.log_one]
      have hP_nn : 0 ≤ P := ((code.satisfiesPower_iff hL μ P).mp hPow).1
      have hnonneg : 0 ≤ 2 * ((K - 1 : ℕ) : ℝ) ^ 2 * P * (H_max : ℝ) ^ 2 := by positivity
      have hlog_nn : 0 ≤ Real.log (1 + 2 * ((K - 1 : ℕ) : ℝ) ^ 2 * P * (H_max : ℝ) ^ 2) :=
        Real.log_nonneg (by linarith)
      rw [hsum0, zero_mul, zero_sub]
      have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith [mul_nonneg (Nat.cast_nonneg n) hlog_nn]
    · have hU_unif :
          ∀ u : ∀ m : {m : CoopMsgIdx K r // m.1.1 = k}, Fin (L m.1),
            (P0.map U) {u} =
              (Fintype.card (∀ m : {m : CoopMsgIdx K r // m.1.1 = k}, Fin (L m.1)) : ℝ≥0∞)⁻¹ := by
        intro u
        let eSplit := MeasurableEquiv.piEquivPiSubtypeProd
          (fun m : CoopMsgIdx K r ↦ Fin (L m)) (fun m ↦ m.1.1 = k)
        have hmsg : P0.map (fun ω ↦ ω.1) = coopMsgMeasure L hL := by
          dsimp only [P0]
          rw [coopSampleMeasure_def]
          change ((coopMsgMeasure L hL).prod
            ((channelFadingMeasure K n μ).prod (channelNoiseMeasure K n))).map Prod.fst = _
          rw [Measure.map_fst_prod, measure_univ, one_smul]
        have hU_pi :
            P0.map U =
              Measure.pi (fun m : {m : CoopMsgIdx K r // m.1.1 = k} ↦
                (@PMF.uniformFintype (Fin (L m.1)) inferInstance ⟨⟨0, hL m.1⟩⟩).toMeasure) := by
          have hU_eq : U = Prod.fst ∘ (fun x ↦ eSplit x) ∘ (fun ω ↦ ω.1) := rfl
          rw [hU_eq, ← Measure.map_map measurable_fst (eSplit.measurable.comp measurable_fst),
            ← Measure.map_map eSplit.measurable measurable_fst, hmsg]
          have hsplit :=
            (measurePreserving_piEquivPiSubtypeProd
              (fun m : CoopMsgIdx K r ↦ (@PMF.uniformFintype (Fin (L m)) inferInstance
                ⟨⟨0, hL m⟩⟩).toMeasure) (fun m ↦ m.1.1 = k)).map_eq
          rw [coopMsgMeasure_def] at *
          change ((Measure.pi _).map eSplit).map Prod.fst = _
          rw [hsplit, Measure.map_fst_prod, measure_univ, one_smul]
        rw [hU_pi]
        have hsing : ({u} : Set (∀ m : {m : CoopMsgIdx K r // m.1.1 = k}, Fin (L m.1))) =
            Set.univ.pi (fun m ↦ ({u m} : Set (Fin (L m.1)))) := by
          ext x
          simp [Set.mem_pi, funext_iff]
        rw [hsing, Measure.pi_pi]
        let _ : ∀ m : {m : CoopMsgIdx K r // m.1.1 = k}, Nonempty (Fin (L m.1)) :=
          fun m ↦ ⟨⟨0, hL m.1⟩⟩
        have hprod :
            (∏ m : {m : CoopMsgIdx K r // m.1.1 = k},
                (@PMF.uniformFintype (Fin (L m.1)) inferInstance
                  ⟨⟨0, hL m.1⟩⟩).toMeasure {u m}) =
              ∏ m : {m : CoopMsgIdx K r // m.1.1 = k}, (L m.1 : ℝ≥0∞)⁻¹ := by
          refine Finset.prod_congr rfl fun m _ ↦ ?_
          rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
            PMF.uniformFintype_apply, Fintype.card_fin]
        rw [hprod, hcard_eq, Nat.cast_prod,
          ← ENNReal.prod_inv_distrib fun i _ j _ _ ↦ Or.inr (ENNReal.natCast_ne_top _)]
      have hshan :
          shannonEntropyRVReal U P0 =
            ∑ m : {m : CoopMsgIdx K r // m.1.1 = k}, Real.log (L m.1) := by
        rw [shannonEntropyRVReal_def, (shannonEntropyReal_eq_log_card_iff (P0.map U)).2 hU_unif,
          hlog_card]
      have hfano := condEntropyRVReal_le_binEntropy_add_mul_log (P := P0) (U := U) (V := V)
        hcard2 hU_meas.aemeasurable hV_meas.aemeasurable (gHat := id) measurable_id
      have herr_le : P0.real {ω | id (V ω) ≠ U ω} ≤ code.errorProb hL μ := by
        rw [code.errorProb_def]
        refine measureReal_mono ?_
        intro ω hω
        simp only [Set.mem_ofPred_eq, id_eq, ne_eq, funext_iff, not_forall] at hω
        obtain ⟨m, hm⟩ := hω
        refine ⟨m.1, ?_⟩
        dsimp only [V, decK, U, S] at hm
        rw [congrArg (code.rxSignal ω) m.2]
        exact hm
      have hmi_eq := toReal_mutualInfoRV_eq_sub_condEntropyRVReal (P := P0)
        hU_meas.aemeasurable hV_meas.aemeasurable
      have hdpi_dec :
          mutualInfoRV U V P0 ≤
            mutualInfoRV U (fun ω ↦ (S ω, code.rxSignal ω k, ω.2.1)) P0 := by
        change mutualInfoRV (id ∘ U) (decK ∘ fun ω ↦ (S ω, code.rxSignal ω k, ω.2.1)) P0 ≤ _
        exact mutualInfoRV_comp_le hU_meas.aemeasurable
          (hS_meas.prodMk (hY_meas.prodMk hH_meas)).aemeasurable measurable_id hdecK_meas
      have hawgn_enn := mutualInfoRV_receiver_le hL hμ code hPow k
      have hmi_ne_top :
          mutualInfoRV U (fun ω ↦ (S ω, code.rxSignal ω k, ω.2.1)) P0 ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hawgn_enn
      have hlog_card_le :
          Real.log ((Fintype.card (∀ m : {m : CoopMsgIdx K r // m.1.1 = k}, Fin (L m.1)) : ℝ) -
              1) ≤
            ∑ m : {m : CoopMsgIdx K r // m.1.1 = k}, Real.log (L m.1) := by
        rw [← hlog_card]
        have hcardR :
            (2 : ℝ) ≤
              (Fintype.card (∀ m : {m : CoopMsgIdx K r // m.1.1 = k}, Fin (L m.1)) : ℝ) := by
          exact_mod_cast hcard2
        refine Real.log_le_log (by linarith) ?_
        linarith
      have hcond_le :
          condEntropyRVReal U V P0 ≤
            Real.log 2 +
              code.errorProb hL μ * ∑ m : {m : CoopMsgIdx K r // m.1.1 = k}, Real.log (L m.1) := by
        calc
          condEntropyRVReal U V P0
              ≤ Real.binEntropy (P0.real {ω | id (V ω) ≠ U ω}) +
                  P0.real {ω | id (V ω) ≠ U ω} *
                    Real.log ((Fintype.card
                      (∀ m : {m : CoopMsgIdx K r // m.1.1 = k}, Fin (L m.1)) : ℝ) - 1) :=
                hfano
          _ ≤ Real.log 2 + code.errorProb hL μ *
                ∑ m : {m : CoopMsgIdx K r // m.1.1 = k}, Real.log (L m.1) := by
                have hcardR :
                    (2 : ℝ) ≤
                      (Fintype.card
                        (∀ m : {m : CoopMsgIdx K r // m.1.1 = k}, Fin (L m.1)) : ℝ) := by
                  exact_mod_cast hcard2
                have herr_nn : 0 ≤ code.errorProb hL μ := by
                  rw [code.errorProb_def]
                  exact measureReal_nonneg
                refine add_le_add Real.binEntropy_le_log_two ?_
                exact mul_le_mul herr_le hlog_card_le
                  (Real.log_nonneg (by linarith)) herr_nn
      have hP_nn : 0 ≤ P := ((code.satisfiesPower_iff hL μ P).mp hPow).1
      have hnonneg : 0 ≤ 2 * ((K - 1 : ℕ) : ℝ) ^ 2 * P * (H_max : ℝ) ^ 2 := by positivity
      have hlog_nn : 0 ≤ Real.log (1 + 2 * ((K - 1 : ℕ) : ℝ) ^ 2 * P * (H_max : ℝ) ^ 2) :=
        Real.log_nonneg (by linarith)
      have hmi_toReal :
          (mutualInfoRV U V P0).toReal ≤
            (n : ℝ) * Real.log (1 + 2 * ((K - 1 : ℕ) : ℝ) ^ 2 * P * (H_max : ℝ) ^ 2) := by
        have h1 := ENNReal.toReal_mono hmi_ne_top hdpi_dec
        have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hawgn_enn
        rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg n) hlog_nn)] at h2
        exact h1.trans h2
      linarith
  have hsum_split :
      (∑ m : CoopMsgIdx K r, Real.log (L m)) =
        ∑ k : Fin K, ∑ m : {m : CoopMsgIdx K r // m.1.1 = k}, Real.log (L m.1) := by
    let e : (Σ k : Fin K, {m : CoopMsgIdx K r // m.1.1 = k}) ≃ CoopMsgIdx K r :=
      { toFun := fun p ↦ p.2.1
        invFun := fun m ↦ ⟨m.1.1, ⟨m, rfl⟩⟩
        left_inv := fun ⟨k, ⟨m, hm⟩⟩ ↦ by subst hm; rfl
        right_inv := fun _ ↦ rfl }
    rw [← e.sum_comp, Fintype.sum_sigma]
    rfl
  have hsumK := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K))) fun k _ ↦ hperK k
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← hsum_split] at hsumK
  simpa [mul_comm, mul_left_comm, mul_assoc] using hsumK

/-- Base-2 logarithmic single-block Fano and complex AWGN bound for a cooperative block code. -/
theorem coopBlockCode_fano_awgn_logb_bound {K r n H_max : ℕ} {L : CoopMsgIdx K r → ℕ}
    (hL : ∀ m, 1 ≤ L m) {μ : Measure ℝ} (hμ : IsBoundedFadingLaw H_max μ) {P : ℝ}
    (code : CoopBlockCode K r n L) (hPow : code.SatisfiesPower hL μ P) :
    (∑ m : CoopMsgIdx K r, Real.logb 2 (L m)) * (1 - code.errorProb hL μ) - (K : ℝ) ≤
      (n : ℝ) * (K : ℝ) *
        Real.logb 2 (1 + 2 * ((K - 1 : ℕ) : ℝ) ^ 2 * P * (H_max : ℝ) ^ 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := div_le_div_of_nonneg_right (coopBlockCode_fano_awgn_bound hL hμ code hPow) hlog2.le
  simp only [Real.logb]
  have hL_eq :
      (∑ m : CoopMsgIdx K r, Real.log (L m) / Real.log 2) * (1 - code.errorProb hL μ) -
          (K : ℝ) =
        ((∑ m : CoopMsgIdx K r, Real.log (L m)) * (1 - code.errorProb hL μ) -
          (K : ℝ) * Real.log 2) / Real.log 2 := by
    rw [← Finset.sum_div]
    field_simp [hlog2.ne']
  rw [hL_eq, ← mul_div_assoc]
  exact h

/-- Operational sum-rate upper bound for any achievable cooperative rate tuple under bounded
fading. -/
theorem sum_le_of_isAchievableCoopRateTuple {K r H_max : ℕ} {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) {P : ℝ} {R : CoopMsgIdx K r → ℝ}
    (hR : IsAchievableCoopRateTuple K r μ P R) :
    ∑ m : CoopMsgIdx K r, R m ≤
      (K : ℝ) * Real.logb 2 (1 + 2 * ((K - 1 : ℕ) : ℝ) ^ 2 * P * (H_max : ℝ) ^ 2) := by
  rcases (isAchievableCoopRateTuple_iff.mp hR) with
    ⟨hRnn, n, L, hL, code, hn_top, hn1, hPow, hlim, herr⟩
  let B : ℝ := (K : ℝ) * Real.logb 2 (1 + 2 * ((K - 1 : ℕ) : ℝ) ^ 2 * P * (H_max : ℝ) ^ 2)
  have hP_nn : 0 ≤ P := ((code 0).satisfiesPower_iff (hL 0) μ P).mp (hPow 0) |>.1
  have hB_nn : 0 ≤ B := mul_nonneg (Nat.cast_nonneg K)
    (Real.logb_nonneg (by norm_num) (by
      linarith [show 0 ≤ 2 * ((K - 1 : ℕ) : ℝ) ^ 2 * P * (H_max : ℝ) ^ 2 by positivity]))
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let η : ℝ := δ / (2 * ((Fintype.card (CoopMsgIdx K r) : ℝ) + 1))
  have hη : 0 < η := by positivity
  have hblock : ∀ l : ℕ,
      (∑ m : CoopMsgIdx K r, Real.logb 2 (L l m) / (n l : ℝ)) *
          (1 - (code l).errorProb (hL l) μ) - (K : ℝ) / (n l : ℝ) ≤ B := by
    intro l
    have hnl : (0 : ℝ) < (n l : ℝ) := Nat.cast_pos.mpr (hn1 l)
    have h := div_le_div_of_nonneg_right
      (coopBlockCode_fano_awgn_logb_bound (hL l) hμ (code l) (hPow l)) hnl.le
    have hL_eq :
        (∑ m : CoopMsgIdx K r, Real.logb 2 (L l m) / (n l : ℝ)) *
            (1 - (code l).errorProb (hL l) μ) - (K : ℝ) / (n l : ℝ) =
          ((∑ m : CoopMsgIdx K r, Real.logb 2 (L l m)) *
            (1 - (code l).errorProb (hL l) μ) - (K : ℝ)) / (n l : ℝ) := by
      rw [← Finset.sum_div]
      field_simp [hnl.ne']
    have hR_eq :
        ((n l : ℝ) * (K : ℝ) *
          Real.logb 2 (1 + 2 * ((K - 1 : ℕ) : ℝ) ^ 2 * P * (H_max : ℝ) ^ 2)) / (n l : ℝ) = B := by
      dsimp [B]
      field_simp [hnl.ne']
    rw [hL_eq, ← hR_eq]
    exact h
  have hlim_rhs :
      Filter.Tendsto (fun l ↦ (B + (K : ℝ) / (n l : ℝ)) / (1 - (code l).errorProb (hL l) μ))
        Filter.atTop (nhds B) := by
    have hK_div : Filter.Tendsto (fun l ↦ (K : ℝ) / (n l : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn_top)
    have hnum : Filter.Tendsto (fun l ↦ B + (K : ℝ) / (n l : ℝ)) Filter.atTop (nhds (B + 0)) :=
      tendsto_const_nhds.add hK_div
    have hden : Filter.Tendsto (fun l ↦ 1 - (code l).errorProb (hL l) μ)
        Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub herr
    exact (hnum.div hden (by norm_num)).trans_eq (by simp)
  have hev_upper :
      ∀ᶠ l in Filter.atTop,
        ∑ m : CoopMsgIdx K r, Real.logb 2 (L l m) / (n l : ℝ) ≤ B + δ / 2 := by
    have hev1 : ∀ᶠ l in Filter.atTop, (code l).errorProb (hL l) μ < 1 / 2 :=
      herr.eventually (Iio_mem_nhds (by norm_num))
    have hev2 :
        ∀ᶠ l in Filter.atTop,
          (B + (K : ℝ) / (n l : ℝ)) / (1 - (code l).errorProb (hL l) μ) < B + δ / 2 :=
      hlim_rhs.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [hev1, hev2] with l hl1 hl2
    have h1ml : 0 < 1 - (code l).errorProb (hL l) μ := by linarith
    have hbl := hblock l
    have hle :
        ∑ m : CoopMsgIdx K r, Real.logb 2 (L l m) / (n l : ℝ) ≤
          (B + (K : ℝ) / (n l : ℝ)) / (1 - (code l).errorProb (hL l) μ) :=
      (le_div_iff₀ h1ml).mpr (by linarith)
    exact hle.trans hl2.le
  have hev_lower :
      ∀ᶠ l in Filter.atTop,
        ∑ m : CoopMsgIdx K r, (R m - η) ≤
          ∑ m : CoopMsgIdx K r, Real.logb 2 (L l m) / (n l : ℝ) := by
    have hcoord : ∀ m : CoopMsgIdx K r,
        ∀ᶠ l in Filter.atTop, R m - η < Real.logb 2 (L l m) / (n l : ℝ) := by
      intro m
      have hlt : ((R m - η : ℝ) : EReal) <
          Filter.liminf (fun l ↦ ((Real.logb 2 (L l m) / (n l : ℝ) : ℝ) : EReal))
            Filter.atTop :=
        (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le (hlim m)
      have hev := Filter.eventually_lt_of_lt_liminf hlt
      filter_upwards [hev] with l hl
      exact EReal.coe_lt_coe_iff.mp hl
    have hall :
        ∀ᶠ l in Filter.atTop,
          ∀ m ∈ (Finset.univ : Finset (CoopMsgIdx K r)),
            R m - η < Real.logb 2 (L l m) / (n l : ℝ) :=
      (Filter.eventually_all_finset (Finset.univ : Finset (CoopMsgIdx K r))).mpr
        fun m _ ↦ hcoord m
    filter_upwards [hall] with l hl
    exact Finset.sum_le_sum fun m hm ↦ (hl m hm).le
  obtain ⟨l, hlow, hup⟩ := (hev_lower.and hev_upper).exists
  have hsum_sub :
      ∑ m : CoopMsgIdx K r, R m - (Fintype.card (CoopMsgIdx K r) : ℝ) * η ≤ B + δ / 2 := by
    calc
      ∑ m : CoopMsgIdx K r, R m - (Fintype.card (CoopMsgIdx K r) : ℝ) * η
          = ∑ m : CoopMsgIdx K r, (R m - η) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ m : CoopMsgIdx K r, Real.logb 2 (L l m) / (n l : ℝ) := hlow
      _ ≤ B + δ / 2 := hup
  have hcard_η : (Fintype.card (CoopMsgIdx K r) : ℝ) * η ≤ δ / 2 := by
    dsimp [η]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Under bounded fading, the sum of achievable cooperative rates at any power `P` is bounded
above. -/
theorem bddAbove_sum_achievableCoopRates {K r H_max : ℕ} {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) (P : ℝ) :
    BddAbove ((fun R : CoopMsgIdx K r → ℝ ↦ ∑ m, R m) '' achievableCoopRates K r μ P) := by
  refine ⟨(K : ℝ) * Real.logb 2 (1 + 2 * ((K - 1 : ℕ) : ℝ) ^ 2 * P * (H_max : ℝ) ^ 2), ?_⟩
  rintro x ⟨R, hR, rfl⟩
  exact sum_le_of_isAchievableCoopRateTuple hμ (mem_achievableCoopRates_iff.mp hR)

private lemma sdofRatio_le_of_two_le {K r H_max : ℕ} {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) {P : ℝ} (hP2 : 2 ≤ P) :
    sSup ((fun R : CoopMsgIdx K r → ℝ ↦ ∑ m, R m) '' achievableCoopRates K r μ P) /
        Real.logb 2 P ≤
      (K : ℝ) *
        (1 + Real.logb 2 (2 * (2 * ((K - 1 : ℕ) : ℝ) ^ 2 * (H_max : ℝ) ^ 2) + 2) /
          Real.logb 2 P) := by
  let c : ℝ := 2 * ((K - 1 : ℕ) : ℝ) ^ 2 * (H_max : ℝ) ^ 2
  have hc_nn : 0 ≤ c := by positivity
  have hP1 : 1 < P := by linarith
  have hlogP : 0 < Real.logb 2 P := Real.logb_pos (by norm_num) hP1
  have hP0 : 0 ≤ P := by linarith
  have hsSup_le :
      sSup ((fun R : CoopMsgIdx K r → ℝ ↦ ∑ m, R m) '' achievableCoopRates K r μ P) ≤
        (K : ℝ) * Real.logb 2 (1 + c * P) := by
    rcases (Set.eq_empty_or_nonempty
        ((fun R : CoopMsgIdx K r → ℝ ↦ ∑ m, R m) '' achievableCoopRates K r μ P)) with
        hEmp | hNe
    · rw [hEmp, Real.sSup_empty]
      exact mul_nonneg (Nat.cast_nonneg K)
        (Real.logb_nonneg (by norm_num) (by linarith [mul_nonneg hc_nn hP0]))
    · refine csSup_le hNe ?_
      rintro x ⟨R, hR, rfl⟩
      have h := sum_le_of_isAchievableCoopRateTuple hμ (mem_achievableCoopRates_iff.mp hR)
      simpa [c, mul_assoc, mul_comm, mul_left_comm] using h
  have hlog_le : Real.logb 2 (1 + c * P) ≤ Real.logb 2 ((2 * c + 2) * P) := by
    refine Real.logb_le_logb_of_le (by norm_num) (by linarith [mul_nonneg hc_nn hP0]) ?_
    nlinarith
  have hlog_eq : Real.logb 2 ((2 * c + 2) * P) = Real.logb 2 (2 * c + 2) + Real.logb 2 P :=
    Real.logb_mul (by positivity) (by positivity)
  have hlog_div :
      Real.logb 2 (1 + c * P) / Real.logb 2 P ≤
        1 + Real.logb 2 (2 * c + 2) / Real.logb 2 P := by
    have h1 := div_le_div_of_nonneg_right (hlog_le.trans_eq hlog_eq) hlogP.le
    rw [add_div, div_self hlogP.ne'] at h1
    linarith
  have hdiv :
      sSup ((fun R : CoopMsgIdx K r → ℝ ↦ ∑ m, R m) '' achievableCoopRates K r μ P) /
          Real.logb 2 P ≤
        (K : ℝ) * (Real.logb 2 (1 + c * P) / Real.logb 2 P) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hsSup_le hlogP.le
  exact hdiv.trans (mul_le_mul_of_nonneg_left hlog_div (Nat.cast_nonneg K))

/-- Eventual upper bound on the SDoF ratio under bounded fading (`Filter.IsBoundedUnder`). -/
theorem isBoundedUnder_sdofRatio_le {K r H_max : ℕ} {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun P : ℝ ↦
        sSup ((fun R : CoopMsgIdx K r → ℝ ↦ ∑ m, R m) '' achievableCoopRates K r μ P) /
          Real.logb 2 P) := by
  let c : ℝ := 2 * ((K - 1 : ℕ) : ℝ) ^ 2 * (H_max : ℝ) ^ 2
  have hc_nn : 0 ≤ c := by positivity
  refine ⟨(K : ℝ) * (1 + Real.logb 2 (2 * c + 2)),
    Filter.eventually_atTop.mpr ⟨2, fun P hP2 ↦ ?_⟩⟩
  have hlogP_ge1 : 1 ≤ Real.logb 2 P := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hP2
    simpa using h
  have hlog_div_le : Real.logb 2 (2 * c + 2) / Real.logb 2 P ≤ Real.logb 2 (2 * c + 2) :=
    div_le_self (Real.logb_nonneg (by norm_num) (by linarith)) hlogP_ge1
  exact (sdofRatio_le_of_two_le hμ hP2).trans
    (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg K))

/-- Eventual lower bound (`0 ≤ ·`) on the SDoF ratio (`Filter.IsBoundedUnder`). -/
theorem isBoundedUnder_sdofRatio_ge (K r : ℕ) (μ : Measure ℝ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun P : ℝ ↦
        sSup ((fun R : CoopMsgIdx K r → ℝ ↦ ∑ m, R m) '' achievableCoopRates K r μ P) /
          Real.logb 2 P) := by
  refine ⟨0, Filter.eventually_atTop.mpr ⟨2, fun P hP2 ↦ ?_⟩⟩
  have hlogP : 0 < Real.logb 2 P := Real.logb_pos (by norm_num) (by linarith)
  have hsSup_nn :
      0 ≤ sSup ((fun R : CoopMsgIdx K r → ℝ ↦ ∑ m, R m) '' achievableCoopRates K r μ P) := by
    refine Real.sSup_nonneg ?_
    rintro x ⟨R, hR, rfl⟩
    exact Finset.sum_nonneg fun m _ ↦ ((isAchievableCoopRateTuple_iff.mp
      (mem_achievableCoopRates_iff.mp hR)).1 m)
  exact div_nonneg hsSup_nn hlogP.le

/-- Cooperative sum degrees of freedom is at most `K` under bounded fading. -/
theorem sdof_le_of_boundedFading {K r H_max : ℕ} {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) : sdof K r μ ≤ (K : ℝ) := by
  rw [sdof_def]
  let c : ℝ := 2 * ((K - 1 : ℕ) : ℝ) ^ 2 * (H_max : ℝ) ^ 2
  let g : ℝ → ℝ := fun P ↦ (K : ℝ) * (1 + Real.logb 2 (2 * c + 2) / Real.logb 2 P)
  have hlogP_top : Filter.Tendsto (fun P : ℝ ↦ Real.logb 2 P) Filter.atTop Filter.atTop := by
    simp only [Real.logb]
    exact Filter.Tendsto.atTop_div_const (Real.log_pos (by norm_num)) Real.tendsto_log_atTop
  have hg_lim : Filter.Tendsto g Filter.atTop (nhds (K : ℝ)) := by
    have hdiv0 : Filter.Tendsto (fun P : ℝ ↦ Real.logb 2 (2 * c + 2) / Real.logb 2 P)
        Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop hlogP_top
    have h1 : Filter.Tendsto (fun P : ℝ ↦ 1 + Real.logb 2 (2 * c + 2) / Real.logb 2 P)
        Filter.atTop (nhds (1 + 0)) := tendsto_const_nhds.add hdiv0
    simpa [g] using tendsto_const_nhds.mul h1
  have hle :
      ∀ᶠ P : ℝ in Filter.atTop,
        sSup ((fun R : CoopMsgIdx K r → ℝ ↦ ∑ m, R m) '' achievableCoopRates K r μ P) /
          Real.logb 2 P ≤ g P := by
    filter_upwards [Filter.eventually_ge_atTop 2] with P hP2
    exact sdofRatio_le_of_two_le hμ hP2
  exact (Filter.limsup_le_limsup hle (isBoundedUnder_sdofRatio_ge K r μ).isCoboundedUnder_le
    hg_lim.isBoundedUnder_le).trans_eq hg_lim.limsup_eq

end Papers.arxiv_2601_11844
