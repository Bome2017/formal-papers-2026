module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prakhar Godara, Pang Shiang Tay, Marcelo G.
   Mattar, "Beyond DSA: Conjugacy-based Comparison of Dynamical Systems", arXiv:2607.04493 (v1),
   https://arxiv.org/abs/2607.04493. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.KoopmanOperator.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2607_04493.BernoulliBasis

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.MeasureTheory.Function.Lp.Product

/-!
# Spectral Isomorphism Without Dynamical Conjugacy: Bernoulli Product Counterexamples

This module formalizes Appendix B Proposition 1 (`\label{prop:bernoulli_counterexample_appendix}`)
and Appendix B.2 (`\label{app:nmp_variant}`) of Godara, Tay, and Mattar, *"Beyond DSA:
Conjugacy-based Comparison of Dynamical Systems"* (`arXiv:2607.04493v1`), under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2607.04493».bernoulliProdMeasure`,
  `Papers.«arxiv-2607.04493».bernoulliProdShift`,
  `Papers.«arxiv-2607.04493».bernoulliProdInvShift`,
  `Papers.«arxiv-2607.04493».measurePreserving_bernoulliProdShift`,
  `Papers.«arxiv-2607.04493».koopmanL2CLM_bernoulliProdShift_mem_unitary`: product Bernoulli
  probability measure $\mu_k \times \eta$ on $X_k \times \{0,1\}$, product shift
  $T_k = \sigma_k \times \mathrm{id}$, measure preservation, non-ergodicity, and Koopman
  unitarity.
* `Papers.«arxiv-2607.04493».bernoulliProdL2Equiv`,
  `Papers.«arxiv-2607.04493».bernoulliDiagKoopmanCLM`,
  `Papers.«arxiv-2607.04493».bernoulliProdL2Equiv_comp_koopmanL2CLM`,
  `Papers.«arxiv-2607.04493».bernoulliProdKoopmanIntertwiner`,
  `Papers.«arxiv-2607.04493».bernoulliProdKoopmanIntertwiner_comp_koopmanL2CLM`: direct-sum
  unitary identification $L^2(X_k \times \{0,1\}, \mu_k \times \eta) \simeq_{\mathrm{uni}}
  L^2(X_k, \mu_k) \oplus_2 L^2(X_k, \mu_k)$, diagonal Koopman decomposition, and unitary
  intertwiner $\widetilde{W} \circ \mathcal{K}_T = \mathcal{K}_S \circ \widetilde{W}$.
* `Papers.«arxiv-2607.04493».equivFixedPointsBernoulliShiftIterate`,
  `Papers.«arxiv-2607.04493».ncard_fixedPoints_bernoulliShiftMap_iterate`,
  `Papers.«arxiv-2607.04493».ncard_fixedPoints_bernoulliProdShift_iterate`,
  `Papers.«arxiv-2607.04493».not_isConjugate_bernoulliProdShift_two_three`,
  `Papers.«arxiv-2607.04493».bernoulli_spectral_isomorphic_not_conjugate`: periodic-point counts
  $\#\mathrm{Fix}(\sigma_k^n) = k^n$ and $\#\mathrm{Fix}(T_k^n) = 2 k^n$, non-conjugacy of
  $T = \sigma_2 \times \mathrm{id}$ and $S = \sigma_3 \times \mathrm{id}$, and the combined
  statement of Proposition 1 (`\label{prop:bernoulli_counterexample_appendix}`).
* `Papers.«arxiv-2607.04493».halvingMap`,
  `Papers.«arxiv-2607.04493».not_measurePreserving_halvingMap_volume`,
  `Papers.«arxiv-2607.04493».bernoulliHalvingShift`,
  `Papers.«arxiv-2607.04493».not_measurePreserving_bernoulliHalvingShift`,
  `Papers.«arxiv-2607.04493».not_isConjugate_bernoulliHalvingShift_two_three`: the contracting
  map $C(y) = y / 2$ and the non-measure-preserving extensions
  $\widehat{T} = \sigma_2 \times C$ and $\widehat{S} = \sigma_3 \times C$ of Appendix B.2
  (`\label{app:nmp_variant}`).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2607_04493

/-! ### 1. Product Bernoulli Spaces, Measures, and Dynamics -/

section ProductSpace

/-- The product measure $\mu_k \times \eta$ on
`MulAction.BernoulliShift (Multiplicative ℤ) (Fin k) × Fin 2`, where $\mu_k$ is the two-sided
Bernoulli measure on `Fin k` and $\eta$ is the uniform measure on `Fin 2`
(`\label{prop:bernoulli_counterexample_appendix}`). -/
noncomputable def bernoulliProdMeasure (k : ℕ) :
    Measure (MulAction.BernoulliShift (Multiplicative ℤ) (Fin k) × Fin 2) :=
  (bernoulliMeasure k).prod (uniformFin 2)

/-- Definitional unfolding of `bernoulliProdMeasure`. -/
theorem bernoulliProdMeasure_def (k : ℕ) :
    bernoulliProdMeasure k = (bernoulliMeasure k).prod (uniformFin 2) := by
  rfl

/-- `bernoulliProdMeasure k` is a probability measure whenever `k ≠ 0`. -/
instance instIsProbabilityMeasureBernoulliProdMeasure (k : ℕ) [NeZero k] :
    IsProbabilityMeasure (bernoulliProdMeasure k) :=
  inferInstanceAs (IsProbabilityMeasure ((bernoulliMeasure k).prod (uniformFin 2)))

/-- The product shift map $\sigma_k \times \mathrm{id}$ on
`MulAction.BernoulliShift (Multiplicative ℤ) (Fin k) × Fin 2`
(`\label{prop:bernoulli_counterexample_appendix}`). -/
def bernoulliProdShift (k : ℕ) :
    MulAction.BernoulliShift (Multiplicative ℤ) (Fin k) × Fin 2 →
      MulAction.BernoulliShift (Multiplicative ℤ) (Fin k) × Fin 2 :=
  Prod.map (bernoulliShiftMap k) id

/-- Definitional unfolding of `bernoulliProdShift`. -/
theorem bernoulliProdShift_def (k : ℕ) :
    bernoulliProdShift k = Prod.map (bernoulliShiftMap k) id := by
  rfl

/-- Pointwise evaluation of `bernoulliProdShift`. -/
@[simp, grind =]
theorem bernoulliProdShift_apply (k : ℕ)
    (p : MulAction.BernoulliShift (Multiplicative ℤ) (Fin k) × Fin 2) :
    bernoulliProdShift k p = (bernoulliShiftMap k p.1, p.2) := by
  rfl

/-- The inverse product shift map $\sigma_k^{-1} \times \mathrm{id}$ on
`MulAction.BernoulliShift (Multiplicative ℤ) (Fin k) × Fin 2`. -/
def bernoulliProdInvShift (k : ℕ) :
    MulAction.BernoulliShift (Multiplicative ℤ) (Fin k) × Fin 2 →
      MulAction.BernoulliShift (Multiplicative ℤ) (Fin k) × Fin 2 :=
  Prod.map (bernoulliInvShiftMap k) id

/-- Definitional unfolding of `bernoulliProdInvShift`. -/
theorem bernoulliProdInvShift_def (k : ℕ) :
    bernoulliProdInvShift k = Prod.map (bernoulliInvShiftMap k) id := by
  rfl

/-- Pointwise evaluation of `bernoulliProdInvShift`. -/
@[simp, grind =]
theorem bernoulliProdInvShift_apply (k : ℕ)
    (p : MulAction.BernoulliShift (Multiplicative ℤ) (Fin k) × Fin 2) :
    bernoulliProdInvShift k p = (bernoulliInvShiftMap k p.1, p.2) := by
  rfl

/-- `bernoulliProdInvShift k` is left inverse to `bernoulliProdShift k`. -/
theorem bernoulliProdShift_leftInverse (k : ℕ) :
    Function.LeftInverse (bernoulliProdInvShift k) (bernoulliProdShift k) := by
  intro ⟨ω, b⟩
  exact Prod.ext (bernoulliShiftMap_leftInverse k ω) rfl

/-- `bernoulliProdInvShift k` is right inverse to `bernoulliProdShift k`. -/
theorem bernoulliProdShift_rightInverse (k : ℕ) :
    Function.RightInverse (bernoulliProdInvShift k) (bernoulliProdShift k) := by
  intro ⟨ω, b⟩
  exact Prod.ext (bernoulliShiftMap_rightInverse k ω) rfl

/-- Pointwise composition `bernoulliProdShift k ∘ bernoulliProdInvShift k = id`. -/
theorem bernoulliProdShift_comp_inv (k : ℕ) :
    bernoulliProdShift k ∘ bernoulliProdInvShift k = id :=
  funext (bernoulliProdShift_rightInverse k)

/-- Pointwise composition `bernoulliProdInvShift k ∘ bernoulliProdShift k = id`. -/
theorem bernoulliProdInvShift_comp (k : ℕ) :
    bernoulliProdInvShift k ∘ bernoulliProdShift k = id :=
  funext (bernoulliProdShift_leftInverse k)

/-- Almost-everywhere composition `bernoulliProdShift k ∘ bernoulliProdInvShift k =ᵐ id`. -/
theorem bernoulliProdShift_comp_inv_ae (k : ℕ) :
    bernoulliProdShift k ∘ bernoulliProdInvShift k =ᵐ[bernoulliProdMeasure k] id :=
  Filter.Eventually.of_forall (bernoulliProdShift_rightInverse k)

/-- Almost-everywhere composition `bernoulliProdInvShift k ∘ bernoulliProdShift k =ᵐ id`. -/
theorem bernoulliProdInvShift_comp_ae (k : ℕ) :
    bernoulliProdInvShift k ∘ bernoulliProdShift k =ᵐ[bernoulliProdMeasure k] id :=
  Filter.Eventually.of_forall (bernoulliProdShift_leftInverse k)

/-- `bernoulliProdShift k` preserves `bernoulliProdMeasure k` when `k ≠ 0`. -/
theorem measurePreserving_bernoulliProdShift (k : ℕ) [NeZero k] :
    MeasurePreserving (bernoulliProdShift k) (bernoulliProdMeasure k)
      (bernoulliProdMeasure k) :=
  (measurePreserving_bernoulliShiftMap k).prod (MeasurePreserving.id (uniformFin 2))

/-- `bernoulliProdInvShift k` preserves `bernoulliProdMeasure k` when `k ≠ 0`. -/
theorem measurePreserving_bernoulliProdInvShift (k : ℕ) [NeZero k] :
    MeasurePreserving (bernoulliProdInvShift k) (bernoulliProdMeasure k)
      (bernoulliProdMeasure k) :=
  (measurePreserving_bernoulliInvShiftMap k).prod (MeasurePreserving.id (uniformFin 2))

/-- The $L^2$ Koopman operator of `bernoulliProdShift k` is unitary on
`Lp ℂ 2 (bernoulliProdMeasure k)` when `k ≠ 0`. -/
theorem koopmanL2CLM_bernoulliProdShift_mem_unitary (k : ℕ) [NeZero k] :
    MeasureTheory.koopmanL2CLM (bernoulliProdShift k) (measurePreserving_bernoulliProdShift k) ∈
      unitary (Lp ℂ 2 (bernoulliProdMeasure k) →L[ℂ] Lp ℂ 2 (bernoulliProdMeasure k)) :=
  MeasureTheory.koopmanL2CLM_mem_unitary (measurePreserving_bernoulliProdShift k)
    (measurePreserving_bernoulliProdInvShift k) (bernoulliProdShift_comp_inv_ae k)

private lemma uniformFin_two_singleton (b : Fin 2) :
    uniformFin 2 {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [uniformFin_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ b),
    Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]

/-- Because of the trivial second factor, `bernoulliProdShift k` is not ergodic with respect to
`bernoulliProdMeasure k`. -/
theorem not_ergodic_bernoulliProdShift (k : ℕ) [NeZero k] :
    ¬ Ergodic (bernoulliProdShift k) (bernoulliProdMeasure k) := by
  intro herg
  let E : Set (MulAction.BernoulliShift (Multiplicative ℤ) (Fin k) × Fin 2) :=
    Set.univ ×ˢ {(0 : Fin 2)}
  have hE_meas : MeasurableSet E := MeasurableSet.univ.prod (measurableSet_singleton 0)
  have hE_inv : bernoulliProdShift k ⁻¹' E = E := by
    ext ⟨ω, b⟩
    simp [E]
  have hE_or := herg.ae_empty_or_univ hE_meas.nullMeasurableSet
    (Filter.Eventually.of_forall fun z ↦ by simp [Set.ext_iff.mp hE_inv z])
  have hE_meas_val : bernoulliProdMeasure k E = (2 : ℝ≥0∞)⁻¹ := by
    rw [bernoulliProdMeasure_def, Measure.prod_prod, measure_univ, one_mul,
      uniformFin_two_singleton]
  have hEc_eq : Eᶜ = Set.univ ×ˢ {(1 : Fin 2)} := by
    ext ⟨ω, b⟩
    fin_cases b <;> simp [E]
  have hEc_meas_val : bernoulliProdMeasure k Eᶜ = (2 : ℝ≥0∞)⁻¹ := by
    rw [hEc_eq, bernoulliProdMeasure_def, Measure.prod_prod, measure_univ, one_mul,
      uniformFin_two_singleton]
  rcases hE_or with h0 | huniv
  · rw [MeasureTheory.ae_eq_empty.mp h0] at hE_meas_val
    exact ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top hE_meas_val.symm
  · have hcompl : bernoulliProdMeasure k Eᶜ = 0 := by
      rwa [Filter.eventuallyEqSet_univ, mem_ae_iff] at huniv
    rw [hcompl] at hEc_meas_val
    exact ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top hEc_meas_val.symm

end ProductSpace

/-! ### 2. Direct-Sum Identification and Unitary Equivalence of $\mathcal{K}_T, \mathcal{K}_S$ -/

section DirectSumIntertwiner

private def sliceIn (k : ℕ) (b : Fin 2)
    (ω : MulAction.BernoulliShift (Multiplicative ℤ) (Fin k)) :
    MulAction.BernoulliShift (Multiplicative ℤ) (Fin k) × Fin 2 :=
  (ω, b)

private lemma lintegral_bernoulliProdMeasure {k : ℕ} [NeZero k]
    {G : MulAction.BernoulliShift (Multiplicative ℤ) (Fin k) × Fin 2 → ℝ≥0∞}
    (hG : AEMeasurable G (bernoulliProdMeasure k)) :
    ∫⁻ z, G z ∂bernoulliProdMeasure k =
      ∑ b : Fin 2, (∫⁻ ω, G (ω, b) ∂bernoulliMeasure k) * (2 : ℝ≥0∞)⁻¹ := by
  rw [bernoulliProdMeasure_def, MeasureTheory.lintegral_prod_symm _ hG,
    MeasureTheory.lintegral_fintype]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [uniformFin_two_singleton]

private lemma quasiMeasurePreserving_sliceIn (k : ℕ) [NeZero k] (b : Fin 2) :
    QuasiMeasurePreserving (sliceIn k b) (bernoulliMeasure k) (bernoulliProdMeasure k) where
  aemeasurable := (measurable_id.prodMk measurable_const : Measurable (sliceIn k b)).aemeasurable
  absolutelyContinuous := Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ by
    have hm : Measurable (sliceIn k b) := measurable_id.prodMk measurable_const
    rw [Measure.map_apply hm hs]
    rw [bernoulliProdMeasure_def, Measure.prod_apply_symm hs, MeasureTheory.lintegral_fintype,
      Finset.sum_eq_zero_iff] at hs0
    have hb := hs0 b (Finset.mem_univ b)
    rw [uniformFin_two_singleton, mul_eq_zero] at hb
    exact hb.resolve_right (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)

private lemma ae_eq_bernoulliProdMeasure_of_forall_slice {k : ℕ}
    {f₁ f₂ : MulAction.BernoulliShift (Multiplicative ℤ) (Fin k) × Fin 2 → ℂ}
    (h : ∀ b : Fin 2, (fun ω ↦ f₁ (ω, b)) =ᵐ[bernoulliMeasure k] fun ω ↦ f₂ (ω, b)) :
    f₁ =ᵐ[bernoulliProdMeasure k] f₂ := by
  let N : Fin 2 → Set (MulAction.BernoulliShift (Multiplicative ℤ) (Fin k)) :=
    fun b ↦ toMeasurable (bernoulliMeasure k) {ω | f₁ (ω, b) ≠ f₂ (ω, b)}
  let M : Set (MulAction.BernoulliShift (Multiplicative ℤ) (Fin k) × Fin 2) :=
    (N 0 ∪ N 1) ×ˢ Set.univ
  have hN0 : bernoulliMeasure k (N 0) = 0 := by
    rw [measure_toMeasurable]
    exact mem_ae_iff.mp (h 0)
  have hN1 : bernoulliMeasure k (N 1) = 0 := by
    rw [measure_toMeasurable]
    exact mem_ae_iff.mp (h 1)
  have hM0 : bernoulliProdMeasure k M = 0 := by
    rw [bernoulliProdMeasure_def, Measure.prod_prod, measure_union_null hN0 hN1, zero_mul]
  refine MeasureTheory.ae_iff.mpr (measure_mono_null (fun ⟨ω, b⟩ hne ↦ ?_) hM0)
  change f₁ (ω, b) ≠ f₂ (ω, b) at hne
  fin_cases b
  · exact ⟨Or.inl (subset_toMeasurable _ _ hne), trivial⟩
  · exact ⟨Or.inr (subset_toMeasurable _ _ hne), trivial⟩

private lemma memLp_bernoulliProd_slice {k : ℕ} [NeZero k]
    (F : Lp ℂ 2 (bernoulliProdMeasure k)) (b : Fin 2) :
    MemLp (fun ω ↦ F (ω, b)) 2 (bernoulliMeasure k) := by
  have haesm : AEStronglyMeasurable (fun ω ↦ F (ω, b)) (bernoulliMeasure k) :=
    (Lp.aestronglyMeasurable F).comp_quasiMeasurePreserving (quasiMeasurePreserving_sliceIn k b)
  dsimp only [MemLp]
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top haesm]
  have hprod_lt : ∫⁻ z, ‖F z‖ₑ ^ (2 : ℝ≥0∞).toReal ∂bernoulliProdMeasure k < ∞ :=
    lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      (Lp.eLpNorm_lt_top F)
  have haemeas : AEMeasurable (fun z ↦ ‖F z‖ₑ ^ (2 : ℝ≥0∞).toReal) (bernoulliProdMeasure k) :=
    (Lp.aestronglyMeasurable F).eNorm.pow_const _
  rw [lintegral_bernoulliProdMeasure haemeas] at hprod_lt
  set I : ℝ≥0∞ := ∫⁻ ω, ‖F (ω, b)‖ₑ ^ (2 : ℝ≥0∞).toReal ∂bernoulliMeasure k
  have hle : I * (2 : ℝ≥0∞)⁻¹ ≤
      ∑ b' : Fin 2,
        (∫⁻ ω, ‖F (ω, b')‖ₑ ^ (2 : ℝ≥0∞).toReal ∂bernoulliMeasure k) * (2 : ℝ≥0∞)⁻¹ :=
    Finset.single_le_sum
      (f := fun b' : Fin 2 ↦
        (∫⁻ ω, ‖F (ω, b')‖ₑ ^ (2 : ℝ≥0∞).toReal ∂bernoulliMeasure k) * (2 : ℝ≥0∞)⁻¹)
      (fun _ _ ↦ zero_le) (Finset.mem_univ b)
  have hhalf_lt : I * (2 : ℝ≥0∞)⁻¹ < ∞ := lt_of_le_of_lt hle hprod_lt
  have hI_eq : I = I * (2 : ℝ≥0∞)⁻¹ * 2 := by
    rw [mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  rw [hI_eq]
  exact ENNReal.mul_lt_top hhalf_lt ENNReal.ofNat_lt_top

private noncomputable def bernoulliSliceLp {k : ℕ} [NeZero k]
    (F : Lp ℂ 2 (bernoulliProdMeasure k)) (b : Fin 2) : Lp ℂ 2 (bernoulliMeasure k) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (memLp_bernoulliProd_slice F b).toLp (fun ω ↦ F (ω, b))

private lemma coeFn_bernoulliSliceLp {k : ℕ} [NeZero k]
    (F : Lp ℂ 2 (bernoulliProdMeasure k)) (b : Fin 2) :
    ⇑(bernoulliSliceLp F b) =ᵐ[bernoulliMeasure k]
      fun ω ↦ (Real.sqrt 2 : ℂ)⁻¹ * F (ω, b) := by
  filter_upwards [Lp.coeFn_smul ((Real.sqrt 2 : ℂ)⁻¹)
      ((memLp_bernoulliProd_slice F b).toLp (fun ω ↦ F (ω, b))),
    (memLp_bernoulliProd_slice F b).coeFn_toLp] with ω h1 h2
  rw [bernoulliSliceLp, h1, Pi.smul_apply, smul_eq_mul, h2]

private noncomputable def unitBasisFin2Fun (b y : Fin 2) : ℂ :=
  if y = b then (Real.sqrt 2 : ℂ) else 0

private lemma memLp_unitBasisFin2Fun (b : Fin 2) :
    MemLp (unitBasisFin2Fun b) 2 (uniformFin 2) :=
  eLpNorm_lt_top_of_finite
    (Measurable.of_discrete (f := unitBasisFin2Fun b)).aestronglyMeasurable

private noncomputable def unitBasisFin2 (b : Fin 2) : Lp ℂ 2 (uniformFin 2) :=
  (memLp_unitBasisFin2Fun b).toLp (unitBasisFin2Fun b)

private lemma eq_of_ae_eq_uniformFin_two {f₁ f₂ : Fin 2 → ℂ}
    (h : f₁ =ᵐ[uniformFin 2] f₂) (y : Fin 2) : f₁ y = f₂ y := by
  by_contra hne
  have hnull : uniformFin 2 {x | f₁ x ≠ f₂ x} = 0 := mem_ae_iff.mp h
  have hle : uniformFin 2 {y} ≤ uniformFin 2 {x | f₁ x ≠ f₂ x} :=
    measure_mono (Set.singleton_subset_iff.mpr hne)
  rw [uniformFin_two_singleton, hnull, nonpos_iff_eq_zero] at hle
  exact ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top hle

private lemma unitBasisFin2_apply (b y : Fin 2) :
    (unitBasisFin2 b : Fin 2 → ℂ) y = unitBasisFin2Fun b y :=
  eq_of_ae_eq_uniformFin_two (memLp_unitBasisFin2Fun b).coeFn_toLp y

private lemma inner_unitBasisFin2 (b₁ b₂ : Fin 2) :
    ⟪unitBasisFin2 b₁, unitBasisFin2 b₂⟫_ℂ = if b₁ = b₂ then 1 else 0 := by
  rw [MeasureTheory.L2.inner_def, integral_uniformFin]
  simp only [Nat.cast_ofNat, unitBasisFin2_apply, Fin.sum_univ_two]
  fin_cases b₁ <;> fin_cases b₂
  · simp only [unitBasisFin2Fun, ↓reduceIte, Fin.zero_eta, Fin.isValue, Fin.one_eq_zero_iff,
      RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_ofNat]
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · simp [unitBasisFin2Fun]
  · simp [unitBasisFin2Fun]
  · simp only [unitBasisFin2Fun, ↓reduceIte, Fin.zero_eq_one_iff, Fin.isValue, Fin.mk_one,
      RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_ofNat]
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

private noncomputable def bernoulliProdFromPiLpRaw (k : ℕ)
    (g : PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (bernoulliMeasure k))) :
    Lp ℂ 2 ((bernoulliMeasure k).prod (uniformFin 2)) :=
  ∑ b : Fin 2, MeasureTheory.Lp.prodMul (g b) (unitBasisFin2 b)

private lemma coeFn_bernoulliProdFromPiLpRaw {k : ℕ}
    (g : PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (bernoulliMeasure k))) :
    ⇑(bernoulliProdFromPiLpRaw k g) =ᵐ[(bernoulliMeasure k).prod (uniformFin 2)]
      fun z ↦ (Real.sqrt 2 : ℂ) * g z.2 z.1 := by
  have hsum : bernoulliProdFromPiLpRaw k g =
      MeasureTheory.Lp.prodMul (g 0) (unitBasisFin2 0) +
        MeasureTheory.Lp.prodMul (g 1) (unitBasisFin2 1) := by
    rw [bernoulliProdFromPiLpRaw, Fin.sum_univ_two]
  rw [hsum]
  filter_upwards [Lp.coeFn_add (MeasureTheory.Lp.prodMul (g 0) (unitBasisFin2 0))
      (MeasureTheory.Lp.prodMul (g 1) (unitBasisFin2 1)),
    MeasureTheory.Lp.coeFn_prodMul (g 0) (unitBasisFin2 0),
    MeasureTheory.Lp.coeFn_prodMul (g 1) (unitBasisFin2 1)] with ⟨ω, b⟩ hadd h0 h1
  rw [hadd, Pi.add_apply, h0, h1, unitBasisFin2_apply, unitBasisFin2_apply]
  fin_cases b <;> simp [unitBasisFin2Fun, mul_comm]

private noncomputable def bernoulliProdFromPiLp (k : ℕ)
    (g : PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (bernoulliMeasure k))) :
    Lp ℂ 2 (bernoulliProdMeasure k) :=
  bernoulliProdFromPiLpRaw k g

private lemma coeFn_bernoulliProdFromPiLp {k : ℕ}
    (g : PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (bernoulliMeasure k))) :
    ⇑(bernoulliProdFromPiLp k g) =ᵐ[bernoulliProdMeasure k]
      fun z ↦ (Real.sqrt 2 : ℂ) * g z.2 z.1 :=
  coeFn_bernoulliProdFromPiLpRaw g

private lemma sqrt_two_complex_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))

private noncomputable def bernoulliProdFromPiLpRawEquiv (k : ℕ) [NeZero k] :
    PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (bernoulliMeasure k)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((bernoulliMeasure k).prod (uniformFin 2)) where
  toFun := bernoulliProdFromPiLpRaw k
  invFun F := WithLp.toLp 2 (bernoulliSliceLp F)
  left_inv g := by
    refine PiLp.ext fun b ↦ Lp.ext ?_
    change ⇑(bernoulliSliceLp (bernoulliProdFromPiLp k g) b) =ᵐ[bernoulliMeasure k] ⇑(g b)
    have hcomp := (quasiMeasurePreserving_sliceIn k b).ae_eq_comp
      (coeFn_bernoulliProdFromPiLp g)
    filter_upwards [coeFn_bernoulliSliceLp (bernoulliProdFromPiLp k g) b, hcomp] with ω h1 h2
    rw [h1]
    dsimp only [Function.comp_apply] at h2
    change (Real.sqrt 2 : ℂ)⁻¹ * bernoulliProdFromPiLp k g (sliceIn k b ω) = g b ω
    rw [h2]
    change (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ) * g b ω) = g b ω
    rw [← mul_assoc, inv_mul_cancel₀ sqrt_two_complex_ne_zero, one_mul]
  right_inv F := by
    change bernoulliProdFromPiLp k (WithLp.toLp 2 (bernoulliSliceLp F)) = F
    refine Lp.ext (ae_eq_bernoulliProdMeasure_of_forall_slice fun b ↦ ?_)
    have hcomp := (quasiMeasurePreserving_sliceIn k b).ae_eq_comp
      (coeFn_bernoulliProdFromPiLp (WithLp.toLp 2 (bernoulliSliceLp F)))
    filter_upwards [hcomp, coeFn_bernoulliSliceLp F b] with ω h1 h2
    dsimp only [Function.comp_apply] at h1
    change bernoulliProdFromPiLp k (WithLp.toLp 2 (bernoulliSliceLp F)) (sliceIn k b ω) = F (ω, b)
    rw [h1]
    change (Real.sqrt 2 : ℂ) * bernoulliSliceLp F b ω = F (ω, b)
    rw [h2, ← mul_assoc, mul_inv_cancel₀ sqrt_two_complex_ne_zero, one_mul]
    rfl
  map_add' g₁ g₂ := by
    simp only [bernoulliProdFromPiLpRaw, Fin.sum_univ_two, PiLp.add_apply,
      MeasureTheory.Lp.prodMul_add_left]
    abel
  map_smul' c g := by
    simp only [bernoulliProdFromPiLpRaw, Fin.sum_univ_two, PiLp.smul_apply,
      MeasureTheory.Lp.prodMul_smul_left, RingHom.id_apply, smul_add]
  norm_map' g := by
    have hsq : ‖bernoulliProdFromPiLpRaw k g‖ ^ 2 = ‖g‖ ^ 2 := by
      rw [← @inner_self_eq_norm_sq ℂ, bernoulliProdFromPiLpRaw, Fin.sum_univ_two,
        inner_add_left, inner_add_right, inner_add_right,
        MeasureTheory.Lp.inner_prodMul, MeasureTheory.Lp.inner_prodMul,
        MeasureTheory.Lp.inner_prodMul, MeasureTheory.Lp.inner_prodMul,
        inner_unitBasisFin2, inner_unitBasisFin2, inner_unitBasisFin2, inner_unitBasisFin2]
      simp only [Fin.isValue, ↓reduceIte, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff,
        Nat.reduceEqDiff, mul_one, mul_zero, add_zero, zero_add, map_add RCLike.re,
        inner_self_eq_norm_sq]
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private noncomputable def bernoulliProdFromPiLpEquiv (k : ℕ) [NeZero k] :
    PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (bernoulliMeasure k)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (bernoulliProdMeasure k) :=
  (bernoulliProdMeasure_def k).symm ▸ bernoulliProdFromPiLpRawEquiv k

/-- Unitary direct-sum identification
$L^2(X_k \times \{0,1\}, \mu_k \times \eta) \simeq_{\mathrm{uni}}
L^2(X_k, \mu_k) \oplus_2 L^2(X_k, \mu_k)$, scaling each coordinate slice $F(\cdot, b)$ by
$(\sqrt{2})^{-1}$ (`\label{prop:bernoulli_counterexample_appendix}`). -/
noncomputable def bernoulliProdL2Equiv (k : ℕ) [NeZero k] :
    Lp ℂ 2 (bernoulliProdMeasure k) ≃ₗᵢ[ℂ]
      PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (bernoulliMeasure k)) :=
  (bernoulliProdFromPiLpEquiv k).symm

/-- Almost-everywhere evaluation of the `b`-th component of `bernoulliProdL2Equiv k F`. -/
theorem coeFn_bernoulliProdL2Equiv_apply (k : ℕ) [NeZero k]
    (F : Lp ℂ 2 (bernoulliProdMeasure k)) (b : Fin 2) :
    ⇑(bernoulliProdL2Equiv k F b) =ᵐ[bernoulliMeasure k]
      fun ω ↦ (Real.sqrt 2 : ℂ)⁻¹ * F (ω, b) :=
  coeFn_bernoulliSliceLp F b

/-- Almost-everywhere evaluation of `(bernoulliProdL2Equiv k).symm g`. -/
theorem coeFn_bernoulliProdL2Equiv_symm (k : ℕ) [NeZero k]
    (g : PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (bernoulliMeasure k))) :
    ⇑((bernoulliProdL2Equiv k).symm g) =ᵐ[bernoulliProdMeasure k]
      fun z ↦ (Real.sqrt 2 : ℂ) * g z.2 z.1 :=
  coeFn_bernoulliProdFromPiLp g

/-- The diagonal Koopman operator $\mathcal{K}_{\sigma_k} \oplus \mathcal{K}_{\sigma_k}$ acting
coordinatewise on `PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (bernoulliMeasure k))`
(`\label{prop:bernoulli_counterexample_appendix}`). -/
noncomputable def bernoulliDiagKoopmanCLM (k : ℕ) [NeZero k] :
    PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (bernoulliMeasure k)) →L[ℂ]
      PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (bernoulliMeasure k)) :=
  (LinearIsometryEquiv.piLpCongrRight 2 fun _ : Fin 2 ↦
    MeasureTheory.koopmanL2Equiv (measurePreserving_bernoulliShiftMap k)
      (measurePreserving_bernoulliInvShiftMap k)
      (bernoulliShiftMap_comp_inv_ae k)).toLinearIsometry.toContinuousLinearMap

/-- Coordinatewise evaluation of `bernoulliDiagKoopmanCLM`. -/
@[simp, grind =]
theorem bernoulliDiagKoopmanCLM_apply (k : ℕ) [NeZero k]
    (g : PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (bernoulliMeasure k))) (b : Fin 2) :
    bernoulliDiagKoopmanCLM k g b =
      MeasureTheory.koopmanL2CLM (bernoulliShiftMap k)
        (measurePreserving_bernoulliShiftMap k) (g b) := by
  rw [MeasureTheory.koopmanL2CLM_apply, MeasureTheory.koopmanL2_apply]
  exact MeasureTheory.koopmanL2Equiv_apply _ _ _ (g b)

/-- Coordinatewise Koopman intertwining of `bernoulliProdL2Equiv k` with `bernoulliProdShift k`. -/
theorem bernoulliProdL2Equiv_koopmanL2CLM_apply (k : ℕ) [NeZero k]
    (F : Lp ℂ 2 (bernoulliProdMeasure k)) (b : Fin 2) :
    bernoulliProdL2Equiv k
        (MeasureTheory.koopmanL2CLM (bernoulliProdShift k)
          (measurePreserving_bernoulliProdShift k) F) b =
      MeasureTheory.koopmanL2CLM (bernoulliShiftMap k)
        (measurePreserving_bernoulliShiftMap k) (bernoulliProdL2Equiv k F b) := by
  refine Lp.ext ?_
  have hL1 := coeFn_bernoulliProdL2Equiv_apply k
    (MeasureTheory.koopmanL2CLM (bernoulliProdShift k)
      (measurePreserving_bernoulliProdShift k) F) b
  have hL2 := (quasiMeasurePreserving_sliceIn k b).ae_eq_comp
    (MeasureTheory.coeFn_koopmanL2 (bernoulliProdShift k)
      (measurePreserving_bernoulliProdShift k) F)
  have hR1 := MeasureTheory.coeFn_koopmanL2 (bernoulliShiftMap k)
    (measurePreserving_bernoulliShiftMap k) (bernoulliProdL2Equiv k F b)
  have hR2 := (measurePreserving_bernoulliShiftMap k).quasiMeasurePreserving.ae_eq_comp
    (coeFn_bernoulliProdL2Equiv_apply k F b)
  filter_upwards [hL1, hL2, hR1, hR2] with ω hωL1 hωL2 hωR1 hωR2
  rw [hωL1]
  dsimp only [Function.comp_apply] at hωL2 hωR1 hωR2
  change (Real.sqrt 2 : ℂ)⁻¹ *
      (MeasureTheory.koopmanL2 (bernoulliProdShift k)
        (measurePreserving_bernoulliProdShift k) F) (sliceIn k b ω) =
    (MeasureTheory.koopmanL2 (bernoulliShiftMap k)
      (measurePreserving_bernoulliShiftMap k) (bernoulliProdL2Equiv k F b)) ω
  rw [hωL2, hωR1, hωR2]
  rfl

/-- Under `bernoulliProdL2Equiv k`, the Koopman operator of $\sigma_k \times \mathrm{id}$
identifies with the diagonal operator $\mathcal{K}_{\sigma_k} \oplus \mathcal{K}_{\sigma_k}$
(`\label{prop:bernoulli_counterexample_appendix}`). -/
theorem bernoulliProdL2Equiv_comp_koopmanL2CLM (k : ℕ) [NeZero k] :
    (bernoulliProdL2Equiv k).toLinearIsometry.toContinuousLinearMap.comp
        (MeasureTheory.koopmanL2CLM (bernoulliProdShift k)
          (measurePreserving_bernoulliProdShift k)) =
      (bernoulliDiagKoopmanCLM k).comp
        (bernoulliProdL2Equiv k).toLinearIsometry.toContinuousLinearMap := by
  ext1 F
  refine PiLp.ext fun b ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, bernoulliDiagKoopmanCLM_apply]
  exact bernoulliProdL2Equiv_koopmanL2CLM_apply k F b

/-- The direct-sum unitary operator $W \oplus W$ between the two-copy direct sums of
$L^2(X_2, \mu_2)$ and $L^2(X_3, \mu_3)$. -/
noncomputable def bernoulliDiagKoopmanIntertwiner :
    PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (bernoulliMeasure 2)) ≃ₗᵢ[ℂ]
      PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (bernoulliMeasure 3)) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ : Fin 2 ↦ bernoulliKoopmanIntertwiner

/-- Coordinatewise evaluation of `bernoulliDiagKoopmanIntertwiner`. -/
@[simp, grind =]
theorem bernoulliDiagKoopmanIntertwiner_apply
    (g : PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (bernoulliMeasure 2))) (b : Fin 2) :
    bernoulliDiagKoopmanIntertwiner g b = bernoulliKoopmanIntertwiner (g b) := by
  rfl

/-- The unitary intertwiner
$\widetilde{W} : L^2(X_2 \times \{0,1\}, \mu) \simeq_{\mathrm{uni}}
L^2(X_3 \times \{0,1\}, \nu)$ constructed from $W \oplus W$ via `bernoulliProdL2Equiv`
(`\label{prop:bernoulli_counterexample_appendix}`). -/
noncomputable def bernoulliProdKoopmanIntertwiner :
    Lp ℂ 2 (bernoulliProdMeasure 2) ≃ₗᵢ[ℂ] Lp ℂ 2 (bernoulliProdMeasure 3) :=
  ((bernoulliProdL2Equiv 2).trans bernoulliDiagKoopmanIntertwiner).trans
    (bernoulliProdL2Equiv 3).symm

/-- Definitional unfolding of `bernoulliProdKoopmanIntertwiner`. -/
theorem bernoulliProdKoopmanIntertwiner_def :
    bernoulliProdKoopmanIntertwiner =
      ((bernoulliProdL2Equiv 2).trans bernoulliDiagKoopmanIntertwiner).trans
        (bernoulliProdL2Equiv 3).symm := by
  rfl

/-- **Unitary equivalence of $\mathcal{K}_T$ and $\mathcal{K}_S$**
(`\label{prop:bernoulli_counterexample_appendix}`):
$\widetilde{W} \circ \mathcal{K}_T = \mathcal{K}_S \circ \widetilde{W}$ as bounded linear
operators between $L^2(X_2 \times \{0,1\}, \mu)$ and $L^2(X_3 \times \{0,1\}, \nu)$. -/
theorem bernoulliProdKoopmanIntertwiner_comp_koopmanL2CLM :
    bernoulliProdKoopmanIntertwiner.toLinearIsometry.toContinuousLinearMap.comp
        (MeasureTheory.koopmanL2CLM (bernoulliProdShift 2)
          (measurePreserving_bernoulliProdShift 2)) =
      (MeasureTheory.koopmanL2CLM (bernoulliProdShift 3)
        (measurePreserving_bernoulliProdShift 3)).comp
        bernoulliProdKoopmanIntertwiner.toLinearIsometry.toContinuousLinearMap := by
  ext1 F
  apply (bernoulliProdL2Equiv 3).injective
  refine PiLp.ext fun b ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, bernoulliProdKoopmanIntertwiner_def,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
    bernoulliDiagKoopmanIntertwiner_apply]
  rw [bernoulliProdL2Equiv_koopmanL2CLM_apply 2 F b,
    bernoulliKoopmanIntertwiner_koopmanL2CLM_apply,
    bernoulliProdL2Equiv_koopmanL2CLM_apply 3 _ b]
  simp only [LinearIsometryEquiv.apply_symm_apply, bernoulliDiagKoopmanIntertwiner_apply]

/-- Pointwise unitary intertwining $\widetilde{W}(\mathcal{K}_T F) =
\mathcal{K}_S(\widetilde{W} F)$ for all $F \in L^2(X_2 \times \{0,1\}, \mu)$. -/
theorem bernoulliProdKoopmanIntertwiner_koopmanL2CLM_apply
    (F : Lp ℂ 2 (bernoulliProdMeasure 2)) :
    bernoulliProdKoopmanIntertwiner
        (MeasureTheory.koopmanL2CLM (bernoulliProdShift 2)
          (measurePreserving_bernoulliProdShift 2) F) =
      MeasureTheory.koopmanL2CLM (bernoulliProdShift 3)
        (measurePreserving_bernoulliProdShift 3) (bernoulliProdKoopmanIntertwiner F) :=
  DFunLike.congr_fun bernoulliProdKoopmanIntertwiner_comp_koopmanL2CLM F

end DirectSumIntertwiner

/-! ### 3. Periodic-Point Counts and Non-Conjugacy of $T$ and $S$ -/

section PeriodicPointsAndNonConjugacy

/-- Coordinate formula for the `n`-th iterate of `bernoulliShiftMap k`:
$(\sigma_k^n \omega)_m = \omega_{m + n}$. -/
@[simp, grind =]
theorem bernoulliShiftMap_iterate_coord (k n : ℕ)
    (ω : MulAction.BernoulliShift (Multiplicative ℤ) (Fin k)) (m : ℤ) :
    ((bernoulliShiftMap k)^[n] ω) (Multiplicative.ofAdd m) =
      ω (Multiplicative.ofAdd (m + (n : ℤ))) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', bernoulliShiftMap_coord, ih]
    congr 2
    omega

private lemma periodic_coord_add_nat_mul {k n : ℕ}
    {ω : MulAction.BernoulliShift (Multiplicative ℤ) (Fin k)}
    (hω : Function.IsFixedPt ((bernoulliShiftMap k)^[n]) ω) (q : ℕ) (m : ℤ) :
    ω (Multiplicative.ofAdd (m + (n : ℤ) * (q : ℤ))) = ω (Multiplicative.ofAdd m) := by
  induction q generalizing m with
  | zero => simp
  | succ q ih =>
    have hsplit : m + (n : ℤ) * ((q + 1 : ℕ) : ℤ) = (m + (n : ℤ) * (q : ℤ)) + (n : ℤ) := by
      push_cast
      ring
    rw [hsplit, ← bernoulliShiftMap_iterate_coord k n ω, hω.eq, ih]

private lemma periodic_coord_add_int_mul {k n : ℕ}
    {ω : MulAction.BernoulliShift (Multiplicative ℤ) (Fin k)}
    (hω : Function.IsFixedPt ((bernoulliShiftMap k)^[n]) ω) (q m : ℤ) :
    ω (Multiplicative.ofAdd (m + (n : ℤ) * q)) = ω (Multiplicative.ofAdd m) := by
  cases q with
  | ofNat d => exact periodic_coord_add_nat_mul hω d m
  | negSucc d =>
    have hrev : (m + (n : ℤ) * Int.negSucc d) + (n : ℤ) * ((d + 1 : ℕ) : ℤ) = m := by
      change (m + (n : ℤ) * -((d + 1 : ℕ) : ℤ)) + (n : ℤ) * ((d + 1 : ℕ) : ℤ) = m
      ring
    have key := periodic_coord_add_nat_mul hω (d + 1) (m + (n : ℤ) * Int.negSucc d)
    rw [hrev] at key
    exact key.symm

private def periodicBernoulliSeq {k n : ℕ} (hn : 0 < n) (w : Fin n → Fin k) :
    MulAction.BernoulliShift (Multiplicative ℤ) (Fin k) :=
  MulAction.BernoulliShift.ofFn fun g ↦
    w ⟨((Multiplicative.toAdd g) % (n : ℤ)).toNat, by
      have hnZ : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
      exact (Int.toNat_lt (Int.emod_nonneg _ hnZ.ne')).mpr (Int.emod_lt_of_pos _ hnZ)⟩

private lemma isFixedPt_periodicBernoulliSeq {k n : ℕ} (hn : 0 < n) (w : Fin n → Fin k) :
    Function.IsFixedPt ((bernoulliShiftMap k)^[n]) (periodicBernoulliSeq hn w) := by
  ext g
  set m : ℤ := Multiplicative.toAdd g
  have hg : g = Multiplicative.ofAdd m := (ofAdd_toAdd g).symm
  rw [hg, bernoulliShiftMap_iterate_coord]
  dsimp only [periodicBernoulliSeq, MulAction.BernoulliShift.ofFn_apply, toAdd_ofAdd]
  congr 2
  ext
  exact congrArg Int.toNat (Int.add_emod_right m (n : ℤ))

/-- Explicit bijection identifying the period-$n$ fixed points of `bernoulliShiftMap k` (`0 < n`)
with words `Fin n → Fin k` of length `n` (`\label{prop:bernoulli_counterexample_appendix}`). -/
def equivFixedPointsBernoulliShiftIterate (k : ℕ) {n : ℕ} (hn : 0 < n) :
    Function.fixedPoints ((bernoulliShiftMap k)^[n]) ≃ (Fin n → Fin k) where
  toFun ω i := ω.1 (Multiplicative.ofAdd (i.1 : ℤ))
  invFun w := ⟨periodicBernoulliSeq hn w, isFixedPt_periodicBernoulliSeq hn w⟩
  left_inv ω := by
    apply Subtype.ext
    ext g
    set m : ℤ := Multiplicative.toAdd g
    have hg : g = Multiplicative.ofAdd m := (ofAdd_toAdd g).symm
    have hnZ : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
    rw [hg]
    dsimp only [periodicBernoulliSeq, MulAction.BernoulliShift.ofFn_apply, toAdd_ofAdd]
    have hcast : (((m % (n : ℤ)).toNat : ℕ) : ℤ) = m % (n : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg m hnZ.ne')
    rw [hcast]
    have hdiv := Int.emod_add_mul_ediv m (n : ℤ)
    conv_rhs => rw [← hdiv]
    exact congrArg Fin.val (periodic_coord_add_int_mul ω.2 (m / (n : ℤ)) (m % (n : ℤ))).symm
  right_inv w := by
    funext i
    dsimp only [periodicBernoulliSeq, MulAction.BernoulliShift.ofFn_apply, toAdd_ofAdd]
    congr 1
    ext
    simp only [Int.emod_eq_of_lt (Int.natCast_nonneg i.1) (Int.ofNat_lt.mpr i.2), Int.toNat_natCast]

/-- Coordinate evaluation of `equivFixedPointsBernoulliShiftIterate`. -/
@[simp, grind =]
theorem equivFixedPointsBernoulliShiftIterate_apply (k : ℕ) {n : ℕ} (hn : 0 < n)
    (ω : Function.fixedPoints ((bernoulliShiftMap k)^[n])) (i : Fin n) :
    equivFixedPointsBernoulliShiftIterate k hn ω i = ω.1 (Multiplicative.ofAdd (i.1 : ℤ)) := by
  rfl

/-- For every `0 < n`, the number of period-$n$ fixed points of `bernoulliShiftMap k` is $k^n$:
`Nat.card (Function.fixedPoints ((bernoulliShiftMap k)^[n])) = k ^ n`
(`\label{prop:bernoulli_counterexample_appendix}`). -/
theorem ncard_fixedPoints_bernoulliShiftMap_iterate (k : ℕ) {n : ℕ} (hn : 0 < n) :
    Nat.card (Function.fixedPoints ((bernoulliShiftMap k)^[n])) = k ^ n := by
  rw [Nat.card_congr (equivFixedPointsBernoulliShiftIterate k hn), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private def equivFixedPointsProdMap {X Y : Type*} (f : X → X) (g : Y → Y) :
    Function.fixedPoints (Prod.map f g) ≃ Function.fixedPoints f × Function.fixedPoints g where
  toFun p := ⟨⟨p.1.1, congrArg Prod.fst p.2⟩, ⟨p.1.2, congrArg Prod.snd p.2⟩⟩
  invFun q := ⟨(q.1.1, q.2.1), Prod.ext q.1.2 q.2.2⟩
  left_inv _p := Subtype.ext (Prod.ext rfl rfl)
  right_inv _q := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

private lemma ncard_fixedPoints_prodMap_iterate {X Y : Type*} (f : X → X) (g : Y → Y) (n : ℕ) :
    Nat.card (Function.fixedPoints ((Prod.map f g)^[n])) =
      Nat.card (Function.fixedPoints (f^[n])) * Nat.card (Function.fixedPoints (g^[n])) := by
  rw [Prod.map_iterate, Nat.card_congr (equivFixedPointsProdMap (f^[n]) (g^[n])), Nat.card_prod]

private lemma ncard_fixedPoints_id_fin_two_iterate (n : ℕ) :
    Nat.card (Function.fixedPoints ((id : Fin 2 → Fin 2)^[n])) = 2 := by
  rw [Function.iterate_id]
  have huniv : Function.fixedPoints (id : Fin 2 → Fin 2) = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ rfl
  rw [huniv, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For every `0 < n`, the number of period-$n$ fixed points of
$T_k = \sigma_k \times \mathrm{id}$ is $2 k^n$
(`\label{prop:bernoulli_counterexample_appendix}`). -/
theorem ncard_fixedPoints_bernoulliProdShift_iterate (k : ℕ) {n : ℕ} (hn : 0 < n) :
    Nat.card (Function.fixedPoints ((bernoulliProdShift k)^[n])) = 2 * k ^ n := by
  rw [bernoulliProdShift_def, ncard_fixedPoints_prodMap_iterate,
    ncard_fixedPoints_bernoulliShiftMap_iterate k hn, ncard_fixedPoints_id_fin_two_iterate,
    mul_comm]

/-- For every `0 < n`, the period-$n$ fixed-point counts of $T = \sigma_2 \times \mathrm{id}$
and $S = \sigma_3 \times \mathrm{id}$ are unequal ($2 \cdot 2^n \neq 2 \cdot 3^n$). -/
theorem ncard_fixedPoints_bernoulliProdShift_two_ne_three {n : ℕ} (hn : 0 < n) :
    Nat.card (Function.fixedPoints ((bernoulliProdShift 2)^[n])) ≠
      Nat.card (Function.fixedPoints ((bernoulliProdShift 3)^[n])) := by
  rw [ncard_fixedPoints_bernoulliProdShift_iterate 2 hn,
    ncard_fixedPoints_bernoulliProdShift_iterate 3 hn]
  have hlt : 2 ^ n < 3 ^ n := Nat.pow_lt_pow_left (by decide : 2 < 3) hn.ne'
  omega

/-- **Non-conjugacy of $T = \sigma_2 \times \mathrm{id}$ and $S = \sigma_3 \times \mathrm{id}$**
(`\label{prop:bernoulli_counterexample_appendix}`): no state-space bijection conjugates
`bernoulliProdShift 2` to `bernoulliProdShift 3`. -/
theorem not_isConjugate_bernoulliProdShift_two_three :
    ¬ IsConjugate (bernoulliProdShift 2) (bernoulliProdShift 3) := by
  intro hc
  exact ncard_fixedPoints_bernoulliProdShift_two_ne_three zero_lt_one
    (hc.ncard_fixedPoints_iterate_eq 1)

/-- The product shift $\sigma_k \times \mathrm{id}$ directly on the symbolic product space
`(ℤ → Fin k) × Fin 2` equipped with its standard product topology. -/
def fullShiftProd (k : ℕ) : (ℤ → Fin k) × Fin 2 → (ℤ → Fin k) × Fin 2 :=
  Prod.map (SymbolicDynamics.FullShift.shift (1 : ℤ)) id

/-- Definitional unfolding of `fullShiftProd`. -/
theorem fullShiftProd_def (k : ℕ) :
    fullShiftProd k = Prod.map (SymbolicDynamics.FullShift.shift (1 : ℤ)) id := by
  rfl

/-- Pointwise evaluation of `fullShiftProd`. -/
@[simp, grind =]
theorem fullShiftProd_apply (k : ℕ) (p : (ℤ → Fin k) × Fin 2) :
    fullShiftProd k p = (SymbolicDynamics.FullShift.shift (1 : ℤ) p.1, p.2) := by
  rfl

/-- `bernoulliProdShift k` is conjugate to `fullShiftProd k` via
`bernoulliShiftEquivFullShift k × Equiv.refl (Fin 2)`. -/
theorem isConjugate_bernoulliProdShift_fullShiftProd (k : ℕ) :
    IsConjugate (bernoulliProdShift k) (fullShiftProd k) :=
  (isConjugate_iff _ _).mpr
    ⟨Equiv.prodCongr (bernoulliShiftEquivFullShift k) (Equiv.refl (Fin 2)),
      fun ⟨ω, _b⟩ ↦ Prod.ext (bernoulliShiftEquivFullShift_semiconj k ω) rfl⟩

/-- Period-$n$ fixed-point count for `fullShiftProd k` (`0 < n`). -/
theorem ncard_fixedPoints_fullShiftProd_iterate (k : ℕ) {n : ℕ} (hn : 0 < n) :
    Nat.card (Function.fixedPoints ((fullShiftProd k)^[n])) = 2 * k ^ n := by
  rw [← (isConjugate_bernoulliProdShift_fullShiftProd k).ncard_fixedPoints_iterate_eq n,
    ncard_fixedPoints_bernoulliProdShift_iterate k hn]

/-- `fullShiftProd 2` and `fullShiftProd 3` are not state-space conjugate on `(ℤ → Fin 2) × Fin 2`
and `(ℤ → Fin 3) × Fin 2`. -/
theorem not_isConjugate_fullShiftProd_two_three :
    ¬ IsConjugate (fullShiftProd 2) (fullShiftProd 3) := by
  intro hc
  exact not_isConjugate_bernoulliProdShift_two_three
    ((isConjugate_bernoulliProdShift_fullShiftProd 2).trans
      (hc.trans (isConjugate_bernoulliProdShift_fullShiftProd 3).symm))

/-- `fullShiftProd 2` and `fullShiftProd 3` are not topologically conjugate with respect to the
standard Cantor product topologies on `(ℤ → Fin 2) × Fin 2` and `(ℤ → Fin 3) × Fin 2`. -/
theorem not_isTopConjugate_fullShiftProd_two_three :
    ¬ IsTopConjugate (fullShiftProd 2) (fullShiftProd 3) :=
  fun htc ↦ not_isConjugate_fullShiftProd_two_three htc.isConjugate

/-- **Spectral isomorphism without dynamical conjugacy**
(`\label{prop:bernoulli_counterexample_appendix}`): the $L^2$ Koopman operators $\mathcal{K}_T$
and $\mathcal{K}_S$ of $T = \sigma_2 \times \mathrm{id}$ and $S = \sigma_3 \times \mathrm{id}$
are unitarily equivalent via a linear isometric equivalence $\widetilde{W}$, yet $T$ and $S$ are
neither state-space conjugate nor topologically conjugate. -/
theorem bernoulli_spectral_isomorphic_not_conjugate :
    (∃ W : Lp ℂ 2 (bernoulliProdMeasure 2) ≃ₗᵢ[ℂ] Lp ℂ 2 (bernoulliProdMeasure 3),
      W.toLinearIsometry.toContinuousLinearMap.comp
          (MeasureTheory.koopmanL2CLM (bernoulliProdShift 2)
            (measurePreserving_bernoulliProdShift 2)) =
        (MeasureTheory.koopmanL2CLM (bernoulliProdShift 3)
          (measurePreserving_bernoulliProdShift 3)).comp
          W.toLinearIsometry.toContinuousLinearMap) ∧
    ¬ IsConjugate (bernoulliProdShift 2) (bernoulliProdShift 3) ∧
    ¬ IsConjugate (fullShiftProd 2) (fullShiftProd 3) ∧
    ¬ IsTopConjugate (fullShiftProd 2) (fullShiftProd 3) :=
  ⟨⟨bernoulliProdKoopmanIntertwiner, bernoulliProdKoopmanIntertwiner_comp_koopmanL2CLM⟩,
    not_isConjugate_bernoulliProdShift_two_three,
    not_isConjugate_fullShiftProd_two_three,
    not_isTopConjugate_fullShiftProd_two_three⟩

end PeriodicPointsAndNonConjugacy

/-! ### 4. Non-Measure-Preserving Variant (`\label{app:nmp_variant}`) -/

section NonMeasurePreservingVariant

/-- The contracting map $C(y) = y / 2$ on $\mathbb{R}$ (`\label{app:nmp_variant}`). -/
noncomputable def halvingMap (y : ℝ) : ℝ :=
  y / 2

/-- Definitional unfolding of `halvingMap`. -/
theorem halvingMap_def :
    halvingMap = fun y : ℝ ↦ y / 2 := by
  rfl

/-- Pointwise evaluation of `halvingMap`. -/
@[simp, grind =]
theorem halvingMap_apply (y : ℝ) :
    halvingMap y = y / 2 := by
  rfl

/-- The `n`-th iterate of `halvingMap` is $C^{[n]}(y) = y / 2^n$. -/
@[simp, grind =]
theorem halvingMap_iterate_apply (n : ℕ) (y : ℝ) :
    (halvingMap^[n]) y = y / (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', halvingMap_apply, ih, div_div, pow_succ]

/-- For every `0 < n`, the unique period-$n$ fixed point of `halvingMap` is `0`. -/
theorem fixedPoints_halvingMap_iterate {n : ℕ} (hn : 0 < n) :
    Function.fixedPoints (halvingMap^[n]) = {0} := by
  ext y
  simp only [Function.mem_fixedPoints, Function.IsFixedPt, halvingMap_iterate_apply,
    Set.mem_singleton_iff]
  constructor
  · intro hy
    have hpow_gt : (1 : ℝ) < (2 : ℝ) ^ n := one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) hn.ne'
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hmul : y = y * (2 : ℝ) ^ n := (div_eq_iff hpow_pos.ne').mp hy
    have hsub : y * ((2 : ℝ) ^ n - 1) = 0 := by linarith
    exact (mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hpow_gt.ne')
  · rintro rfl
    simp

/-- For every `0 < n`, `halvingMap^[n]` has `Nat.card` equal to `1` fixed point. -/
theorem ncard_fixedPoints_halvingMap_iterate {n : ℕ} (hn : 0 < n) :
    Nat.card (Function.fixedPoints (halvingMap^[n])) = 1 := by
  rw [fixedPoints_halvingMap_iterate hn]
  simp

/-- Preimage of `[0, 1]` under `halvingMap` equals `[0, 2]`. -/
theorem preimage_halvingMap_Icc :
    halvingMap ⁻¹' Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 2 := by
  ext y
  simp only [Set.mem_preimage, Set.mem_Icc, halvingMap_apply]
  constructor <;> intro ⟨h0, h1⟩ <;> constructor <;> linarith

/-- `halvingMap` does not preserve Lebesgue measure `volume` on $\mathbb{R}$
(`\label{app:nmp_variant}`). -/
theorem not_measurePreserving_halvingMap_volume :
    ¬ MeasurePreserving halvingMap volume volume := by
  intro hmp
  have hmeas := hmp.measure_preimage (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc.nullMeasurableSet
  rw [preimage_halvingMap_Icc, Real.volume_Icc, Real.volume_Icc] at hmeas
  norm_num at hmeas

/-- The non-measure-preserving product system $\widehat{T}_k = \sigma_k \times C$ on
`MulAction.BernoulliShift (Multiplicative ℤ) (Fin k) × ℝ` (`\label{app:nmp_variant}`). -/
noncomputable def bernoulliHalvingShift (k : ℕ) :
    MulAction.BernoulliShift (Multiplicative ℤ) (Fin k) × ℝ →
      MulAction.BernoulliShift (Multiplicative ℤ) (Fin k) × ℝ :=
  Prod.map (bernoulliShiftMap k) halvingMap

/-- Definitional unfolding of `bernoulliHalvingShift`. -/
theorem bernoulliHalvingShift_def (k : ℕ) :
    bernoulliHalvingShift k = Prod.map (bernoulliShiftMap k) halvingMap := by
  rfl

/-- Pointwise evaluation of `bernoulliHalvingShift`. -/
@[simp, grind =]
theorem bernoulliHalvingShift_apply (k : ℕ)
    (p : MulAction.BernoulliShift (Multiplicative ℤ) (Fin k) × ℝ) :
    bernoulliHalvingShift k p = (bernoulliShiftMap k p.1, halvingMap p.2) := by
  rfl

/-- `bernoulliHalvingShift k` does not preserve the product measure
`(bernoulliMeasure k).prod volume` when `k ≠ 0` (`\label{app:nmp_variant}`). -/
theorem not_measurePreserving_bernoulliHalvingShift (k : ℕ) [NeZero k] :
    ¬ MeasurePreserving (bernoulliHalvingShift k)
        ((bernoulliMeasure k).prod volume) ((bernoulliMeasure k).prod volume) := by
  intro hmp
  let E : Set (MulAction.BernoulliShift (Multiplicative ℤ) (Fin k) × ℝ) :=
    Set.univ ×ˢ Set.Icc (0 : ℝ) 1
  have hE : MeasurableSet E := MeasurableSet.univ.prod measurableSet_Icc
  have hpre : bernoulliHalvingShift k ⁻¹' E = Set.univ ×ˢ Set.Icc (0 : ℝ) 2 := by
    ext ⟨ω, y⟩
    simp only [E, Set.mem_preimage, bernoulliHalvingShift_apply, Set.mem_prod, Set.mem_univ,
      true_and]
    exact Set.ext_iff.mp preimage_halvingMap_Icc y
  have hmeas := hmp.measure_preimage hE.nullMeasurableSet
  rw [hpre, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul, one_mul,
    Real.volume_Icc, Real.volume_Icc] at hmeas
  norm_num at hmeas

/-- `bernoulliHalvingShift k` is also not ergodic with respect to
`(bernoulliMeasure k).prod volume` when `k ≠ 0`. -/
theorem not_ergodic_bernoulliHalvingShift (k : ℕ) [NeZero k] :
    ¬ Ergodic (bernoulliHalvingShift k) ((bernoulliMeasure k).prod volume) :=
  fun herg ↦ not_measurePreserving_bernoulliHalvingShift k herg.toMeasurePreserving

/-- For every `0 < n`, `bernoulliHalvingShift k` has exactly $k^n$ period-$n$ fixed points
(`\label{app:nmp_variant}`). -/
theorem ncard_fixedPoints_bernoulliHalvingShift_iterate (k : ℕ) {n : ℕ} (hn : 0 < n) :
    Nat.card (Function.fixedPoints ((bernoulliHalvingShift k)^[n])) = k ^ n := by
  rw [bernoulliHalvingShift_def, ncard_fixedPoints_prodMap_iterate,
    ncard_fixedPoints_bernoulliShiftMap_iterate k hn, ncard_fixedPoints_halvingMap_iterate hn,
    mul_one]

/-- **Non-conjugacy of $\widehat{T} = \sigma_2 \times C$ and $\widehat{S} = \sigma_3 \times C$**
(`\label{app:nmp_variant}`): the non-measure-preserving extensions `bernoulliHalvingShift 2` and
`bernoulliHalvingShift 3` are not state-space conjugate. -/
theorem not_isConjugate_bernoulliHalvingShift_two_three :
    ¬ IsConjugate (bernoulliHalvingShift 2) (bernoulliHalvingShift 3) := by
  intro hc
  have h1 := hc.ncard_fixedPoints_iterate_eq 1
  rw [ncard_fixedPoints_bernoulliHalvingShift_iterate 2 zero_lt_one,
    ncard_fixedPoints_bernoulliHalvingShift_iterate 3 zero_lt_one] at h1
  norm_num at h1

/-- The non-measure-preserving product map $\sigma_k \times C$ directly on `(ℤ → Fin k) × ℝ`
equipped with its standard product topology (`\label{app:nmp_variant}`). -/
noncomputable def fullShiftHalving (k : ℕ) : (ℤ → Fin k) × ℝ → (ℤ → Fin k) × ℝ :=
  Prod.map (SymbolicDynamics.FullShift.shift (1 : ℤ)) halvingMap

/-- Definitional unfolding of `fullShiftHalving`. -/
theorem fullShiftHalving_def (k : ℕ) :
    fullShiftHalving k = Prod.map (SymbolicDynamics.FullShift.shift (1 : ℤ)) halvingMap := by
  rfl

/-- Pointwise evaluation of `fullShiftHalving`. -/
@[simp, grind =]
theorem fullShiftHalving_apply (k : ℕ) (p : (ℤ → Fin k) × ℝ) :
    fullShiftHalving k p = (SymbolicDynamics.FullShift.shift (1 : ℤ) p.1, halvingMap p.2) := by
  rfl

/-- `bernoulliHalvingShift k` is conjugate to `fullShiftHalving k`. -/
theorem isConjugate_bernoulliHalvingShift_fullShiftHalving (k : ℕ) :
    IsConjugate (bernoulliHalvingShift k) (fullShiftHalving k) :=
  (isConjugate_iff _ _).mpr
    ⟨Equiv.prodCongr (bernoulliShiftEquivFullShift k) (Equiv.refl ℝ),
      fun ⟨ω, _y⟩ ↦ Prod.ext (bernoulliShiftEquivFullShift_semiconj k ω) rfl⟩

/-- `fullShiftHalving 2` and `fullShiftHalving 3` are not state-space conjugate. -/
theorem not_isConjugate_fullShiftHalving_two_three :
    ¬ IsConjugate (fullShiftHalving 2) (fullShiftHalving 3) := by
  intro hc
  exact not_isConjugate_bernoulliHalvingShift_two_three
    ((isConjugate_bernoulliHalvingShift_fullShiftHalving 2).trans
      (hc.trans (isConjugate_bernoulliHalvingShift_fullShiftHalving 3).symm))

/-- `fullShiftHalving 2` and `fullShiftHalving 3` are not topologically conjugate with respect to
the standard product topologies on `(ℤ → Fin 2) × ℝ` and `(ℤ → Fin 3) × ℝ`. -/
theorem not_isTopConjugate_fullShiftHalving_two_three :
    ¬ IsTopConjugate (fullShiftHalving 2) (fullShiftHalving 3) :=
  fun htc ↦ not_isConjugate_fullShiftHalving_two_three htc.isConjugate

end NonMeasurePreservingVariant

end Papers.arxiv_2607_04493
