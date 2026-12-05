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

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import Papers.arxiv_2601_11844.IAReceiverMatrix

import PaperLib.InformationTheory.ChannelCapacity.Converse
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# IA Outage Probability, Inverse Noise Moment Bound, QAM Grid, and Single-Block DMC Capacity

Analytic and information-theoretic building blocks for the Cadambe–Jafar interference alignment
achievability proof (Theorem 1) in Bi and Wigger (`arXiv:2601.11844v1`, Section IV-B, lines
465–530 of `isit2026_ver7.tex`), using standard Lean axioms:

1. Almost-sure receiver matrix nonsingularity (`ae_rxMatrixEval_det_ne_zero`) and vanishing outage
   probability (`exists_pos_delta_goodFading_compl_lt`) on `goodFading`.
2. Adjugate inverse entry bound (`norm_rxMatrixEval_inv_entry_le`), Cauchy–Schwarz vector bound
   (`norm_rxMatrixEval_inv_mulVec_sq_le`), standard complex Gaussian second moment
   (`integral_norm_sq_stdComplexGaussian`), and Markov noise tail (`noise_tail_prob_le`).
3. 2D QAM grid (`gridCoord`, `gridPt`, `gridPt_norm_le`), measurable hard-decision quantizer
   (`qDecCoord`, `qDec`, `qDec_gridPt_add`), and single-block DMC capacity bound
   (`iaBlockOutput`, `iaDiscreteChannel`, `iaDiscreteChannel_diag_ge`,
   `le_infoCapacity_iaDiscreteChannel`).
-/

public section

noncomputable section

namespace Papers.arxiv_2601_11844

open MeasureTheory ProbabilityTheory InformationTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix BigOperators ComplexOrder

/-! ### 1. Almost-Sure Determinant Nonvanishing & Vanishing Outage Probability -/

/-- Good fading event: `‖H t e‖ ≤ B_H` for all `(t, e)` and `δ < ‖(rxMatrixEval hK s₀ H k).det‖`
for every receiver `k`. -/
def goodFading (K η : ℕ) (hK : 5 ≤ K) (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ)
    (B_H δ : ℝ) (H : ChannelRealization K (iaBlockLen K η)) : Prop :=
  (∀ (t : Fin (iaBlockLen K η)) (e : OffDiagPair K), ‖H t e‖ ≤ B_H) ∧
    (∀ k : Fin K, δ < ‖(rxMatrixEval hK s₀ H k).det‖)

lemma goodFading_def (K η : ℕ) (hK : 5 ≤ K) (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ)
    (B_H δ : ℝ) (H : ChannelRealization K (iaBlockLen K η)) :
    goodFading K η hK s₀ B_H δ H =
      ((∀ (t : Fin (iaBlockLen K η)) (e : OffDiagPair K), ‖H t e‖ ≤ B_H) ∧
        (∀ k : Fin K, δ < ‖(rxMatrixEval hK s₀ H k).det‖)) := by
  rfl

lemma goodFading_iff (K η : ℕ) (hK : 5 ≤ K) (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ)
    (B_H δ : ℝ) (H : ChannelRealization K (iaBlockLen K η)) :
    goodFading K η hK s₀ B_H δ H ↔
      (∀ (t : Fin (iaBlockLen K η)) (e : OffDiagPair K), ‖H t e‖ ≤ B_H) ∧
        (∀ k : Fin K, δ < ‖(rxMatrixEval hK s₀ H k).det‖) := by
  rfl

private lemma measurable_rxMatrixEval_det {K η : ℕ} (hK : 5 ≤ K)
    (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ) (k : Fin K) :
    Measurable fun H : ChannelRealization K (iaBlockLen K η) ↦
      (rxMatrixEval hK s₀ H k).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ ↦ Measurable.const_mul
    (Finset.measurable_prod _ fun i _ ↦ measurable_rxMatrixEval_entry hK s₀ k (σ i) i) _

/-- The good-fading event `{H | goodFading K η hK s₀ B_H δ H}` is measurable. -/
theorem measurableSet_goodFading (K η : ℕ) (hK : 5 ≤ K)
    (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ) (B_H δ : ℝ) :
    MeasurableSet {H : ChannelRealization K (iaBlockLen K η) |
      goodFading K η hK s₀ B_H δ H} := by
  have hset :
      {H : ChannelRealization K (iaBlockLen K η) | goodFading K η hK s₀ B_H δ H} =
        (⋂ t : Fin (iaBlockLen K η), ⋂ e : OffDiagPair K, {H | ‖H t e‖ ≤ B_H}) ∩
          (⋂ k : Fin K, {H | δ < ‖(rxMatrixEval hK s₀ H k).det‖}) := by
    ext H; simp [goodFading_iff]
  rw [hset]
  exact (MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun e ↦
    measurableSet_le (by fun_prop) measurable_const).inter
      (MeasurableSet.iInter fun k ↦
        measurableSet_lt measurable_const (measurable_rxMatrixEval_det hK s₀ k).norm)

/-- When `allRxDetPoly hK s₀ ≠ 0`, every receiver's effective matrix `rxMatrixEval hK s₀ H k`
is almost surely nonsingular under `channelFadingMeasure`. -/
theorem ae_rxMatrixEval_det_ne_zero {K η H_max : ℕ} {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) (hK : 5 ≤ K)
    {s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ} (hs₀ : allRxDetPoly hK s₀ ≠ 0) :
    ∀ᵐ H ∂channelFadingMeasure K (iaBlockLen K η) μ,
      ∀ k : Fin K, (rxMatrixEval hK s₀ H k).det ≠ 0 := by
  let _ : IsProbabilityMeasure μ := hμ.isProb
  let ν : Measure ℂ := complexFadingMeasure μ
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_complexFadingMeasure
  let _ : NullSingletonClass ν := hμ.nullSingletonClass_complex
  let eProd := Equiv.sigmaEquivProd (Fin (iaBlockLen K η)) (OffDiagPair K)
  let P' := MvPolynomial.rename eProd.symm (allRxDetPoly hK s₀)
  have hP' : P' ≠ 0 := fun h0 ↦
    hs₀ (MvPolynomial.rename_injective _ eProd.symm.injective (h0.trans (map_zero _).symm))
  have hzero_pi := MvPolynomial.measure_pi_setOfPred_eval_eq_zero
    (fun _ : (Σ _ : Fin (iaBlockLen K η), OffDiagPair K) ↦ ν) P' hP'
  have hmp := (TauCeti.measurePreserving_piCurry
    (fun (_ : Fin (iaBlockLen K η)) (_ : OffDiagPair K) ↦ ν)).symm
  have hpre :
      (MeasurableEquiv.piCurry (fun (_ : Fin (iaBlockLen K η)) (_ : OffDiagPair K) ↦ ℂ)).symm ⁻¹'
        {f | MvPolynomial.eval f P' = 0} =
      {H : ChannelRealization K (iaBlockLen K η) |
        ∏ k : Fin K, (rxMatrixEval hK s₀ H k).det = 0} := by
    ext H
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, MeasurableEquiv.coe_piCurry_symm, P',
      MvPolynomial.eval_rename]
    have hcomp : (Sigma.uncurry H ∘ eProd.symm) = Function.uncurry H := by ext ⟨t, e⟩; rfl
    rw [hcomp, eval_allRxDetPoly]
  have heq : {H : ChannelRealization K (iaBlockLen K η) |
        ¬ ∀ k : Fin K, (rxMatrixEval hK s₀ H k).det ≠ 0} =
      {H : ChannelRealization K (iaBlockLen K η) |
        ∏ k : Fin K, (rxMatrixEval hK s₀ H k).det = 0} := by
    ext H; simp [Finset.prod_eq_zero_iff]
  rw [ae_iff, heq, ← hpre, channelFadingMeasure_def, hmp.measure_preimage_equiv, hzero_pi]

/-- For every `ε > 0`, when `allRxDetPoly hK s₀ ≠ 0`, there exists `δ > 0` such that the outage
probability of `goodFading` with `B_H = Real.sqrt 2 * H_max` is less than `ε`. -/
theorem exists_pos_delta_goodFading_compl_lt {K η H_max : ℕ} {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) (hK : 5 ≤ K)
    {s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ} (hs₀ : allRxDetPoly hK s₀ ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, (channelFadingMeasure K (iaBlockLen K η) μ).real
      {H | ¬ goodFading K η hK s₀ (Real.sqrt 2 * (H_max : ℝ)) δ H} < ε := by
  let _ : IsProbabilityMeasure μ := hμ.isProb
  let P_H := channelFadingMeasure K (iaBlockLen K η) μ
  let _ : IsProbabilityMeasure P_H := isProbabilityMeasure_channelFadingMeasure K (iaBlockLen K η)
  let B_H : ℝ := Real.sqrt 2 * (H_max : ℝ)
  have hae_real : ∀ᵐ x ∂μ, |x| ≤ (H_max : ℝ) := by
    rw [ae_iff]
    exact measure_mono_null (fun x hx ↦ by simpa [abs_le] using hx) hμ.support_subset
  let eC := Complex.equivRealProdCLM.symm.toHomeomorph.toMeasurableEquiv
  have hae_cplx : ∀ᵐ z ∂complexFadingMeasure μ, ‖z‖ ≤ B_H := by
    have hp1 := (measurePreserving_fst (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hae_real
    have hp2 := (measurePreserving_snd (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hae_real
    rw [complexFadingMeasure_def, ae_map_iff eC.measurable.aemeasurable
      (measurableSet_le (by fun_prop) measurable_const)]
    filter_upwards [hp1, hp2] with p h1 h2
    have hsq : ‖eC p‖ ^ 2 ≤ 2 * (H_max : ℝ) ^ 2 := by
      have hre : (eC p).re = p.1 := by change (Complex.equivRealProdCLM.symm p).re = p.1; simp
      have him : (eC p).im = p.2 := by change (Complex.equivRealProdCLM.symm p).im = p.2; simp
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
      nlinarith [abs_le.mp h1, abs_le.mp h2]
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul zero_le_two,
      Real.sqrt_sq (Nat.cast_nonneg _)] at hsqrt
  have hae_norm : ∀ᵐ H ∂P_H, ∀ (t : Fin (iaBlockLen K η)) (e : OffDiagPair K), ‖H t e‖ ≤ B_H := by
    let _ : IsProbabilityMeasure (complexFadingMeasure μ) :=
      isProbabilityMeasure_complexFadingMeasure
    rw [ae_all_iff]; intro t; rw [ae_all_iff]; intro e
    have hmp : MeasurePreserving (fun H : ChannelRealization K (iaBlockLen K η) ↦ H t e) P_H
        (complexFadingMeasure μ) := by
      change MeasurePreserving (fun H ↦ H t e) (channelFadingMeasure K (iaBlockLen K η) μ) _
      rw [channelFadingMeasure_def]
      exact (measurePreserving_eval (fun _ : OffDiagPair K ↦ complexFadingMeasure μ) e).comp
        (measurePreserving_eval (fun _ : Fin (iaBlockLen K η) ↦
          Measure.pi fun _ : OffDiagPair K ↦ complexFadingMeasure μ) t)
    exact hmp.quasiMeasurePreserving.ae hae_cplx
  let A : ℕ → Set (ChannelRealization K (iaBlockLen K η)) :=
    fun n ↦ {H | ¬ goodFading K η hK s₀ B_H ((n + 1 : ℝ)⁻¹) H}
  have hA_meas : ∀ n : ℕ, NullMeasurableSet (A n) P_H := fun n ↦
    (measurableSet_goodFading K η hK s₀ B_H ((n + 1 : ℝ)⁻¹)).compl.nullMeasurableSet
  have hA_anti : Antitone A := fun m n hmn H hHn hgood ↦ hHn ⟨hgood.1, fun k ↦
    lt_of_le_of_lt (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1))
      (hgood.2 k)⟩
  have hinter : P_H (⋂ n : ℕ, A n) = 0 := by
    refine measure_mono_null (fun H hH ↦ ?_)
      (ae_iff.mp (hae_norm.and (ae_rxMatrixEval_det_ne_zero hμ hK hs₀)))
    rintro ⟨hnorm, hdet⟩
    have hex : ∀ k : Fin K, ∃ n : ℕ, (n + 1 : ℝ)⁻¹ < ‖(rxMatrixEval hK s₀ H k).det‖ :=
      fun k ↦ by simpa [one_div] using exists_nat_one_div_lt (norm_pos_iff.mpr (hdet k))
    classical
    choose n hn using hex
    exact (Set.mem_iInter.mp hH (Finset.univ.sup n)) ⟨hnorm, fun k ↦ lt_of_le_of_lt
      (inv_anti₀ (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (Finset.le_sup (Finset.mem_univ k)) 1))
      (hn k)⟩
  have htend : Filter.Tendsto (fun n : ℕ ↦ P_H (A n)) Filter.atTop (nhds 0) := by
    simpa [hinter, Function.comp_def] using
      tendsto_measure_iInter_atTop hA_meas hA_anti ⟨0, measure_ne_top P_H _⟩
  have htend_real : Filter.Tendsto (fun n : ℕ ↦ P_H.real (A n)) Filter.atTop (nhds 0) := by
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
  obtain ⟨N, hN⟩ := (htend_real.eventually (gt_mem_nhds hε)).exists
  exact ⟨((N + 1 : ℝ)⁻¹), by positivity, hN⟩

/-! ### 2. Matrix Inverse Entrywise Bound & Gaussian Noise Second Moment -/

/-- Explicit upper bound on `‖(rxMatrixEval hK s₀ H k)⁻¹ i j‖` on `goodFading`. -/
def invEntryBound (K η : ℕ) (B_H δ : ℝ) : ℝ :=
  δ⁻¹ * (((iaBlockLen K η).factorial : ℝ) *
    (max 1 (rxMatrixNormBound K η B_H)) ^ (iaBlockLen K η))

lemma invEntryBound_def (K η : ℕ) (B_H δ : ℝ) :
    invEntryBound K η B_H δ =
      δ⁻¹ * (((iaBlockLen K η).factorial : ℝ) *
        (max 1 (rxMatrixNormBound K η B_H)) ^ (iaBlockLen K η)) := by
  rfl

private lemma norm_det_le_of_entry_le {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} {B : ℝ}
    (hA : ∀ i j, ‖A i j‖ ≤ B) : ‖A.det‖ ≤ (m.factorial : ℝ) * B ^ m := by
  rw [Matrix.det_apply']
  refine (norm_sum_le (Finset.univ : Finset (Equiv.Perm (Fin m)))
    (fun σ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin m, A (σ i) i)).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin m, A (σ i) i‖ ≤ B ^ m := fun σ ↦ by
    rw [norm_mul]
    have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      cases Int.units_eq_one_or (Equiv.Perm.sign σ) <;> simp_all
    rw [hsign, one_mul, norm_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hA _ _).trans_eq (by simp)
  exact (Finset.sum_le_sum fun σ _ ↦ hterm σ).trans_eq (by simp [Fintype.card_perm])

/-- Entrywise norm bound on `(rxMatrixEval hK s₀ H k)⁻¹` under `goodFading`. -/
theorem norm_rxMatrixEval_inv_entry_le {K η : ℕ} (hK : 5 ≤ K)
    {B_H δ : ℝ} (hBH : 0 ≤ B_H) (hδ : 0 < δ)
    {s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ} (hs₀ : ∀ t s, |s₀ t s| ≤ 1)
    {H : ChannelRealization K (iaBlockLen K η)} (hgood : goodFading K η hK s₀ B_H δ H)
    (k : Fin K) (i j : Fin (iaBlockLen K η)) :
    ‖(rxMatrixEval hK s₀ H k)⁻¹ i j‖ ≤ invEntryBound K η B_H δ := by
  let A := rxMatrixEval hK s₀ H k
  let M : ℝ := max 1 (rxMatrixNormBound K η B_H)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hupd_le : ∀ r c : Fin (iaBlockLen K η), ‖(A.updateRow j (Pi.single i 1)) r c‖ ≤ M := by
    classical
    intro r c
    by_cases hrj : r = j
    · subst hrj; rw [Matrix.updateRow_self]
      by_cases hci : c = i
      · subst hci; simpa [Pi.single_eq_same] using hM1
      · simp [Pi.single_eq_of_ne hci, zero_le_one.trans hM1]
    · rw [Matrix.updateRow_ne hrj]
      exact (norm_rxMatrixEval_le hK hBH hs₀ hgood.1 k r c).trans (le_max_right _ _)
  have hadj_le : ‖A.adjugate i j‖ ≤ ((iaBlockLen K η).factorial : ℝ) * M ^ (iaBlockLen K η) := by
    rw [Matrix.adjugate_apply]; exact norm_det_le_of_entry_le hupd_le
  have hAinv : A⁻¹ i j = A.det⁻¹ * A.adjugate i j := by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [invEntryBound_def]
  change ‖A⁻¹ i j‖ ≤ _
  rw [hAinv, norm_mul, norm_inv]
  exact mul_le_mul (inv_anti₀ hδ (hgood.2 k).le) hadj_le (norm_nonneg _) (inv_nonneg.mpr hδ.le)

/-- Quadratic norm bound on `(rxMatrixEval hK s₀ H k)⁻¹ *ᵥ z` under `goodFading`. -/
theorem norm_rxMatrixEval_inv_mulVec_sq_le {K η : ℕ} (hK : 5 ≤ K)
    {B_H δ : ℝ} (hBH : 0 ≤ B_H) (hδ : 0 < δ)
    {s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ} (hs₀ : ∀ t s, |s₀ t s| ≤ 1)
    {H : ChannelRealization K (iaBlockLen K η)} (hgood : goodFading K η hK s₀ B_H δ H)
    (k : Fin K) (z : Fin (iaBlockLen K η) → ℂ) (i : Fin (iaBlockLen K η)) :
    ‖((rxMatrixEval hK s₀ H k)⁻¹ *ᵥ z) i‖ ^ 2 ≤
      (iaBlockLen K η : ℝ) * (invEntryBound K η B_H δ) ^ 2 *
        ∑ t : Fin (iaBlockLen K η), ‖z t‖ ^ 2 := by
  have h1 : ‖((rxMatrixEval hK s₀ H k)⁻¹ *ᵥ z) i‖ ≤
      invEntryBound K η B_H δ * ∑ t : Fin (iaBlockLen K η), ‖z t‖ := by
    change ‖∑ t : Fin (iaBlockLen K η), (rxMatrixEval hK s₀ H k)⁻¹ i t * z t‖ ≤ _
    refine (norm_sum_le (Finset.univ : Finset (Fin (iaBlockLen K η)))
      (fun t ↦ (rxMatrixEval hK s₀ H k)⁻¹ i t * z t)).trans ?_
    calc ∑ t : Fin (iaBlockLen K η), ‖(rxMatrixEval hK s₀ H k)⁻¹ i t * z t‖
        _ ≤ ∑ t : Fin (iaBlockLen K η), invEntryBound K η B_H δ * ‖z t‖ := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right
            (norm_rxMatrixEval_inv_entry_le hK hBH hδ hs₀ hgood k i t) (norm_nonneg _)
        _ = invEntryBound K η B_H δ * ∑ t : Fin (iaBlockLen K η), ‖z t‖ := by
          rw [← Finset.mul_sum]
  have hsq : ‖((rxMatrixEval hK s₀ H k)⁻¹ *ᵥ z) i‖ ^ 2 ≤
      (invEntryBound K η B_H δ) ^ 2 * (∑ t : Fin (iaBlockLen K η), ‖z t‖) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hcs : (∑ t : Fin (iaBlockLen K η), ‖z t‖) ^ 2 ≤
      (iaBlockLen K η : ℝ) * ∑ t : Fin (iaBlockLen K η), ‖z t‖ ^ 2 := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun t ↦ ‖z t‖))
  exact (hsq.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))).trans_eq (by ring)

/-- Second moment integrability of standard circularly symmetric complex Gaussian noise. -/
theorem integrable_norm_sq_stdComplexGaussian :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) stdComplexGaussian := by
  let e : (Unit → ℂ) ≃ᵐ ℂ := MeasurableEquiv.funUnique Unit ℂ
  rw [stdComplexGaussian_def, integrable_map_measure (by fun_prop) e.measurable.aemeasurable]
  have h := integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Unit → ℂ)
    (1 : Matrix Unit Unit ℂ) ()
  simpa [e, Function.comp_def] using h

/-- Exact second moment `∫ ‖z‖² ∂stdComplexGaussian = 1`. -/
theorem integral_norm_sq_stdComplexGaussian :
    ∫ z : ℂ, ‖z‖ ^ 2 ∂stdComplexGaussian = 1 := by
  let e : (Unit → ℂ) ≃ᵐ ℂ := MeasurableEquiv.funUnique Unit ℂ
  rw [stdComplexGaussian_def, integral_map e.measurable.aemeasurable (by fun_prop)]
  have h := integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Unit → ℂ)
    (Matrix.PosDef.one (n := Unit) (R := ℂ)).posSemidef ()
  simpa [e] using h

/-- Markov noise tail bound on the post-inversion noise coordinate under `goodFading`. -/
theorem noise_tail_prob_le {K η : ℕ} (hK : 5 ≤ K) {B_H δ d : ℝ} (hBH : 0 ≤ B_H)
    (hδ : 0 < δ) (hd : 0 < d) {s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ}
    (hs₀ : ∀ t s, |s₀ t s| ≤ 1) {H : ChannelRealization K (iaBlockLen K η)}
    (hgood : goodFading K η hK s₀ B_H δ H) (k : Fin K) (i : Fin (iaBlockLen K η)) :
    (channelNoiseMeasure K (iaBlockLen K η)).real
        {Z | d ≤ ‖((rxMatrixEval hK s₀ H k)⁻¹ *ᵥ (fun t ↦ Z t k)) i‖} ≤
      ((iaBlockLen K η : ℝ) ^ 2 * (invEntryBound K η B_H δ) ^ 2) / d ^ 2 := by
  let P_Z := channelNoiseMeasure K (iaBlockLen K η)
  let f : (Fin (iaBlockLen K η) → Fin K → ℂ) → ℝ :=
    fun Z ↦ ‖((rxMatrixEval hK s₀ H k)⁻¹ *ᵥ (fun t ↦ Z t k)) i‖ ^ 2
  have hf_meas : Measurable f := by
    have hlin : Measurable fun Z : Fin (iaBlockLen K η) → Fin K → ℂ ↦
        ((rxMatrixEval hK s₀ H k)⁻¹ *ᵥ (fun t ↦ Z t k)) i := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun t _ ↦
        measurable_const.mul ((measurable_pi_apply k).comp (measurable_pi_apply t))
    exact hlin.norm.pow_const 2
  have hmp_coord : ∀ t : Fin (iaBlockLen K η),
      MeasurePreserving (fun Z : Fin (iaBlockLen K η) → Fin K → ℂ ↦ Z t k)
        P_Z stdComplexGaussian := fun t ↦ by
    change MeasurePreserving (fun Z ↦ Z t k) (channelNoiseMeasure K (iaBlockLen K η)) _
    rw [channelNoiseMeasure_def]
    exact (measurePreserving_eval (fun _ : Fin K ↦ stdComplexGaussian) k).comp
      (measurePreserving_eval (fun _ : Fin (iaBlockLen K η) ↦
        Measure.pi fun _ : Fin K ↦ stdComplexGaussian) t)
  have hint_coord : ∀ t : Fin (iaBlockLen K η),
      Integrable (fun Z : Fin (iaBlockLen K η) → Fin K → ℂ ↦ ‖Z t k‖ ^ 2) P_Z := fun t ↦
    (hmp_coord t).integrable_comp_of_integrable integrable_norm_sq_stdComplexGaussian
  let C : ℝ := (iaBlockLen K η : ℝ) * (invEntryBound K η B_H δ) ^ 2
  have hint_dom : Integrable
      (fun Z : Fin (iaBlockLen K η) → Fin K → ℂ ↦ C * ∑ t, ‖Z t k‖ ^ 2) P_Z :=
    (integrable_finsetSum Finset.univ fun t _ ↦ hint_coord t).const_mul C
  have hf_int : Integrable f P_Z :=
    Integrable.mono' hint_dom hf_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun Z ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact norm_rxMatrixEval_inv_mulVec_sq_le hK hBH hδ hs₀ hgood k (fun t ↦ Z t k) i)
  have hint_le : ∫ Z, f Z ∂P_Z ≤ (iaBlockLen K η : ℝ) ^ 2 * (invEntryBound K η B_H δ) ^ 2 := by
    have h1 := integral_mono hf_int hint_dom fun Z ↦
      norm_rxMatrixEval_inv_mulVec_sq_le hK hBH hδ hs₀ hgood k (fun t ↦ Z t k) i
    have hterm : ∀ t : Fin (iaBlockLen K η), ∫ Z, ‖Z t k‖ ^ 2 ∂P_Z = 1 := fun t ↦ by
      rw [← integral_norm_sq_stdComplexGaussian, ← (hmp_coord t).map_eq,
        integral_map (hmp_coord t).measurable.aemeasurable (by fun_prop)]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun t _ ↦ hint_coord t] at h1
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at h1
    exact h1.trans_eq (by dsimp only [C]; ring)
  have hset : {Z : Fin (iaBlockLen K η) → Fin K → ℂ |
        d ≤ ‖((rxMatrixEval hK s₀ H k)⁻¹ *ᵥ (fun t ↦ Z t k)) i‖} = {Z | d ^ 2 ≤ f Z} := by
    ext Z; exact (sq_le_sq₀ hd.le (norm_nonneg _)).symm
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hf_int (d ^ 2)
  rw [← hset] at hmarkov
  exact (le_div_iff₀' (sq_pos_of_pos hd)).mpr (hmarkov.trans hint_le)

/-! ### 3. 2D QAM Constellation, Quantizer, and Single-Block DMC Capacity -/

/-- One-dimensional `Q`-PAM coordinate centered at zero with minimum distance `2 * d`. -/
def gridCoord (Q : ℕ) (d : ℝ) (i : Fin Q) : ℝ :=
  (2 * (i.1 : ℝ) + 1 - (Q : ℝ)) * d

lemma gridCoord_def (Q : ℕ) (d : ℝ) (i : Fin Q) :
    gridCoord Q d i = (2 * (i.1 : ℝ) + 1 - (Q : ℝ)) * d := by rfl

/-- Two-dimensional `Q × Q` QAM grid point in `ℂ`. -/
def gridPt (Q : ℕ) (d : ℝ) (x : Fin Q × Fin Q) : ℂ :=
  ⟨gridCoord Q d x.1, gridCoord Q d x.2⟩

lemma gridPt_def (Q : ℕ) (d : ℝ) (x : Fin Q × Fin Q) :
    gridPt Q d x = ⟨gridCoord Q d x.1, gridCoord Q d x.2⟩ := by rfl

@[simp]
lemma gridPt_re (Q : ℕ) (d : ℝ) (x : Fin Q × Fin Q) :
    (gridPt Q d x).re = gridCoord Q d x.1 := by rfl

@[simp]
lemma gridPt_im (Q : ℕ) (d : ℝ) (x : Fin Q × Fin Q) :
    (gridPt Q d x).im = gridCoord Q d x.2 := by rfl

private lemma abs_gridCoord_le {Q : ℕ} {d : ℝ} (hd : 0 ≤ d) (i : Fin Q) :
    |gridCoord Q d i| ≤ (Q : ℝ) * d := by
  rw [gridCoord_def, abs_mul, abs_of_nonneg hd]
  refine mul_le_mul_of_nonneg_right ?_ hd
  have hi_lt : (i.1 : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast i.2
  have hi_nn : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> linarith

/-- Uniform norm bound `‖gridPt Q d x‖ ≤ Real.sqrt 2 * Q * d` for `0 ≤ d`. -/
theorem gridPt_norm_le {Q : ℕ} {d : ℝ} (hd : 0 ≤ d) (x : Fin Q × Fin Q) :
    ‖gridPt Q d x‖ ≤ Real.sqrt 2 * (Q : ℝ) * d := by
  have hrhs : 0 ≤ Real.sqrt 2 * (Q : ℝ) * d := by positivity
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hrhs]
  refine Real.sqrt_le_sqrt ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, gridPt_re, gridPt_im, ← sq, ← sq]
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_gridCoord_le hd x.1) 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (abs_gridCoord_le hd x.2) 2
  rw [sq_abs] at h1 h2
  have hsqrt2 : (Real.sqrt 2 * (Q : ℝ) * d) ^ 2 = 2 * ((Q : ℝ) * d) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
  linarith

/-- Hard-decision nearest-point quantizer on `ℝ` for the `Q`-PAM grid (`1 ≤ Q`). -/
def qDecCoord (Q : ℕ) (hQ : 1 ≤ Q) (d r : ℝ) : Fin Q :=
  ⟨min (Q - 1) (Int.floor ((r / d + (Q : ℝ)) / 2)).toNat,
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hQ zero_lt_one)⟩

lemma qDecCoord_def (Q : ℕ) (hQ : 1 ≤ Q) (d r : ℝ) :
    qDecCoord Q hQ d r =
      ⟨min (Q - 1) (Int.floor ((r / d + (Q : ℝ)) / 2)).toNat,
        Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hQ zero_lt_one)⟩ := by rfl

/-- Measurability of the 1D hard-decision quantizer `qDecCoord Q hQ d`. -/
theorem measurable_qDecCoord (Q : ℕ) (hQ : 1 ≤ Q) (d : ℝ) :
    Measurable (qDecCoord Q hQ d) := by
  have hcomp : qDecCoord Q hQ d =
      (fun n : ℕ ↦ (⟨min (Q - 1) n, Nat.lt_of_le_of_lt (Nat.min_le_left _ _)
        (Nat.sub_lt hQ zero_lt_one)⟩ : Fin Q)) ∘
        Int.toNat ∘ Int.floor ∘ (fun r : ℝ ↦ (r / d + (Q : ℝ)) / 2) :=
    funext fun r ↦ qDecCoord_def Q hQ d r
  rw [hcomp]
  exact Measurable.of_discrete.comp
    (Measurable.of_discrete.comp (Int.measurable_floor.comp (by fun_prop)))

/-- Componentwise 2D QAM hard-decision quantizer on `ℂ`. -/
def qDec (Q : ℕ) (hQ : 1 ≤ Q) (d : ℝ) (z : ℂ) : Fin Q × Fin Q :=
  (qDecCoord Q hQ d z.re, qDecCoord Q hQ d z.im)

lemma qDec_def (Q : ℕ) (hQ : 1 ≤ Q) (d : ℝ) (z : ℂ) :
    qDec Q hQ d z = (qDecCoord Q hQ d z.re, qDecCoord Q hQ d z.im) := by rfl

@[simp]
lemma qDec_apply (Q : ℕ) (hQ : 1 ≤ Q) (d : ℝ) (z : ℂ) :
    qDec Q hQ d z = (qDecCoord Q hQ d z.re, qDecCoord Q hQ d z.im) := by rfl

/-- Measurability of the 2D QAM quantizer `qDec Q hQ d`. -/
theorem measurable_qDec (Q : ℕ) (hQ : 1 ≤ Q) (d : ℝ) : Measurable (qDec Q hQ d) := by
  rw [show qDec Q hQ d = fun z ↦ (qDecCoord Q hQ d z.re, qDecCoord Q hQ d z.im) from
    funext fun z ↦ qDec_apply Q hQ d z]
  exact ((measurable_qDecCoord Q hQ d).comp Complex.continuous_re.measurable).prodMk
    ((measurable_qDecCoord Q hQ d).comp Complex.continuous_im.measurable)

private lemma qDecCoord_gridCoord_add {Q : ℕ} (hQ : 1 ≤ Q) {d : ℝ} (hd : 0 < d)
    (i : Fin Q) {δ : ℝ} (hδ : |δ| < d) : qDecCoord Q hQ d (gridCoord Q d i + δ) = i := by
  rw [qDecCoord_def, gridCoord_def]; ext; dsimp only
  have hdiv : ((2 * (i.1 : ℝ) + 1 - (Q : ℝ)) * d + δ) / d =
      2 * (i.1 : ℝ) + 1 - (Q : ℝ) + δ / d := by field_simp [hd.ne']
  have h1' : -1 < δ / d := (lt_div_iff₀ hd).mpr (by linarith [(abs_lt.mp hδ).1])
  have h2' : δ / d < 1 := (div_lt_one hd).mpr (abs_lt.mp hδ).2
  have hfloor : Int.floor ((((2 * (i.1 : ℝ) + 1 - (Q : ℝ)) * d + δ) / d + (Q : ℝ)) / 2) =
      (i.1 : ℤ) := by
    rw [hdiv, Int.floor_eq_iff]; exact ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [hfloor, Int.toNat_natCast]; exact min_eq_right (Nat.le_sub_one_of_lt i.2)

/-- Exact QAM symbol recovery under perturbation `‖w‖ < d`. -/
theorem qDec_gridPt_add {Q : ℕ} (hQ : 1 ≤ Q) {d : ℝ} (hd : 0 < d)
    (x : Fin Q × Fin Q) {w : ℂ} (hw : ‖w‖ < d) : qDec Q hQ d (gridPt Q d x + w) = x := by
  rw [qDec_apply]; ext : 1
  · simp only [Complex.add_re, gridPt_re]
    exact qDecCoord_gridCoord_add hQ hd x.1 ((Complex.abs_re_le_norm w).trans_lt hw)
  · simp only [Complex.add_im, gridPt_im]
    exact qDecCoord_gridCoord_add hQ hd x.2 ((Complex.abs_im_le_norm w).trans_lt hw)

/-- Single-block quantized channel output for stream-monomial coordinate `(k, i)` across one
IA block `(H, Z)`, returning `(0, 0)` on fading outage. -/
def iaBlockOutput (K η : ℕ) (hK : 5 ≤ K) (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ)
    (B_H δ : ℝ) (Q : ℕ) (hQ : 1 ≤ Q) (d : ℝ) (k : Fin K) (i : Fin (iaBlockLen K η))
    (x : Fin Q × Fin Q) (H : ChannelRealization K (iaBlockLen K η))
    (Z : Fin (iaBlockLen K η) → Fin K → ℂ) : Fin Q × Fin Q := by
  classical
  exact if goodFading K η hK s₀ B_H δ H then
    qDec Q hQ d (gridPt Q d x + ((rxMatrixEval hK s₀ H k)⁻¹ *ᵥ (fun t ↦ Z t k)) i)
  else (⟨0, hQ⟩, ⟨0, hQ⟩)

lemma iaBlockOutput_def (K η : ℕ) (hK : 5 ≤ K) (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ)
    (B_H δ : ℝ) (Q : ℕ) (hQ : 1 ≤ Q) (d : ℝ) (k : Fin K) (i : Fin (iaBlockLen K η))
    (x : Fin Q × Fin Q) (H : ChannelRealization K (iaBlockLen K η))
    (Z : Fin (iaBlockLen K η) → Fin K → ℂ) :
    iaBlockOutput K η hK s₀ B_H δ Q hQ d k i x H Z = by
      classical
      exact if goodFading K η hK s₀ B_H δ H then
        qDec Q hQ d (gridPt Q d x + ((rxMatrixEval hK s₀ H k)⁻¹ *ᵥ (fun t ↦ Z t k)) i)
      else (⟨0, hQ⟩, ⟨0, hQ⟩) := by rfl

lemma iaBlockOutput_of_good {K η : ℕ} {hK : 5 ≤ K}
    {s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ} {B_H δ : ℝ} (Q : ℕ) (hQ : 1 ≤ Q) (d : ℝ)
    (k : Fin K) (i : Fin (iaBlockLen K η)) (x : Fin Q × Fin Q)
    {H : ChannelRealization K (iaBlockLen K η)} (hgood : goodFading K η hK s₀ B_H δ H)
    (Z : Fin (iaBlockLen K η) → Fin K → ℂ) :
    iaBlockOutput K η hK s₀ B_H δ Q hQ d k i x H Z =
      qDec Q hQ d (gridPt Q d x + ((rxMatrixEval hK s₀ H k)⁻¹ *ᵥ (fun t ↦ Z t k)) i) := by
  classical
  rw [iaBlockOutput_def]; exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hgood)

lemma iaBlockOutput_of_not_good {K η : ℕ} {hK : 5 ≤ K}
    {s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ} {B_H δ : ℝ} (Q : ℕ) (hQ : 1 ≤ Q) (d : ℝ)
    (k : Fin K) (i : Fin (iaBlockLen K η)) (x : Fin Q × Fin Q)
    {H : ChannelRealization K (iaBlockLen K η)} (hbad : ¬ goodFading K η hK s₀ B_H δ H)
    (Z : Fin (iaBlockLen K η) → Fin K → ℂ) :
    iaBlockOutput K η hK s₀ B_H δ Q hQ d k i x H Z = (⟨0, hQ⟩, ⟨0, hQ⟩) := by
  classical
  rw [iaBlockOutput_def]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hbad h)

private lemma measurable_rxMatrixEval_inv_entry {K η : ℕ} (hK : 5 ≤ K)
    (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ) (k : Fin K) (i j : Fin (iaBlockLen K η)) :
    Measurable fun H : ChannelRealization K (iaBlockLen K η) ↦
      (rxMatrixEval hK s₀ H k)⁻¹ i j := by
  have hformula :
      (fun H : ChannelRealization K (iaBlockLen K η) ↦ (rxMatrixEval hK s₀ H k)⁻¹ i j) =
        fun H ↦ (rxMatrixEval hK s₀ H k).det⁻¹ *
          ((rxMatrixEval hK s₀ H k).updateRow j (Pi.single i 1)).det := by
    ext H
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv, Matrix.adjugate_apply]
  rw [hformula]
  refine (measurable_rxMatrixEval_det hK s₀ k).inv.mul ?_
  simp_rw [Matrix.det_apply']
  refine Finset.measurable_sum _ fun σ _ ↦ Measurable.const_mul
    (Finset.measurable_prod _ fun r _ ↦ ?_) _
  by_cases hrj : σ r = j
  · subst hrj; simp [Matrix.updateRow_self]
  · simp_rw [Matrix.updateRow_ne hrj]; exact measurable_rxMatrixEval_entry hK s₀ k (σ r) r

private lemma measurable_postInvNoise {K η : ℕ} (hK : 5 ≤ K)
    (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ) (k : Fin K) (i : Fin (iaBlockLen K η)) :
    Measurable fun p : ChannelRealization K (iaBlockLen K η) ×
        (Fin (iaBlockLen K η) → Fin K → ℂ) ↦
      ((rxMatrixEval hK s₀ p.1 k)⁻¹ *ᵥ (fun t ↦ p.2 t k)) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun t _ ↦
    ((measurable_rxMatrixEval_inv_entry hK s₀ k i t).comp measurable_fst).mul
      ((measurable_pi_apply k).comp ((measurable_pi_apply t).comp measurable_snd))

/-- Joint measurability of `iaBlockOutput` in `(H, Z)`. -/
theorem measurable_iaBlockOutput (K η : ℕ) (hK : 5 ≤ K)
    (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ) (B_H δ : ℝ) (Q : ℕ) (hQ : 1 ≤ Q) (d : ℝ)
    (k : Fin K) (i : Fin (iaBlockLen K η)) (x : Fin Q × Fin Q) :
    Measurable (fun p : ChannelRealization K (iaBlockLen K η) ×
        (Fin (iaBlockLen K η) → Fin K → ℂ) ↦
      iaBlockOutput K η hK s₀ B_H δ Q hQ d k i x p.1 p.2) := by
  classical
  rw [show (fun p : ChannelRealization K (iaBlockLen K η) ×
        (Fin (iaBlockLen K η) → Fin K → ℂ) ↦
        iaBlockOutput K η hK s₀ B_H δ Q hQ d k i x p.1 p.2) =
      fun p ↦ if goodFading K η hK s₀ B_H δ p.1 then
        qDec Q hQ d (gridPt Q d x + ((rxMatrixEval hK s₀ p.1 k)⁻¹ *ᵥ (fun t ↦ p.2 t k)) i)
      else (⟨0, hQ⟩, ⟨0, hQ⟩) from funext fun p ↦ iaBlockOutput_def _ _ _ _ _ _ _ _ _ _ _ _ _ _]
  exact Measurable.ite ((measurableSet_goodFading K η hK s₀ B_H δ).preimage measurable_fst)
    ((measurable_qDec Q hQ d).comp (measurable_const.add (measurable_postInvNoise hK s₀ k i)))
    measurable_const

/-- Induced discrete memoryless channel on `Fin Q × Fin Q` for stream-monomial coordinate `(k, i)`
over one IA block. -/
def iaDiscreteChannel (K η : ℕ) (hK : 5 ≤ K) (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ)
    (B_H δ : ℝ) (Q : ℕ) (hQ : 1 ≤ Q) (d : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (k : Fin K) (i : Fin (iaBlockLen K η)) :
    DiscreteChannel (Fin Q × Fin Q) (Fin Q × Fin Q) :=
  fun x ↦
    let _ : IsProbabilityMeasure (channelFadingMeasure K (iaBlockLen K η) μ) :=
      isProbabilityMeasure_channelFadingMeasure K (iaBlockLen K η)
    (((channelFadingMeasure K (iaBlockLen K η) μ).prod
        (channelNoiseMeasure K (iaBlockLen K η))).map
      (fun p ↦ iaBlockOutput K η hK s₀ B_H δ Q hQ d k i x p.1 p.2)).toPMF

lemma iaDiscreteChannel_def (K η : ℕ) (hK : 5 ≤ K) (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ)
    (B_H δ : ℝ) (Q : ℕ) (hQ : 1 ≤ Q) (d : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (k : Fin K) (i : Fin (iaBlockLen K η)) (x : Fin Q × Fin Q) :
    iaDiscreteChannel K η hK s₀ B_H δ Q hQ d μ k i x =
      let _ : IsProbabilityMeasure (channelFadingMeasure K (iaBlockLen K η) μ) :=
        isProbabilityMeasure_channelFadingMeasure K (iaBlockLen K η)
      (((channelFadingMeasure K (iaBlockLen K η) μ).prod
          (channelNoiseMeasure K (iaBlockLen K η))).map
        (fun p ↦ iaBlockOutput K η hK s₀ B_H δ Q hQ d k i x p.1 p.2)).toPMF := by rfl

/-- Underlying probability measure of `iaDiscreteChannel ... x` equals the pushforward of the
joint fading-and-noise measure by `iaBlockOutput`. -/
theorem iaDiscreteChannel_toMeasure (K η : ℕ) (hK : 5 ≤ K)
    (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ) (B_H δ : ℝ) (Q : ℕ) (hQ : 1 ≤ Q) (d : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : Fin K) (i : Fin (iaBlockLen K η))
    (x : Fin Q × Fin Q) :
    (iaDiscreteChannel K η hK s₀ B_H δ Q hQ d μ k i x).toMeasure =
      ((channelFadingMeasure K (iaBlockLen K η) μ).prod
          (channelNoiseMeasure K (iaBlockLen K η))).map
        (fun p ↦ iaBlockOutput K η hK s₀ B_H δ Q hQ d k i x p.1 p.2) := by
  let _ : IsProbabilityMeasure (channelFadingMeasure K (iaBlockLen K η) μ) :=
    isProbabilityMeasure_channelFadingMeasure K (iaBlockLen K η)
  rw [iaDiscreteChannel_def, Measure.toPMF_toMeasure]

/-- Diagonal transition lower bound for `iaDiscreteChannel` from outage and Markov noise tail. -/
theorem iaDiscreteChannel_diag_ge {K η : ℕ} (hK : 5 ≤ K)
    {s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ} (hs₀ : ∀ t s, |s₀ t s| ≤ 1)
    {B_H δ : ℝ} (hBH : 0 ≤ B_H) (hδ : 0 < δ) {Q : ℕ} (hQ : 1 ≤ Q) {d : ℝ} (hd : 0 < d)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : Fin K) (i : Fin (iaBlockLen K η))
    (x : Fin Q × Fin Q) :
    1 - ((channelFadingMeasure K (iaBlockLen K η) μ).real
          {H | ¬ goodFading K η hK s₀ B_H δ H} +
        ((iaBlockLen K η : ℝ) ^ 2 * (invEntryBound K η B_H δ) ^ 2) / d ^ 2) ≤
      (iaDiscreteChannel K η hK s₀ B_H δ Q hQ d μ k i x x).toReal := by
  let P_H := channelFadingMeasure K (iaBlockLen K η) μ
  let _ : IsProbabilityMeasure P_H := isProbabilityMeasure_channelFadingMeasure K (iaBlockLen K η)
  let P_Z := channelNoiseMeasure K (iaBlockLen K η)
  let Wx := iaDiscreteChannel K η hK s₀ B_H δ Q hQ d μ k i x
  let E_err : Set (ChannelRealization K (iaBlockLen K η) × (Fin (iaBlockLen K η) → Fin K → ℂ)) :=
    {p | iaBlockOutput K η hK s₀ B_H δ Q hQ d k i x p.1 p.2 ≠ x}
  let E_bad : Set (ChannelRealization K (iaBlockLen K η) × (Fin (iaBlockLen K η) → Fin K → ℂ)) :=
    {p | ¬ goodFading K η hK s₀ B_H δ p.1}
  let E_noise :
      Set (ChannelRealization K (iaBlockLen K η) × (Fin (iaBlockLen K η) → Fin K → ℂ)) :=
    {p | goodFading K η hK s₀ B_H δ p.1 ∧
      d ≤ ‖((rxMatrixEval hK s₀ p.1 k)⁻¹ *ᵥ (fun t ↦ p.2 t k)) i‖}
  have hsub : E_err ⊆ E_bad ∪ E_noise := fun ⟨H, Z⟩ hp ↦ by
    by_cases hgood : goodFading K η hK s₀ B_H δ H
    · refine Or.inr ⟨hgood, ?_⟩
      by_contra hlt; push Not at hlt; apply hp
      rw [iaBlockOutput_of_good Q hQ d k i x hgood Z]; exact qDec_gridPt_add hQ hd x hlt
    · exact Or.inl hgood
  have hE_noise_meas : MeasurableSet E_noise :=
    ((measurableSet_goodFading K η hK s₀ B_H δ).preimage measurable_fst).inter
      (measurableSet_le measurable_const (measurable_postInvNoise hK s₀ k i).norm)
  have hbad_meas : (P_H.prod P_Z).real E_bad = P_H.real {H | ¬ goodFading K η hK s₀ B_H δ H} := by
    have hE_eq : E_bad = {H | ¬ goodFading K η hK s₀ B_H δ H} ×ˢ Set.univ := by
      ext ⟨H, Z⟩; simp [E_bad]
    rw [Measure.real, hE_eq, Measure.prod_prod, measure_univ, mul_one, Measure.real]
  let cNoise : ℝ := ((iaBlockLen K η : ℝ) ^ 2 * (invEntryBound K η B_H δ) ^ 2) / d ^ 2
  have hcNoise_nn : 0 ≤ cNoise := by
    have hinv : 0 ≤ invEntryBound K η B_H δ := by
      rw [invEntryBound_def]
      exact mul_nonneg (inv_nonneg.mpr hδ.le) (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _))
    positivity
  have hnoise_meas : (P_H.prod P_Z).real E_noise ≤ cNoise := by
    rw [Measure.real, Measure.prod_apply hE_noise_meas]
    have hslice : ∀ H : ChannelRealization K (iaBlockLen K η),
        P_Z (Prod.mk H ⁻¹' E_noise) ≤ ENNReal.ofReal cNoise := fun H ↦ by
      by_cases hgood : goodFading K η hK s₀ B_H δ H
      · have hpre : Prod.mk H ⁻¹' E_noise =
            {Z | d ≤ ‖((rxMatrixEval hK s₀ H k)⁻¹ *ᵥ (fun t ↦ Z t k)) i‖} := by
          ext Z; simp [E_noise, hgood]
        have htail := noise_tail_prob_le hK hBH hδ hd hs₀ hgood k i
        rw [Measure.real] at htail
        rw [hpre]
        exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P_Z _) hcNoise_nn).mpr htail
      · have hpre : Prod.mk H ⁻¹' E_noise = ∅ := by ext Z; simp [E_noise, hgood]
        simp [hpre]
    exact ENNReal.toReal_le_of_le_ofReal hcNoise_nn ((lintegral_mono hslice).trans_eq (by simp))
  have herr_prob : (P_H.prod P_Z).real E_err = 1 - (Wx x).toReal := by
    have hmap_compl : Wx.toMeasure ({x}ᶜ : Set (Fin Q × Fin Q)) = (P_H.prod P_Z) E_err := by
      rw [iaDiscreteChannel_toMeasure, Measure.map_apply
        (measurable_iaBlockOutput K η hK s₀ B_H δ Q hQ d k i x) (measurableSet_singleton x).compl]
      rfl
    have hle1 : Wx.toMeasure {x} ≤ 1 := by
      simpa [measure_univ] using Wx.toMeasure.mono (Set.subset_univ ({x} : Set (Fin Q × Fin Q)))
    rw [Measure.real, ← hmap_compl,
      measure_compl (measurableSet_singleton x) (measure_ne_top Wx.toMeasure _),
      measure_univ (μ := Wx.toMeasure), ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top,
      ENNReal.toReal_one, PMF.toMeasure_apply_singleton Wx x (measurableSet_singleton x)]
  have h1 : (P_H.prod P_Z) E_err ≤ (P_H.prod P_Z) E_bad + (P_H.prod P_Z) E_noise :=
    (measure_mono hsub).trans (measure_union_le E_bad E_noise)
  have hle_sum : (P_H.prod P_Z).real E_err ≤
      (P_H.prod P_Z).real E_bad + (P_H.prod P_Z).real E_noise := by
    rw [Measure.real, Measure.real, Measure.real,
      ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
  linarith

/-- Information capacity lower bound for `iaDiscreteChannel` via Fano's inequality at `n = 1`
applied to the identity block code on `Fin Q × Fin Q`. -/
theorem le_infoCapacity_iaDiscreteChannel {K η : ℕ} (hK : 5 ≤ K)
    (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ) (B_H δ : ℝ) {Q : ℕ} (hQ : 1 ≤ Q) (d : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : Fin K) (i : Fin (iaBlockLen K η))
    {ε_blk : ℝ} (hdiag : ∀ x : Fin Q × Fin Q,
      1 - ε_blk ≤ (iaDiscreteChannel K η hK s₀ B_H δ Q hQ d μ k i x x).toReal) :
    (1 - ε_blk) * Real.logb 2 (((Q * Q : ℕ) : ℝ)) - 1 ≤
      infoCapacity (iaDiscreteChannel K η hK s₀ B_H δ Q hQ d μ k i) := by
  let W := iaDiscreteChannel K η hK s₀ B_H δ Q hQ d μ k i
  let _ : Nonempty (Fin Q × Fin Q) := ⟨(⟨0, hQ⟩, ⟨0, hQ⟩)⟩
  let eQ : Fin (Q * Q) ≃ Fin Q × Fin Q := finProdFinEquiv.symm
  let C_id : ChannelBlockCode (Fin Q × Fin Q) (Fin Q × Fin Q) 1 (Q * Q) :=
    { encoder := fun m _ ↦ eQ m, decoder := fun y ↦ eQ.symm (y 0) }
  have hcw : ∀ m : Fin (Q * Q), codeWordError W C_id m ≤ ε_blk := fun m ↦ by
    rw [codeWordError_def]
    let u := Equiv.funUnique (Fin 1) (Fin Q × Fin Q)
    rw [← u.symm.sum_comp]
    have hterm : ∀ z : Fin Q × Fin Q,
        (if C_id.decoder (u.symm z) ≠ m then
            (dmcExtend 1 W (C_id.encoder m) (u.symm z)).toReal else 0) =
          if z ≠ eQ m then (W (eQ m) z).toReal else 0 := fun z ↦ by
      have hdec : C_id.decoder (u.symm z) = eQ.symm z := rfl
      have hpi : dmcExtend 1 W (C_id.encoder m) (u.symm z) = W (eQ m) z := by
        rw [dmcExtend_apply, PMF.pi_apply, Fintype.prod_unique]; rfl
      rw [hdec, hpi]
      by_cases hz : z = eQ m
      · subst hz; simp
      · have hne : eQ.symm z ≠ m := fun h ↦ hz (eQ.symm_apply_eq.mp h)
        simp [hne, hz]
    simp_rw [hterm]
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin Q × Fin Q))
      (fun z ↦ (W (eQ m) z).toReal) (Finset.mem_univ (eQ m))
    rw [(W (eQ m)).sum_toReal_eq_one] at hsplit
    have hcompl : (∑ z : Fin Q × Fin Q, if z ≠ eQ m then (W (eQ m) z).toReal else 0) =
        ∑ z ∈ Finset.univ.erase (eQ m), (W (eQ m) z).toReal := by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext z; simp [Finset.mem_erase]) fun _ _ ↦ rfl
    rw [hcompl]; linarith [hdiag (eQ m)]
  have hM : 0 < Q * Q := Nat.mul_pos hQ hQ
  have havg : avgBlockError W C_id ≤ ε_blk := by
    rw [avgBlockError_def, div_le_iff₀ (Nat.cast_pos.mpr hM)]
    exact (Finset.sum_le_sum fun m _ ↦ hcw m).trans_eq (by simp [mul_comm])
  have hfano := one_sub_avgBlockError_mul_logb_le hM W C_id
  rw [Nat.cast_one, one_mul] at hfano
  have hlog_nn : 0 ≤ Real.logb 2 (((Q * Q : ℕ) : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.succ_le_of_lt hM)
  have hmul := mul_le_mul_of_nonneg_right
    (by linarith : 1 - ε_blk ≤ 1 - avgBlockError W C_id) hlog_nn
  change (1 - ε_blk) * Real.logb 2 (((Q * Q : ℕ) : ℝ)) - 1 ≤ infoCapacity W
  linarith

end Papers.arxiv_2601_11844
