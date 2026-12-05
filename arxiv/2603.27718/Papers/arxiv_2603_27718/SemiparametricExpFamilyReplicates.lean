module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "Induced
   replication and the assessment of models", arXiv:2603.27718 (v3),
   https://arxiv.org/abs/2603.27718. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2603_27718.FisherConfidence
public import Papers.arxiv_2603_27718.SemiparametricExpFamilyGaussian
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Quantile

/-!
# Gaussian Conditional PIT Replicates, Formal Refutation of Proposition 5.3, and Sharp Repair

Analytical and probabilistic machinery for Section 5 (`propReplicates`,
`inducedRepl20261115.tex:473-495`) and Appendix C (`inducedRepl20261115.tex:1038-1049`) of
H. S. Battey and N. Reid, *Induced replication and the assessment of models* (`arXiv:2603.27718v3`),
under standard Lean axioms. Proposition 5.3 results are stated directly on `gaussPartCondCDF` and
`gaussApproxPartCondCDF` (which agree definitionally with `gaussTrueFisherStat` and
`gaussFisherStat`).
-/

public section

namespace Papers.arxiv_2603_27718

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

/-! ### Gaussian PIT score, standardized block residuals, and block independence -/

/-- Fisher negative log-score `-2 * log Φ(z)` on standard normal scale. -/
noncomputable def gaussPitScore (z : ℝ) : ℝ := -2 * Real.log (cdf (gaussianReal 0 1) z)

theorem gaussPitScore_def :
    gaussPitScore = fun z ↦ -2 * Real.log (cdf (gaussianReal 0 1) z) := by rfl

@[simp] theorem gaussPitScore_apply (z : ℝ) :
    gaussPitScore z = -2 * Real.log (cdf (gaussianReal 0 1) z) := by rfl

/-- Standardized within-block residual `Z_j = (V_j - E[V_j | S_j]) / √σ_j²`. -/
noncomputable def gaussBlockStdZ {n : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ) (I_j : Finset (Fin n))
    (β : ℝ) (y : Fin n → ℝ) : ℝ :=
  (gaussBlockStatV t I_j y - gaussPartCondMean t x h I_j β (gaussBlockStatS I_j y)) /
    √(gaussCondVarReal t I_j)

theorem gaussBlockStdZ_def {n : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ) (I_j : Finset (Fin n))
    (β : ℝ) : gaussBlockStdZ t x h I_j β = fun y ↦
      (gaussBlockStatV t I_j y - gaussPartCondMean t x h I_j β (gaussBlockStatS I_j y)) /
        √(gaussCondVarReal t I_j) := by rfl

@[simp] theorem gaussBlockStdZ_apply {n : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ) (I_j : Finset (Fin n))
    (β : ℝ) (y : Fin n → ℝ) : gaussBlockStdZ t x h I_j β y =
      (gaussBlockStatV t I_j y - gaussPartCondMean t x h I_j β (gaussBlockStatS I_j y)) /
        √(gaussCondVarReal t I_j) := by rfl

/-- Standardized block bias shift `d_j = Δμ_j / √σ_j²`. -/
noncomputable def gaussBlockShiftD {n : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (I_j : Finset (Fin n)) : ℝ :=
  gaussRegDeltaMu t x h I_j / √(gaussCondVarReal t I_j)

theorem gaussBlockShiftD_def {n : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ) (I_j : Finset (Fin n)) :
    gaussBlockShiftD t x h I_j = gaussRegDeltaMu t x h I_j / √(gaussCondVarReal t I_j) := by rfl

@[simp] theorem gaussBlockShiftD_apply {n : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (I_j : Finset (Fin n)) :
    gaussBlockShiftD t x h I_j = gaussRegDeltaMu t x h I_j / √(gaussCondVarReal t I_j) := by rfl

private lemma gaussBlockStdZ_eq_affine {n : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (I_j : Finset (Fin n)) (β : ℝ) : let σ := √(gaussCondVarReal t I_j)
    gaussBlockStdZ t x h I_j β = fun y ↦
      (∑ i ∈ I_j, ((t i - gaussTreatedSum t I_j / (I_j.card : ℝ)) / σ) * y i) -
        ((gaussCondVarReal t I_j * β + gaussRegDeltaMu t x h I_j) / σ) := by
  intro σ; ext y; simp only [gaussBlockStdZ_apply, gaussBlockStatV_apply, gaussPartCondMean_apply,
    gaussBlockStatS_apply, div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum]; dsimp only [σ]; ring

private lemma hasLaw_cdf_gaussianReal_zero_one :
    HasLaw (cdf (gaussianReal 0 1)) (uniformMeasure 0 1) (gaussianReal 0 1) := by
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  refine ⟨(monotone_cdf (gaussianReal 0 1)).measurable.aemeasurable, ?_⟩
  rw [Measure.cdf_map_eq_volume_restrict (gaussianReal 0 1), uniformMeasure_eq_smul, sub_zero,
    ENNReal.ofReal_one, inv_one, one_smul, Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma hasLaw_weighted_sum_pi_gaussianReal {n : ℕ} (μ w : Fin n → ℝ) (s : Finset (Fin n)) :
    HasLaw (fun y : Fin n → ℝ ↦ ∑ i ∈ s, w i * y i)
      (gaussianReal (∑ i ∈ s, w i * μ i) ((∑ i ∈ s, w i ^ 2).toNNReal))
      (Measure.pi fun i ↦ gaussianReal (μ i) 1) := by
  classical
  let P := Measure.pi fun i ↦ gaussianReal (μ i) 1
  have hind := iIndepFun_pi (μ := fun i ↦ gaussianReal (μ i) 1)
    (X := fun i (y : ℝ) ↦ w i * y) fun _ ↦ (measurable_const.mul measurable_id).aemeasurable
  induction s using Finset.induction_on with
  | empty => exact ⟨aemeasurable_const, by simp [Measure.map_const, measure_univ]⟩
  | @insert a s ha ih =>
    have ha_law : HasLaw (fun y : Fin n → ℝ ↦ w a * y a)
        (gaussianReal (w a * μ a) (w a ^ 2).toNNReal) P := by
      have hm := gaussianReal_const_mul
        ((measurePreserving_eval (fun i ↦ gaussianReal (μ i) 1) a).hasLaw) (w a)
      rwa [show NNReal.mk (w a ^ 2) (sq_nonneg _) * 1 = (w a ^ 2).toNNReal by
        ext; simp [sq_nonneg]] at hm
    have hind_sa := (hind.indepFun_finsetSum_of_notMem
      (fun i ↦ measurable_const.mul (measurable_pi_apply i)) ha).symm
    change (fun y : Fin n → ℝ ↦ w a * y a) ⟂ᵢ[P] (∑ j ∈ s, fun y : Fin n → ℝ ↦ w j * y j)
      at hind_sa
    rw [show (∑ j ∈ s, fun y : Fin n → ℝ ↦ w j * y j) = fun y ↦ ∑ j ∈ s, w j * y j from
      funext fun y ↦ Finset.sum_apply y s _] at hind_sa
    have hfun : (fun y : Fin n → ℝ ↦ ∑ i ∈ insert a s, w i * y i) =
        (fun y ↦ w a * y a) + (fun y ↦ ∑ i ∈ s, w i * y i) := by
      ext y; simp only [Pi.add_apply, Finset.sum_insert ha]
    refine ⟨by rw [hfun]; exact ha_law.aemeasurable.add ih.aemeasurable, ?_⟩
    rw [hfun, gaussianReal_add_gaussianReal_of_indepFun hind_sa ha_law ih, Finset.sum_insert ha,
      Finset.sum_insert ha]; congr 1; ext; simp [sq_nonneg, Finset.sum_nonneg]

private lemma sum_sq_binary_eq {n : ℕ} {t : Fin n → ℝ} (ht : IsBinaryTreatment t)
    (I_j : Finset (Fin n)) : ∑ i ∈ I_j, t i ^ 2 = gaussTreatedSum t I_j := by
  rw [gaussTreatedSum_apply]; exact Finset.sum_congr rfl fun i _ ↦
    ((isBinaryTreatment_iff t).mp ht i).elim (fun h0 ↦ by simp [h0]) (fun h1 ↦ by simp [h1])

private lemma sum_sq_centered_eq_gaussCondVarReal {n : ℕ} {t : Fin n → ℝ} (ht : IsBinaryTreatment t)
    (I_j : Finset (Fin n)) (hc : I_j.card ≠ 0) :
    ∑ i ∈ I_j, (t i - gaussTreatedSum t I_j / (I_j.card : ℝ)) ^ 2 = gaussCondVarReal t I_j := by
  have hcard : (I_j.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
  have hmid : ∑ i ∈ I_j, 2 * t i * (gaussTreatedSum t I_j / (I_j.card : ℝ)) =
      2 * gaussTreatedSum t I_j ^ 2 / (I_j.card : ℝ) := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← gaussTreatedSum_apply]; ring
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_sq_binary_eq ht I_j, hmid,
    Finset.sum_const, nsmul_eq_mul]; rw [gaussCondVarReal_apply, gaussControlSum_apply]
  field_simp [hcard]; ring

/-- Under the true Gaussian SPEF model, `gaussBlockStdZ` has standard normal law `N(0, 1)`. -/
theorem hasLaw_gaussBlockStdZ {n : ℕ} {t : Fin n → ℝ} (ht : IsBinaryTreatment t)
    (x : Fin n → ℝ) (h : ℝ → ℝ) (I_j : Finset (Fin n)) (β : ℝ)
    (hvar : 0 < gaussCondVarReal t I_j) :
    HasLaw (gaussBlockStdZ t x h I_j β) (gaussianReal 0 1)
      (trueRegJointMeasure volume gaussianLocCarrier t x h β) := by
  have hc : I_j.card ≠ 0 :=
    fun h0 ↦ by simp [Finset.card_eq_zero.mp h0, gaussCondVarReal_apply] at hvar
  have hc_pos : (0 : ℝ) < I_j.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
  let σ := √(gaussCondVarReal t I_j)
  let w : Fin n → ℝ := fun i ↦ (t i - gaussTreatedSum t I_j / (I_j.card : ℝ)) / σ
  let c := (gaussCondVarReal t I_j * β + gaussRegDeltaMu t x h I_j) / σ
  have hw_sq : (∑ i ∈ I_j, w i ^ 2).toNNReal = 1 := by
    simp only [w, div_pow, ← Finset.sum_div, sum_sq_centered_eq_gaussCondVarReal ht I_j hc, σ,
      Real.sq_sqrt hvar.le, div_self hvar.ne', Real.toNNReal_one]
  have hw_mean : ∑ i ∈ I_j, w i * semiparamRegNatParam t h x β i = c := by
    have h1 : ∑ i ∈ I_j, (t i - gaussTreatedSum t I_j / (I_j.card : ℝ)) * (t i * β) =
        gaussCondVarReal t I_j * β := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, show ∀ i, t i * (t i * β) = t i ^ 2 * β from
        fun _ ↦ by ring, ← Finset.sum_mul, sum_sq_binary_eq ht I_j, show ∀ i,
        gaussTreatedSum t I_j / (I_j.card : ℝ) * (t i * β) =
        (gaussTreatedSum t I_j / (I_j.card : ℝ) * β) * t i from fun _ ↦ by ring,
        ← Finset.mul_sum, ← gaussTreatedSum_apply, gaussCondVarReal_apply, gaussControlSum_apply]
      field_simp [hc_pos.ne']
    simp only [w, semiparamRegNatParam_apply, mul_add, div_mul_eq_mul_div, ← Finset.sum_div,
      Finset.sum_add_distrib, h1, ← gaussRegDeltaMu_apply, c, add_div]
  rw [gaussBlockStdZ_eq_affine, trueRegJointMeasure_def]; simp_rw [spefMeasure_gaussianLoc]
  simpa only [hw_mean, hw_sq, sub_self] using gaussianReal_sub_const
    (hasLaw_weighted_sum_pi_gaussianReal (fun i ↦ semiparamRegNatParam t h x β i) w I_j) c

private lemma iIndepFun_blockSigma_pi {n m : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (S : Fin m → Finset (Fin n))
    (hdisj : ∀ a b, a ≠ b → Disjoint (S a) (S b)) {F : Fin m → (Fin n → ℝ) → ℝ}
    (hF : ∀ j, Measurable[blockSigma (fun i (y : Fin n → ℝ) ↦ y i) (S j : Set (Fin n))] (F j)) :
    iIndepFun F (Measure.pi μ) := by
  classical
  have hZ := iIndepFun_pi (μ := μ) fun _ ↦ measurable_id.aemeasurable
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro T sets hsets
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    have hdisjU : Disjoint (S a : Set (Fin n)) (⋃ j ∈ T, (S j : Set (Fin n))) := by
      simp only [Set.disjoint_iUnion_right]
      exact fun j hj ↦ Finset.disjoint_coe.mpr (hdisj a j fun h ↦ ha (h ▸ hj))
    have hindep := indep_blockSigma_of_disjoint hZ (fun i ↦ measurable_pi_apply i) hdisjU
    rw [Finset.set_biInter_insert, Finset.prod_insert ha,
      (hindep.indepSet_of_measurableSet ((hF a) (hsets a (Finset.mem_insert_self a T)))
        (Finset.measurableSet_biInter T fun j hj ↦ (blockSigma_mono
          (Set.subset_iUnion₂_of_subset j hj Subset.rfl)) _
          ((hF j) (hsets j (Finset.mem_insert_of_mem hj))))).measure_inter_eq_mul,
      ih fun j hj ↦ hsets j (Finset.mem_insert_of_mem hj)]

theorem iIndepFun_gaussBlockStdZ {n m : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ) (block : Fin n → Fin m)
    (β : ℝ) : iIndepFun (fun j y ↦ gaussBlockStdZ t x h (partBlock block j) β y)
      (trueRegJointMeasure volume gaussianLocCarrier t x h β) := by
  rw [trueRegJointMeasure_def]; simp_rw [spefMeasure_gaussianLoc]
  refine iIndepFun_blockSigma_pi _ (partBlock block) (fun a b hab ↦
    Finset.disjoint_left.mpr fun i ha hb ↦ hab (by
      rw [← (mem_partBlock_iff block a i).mp ha, (mem_partBlock_iff block b i).mp hb])) fun j ↦ ?_
  rw [gaussBlockStdZ_eq_affine]
  exact (Finset.measurable_sum _ fun _ hi ↦ measurable_const.mul
    (measurable_blockSigma_of_mem (Z := fun i (y : Fin n → ℝ) ↦ y i) hi)).sub measurable_const

/-! ### Calculus, Mills ratio, and growth bounds for `gaussPitScore` -/

private lemma gaussPitScore_pos (z : ℝ) : 0 < gaussPitScore z := by
  rw [gaussPitScore_apply]; linarith [Real.log_neg (cdf_gaussianReal_pos 0 one_ne_zero z)
    (cdf_gaussianReal_lt_one 0 one_ne_zero z)]

private lemma strictAnti_gaussPitScore : StrictAnti gaussPitScore := fun _ _ hab ↦ by
  simp only [gaussPitScore_apply]; linarith [Real.log_lt_log (cdf_gaussianReal_pos 0 one_ne_zero _)
    (strictMono_cdf_gaussianReal 0 one_ne_zero hab)]

private lemma continuous_gaussPitScore : Continuous gaussPitScore := by
  rw [gaussPitScore_def]
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact continuous_const.mul (Continuous.log (Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1))
    fun z ↦ (cdf_gaussianReal_pos 0 one_ne_zero z).ne')

private lemma gaussPitScore_hasDerivAt (z : ℝ) :
    HasDerivAt gaussPitScore (-2 * (millsRatio (-z))⁻¹) z := by
  have heq : -2 * (gaussianPDFReal 0 1 z / cdf (gaussianReal 0 1) z) =
    -2 * (millsRatio (-z))⁻¹ := by
    rw [millsRatio_def, gaussianQ_eq_cdf_neg, neg_neg, gaussianPDFReal_zero_neg, inv_div]
  rw [gaussPitScore_def, ← heq]
  exact (((hasDerivAt_cdf_gaussianReal 0 one_ne_zero z).log
    (cdf_gaussianReal_pos 0 one_ne_zero z).ne').const_mul (-2)).congr_deriv (by ring)

private lemma deriv_gaussPitScore_eq (z : ℝ) :
    deriv gaussPitScore z = -2 * (millsRatio (-z))⁻¹ := (gaussPitScore_hasDerivAt z).deriv

private lemma gaussPitScore_deriv_hasDerivAt (z : ℝ) :
    HasDerivAt (deriv gaussPitScore) (2 * (z * millsRatio (-z) + 1) / millsRatio (-z) ^ 2) z := by
  rw [show deriv gaussPitScore = fun u ↦ -2 * (millsRatio (-u))⁻¹ from
    funext deriv_gaussPitScore_eq]
  have hm : HasDerivAt (fun u ↦ millsRatio (-u)) (z * millsRatio (-z) + 1) z :=
    (((hasDerivAt_millsRatio (-z)).comp z (hasDerivAt_id z).neg).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  exact ((hm.inv (millsRatio_ne_zero (-z))).const_mul (-2)).congr_deriv (by ring)

private lemma gaussPitScore_secondDeriv_bounds (z : ℝ) :
    0 < deriv (deriv gaussPitScore) z ∧ deriv (deriv gaussPitScore) z < 2 := by
  rw [(gaussPitScore_deriv_hasDerivAt z).deriv]; have hm := millsRatio_pos (-z)
  refine ⟨div_pos (mul_pos two_pos (by linarith [mul_millsRatio_lt_one (-z)])) (sq_pos_of_pos hm),
    (div_lt_iff₀ (sq_pos_of_pos hm)).mpr ?_⟩
  have hs := sampford_strict_inequality (-z); rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal] at hs
  have hφ : 0 < gaussianPDFReal 0 1 (-z) ^ 2 :=
    sq_pos_of_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero)
  have hmul : (millsRatio (-z) ^ 2 - z * millsRatio (-z) - 1) * gaussianPDFReal 0 1 (-z) ^ 2 =
      (millsRatio (-z) * gaussianPDFReal 0 1 (-z)) ^ 2 +
        millsRatio (-z) * gaussianPDFReal 0 1 (-z) * gaussianPDFReal 0 1 (-z) * (-z) -
        gaussianPDFReal 0 1 (-z) ^ 2 := by ring
  nlinarith [mul_pos_iff.mp (hmul ▸ hs)]

private lemma strictMono_deriv_gaussPitScore : StrictMono (deriv gaussPitScore) :=
  strictMono_of_deriv_pos fun z ↦ (gaussPitScore_secondDeriv_bounds z).1

private lemma abs_deriv_gaussPitScore_le (z : ℝ) : |deriv gaussPitScore z| ≤ 2 * (1 + |z|) := by
  rw [deriv_gaussPitScore_eq, abs_mul, abs_neg, abs_two, abs_inv, abs_of_pos (millsRatio_pos (-z))]
  have hbm := two_div_sqrt_add_lt_millsRatio (-z)
  have hsqrt_gt : |z| < √((-z) ^ 2 + 4) := by
    rw [← Real.sqrt_sq (abs_nonneg z)]; exact Real.sqrt_lt_sqrt (sq_nonneg _)
      (by nlinarith [sq_abs z])
  have hden_pos : 0 < √((-z) ^ 2 + 4) + (-z) := by linarith [le_abs_self z]
  have hinv : (millsRatio (-z))⁻¹ < (√((-z) ^ 2 + 4) + (-z)) / 2 := by
    rw [inv_lt_iff_one_lt_mul₀ (millsRatio_pos (-z))]
    have hmul := mul_lt_mul_of_pos_right hbm hden_pos
    rw [div_mul_cancel₀ _ hden_pos.ne'] at hmul; linarith
  have hsqrt_le : √((-z) ^ 2 + 4) ≤ |z| + 2 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_abs z, neg_sq z, abs_nonneg z]
  linarith [neg_le_abs z]

private lemma abs_gaussPitScore_sub_le (z d : ℝ) :
    |gaussPitScore (z + d) - gaussPitScore z| ≤ 2 * (1 + |z| + |d|) * |d| := by
  let a := min z (z + d); let b := max z (z + d)
  have hbound : ∀ u ∈ Icc a b, ‖deriv gaussPitScore u‖ ≤ 2 * (1 + |z| + |d|) := fun u hu ↦ by
    rw [Real.norm_eq_abs]; refine (abs_deriv_gaussPitScore_le u).trans ?_
    have hu_abs : |u| ≤ |z| + |d| := abs_le.mpr ⟨(le_min (by linarith [neg_le_abs z, abs_nonneg d])
      (by linarith [neg_le_abs z, neg_le_abs d])).trans hu.1, hu.2.trans (max_le
      (by linarith [le_abs_self z, abs_nonneg d]) (by linarith [le_abs_self z, le_abs_self d]))⟩
    linarith
  simpa only [Real.norm_eq_abs, add_sub_cancel_left] using
    (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
      (fun u _ ↦ (gaussPitScore_hasDerivAt u).differentiableAt) hbound
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩

private lemma abs_gaussPitScore_le (z : ℝ) :
    |gaussPitScore z| ≤ (gaussPitScore 0 + 4) * (1 + z ^ 2) := by
  have hm := abs_gaussPitScore_sub_le 0 z; rw [zero_add, abs_zero, add_zero] at hm
  have h1 : (1 + |z|) * |z| ≤ 2 * (1 + z ^ 2) := by nlinarith [sq_abs z, sq_nonneg (|z| - 1)]
  have htri : |gaussPitScore z| ≤ |gaussPitScore z - gaussPitScore 0| + gaussPitScore 0 := by
    simpa only [sub_zero, abs_of_nonneg (gaussPitScore_pos 0).le] using
      abs_sub_le (gaussPitScore z) (gaussPitScore 0) 0
  nlinarith [sq_nonneg z, gaussPitScore_pos 0]

private lemma integrable_abs_pow_gaussianReal (k : ℕ) :
    Integrable (fun z : ℝ ↦ |z| ^ k) (gaussianReal 0 1) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · exact ((memLp_id_gaussianReal (μ := 0) (v := 1) k).integrable_norm_pow hk).congr
      (Eventually.of_forall fun _ ↦ by simp)

private lemma norm_integral_le_poly {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1))
    {a b c e : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e)
    (hpt : ∀ z, |f z| ≤ a + b * |z| + c * z ^ 2 + e * |z| ^ 3) :
    |∫ z, f z ∂gaussianReal 0 1| ≤ a + b + c + 4 * e := by
  let μ : Measure ℝ := gaussianReal 0 1; have h1 := integrable_abs_gaussianReal 0 1
  have h2 : Integrable (fun z : ℝ ↦ z ^ 2) μ :=
    (integrable_abs_pow_gaussianReal 2).congr (Eventually.of_forall fun z ↦ sq_abs z)
  have h3 := integrable_abs_pow_gaussianReal 3
  have hint4 : Integrable (fun z : ℝ ↦ z ^ 4) μ := (integrable_abs_pow_gaussianReal 4).congr
    (Eventually.of_forall fun z ↦ by dsimp only; rw [show |z| ^ 4 =
      (|z| ^ 2) ^ 2 by ring, sq_abs]; ring)
  have hm1 : ∫ z, |z| ∂μ ≤ 1 := by
    rw [integral_abs_gaussianReal]
    exact Real.sqrt_le_one.mpr (div_le_one_of_le₀ (by simp [Real.two_le_pi]) Real.pi_pos.le)
  have hm3 : ∫ z, |z| ^ 3 ∂μ ≤ 4 := by
    have hm4 : ∫ z, z ^ 4 ∂μ = 3 := by simpa using integral_sub_pow_four_gaussianReal 0 1
    have hle := integral_mono h3 ((integrable_const (1 : ℝ)).add hint4) fun z ↦ by
      rcases le_or_gt |z| 1 with hle1 | hgt1
      · exact (pow_le_one₀ (abs_nonneg z) hle1).trans (le_add_of_nonneg_right (by positivity))
      · have hz4 : |z| ^ 4 = z ^ 4 := by rw [show |z| ^ 4 = (|z| ^ 2) ^ 2 by ring, sq_abs]; ring
        have h34 : |z| ^ 3 ≤ |z| ^ 4 := by
          calc |z| ^ 3 = |z| ^ 3 * 1 := (mul_one _).symm
            _ ≤ |z| ^ 3 * |z| := mul_le_mul_of_nonneg_left hgt1.le (by positivity)
            _ = |z| ^ 4 := by ring
        change |z| ^ 3 ≤ 1 + z ^ 4; linarith
    change ∫ z, |z| ^ 3 ∂μ ≤ ∫ z, (1 + z ^ 4) ∂μ at hle
    rw [integral_add (integrable_const 1) hint4, hm4, integral_const, measureReal_def,
      measure_univ, ENNReal.toReal_one, one_smul] at hle; linarith
  have h01 : Integrable (fun z ↦ a + b * |z|) μ := (integrable_const a).add (h1.const_mul b)
  have h012 : Integrable (fun z ↦ a + b * |z| + c * z ^ 2) μ := h01.add (h2.const_mul c)
  have h0123 : Integrable (fun z ↦ a + b * |z| + c * z ^ 2 + e * |z| ^ 3) μ :=
    h012.add (h3.const_mul e)
  have hpoly : ∫ z, (a + b * |z| + c * z ^ 2 + e * |z| ^ 3) ∂μ ≤ a + b + c + 4 * e := by
    rw [integral_add h012 (h3.const_mul e), integral_add h01 (h2.const_mul c),
      integral_add (integrable_const a) (h1.const_mul b), integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_smul, show ∫ z, z ^ 2 ∂μ = 1 by simpa using integral_sq_gaussianReal 0 1]; nlinarith
  exact (norm_integral_le_integral_norm f).trans ((integral_mono hf.norm h0123 hpt).trans hpoly)

private lemma memLp_gaussPitScore_shift (d : ℝ) :
    MemLp (fun z : ℝ ↦ gaussPitScore (z + d)) 2 (gaussianReal 0 1) := by
  have hm : AEStronglyMeasurable (fun z : ℝ ↦ gaussPitScore (z + d)) (gaussianReal 0 1) :=
    (continuous_gaussPitScore.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]; let K := gaussPitScore 0 + 4
  have hK : 0 ≤ K := add_nonneg (gaussPitScore_pos 0).le (by norm_num)
  refine (((integrable_const (2 * (1 + 2 * d ^ 2) ^ 2)).add
    ((integrable_abs_pow_gaussianReal 4).const_mul 8)).const_mul (K ^ 2)).mono' (hm.pow 2)
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : |gaussPitScore (z + d)| ≤ K * ((1 + 2 * d ^ 2) + 2 * z ^ 2) :=
    (abs_gaussPitScore_le (z + d)).trans (by nlinarith [sq_nonneg (z - d), sq_nonneg (z + d)])
  have h2 : gaussPitScore (z + d) ^ 2 ≤ K ^ 2 * ((1 + 2 * d ^ 2) + 2 * z ^ 2) ^ 2 := by
    rw [← sq_abs (gaussPitScore (z + d)), ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hz4 : (z ^ 2) ^ 2 = |z| ^ 4 := by rw [← sq_abs z]; ring
  exact h2.trans (mul_le_mul_of_nonneg_left
    (by dsimp only [Pi.add_apply]; nlinarith [sq_nonneg ((1 + 2 * d ^ 2) - 2 * z ^ 2), hz4])
    (sq_nonneg K))

private lemma memLp_gaussPitScore : MemLp gaussPitScore 2 (gaussianReal 0 1) :=
  (memLp_gaussPitScore_shift 0).ae_eq (Eventually.of_forall fun _ ↦ by simp)

/-! ### Mean and variance lower bounds under small positive shifts -/

private lemma integral_gaussPitScore_eq_two : ∫ z, gaussPitScore z ∂gaussianReal 0 1 = 2 := by
  have hlaw := hasLaw_two_mul_negLogScore_uniform hasLaw_cdf_gaussianReal_zero_one
  rw [show gaussPitScore = fun z ↦ 2 * negLogScore (cdf (gaussianReal 0 1) z) from
      funext fun z ↦ by simp [gaussPitScore_apply, negLogScore_apply],
    hlaw.integral_eq, integral_id_chiSquaredMeasure zero_le_two]

private lemma variance_gaussPitScore_eq_four : Var[gaussPitScore; gaussianReal 0 1] = 4 := by
  have hlaw := hasLaw_two_mul_negLogScore_uniform hasLaw_cdf_gaussianReal_zero_one
  rw [show gaussPitScore = fun z ↦ 2 * negLogScore (cdf (gaussianReal 0 1) z) from
      funext fun z ↦ by simp [gaussPitScore_apply, negLogScore_apply],
    ← variance_id_map hlaw.aemeasurable, hlaw.map_eq,
    variance_id_chiSquaredMeasure zero_le_two]; norm_num

private lemma integral_gaussPitScore_sub_ge :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ d ∈ Icc (0 : ℝ) 1,
      c₀ * d ≤ ∫ z, gaussPitScore z ∂gaussianReal 0 1 -
        ∫ z, gaussPitScore (z + d) ∂gaussianReal 0 1 := by
  let μ : Measure ℝ := gaussianReal 0 1
  refine ⟨2 * gaussianPDFReal 0 1 2 * (cdf μ 1 - cdf μ 0),
    mul_pos (mul_pos two_pos (gaussianPDFReal_pos 0 1 2 one_ne_zero))
      (sub_pos.mpr (strictMono_cdf_gaussianReal 0 one_ne_zero zero_lt_one)), fun d hd ↦ ?_⟩
  have hdiff_pt : ∀ z ∈ Icc (0 : ℝ) 1,
      2 * gaussianPDFReal 0 1 2 * d ≤ gaussPitScore z - gaussPitScore (z + d) := fun z hz ↦ by
    have hftc := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (a := z) (b := z + d)
      (g := fun s ↦ -gaussPitScore s) (g' := fun s ↦ -deriv gaussPitScore s)
      (φ := fun _ ↦ 2 * gaussianPDFReal 0 1 2) (by linarith [hd.1])
      continuous_gaussPitScore.neg.continuousOn
      (fun s _ ↦ ((gaussPitScore_hasDerivAt s).neg.hasDerivWithinAt).congr_deriv
        (by rw [deriv_gaussPitScore_eq]))
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) fun s hs ↦ by
        rw [deriv_gaussPitScore_eq, millsRatio_def, gaussianQ_eq_cdf_neg, neg_neg,
          gaussianPDFReal_zero_neg, show -(-2 * (cdf μ s / gaussianPDFReal 0 1 s)⁻¹) =
            2 * gaussianPDFReal 0 1 s / cdf μ s by field_simp,
          le_div_iff₀ (cdf_gaussianReal_pos 0 one_ne_zero s)]
        have hφ := antitoneOn_gaussianPDFReal 0 1 (hz.1.trans hs.1.le) (by norm_num : (0 : ℝ) ≤ 2)
          (hs.2.le.trans (by linarith [hz.2, hd.2]))
        nlinarith [cdf_le_one μ s, gaussianPDFReal_pos 0 1 2 one_ne_zero]
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hftc; linarith
  let L_pt : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator fun _ ↦ 2 * gaussianPDFReal 0 1 2 * d
  have hint0 := memLp_gaussPitScore.integrable one_le_two
  have hintd := (memLp_gaussPitScore_shift d).integrable one_le_two
  have hint_mono := integral_mono ((integrable_const (2 * gaussianPDFReal 0 1 2 * d)).indicator
    measurableSet_Icc) (hint0.sub hintd) fun z ↦ by
      by_cases hz : z ∈ Icc (0 : ℝ) 1
      · change L_pt z ≤ gaussPitScore z - gaussPitScore (z + d)
        simpa only [L_pt, indicator_of_mem hz] using hdiff_pt z hz
      · change L_pt z ≤ gaussPitScore z - gaussPitScore (z + d)
        rw [show L_pt z = 0 from indicator_of_notMem hz _]
        exact sub_nonneg.mpr (strictAnti_gaussPitScore.antitone (by linarith [hd.1]))
  change ∫ z, L_pt z ∂μ ≤ ∫ z, (gaussPitScore z - gaussPitScore (z + d)) ∂μ at hint_mono
  rw [integral_sub hint0 hintd, integral_indicator measurableSet_Icc, setIntegral_const,
    smul_eq_mul, measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero zero_le_one
      Ioo_subset_Icc_self le_rfl] at hint_mono
  simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one] at hint_mono; linarith

private lemma variance_eq_half_integral_prod {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {h : ℝ → ℝ} (hh : MemLp h 2 μ) :
    Var[h; μ] = (1 / 2 : ℝ) * ∫ p : ℝ × ℝ, (h p.1 - h p.2) ^ 2 ∂(μ.prod μ) := by
  have h1 := hh.comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := μ))
  have h2 := hh.comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := μ))
  have h11 : Integrable (fun p : ℝ × ℝ ↦ h p.1 * h p.1) (μ.prod μ) := h1.integrable_mul h1
  have h12 : Integrable (fun p : ℝ × ℝ ↦ h p.1 * h p.2) (μ.prod μ) := h1.integrable_mul h2
  have h22 : Integrable (fun p : ℝ × ℝ ↦ h p.2 * h p.2) (μ.prod μ) := h2.integrable_mul h2
  have h11sub : Integrable (fun p : ℝ × ℝ ↦ h p.1 * h p.1 - 2 * (h p.1 * h p.2)) (μ.prod μ) :=
    h11.sub (h12.const_mul 2)
  have h0 : ∫ p : ℝ × ℝ, (h p.1 - h p.2) ^ 2 ∂(μ.prod μ) =
      ∫ p : ℝ × ℝ, ((h p.1 * h p.1 - 2 * (h p.1 * h p.2)) + h p.2 * h p.2) ∂(μ.prod μ) :=
    integral_congr_ae (Eventually.of_forall fun p ↦ by ring)
  rw [h0, integral_add h11sub h22, integral_sub h11 (h12.const_mul 2),
    integral_const_mul, integral_prod _ h11, integral_prod _ h22, integral_prod_mul h h,
    variance_eq_sub hh]
  simp [sq, Pi.pow_apply]; ring

private lemma hasDerivAt_gaussPitScore_shift_diff (x y s : ℝ) :
    HasDerivAt (fun t ↦ gaussPitScore (x + t) - gaussPitScore (y + t))
      (deriv gaussPitScore (x + s) - deriv gaussPitScore (y + s)) s :=
  (((gaussPitScore_hasDerivAt (x + s)).comp s ((hasDerivAt_id s).const_add x)).sub
    ((gaussPitScore_hasDerivAt (y + s)).comp s
      ((hasDerivAt_id s).const_add y))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv
    (by rw [deriv_gaussPitScore_eq (x + s), deriv_gaussPitScore_eq (y + s)]; ring)

private lemma variance_gaussPitScore_sub_ge :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ d ∈ Icc (0 : ℝ) 1,
      c₁ * d ≤ Var[gaussPitScore; gaussianReal 0 1] -
        Var[fun z ↦ gaussPitScore (z + d); gaussianReal 0 1] := by
  let μ : Measure ℝ := gaussianReal 0 1; let S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (3 : ℝ) 4
  have hS_pos : 0 < (μ.prod μ).real S := by
    have hb : ∀ a b : ℝ, a < b → 0 < (μ (Icc a b)).toReal := fun a b hab ↦ by
      rw [← Measure.real_def, measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero hab.le
        Ioo_subset_Icc_self le_rfl]
      simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one]
      exact sub_pos.mpr (strictMono_cdf_gaussianReal 0 one_ne_zero hab)
    rw [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul]
    exact mul_pos (hb 0 1 zero_lt_one) (hb 3 4 (by norm_num))
  let δ := (deriv gaussPitScore 3 - deriv gaussPitScore 2) * (gaussPitScore 1 - gaussPitScore 3)
  have hδ_pos : 0 < δ := mul_pos (sub_pos.mpr (strictMono_deriv_gaussPitScore (by norm_num)))
    (sub_pos.mpr (strictAnti_gaussPitScore (by norm_num)))
  refine ⟨(1 / 2 : ℝ) * (μ.prod μ).real S * δ, by positivity, fun d hd ↦ ?_⟩
  let F₀ : ℝ × ℝ → ℝ := fun p ↦ (gaussPitScore p.1 - gaussPitScore p.2) ^ 2
  let Fd : ℝ × ℝ → ℝ := fun p ↦ (gaussPitScore (p.1 + d) - gaussPitScore (p.2 + d)) ^ 2
  have hF_int : ∀ {f : ℝ → ℝ}, MemLp f 2 μ →
      Integrable (fun p : ℝ × ℝ ↦ (f p.1 - f p.2) ^ 2) (μ.prod μ) := fun hf ↦
    ((hf.comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := μ))).sub
      (hf.comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := μ)))).integrable_sq
  have hdiff_anti : ∀ {x y : ℝ}, x < y →
      gaussPitScore (x + d) - gaussPitScore (y + d) ≤ gaussPitScore x - gaussPitScore y := fun _ ↦
    by simpa only [add_zero] using (antitone_of_deriv_nonpos
      (fun s ↦ (hasDerivAt_gaussPitScore_shift_diff _ _ s).differentiableAt) fun s ↦ by
        rw [(hasDerivAt_gaussPitScore_shift_diff _ _ s).deriv]
        exact sub_nonpos.mpr (strictMono_deriv_gaussPitScore (by linarith)).le) hd.1
  have hle_ord : ∀ (x y : ℝ), x < y → (gaussPitScore (x + d) - gaussPitScore (y + d)) ^ 2 ≤
      (gaussPitScore x - gaussPitScore y) ^ 2 := fun x y hxy ↦ by
    have h1 := hdiff_anti hxy
    have h2 : 0 ≤ gaussPitScore (x + d) - gaussPitScore (y + d) :=
      sub_nonneg.mpr (strictAnti_gaussPitScore (by linarith)).le
    nlinarith
  have hB_le : ∀ p, S.indicator (fun _ ↦ δ * d) p ≤ F₀ p - Fd p := fun p ↦ by
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp]
      have hxy : p.1 < p.2 := by linarith [hp.1.2, hp.2.1]
      have hu_lb : gaussPitScore 1 - gaussPitScore 3 ≤ gaussPitScore p.1 - gaussPitScore p.2 := by
        linarith [strictAnti_gaussPitScore.antitone hp.1.2,
          strictAnti_gaussPitScore.antitone hp.2.1]
      have hv_nn : 0 ≤ gaussPitScore (p.1 + d) - gaussPitScore (p.2 + d) :=
        sub_nonneg.mpr (strictAnti_gaussPitScore (by linarith)).le
      have h_lin : (deriv gaussPitScore 3 - deriv gaussPitScore 2) * d ≤
          (gaussPitScore p.1 - gaussPitScore p.2) -
            (gaussPitScore (p.1 + d) - gaussPitScore (p.2 + d)) := by
        rcases eq_or_lt_of_le hd.1 with rfl | hd_pos
        · simp
        · let ψ : ℝ → ℝ := fun s ↦ gaussPitScore (p.1 + s) - gaussPitScore (p.2 + s)
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ _ hd_pos
            ((continuous_gaussPitScore.comp (continuous_const.add continuous_id)).sub
              (continuous_gaussPitScore.comp (continuous_const.add continuous_id))).continuousOn
            fun s _ ↦ hasDerivAt_gaussPitScore_shift_diff p.1 p.2 s
          have h1 : deriv gaussPitScore (p.1 + c) ≤ deriv gaussPitScore 2 :=
            strictMono_deriv_gaussPitScore.monotone (by linarith [hp.1.2, hc.2, hd.2])
          have h2 : deriv gaussPitScore 3 ≤ deriv gaussPitScore (p.2 + c) :=
            strictMono_deriv_gaussPitScore.monotone (by linarith [hp.2.1, hc.1])
          have hdiv : (ψ d - ψ 0) / (d - 0) ≤ deriv gaussPitScore 2 - deriv gaussPitScore 3 := by
            rw [← hslope]; linarith
          rw [sub_zero,
            div_le_iff₀ hd_pos] at hdiv; dsimp only [ψ] at hdiv; simp only [add_zero] at hdiv
          linarith
      dsimp only [F₀, Fd, δ]
      linarith [mul_le_mul h_lin (by linarith : gaussPitScore 1 - gaussPitScore 3 ≤
          (gaussPitScore p.1 - gaussPitScore p.2) +
            (gaussPitScore (p.1 + d) - gaussPitScore (p.2 + d)))
        (sub_pos.mpr (strictAnti_gaussPitScore (by norm_num))).le (by linarith [hdiff_anti hxy])]
    · rw [indicator_of_notMem hp]
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · exact sub_nonneg.mpr (hle_ord p.1 p.2 hlt)
      · simp [F₀, Fd, heq]
      · rw [show F₀ p = (gaussPitScore p.2 - gaussPitScore p.1) ^ 2 by dsimp [F₀]; ring,
          show Fd p = (gaussPitScore (p.2 + d) - gaussPitScore (p.1 + d)) ^ 2 by dsimp [Fd]; ring]
        exact sub_nonneg.mpr (hle_ord p.2 p.1 hgt)
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hF₀ := hF_int memLp_gaussPitScore; have hFd := hF_int (memLp_gaussPitScore_shift d)
  have hmono := integral_mono ((integrable_const (δ * d)).indicator hS_meas) (hF₀.sub hFd) hB_le
  change _ ≤ ∫ p, (F₀ p - Fd p) ∂(μ.prod μ) at hmono
  rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, integral_sub hF₀ hFd] at hmono
  change _ ≤ Var[gaussPitScore; μ] - Var[fun z ↦ gaussPitScore (z + d); μ]
  rw [variance_eq_half_integral_prod memLp_gaussPitScore,
    variance_eq_half_integral_prod (memLp_gaussPitScore_shift d)]; linarith

/-! ### Balanced witness design, single-block upper bounds, and Cauchy-Schwarz shift bounds -/

/-- Balanced 50/50 design on `m` equally spaced bins with `r` treated and `r` control units. -/
def balancedReplT (m r : ℕ) (i : Fin (m * (2 * r))) : ℝ :=
  if ((finProdFinEquiv.symm i).2 : ℕ) < r then 1 else 0

/-- Covariate vector for the balanced 50/50 witness design, placing treated units at bin
midpoints `(j + 1/2) / m` and control units at left endpoints `j / m`. -/
noncomputable def balancedReplX (m r : ℕ) (i : Fin (m * (2 * r))) : ℝ :=
  let p := finProdFinEquiv.symm i
  if (p.2 : ℕ) < r then ((p.1 : ℝ) + 1 / 2) / (m : ℝ) else (p.1 : ℝ) / (m : ℝ)

/-- Bin assignment map for the balanced 50/50 witness design on `m` blocks of size `2 * r`. -/
def balancedReplBlock (m r : ℕ) (i : Fin (m * (2 * r))) : Fin m := (finProdFinEquiv.symm i).1

theorem balancedReplT_def (m r : ℕ) :
    balancedReplT m r = fun i ↦ if ((finProdFinEquiv.symm i).2 : ℕ) < r then 1 else 0 := by rfl

theorem balancedReplX_def (m r : ℕ) :
    balancedReplX m r = fun i ↦ let p := finProdFinEquiv.symm i
      if (p.2 : ℕ) < r then ((p.1 : ℝ) + 1 / 2) / (m : ℝ) else (p.1 : ℝ) / (m : ℝ) := by rfl

theorem balancedReplBlock_def (m r : ℕ) :
    balancedReplBlock m r = fun i ↦ (finProdFinEquiv.symm i).1 := by rfl

@[simp] theorem balancedReplT_apply (m r : ℕ) (i : Fin (m * (2 * r))) :
    balancedReplT m r i = if ((finProdFinEquiv.symm i).2 : ℕ) < r then 1 else 0 := by rfl

@[simp] theorem balancedReplX_apply (m r : ℕ) (i : Fin (m * (2 * r))) :
    balancedReplX m r i = let p := finProdFinEquiv.symm i
      if (p.2 : ℕ) < r then ((p.1 : ℝ) + 1 / 2) / (m : ℝ) else (p.1 : ℝ) / (m : ℝ) := by rfl

@[simp] theorem balancedReplBlock_apply (m r : ℕ) (i : Fin (m * (2 * r))) :
    balancedReplBlock m r i = (finProdFinEquiv.symm i).1 := by rfl

private lemma sum_partBlock_balancedRepl {m r : ℕ} (j : Fin m) (f : Fin (m * (2 * r)) → ℝ) :
    ∑ i ∈ partBlock (balancedReplBlock m r) j, f i =
      ∑ q : Fin (2 * r), f (finProdFinEquiv (j, q)) :=
  Finset.sum_bij (fun i _ ↦ (finProdFinEquiv.symm i).2) (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ hi₁ i₂ hi₂ heq ↦ finProdFinEquiv.symm.injective (Prod.ext
      (((mem_partBlock_iff _ j i₁).mp hi₁).trans ((mem_partBlock_iff _ j i₂).mp hi₂).symm) heq))
    (fun q _ ↦ ⟨finProdFinEquiv (j, q), (mem_partBlock_iff _ j _).mpr (by simp), by simp⟩)
    fun i hi ↦ by conv_lhs => rw [← finProdFinEquiv.apply_symm_apply i,
      show finProdFinEquiv.symm i = (j, (finProdFinEquiv.symm i).2) from
        Prod.ext ((mem_partBlock_iff _ j i).mp hi) rfl]

private lemma sum_fin_two_mul_ite {r : ℕ} (a b : ℝ) :
    ∑ q : Fin (2 * r), (if (q : ℕ) < r then a else b) = (r : ℝ) * a + (r : ℝ) * b := by
  rw [← Fintype.sum_equiv (finCongr (two_mul r)).symm _ (fun q ↦ if (q : ℕ) < r then a else b)
    (fun _ ↦ rfl), Fin.sum_univ_add]
  have h1 : ∑ q : Fin r, (if (q : ℕ) < r then a else b) = (r : ℝ) * a := by
    rw [Finset.sum_congr rfl fun (q : Fin r) _ ↦ ite_eq_left_iff.mpr fun h ↦ (h q.isLt).elim]; simp
  have h2 : ∑ q : Fin r, (if (Fin.natAdd r q : ℕ) < r then a else b) = (r : ℝ) * b := by
    rw [Finset.sum_congr rfl fun (q : Fin r) _ ↦ ite_eq_right_iff.mpr fun h ↦ by simp at h]; simp
  rw [show ∑ q : Fin r, (if ((finCongr (two_mul r)).symm (Fin.castAdd r q) : ℕ) < r then a else b) =
      ∑ q : Fin r, (if (q : ℕ) < r then a else b) from rfl,
    show ∑ q : Fin r, (if ((finCongr (two_mul r)).symm (Fin.natAdd r q) : ℕ) < r then a else b) =
      ∑ q : Fin r, (if (Fin.natAdd r q : ℕ) < r then a else b) from rfl, h1, h2]

theorem balancedReplDesign_eval {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    let t := balancedReplT m r; let x := balancedReplX m r; let block := balancedReplBlock m r
    IsBinaryTreatment t ∧ HolderOnWith 1 1 (id : ℝ → ℝ) (Icc 0 1) ∧
    IsEquallySpacedPartition m x block ∧ (∀ j : Fin m, (partBlock block j).card = 2 * r) ∧
    (∀ j : Fin m, gaussTreatedSum t (partBlock block j) = r ∧
      gaussControlSum t (partBlock block j) = r ∧
      gaussCondVarReal t (partBlock block j) = (r : ℝ) / 2) ∧
    (∀ j : Fin m, gaussRegDeltaMu t x id (partBlock block j) = (r : ℝ) / (4 * (m : ℝ))) ∧
    (∀ j : Fin m, gaussBlockShiftD t x id (partBlock block j) = √(r : ℝ) / (2 * √2 * (m : ℝ))) := by
  intro t x block
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have ht : IsBinaryTreatment t := (isBinaryTreatment_iff t).mpr fun i ↦ by
    change balancedReplT m r i = 0 ∨
      balancedReplT m r i = 1; rw [balancedReplT_apply]; split_ifs <;> simp
  have hpart : IsEquallySpacedPartition m x block := (isEquallySpacedPartition_iff m x block).mpr
    fun i ↦ by
      simp only [x, block, balancedReplX_apply, balancedReplBlock_apply, mem_Icc]
      split_ifs <;> constructor <;> gcongr <;> norm_num
  have hcard : ∀ j : Fin m, (partBlock block j).card = 2 * r := fun j ↦
    Nat.cast_injective (by simpa [block] using
      sum_partBlock_balancedRepl (m := m) (r := r) j (fun _ ↦ (1 : ℝ)) :
      ((partBlock block j).card : ℝ) = _)
  have hsums : ∀ j : Fin m, gaussTreatedSum t (partBlock block j) = r ∧
      gaussControlSum t (partBlock block j) = r ∧
      gaussCondVarReal t (partBlock block j) = (r : ℝ) / 2 := fun j ↦ by
    have hn1 : gaussTreatedSum t (partBlock block j) = r := by
      rw [gaussTreatedSum_apply, sum_partBlock_balancedRepl j t]
      simp only [t, balancedReplT_apply, Equiv.symm_apply_apply]; rw [sum_fin_two_mul_ite 1 0]; ring
    have hc1 : gaussControlSum t (partBlock block j) = r := by
      rw [gaussControlSum_apply, hn1, hcard j]; push_cast; ring
    exact ⟨hn1, hc1, by rw [gaussCondVarReal_apply, hn1, hc1, hcard j]; push_cast; field_simp⟩
  have hΔ : ∀ j : Fin m, gaussRegDeltaMu t x id (partBlock block j) = (r : ℝ) / (4 * (m : ℝ)) :=
    fun j ↦ by
      obtain ⟨hn1, _, _⟩ := hsums j
      rw [gaussRegDeltaMu_apply, hn1, hcard j, sum_partBlock_balancedRepl j]
      simp only [t, x, balancedReplT_apply, balancedReplX_apply, Equiv.symm_apply_apply, id_eq]
      have hcongr : ∑ q : Fin (2 * r), ((if (q : ℕ) < r then (1 : ℝ) else 0) -
          (r : ℝ) / ((2 * r : ℕ) : ℝ)) * (if (q : ℕ) < r then ((j : ℝ) + 1 / 2) / (m : ℝ)
            else (j : ℝ) / (m : ℝ)) =
          ∑ q : Fin (2 * r), (if (q : ℕ) < r then (1 - (r : ℝ) / ((2 * r : ℕ) : ℝ)) *
            (((j : ℝ) + 1 / 2) / (m : ℝ)) else (0 - (r : ℝ) / ((2 * r : ℕ) : ℝ)) *
            ((j : ℝ) / (m : ℝ))) :=
        Finset.sum_congr rfl fun (q : Fin (2 * r)) _ ↦ by split_ifs <;> rfl
      rw [hcongr, sum_fin_two_mul_ite]; push_cast; field_simp; ring
  refine ⟨ht, fun _ _ _ _ ↦ by simp, hpart, hcard, hsums, hΔ, fun j ↦ ?_⟩
  rw [gaussBlockShiftD_apply, hΔ j, (hsums j).2.2, Real.sqrt_div (Nat.cast_nonneg r)]
  field_simp [hm_pos.ne', (Real.sqrt_pos.mpr hr_pos).ne', (Real.sqrt_pos.mpr two_pos).ne']
  rw [Real.sq_sqrt hr_pos.le, Real.sq_sqrt zero_le_two]; ring

private lemma abs_mean_gaussPitScore_shift_le (d : ℝ) :
    |∫ z, gaussPitScore (z + d) ∂gaussianReal 0 1 - ∫ z, gaussPitScore z ∂gaussianReal 0 1| ≤
      4 * |d| + 2 * d ^ 2 := by
  have hintd := (memLp_gaussPitScore_shift d).integrable one_le_two
  have hint0 := memLp_gaussPitScore.integrable one_le_two
  have h1 := norm_integral_le_poly (hintd.sub hint0) (a := 2 * (1 + |d|) * |d|)
    (b := 2 * |d|) (c := 0) (e := 0) (by positivity) le_rfl fun z ↦
      (abs_gaussPitScore_sub_le z d).trans_eq (by ring)
  change |∫ z, (gaussPitScore (z + d) - gaussPitScore z) ∂gaussianReal 0 1| ≤ _ at h1
  rw [integral_sub hintd hint0] at h1
  have hd2 : |d| * |d| = d ^ 2 := by rw [← sq, sq_abs]
  linarith

private lemma abs_var_gaussPitScore_shift_le (d : ℝ) :
    |Var[fun z ↦ gaussPitScore (z + d); gaussianReal 0 1] -
        Var[gaussPitScore; gaussianReal 0 1]| ≤ 56 * |d| + 8 * d ^ 2 := by
  let μ : Measure ℝ := gaussianReal 0 1
  let A : ℝ → ℝ := fun z ↦ gaussPitScore (z + d) - gaussPitScore d
  let B : ℝ → ℝ := fun z ↦ gaussPitScore z - gaussPitScore 0
  have hA_mem : MemLp A 2 μ := (memLp_gaussPitScore_shift d).sub (memLp_const _)
  have hB_mem : MemLp B 2 μ := memLp_gaussPitScore.sub (memLp_const _)
  rw [(variance_sub_const (memLp_gaussPitScore_shift d).aestronglyMeasurable
      (gaussPitScore d)).symm,
    (variance_sub_const continuous_gaussPitScore.aestronglyMeasurable (gaussPitScore 0)).symm,
    variance_eq_sub hA_mem, variance_eq_sub hB_mem]
  have hdiff_pt : ∀ z, |A z - B z| ≤ 2 * |d| * |z| := fun z ↦ by
    let ψ : ℝ → ℝ := fun u ↦ gaussPitScore (u + d) - gaussPitScore u
    have hψ_d : ∀ u, HasDerivAt ψ (deriv gaussPitScore (u + d) - deriv gaussPitScore u) u :=
      fun u ↦ by
        have h1 : HasDerivAt (fun s ↦ gaussPitScore (s + d)) (deriv gaussPitScore (u + d)) u := by
          convert (gaussPitScore_hasDerivAt (u + d)).comp u ((hasDerivAt_id u).add_const d) using 1
          · ext s; simp
          · rw [deriv_gaussPitScore_eq]; ring
        exact h1.sub (by rw [deriv_gaussPitScore_eq]; exact gaussPitScore_hasDerivAt u)
    have hgp_lip : ∀ u, |deriv gaussPitScore (u + d) - deriv gaussPitScore u| ≤ 2 * |d| := fun u ↦
      by simpa only [Real.norm_eq_abs, add_sub_cancel_left] using
        (convex_Icc (min u (u + d)) (max u (u + d))).norm_image_sub_le_of_norm_deriv_le
          (f := deriv gaussPitScore) (fun s _ ↦ (gaussPitScore_deriv_hasDerivAt s).differentiableAt)
          (fun s _ ↦ by rw [Real.norm_eq_abs, abs_of_pos (gaussPitScore_secondDeriv_bounds s).1]
                        exact (gaussPitScore_secondDeriv_bounds s).2.le)
          ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    simpa only [Real.norm_eq_abs, sub_zero, ψ, zero_add, show (gaussPitScore (z + d) -
      gaussPitScore z) - (gaussPitScore d - gaussPitScore 0) = A z - B z by dsimp [A, B]; ring]
      using (convex_Icc (min 0 z) (max 0 z)).norm_image_sub_le_of_norm_deriv_le (f := ψ)
        (fun u _ ↦ (hψ_d u).differentiableAt)
        (fun u _ ↦ by rw [Real.norm_eq_abs, (hψ_d u).deriv]; exact hgp_lip u)
        ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  have hsum_pt : ∀ z, |A z + B z| ≤ 2 * (2 * |z| + 2 * z ^ 2 + |d| * |z|) := fun z ↦ by
    have hA_le : |A z| ≤ 2 * (1 + |d| + |z|) * |z| := by
      simpa only [A, add_comm z d] using abs_gaussPitScore_sub_le d z
    have hB_le : |B z| ≤ 2 * (1 + |z|) * |z| := by
      simpa only [B, zero_add, abs_zero, add_zero] using abs_gaussPitScore_sub_le 0 z
    nlinarith [abs_add_le (A z) (B z), sq_abs z]
  have hsplit : (μ[A ^ 2] - (∫ z, A z ∂μ) ^ 2) - (μ[B ^ 2] - (∫ z, B z ∂μ) ^ 2) =
      ∫ z, (A z - B z) * (A z + B z) ∂μ - (∫ z, (A z - B z) ∂μ) * ∫ z, (A z + B z) ∂μ := by
    change (∫ z, A z ^ 2 ∂μ - (∫ z, A z ∂μ) ^ 2) - (∫ z, B z ^ 2 ∂μ - (∫ z, B z ∂μ) ^ 2) = _
    have hsq : ∫ z, A z ^ 2 ∂μ - ∫ z, B z ^ 2 ∂μ = ∫ z, (A z - B z) * (A z + B z) ∂μ := by
      rw [← integral_sub hA_mem.integrable_sq hB_mem.integrable_sq]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by ring)
    have hlin : (∫ z, A z ∂μ) ^ 2 - (∫ z, B z ∂μ) ^ 2 =
        (∫ z, (A z - B z) ∂μ) * ∫ z, (A z + B z) ∂μ := by
      rw [integral_sub (hA_mem.integrable one_le_two) (hB_mem.integrable one_le_two),
        integral_add (hA_mem.integrable one_le_two) (hB_mem.integrable one_le_two)]; ring
    linarith
  have hd2 : |d| * |d| = d ^ 2 := by rw [← sq, sq_abs]
  have hb_prod : |∫ z, (A z - B z) * (A z + B z) ∂μ| ≤ 40 * |d| + 4 * d ^ 2 :=
    (norm_integral_le_poly ((hA_mem.sub hB_mem).integrable_mul (hA_mem.add hB_mem))
      (a := 0) (b := 0) (c := 8 * |d| + 4 * d ^ 2) (e := 8 * |d|) le_rfl (by positivity) fun z ↦ by
        change |(A z - B z) * (A z + B z)| ≤ _; rw [abs_mul]
        have hz2 : |z| * |z| = z ^ 2 := by rw [← sq, sq_abs]
        have hz3 : |z| * z ^ 2 = |z| ^ 3 := by rw [← sq_abs z]; ring
        exact (mul_le_mul (hdiff_pt z) (hsum_pt z) (abs_nonneg _) (by positivity)).trans_eq (by
          linear_combination 8 * |d| * hz2 + 8 * |d| * hz3 + 4 * hz2 * |d| ^ 2 + 4 * z ^ 2 * hd2)
        ).trans_eq (by ring)
  have hb_mean1 : |∫ z, (A z - B z) ∂μ| ≤ 2 * |d| := (norm_integral_le_poly
    ((hA_mem.sub hB_mem).integrable one_le_two) (a := 0) (b := 2 * |d|) (c := 0) (e := 0)
    (by positivity) le_rfl fun z ↦ (hdiff_pt z).trans_eq (by ring)).trans_eq (by ring)
  have hb_mean2 : |∫ z, (A z + B z) ∂μ| ≤ 8 + 2 * |d| := (norm_integral_le_poly
    ((hA_mem.add hB_mem).integrable one_le_two) (a := 0) (b := 2 * (2 + |d|)) (c := 4)
    (e := 0) (by positivity) le_rfl fun z ↦ (hsum_pt z).trans_eq (by ring)).trans_eq (by ring)
  have hb_mp : |(∫ z, (A z - B z) ∂μ) * ∫ z, (A z + B z) ∂μ| ≤ 16 * |d| + 4 * d ^ 2 := by
    rw [abs_mul]; exact (mul_le_mul hb_mean1 hb_mean2 (abs_nonneg _) (by positivity)).trans_eq
      (by linear_combination 4 * hd2)
  rw [hsplit]; linarith [(abs_sub _ _).trans (add_le_add hb_prod hb_mp)]

private lemma gaussBlockShiftD_sq_le {n m : ℕ} (hm : 1 ≤ m) {t x : Fin n → ℝ}
    (ht : IsBinaryTreatment t) {C α : ℝ≥0} {h : ℝ → ℝ} (hh : HolderOnWith C α h (Icc 0 1))
    {block : Fin n → Fin m} (hpart : IsEquallySpacedPartition m x block) (j : Fin m) :
    (gaussBlockShiftD t x h (partBlock block j)) ^ 2 ≤
      ((partBlock block j).card : ℝ) * (C : ℝ) ^ 2 * (m : ℝ) ^ (-2 * (α : ℝ)) := by
  set I_j := partBlock block j; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_cases hv : gaussCondVarReal t I_j = 0
  · rw [gaussBlockShiftD_apply, hv, Real.sqrt_zero, div_zero, sq, zero_mul]; positivity
  have hv_pos := lt_of_le_of_ne (gaussCondVarReal_nonneg ht I_j) (Ne.symm hv)
  have hcard_ne : I_j.card ≠ 0 := fun h0 ↦ by
    simp [Finset.card_eq_zero.mp h0, gaussCondVarReal_apply] at hv_pos
  have hc : (I_j.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_ne
  have hΔ : gaussRegDeltaMu t x h I_j =
      ∑ i ∈ I_j, (t i - gaussTreatedSum t I_j / (I_j.card : ℝ)) * (h (x i) - h ((j : ℝ) / m)) := by
    have hzero : ∑ i ∈ I_j, (t i - gaussTreatedSum t I_j / (I_j.card : ℝ)) * h ((j : ℝ) / m) =
      0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← gaussTreatedSum_apply]; field_simp [hc]; ring
    rw [gaussRegDeltaMu_apply]; simp_rw [mul_sub, Finset.sum_sub_distrib]; rw [hzero, sub_zero]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I_j
    (fun i ↦ t i - gaussTreatedSum t I_j / (I_j.card : ℝ)) (fun i ↦ h (x i) - h ((j : ℝ) / m))
  rw [← hΔ, sum_sq_centered_eq_gaussCondVarReal ht I_j hcard_ne] at hcs
  have herr : ∑ i ∈ I_j, (h (x i) - h ((j : ℝ) / m)) ^ 2 ≤
      (I_j.card : ℝ) * (C : ℝ) ^ 2 * (m : ℝ) ^ (-2 * (α : ℝ)) := by
    have hpt : ∀ i ∈ I_j, (h (x i) - h ((j : ℝ) / m)) ^ 2 ≤
        (C : ℝ) ^ 2 * (m : ℝ) ^ (-2 * (α : ℝ)) := fun i hi ↦ by
      have hhold := holderApproxError_le hm hh hpart i
      rw [(mem_partBlock_iff block j i).mp hi] at hhold
      have hrp : ((m : ℝ) ^ (-(α : ℝ))) ^ 2 = (m : ℝ) ^ (-2 * (α : ℝ)) := by
        rw [← Real.rpow_natCast ((m : ℝ) ^ (-(α : ℝ))) 2, ← Real.rpow_mul hm_pos.le]; congr 1; ring
      exact (sq_abs (h (x i) - h ((j : ℝ) / m)) ▸ pow_le_pow_left₀ (abs_nonneg _) hhold 2).trans_eq
        (by rw [mul_pow, hrp])
    exact (Finset.sum_le_sum hpt).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc])
  rw [gaussBlockShiftD_apply, div_pow, Real.sq_sqrt hv_pos.le, div_le_iff₀ hv_pos]
  linarith [mul_le_mul_of_nonneg_right herr hv_pos.le]

private lemma sum_sq_gaussBlockShiftD_le {n m : ℕ} (hm : 1 ≤ m) {t x : Fin n → ℝ}
    (ht : IsBinaryTreatment t) {C α : ℝ≥0} {h : ℝ → ℝ} (hh : HolderOnWith C α h (Icc 0 1))
    {block : Fin n → Fin m} (hpart : IsEquallySpacedPartition m x block) :
    ∑ j : Fin m, (gaussBlockShiftD t x h (partBlock block j)) ^ 2 ≤
      (C : ℝ) ^ 2 * (m : ℝ) ^ (-2 * (α : ℝ)) * (n : ℝ) := by
  have hcard : ∑ j : Fin m, (partBlock block j).card = n := by
    have h := Finset.card_biUnion (s := (Finset.univ : Finset (Fin m)))
      (t := partBlock block) fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun i ha hb ↦
        hab (by rw [← (mem_partBlock_iff block a i).mp ha, (mem_partBlock_iff block b i).mp hb])
    rw [show Finset.univ.biUnion (partBlock block) = (Finset.univ : Finset (Fin n)) from by
      ext i; simp [mem_partBlock_iff], Finset.card_univ, Fintype.card_fin] at h; exact h.symm
  calc ∑ j : Fin m, (gaussBlockShiftD t x h (partBlock block j)) ^ 2
      ≤ ∑ j : Fin m, ((partBlock block j).card : ℝ) * ((C : ℝ) ^ 2 * (m : ℝ) ^ (-2 * (α : ℝ))) :=
        Finset.sum_le_sum fun j _ ↦ (gaussBlockShiftD_sq_le hm ht hh hpart j).trans_eq (by ring)
    _ = (C : ℝ) ^ 2 * (m : ℝ) ^ (-2 * (α : ℝ)) * (n : ℝ) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, hcard]; ring

private lemma sum_abs_gaussBlockShiftD_le {n m : ℕ} (hm : 1 ≤ m) {t x : Fin n → ℝ}
    (ht : IsBinaryTreatment t) {C α : ℝ≥0} {h : ℝ → ℝ} (hh : HolderOnWith C α h (Icc 0 1))
    {block : Fin n → Fin m} (hpart : IsEquallySpacedPartition m x block) :
    ∑ j : Fin m, |gaussBlockShiftD t x h (partBlock block j)| ≤
      (C : ℝ) * (m : ℝ) ^ (1 / 2 - (α : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun _ ↦ (1 : ℝ)) (fun j ↦ |gaussBlockShiftD t x h (partBlock block j)|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hrt := Real.sqrt_le_sqrt (hcs.trans (mul_le_mul_of_nonneg_left
    (sum_sq_gaussBlockShiftD_le hm ht hh hpart) (Nat.cast_nonneg m)))
  rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), Real.sqrt_mul (Nat.cast_nonneg m),
    Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq C.coe_nonneg,
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hm_pos.le,
    show (-2 * (α : ℝ)) * (1 / 2 : ℝ) = -(α : ℝ) by ring] at hrt
  calc ∑ j : Fin m, |gaussBlockShiftD t x h (partBlock block j)|
      ≤ (C : ℝ) * ((m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (-(α : ℝ))) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        linarith
    _ = (C : ℝ) * (m : ℝ) ^ (1 / 2 - (α : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hm_pos, sub_eq_add_neg]

/-! ### Conditional PIT laws, Proposition 5.3 refutations, and sharp Gaussian repair -/

theorem gaussPartCondCDF_eq_cdf_gaussBlockStdZ {n : ℕ} {t : Fin n → ℝ} (ht : IsBinaryTreatment t)
    (x : Fin n → ℝ) (h : ℝ → ℝ) (I_j : Finset (Fin n)) (β : ℝ) (y : Fin n → ℝ)
    (hvar : 0 < gaussCondVarReal t I_j) :
    gaussPartCondCDF t x h I_j β (gaussBlockStatS I_j y) (gaussBlockStatV t I_j y) =
      cdf (gaussianReal 0 1) (gaussBlockStdZ t x h I_j β y) := by
  have hv_ne : gaussCondVar t I_j ≠ 0 := by
    rw [gaussCondVar_apply, ne_eq, Real.toNNReal_eq_zero]; linarith
  rw [gaussPartCondCDF_apply, cdf_gaussianReal_eq_cdf_zero_one _ hv_ne,
    gaussCondVar_coe ht I_j, gaussBlockStdZ_apply]

theorem gaussApproxPartCondCDF_eq_cdf_gaussBlockStdZ {n : ℕ} {t : Fin n → ℝ}
    (ht : IsBinaryTreatment t) (x : Fin n → ℝ) (h : ℝ → ℝ) (I_j : Finset (Fin n)) (β : ℝ)
    (y : Fin n → ℝ) (hvar : 0 < gaussCondVarReal t I_j) :
    gaussApproxPartCondCDF t I_j β (gaussBlockStatS I_j y) (gaussBlockStatV t I_j y) =
      cdf (gaussianReal 0 1) (gaussBlockStdZ t x h I_j β y + gaussBlockShiftD t x h I_j) := by
  have hv_ne : gaussCondVar t I_j ≠ 0 := by
    rw [gaussCondVar_apply, ne_eq, Real.toNNReal_eq_zero]; linarith
  rw [gaussApproxPartCondCDF_apply, cdf_gaussianReal_eq_cdf_zero_one _ hv_ne,
    gaussCondVar_coe ht I_j, gaussBlockStdZ_apply, gaussBlockShiftD_apply,
    gaussApproxPartCondMean_apply, gaussPartCondMean_apply]
  congr 1; ring

/-- Under the true Gaussian SPEF model, each conditional PIT `gaussPartCondCDF` is `Unif(0, 1)`. -/
theorem hasLaw_gaussPartCondCDF {n : ℕ} {t : Fin n → ℝ} (ht : IsBinaryTreatment t)
    (x : Fin n → ℝ) (h : ℝ → ℝ) (I_j : Finset (Fin n)) (β : ℝ)
    (hvar : 0 < gaussCondVarReal t I_j) :
    HasLaw (fun y ↦ gaussPartCondCDF t x h I_j β (gaussBlockStatS I_j y) (gaussBlockStatV t I_j y))
      (uniformMeasure 0 1) (trueRegJointMeasure volume gaussianLocCarrier t x h β) := by
  rw [show (fun y ↦ gaussPartCondCDF t x h I_j β (gaussBlockStatS I_j y)
      (gaussBlockStatV t I_j y)) = fun y ↦ cdf (gaussianReal 0 1) (gaussBlockStdZ t x h I_j β y)
    from funext fun y ↦ gaussPartCondCDF_eq_cdf_gaussBlockStdZ ht x h I_j β y hvar]
  exact hasLaw_cdf_gaussianReal_zero_one.comp (hasLaw_gaussBlockStdZ ht x h I_j β hvar)

/-- Under the true Gaussian SPEF model, the aggregated true Fisher statistic has law `χ²_{2m}`. -/
theorem hasLaw_fisherStatistic_gaussPartCondCDF {n m : ℕ} {t : Fin n → ℝ} (ht : IsBinaryTreatment t)
    (x : Fin n → ℝ) (h : ℝ → ℝ) (block : Fin n → Fin m) (β : ℝ)
    (hvar : ∀ j : Fin m, 0 < gaussCondVarReal t (partBlock block j)) :
    HasLaw (fun y ↦ fisherStatistic (fun j : Fin m ↦
        gaussPartCondCDF t x h (partBlock block j) β
          (gaussBlockStatS (partBlock block j) y) (gaussBlockStatV t (partBlock block j) y)))
      (chiSquaredMeasure (2 * m)) (trueRegJointMeasure volume gaussianLocCarrier t x h β) := by
  have hind := (iIndepFun_gaussBlockStdZ t x h block β).comp
    (fun _ z ↦ cdf (gaussianReal 0 1) z) (fun _ ↦ (monotone_cdf (gaussianReal 0 1)).measurable)
  simp_rw [gaussPartCondCDF_eq_cdf_gaussBlockStdZ ht x h _ β _ (hvar _)]
  exact hasLaw_fisherStatistic hind fun j ↦
    hasLaw_cdf_gaussianReal_zero_one.comp
      (hasLaw_gaussBlockStdZ ht x h (partBlock block j) β (hvar j))

private lemma hasLaw_gaussPitScore_block {n : ℕ} {t : Fin n → ℝ} (ht : IsBinaryTreatment t)
    (x : Fin n → ℝ) (h : ℝ → ℝ) (I_j : Finset (Fin n)) (β d : ℝ)
    (hvar : 0 < gaussCondVarReal t I_j) :
    let P := trueRegJointMeasure volume gaussianLocCarrier t x h β
    MemLp (fun y ↦ gaussPitScore (gaussBlockStdZ t x h I_j β y + d)) 2 P ∧
      ∫ y, gaussPitScore (gaussBlockStdZ t x h I_j β y + d) ∂P =
        ∫ z, gaussPitScore (z + d) ∂gaussianReal 0 1 ∧
      Var[fun y ↦ gaussPitScore (gaussBlockStdZ t x h I_j β y + d); P] =
        Var[fun z ↦ gaussPitScore (z + d); gaussianReal 0 1] := by
  intro P; have hZ := hasLaw_gaussBlockStdZ ht x h I_j β hvar
  have hm : Continuous fun z : ℝ ↦ gaussPitScore (z + d) :=
    continuous_gaussPitScore.comp (continuous_id.add continuous_const)
  have hmem : MemLp (fun y ↦ gaussPitScore (gaussBlockStdZ t x h I_j β y + d)) 2 P :=
    (memLp_map_measure_iff hm.aestronglyMeasurable hZ.aemeasurable).mp
      (hZ.map_eq.symm ▸ memLp_gaussPitScore_shift d)
  have hint : ∫ y, gaussPitScore (gaussBlockStdZ t x h I_j β y + d) ∂P =
      ∫ z, gaussPitScore (z + d) ∂gaussianReal 0 1 := by
    rw [← integral_map hZ.aemeasurable hm.aestronglyMeasurable, hZ.map_eq]
  have hf_law : HasLaw (fun y ↦ gaussPitScore (gaussBlockStdZ t x h I_j β y + d))
      ((gaussianReal 0 1).map fun z ↦ gaussPitScore (z + d)) P :=
    (MeasurePreserving.hasLaw ⟨hm.measurable, rfl⟩).fun_comp hZ
  have hμ_law : HasLaw (fun z : ℝ ↦ gaussPitScore (z + d))
      ((gaussianReal 0 1).map fun z ↦ gaussPitScore (z + d)) (gaussianReal 0 1) :=
    ⟨hm.aemeasurable, rfl⟩
  exact ⟨hmem, hint, hf_law.variance_eq.trans hμ_law.variance_eq.symm⟩

theorem integral_var_fisherStatistic_gaussApproxPartCondCDF {n m : ℕ} {t : Fin n → ℝ}
    (ht : IsBinaryTreatment t) (x : Fin n → ℝ) (h : ℝ → ℝ) (block : Fin n → Fin m) (β : ℝ)
    (hvar : ∀ j : Fin m, 0 < gaussCondVarReal t (partBlock block j)) :
    let P := trueRegJointMeasure volume gaussianLocCarrier t x h β
    let A : (Fin n → ℝ) → ℝ := fun y ↦ fisherStatistic fun j : Fin m ↦
      gaussApproxPartCondCDF t (partBlock block j) β
        (gaussBlockStatS (partBlock block j) y) (gaussBlockStatV t (partBlock block j) y)
    let Astar : (Fin n → ℝ) → ℝ := fun y ↦ fisherStatistic fun j : Fin m ↦
      gaussPartCondCDF t x h (partBlock block j) β
        (gaussBlockStatS (partBlock block j) y) (gaussBlockStatV t (partBlock block j) y)
    ∫ y, A y ∂P = ∑ j : Fin m, ∫ z, gaussPitScore (z + gaussBlockShiftD t x h (partBlock block j))
      ∂gaussianReal 0 1 ∧
    Var[A; P] = ∑ j : Fin m, Var[fun z ↦
      gaussPitScore (z + gaussBlockShiftD t x h (partBlock block j)); gaussianReal 0 1] ∧
    ∫ y, Astar y ∂P = 2 * (m : ℝ) ∧ Var[Astar; P] = 4 * (m : ℝ) := by
  intro P A Astar
  have : IsProbabilityMeasure P := by
    rw [show P = trueRegJointMeasure volume gaussianLocCarrier t x h β from rfl,
      trueRegJointMeasure_def]; simp_rw [spefMeasure_gaussianLoc]; infer_instance
  let d := fun j : Fin m ↦ gaussBlockShiftD t x h (partBlock block j)
  let X : Fin m → (Fin n → ℝ) → ℝ := fun j y ↦
    gaussPitScore (gaussBlockStdZ t x h (partBlock block j) β y + d j)
  let X0 : Fin m → (Fin n → ℝ) → ℝ := fun j y ↦
    gaussPitScore (gaussBlockStdZ t x h (partBlock block j) β y)
  have hX : ∀ j, MemLp (X j) 2 P ∧
      ∫ y, X j y ∂P = ∫ z, gaussPitScore (z + d j) ∂gaussianReal 0 1 ∧
      Var[X j; P] = Var[fun z ↦ gaussPitScore (z + d j); gaussianReal 0 1] :=
    fun j ↦ hasLaw_gaussPitScore_block ht x h (partBlock block j) β (d j) (hvar j)
  have hX0 : ∀ j, MemLp (X0 j) 2 P ∧ ∫ y, X0 j y ∂P = 2 ∧ Var[X0 j; P] = 4 := fun j ↦ by
    simpa only [X0, add_zero, integral_gaussPitScore_eq_two, variance_gaussPitScore_eq_four] using
      hasLaw_gaussPitScore_block ht x h (partBlock block j) β 0 (hvar j)
  have hind := iIndepFun_gaussBlockStdZ t x h block β
  have hindX := hind.comp (fun j z ↦ gaussPitScore (z + d j))
    (fun j ↦ (continuous_gaussPitScore.comp (continuous_id.add continuous_const)).measurable)
  have hindX0 := hind.comp (fun _ z ↦ gaussPitScore z) (fun _ ↦ continuous_gaussPitScore.measurable)
  have hA_eq : A = ∑ j : Fin m, X j := by
    ext y; rw [Finset.sum_apply]; dsimp only [A]
    rw [fisherStatistic_eq_sum_two_mul_negLogScore]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [gaussApproxPartCondCDF_eq_cdf_gaussBlockStdZ ht x h _ β y (hvar j), negLogScore_apply]
    simpa only [gaussPitScore_apply, X, d] using by ring
  have hA0_eq : Astar = ∑ j : Fin m, X0 j := by
    ext y; rw [Finset.sum_apply]; dsimp only [Astar]
    rw [fisherStatistic_eq_sum_two_mul_negLogScore]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [gaussPartCondCDF_eq_cdf_gaussBlockStdZ ht x h _ β y (hvar j), negLogScore_apply]
    simpa only [gaussPitScore_apply, X0] using by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hA_eq]; simp_rw [Finset.sum_apply]
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ (hX j).1.integrable one_le_two]
    exact Finset.sum_congr rfl fun j _ ↦ (hX j).2.1
  · rw [hA_eq, IndepFun.variance_sum (fun j _ ↦ (hX j).1) (fun _ _ _ _ hne ↦ hindX.indepFun hne)]
    exact Finset.sum_congr rfl fun j _ ↦ (hX j).2.2
  · rw [hA0_eq]; simp_rw [Finset.sum_apply]
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ (hX0 j).1.integrable one_le_two]
    simp [fun j ↦ (hX0 j).2.1, mul_comm]
  · rw [hA0_eq, IndepFun.variance_sum (fun j _ ↦ (hX0 j).1) (fun _ _ _ _ hne ↦ hindX0.indepFun hne)]
    simp [fun j ↦ (hX0 j).2.2, mul_comm]

private lemma not_balancedRepl_bigO
    (F : ∀ {n m : ℕ}, (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → Fin m) → ℝ)
    (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (hlb : ∀ d ∈ Icc (0 : ℝ) 1, c * d ≤ f 0 - f d)
    (hF : ∀ k ≥ 1, IsBinaryTreatment (balancedReplT (k ^ 2) k) →
      (∀ j, 0 < gaussCondVarReal (balancedReplT (k ^ 2) k)
        (partBlock (balancedReplBlock (k ^ 2) k) j)) →
      F (balancedReplT (k ^ 2) k) (balancedReplX (k ^ 2) k) (balancedReplBlock (k ^ 2) k) =
        ∑ j : Fin (k ^ 2), (f (gaussBlockShiftD (balancedReplT (k ^ 2) k)
          (balancedReplX (k ^ 2) k) id (partBlock (balancedReplBlock (k ^ 2) k) j)) - f 0))
    (K : ℝ) (M₀ : ℕ)
    (hbound : ∀ m : ℕ, M₀ ≤ m → ∀ n : ℕ, m ≤ n →
      ∀ (t x : Fin n → ℝ) (block : Fin n → Fin m),
      IsBinaryTreatment t → IsEquallySpacedPartition m x block →
      (∀ j : Fin m, ((partBlock block j).card : ℝ) ≤ 1 * (n : ℝ) / (m : ℝ)) →
      (∀ j : Fin m, 0 < gaussTreatedSum t (partBlock block j) ∧
        0 < gaussControlSum t (partBlock block j) ∧ 0 < gaussCondVarReal t (partBlock block j)) →
      |F t x block| ≤ K * (m : ℝ) ^ (-2 * ((1 : ℝ≥0) : ℝ)) * (n : ℝ)) : False := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * √2 * (2 * max K 0) / c) ^ 2)
  let k := max (M₀ + 1) (N + 1); let m := k ^ 2; let n := m * (2 * k)
  have hk : 1 ≤ k := le_trans (by omega) (le_max_left _ _); have hm : 1 ≤ m := one_le_pow₀ hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨ht, _, hpart, hcard, hsums, _, hd⟩ := balancedReplDesign_eval hm hk
  have hle := hbound m (le_trans ((Nat.le_succ M₀).trans (le_max_left _ _))
    (Nat.le_self_pow (by decide : 2 ≠ 0) k)) n (Nat.le_mul_of_pos_right _ (by omega))
    (balancedReplT m k) (balancedReplX m k) (balancedReplBlock m k) ht hpart
    (fun j ↦ by rw [hcard j]; push_cast [n]; field_simp [hm_pos.ne']; linarith)
    (fun j ↦ by obtain ⟨h1, h2, h3⟩ := hsums j; exact ⟨by linarith, by linarith, by linarith⟩)
  rw [hF k hk ht fun j ↦ by linarith [(hsums j).2.2]] at hle
  have hd_mem : ∀ j : Fin m, gaussBlockShiftD (balancedReplT m k) (balancedReplX m k) id
      (partBlock (balancedReplBlock m k) j) ∈ Icc (0 : ℝ) 1 := fun j ↦ by
    rw [hd j]; refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
    have hsk : √(k : ℝ) ≤ k := Real.sqrt_le_iff.mpr ⟨hk_pos.le, by nlinarith⟩
    have hk2 : (k : ℝ) ≤ m := by push_cast [m]; nlinarith
    have h2 : (1 : ℝ) ≤ 2 * √2 := by
      nlinarith [Real.sqrt_nonneg 2, show (1 : ℝ) ≤ √2 by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)]
    nlinarith
  have hneg : ∑ j : Fin m, (f 0 - f (gaussBlockShiftD (balancedReplT m k) (balancedReplX m k) id
      (partBlock (balancedReplBlock m k) j))) =
      -(∑ j : Fin m, (f (gaussBlockShiftD (balancedReplT m k) (balancedReplX m k) id
        (partBlock (balancedReplBlock m k) j)) - f 0)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum_lb : c * √(k : ℝ) / (2 * √2) ≤
      ∑ j : Fin m, (f 0 - f (gaussBlockShiftD (balancedReplT m k) (balancedReplX m k) id
        (partBlock (balancedReplBlock m k) j))) := by
    calc c * √(k : ℝ) / (2 * √2)
        = ∑ _ : Fin m, c * (√(k : ℝ) / (2 * √2 * (m : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hm_pos.ne']
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦ by rw [← hd j]; exact hlb _ (hd_mem j)
  have hrhs : K * (m : ℝ) ^ (-2 * ((1 : ℝ≥0) : ℝ)) * (n : ℝ) ≤ 2 * max K 0 := by
    have hrw : (m : ℝ) ^ (-2 * ((1 : ℝ≥0) : ℝ)) * (n : ℝ) = 2 / (k : ℝ) := by
      rw [NNReal.coe_one, show -2 * (1 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hm_pos.le,
        Real.rpow_natCast]; push_cast [m, n]; field_simp [hk_pos.ne']
    have h2k : (2 : ℝ) / k ≤ 2 := (div_le_iff₀ hk_pos).mpr (by linarith)
    rw [mul_assoc, hrw]
    exact ((mul_le_mul_of_nonneg_right (le_max_left K 0) (by positivity)).trans
      (mul_le_mul_of_nonneg_left h2k (le_max_right K 0))).trans_eq (mul_comm _ 2)
  have hsk_gt : (2 * max K 0) * (2 * √2) / c < √(k : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 * max K 0) * (2 * √2) / c)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) ((by convert hN using 1; ring :
      ((2 * max K 0) * (2 * √2) / c) ^ 2 < N).trans_le
      (by exact_mod_cast (Nat.le_succ N).trans (le_max_right _ _)))
  have hlt : 2 * max K 0 < c * √(k : ℝ) / (2 * √2) := by
    rw [lt_div_iff₀ (by positivity), ← div_lt_iff₀' hc]; exact hsk_gt
  have habs := (le_abs_self (∑ j : Fin m, (f 0 - f (gaussBlockShiftD (balancedReplT m k)
    (balancedReplX m k) id (partBlock (balancedReplBlock m k) j))))).trans_eq (by rw [hneg,
      abs_neg])
  exact hlt.not_ge (hsum_lb.trans (habs.trans (hle.trans hrhs)))

/-- Formal refutation of `Proposition 5.3` (`propReplicates`) for the mean on explicit conditional
CDFs: even under all standing hypotheses, balanced 50/50 bins, and Lipschitz `h = id`, the error
`E[A_m(β)] - E[A_m^*(β)]` is not `O(m ^ (-2 * α) * n)`. -/
theorem not_propReplicates_explicitCDF_mean_bigO :
    ¬ ∀ (C α : ℝ≥0) (h : ℝ → ℝ), HolderOnWith C α h (Icc 0 1) → α ∈ Ioc (0 : ℝ≥0) 1 →
      ∀ (C₀ : ℝ), 1 ≤ C₀ → ∀ β : ℝ, ∃ K : ℝ, ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → ∀ n : ℕ, m ≤ n →
      ∀ (t x : Fin n → ℝ) (block : Fin n → Fin m),
      IsBinaryTreatment t → IsEquallySpacedPartition m x block →
      (∀ j : Fin m, ((partBlock block j).card : ℝ) ≤ C₀ * (n : ℝ) / (m : ℝ)) →
      (∀ j : Fin m, 0 < gaussTreatedSum t (partBlock block j) ∧
        0 < gaussControlSum t (partBlock block j) ∧
        0 < gaussCondVarReal t (partBlock block j)) →
      |∫ y, fisherStatistic (fun j : Fin m ↦
          gaussApproxPartCondCDF t (partBlock block j) β (gaussBlockStatS (partBlock block j) y)
            (gaussBlockStatV t (partBlock block j) y))
          ∂trueRegJointMeasure volume gaussianLocCarrier t x h β -
        ∫ y, fisherStatistic (fun j : Fin m ↦
          gaussPartCondCDF t x h (partBlock block j) β (gaussBlockStatS (partBlock block j) y)
            (gaussBlockStatV t (partBlock block j) y))
          ∂trueRegJointMeasure volume gaussianLocCarrier t x h β| ≤
        K * (m : ℝ) ^ (-2 * (α : ℝ)) * (n : ℝ) := by
  intro hf; obtain ⟨c₀, hc₀, hlb⟩ := integral_gaussPitScore_sub_ge
  obtain ⟨K, M₀, hbound⟩ := hf 1 1 id (fun _ _ _ _ ↦ by simp) ⟨zero_lt_one, le_rfl⟩ 1 le_rfl 0
  refine not_balancedRepl_bigO (fun {n m} t x block ↦
    ∫ y, fisherStatistic (fun j : Fin m ↦ gaussApproxPartCondCDF t (partBlock block j) 0
      (gaussBlockStatS (partBlock block j) y) (gaussBlockStatV t (partBlock block j) y))
      ∂trueRegJointMeasure volume gaussianLocCarrier t x id 0 -
    ∫ y, fisherStatistic (fun j : Fin m ↦ gaussPartCondCDF t x id (partBlock block j) 0
      (gaussBlockStatS (partBlock block j) y) (gaussBlockStatV t (partBlock block j) y))
      ∂trueRegJointMeasure volume gaussianLocCarrier t x id 0)
    (fun d ↦ ∫ z, gaussPitScore (z + d) ∂gaussianReal 0 1) hc₀
    (by simpa only [add_zero] using hlb) (fun k _ ht hvar ↦ ?_) K M₀ hbound
  obtain ⟨hE, _, hE0, _⟩ := integral_var_fisherStatistic_gaussApproxPartCondCDF ht
    (balancedReplX (k ^ 2) k) id (balancedReplBlock (k ^ 2) k) 0 hvar
  have hsum2 : (2 : ℝ) * ((k ^ 2 : ℕ) : ℝ) =
      ∑ _ : Fin (k ^ 2), ∫ z, gaussPitScore (z + 0) ∂gaussianReal 0 1 := by
    simp_rw [add_zero, integral_gaussPitScore_eq_two, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_comm]
  rw [hE, hE0, hsum2, ← Finset.sum_sub_distrib]

/-- Formal refutation of `Proposition 5.3` (`propReplicates`) for the variance on explicit
conditional CDFs: even under all standing hypotheses, balanced 50/50 bins, and Lipschitz `h = id`,
`Var[A_m(β)] - Var[A_m^*(β)]` is not `O(m ^ (-2 * α) * n)`. -/
theorem not_propReplicates_explicitCDF_var_bigO :
    ¬ ∀ (C α : ℝ≥0) (h : ℝ → ℝ), HolderOnWith C α h (Icc 0 1) → α ∈ Ioc (0 : ℝ≥0) 1 →
      ∀ (C₀ : ℝ), 1 ≤ C₀ → ∀ β : ℝ, ∃ K : ℝ, ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → ∀ n : ℕ, m ≤ n →
      ∀ (t x : Fin n → ℝ) (block : Fin n → Fin m),
      IsBinaryTreatment t → IsEquallySpacedPartition m x block →
      (∀ j : Fin m, ((partBlock block j).card : ℝ) ≤ C₀ * (n : ℝ) / (m : ℝ)) →
      (∀ j : Fin m, 0 < gaussTreatedSum t (partBlock block j) ∧
        0 < gaussControlSum t (partBlock block j) ∧
        0 < gaussCondVarReal t (partBlock block j)) →
      |Var[fun y ↦ fisherStatistic (fun j : Fin m ↦
          gaussApproxPartCondCDF t (partBlock block j) β (gaussBlockStatS (partBlock block j) y)
            (gaussBlockStatV t (partBlock block j) y));
          trueRegJointMeasure volume gaussianLocCarrier t x h β] -
        Var[fun y ↦ fisherStatistic (fun j : Fin m ↦
          gaussPartCondCDF t x h (partBlock block j) β (gaussBlockStatS (partBlock block j) y)
            (gaussBlockStatV t (partBlock block j) y));
          trueRegJointMeasure volume gaussianLocCarrier t x h β]| ≤
        K * (m : ℝ) ^ (-2 * (α : ℝ)) * (n : ℝ) := by
  intro hf; obtain ⟨c₁, hc₁, hlb⟩ := variance_gaussPitScore_sub_ge
  obtain ⟨K, M₀, hbound⟩ := hf 1 1 id (fun _ _ _ _ ↦ by simp) ⟨zero_lt_one, le_rfl⟩ 1 le_rfl 0
  refine not_balancedRepl_bigO (fun {n m} t x block ↦
    Var[fun y ↦ fisherStatistic (fun j : Fin m ↦ gaussApproxPartCondCDF t (partBlock block j) 0
      (gaussBlockStatS (partBlock block j) y) (gaussBlockStatV t (partBlock block j) y));
      trueRegJointMeasure volume gaussianLocCarrier t x id 0] -
    Var[fun y ↦ fisherStatistic (fun j : Fin m ↦ gaussPartCondCDF t x id (partBlock block j) 0
      (gaussBlockStatS (partBlock block j) y) (gaussBlockStatV t (partBlock block j) y));
      trueRegJointMeasure volume gaussianLocCarrier t x id 0])
    (fun d ↦ Var[fun z ↦ gaussPitScore (z + d); gaussianReal 0 1]) hc₁
    (by simpa only [add_zero] using hlb) (fun k _ ht hvar ↦ ?_) K M₀ hbound
  obtain ⟨_, hV, _, hV0⟩ := integral_var_fisherStatistic_gaussApproxPartCondCDF ht
    (balancedReplX (k ^ 2) k) id (balancedReplBlock (k ^ 2) k) 0 hvar
  have hsum4 : (4 : ℝ) * ((k ^ 2 : ℕ) : ℝ) =
      ∑ _ : Fin (k ^ 2), Var[fun z ↦ gaussPitScore (z + 0); gaussianReal 0 1] := by
    simp_rw [add_zero, variance_gaussPitScore_eq_four, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_comm]
  rw [hV, hV0, hsum4, ← Finset.sum_sub_distrib]

/-- Joint non-vacuity of the standing hypotheses for Gaussian conditional PIT replicates. -/
theorem propReplicates_explicitCDF_standingHypotheses_nonempty :
    ∃ (n m : ℕ) (hm : 1 ≤ m) (t x : Fin n → ℝ) (C α : ℝ≥0) (h : ℝ → ℝ)
      (block : Fin n → Fin m) (C₀ : ℝ),
      1 < m ∧ IsBinaryTreatment t ∧ HolderOnWith C α h (Icc 0 1) ∧ α ∈ Ioc (0 : ℝ≥0) 1 ∧
      IsEquallySpacedPartition m x block ∧ 1 ≤ C₀ ∧
      (∀ j : Fin m, ((partBlock block j).card : ℝ) ≤ C₀ * (n : ℝ) / (m : ℝ)) ∧
      (∀ j : Fin m, 0 < gaussTreatedSum t (partBlock block j) ∧
        0 < gaussControlSum t (partBlock block j) ∧
        0 < gaussCondVarReal t (partBlock block j)) ∧
      gaussRegDeltaMu t x h (partBlock block ⟨0, hm⟩) ≠ 0 := by
  obtain ⟨ht, hh, hpart, hcard, hsums, hΔ, _⟩ := balancedReplDesign_eval (m := 2) (r := 1)
    (by decide) (by decide)
  refine ⟨2 * (2 * 1), 2, by decide, balancedReplT 2 1, balancedReplX 2 1, 1, 1, id,
    balancedReplBlock 2 1, 1, by decide, ht, hh, ⟨zero_lt_one, le_rfl⟩, hpart, le_rfl,
    fun j ↦ by rw [hcard j]; norm_num,
    fun j ↦ by obtain ⟨h1, h2, h3⟩ := hsums j; simp only [Nat.cast_one] at h1 h2 h3
               exact ⟨by linarith, by linarith, by linarith⟩,
    by rw [hΔ ⟨0, by decide⟩]; norm_num⟩

/-- Sharp Gaussian repair of `Proposition 5.3` (`propReplicates`) for the mean on explicit
conditional CDFs: `|E[A_m(β)] - E[A_m^*(β)]| = O(m ^ (1/2 - α) * n ^ (1/2) + m ^ (-2 * α) * n)`. -/
theorem abs_mean_fisherStatistic_gaussApproxPartCondCDF_sub_le {n m : ℕ} (hm : 1 ≤ m)
    {t x : Fin n → ℝ} (ht : IsBinaryTreatment t) {C α : ℝ≥0} {h : ℝ → ℝ}
    (hh : HolderOnWith C α h (Icc 0 1)) {block : Fin n → Fin m}
    (hpart : IsEquallySpacedPartition m x block)
    (hvar : ∀ j : Fin m, 0 < gaussCondVarReal t (partBlock block j)) (β : ℝ) :
    |∫ y, fisherStatistic (fun j : Fin m ↦
        gaussApproxPartCondCDF t (partBlock block j) β (gaussBlockStatS (partBlock block j) y)
          (gaussBlockStatV t (partBlock block j) y))
        ∂trueRegJointMeasure volume gaussianLocCarrier t x h β -
      ∫ y, fisherStatistic (fun j : Fin m ↦
        gaussPartCondCDF t x h (partBlock block j) β (gaussBlockStatS (partBlock block j) y)
          (gaussBlockStatV t (partBlock block j) y))
        ∂trueRegJointMeasure volume gaussianLocCarrier t x h β| ≤
      4 * (C : ℝ) * (m : ℝ) ^ (1 / 2 - (α : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) +
        2 * (C : ℝ) ^ 2 * (m : ℝ) ^ (-2 * (α : ℝ)) * (n : ℝ) := by
  obtain ⟨hE, _, hE0, _⟩ := integral_var_fisherStatistic_gaussApproxPartCondCDF ht x h block β hvar
  have hsum2 : (2 : ℝ) * (m : ℝ) = ∑ _ : Fin m, ∫ z, gaussPitScore z ∂gaussianReal 0 1 := by
    simp_rw [integral_gaussPitScore_eq_two, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_comm]
  rw [hE, hE0, hsum2, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j : Fin m, |∫ z, gaussPitScore (z + gaussBlockShiftD t x h (partBlock block j))
          ∂gaussianReal 0 1 - ∫ z, gaussPitScore z ∂gaussianReal 0 1|
      ≤ ∑ j : Fin m, (4 * |gaussBlockShiftD t x h (partBlock block j)| +
          2 * (gaussBlockShiftD t x h (partBlock block j)) ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ abs_mean_gaussPitScore_shift_le _
    _ = 4 * ∑ j : Fin m, |gaussBlockShiftD t x h (partBlock block j)| +
          2 * ∑ j : Fin m, (gaussBlockShiftD t x h (partBlock block j)) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ _ := by
        linarith [mul_le_mul_of_nonneg_left (sum_abs_gaussBlockShiftD_le hm ht hh hpart)
          (by norm_num : (0 : ℝ) ≤ 4), mul_le_mul_of_nonneg_left
          (sum_sq_gaussBlockShiftD_le hm ht hh hpart) (by norm_num : (0 : ℝ) ≤ 2)]

/-- Sharp Gaussian repair of `Proposition 5.3` (`propReplicates`) for the variance on explicit
conditional CDFs: `|Var[A_m(β)] - Var[A_m^*(β)]| = O(m ^ (1/2 - α) * n ^ (1/2) + m ^ (-2 * α) * n)`.
-/
theorem abs_var_fisherStatistic_gaussApproxPartCondCDF_sub_le {n m : ℕ} (hm : 1 ≤ m)
    {t x : Fin n → ℝ} (ht : IsBinaryTreatment t) {C α : ℝ≥0} {h : ℝ → ℝ}
    (hh : HolderOnWith C α h (Icc 0 1)) {block : Fin n → Fin m}
    (hpart : IsEquallySpacedPartition m x block)
    (hvar : ∀ j : Fin m, 0 < gaussCondVarReal t (partBlock block j)) (β : ℝ) :
    |Var[fun y ↦ fisherStatistic (fun j : Fin m ↦
        gaussApproxPartCondCDF t (partBlock block j) β (gaussBlockStatS (partBlock block j) y)
          (gaussBlockStatV t (partBlock block j) y));
        trueRegJointMeasure volume gaussianLocCarrier t x h β] -
      Var[fun y ↦ fisherStatistic (fun j : Fin m ↦
        gaussPartCondCDF t x h (partBlock block j) β (gaussBlockStatS (partBlock block j) y)
          (gaussBlockStatV t (partBlock block j) y));
        trueRegJointMeasure volume gaussianLocCarrier t x h β]| ≤
      56 * (C : ℝ) * (m : ℝ) ^ (1 / 2 - (α : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) +
        8 * (C : ℝ) ^ 2 * (m : ℝ) ^ (-2 * (α : ℝ)) * (n : ℝ) := by
  obtain ⟨_, hV, _, hV0⟩ := integral_var_fisherStatistic_gaussApproxPartCondCDF ht x h block β hvar
  have hsum4 : (4 : ℝ) * (m : ℝ) = ∑ _ : Fin m, Var[gaussPitScore; gaussianReal 0 1] := by
    simp_rw [variance_gaussPitScore_eq_four, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_comm]
  rw [hV, hV0, hsum4, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j : Fin m, |Var[fun z ↦ gaussPitScore (z + gaussBlockShiftD t x h (partBlock block j));
          gaussianReal 0 1] - Var[gaussPitScore; gaussianReal 0 1]|
      ≤ ∑ j : Fin m, (56 * |gaussBlockShiftD t x h (partBlock block j)| +
          8 * (gaussBlockShiftD t x h (partBlock block j)) ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ abs_var_gaussPitScore_shift_le _
    _ = 56 * ∑ j : Fin m, |gaussBlockShiftD t x h (partBlock block j)| +
          8 * ∑ j : Fin m, (gaussBlockShiftD t x h (partBlock block j)) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ _ := by
        linarith [mul_le_mul_of_nonneg_left (sum_abs_gaussBlockShiftD_le hm ht hh hpart)
          (by norm_num : (0 : ℝ) ≤ 56), mul_le_mul_of_nonneg_left
          (sum_sq_gaussBlockShiftD_le hm ht hh hpart) (by norm_num : (0 : ℝ) ≤ 8)]

end Papers.arxiv_2603_27718
