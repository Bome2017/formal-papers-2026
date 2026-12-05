module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Razeghi, "Low-Pathwidth GRAND:
   Exact Likelihood-Ordered Enumeration for BPSK Transmission over Correlated Gaussian Noise",
   arXiv:2607.28363, https://arxiv.org/abs/2607.28363v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2607_28363.ModelMetric
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# LP-GRAND Decoder and Banded Precision Trellis Representation

Formalizes the joint BPSK-Gaussian channel law and Bayes posterior kernel, the LP-GRAND
likelihood-ordered query decoder (`alg:lp_grand`), maximum-likelihood and maximum a posteriori
optimality under complete enumeration (`thm:ml`), the zero-syndrome parity-check membership test
for binary linear codes (`cor:linear_membership`), the exact layered trellis representation for
banded precision matrices (`thm:trellis`), likelihood-ordered trellis path enumeration and state
and branch complexity bounds (`cor:exact_trellis_queries`), and non-negativity shifting for
negative branch costs (`rem:negative_branch_costs`) from `arXiv:2607.28363v1` under standard Lean
axioms.

## Main declarations
- `channelPriorMeasure`, `channelJointMeasure`, `channelPosteriorKernel`,
  `compProd_channelPosteriorKernel_eq`, `condDistrib_channelJointMeasure_ae_eq`
- `IsMetricOrderedEnumeration`, `exists_isMetricOrderedEnumeration`, `codebookMembership`,
  `feasibleNoiseEffects`, `lpGrandDecode`, `firstHitQueryIndex`, `lpGrand_ml_and_map_optimal`,
  `linearCodeFinset`, `mem_linearCode_iff_syndrome_eq_zero`,
  `lpGrand_linearCode_ml_and_map_optimal`
- `zeroPaddedBit`, `BandedState`, `bandedInitState`, `bandedLayerState`, `bandedBranchCost`,
  `bandedTransition`, `BandedTrellisPath`, `bandedTrellisPathCost`, `bandedTrellisPathEquiv`,
  `bandedTrellisPathCost_eq_quadMetric`, `sum_bandedBranchCost_eq_quadMetric`
- `isMetricOrderedEnumeration_labels_of_trellisPaths`, `trellis_prefix_queries_eq_lpGrand`,
  `card_bandedState`, `card_bandedAllLayerStates`, `card_bandedAllBranches`
- `exists_bandedBranchCost_neg`, `minLayerBranchCost`, `shiftedBranchCost`,
  `shiftedBranchCost_nonneg`, `sum_shiftedBranchCost_eq`, `areOrderEquivalent_shiftedBranchCost`
- `benchmarkParityCheck`, `benchmarkLinearCode`, `benchmarkObs`,
  `decoderTrellis_benchmark_witness`

## Source correspondence
- Joint channel model and Bayes posterior (`arXiv:2607.28363v1`): `sec:model`, `eq:ml_codeword`
- LP-GRAND ordering, membership test, decoder, ML/MAP optimality, and linear syndrome test:
  `sec:decoder`, `eq:order`, `eq:membership_test`, `alg:lp_grand`, `thm:ml`,
  `eq:first_codebook_hit`, `eq:feasible_noise_effect_set`, `app:proof_thm_ml`,
  `cor:linear_membership`, `eq:syndrome_membership`
- Banded precision trellis, exact path-cost identity, query equivalence, and negative branch
  costs: `sec:graphical`, `eq:zero_padded_bits`, `eq:banded_state`, `eq:branch`,
  `eq:state_transition`, `thm:trellis`, `eq:path_cost_identity`, `app:proof_thm_trellis`,
  `cor:exact_trellis_queries`, `app:proof_cor_exact_trellis_queries`, `rem:negative_branch_costs`,
  `eq:shifted_branch_cost`

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2607_28363

open scoped BigOperators ENNReal Matrix
open MeasureTheory ProbabilityTheory TauCeti.Probability

section ChannelMeasureAndBayesPosterior

/-- Uniform prior measure over a finite binary codebook `C ⊆ {0, 1}^n`. -/
noncomputable def channelPriorMeasure {n : ℕ} (C : Finset (Fin n → ZMod 2)) :
    Measure (Fin n → ZMod 2) :=
  (C.card : ℝ≥0∞)⁻¹ • ∑ c ∈ C, Measure.dirac c

/-- Definitional unfolding lemma for `channelPriorMeasure`. -/
theorem channelPriorMeasure_def {n : ℕ} (C : Finset (Fin n → ZMod 2)) :
    channelPriorMeasure C = (C.card : ℝ≥0∞)⁻¹ • ∑ c ∈ C, Measure.dirac c := by rfl

/-- Joint probability measure of the uniformly chosen binary codeword `C` and received real vector
`R = x(C) + N` with `N ~ N(0, cov)` on `(Fin n → ZMod 2) × EuclideanSpace ℝ (Fin n)`. -/
noncomputable def channelJointMeasure {n : ℕ} (C : Finset (Fin n → ZMod 2))
    (cov : Matrix (Fin n) (Fin n) ℝ) :
    Measure ((Fin n → ZMod 2) × EuclideanSpace ℝ (Fin n)) :=
  (C.card : ℝ≥0∞)⁻¹ •
    ∑ c ∈ C, (Measure.dirac c).prod (multivariateGaussian (bpskMod c) cov)

/-- Definitional unfolding lemma for `channelJointMeasure`. -/
theorem channelJointMeasure_def {n : ℕ} (C : Finset (Fin n → ZMod 2))
    (cov : Matrix (Fin n) (Fin n) ℝ) :
    channelJointMeasure C cov =
      (C.card : ℝ≥0∞)⁻¹ •
        ∑ c ∈ C, (Measure.dirac c).prod (multivariateGaussian (bpskMod c) cov) := by rfl

private theorem channelJointMeasure_univ_eq_one {n : ℕ} {C : Finset (Fin n → ZMod 2)}
    (hC : C.Nonempty) (cov : Matrix (Fin n) (Fin n) ℝ) :
    channelJointMeasure C cov Set.univ = 1 := by
  rw [channelJointMeasure_def]
  simp only [smul_apply, sum_apply, smul_eq_mul]
  have hterm : ∀ c ∈ C,
      ((Measure.dirac c).prod (multivariateGaussian (bpskMod c) cov)) Set.univ = 1 := by
    intro c _
    rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, measure_univ, mul_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hC.card_pos.ne')
    (ENNReal.natCast_ne_top C.card)

/-- `channelJointMeasure C cov` is always a finite measure. -/
instance instIsFiniteMeasureChannelJointMeasure {n : ℕ} (C : Finset (Fin n → ZMod 2))
    (cov : Matrix (Fin n) (Fin n) ℝ) :
    IsFiniteMeasure (channelJointMeasure C cov) := by
  constructor
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp [channelJointMeasure_def]
  · rw [channelJointMeasure_univ_eq_one hC cov]
    exact ENNReal.one_lt_top

/-- When `C` is nonempty, `channelJointMeasure C cov` is a genuine probability measure. -/
theorem isProbabilityMeasure_channelJointMeasure {n : ℕ} {C : Finset (Fin n → ZMod 2)}
    (hC : C.Nonempty) (cov : Matrix (Fin n) (Fin n) ℝ) :
    IsProbabilityMeasure (channelJointMeasure C cov) :=
  ⟨channelJointMeasure_univ_eq_one hC cov⟩

/-- First-coordinate marginal of `channelJointMeasure C cov` equals `channelPriorMeasure C`. -/
theorem map_fst_channelJointMeasure {n : ℕ} (C : Finset (Fin n → ZMod 2))
    (cov : Matrix (Fin n) (Fin n) ℝ) :
    (channelJointMeasure C cov).map Prod.fst = channelPriorMeasure C := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, channelJointMeasure_def, channelPriorMeasure_def]
  simp only [smul_apply, sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := by
    ext ⟨a, b⟩; simp
  rw [hpre, Measure.prod_prod, measure_univ, mul_one]

/-- First-coordinate marginal mass assigned to `{c}` by `channelJointMeasure C cov` is uniform
over `C`. -/
theorem map_fst_channelJointMeasure_singleton {n : ℕ} (C : Finset (Fin n → ZMod 2))
    (cov : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ZMod 2) :
    (channelJointMeasure C cov).map Prod.fst {c} =
      if c ∈ C then (C.card : ℝ≥0∞)⁻¹ else 0 := by
  rw [map_fst_channelJointMeasure, channelPriorMeasure_def]
  simp only [smul_apply, sum_apply, smul_eq_mul]
  have hsum : (∑ x ∈ C, Measure.dirac x ({c} : Set (Fin n → ZMod 2))) =
      if c ∈ C then 1 else 0 := by
    simp only [Measure.dirac_apply' _ (MeasurableSet.singleton c), Set.mem_singleton_iff,
      Set.indicator_apply, Pi.one_apply]
    split_ifs with hc
    · rw [Finset.sum_eq_single c]
      · simp
      · intro x _ hxc
        exact ite_eq_right_iff.mpr fun hcx ↦ False.elim (hxc hcx)
      · intro hnot
        exact False.elim (hnot hc)
    · refine Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun heq ↦ ?_
      exact False.elim (hc (heq ▸ hx))
  rw [hsum]
  split_ifs <;> simp

/-- Received-vector marginal `(channelJointMeasure C cov).map Prod.snd` has mixture Gaussian
Lebesgue density when `cov` is positive definite. -/
theorem map_snd_channelJointMeasure_eq_withDensity {n : ℕ} (C : Finset (Fin n → ZMod 2))
    {cov : Matrix (Fin n) (Fin n) ℝ} (hcov : cov.PosDef) :
    (channelJointMeasure C cov).map Prod.snd =
      volume.withDensity
        (fun r ↦ ∑ c ∈ C, (C.card : ℝ≥0∞)⁻¹ * multivariateGaussianPDF (bpskMod c) cov r) := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs, withDensity_apply _ hs, channelJointMeasure_def]
  simp only [smul_apply, sum_apply, smul_eq_mul, Finset.mul_sum]
  have hmeas : ∀ c ∈ C,
      Measurable (fun r ↦ (C.card : ℝ≥0∞)⁻¹ * multivariateGaussianPDF (bpskMod c) cov r) :=
    fun c _ ↦ measurable_const.mul (measurable_multivariateGaussianPDF (bpskMod c) cov)
  rw [lintegral_finsetSum C hmeas]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hpre : Prod.snd ⁻¹' s = (Set.univ : Set (Fin n → ZMod 2)) ×ˢ s := by ext ⟨a, b⟩; simp
  rw [hpre, Measure.prod_prod, measure_univ, one_mul,
    multivariateGaussian_eq_withDensity hcov (bpskMod c), withDensity_apply _ hs,
    lintegral_const_mul _ (measurable_multivariateGaussianPDF (bpskMod c) cov)]

private theorem measurable_uniformPosterior {n : ℕ} (cov : Matrix (Fin n) (Fin n) ℝ)
    (C : Finset (Fin n → ZMod 2)) (c : Fin n → ZMod 2) :
    Measurable (fun r ↦ uniformPosterior cov r C c) := by
  by_cases hc : c ∈ C
  · have heq : (fun r ↦ uniformPosterior cov r C c) =
        fun r ↦ ((1 / (C.card : ℝ)) * multivariateGaussianPDFReal (bpskMod c) cov r) /
          ∑ c' ∈ C, (1 / (C.card : ℝ)) * multivariateGaussianPDFReal (bpskMod c') cov r := by
      ext r
      simp [uniformPosterior_def, hc]
    rw [heq]
    have hnum : Measurable
        (fun r ↦ (1 / (C.card : ℝ)) * multivariateGaussianPDFReal (bpskMod c) cov r) :=
      measurable_const.mul (measurable_multivariateGaussianPDFReal (bpskMod c) cov)
    have hden : Measurable
        (fun r ↦ ∑ c' ∈ C,
          (1 / (C.card : ℝ)) * multivariateGaussianPDFReal (bpskMod c') cov r) :=
      Finset.measurable_sum C fun c' _ ↦
        measurable_const.mul (measurable_multivariateGaussianPDFReal (bpskMod c') cov)
    exact hnum.div hden
  · have heq : (fun r ↦ uniformPosterior cov r C c) = fun _ ↦ 0 := by
      ext r
      simp [uniformPosterior_def, hc]
    rw [heq]
    exact measurable_const

private theorem uniformPosterior_nonneg {n : ℕ} (cov : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (C : Finset (Fin n → ZMod 2)) (c : Fin n → ZMod 2) :
    0 ≤ uniformPosterior cov r C c := by
  rw [uniformPosterior_def]
  split_ifs with hc
  · have hinv : (0 : ℝ) ≤ 1 / (C.card : ℝ) := by positivity
    refine div_nonneg (mul_nonneg hinv (multivariateGaussianPDFReal_nonneg _ _ _)) ?_
    exact Finset.sum_nonneg fun c' _ ↦
      mul_nonneg hinv (multivariateGaussianPDFReal_nonneg _ _ _)
  · exact le_rfl

private theorem uniformPosterior_le_one {n : ℕ} (cov : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (C : Finset (Fin n → ZMod 2)) (c : Fin n → ZMod 2) :
    uniformPosterior cov r C c ≤ 1 := by
  rw [uniformPosterior_def]
  split_ifs with hc
  · have hinv : (0 : ℝ) ≤ 1 / (C.card : ℝ) := by positivity
    let num : ℝ := (1 / (C.card : ℝ)) * multivariateGaussianPDFReal (bpskMod c) cov r
    let den : ℝ := ∑ c' ∈ C, (1 / (C.card : ℝ)) * multivariateGaussianPDFReal (bpskMod c') cov r
    have hden_nonneg : 0 ≤ den := Finset.sum_nonneg fun c' _ ↦
      mul_nonneg hinv (multivariateGaussianPDFReal_nonneg (bpskMod c') cov r)
    change num / den ≤ 1
    rcases eq_or_lt_of_le hden_nonneg with hden0 | hden_pos
    · rw [← hden0, div_zero]
      norm_num
    · rw [div_le_one hden_pos]
      exact Finset.single_le_sum
        (fun c' _ ↦ mul_nonneg hinv (multivariateGaussianPDFReal_nonneg _ _ _)) hc
  · norm_num

/-- Explicit Bayes posterior transition kernel `channelPosteriorKernel cov C` from received
vectors `r` to codewords `c`, assigning mass `ENNReal.ofReal (uniformPosterior cov r C c)` to
each singleton `{c}`. -/
noncomputable def channelPosteriorKernel {n : ℕ} (cov : Matrix (Fin n) (Fin n) ℝ)
    (C : Finset (Fin n → ZMod 2)) :
    Kernel (EuclideanSpace ℝ (Fin n)) (Fin n → ZMod 2) where
  toFun r := ∑ c ∈ C, ENNReal.ofReal (uniformPosterior cov r C c) • Measure.dirac c
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s _hs ↦ ?_
    have heq : (fun r ↦
        (∑ c ∈ C, ENNReal.ofReal (uniformPosterior cov r C c) • Measure.dirac c) s) =
        fun r ↦ ∑ c ∈ C,
          ENNReal.ofReal (uniformPosterior cov r C c) * Measure.dirac c s := by
      ext r
      simp [sum_apply, smul_eq_mul]
    rw [heq]
    exact Finset.measurable_sum C fun c _ ↦
      (ENNReal.measurable_ofReal.comp (measurable_uniformPosterior cov C c)).mul measurable_const

/-- Definitional unfolding lemma for `channelPosteriorKernel`. -/
theorem channelPosteriorKernel_def {n : ℕ} (cov : Matrix (Fin n) (Fin n) ℝ)
    (C : Finset (Fin n → ZMod 2)) (r : EuclideanSpace ℝ (Fin n)) :
    channelPosteriorKernel cov C r =
      ∑ c ∈ C, ENNReal.ofReal (uniformPosterior cov r C c) • Measure.dirac c := by rfl

@[simp]
theorem channelPosteriorKernel_apply_singleton {n : ℕ} (cov : Matrix (Fin n) (Fin n) ℝ)
    (C : Finset (Fin n → ZMod 2)) (r : EuclideanSpace ℝ (Fin n)) (c : Fin n → ZMod 2) :
    channelPosteriorKernel cov C r {c} = ENNReal.ofReal (uniformPosterior cov r C c) := by
  rw [channelPosteriorKernel_def, sum_apply]
  by_cases hc : c ∈ C
  · rw [Finset.sum_eq_single c]
    · simp [smul_eq_mul]
    · intro x _ hxc
      simp [Measure.dirac_apply' _ (MeasurableSet.singleton c), Ne.symm hxc]
    · intro hnot
      exact False.elim (hnot hc)
  · have h0 : uniformPosterior cov r C c = 0 := by simp [uniformPosterior_def, hc]
    rw [h0, ENNReal.ofReal_zero]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hne : x ≠ c := fun h ↦ hc (h ▸ hx)
    simp [Measure.dirac_apply' _ (MeasurableSet.singleton c), hne]

/-- `channelPosteriorKernel cov C` is always a finite kernel. -/
instance instIsFiniteKernelChannelPosteriorKernel {n : ℕ} (cov : Matrix (Fin n) (Fin n) ℝ)
    (C : Finset (Fin n → ZMod 2)) :
    IsFiniteKernel (channelPosteriorKernel cov C) := by
  refine ⟨C.card, ENNReal.natCast_lt_top C.card, fun r ↦ ?_⟩
  rw [channelPosteriorKernel_def, sum_apply]
  calc
    (∑ c ∈ C, (ENNReal.ofReal (uniformPosterior cov r C c) • Measure.dirac c) Set.univ)
      ≤ ∑ _c ∈ C, (1 : ℝ≥0∞) := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        rw [smul_apply, measure_univ, smul_eq_mul, mul_one]
        exact ENNReal.ofReal_le_one.mpr (uniformPosterior_le_one cov r C c)
    _ = C.card := by simp

/-- When `cov` is positive definite and `C` is nonempty, `channelPosteriorKernel cov C` is a
Markov kernel. -/
theorem isMarkovKernel_channelPosteriorKernel {n : ℕ} {cov : Matrix (Fin n) (Fin n) ℝ}
    (hcov : cov.PosDef) {C : Finset (Fin n → ZMod 2)} (hC : C.Nonempty) :
    IsMarkovKernel (channelPosteriorKernel cov C) := by
  refine ⟨fun r ↦ ⟨?_⟩⟩
  rw [channelPosteriorKernel_def, sum_apply]
  have hcard_pos : (0 : ℝ) < 1 / (C.card : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr hC.card_pos)
  have hZ : 0 < ∑ c' ∈ C,
      (1 / (C.card : ℝ)) * multivariateGaussianPDFReal (bpskMod c') cov r :=
    Finset.sum_pos
      (fun c' _ ↦ mul_pos hcard_pos (multivariateGaussianPDFReal_pos hcov.det_pos _ r)) hC
  have hsum_real : ∑ c ∈ C, uniformPosterior cov r C c = 1 := by
    have hcongr : ∀ c ∈ C, uniformPosterior cov r C c =
        ((1 / (C.card : ℝ)) * multivariateGaussianPDFReal (bpskMod c) cov r) /
          ∑ c' ∈ C, (1 / (C.card : ℝ)) * multivariateGaussianPDFReal (bpskMod c') cov r := by
      intro c hc
      simp [uniformPosterior_def, hc]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_div, div_self hZ.ne']
  have hterm : ∀ c ∈ C,
      (ENNReal.ofReal (uniformPosterior cov r C c) • Measure.dirac c) Set.univ =
        ENNReal.ofReal (uniformPosterior cov r C c) := by
    intro c _
    rw [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl hterm,
    ← ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ uniformPosterior_nonneg cov r C c),
    hsum_real, ENNReal.ofReal_one]

/-- Disintegration identity connecting the received-vector marginal and `channelPosteriorKernel`
to the swapped joint channel measure `(channelJointMeasure C cov).map Prod.swap`. -/
theorem compProd_channelPosteriorKernel_eq {n : ℕ} {cov : Matrix (Fin n) (Fin n) ℝ}
    (hcov : cov.PosDef) {C : Finset (Fin n → ZMod 2)} (hC : C.Nonempty) :
    ((channelJointMeasure C cov).map Prod.snd) ⊗ₘ channelPosteriorKernel cov C =
      (channelJointMeasure C cov).map Prod.swap := by
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.compProd_apply_prod hs ht,
    map_snd_channelJointMeasure_eq_withDensity C hcov]
  let g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun r ↦ ∑ c' ∈ C, (C.card : ℝ≥0∞)⁻¹ * multivariateGaussianPDF (bpskMod c') cov r
  have hg_meas : Measurable g :=
    Finset.measurable_sum C fun c' _ ↦
      measurable_const.mul (measurable_multivariateGaussianPDF (bpskMod c') cov)
  have hκ_meas : Measurable (fun r ↦ channelPosteriorKernel cov C r t) :=
    (channelPosteriorKernel cov C).measurable_coe ht
  rw [setLIntegral_withDensity_eq_setLIntegral_mul volume hg_meas hκ_meas hs]
  have hpoint : ∀ r : EuclideanSpace ℝ (Fin n),
      (g * fun r' ↦ channelPosteriorKernel cov C r' t) r =
        ∑ c ∈ C, (C.card : ℝ≥0∞)⁻¹ *
          multivariateGaussianPDF (bpskMod c) cov r * Measure.dirac c t := by
    intro r
    change g r * (channelPosteriorKernel cov C r t) = _
    rw [channelPosteriorKernel_def, sum_apply, Finset.mul_sum]
    have hcard_pos : (0 : ℝ) < 1 / (C.card : ℝ) :=
      one_div_pos.mpr (Nat.cast_pos.mpr hC.card_pos)
    let Z : ℝ := ∑ c' ∈ C,
      (1 / (C.card : ℝ)) * multivariateGaussianPDFReal (bpskMod c') cov r
    have hZ_pos : 0 < Z :=
      Finset.sum_pos
        (fun c' _ ↦ mul_pos hcard_pos (multivariateGaussianPDFReal_pos hcov.det_pos _ r)) hC
    have hg_eq : g r = ENNReal.ofReal Z := by
      dsimp only [g, Z]
      rw [ENNReal.ofReal_sum_of_nonneg
        (fun c' _ ↦ mul_nonneg hcard_pos.le (multivariateGaussianPDFReal_nonneg _ _ _))]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      rw [ENNReal.ofReal_mul hcard_pos.le, one_div, ENNReal.ofReal_inv_of_pos
        (Nat.cast_pos.mpr hC.card_pos), ENNReal.ofReal_natCast,
        congrFun (multivariateGaussianPDF_def (bpskMod c') cov) r]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [smul_apply, smul_eq_mul, ← mul_assoc, hg_eq]
    congr 1
    have hpost : uniformPosterior cov r C c =
        ((1 / (C.card : ℝ)) * multivariateGaussianPDFReal (bpskMod c) cov r) / Z := by
      simp [uniformPosterior_def, hc, Z]
    rw [hpost, ← ENNReal.ofReal_mul hZ_pos.le, mul_div_cancel₀ _ hZ_pos.ne',
      ENNReal.ofReal_mul hcard_pos.le, one_div,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hC.card_pos), ENNReal.ofReal_natCast,
      congrFun (multivariateGaussianPDF_def (bpskMod c) cov) r]
  simp_rw [hpoint]
  have hterm_meas : ∀ c ∈ C, Measurable (fun r ↦
      (C.card : ℝ≥0∞)⁻¹ * multivariateGaussianPDF (bpskMod c) cov r * Measure.dirac c t) :=
    fun c _ ↦ (measurable_const.mul (measurable_multivariateGaussianPDF _ _)).mul measurable_const
  rw [lintegral_finsetSum C hterm_meas, Measure.map_apply measurable_swap (hs.prod ht)]
  have hswap_pre : Prod.swap ⁻¹' (s ×ˢ t) = t ×ˢ s := Set.preimage_swap_prod s t
  rw [hswap_pre, channelJointMeasure_def]
  simp only [smul_apply, sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Measure.prod_prod, multivariateGaussian_eq_withDensity hcov (bpskMod c),
    withDensity_apply _ hs]
  have hpull : (fun r ↦ (C.card : ℝ≥0∞)⁻¹ *
      multivariateGaussianPDF (bpskMod c) cov r * Measure.dirac c t) =
      fun r ↦ ((C.card : ℝ≥0∞)⁻¹ * Measure.dirac c t) *
        multivariateGaussianPDF (bpskMod c) cov r := by
    ext r
    ring
  rw [hpull, lintegral_const_mul _ (measurable_multivariateGaussianPDF (bpskMod c) cov)]
  ring

/-- Almost-everywhere agreement between Mathlib's regular conditional distribution
`condDistrib Prod.fst Prod.snd (channelJointMeasure C cov)` and `channelPosteriorKernel cov C`
when `cov` is positive definite and `C` is nonempty. -/
theorem condDistrib_channelJointMeasure_ae_eq {n : ℕ} {cov : Matrix (Fin n) (Fin n) ℝ}
    (hcov : cov.PosDef) {C : Finset (Fin n → ZMod 2)} (hC : C.Nonempty) :
    condDistrib Prod.fst Prod.snd (channelJointMeasure C cov) =ᵐ[(channelJointMeasure C cov).map
      Prod.snd] channelPosteriorKernel cov C := by
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_snd measurable_fst ?_
  exact (compProd_channelPosteriorKernel_eq hcov hC).symm

end ChannelMeasureAndBayesPosterior

section LPGrandOrderingAndOptimality

/-- Predicate stating that `seq : Fin (2 ^ n) → (Fin n → ZMod 2)` is a bijection enumerating all
binary patterns in nondecreasing order of candidate metric `W`. -/
def IsMetricOrderedEnumeration {n : ℕ} (W : (Fin n → ZMod 2) → ℝ)
    (seq : Fin (2 ^ n) → (Fin n → ZMod 2)) : Prop :=
  Function.Bijective seq ∧ Monotone (W ∘ seq)

/-- Definitional unfolding lemma for `IsMetricOrderedEnumeration`. -/
theorem isMetricOrderedEnumeration_def {n : ℕ} (W : (Fin n → ZMod 2) → ℝ)
    (seq : Fin (2 ^ n) → (Fin n → ZMod 2)) :
    IsMetricOrderedEnumeration W seq ↔ Function.Bijective seq ∧ Monotone (W ∘ seq) := by rfl

@[simp]
theorem isMetricOrderedEnumeration_iff {n : ℕ} (W : (Fin n → ZMod 2) → ℝ)
    (seq : Fin (2 ^ n) → (Fin n → ZMod 2)) :
    IsMetricOrderedEnumeration W seq ↔ Function.Bijective seq ∧ Monotone (W ∘ seq) := by rfl

/-- Bijectivity projection for `IsMetricOrderedEnumeration`. -/
theorem IsMetricOrderedEnumeration.bijective {n : ℕ} {W : (Fin n → ZMod 2) → ℝ}
    {seq : Fin (2 ^ n) → (Fin n → ZMod 2)} (h : IsMetricOrderedEnumeration W seq) :
    Function.Bijective seq :=
  h.1

/-- Monotonicity projection for `IsMetricOrderedEnumeration`. -/
theorem IsMetricOrderedEnumeration.monotone {n : ℕ} {W : (Fin n → ZMod 2) → ℝ}
    {seq : Fin (2 ^ n) → (Fin n → ZMod 2)} (h : IsMetricOrderedEnumeration W seq) :
    Monotone (W ∘ seq) :=
  h.2

/-- Every real-valued metric `W` on `Fin n → ZMod 2` admits a valid metric-ordered enumeration. -/
theorem exists_isMetricOrderedEnumeration {n : ℕ} (W : (Fin n → ZMod 2) → ℝ) :
    ∃ seq : Fin (2 ^ n) → (Fin n → ZMod 2), IsMetricOrderedEnumeration W seq := by
  have hcard : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by simp
  let e : Fin (2 ^ n) ≃ (Fin n → ZMod 2) := (Fintype.equivFinOfCardEq hcard).symm
  let σ : Equiv.Perm (Fin (2 ^ n)) := Tuple.sort (W ∘ e)
  refine ⟨e ∘ σ, e.bijective.comp σ.bijective, ?_⟩
  change Monotone ((W ∘ e) ∘ Tuple.sort (W ∘ e))
  exact Tuple.monotone_sort (W ∘ e)

/-- Ordering patterns by `quadMetric Q r` is equivalent to ordering them by `candidateEnergy Q r`
whenever `Q` is symmetric. -/
theorem monotone_quadMetric_iff_monotone_candidateEnergy {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (r : EuclideanSpace ℝ (Fin n)) (seq : Fin (2 ^ n) → (Fin n → ZMod 2)) :
    Monotone (quadMetric Q r ∘ seq) ↔ Monotone (fun q ↦ candidateEnergy Q r (seq q)) := by
  refine ⟨fun h q₁ q₂ hq ↦ ?_, fun h q₁ q₂ hq ↦ ?_⟩
  · have hle : quadMetric Q r (seq q₁) ≤ quadMetric Q r (seq q₂) := h hq
    dsimp only
    rw [candidateEnergy_eq_zero_add_quadMetric hQ r (seq q₁),
      candidateEnergy_eq_zero_add_quadMetric hQ r (seq q₂)]
    linarith
  · have hle : candidateEnergy Q r (seq q₁) ≤ candidateEnergy Q r (seq q₂) := h hq
    rw [candidateEnergy_eq_zero_add_quadMetric hQ r (seq q₁),
      candidateEnergy_eq_zero_add_quadMetric hQ r (seq q₂)] at hle
    change quadMetric Q r (seq q₁) ≤ quadMetric Q r (seq q₂)
    linarith

/-- Ordering patterns in nondecreasing `quadMetric cov⁻¹ r` is equivalent to ordering their
induced candidate words in nonincreasing conditional Gaussian likelihood when `cov` is positive
definite. -/
theorem monotone_quadMetric_iff_antitone_likelihood {n : ℕ} {cov : Matrix (Fin n) (Fin n) ℝ}
    (hcov : cov.PosDef) (r : EuclideanSpace ℝ (Fin n)) (seq : Fin (2 ^ n) → (Fin n → ZMod 2)) :
    Monotone (quadMetric cov⁻¹ r ∘ seq) ↔
      Antitone (fun q ↦ multivariateGaussianPDFReal
        (bpskMod (candidateWord (hardDecision r) (seq q))) cov r) := by
  have hQ : (cov⁻¹).IsSymm := hcov.inv.isHermitian.isSymm
  rw [monotone_quadMetric_iff_monotone_candidateEnergy hQ r seq]
  have hK : 0 < (2 * Real.pi) ^ (-(n : ℝ) / 2) * cov.det ^ (-(1 : ℝ) / 2) :=
    mul_pos (Real.rpow_pos_of_pos (mul_pos two_pos Real.pi_pos) _)
      (Real.rpow_pos_of_pos hcov.det_pos _)
  refine ⟨fun h q₁ q₂ hq ↦ ?_, fun h q₁ q₂ hq ↦ ?_⟩
  · dsimp only
    rw [← bpskNoiseEffect_def, ← bpskNoiseEffect_def,
      multivariateGaussianPDFReal_eq_scale_mul_exp, multivariateGaussianPDFReal_eq_scale_mul_exp,
      ← candidateEnergy_eq_quadEnergy, ← candidateEnergy_eq_quadEnergy,
      mul_le_mul_iff_right₀ hK, Real.exp_le_exp, neg_le_neg_iff]
    exact h hq
  · have hle := h hq; dsimp only at hle
    rw [← bpskNoiseEffect_def, ← bpskNoiseEffect_def,
      multivariateGaussianPDFReal_eq_scale_mul_exp, multivariateGaussianPDFReal_eq_scale_mul_exp,
      ← candidateEnergy_eq_quadEnergy, ← candidateEnergy_eq_quadEnergy,
      mul_le_mul_iff_right₀ hK, Real.exp_le_exp, neg_le_neg_iff] at hle
    exact hle

/-- Boolean codebook membership indicator `Φ(c) = 1{c ∈ C}` for a binary codebook `C`. -/
def codebookMembership {n : ℕ} (C : Set (Fin n → ZMod 2)) [DecidablePred (· ∈ C)]
    (c : Fin n → ZMod 2) : Bool := decide (c ∈ C)

/-- Definitional unfolding lemma for `codebookMembership`. -/
theorem codebookMembership_def {n : ℕ} (C : Set (Fin n → ZMod 2)) [DecidablePred (· ∈ C)]
    (c : Fin n → ZMod 2) :
    codebookMembership C c = decide (c ∈ C) := by rfl

@[simp]
theorem codebookMembership_eq_true_iff {n : ℕ} (C : Set (Fin n → ZMod 2)) [DecidablePred (· ∈ C)]
    (c : Fin n → ZMod 2) :
    codebookMembership C c = true ↔ c ∈ C :=
  decide_eq_true_iff

@[simp]
theorem codebookMembership_eq_false_iff {n : ℕ} (C : Set (Fin n → ZMod 2)) [DecidablePred (· ∈ C)]
    (c : Fin n → ZMod 2) :
    codebookMembership C c = false ↔ c ∉ C :=
  decide_eq_false_iff_not

/-- Codebook-compatible binary noise-effect set `{z ∈ {0, 1}^n | y + z ∈ C}` associated with
reference binary word `y` and codebook `C`. -/
def feasibleNoiseEffects {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2)) :
    Finset (Fin n → ZMod 2) :=
  Finset.univ.filter (fun z ↦ candidateWord y z ∈ C)

/-- Definitional unfolding lemma for `feasibleNoiseEffects`. -/
theorem feasibleNoiseEffects_def {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2)) :
    feasibleNoiseEffects y C = Finset.univ.filter (fun z ↦ candidateWord y z ∈ C) := by rfl

@[simp]
theorem mem_feasibleNoiseEffects {n : ℕ} {y z : Fin n → ZMod 2} {C : Finset (Fin n → ZMod 2)} :
    z ∈ feasibleNoiseEffects y C ↔ candidateWord y z ∈ C := by
  simp [feasibleNoiseEffects_def]

/-- Bijection representation `feasibleNoiseEffects y C = C.map (candidateWordEquiv y)`. -/
theorem feasibleNoiseEffects_eq_map {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2)) :
    feasibleNoiseEffects y C = C.map (candidateWordEquiv y).toEmbedding := by
  ext z
  simp only [mem_feasibleNoiseEffects, Finset.mem_map, Equiv.toEmbedding_apply,
    candidateWordEquiv_apply]
  refine ⟨fun hz ↦ ⟨candidateWord y z, hz, candidateWord_involutive y z⟩, ?_⟩
  rintro ⟨c, hc, rfl⟩
  rwa [candidateWord_involutive]

@[simp]
theorem card_feasibleNoiseEffects {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2)) :
    (feasibleNoiseEffects y C).card = C.card := by
  rw [feasibleNoiseEffects_eq_map, Finset.card_map]

/-- If `C` is nonempty, then `feasibleNoiseEffects y C` is nonempty. -/
theorem feasibleNoiseEffects_nonempty {n : ℕ} (y : Fin n → ZMod 2)
    {C : Finset (Fin n → ZMod 2)} (hC : C.Nonempty) :
    (feasibleNoiseEffects y C).Nonempty := by
  rw [feasibleNoiseEffects_eq_map]
  exact hC.map

/-- LP-GRAND query decoder with query budget `τ`: returns `some (y(r) + seq q★)` for the smallest
query index `q★ : Fin (2 ^ n)` with `(q★ : ℕ) < τ` and `y(r) + seq q★ ∈ C`, or `none`
(abandonment) if no codebook hit occurs within the first `τ` queries. -/
noncomputable def lpGrandDecode {n : ℕ} (r : EuclideanSpace ℝ (Fin n))
    (C : Finset (Fin n → ZMod 2)) (seq : Fin (2 ^ n) → (Fin n → ZMod 2)) (τ : ℕ) :
    Option (Fin n → ZMod 2) :=
  let hits := Finset.univ.filter
    (fun q : Fin (2 ^ n) ↦ (q : ℕ) < τ ∧ candidateWord (hardDecision r) (seq q) ∈ C)
  if h : hits.Nonempty then
    some (candidateWord (hardDecision r) (seq (hits.min' h)))
  else
    none

/-- Definitional unfolding lemma for `lpGrandDecode`. -/
theorem lpGrandDecode_def {n : ℕ} (r : EuclideanSpace ℝ (Fin n))
    (C : Finset (Fin n → ZMod 2)) (seq : Fin (2 ^ n) → (Fin n → ZMod 2)) (τ : ℕ) :
    lpGrandDecode r C seq τ =
      let hits := Finset.univ.filter
        (fun q : Fin (2 ^ n) ↦ (q : ℕ) < τ ∧ candidateWord (hardDecision r) (seq q) ∈ C)
      if h : hits.Nonempty then
        some (candidateWord (hardDecision r) (seq (hits.min' h)))
      else
        none := by rfl

/-- `lpGrandDecode` abandons (`= none`) if and only if none of the first `τ` queried candidate
words belong to `C`. -/
@[simp]
theorem lpGrandDecode_eq_none_iff {n : ℕ} (r : EuclideanSpace ℝ (Fin n))
    (C : Finset (Fin n → ZMod 2)) (seq : Fin (2 ^ n) → (Fin n → ZMod 2)) (τ : ℕ) :
    lpGrandDecode r C seq τ = none ↔
      ∀ q : Fin (2 ^ n), (q : ℕ) < τ → candidateWord (hardDecision r) (seq q) ∉ C := by
  rw [lpGrandDecode_def]
  dsimp only
  split_ifs with h
  · simp only [false_iff]
    rcases h with ⟨q, hq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    push Not
    exact ⟨q, hq.1, hq.2⟩
  · simp only [true_iff]
    intro q hqlt hqmem
    apply h
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqlt, hqmem⟩⟩

/-- `lpGrandDecode` returns `some c` if and only if `c` is induced by the first codebook-hitting
query index within the budget `τ`. -/
theorem lpGrandDecode_eq_some_iff {n : ℕ} (r : EuclideanSpace ℝ (Fin n))
    (C : Finset (Fin n → ZMod 2)) (seq : Fin (2 ^ n) → (Fin n → ZMod 2)) (τ : ℕ)
    (c : Fin n → ZMod 2) :
    lpGrandDecode r C seq τ = some c ↔
      ∃ qStar : Fin (2 ^ n), (qStar : ℕ) < τ ∧
        candidateWord (hardDecision r) (seq qStar) ∈ C ∧
        (∀ q < qStar, candidateWord (hardDecision r) (seq q) ∉ C) ∧
        c = candidateWord (hardDecision r) (seq qStar) := by
  rw [lpGrandDecode_def]
  set hits := Finset.univ.filter
    (fun q : Fin (2 ^ n) ↦ (q : ℕ) < τ ∧ candidateWord (hardDecision r) (seq q) ∈ C)
  dsimp only
  constructor
  · intro hdec
    split_ifs at hdec with h
    · injection hdec with hc
      let qStar := hits.min' h
      have hmem : qStar ∈ hits := Finset.min'_mem hits h
      simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      refine ⟨qStar, hmem.1, hmem.2, fun q hq hqC ↦ ?_, hc.symm⟩
      have hq_hits : q ∈ hits :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ q, lt_trans hq hmem.1, hqC⟩
      exact not_le_of_gt hq (Finset.min'_le hits q hq_hits)
  · rintro ⟨qStar, hlt, hC, hmin, rfl⟩
    have hq_hits : qStar ∈ hits :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ qStar, hlt, hC⟩
    have hne : hits.Nonempty := ⟨qStar, hq_hits⟩
    simp only [hne, ↓reduceDIte, Option.some.injEq]
    have hle : hits.min' hne ≤ qStar := Finset.min'_le hits qStar hq_hits
    rcases lt_or_eq_of_le hle with hlt_min | heq
    · have hmin_mem : hits.min' hne ∈ hits := Finset.min'_mem hits hne
      simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and] at hmin_mem
      exact False.elim (hmin (hits.min' hne) hlt_min hmin_mem.2)
    · rw [heq]

/-- Under complete enumeration (`Function.Bijective seq`) of a nonempty codebook `C`, the set of
codebook-hitting query indices is nonempty. -/
theorem hitQueryIndices_nonempty {n : ℕ} (r : EuclideanSpace ℝ (Fin n))
    {C : Finset (Fin n → ZMod 2)} (hC : C.Nonempty)
    {seq : Fin (2 ^ n) → (Fin n → ZMod 2)} (hbij : Function.Bijective seq) :
    (Finset.univ.filter
      (fun q : Fin (2 ^ n) ↦ candidateWord (hardDecision r) (seq q) ∈ C)).Nonempty := by
  rcases hC with ⟨c₀, hc₀⟩
  rcases hbij.surjective (candidateWord (hardDecision r) c₀) with ⟨q₀, hq₀⟩
  refine ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, ?_⟩⟩
  rw [hq₀, candidateWord_involutive]
  exact hc₀

/-- First codebook-hit query index `q★ = min {q | y(r) + seq q ∈ C}` under complete enumeration
of a nonempty codebook `C`. -/
noncomputable def firstHitQueryIndex {n : ℕ} (r : EuclideanSpace ℝ (Fin n))
    (C : Finset (Fin n → ZMod 2)) (hC : C.Nonempty)
    (seq : Fin (2 ^ n) → (Fin n → ZMod 2)) (hbij : Function.Bijective seq) :
    Fin (2 ^ n) :=
  (Finset.univ.filter
    (fun q : Fin (2 ^ n) ↦ candidateWord (hardDecision r) (seq q) ∈ C)).min'
    (hitQueryIndices_nonempty r hC hbij)

/-- Definitional unfolding lemma for `firstHitQueryIndex`. -/
theorem firstHitQueryIndex_def {n : ℕ} (r : EuclideanSpace ℝ (Fin n))
    (C : Finset (Fin n → ZMod 2)) (hC : C.Nonempty)
    (seq : Fin (2 ^ n) → (Fin n → ZMod 2)) (hbij : Function.Bijective seq) :
    firstHitQueryIndex r C hC seq hbij =
      (Finset.univ.filter
        (fun q : Fin (2 ^ n) ↦ candidateWord (hardDecision r) (seq q) ∈ C)).min'
        (hitQueryIndices_nonempty r hC hbij) := by rfl

/-- The candidate word at `firstHitQueryIndex` belongs to the codebook `C`. -/
theorem candidateWord_firstHitQueryIndex_mem {n : ℕ} (r : EuclideanSpace ℝ (Fin n))
    (C : Finset (Fin n → ZMod 2)) (hC : C.Nonempty)
    (seq : Fin (2 ^ n) → (Fin n → ZMod 2)) (hbij : Function.Bijective seq) :
    candidateWord (hardDecision r) (seq (firstHitQueryIndex r C hC seq hbij)) ∈ C := by
  have hmem := Finset.min'_mem
    (Finset.univ.filter (fun q : Fin (2 ^ n) ↦ candidateWord (hardDecision r) (seq q) ∈ C))
    (hitQueryIndices_nonempty r hC hbij)
  exact (Finset.mem_filter.mp hmem).2

/-- Minimality of `firstHitQueryIndex` among all codebook-hitting query indices. -/
theorem firstHitQueryIndex_le {n : ℕ} (r : EuclideanSpace ℝ (Fin n))
    (C : Finset (Fin n → ZMod 2)) (hC : C.Nonempty)
    (seq : Fin (2 ^ n) → (Fin n → ZMod 2)) (hbij : Function.Bijective seq)
    {q : Fin (2 ^ n)} (hq : candidateWord (hardDecision r) (seq q) ∈ C) :
    firstHitQueryIndex r C hC seq hbij ≤ q :=
  Finset.min'_le _ q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩)

/-- Every query strictly preceding `firstHitQueryIndex` misses the codebook `C`. -/
theorem notMem_of_lt_firstHitQueryIndex {n : ℕ} (r : EuclideanSpace ℝ (Fin n))
    (C : Finset (Fin n → ZMod 2)) (hC : C.Nonempty)
    (seq : Fin (2 ^ n) → (Fin n → ZMod 2)) (hbij : Function.Bijective seq)
    {q : Fin (2 ^ n)} (hq : q < firstHitQueryIndex r C hC seq hbij) :
    candidateWord (hardDecision r) (seq q) ∉ C :=
  fun hmem ↦ not_le_of_gt hq (firstHitQueryIndex_le r C hC seq hbij hmem)

/-- Under any complete budget `2 ^ n ≤ τ`, `lpGrandDecode` returns the candidate word at
`firstHitQueryIndex`. -/
theorem lpGrandDecode_of_budget_ge {n : ℕ} (r : EuclideanSpace ℝ (Fin n))
    (C : Finset (Fin n → ZMod 2)) (hC : C.Nonempty)
    (seq : Fin (2 ^ n) → (Fin n → ZMod 2)) (hbij : Function.Bijective seq)
    {τ : ℕ} (hτ : 2 ^ n ≤ τ) :
    lpGrandDecode r C seq τ =
      some (candidateWord (hardDecision r) (seq (firstHitQueryIndex r C hC seq hbij))) := by
  rw [lpGrandDecode_eq_some_iff]
  let qStar := firstHitQueryIndex r C hC seq hbij
  refine ⟨qStar, lt_of_lt_of_le qStar.isLt hτ,
    candidateWord_firstHitQueryIndex_mem r C hC seq hbij,
    fun q hq ↦ notMem_of_lt_firstHitQueryIndex r C hC seq hbij hq, rfl⟩

/-- Maximum-likelihood and MAP optimality of LP-GRAND under complete enumeration (`τ = 2 ^ n`)
for any nonempty binary codebook `C` over correlated Gaussian noise with positive-definite
covariance `cov`. -/
theorem lpGrand_ml_and_map_optimal {n : ℕ} {cov : Matrix (Fin n) (Fin n) ℝ}
    (hcov : cov.PosDef) (r : EuclideanSpace ℝ (Fin n))
    {C : Finset (Fin n → ZMod 2)} (hC : C.Nonempty)
    {seq : Fin (2 ^ n) → (Fin n → ZMod 2)}
    (hseq : IsMetricOrderedEnumeration (quadMetric cov⁻¹ r) seq) :
    let qStar := firstHitQueryIndex r C hC seq hseq.bijective
    let cHat := candidateWord (hardDecision r) (seq qStar)
    {q : Fin (2 ^ n) | candidateWord (hardDecision r) (seq q) ∈ C}.Nonempty ∧
      lpGrandDecode r C seq (2 ^ n) = some cHat ∧
      (∀ z ∈ feasibleNoiseEffects (hardDecision r) C,
        quadMetric cov⁻¹ r (seq qStar) ≤ quadMetric cov⁻¹ r z) ∧
      IsMinEnergyCodeword cov⁻¹ r C cHat ∧
      IsMLCodeword cov r C cHat ∧
      IsMAPCodeword cov r C cHat := by
  intro qStar cHat
  have hhit : {q : Fin (2 ^ n) | candidateWord (hardDecision r) (seq q) ∈ C}.Nonempty :=
    ⟨qStar, candidateWord_firstHitQueryIndex_mem r C hC seq hseq.bijective⟩
  have hdec : lpGrandDecode r C seq (2 ^ n) = some cHat :=
    lpGrandDecode_of_budget_ge r C hC seq hseq.bijective le_rfl
  have hmin_quad : ∀ z ∈ feasibleNoiseEffects (hardDecision r) C,
      quadMetric cov⁻¹ r (seq qStar) ≤ quadMetric cov⁻¹ r z := by
    intro z hz
    rw [mem_feasibleNoiseEffects] at hz
    rcases hseq.bijective.surjective z with ⟨q, rfl⟩
    exact hseq.monotone (firstHitQueryIndex_le r C hC seq hseq.bijective hz)
  have hml : IsMLCodeword cov r C cHat := by
    rw [isMLCodeword_candidateWord_iff_quadMetric hcov r C (seq qStar)]
    refine ⟨candidateWord_firstHitQueryIndex_mem r C hC seq hseq.bijective, fun z' hz' ↦ ?_⟩
    exact hmin_quad z' (mem_feasibleNoiseEffects.mpr hz')
  have hminE : IsMinEnergyCodeword cov⁻¹ r C cHat :=
    (isMLCodeword_iff_isMinEnergyCodeword hcov r C cHat).mp hml
  have hmap : IsMAPCodeword cov r C cHat :=
    (isMAPCodeword_iff_isMLCodeword hcov r C cHat).mpr hml
  exact ⟨hhit, hdec, hmin_quad, hminE, hml, hmap⟩

/-- Zero-syndrome membership characterization for a binary linear code `L` with parity-check
matrix `Hpc`: `y(r) + z ∈ L` if and only if `Hpc *ᵥ (y(r) + z) = 0`. -/
theorem mem_linearCode_iff_syndrome_eq_zero {n m : ℕ}
    {L : TauCeti.LinearCode (ZMod 2) (Fin n)} {Hpc : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hH : L.IsParityCheckMatrix Hpc) (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    candidateWord (hardDecision r) z ∈ L ↔ Hpc *ᵥ candidateWord (hardDecision r) z = 0 :=
  TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH _

/-- Boolean membership test characterization via zero parity-check syndrome for binary linear
codes. -/
theorem codebookMembership_linearCode_eq_true_iff {n m : ℕ}
    {L : TauCeti.LinearCode (ZMod 2) (Fin n)} {Hpc : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hH : L.IsParityCheckMatrix Hpc) [DecidablePred (· ∈ (L : Set (Fin n → ZMod 2)))]
    (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    codebookMembership (L : Set (Fin n → ZMod 2)) (candidateWord (hardDecision r) z) = true ↔
      Hpc *ᵥ candidateWord (hardDecision r) z = 0 := by
  rw [codebookMembership_eq_true_iff]
  exact mem_linearCode_iff_syndrome_eq_zero hH r z

/-- Finite codebook `Finset` associated with a binary linear code `L`. -/
noncomputable def linearCodeFinset {n : ℕ} (L : TauCeti.LinearCode (ZMod 2) (Fin n)) :
    Finset (Fin n → ZMod 2) :=
  @Finset.filter (Fin n → ZMod 2) (· ∈ L) (fun c ↦ Classical.propDecidable (c ∈ L)) Finset.univ

/-- Definitional unfolding lemma for `linearCodeFinset`. -/
theorem linearCodeFinset_def {n : ℕ} (L : TauCeti.LinearCode (ZMod 2) (Fin n)) :
    linearCodeFinset L =
      @Finset.filter (Fin n → ZMod 2) (· ∈ L) (fun c ↦ Classical.propDecidable (c ∈ L))
        Finset.univ := by rfl

@[simp]
theorem mem_linearCodeFinset {n : ℕ} {L : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {c : Fin n → ZMod 2} :
    c ∈ linearCodeFinset L ↔ c ∈ L := by
  rw [linearCodeFinset_def]
  exact (@Finset.mem_filter (Fin n → ZMod 2) (· ∈ L)
    (fun x ↦ Classical.propDecidable (x ∈ L)) Finset.univ c).trans
    (and_iff_right (Finset.mem_univ c))

/-- Every binary linear code `L` has a nonempty finite codeword set (containing `0`). -/
theorem linearCodeFinset_nonempty {n : ℕ} (L : TauCeti.LinearCode (ZMod 2) (Fin n)) :
    (linearCodeFinset L).Nonempty :=
  ⟨0, mem_linearCodeFinset.mpr L.zero_mem⟩

/-- Specialization of LP-GRAND ML and MAP optimality under complete enumeration to a binary
linear code `L` with parity-check matrix `Hpc`, certifying zero syndrome of the returned ML/MAP
codeword without an external nonemptiness hypothesis. -/
theorem lpGrand_linearCode_ml_and_map_optimal {n m : ℕ} {cov : Matrix (Fin n) (Fin n) ℝ}
    (hcov : cov.PosDef) (r : EuclideanSpace ℝ (Fin n))
    {L : TauCeti.LinearCode (ZMod 2) (Fin n)} {Hpc : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hH : L.IsParityCheckMatrix Hpc) {seq : Fin (2 ^ n) → (Fin n → ZMod 2)}
    (hseq : IsMetricOrderedEnumeration (quadMetric cov⁻¹ r) seq) :
    let hCL := linearCodeFinset_nonempty L
    let qStar := firstHitQueryIndex r (linearCodeFinset L) hCL seq hseq.bijective
    let cHat := candidateWord (hardDecision r) (seq qStar)
    lpGrandDecode r (linearCodeFinset L) seq (2 ^ n) = some cHat ∧
      Hpc *ᵥ cHat = 0 ∧
      IsMLCodeword cov r (linearCodeFinset L) cHat ∧
      IsMAPCodeword cov r (linearCodeFinset L) cHat := by
  intro hCL qStar cHat
  obtain ⟨_, hdec, _, _, hml, hmap⟩ := lpGrand_ml_and_map_optimal hcov r hCL hseq
  have hmemL : cHat ∈ L := mem_linearCodeFinset.mp
    (candidateWord_firstHitQueryIndex_mem r (linearCodeFinset L) hCL seq hseq.bijective)
  have hsyn : Hpc *ᵥ cHat = 0 :=
    (TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH cHat).mp hmemL
  exact ⟨hdec, hsyn, hml, hmap⟩

end LPGrandOrderingAndOptimality

section BandedPrecisionTrellis

/-- Zero-padded integer-indexed coordinate of `z : Fin n → ZMod 2`, equal to `z ⟨j, _⟩` for
`0 ≤ j < n` and `0` outside `[0, n)`. -/
def zeroPaddedBit {n : ℕ} (z : Fin n → ZMod 2) (j : ℤ) : ZMod 2 :=
  if h : 0 ≤ j ∧ j < (n : ℤ) then z ⟨j.toNat, by omega⟩ else 0

/-- Definitional unfolding lemma for `zeroPaddedBit`. -/
theorem zeroPaddedBit_def {n : ℕ} (z : Fin n → ZMod 2) (j : ℤ) :
    zeroPaddedBit z j =
      if h : 0 ≤ j ∧ j < (n : ℤ) then z ⟨j.toNat, by omega⟩ else 0 := by rfl

@[simp]
theorem zeroPaddedBit_of_neg {n : ℕ} (z : Fin n → ZMod 2) {j : ℤ} (hj : j < 0) :
    zeroPaddedBit z j = 0 := by
  rw [zeroPaddedBit_def]; split_ifs with h
  · omega
  · rfl

@[simp]
theorem zeroPaddedBit_of_ge {n : ℕ} (z : Fin n → ZMod 2) {j : ℤ} (hj : (n : ℤ) ≤ j) :
    zeroPaddedBit z j = 0 := by
  rw [zeroPaddedBit_def]; split_ifs with h
  · omega
  · rfl

@[simp]
theorem zeroPaddedBit_coe_fin {n : ℕ} (z : Fin n → ZMod 2) (i : Fin n) :
    zeroPaddedBit z (i : ℤ) = z i := by
  rw [zeroPaddedBit_def]
  have hi : 0 ≤ (i : ℤ) ∧ (i : ℤ) < (n : ℤ) := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr i.isLt⟩
  simp [hi]

/-- Evaluating `zeroPaddedBit z` at `(m : ℤ)` for `m < n` yields `z ⟨m, hm⟩`. -/
theorem zeroPaddedBit_coe_nat {n : ℕ} (z : Fin n → ZMod 2) {m : ℕ} (hm : m < n) :
    zeroPaddedBit z (m : ℤ) = z ⟨m, hm⟩ :=
  zeroPaddedBit_coe_fin z ⟨m, hm⟩

/-- Trellis state space `Fin ν → ZMod 2` of preceding `ν` binary coordinates (having a unique
state for `ν = 0`, modeling `{∅}`). -/
abbrev BandedState (ν : ℕ) : Type := Fin ν → ZMod 2

/-- Initial trellis state `u₀ = (0, ..., 0)` at the start of layer `0`. -/
def bandedInitState (ν : ℕ) : BandedState ν := 0

/-- Definitional unfolding lemma for `bandedInitState`. -/
theorem bandedInitState_def (ν : ℕ) : bandedInitState ν = 0 := by rfl

@[simp]
theorem bandedInitState_apply (ν : ℕ) (k : Fin ν) : bandedInitState ν k = 0 := by rfl

/-- Trellis state `u_i = (z̄_{i-ν}, ..., z̄_{i-1})` at layer boundary `i : Fin (n + 1)` induced by
binary noise-effect pattern `z : Fin n → ZMod 2`. -/
def bandedLayerState {n : ℕ} (ν : ℕ) (z : Fin n → ZMod 2) (i : Fin (n + 1)) : BandedState ν :=
  fun k : Fin ν ↦ zeroPaddedBit z ((i : ℤ) - (ν : ℤ) + (k : ℤ))

/-- Definitional unfolding lemma for `bandedLayerState`. -/
theorem bandedLayerState_def {n : ℕ} (ν : ℕ) (z : Fin n → ZMod 2) (i : Fin (n + 1)) :
    bandedLayerState ν z i =
      fun k : Fin ν ↦ zeroPaddedBit z ((i : ℤ) - (ν : ℤ) + (k : ℤ)) := by rfl

@[simp]
theorem bandedLayerState_apply {n : ℕ} (ν : ℕ) (z : Fin n → ZMod 2) (i : Fin (n + 1))
    (k : Fin ν) :
    bandedLayerState ν z i k = zeroPaddedBit z ((i : ℤ) - (ν : ℤ) + (k : ℤ)) := by rfl

@[simp]
theorem bandedLayerState_zero {n : ℕ} (ν : ℕ) (z : Fin n → ZMod 2) :
    bandedLayerState ν z 0 = bandedInitState ν := by
  ext k
  rw [bandedLayerState_apply, bandedInitState_apply, Fin.val_zero, Nat.cast_zero]
  exact zeroPaddedBit_of_neg z (by have := k.isLt; omega)

/-- For `1 ≤ d ≤ min ν i`, entry `ν - d` of `bandedLayerState ν z i.castSucc` is `z (i - d)`. -/
theorem bandedLayerState_castSucc_sub {n : ℕ} (ν : ℕ) (z : Fin n → ZMod 2) (i : Fin n)
    {d : ℕ} (hd : d ∈ Finset.Icc 1 (min ν (i : ℕ))) :
    bandedLayerState ν z i.castSucc ⟨ν - d, by have := Finset.mem_Icc.mp hd; omega⟩ =
      z ⟨(i : ℕ) - d, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by
  have hd' := Finset.mem_Icc.mp hd
  rw [bandedLayerState_apply]
  have hidx : ((i.castSucc : ℕ) : ℤ) - (ν : ℤ) + ((ν - d : ℕ) : ℤ) =
      (((i : ℕ) - d : ℕ) : ℤ) := by
    simp only [Fin.val_castSucc]; omega
  rw [hidx, zeroPaddedBit_coe_nat z (Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt)]

/-- Banded trellis branch cost `γ_i(u, b)` at coordinate layer `i : Fin n` from state `u` under
branch label `b : ZMod 2`. -/
noncomputable def bandedBranchCost {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (i : Fin n) (u : BandedState ν) (b : ZMod 2) : ℝ :=
  unaryCoeff Q r i * bitToReal b +
    ∑ d ∈ (Finset.Icc 1 (min ν (i : ℕ))).attach,
      pairwiseCoeff Q r ⟨(i : ℕ) - d.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ i *
        bitToReal (u ⟨ν - d.1, by have := Finset.mem_Icc.mp d.2; omega⟩) * bitToReal b

/-- Definitional unfolding lemma for `bandedBranchCost`. -/
theorem bandedBranchCost_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (i : Fin n) (u : BandedState ν) (b : ZMod 2) :
    bandedBranchCost Q r ν i u b =
      unaryCoeff Q r i * bitToReal b +
        ∑ d ∈ (Finset.Icc 1 (min ν (i : ℕ))).attach,
          pairwiseCoeff Q r ⟨(i : ℕ) - d.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ i *
            bitToReal (u ⟨ν - d.1, by have := Finset.mem_Icc.mp d.2; omega⟩) *
            bitToReal b := by rfl

@[simp]
theorem bandedBranchCost_zero_right {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (i : Fin n) (u : BandedState ν) :
    bandedBranchCost Q r ν i u 0 = 0 := by simp [bandedBranchCost_def]

/-- For zero half-bandwidth (`ν = 0`), `bandedBranchCost` reduces to `unaryCoeff Q r i * b`. -/
@[simp]
theorem bandedBranchCost_zero_bw {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (i : Fin n) (u : BandedState 0) (b : ZMod 2) :
    bandedBranchCost Q r 0 i u b = unaryCoeff Q r i * bitToReal b := by
  rw [bandedBranchCost_def]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun d _ ↦ ?_)
  have hd := Finset.mem_Icc.mp d.2; omega

/-- Evaluating `bandedBranchCost` along `bandedLayerState ν z i.castSucc` and `z i` recovers the
layer-`i` unary and backward-pairwise terms of `quadMetric`. -/
theorem bandedBranchCost_layerState {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (z : Fin n → ZMod 2) (i : Fin n) :
    bandedBranchCost Q r ν i (bandedLayerState ν z i.castSucc) (z i) =
      unaryCoeff Q r i * bitToReal (z i) +
        ∑ d ∈ Finset.Icc 1 (min ν (i : ℕ)),
          pairwiseCoeff Q r ⟨(i : ℕ) - d, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ i *
            bitToReal (z ⟨(i : ℕ) - d, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) *
            bitToReal (z i) := by
  rw [bandedBranchCost_def]; congr 1
  let f : ℕ → ℝ := fun d ↦
    pairwiseCoeff Q r ⟨(i : ℕ) - d, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ i *
      bitToReal (z ⟨(i : ℕ) - d, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) *
      bitToReal (z i)
  have hcongr : ∀ d ∈ (Finset.Icc 1 (min ν (i : ℕ))).attach,
      pairwiseCoeff Q r ⟨(i : ℕ) - d.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ i *
          bitToReal (bandedLayerState ν z i.castSucc
            ⟨ν - d.1, by have := Finset.mem_Icc.mp d.2; omega⟩) * bitToReal (z i) = f d.1 := by
    intro d _; dsimp only [f]; rw [bandedLayerState_castSucc_sub ν z i d.2]
  rw [Finset.sum_congr rfl hcongr]
  exact Finset.sum_attach (Finset.Icc 1 (min ν (i : ℕ))) f

/-- Successor-state transition map `T(u, b)` shifting `u : BandedState ν` left by one position
and appending `b : ZMod 2`. -/
def bandedTransition (ν : ℕ) (u : BandedState ν) (b : ZMod 2) : BandedState ν :=
  fun k : Fin ν ↦ if h : (k : ℕ) + 1 < ν then u ⟨(k : ℕ) + 1, h⟩ else b

/-- Definitional unfolding lemma for `bandedTransition`. -/
theorem bandedTransition_def (ν : ℕ) (u : BandedState ν) (b : ZMod 2) :
    bandedTransition ν u b =
      fun k : Fin ν ↦ if h : (k : ℕ) + 1 < ν then u ⟨(k : ℕ) + 1, h⟩ else b := by rfl

@[simp]
theorem bandedTransition_apply (ν : ℕ) (u : BandedState ν) (b : ZMod 2) (k : Fin ν) :
    bandedTransition ν u b k =
      if h : (k : ℕ) + 1 < ν then u ⟨(k : ℕ) + 1, h⟩ else b := by rfl

@[simp]
theorem bandedTransition_zero_bw (u : BandedState 0) (b : ZMod 2) :
    bandedTransition 0 u b = 0 := by ext k; exact Fin.elim0 k

@[simp]
theorem bandedTransition_one_bw (u : BandedState 1) (b : ZMod 2) :
    bandedTransition 1 u b = fun _ ↦ b := by
  ext k; fin_cases k; simp [bandedTransition_apply]

/-- Shifted coordinates `k + 1 < ν` of `bandedTransition ν u b` read `u ⟨k + 1, hk⟩`. -/
theorem bandedTransition_apply_of_lt {ν : ℕ} (u : BandedState ν) (b : ZMod 2)
    {k : Fin ν} (hk : (k : ℕ) + 1 < ν) :
    bandedTransition ν u b k = u ⟨(k : ℕ) + 1, hk⟩ := by simp [bandedTransition_apply, hk]

/-- Final coordinate `ν - 1` (`0 < ν`) of `bandedTransition ν u b` equals `b`. -/
theorem bandedTransition_apply_last {ν : ℕ} (hν : 0 < ν) (u : BandedState ν) (b : ZMod 2) :
    bandedTransition ν u b ⟨ν - 1, Nat.sub_lt hν zero_lt_one⟩ = b := by
  rw [bandedTransition_apply]; split_ifs with h
  · dsimp only at h; omega
  · rfl

/-- State-transition recursion `u_{i+1} = T(u_i, z_i)` satisfied by `bandedLayerState`. -/
theorem bandedLayerState_succ {n : ℕ} (ν : ℕ) (z : Fin n → ZMod 2) (i : Fin n) :
    bandedLayerState ν z i.succ =
      bandedTransition ν (bandedLayerState ν z i.castSucc) (z i) := by
  ext k
  rw [bandedLayerState_apply, bandedTransition_apply]
  split_ifs with hk
  · rw [bandedLayerState_apply]; congr 1
    simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; ring
  · have hidx : ((i.succ : ℕ) : ℤ) - (ν : ℤ) + (k : ℤ) = (i : ℤ) := by
      have := k.isLt; simp only [Fin.val_succ]; omega
    rw [hidx, zeroPaddedBit_coe_fin]

/-- Valid length-`n` path through the banded trellis of half-bandwidth `ν`, starting at
`bandedInitState ν` and evolving via `bandedTransition`. -/
@[ext]
structure BandedTrellisPath (n ν : ℕ) where
  /-- State visited at each of the `n + 1` trellis layer boundaries. -/
  states : Fin (n + 1) → BandedState ν
  /-- Binary branch label emitted across each of the `n` coordinate layers. -/
  labels : Fin n → ZMod 2
  /-- Initial state condition `states 0 = bandedInitState ν`. -/
  init_eq : states 0 = bandedInitState ν
  /-- Layer-by-layer state transition condition `states (i + 1) = T(states i, labels i)`. -/
  step_eq : ∀ i : Fin n, states i.succ = bandedTransition ν (states i.castSucc) (labels i)

/-- Every valid trellis path `P` has state trajectory uniquely determined by `P.labels` via
`bandedLayerState`. -/
theorem BandedTrellisPath.states_eq_bandedLayerState {n ν : ℕ} (P : BandedTrellisPath n ν)
    (i : Fin (n + 1)) : P.states i = bandedLayerState ν P.labels i := by
  induction i using Fin.induction with
  | zero => rw [P.init_eq, bandedLayerState_zero]
  | succ j ih => rw [P.step_eq j, ih, bandedLayerState_succ]

/-- Two valid trellis paths are equal whenever their branch-label sequences coincide. -/
theorem BandedTrellisPath.ext_labels {n ν : ℕ} {P₁ P₂ : BandedTrellisPath n ν}
    (h : P₁.labels = P₂.labels) : P₁ = P₂ := by
  ext i : 2
  · rw [P₁.states_eq_bandedLayerState i, P₂.states_eq_bandedLayerState i, h]
  · rw [h]

/-- Canonical valid trellis path traced by a binary noise-effect pattern `z : Fin n → ZMod 2`. -/
def BandedTrellisPath.ofLabels {n ν : ℕ} (z : Fin n → ZMod 2) : BandedTrellisPath n ν where
  states := bandedLayerState ν z
  labels := z
  init_eq := bandedLayerState_zero ν z
  step_eq := bandedLayerState_succ ν z

@[simp]
theorem BandedTrellisPath.ofLabels_labels {n ν : ℕ} (z : Fin n → ZMod 2) :
    (BandedTrellisPath.ofLabels (ν := ν) z).labels = z := by rfl

@[simp]
theorem BandedTrellisPath.ofLabels_states {n ν : ℕ} (z : Fin n → ZMod 2) :
    (BandedTrellisPath.ofLabels (ν := ν) z).states = bandedLayerState ν z := by rfl

/-- Explicit bijection between valid length-`n` banded trellis paths and binary noise-effect
patterns `Fin n → ZMod 2`. -/
def bandedTrellisPathEquiv (n ν : ℕ) : BandedTrellisPath n ν ≃ (Fin n → ZMod 2) where
  toFun P := P.labels
  invFun := BandedTrellisPath.ofLabels
  left_inv _ := BandedTrellisPath.ext_labels rfl
  right_inv _ := rfl

@[simp]
theorem bandedTrellisPathEquiv_apply {n ν : ℕ} (P : BandedTrellisPath n ν) :
    bandedTrellisPathEquiv n ν P = P.labels := by rfl

@[simp]
theorem bandedTrellisPathEquiv_symm_apply {n ν : ℕ} (z : Fin n → ZMod 2) :
    (bandedTrellisPathEquiv n ν).symm z = BandedTrellisPath.ofLabels z := by rfl

/-- `DecidableEq` on `BandedTrellisPath n ν` transported across `bandedTrellisPathEquiv`. -/
instance instDecidableEqBandedTrellisPath (n ν : ℕ) : DecidableEq (BandedTrellisPath n ν) :=
  (bandedTrellisPathEquiv n ν).decidableEq

/-- `Fintype` on `BandedTrellisPath n ν` transported across `bandedTrellisPathEquiv`. -/
instance instFintypeBandedTrellisPath (n ν : ℕ) : Fintype (BandedTrellisPath n ν) :=
  Fintype.ofEquiv (Fin n → ZMod 2) (bandedTrellisPathEquiv n ν).symm

@[simp]
theorem card_bandedTrellisPath (n ν : ℕ) : Fintype.card (BandedTrellisPath n ν) = 2 ^ n := by
  rw [Fintype.card_congr (bandedTrellisPathEquiv n ν)]; simp

/-- Total path cost `∑ i, γ_i(states i, labels i)` of a banded trellis path `P`. -/
noncomputable def bandedTrellisPathCost {n ν : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (P : BandedTrellisPath n ν) : ℝ :=
  ∑ i : Fin n, bandedBranchCost Q r ν i (P.states i.castSucc) (P.labels i)

/-- Definitional unfolding lemma for `bandedTrellisPathCost`. -/
theorem bandedTrellisPathCost_def {n ν : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (P : BandedTrellisPath n ν) :
    bandedTrellisPathCost Q r P =
      ∑ i : Fin n, bandedBranchCost Q r ν i (P.states i.castSucc) (P.labels i) := by rfl

/-- Exact path-cost identity: when `Q` has half-bandwidth at most `ν`, summing the trellis branch
costs along `bandedLayerState ν z` recovers `quadMetric Q r z` exactly. -/
theorem sum_bandedBranchCost_eq_quadMetric {n ν : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hBW : Matrix.HasBandwidth Q ν) (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    (∑ i : Fin n, bandedBranchCost Q r ν i (bandedLayerState ν z i.castSucc) (z i)) =
      quadMetric Q r z := by
  simp_rw [bandedBranchCost_layerState, Finset.sum_add_distrib]
  exact (quadMetric_eq_banded hBW r z).symm

/-- Exact trellis representation: for `Matrix.HasBandwidth Q ν` and `P : BandedTrellisPath n ν`,
`bandedTrellisPathCost Q r P = quadMetric Q r P.labels`. -/
theorem bandedTrellisPathCost_eq_quadMetric {n ν : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hBW : Matrix.HasBandwidth Q ν) (r : EuclideanSpace ℝ (Fin n)) (P : BandedTrellisPath n ν) :
    bandedTrellisPathCost Q r P = quadMetric Q r P.labels := by
  rw [bandedTrellisPathCost_def]; simp_rw [P.states_eq_bandedLayerState]
  exact sum_bandedBranchCost_eq_quadMetric hBW r P.labels

/-- Enumerating distinct valid trellis paths in nondecreasing `bandedTrellisPathCost Q r` yields
a valid `IsMetricOrderedEnumeration` of `quadMetric Q r` via branch-label projection. -/
theorem isMetricOrderedEnumeration_labels_of_trellisPaths {n ν : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hBW : Matrix.HasBandwidth Q ν)
    (r : EuclideanSpace ℝ (Fin n)) {Pseq : Fin (2 ^ n) → BandedTrellisPath n ν}
    (hbij : Function.Bijective Pseq) (hmono : Monotone (bandedTrellisPathCost Q r ∘ Pseq)) :
    IsMetricOrderedEnumeration (quadMetric Q r) (fun q ↦ (Pseq q).labels) := by
  refine ⟨(bandedTrellisPathEquiv n ν).bijective.comp hbij, fun q₁ q₂ hq ↦ ?_⟩
  change quadMetric Q r (Pseq q₁).labels ≤ quadMetric Q r (Pseq q₂).labels
  rw [← bandedTrellisPathCost_eq_quadMetric hBW r (Pseq q₁),
    ← bandedTrellisPathCost_eq_quadMetric hBW r (Pseq q₂)]
  exact hmono hq

/-- Likelihood-ordered trellis prefix equivalence: for every prefix length `K ≤ 2 ^ n`, the first
`K` emitted trellis path label sequences match the LP-GRAND metric profile of any metric-ordered
enumeration `seq'`, and coincide pattern-for-pattern (and candidate-for-candidate) with `seq'`
whenever both enumerations break equal-metric ties using the same reference order `tieOrder`. -/
theorem trellis_prefix_queries_eq_lpGrand {n ν : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hBW : Matrix.HasBandwidth Q ν) (r : EuclideanSpace ℝ (Fin n))
    {Pseq : Fin (2 ^ n) → BandedTrellisPath n ν} (hbij : Function.Bijective Pseq)
    (hmono : Monotone (bandedTrellisPathCost Q r ∘ Pseq))
    {seq' : Fin (2 ^ n) → (Fin n → ZMod 2)}
    (hseq' : IsMetricOrderedEnumeration (quadMetric Q r) seq')
    {K : ℕ} (hK : K ≤ 2 ^ n) :
    (∀ q : Fin K,
      quadMetric Q r (Pseq (Fin.castLE hK q)).labels = quadMetric Q r (seq' (Fin.castLE hK q))) ∧
    ∀ tieOrder : (Fin n → ZMod 2) ≃ Fin (2 ^ n),
      (∀ i j, i ≤ j → quadMetric Q r (Pseq i).labels = quadMetric Q r (Pseq j).labels →
        tieOrder (Pseq i).labels ≤ tieOrder (Pseq j).labels) →
      (∀ i j, i ≤ j → quadMetric Q r (seq' i) = quadMetric Q r (seq' j) →
        tieOrder (seq' i) ≤ tieOrder (seq' j)) →
      (∀ q : Fin K, (Pseq (Fin.castLE hK q)).labels = seq' (Fin.castLE hK q)) ∧
      (∀ q : Fin K,
        candidateWord (hardDecision r) (Pseq (Fin.castLE hK q)).labels =
          candidateWord (hardDecision r) (seq' (Fin.castLE hK q))) := by
  have hP := isMetricOrderedEnumeration_labels_of_trellisPaths hBW r hbij hmono
  refine ⟨fun q ↦ ?_, fun tieOrder htieP htie' ↦ ?_⟩
  · let e₀ : (Fin n → ZMod 2) ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq (by simp)
    let σ₁ : Equiv.Perm (Fin (2 ^ n)) :=
      Equiv.ofBijective (e₀ ∘ fun i ↦ (Pseq i).labels) (e₀.bijective.comp hP.bijective)
    let σ₂ : Equiv.Perm (Fin (2 ^ n)) :=
      Equiv.ofBijective (e₀ ∘ seq') (e₀.bijective.comp hseq'.bijective)
    have hm₁ : Monotone ((quadMetric Q r ∘ e₀.symm) ∘ σ₁) := fun i j hij ↦ by
      simpa [σ₁] using hP.monotone hij
    have hm₂ : Monotone ((quadMetric Q r ∘ e₀.symm) ∘ σ₂) := fun i j hij ↦ by
      simpa [σ₂] using hseq'.monotone hij
    have heq := congrFun (Tuple.unique_monotone hm₁ hm₂) (Fin.castLE hK q)
    simpa [σ₁, σ₂] using heq
  · let lexKey : (Fin n → ZMod 2) → ℝ ×ₗ Fin (2 ^ n) :=
      fun z ↦ toLex (quadMetric Q r z, tieOrder z)
    let σ₁ : Equiv.Perm (Fin (2 ^ n)) := Equiv.ofBijective
      (tieOrder ∘ fun i ↦ (Pseq i).labels) (tieOrder.bijective.comp hP.bijective)
    let σ₂ : Equiv.Perm (Fin (2 ^ n)) :=
      Equiv.ofBijective (tieOrder ∘ seq') (tieOrder.bijective.comp hseq'.bijective)
    have hm₁ : Monotone ((lexKey ∘ tieOrder.symm) ∘ σ₁) := by
      intro i j hij
      have hw : quadMetric Q r (Pseq i).labels ≤ quadMetric Q r (Pseq j).labels := hP.monotone hij
      have hpair : toLex (quadMetric Q r (Pseq i).labels, tieOrder (Pseq i).labels) ≤
          toLex (quadMetric Q r (Pseq j).labels, tieOrder (Pseq j).labels) := by
        rw [Prod.Lex.toLex_le_toLex]
        rcases lt_or_eq_of_le hw with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, htieP i j hij heq⟩
      simpa [σ₁, lexKey] using hpair
    have hm₂ : Monotone ((lexKey ∘ tieOrder.symm) ∘ σ₂) := by
      intro i j hij
      have hw : quadMetric Q r (seq' i) ≤ quadMetric Q r (seq' j) := hseq'.monotone hij
      have hpair : toLex (quadMetric Q r (seq' i), tieOrder (seq' i)) ≤
          toLex (quadMetric Q r (seq' j), tieOrder (seq' j)) := by
        rw [Prod.Lex.toLex_le_toLex]
        rcases lt_or_eq_of_le hw with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, htie' i j hij heq⟩
      simpa [σ₂, lexKey] using hpair
    have hlex := Tuple.unique_monotone hm₁ hm₂
    have hlabels : ∀ q : Fin K, (Pseq (Fin.castLE hK q)).labels = seq' (Fin.castLE hK q) := by
      intro q
      have hq := congrArg (fun p ↦ (ofLex p).2) (congrFun hlex (Fin.castLE hK q))
      simp only [Function.comp_apply, σ₁, σ₂, Equiv.ofBijective_apply, Equiv.symm_apply_apply,
        lexKey, ofLex_toLex] at hq
      exact tieOrder.injective hq
    exact ⟨hlabels, fun q ↦ by rw [hlabels q]⟩

/-- Number of trellis states per layer equals `2 ^ ν`. -/
theorem card_bandedState (ν : ℕ) : Fintype.card (BandedState ν) = 2 ^ ν := by simp [BandedState]

/-- Total number of trellis states across all `n + 1` layers equals `(n + 1) * 2 ^ ν`. -/
theorem card_bandedAllLayerStates (n ν : ℕ) :
    Fintype.card (Fin (n + 1) × BandedState ν) = (n + 1) * 2 ^ ν := by simp [BandedState]

/-- Total number of trellis branches across all `n` layers equals `n * 2 ^ (ν + 1)`. -/
theorem card_bandedAllBranches (n ν : ℕ) :
    Fintype.card (Fin n × BandedState ν × ZMod 2) = n * 2 ^ (ν + 1) := by
  simp [BandedState, pow_succ]

/-- Minimum branch cost `m_i = min_{(u, b)} γ_i(u, b)` across all branches at layer `i`. -/
noncomputable def minLayerBranchCost {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (i : Fin n) : ℝ :=
  ((Finset.univ : Finset (BandedState ν × ZMod 2)).image
    (fun p ↦ bandedBranchCost Q r ν i p.1 p.2)).min' (Finset.univ_nonempty.image _)

/-- Definitional unfolding lemma for `minLayerBranchCost`. -/
theorem minLayerBranchCost_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (i : Fin n) :
    minLayerBranchCost Q r ν i =
      ((Finset.univ : Finset (BandedState ν × ZMod 2)).image
        (fun p ↦ bandedBranchCost Q r ν i p.1 p.2)).min'
        (Finset.univ_nonempty.image _) := by rfl

/-- `minLayerBranchCost` is a lower bound on every branch cost at layer `i`. -/
theorem minLayerBranchCost_le {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (i : Fin n) (u : BandedState ν) (b : ZMod 2) :
    minLayerBranchCost Q r ν i ≤ bandedBranchCost Q r ν i u b := by
  rw [minLayerBranchCost_def]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(u, b), Finset.mem_univ _, rfl⟩)

/-- Every layer attains `minLayerBranchCost` at some branch `(u, b)`. -/
theorem exists_eq_minLayerBranchCost {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (i : Fin n) :
    ∃ (u : BandedState ν) (b : ZMod 2),
      bandedBranchCost Q r ν i u b = minLayerBranchCost Q r ν i := by
  have hmem := Finset.min'_mem
    ((Finset.univ : Finset (BandedState ν × ZMod 2)).image
      (fun p ↦ bandedBranchCost Q r ν i p.1 p.2))
    (Finset.univ_nonempty.image _)
  rcases Finset.mem_image.mp hmem with ⟨⟨u, b⟩, _, heq⟩
  exact ⟨u, b, heq⟩

/-- Nonnegative layer-shifted branch cost `γ_i'(u, b) = γ_i(u, b) - m_i`. -/
noncomputable def shiftedBranchCost {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (i : Fin n) (u : BandedState ν) (b : ZMod 2) : ℝ :=
  bandedBranchCost Q r ν i u b - minLayerBranchCost Q r ν i

/-- Definitional unfolding lemma for `shiftedBranchCost`. -/
theorem shiftedBranchCost_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (i : Fin n) (u : BandedState ν) (b : ZMod 2) :
    shiftedBranchCost Q r ν i u b =
      bandedBranchCost Q r ν i u b - minLayerBranchCost Q r ν i := by rfl

/-- Every shifted branch cost `shiftedBranchCost Q r ν i u b` is nonnegative. -/
theorem shiftedBranchCost_nonneg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (ν : ℕ) (i : Fin n) (u : BandedState ν) (b : ZMod 2) :
    0 ≤ shiftedBranchCost Q r ν i u b :=
  sub_nonneg.mpr (minLayerBranchCost_le Q r ν i u b)

/-- Summing `shiftedBranchCost` along any valid trellis path `P` shifts `quadMetric Q r P.labels`
by the path-independent constant `- ∑ i, minLayerBranchCost Q r ν i`. -/
theorem sum_shiftedBranchCost_path_eq {n ν : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hBW : Matrix.HasBandwidth Q ν) (r : EuclideanSpace ℝ (Fin n)) (P : BandedTrellisPath n ν) :
    (∑ i : Fin n, shiftedBranchCost Q r ν i (P.states i.castSucc) (P.labels i)) =
      quadMetric Q r P.labels - ∑ i : Fin n, minLayerBranchCost Q r ν i := by
  simp_rw [shiftedBranchCost_def, Finset.sum_sub_distrib, ← bandedTrellisPathCost_def,
    bandedTrellisPathCost_eq_quadMetric hBW r P]

/-- Summing `shiftedBranchCost` along `bandedLayerState ν z` equals
`quadMetric Q r z - ∑ i, minLayerBranchCost Q r ν i`. -/
theorem sum_shiftedBranchCost_eq {n ν : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hBW : Matrix.HasBandwidth Q ν) (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    (∑ i : Fin n, shiftedBranchCost Q r ν i (bandedLayerState ν z i.castSucc) (z i)) =
      quadMetric Q r z - ∑ i : Fin n, minLayerBranchCost Q r ν i :=
  sum_shiftedBranchCost_path_eq hBW r (BandedTrellisPath.ofLabels z)

/-- The shifted trellis path metric is affine order-equivalent (`AreOrderEquivalent`) to
`quadMetric Q r`, preserving all strict inequalities, tie classes, and minimizers. -/
theorem areOrderEquivalent_shiftedBranchCost {n ν : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hBW : Matrix.HasBandwidth Q ν) (r : EuclideanSpace ℝ (Fin n)) :
    AreOrderEquivalent (quadMetric Q r) (fun z ↦
      ∑ i : Fin n, shiftedBranchCost Q r ν i (bandedLayerState ν z i.castSucc) (z i)) := by
  rw [areOrderEquivalent_iff]
  refine ⟨1, one_pos, - ∑ i : Fin n, minLayerBranchCost Q r ν i, fun z ↦ ?_⟩
  rw [sum_shiftedBranchCost_eq hBW r z]
  ring

end BandedPrecisionTrellis

section BenchmarkWitness

/-- Parity-check matrix `H = [[1, 1]]` over `ZMod 2` for the `[2, 1]` binary repetition code. -/
def benchmarkParityCheck : Matrix (Fin 1) (Fin 2) (ZMod 2) := Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding lemma for `benchmarkParityCheck`. -/
theorem benchmarkParityCheck_def :
    benchmarkParityCheck = Matrix.of fun _ : Fin 1 ↦ fun _ : Fin 2 ↦ (1 : ZMod 2) := by rfl

@[simp]
theorem benchmarkParityCheck_apply (i : Fin 1) (j : Fin 2) :
    benchmarkParityCheck i j = 1 := by rfl

/-- The `[2, 1]` binary repetition linear code `{00, 11}` defined as the kernel of
`benchmarkParityCheck`. -/
def benchmarkLinearCode : TauCeti.LinearCode (ZMod 2) (Fin 2) := benchmarkParityCheck.checkedBy

/-- Definitional unfolding lemma for `benchmarkLinearCode`. -/
theorem benchmarkLinearCode_def : benchmarkLinearCode = benchmarkParityCheck.checkedBy := by rfl

/-- Concrete received vector `r = (1/8, -1/2)` on `EuclideanSpace ℝ (Fin 2)` whose hard-decision
word `(0, 1)` lies outside `benchmarkLinearCode`, while correlated noise (`Q_{0, 1} = -1`) makes
`z = (1, 0)` strictly lower-metric than `z = (0, 0)`. -/
noncomputable def benchmarkObs : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 / 8 : ℝ) else (-1 / 2 : ℝ))

/-- Definitional unfolding lemma for `benchmarkObs`. -/
theorem benchmarkObs_def :
    benchmarkObs =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 / 8 : ℝ) else (-1 / 2 : ℝ)) := by rfl

@[simp]
theorem benchmarkObs_apply (i : Fin 2) :
    benchmarkObs i = if i = 0 then (1 / 8 : ℝ) else (-1 / 2 : ℝ) := by rfl

private theorem benchmarkPrecision_inv_inv :
    (benchmarkPrecision⁻¹)⁻¹ = benchmarkPrecision := by
  have hdet : IsUnit benchmarkPrecision.det :=
    isUnit_iff_ne_zero.mpr benchmarkPrecision_posDef.det_pos.ne'
  exact Matrix.nonsing_inv_nonsing_inv benchmarkPrecision hdet

private theorem quadMetric_benchmarkObs_eval (z : Fin 2 → ZMod 2) :
    quadMetric benchmarkPrecision benchmarkObs z =
      (-1 / 2 : ℝ) * bitToReal (z 0) + (1 / 4 : ℝ) * bitToReal (z 1) +
        4 * bitToReal (z 0) * bitToReal (z 1) := by
  have hs0 : hardDecisionRef benchmarkObs 0 = 1 := by simp [hardDecisionRef_apply]
  have hs1 : hardDecisionRef benchmarkObs 1 = -1 := by simp [hardDecisionRef_apply]; norm_num
  have ha0 : residualRef benchmarkObs 0 = -7 / 8 := by
    rw [residualRef_apply, hs0, benchmarkObs_apply]; norm_num
  have ha1 : residualRef benchmarkObs 1 = 1 / 2 := by
    rw [residualRef_apply, hs1, benchmarkObs_apply]; norm_num
  have hQa0 : (benchmarkPrecision *ᵥ (residualRef benchmarkObs).ofLp) 0 = -9 / 4 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, benchmarkPrecision_apply]
    change (if (0 : Fin 2) = 0 then (2 : ℝ) else -1) * residualRef benchmarkObs 0 +
      (if (0 : Fin 2) = 1 then (2 : ℝ) else -1) * residualRef benchmarkObs 1 = -9 / 4
    rw [ha0, ha1]; norm_num
  have hQa1 : (benchmarkPrecision *ᵥ (residualRef benchmarkObs).ofLp) 1 = 15 / 8 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, benchmarkPrecision_apply]
    change (if (1 : Fin 2) = 0 then (2 : ℝ) else -1) * residualRef benchmarkObs 0 +
      (if (1 : Fin 2) = 1 then (2 : ℝ) else -1) * residualRef benchmarkObs 1 = 15 / 8
    rw [ha0, ha1]; norm_num
  have hu0 : unaryCoeff benchmarkPrecision benchmarkObs 0 = -1 / 2 := by
    rw [unaryCoeff_def, hs0, hQa0]; simp [benchmarkPrecision_apply]; norm_num
  have hu1 : unaryCoeff benchmarkPrecision benchmarkObs 1 = 1 / 4 := by
    rw [unaryCoeff_def, hs1, hQa1]; simp [benchmarkPrecision_apply]; norm_num
  have hp01 : pairwiseCoeff benchmarkPrecision benchmarkObs 0 1 = 4 := by
    rw [pairwiseCoeff_def, hs0, hs1, benchmarkPrecision_apply]; norm_num
  rw [quadMetric_def, Fin.sum_univ_two, hu0, hu1]
  have hpair : (∑ i : Fin 2, ∑ j : Fin 2 with i < j,
      pairwiseCoeff benchmarkPrecision benchmarkObs i j * bitToReal (z i) * bitToReal (z j)) =
      pairwiseCoeff benchmarkPrecision benchmarkObs 0 1 * bitToReal (z 0) * bitToReal (z 1) := by
    rw [Fin.sum_univ_two]
    have hf0 : Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} := by decide
    have hf1 : Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ := by decide
    rw [hf0, hf1, Finset.sum_singleton, Finset.sum_empty, add_zero]
  rw [hpair, hp01]

private theorem bandedBranchCost_benchmarkObs_neg :
    bandedBranchCost benchmarkPrecision benchmarkObs 1 0 0 1 < 0 := by
  have h0 := sum_bandedBranchCost_eq_quadMetric benchmark_witness.2.2.1 benchmarkObs
    (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
  rw [Fin.sum_univ_two, quadMetric_benchmarkObs_eval] at h0
  have hb1 : bandedBranchCost benchmarkPrecision benchmarkObs 1 1
      (bandedLayerState 1 (fun i : Fin 2 ↦ if i = 0 then 1 else 0) (1 : Fin 2).castSucc)
      ((fun i : Fin 2 ↦ if i = 0 then (1 : ZMod 2) else 0) 1) = 0 := by simp
  have hl0 : bandedLayerState 1 (fun i : Fin 2 ↦ if i = 0 then 1 else 0) (0 : Fin 2).castSucc =
      0 := bandedLayerState_zero 1 _
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [hb1, add_zero, hl0] at h0
  simp only [↓reduceIte, h10, bitToReal_one, bitToReal_zero] at h0
  linarith

/-- Concrete witness demonstrating that `bandedBranchCost` can be strictly negative (`< 0`) even
for a symmetric positive-definite tridiagonal precision matrix. -/
theorem exists_bandedBranchCost_neg :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (r : EuclideanSpace ℝ (Fin 2))
      (i : Fin 2) (u : BandedState 1) (b : ZMod 2),
      Q.PosDef ∧ Matrix.HasBandwidth Q 1 ∧ bandedBranchCost Q r 1 i u b < 0 :=
  ⟨benchmarkPrecision, benchmarkObs, 0, 0, 1, benchmarkPrecision_posDef,
    benchmark_witness.2.2.1, bandedBranchCost_benchmarkObs_neg⟩

/-- Joint non-vacuity benchmark witness instantiating `channelJointMeasure`,
`benchmarkLinearCode`, `benchmarkParityCheck`, negative branch costs, exact banded trellis path
enumeration (`ν = 1`), and LP-GRAND ML/MAP decoding on `benchmarkPrecision` (`n = 2`), where the
hard decision `(0, 1)` fails parity check while LP-GRAND outputs the unique ML/MAP codeword
`(1, 1)`. -/
theorem decoderTrellis_benchmark_witness :
    let cov := benchmarkPrecision⁻¹
    let C := linearCodeFinset benchmarkLinearCode
    IsProbabilityMeasure (channelJointMeasure C cov) ∧
      benchmarkLinearCode.IsParityCheckMatrix benchmarkParityCheck ∧
      Matrix.HasBandwidth benchmarkPrecision 1 ∧
      bandedBranchCost benchmarkPrecision benchmarkObs 1 0 0 1 < 0 ∧
      benchmarkParityCheck *ᵥ hardDecision benchmarkObs ≠ 0 ∧
      ∃ Pseq : Fin 4 → BandedTrellisPath 2 1,
        Function.Bijective Pseq ∧
        Monotone (bandedTrellisPathCost benchmarkPrecision benchmarkObs ∘ Pseq) ∧
        lpGrandDecode benchmarkObs C (fun q ↦ (Pseq q).labels) 4 = some (fun _ ↦ 1) ∧
        IsMLCodeword cov benchmarkObs C (fun _ ↦ 1) ∧
        IsMAPCodeword cov benchmarkObs C (fun _ ↦ 1) := by
  intro cov C
  have hcov : cov.PosDef := benchmarkPrecision_posDef.inv
  have hC : C.Nonempty := linearCodeFinset_nonempty benchmarkLinearCode
  have hPC : benchmarkLinearCode.IsParityCheckMatrix benchmarkParityCheck :=
    Matrix.isParityCheckMatrix_checkedBy benchmarkParityCheck
  have hBW : Matrix.HasBandwidth benchmarkPrecision 1 := benchmark_witness.2.2.1
  refine ⟨isProbabilityMeasure_channelJointMeasure hC cov, hPC, hBW,
    bandedBranchCost_benchmarkObs_neg, ?_, ?_⟩
  · intro hsyn
    have h0 : (benchmarkParityCheck *ᵥ hardDecision benchmarkObs) 0 = 0 := congrFun hsyn 0
    have hy0 : hardDecision benchmarkObs 0 = 0 := by simp [hardDecision_apply]
    have hy1 : hardDecision benchmarkObs 1 = 1 := by
      rw [hardDecision_apply, benchmarkObs_apply]
      have hnot : ¬ ((0 : ℝ) ≤ -1 / 2) := by norm_num
      simp [hnot]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, benchmarkParityCheck_apply,
      hy0, hy1, mul_zero, mul_one, zero_add, one_ne_zero] at h0
  · let zSeq : Fin 4 → (Fin 2 → ZMod 2) := fun q i ↦
      match q.val with
      | 0 => if i = 0 then 1 else 0
      | 1 => 0
      | 2 => if i = 0 then 0 else 1
      | _ => 1
    let Pseq : Fin 4 → BandedTrellisPath 2 1 := fun q ↦ BandedTrellisPath.ofLabels (zSeq q)
    have hz_inj : Function.Injective zSeq := by
      intro q₁ q₂ h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      fin_cases q₁ <;> fin_cases q₂ <;> simp [zSeq] at h0 h1 ⊢
    have hz_bij : Function.Bijective zSeq :=
      (Fintype.bijective_iff_injective_and_card zSeq).mpr ⟨hz_inj, by decide⟩
    have hP_bij : Function.Bijective Pseq :=
      (bandedTrellisPathEquiv 2 1).symm.bijective.comp hz_bij
    have hmono : Monotone (bandedTrellisPathCost benchmarkPrecision benchmarkObs ∘ Pseq) := by
      intro q₁ q₂ hq
      change bandedTrellisPathCost benchmarkPrecision benchmarkObs (Pseq q₁) ≤
        bandedTrellisPathCost benchmarkPrecision benchmarkObs (Pseq q₂)
      rw [bandedTrellisPathCost_eq_quadMetric hBW, bandedTrellisPathCost_eq_quadMetric hBW]
      simp only [Pseq, BandedTrellisPath.ofLabels_labels, quadMetric_benchmarkObs_eval]
      fin_cases q₁ <;> fin_cases q₂ <;> simp at hq ⊢ <;> norm_num [zSeq]
    have hseq : IsMetricOrderedEnumeration (quadMetric cov⁻¹ benchmarkObs) zSeq := by
      dsimp only [cov]; rw [benchmarkPrecision_inv_inv]
      exact isMetricOrderedEnumeration_labels_of_trellisPaths hBW benchmarkObs hP_bij hmono
    have hc0 : candidateWord (hardDecision benchmarkObs) (zSeq 0) = fun _ ↦ 1 := by
      ext i; fin_cases i
      · simp [candidateWord_apply, hardDecision_apply, zSeq]
      · rw [candidateWord_apply, hardDecision_apply, benchmarkObs_apply]
        have hnot : ¬ ((0 : ℝ) ≤ -1 / 2) := by norm_num
        simp [hnot, zSeq]
    have hc0_mem : (fun _ : Fin 2 ↦ (1 : ZMod 2)) ∈ C := by
      rw [mem_linearCodeFinset, TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hPC]
      ext i; fin_cases i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, benchmarkParityCheck_apply, mul_one]
      decide
    have hdec : lpGrandDecode benchmarkObs C zSeq 4 = some (fun _ ↦ 1) := by
      rw [lpGrandDecode_eq_some_iff]
      refine ⟨0, by decide, ?_, ?_, hc0.symm⟩
      · rwa [hc0]
      · intro q hq
        exact False.elim (Nat.not_lt_zero q.val hq)
    obtain ⟨_, hdec_opt, _, _, hml, hmap⟩ := lpGrand_ml_and_map_optimal hcov benchmarkObs hC hseq
    have heq_opt : candidateWord (hardDecision benchmarkObs)
        (zSeq (firstHitQueryIndex benchmarkObs C hC zSeq hseq.bijective)) = fun _ ↦ 1 :=
      Option.some.inj (hdec_opt.symm.trans hdec)
    rw [heq_opt] at hml hmap
    exact ⟨Pseq, hP_bij, hmono, hdec, hml, hmap⟩

end BenchmarkWitness

end Papers.arxiv_2607_28363
