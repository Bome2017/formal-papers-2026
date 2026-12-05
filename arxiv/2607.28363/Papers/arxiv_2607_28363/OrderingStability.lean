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

public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2607_28363.GaussMarkovModel
public import Papers.arxiv_2607_28363.ModelMetric

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Candidate Ordering Stability Under Quantization and Precision-Matrix Mismatch

Formalizes candidate-ordering stability under independent nearest-integer coefficient
quantization and precision-matrix spectral-norm mismatch, together with top-`K` overlap and
union-restricted pairwise inversion statistics (`arXiv:2607.28363v1`), proved under standard
Lean axioms:

1. **Coefficient quantization and order-preservation certificates**: nearest-integer rounding
   predicate `IsNearestIntRounding` (instantiated by both IEEE-754 ties-to-even
   `FloatingPoint.roundEven` and `round`), integer-quantized and rescaled metrics
   `intQuantizedMetric` and `rescaledQuantizedMetric`, total and banded coefficient counts
   `coeffCount` and `bandedCoeffBound`, uniform metric-error bounds, uniform and pair-specific
   strict order-preservation certificates, concrete `2 × 2` non-realizability of independently
   quantized coefficients by any symmetric positive-definite Gaussian precision model, and
   first-order Gauss–Markov quantization bounds for both `ρ ≠ 0` and `ρ = 0`.
2. **Precision-matrix mismatch bounds**: spectral-norm uniform energy perturbation bound,
   uniform and pair-specific strict order-preservation certificates, exact BPSK-to-Hamming
   Euclidean distance identity `‖x_z - x_{z'}‖ = 2 √(d_H(z, z'))`, and dominance of the uniform
   perturbation bound over the pair-specific bound via the parallelogram identity.
3. **Top-`K` overlap and union-restricted inversion rate**: top-`K` candidate sets `topKSet`,
   union `topKUnion`, tie-free unordered pairs `comparablePairs`, exact tie-exclusion count
   identity, symmetric inversion indicator `isInvertedPair`, `unionInversionRate`, and
   `topKOverlap`, including unit-interval bounds and vanishing inversion rate under
   `AreOrderEquivalent`.

## Main declarations
- `IsNearestIntRounding`, `isNearestIntRounding_roundEven`, `isNearestIntRounding_round`
- `quantizedUnary`, `quantizedPairwise`, `intQuantizedMetric`, `rescaledQuantizedMetric`,
  `areOrderEquivalent_intQuantizedMetric_rescaledQuantizedMetric`
- `coeffCount`, `bandedCoeffBound`, `bandedCoeffBound_eq_real`,
  `coeffCount_le_bandedCoeffBound`
- `abs_quadMetric_sub_rescaledQuantizedMetric_le`,
  `abs_quadMetric_sub_rescaledQuantizedMetric_le_banded`
- `sign_quadMetric_sub_eq_sign_intQuantizedMetric_sub`,
  `quadMetric_lt_iff_intQuantizedMetric_lt`
- `pairDiffCount`, `pairDiffCount_le_coeffCount`,
  `abs_rescaledQuantizedMetric_gap_sub_quadMetric_gap_le`,
  `sign_quadMetric_sub_eq_sign_rescaledQuantizedMetric_sub_of_pairDiffCount`
- `exists_quantized_coeffs_not_realizable_posDef`
- `coeffCount_gmPrec_of_ne_zero`, `abs_quadMetric_gmPrec_sub_rescaledQuantizedMetric_le`,
  `coeffCount_gmPrec_zero`, `abs_quadMetric_gmPrec_zero_sub_rescaledQuantizedMetric_le`
- `abs_candidateEnergy_sub_le`, `sign_candidateEnergy_sub_eq_of_mismatch`,
  `abs_candidateEnergy_gap_sub_le`, `norm_bpskNoiseEffect_sub_eq_two_mul_sqrt_hammingDist`,
  `pair_specific_mismatch_bound_le_uniform`
- `topKSet`, `topKUnion`, `comparablePairs`, `tiedPairs`,
  `choose_two_sub_card_comparablePairs_eq_card_tiedPairs`, `isInvertedPair`,
  `unionInversionRate`, `topKOverlap`, `unionInversionRate_eq_zero_of_areOrderEquivalent`

## Source correspondence
- Coefficient quantization and uniform/banded bounds (`arXiv:2607.28363v1`): `sec:robustness`,
  `eq:quantized_alpha`, `eq:quantized_beta`, `eq:integer_quantized_metric`,
  `eq:banded_coefficient_count`, `eq:coefficient_count_bound`, `thm:quant`,
  `eq:uniform_quantization_bound_general`, `eq:uniform_quantization_bound_banded`,
  `app:proof_thm_quant`
- Uniform and pair-specific quantization order stability, ties-to-even non-realizability, and
  first-order Gauss–Markov corollaries: `cor:quant_order`, `eq:uniform_order_condition`,
  `eq:uniform_order_preservation`, `app:proof_cor_quant_order`,
  `cor:pair_specific_quantization`, `eq:pair_specific_difference_count`,
  `eq:pair_specific_gap_bound`, `eq:pair_specific_certificate`,
  `app:proof_cor_pair_specific_quantization`, `rem:quantized_metric_interpretation`,
  `cor:gm_quantization`
- Precision-matrix spectral-norm mismatch bounds and parallelogram comparison:
  `eq:mismatched_energy`, `prop:precision_mismatch`, `eq:uniform_energy_mismatch_bound`,
  `eq:uniform_mismatch_order_condition`, `eq:mismatch_order_preservation`,
  `app:proof_prop_precision_mismatch`, `prop:pair_specific_precision_mismatch`,
  `eq:pair_specific_precision_bound`, `eq:pair_specific_precision_certificate`,
  `eq:bpsk_hamming_distance`, `app:proof_prop_pair_specific_precision_mismatch`,
  `rem:mismatch_bound_comparison`
- Top-`K` overlap and union-restricted pairwise inversion statistics:
  `ssec:ordering_robustness`, `eq:union_inversion_rate`, `eq:topk_overlap`

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2607_28363

open scoped BigOperators Matrix Matrix.Norms.L2Operator RealInnerProductSpace

section SignPerturbationHelpers

private theorem sign_eq_of_abs_sub_lt {a b : ℝ} (h : |b - a| < |a|) :
    Real.sign a = Real.sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hlt := (abs_lt.mp h).2
    rw [abs_of_neg ha] at hlt
    have hb : b < 0 := by linarith
    rw [Real.sign_of_neg ha, Real.sign_of_neg hb]
  · simp only [sub_zero, abs_zero] at h
    linarith [abs_nonneg b]
  · have hgt := (abs_lt.mp h).1
    rw [abs_of_pos ha] at hgt
    have hb : 0 < b := by linarith
    rw [Real.sign_of_pos ha, Real.sign_of_pos hb]

private theorem lt_iff_lt_of_abs_gap_sub_lt {a₁ a₂ b₁ b₂ : ℝ}
    (h : |(b₁ - b₂) - (a₁ - a₂)| < |a₁ - a₂|) :
    a₁ < a₂ ↔ b₁ < b₂ := by
  have hsign := sign_eq_of_abs_sub_lt h
  constructor
  · intro ha
    have hneg : a₁ - a₂ < 0 := sub_neg.mpr ha
    rw [Real.sign_of_neg hneg] at hsign
    by_contra hb
    have hb_nonneg : 0 ≤ b₁ - b₂ := sub_nonneg.mpr (le_of_not_gt hb)
    rcases eq_or_lt_of_le hb_nonneg with hb0 | hbpos
    · rw [← hb0, Real.sign_zero] at hsign
      norm_num at hsign
    · rw [Real.sign_of_pos hbpos] at hsign
      norm_num at hsign
  · intro hb
    have hneg : b₁ - b₂ < 0 := sub_neg.mpr hb
    rw [Real.sign_of_neg hneg] at hsign
    by_contra ha
    have ha_nonneg : 0 ≤ a₁ - a₂ := sub_nonneg.mpr (le_of_not_gt ha)
    rcases eq_or_lt_of_le ha_nonneg with ha0 | hapos
    · rw [← ha0, Real.sign_zero] at hsign
      norm_num at hsign
    · rw [Real.sign_of_pos hapos] at hsign
      norm_num at hsign

end SignPerturbationHelpers

section CoefficientQuantization

/-- Predicate characterizing a deterministic nearest-integer rounding rule `rnd : ℝ → ℤ`,
requiring `|x - rnd x| ≤ 1 / 2` for every real input `x`. -/
def IsNearestIntRounding (rnd : ℝ → ℤ) : Prop := ∀ x : ℝ, |x - (rnd x : ℝ)| ≤ 1 / 2

/-- Definitional unfolding lemma for `IsNearestIntRounding`. -/
theorem isNearestIntRounding_def (rnd : ℝ → ℤ) :
    IsNearestIntRounding rnd ↔ ∀ x : ℝ, |x - (rnd x : ℝ)| ≤ 1 / 2 := by rfl

@[simp] theorem isNearestIntRounding_iff (rnd : ℝ → ℤ) :
    IsNearestIntRounding rnd ↔ ∀ x : ℝ, |x - (rnd x : ℝ)| ≤ 1 / 2 := by rfl

/-- IEEE-754 round-to-nearest ties-to-even (`FloatingPoint.roundEven`) satisfies
`IsNearestIntRounding`. -/
theorem isNearestIntRounding_roundEven : IsNearestIntRounding FloatingPoint.roundEven :=
  fun x ↦ abs_sub_comm x _ ▸ FloatingPoint.abs_roundEven_sub_le_half x

/-- Standard half-up nearest-integer rounding (`round`) satisfies `IsNearestIntRounding`. -/
theorem isNearestIntRounding_round : IsNearestIntRounding round := abs_sub_round

/-- Under `IsNearestIntRounding rnd` and `0 < Δ`, quantizing `x` at step `Δ` incurs absolute
error at most `Δ / 2`. -/
theorem IsNearestIntRounding.abs_sub_mul_le_half {rnd : ℝ → ℤ}
    (hrnd : IsNearestIntRounding rnd) {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    |x - Δ * (rnd (x / Δ) : ℝ)| ≤ Δ / 2 := by
  have hfactor : x - Δ * (rnd (x / Δ) : ℝ) = Δ * (x / Δ - (rnd (x / Δ) : ℝ)) := by
    field_simp [hΔ.ne']
  rw [hfactor, abs_mul, abs_of_pos hΔ]
  linarith [mul_le_mul_of_nonneg_left (hrnd (x / Δ)) hΔ.le]

/-- Integer-quantized unary coefficient `α̃_i = rnd (α_i / Δ)`. -/
noncomputable def quantizedUnary {n : ℕ} (rnd : ℝ → ℤ) (Δ : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℤ :=
  rnd (unaryCoeff Q r i / Δ)

/-- Definitional unfolding lemma for `quantizedUnary`. -/
theorem quantizedUnary_def {n : ℕ} (rnd : ℝ → ℤ) (Δ : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    quantizedUnary rnd Δ Q r i = rnd (unaryCoeff Q r i / Δ) := by rfl

@[simp] theorem quantizedUnary_apply {n : ℕ} (rnd : ℝ → ℤ) (Δ : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    quantizedUnary rnd Δ Q r i = rnd (unaryCoeff Q r i / Δ) := by rfl

/-- Integer-quantized pairwise coefficient `β̃_{ij} = rnd (β_{ij} / Δ)`. -/
noncomputable def quantizedPairwise {n : ℕ} (rnd : ℝ → ℤ) (Δ : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n)) (i j : Fin n) : ℤ :=
  rnd (pairwiseCoeff Q r i j / Δ)

/-- Definitional unfolding lemma for `quantizedPairwise`. -/
theorem quantizedPairwise_def {n : ℕ} (rnd : ℝ → ℤ) (Δ : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    quantizedPairwise rnd Δ Q r i j = rnd (pairwiseCoeff Q r i j / Δ) := by rfl

@[simp] theorem quantizedPairwise_apply {n : ℕ} (rnd : ℝ → ℤ) (Δ : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    quantizedPairwise rnd Δ Q r i j = rnd (pairwiseCoeff Q r i j / Δ) := by rfl

/-- Symmetry of `quantizedPairwise` when `Q` is symmetric. -/
theorem quantizedPairwise_symm {n : ℕ} (rnd : ℝ → ℤ) (Δ : ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (r : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) : quantizedPairwise rnd Δ Q r j i = quantizedPairwise rnd Δ Q r i j := by
  rw [quantizedPairwise_def, quantizedPairwise_def, pairwiseCoeff_symm hQ]

/-- Embeds a binary coordinate `b : ZMod 2` into `ℤ` as `0` or `1`. -/
def bitToInt (b : ZMod 2) : ℤ := (b.val : ℤ)

/-- Definitional unfolding lemma for `bitToInt`. -/
theorem bitToInt_def (b : ZMod 2) : bitToInt b = (b.val : ℤ) := by rfl

@[simp] theorem bitToInt_zero : bitToInt 0 = 0 := by
  rw [bitToInt_def, ZMod.val_zero, Nat.cast_zero]

@[simp] theorem bitToInt_one : bitToInt 1 = 1 := by
  rw [bitToInt_def, show (1 : ZMod 2).val = 1 by decide, Nat.cast_one]

@[simp] theorem cast_bitToInt (b : ZMod 2) : (bitToInt b : ℝ) = bitToReal b := by
  rw [bitToInt_def, bitToReal_def, Int.cast_natCast]

/-- Integer-valued quantized quadratic metric `W̃_{r,Δ}(z)` summed over vertices `Fin n` and
active edges `{i, j} ∈ E_Q` (`i < j`). -/
noncomputable def intQuantizedMetric {n : ℕ} (rnd : ℝ → ℤ) (Δ : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) : ℤ :=
  (∑ i : Fin n, quantizedUnary rnd Δ Q r i * bitToInt (z i)) +
    ∑ i : Fin n, ∑ j : Fin n with i < j ∧ (precisionGraph Q).Adj i j,
      quantizedPairwise rnd Δ Q r i j * bitToInt (z i) * bitToInt (z j)

/-- Definitional unfolding lemma for `intQuantizedMetric`. -/
theorem intQuantizedMetric_def {n : ℕ} (rnd : ℝ → ℤ) (Δ : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    intQuantizedMetric rnd Δ Q r z =
      (∑ i : Fin n, quantizedUnary rnd Δ Q r i * bitToInt (z i)) +
        ∑ i : Fin n, ∑ j : Fin n with i < j ∧ (precisionGraph Q).Adj i j,
          quantizedPairwise rnd Δ Q r i j * bitToInt (z i) * bitToInt (z j) := by rfl

@[simp] theorem intQuantizedMetric_zero {n : ℕ} (rnd : ℝ → ℤ) (Δ : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n)) :
    intQuantizedMetric rnd Δ Q r 0 = 0 := by simp [intQuantizedMetric_def]

/-- Exact representation of `intQuantizedMetric` as an unordered sum over
`(precisionGraph Q).edgeFinset` when `Q` is symmetric. -/
theorem intQuantizedMetric_eq_sum_edgeFinset {n : ℕ} (rnd : ℝ → ℤ) (Δ : ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (r : EuclideanSpace ℝ (Fin n))
    (z : Fin n → ZMod 2) :
    intQuantizedMetric rnd Δ Q r z =
      (∑ i : Fin n, quantizedUnary rnd Δ Q r i * bitToInt (z i)) +
        ∑ e ∈ (precisionGraph Q).edgeFinset,
          Sym2.lift ⟨fun i j ↦ quantizedPairwise rnd Δ Q r i j * bitToInt (z i) * bitToInt (z j),
            fun i j ↦ by dsimp only; rw [quantizedPairwise_symm rnd Δ hQ r j i]; ring⟩ e := by
  rw [intQuantizedMetric_def]; congr 1
  let f : Fin n → Fin n → ℤ :=
    fun i j ↦ quantizedPairwise rnd Δ Q r i j * bitToInt (z i) * bitToInt (z j)
  let F : {g : Fin n → Fin n → ℤ // ∀ x y, g x y = g y x} :=
    ⟨f, fun i j ↦ by dsimp only [f]; rw [quantizedPairwise_symm rnd Δ hQ r j i]; ring⟩
  let S : Finset (Fin n × Fin n) :=
    (Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ (precisionGraph Q).Adj p.1 p.2)
  have hprod : (∑ i : Fin n, ∑ j : Fin n with i < j ∧ (precisionGraph Q).Adj i j, f i j) =
      ∑ p ∈ S, f p.1 p.2 := by simp only [S, Finset.sum_filter, Finset.sum_product]
  rw [hprod]
  change ∑ p ∈ S, f p.1 p.2 = ∑ e ∈ (precisionGraph Q).edgeFinset, Sym2.lift F e
  refine Finset.sum_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_ (fun p _ ↦ (Sym2.lift_mk F p.1 p.2).symm)
  · intro p hp
    exact (SimpleGraph.mem_edgeFinset (G := precisionGraph Q)).mpr (Finset.mem_filter.mp hp).2.2
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact False.elim (lt_asymm (Finset.mem_filter.mp hp₁).2.1
        (h1 ▸ h2 ▸ (Finset.mem_filter.mp hp₂).2.1))
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj := (SimpleGraph.mem_edgeFinset (G := precisionGraph Q)).mp he
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hadj⟩, rfl⟩
      · exact False.elim ((precisionGraph Q).loopless.irrefl a hadj)
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba, hadj.symm⟩, Sym2.eq_swap⟩

/-- Rescaled quantized quadratic metric `W_{r,Δ}^q(z) = Δ * W̃_{r,Δ}(z)`. -/
noncomputable def rescaledQuantizedMetric {n : ℕ} (rnd : ℝ → ℤ) (Δ : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) : ℝ :=
  Δ * (intQuantizedMetric rnd Δ Q r z : ℝ)

/-- Definitional unfolding lemma for `rescaledQuantizedMetric`. -/
theorem rescaledQuantizedMetric_def {n : ℕ} (rnd : ℝ → ℤ) (Δ : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    rescaledQuantizedMetric rnd Δ Q r z = Δ * (intQuantizedMetric rnd Δ Q r z : ℝ) := by rfl

@[simp] theorem rescaledQuantizedMetric_apply {n : ℕ} (rnd : ℝ → ℤ) (Δ : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    rescaledQuantizedMetric rnd Δ Q r z = Δ * (intQuantizedMetric rnd Δ Q r z : ℝ) := by rfl

/-- Evaluation of `rescaledQuantizedMetric` at the zero pattern vanishes. -/
theorem rescaledQuantizedMetric_zero {n : ℕ} (rnd : ℝ → ℤ) (Δ : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n)) :
    rescaledQuantizedMetric rnd Δ Q r 0 = 0 := by simp

/-- When `0 < Δ`, the integer-quantized metric `W̃_{r,Δ}` and the rescaled metric `W_{r,Δ}^q`
are order-equivalent, inducing identical strict comparisons and tie classes. -/
theorem areOrderEquivalent_intQuantizedMetric_rescaledQuantizedMetric {n : ℕ}
    (rnd : ℝ → ℤ) {Δ : ℝ} (hΔ : 0 < Δ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) :
    AreOrderEquivalent (fun z ↦ (intQuantizedMetric rnd Δ Q r z : ℝ))
      (rescaledQuantizedMetric rnd Δ Q r) :=
  (areOrderEquivalent_iff _ _).mpr ⟨Δ, hΔ, 0, fun _ ↦ by simp⟩

/-- Strict order equivalence between `intQuantizedMetric` (in `ℤ`) and `rescaledQuantizedMetric`
(in `ℝ`) for `0 < Δ`. -/
theorem rescaledQuantizedMetric_lt_iff_intQuantizedMetric_lt {n : ℕ}
    (rnd : ℝ → ℤ) {Δ : ℝ} (hΔ : 0 < Δ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (z z' : Fin n → ZMod 2) :
    rescaledQuantizedMetric rnd Δ Q r z < rescaledQuantizedMetric rnd Δ Q r z' ↔
      intQuantizedMetric rnd Δ Q r z < intQuantizedMetric rnd Δ Q r z' := by
  rw [(areOrderEquivalent_intQuantizedMetric_rescaledQuantizedMetric rnd hΔ Q r).lt_iff,
    Int.cast_lt]

/-- Tie-class equivalence between `intQuantizedMetric` (in `ℤ`) and `rescaledQuantizedMetric`
(in `ℝ`) for `0 < Δ`. -/
theorem rescaledQuantizedMetric_eq_iff_intQuantizedMetric_eq {n : ℕ}
    (rnd : ℝ → ℤ) {Δ : ℝ} (hΔ : 0 < Δ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (z z' : Fin n → ZMod 2) :
    rescaledQuantizedMetric rnd Δ Q r z = rescaledQuantizedMetric rnd Δ Q r z' ↔
      intQuantizedMetric rnd Δ Q r z = intQuantizedMetric rnd Δ Q r z' := by
  rw [(areOrderEquivalent_intQuantizedMetric_rescaledQuantizedMetric rnd hΔ Q r).eq_iff,
    Int.cast_inj]

/-- Expansion of `rescaledQuantizedMetric` over `(precisionGraph Q).edgeFinset` for symmetric
`Q`. -/
theorem rescaledQuantizedMetric_eq_sum_edgeFinset {n : ℕ} (rnd : ℝ → ℤ) (Δ : ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (r : EuclideanSpace ℝ (Fin n))
    (z : Fin n → ZMod 2) :
    rescaledQuantizedMetric rnd Δ Q r z =
      (∑ i : Fin n, (Δ * (quantizedUnary rnd Δ Q r i : ℝ)) * bitToReal (z i)) +
        ∑ e ∈ (precisionGraph Q).edgeFinset,
          Sym2.lift ⟨fun i j ↦
            (Δ * (quantizedPairwise rnd Δ Q r i j : ℝ)) * bitToReal (z i) * bitToReal (z j),
            fun i j ↦ by dsimp only; rw [quantizedPairwise_symm rnd Δ hQ r j i]; ring⟩ e := by
  rw [rescaledQuantizedMetric_def, intQuantizedMetric_eq_sum_edgeFinset rnd Δ hQ r z]
  push_cast; rw [mul_add, Finset.mul_sum, Finset.mul_sum]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ by rw [cast_bitToInt]; ring
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ i j => simp only [Sym2.lift_mk, Int.cast_mul, cast_bitToInt]; ring

private theorem quadMetric_sub_rescaledQuantizedMetric_eq {n : ℕ} (rnd : ℝ → ℤ) (Δ : ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (r : EuclideanSpace ℝ (Fin n))
    (z : Fin n → ZMod 2) :
    quadMetric Q r z - rescaledQuantizedMetric rnd Δ Q r z =
      (∑ i : Fin n,
          (unaryCoeff Q r i - Δ * (quantizedUnary rnd Δ Q r i : ℝ)) * bitToReal (z i)) +
        ∑ e ∈ (precisionGraph Q).edgeFinset,
          Sym2.lift ⟨fun i j ↦
            (pairwiseCoeff Q r i j - Δ * (quantizedPairwise rnd Δ Q r i j : ℝ)) *
              (bitToReal (z i) * bitToReal (z j)),
            fun i j ↦ by
              dsimp only
              rw [pairwiseCoeff_symm hQ r i j, quantizedPairwise_symm rnd Δ hQ r j i]
              ring⟩ e := by
  rw [quadMetric_eq_sum_edgeFinset hQ r z, rescaledQuantizedMetric_eq_sum_edgeFinset rnd Δ hQ r z,
    add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ by ring
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ i j => simp only [Sym2.lift_mk]; ring

/-- Total count `M_Q = n + |E_Q|` of unary and active pairwise coefficients associated with
precision matrix `Q`. -/
noncomputable def coeffCount {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  n + (precisionGraph Q).edgeFinset.card

/-- Definitional unfolding lemma for `coeffCount`. -/
theorem coeffCount_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    coeffCount Q = n + (precisionGraph Q).edgeFinset.card := by rfl

@[simp]
theorem coeffCount_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    coeffCount Q = n + (precisionGraph Q).edgeFinset.card := by rfl

/-- Banded coefficient count bound `M_ν(n) = n + ∑_{d=1}^ν (n - d)` for block length `n` and
half-bandwidth `ν`. -/
def bandedCoeffBound (n ν : ℕ) : ℕ :=
  n + ∑ d ∈ Finset.Icc 1 ν, (n - d)

/-- Definitional unfolding lemma for `bandedCoeffBound`. -/
theorem bandedCoeffBound_def (n ν : ℕ) :
    bandedCoeffBound n ν = n + ∑ d ∈ Finset.Icc 1 ν, (n - d) := by rfl

@[simp]
theorem bandedCoeffBound_zero_right (n : ℕ) : bandedCoeffBound n 0 = n := by
  simp [bandedCoeffBound_def]

/-- Closed-form natural-number identity `2 * M_ν(n) = 2 * n * (ν + 1) - ν * (ν + 1)` when
`ν ≤ n` (in particular for `0 ≤ ν ≤ n - 1`). -/
theorem two_mul_bandedCoeffBound_eq {n ν : ℕ} (hν : ν ≤ n) :
    2 * bandedCoeffBound n ν = 2 * n * (ν + 1) - ν * (ν + 1) := by
  induction ν with
  | zero => simp [bandedCoeffBound_def]
  | succ k ih =>
    have hk : k ≤ n := Nat.le_of_succ_le hν
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
    have hstep : bandedCoeffBound n (k + 1) = bandedCoeffBound n k + (n - (k + 1)) := by
      rw [bandedCoeffBound_def, hIcc, Finset.sum_insert hnotmem, bandedCoeffBound_def]; omega
    have hle1 : k * (k + 1) ≤ 2 * n * (k + 1) := Nat.mul_le_mul_right (k + 1) (by omega)
    have hmul : 2 * bandedCoeffBound n (k + 1) =
        2 * bandedCoeffBound n k + 2 * (n - (k + 1)) := by rw [hstep, Nat.mul_add]
    have hp1 : 2 * n * (k + 1 + 1) = 2 * n * (k + 1) + 2 * n := by ring
    have hp2 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    rw [hmul, ih hk, hp1, hp2]; omega

/-- Exact closed-form real identity `M_ν(n) = n (ν + 1) - ν (ν + 1) / 2` for `ν ≤ n`
(covering `0 ≤ ν ≤ n - 1`). -/
theorem bandedCoeffBound_eq_real {n ν : ℕ} (hν : ν ≤ n) :
    (bandedCoeffBound n ν : ℝ) =
      (n : ℝ) * ((ν : ℝ) + 1) - (ν : ℝ) * ((ν : ℝ) + 1) / 2 := by
  have hle : ν * (ν + 1) ≤ 2 * n * (ν + 1) := Nat.mul_le_mul_right (ν + 1) (by omega)
  have h := congrArg (Nat.cast (R := ℝ)) (two_mul_bandedCoeffBound_eq hν)
  rw [Nat.cast_mul, Nat.cast_sub hle] at h; push_cast at h; linarith

/-- Exact natural-number closed form `M_ν(n) = n * (ν + 1) - ν * (ν + 1) / 2` for `ν ≤ n`. -/
theorem bandedCoeffBound_eq {n ν : ℕ} (hν : ν ≤ n) :
    bandedCoeffBound n ν = n * (ν + 1) - ν * (ν + 1) / 2 := by
  have heven : 2 ∣ ν * (ν + 1) := by
    rcases Nat.even_or_odd ν with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  obtain ⟨m, hm⟩ := heven
  have h2 := two_mul_bandedCoeffBound_eq hν
  have hmul2 : 2 * n * (ν + 1) = 2 * (n * (ν + 1)) := by ring
  have hle : m ≤ n * (ν + 1) := by
    have : 2 * m ≤ 2 * n * (ν + 1) :=
      hm.symm.trans_le (Nat.mul_le_mul_right (ν + 1) (by omega))
    omega
  rw [hm, hmul2] at h2
  have hmdiv : (2 * m) / 2 = m := by omega
  rw [hm, hmdiv]; omega

/-- Edge-count bound `|E_Q| ≤ ∑_{d=1}^ν (n - d)` when `Q` is symmetric and has half-bandwidth
at most `ν`. -/
theorem card_edgeFinset_le_sum_Icc {n ν : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (hBW : Matrix.HasBandwidth Q ν) :
    (precisionGraph Q).edgeFinset.card ≤ ∑ d ∈ Finset.Icc 1 ν, (n - d) := by
  let P : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 ν).biUnion (fun d ↦ (Finset.range (n - d)).image (fun i ↦ (d, i)))
  have hcardP : P.card = ∑ d ∈ Finset.Icc 1 ν, (n - d) := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Finset.card_range]
    · intro d₁ _ d₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp₁ hp₂; simp only [Finset.mem_image] at hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := hp₁; obtain ⟨_, _, heq⟩ := hp₂
      exact hne (Prod.mk.inj heq).1.symm
  rw [← hcardP]
  let φ : Sym2 (Fin n) → ℕ × ℕ :=
    Sym2.lift ⟨fun i j ↦ (Int.natAbs ((i : ℤ) - (j : ℤ)), min (i : ℕ) (j : ℕ)),
      fun i j ↦ by
        dsimp only
        rw [show Int.natAbs ((i : ℤ) - (j : ℤ)) = Int.natAbs ((j : ℤ) - (i : ℤ)) by omega,
          min_comm]⟩
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro e he; rw [Finset.mem_coe] at he ⊢
    induction e using Sym2.ind with
    | _ i j =>
      have hadj0 : (precisionGraph Q).Adj i j :=
        (SimpleGraph.mem_edgeFinset (G := precisionGraph Q)).mp he
      have hadj := (precisionGraph_adj_iff hQ).mp hadj0
      have hdist_pos : 1 ≤ Int.natAbs ((i : ℤ) - (j : ℤ)) := by
        by_contra h0; exact hadj.1 (Fin.ext (by omega))
      have hdist_le : Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ ν := by
        by_contra hgt; exact hadj.2 ((Matrix.hasBandwidth_def Q ν).mp hBW i j (by omega))
      have hi_lt := i.isLt; have hj_lt := j.isLt
      have hmin_lt : min (i : ℕ) (j : ℕ) < n - Int.natAbs ((i : ℤ) - (j : ℤ)) := by omega
      change (Int.natAbs ((i : ℤ) - (j : ℤ)), min (i : ℕ) (j : ℕ)) ∈ P
      simp only [P, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨Int.natAbs ((i : ℤ) - (j : ℤ)), ⟨hdist_pos, hdist_le⟩,
        min (i : ℕ) (j : ℕ), hmin_lt, rfl⟩
  · intro e₁ _ e₂ _ heq
    induction e₁ using Sym2.ind with
    | _ i₁ j₁ =>
      induction e₂ using Sym2.ind with
      | _ i₂ j₂ =>
        simp only [φ, Sym2.lift_mk, Prod.mk.injEq] at heq
        obtain ⟨hd, hm⟩ := heq
        have h1 : ((i₁ : ℕ) ≤ (j₁ : ℕ) ∧ (j₁ : ℕ) = (i₁ : ℕ) + Int.natAbs ((i₁ : ℤ) - (j₁ : ℤ))) ∨
            ((j₁ : ℕ) ≤ (i₁ : ℕ) ∧ (i₁ : ℕ) = (j₁ : ℕ) + Int.natAbs ((i₁ : ℤ) - (j₁ : ℤ))) := by
          omega
        have h2 : ((i₂ : ℕ) ≤ (j₂ : ℕ) ∧ (j₂ : ℕ) = (i₂ : ℕ) + Int.natAbs ((i₂ : ℤ) - (j₂ : ℤ))) ∨
            ((j₂ : ℕ) ≤ (i₂ : ℕ) ∧ (i₂ : ℕ) = (j₂ : ℕ) + Int.natAbs ((i₂ : ℤ) - (j₂ : ℤ))) := by
          omega
        rw [Sym2.eq_iff]
        rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩
        · exact Or.inl ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        · exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        · exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        · exact Or.inl ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- Total coefficient count bound `M_Q ≤ M_ν(n)` when `Q` is symmetric and has half-bandwidth
at most `ν`. -/
theorem coeffCount_le_bandedCoeffBound {n ν : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (hBW : Matrix.HasBandwidth Q ν) :
    coeffCount Q ≤ bandedCoeffBound n ν :=
  Nat.add_le_add_left (card_edgeFinset_le_sum_Icc hQ hBW) n

/-- Uniform metric-error bound under nearest-integer coefficient quantization for a general
interaction graph: `|W_r(z) - W_{r,Δ}^q(z)| ≤ (Δ / 2) * M_Q`. -/
theorem abs_quadMetric_sub_rescaledQuantizedMetric_le {n : ℕ} {rnd : ℝ → ℤ}
    (hrnd : IsNearestIntRounding rnd) {Δ : ℝ} (hΔ : 0 < Δ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (r : EuclideanSpace ℝ (Fin n))
    (z : Fin n → ZMod 2) :
    |quadMetric Q r z - rescaledQuantizedMetric rnd Δ Q r z| ≤
      (Δ / 2) * (coeffCount Q : ℝ) := by
  rw [quadMetric_sub_rescaledQuantizedMetric_eq rnd Δ hQ r z, coeffCount_def, Nat.cast_add,
    mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ Δ / 2) fun i _ ↦ ?_).trans_eq ?_)
    · rw [abs_mul, abs_of_nonneg (bitToReal_nonneg (z i)), quantizedUnary_def]
      exact (mul_le_mul (hrnd.abs_sub_mul_le_half hΔ _) (bitToReal_le_one (z i))
        (bitToReal_nonneg (z i)) (by positivity)).trans_eq (mul_one _)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ Δ / 2) fun e _ ↦ ?_).trans_eq ?_)
    · induction e using Sym2.ind with
      | _ i j =>
        simp only [Sym2.lift_mk]
        have hnn := mul_nonneg (bitToReal_nonneg (z i)) (bitToReal_nonneg (z j))
        have hle1 := (mul_le_mul (bitToReal_le_one (z i)) (bitToReal_le_one (z j))
          (bitToReal_nonneg _) zero_le_one).trans_eq (one_mul 1)
        rw [abs_mul, abs_of_nonneg hnn, quantizedPairwise_def]
        exact (mul_le_mul (hrnd.abs_sub_mul_le_half hΔ _) hle1 hnn
          (by positivity)).trans_eq (mul_one _)
    · rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Banded uniform metric-error bound under nearest-integer coefficient quantization when `Q`
has half-bandwidth at most `ν`: `|W_r(z) - W_{r,Δ}^q(z)| ≤ (Δ / 2) * M_ν(n)`. -/
theorem abs_quadMetric_sub_rescaledQuantizedMetric_le_banded {n ν : ℕ} {rnd : ℝ → ℤ}
    (hrnd : IsNearestIntRounding rnd) {Δ : ℝ} (hΔ : 0 < Δ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (hBW : Matrix.HasBandwidth Q ν)
    (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    |quadMetric Q r z - rescaledQuantizedMetric rnd Δ Q r z| ≤
      (Δ / 2) * (bandedCoeffBound n ν : ℝ) :=
  (abs_quadMetric_sub_rescaledQuantizedMetric_le hrnd hΔ hQ r z).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (coeffCount_le_bandedCoeffBound hQ hBW))
      (by positivity))

/-- Uniform gap-perturbation bound
`|(W_{r,Δ}^q(z) - W_{r,Δ}^q(z')) - (W_r(z) - W_r(z'))| ≤ Δ * M_Q`. -/
theorem abs_rescaledQuantizedMetric_gap_sub_le_uniform {n : ℕ} {rnd : ℝ → ℤ}
    (hrnd : IsNearestIntRounding rnd) {Δ : ℝ} (hΔ : 0 < Δ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (r : EuclideanSpace ℝ (Fin n))
    (z z' : Fin n → ZMod 2) :
    |(rescaledQuantizedMetric rnd Δ Q r z - rescaledQuantizedMetric rnd Δ Q r z') -
        (quadMetric Q r z - quadMetric Q r z')| ≤
      Δ * (coeffCount Q : ℝ) := by
  have hz := abs_sub_comm (quadMetric Q r z) (rescaledQuantizedMetric rnd Δ Q r z) ▸
    abs_quadMetric_sub_rescaledQuantizedMetric_le hrnd hΔ hQ r z
  have hz' := abs_quadMetric_sub_rescaledQuantizedMetric_le hrnd hΔ hQ r z'
  rw [show (rescaledQuantizedMetric rnd Δ Q r z - rescaledQuantizedMetric rnd Δ Q r z') -
      (quadMetric Q r z - quadMetric Q r z') =
    (rescaledQuantizedMetric rnd Δ Q r z - quadMetric Q r z) +
      (quadMetric Q r z' - rescaledQuantizedMetric rnd Δ Q r z') by ring]
  exact (abs_add_le _ _).trans ((add_le_add hz hz').trans_eq (by ring))

/-- Uniform sufficient condition for gap-sign preservation: if `Δ * M_Q < |W_r(z) - W_r(z')|`,
then `W_r(z) - W_r(z')` and `W̃_{r,Δ}(z) - W̃_{r,Δ}(z')` have the same `Real.sign`. -/
theorem sign_quadMetric_sub_eq_sign_intQuantizedMetric_sub {n : ℕ} {rnd : ℝ → ℤ}
    (hrnd : IsNearestIntRounding rnd) {Δ : ℝ} (hΔ : 0 < Δ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (r : EuclideanSpace ℝ (Fin n))
    {z z' : Fin n → ZMod 2}
    (hgap : Δ * (coeffCount Q : ℝ) < |quadMetric Q r z - quadMetric Q r z'|) :
    Real.sign (quadMetric Q r z - quadMetric Q r z') =
      Real.sign ((intQuantizedMetric rnd Δ Q r z : ℝ) -
        (intQuantizedMetric rnd Δ Q r z' : ℝ)) := by
  have hpert := (abs_rescaledQuantizedMetric_gap_sub_le_uniform hrnd hΔ hQ r z z').trans_lt hgap
  rw [sign_eq_of_abs_sub_lt hpert, rescaledQuantizedMetric_def, rescaledQuantizedMetric_def,
    ← mul_sub]
  set d : ℝ := (intQuantizedMetric rnd Δ Q r z : ℝ) - (intQuantizedMetric rnd Δ Q r z' : ℝ)
  rcases lt_trichotomy d 0 with hd | hd | hd
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hΔ hd), Real.sign_of_neg hd]
  · rw [hd, mul_zero, Real.sign_zero]
  · rw [Real.sign_of_pos (mul_pos hΔ hd), Real.sign_of_pos hd]

/-- Uniform sufficient condition for strict pairwise-order preservation: if
`Δ * M_Q < |W_r(z) - W_r(z')|`, then `z` and `z'` have the same strict order under `W_r` and
`W̃_{r,Δ}`. -/
theorem quadMetric_lt_iff_intQuantizedMetric_lt {n : ℕ} {rnd : ℝ → ℤ}
    (hrnd : IsNearestIntRounding rnd) {Δ : ℝ} (hΔ : 0 < Δ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (r : EuclideanSpace ℝ (Fin n))
    {z z' : Fin n → ZMod 2}
    (hgap : Δ * (coeffCount Q : ℝ) < |quadMetric Q r z - quadMetric Q r z'|) :
    quadMetric Q r z < quadMetric Q r z' ↔
      intQuantizedMetric rnd Δ Q r z < intQuantizedMetric rnd Δ Q r z' := by
  have hpert := (abs_rescaledQuantizedMetric_gap_sub_le_uniform hrnd hΔ hQ r z z').trans_lt hgap
  rw [lt_iff_lt_of_abs_gap_sub_lt hpert,
    rescaledQuantizedMetric_lt_iff_intQuantizedMetric_lt rnd hΔ Q r z z']

/-- Bandwidth-based sufficient condition for sign and strict-order preservation: if
`Matrix.HasBandwidth Q ν` and `Δ * M_ν(n) < |W_r(z) - W_r(z')|`, then `W_r` and `W̃_{r,Δ}` induce
the same gap sign and strict pairwise order on `z, z'`. -/
theorem sign_and_lt_iff_intQuantizedMetric_of_banded {n ν : ℕ} {rnd : ℝ → ℤ}
    (hrnd : IsNearestIntRounding rnd) {Δ : ℝ} (hΔ : 0 < Δ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (hBW : Matrix.HasBandwidth Q ν)
    (r : EuclideanSpace ℝ (Fin n)) {z z' : Fin n → ZMod 2}
    (hgap : Δ * (bandedCoeffBound n ν : ℝ) < |quadMetric Q r z - quadMetric Q r z'|) :
    Real.sign (quadMetric Q r z - quadMetric Q r z') =
        Real.sign ((intQuantizedMetric rnd Δ Q r z : ℝ) -
          (intQuantizedMetric rnd Δ Q r z' : ℝ)) ∧
      (quadMetric Q r z < quadMetric Q r z' ↔
        intQuantizedMetric rnd Δ Q r z < intQuantizedMetric rnd Δ Q r z') := by
  have hgap' : Δ * (coeffCount Q : ℝ) < |quadMetric Q r z - quadMetric Q r z'| :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (coeffCount_le_bandedCoeffBound hQ hBW))
      hΔ.le).trans_lt hgap
  exact ⟨sign_quadMetric_sub_eq_sign_intQuantizedMetric_sub hrnd hΔ hQ r hgap',
    quadMetric_lt_iff_intQuantizedMetric_lt hrnd hΔ hQ r hgap'⟩

/-- Pair-specific active monomial difference count
`D_Q(z, z') = ∑_i |z_i - z'_i| + ∑_{{i,j} ∈ E_Q} |z_i z_j - z'_i z'_j|`. -/
noncomputable def pairDiffCount {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (z z' : Fin n → ZMod 2) : ℝ :=
  (∑ i : Fin n, |bitToReal (z i) - bitToReal (z' i)|) +
    ∑ e ∈ (precisionGraph Q).edgeFinset,
      Sym2.lift ⟨fun i j ↦ |bitToReal (z i) * bitToReal (z j) -
          bitToReal (z' i) * bitToReal (z' j)|,
        fun i j ↦ by dsimp only; ring_nf⟩ e

/-- Definitional unfolding lemma for `pairDiffCount`. -/
theorem pairDiffCount_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (z z' : Fin n → ZMod 2) :
    pairDiffCount Q z z' =
      (∑ i : Fin n, |bitToReal (z i) - bitToReal (z' i)|) +
        ∑ e ∈ (precisionGraph Q).edgeFinset,
          Sym2.lift ⟨fun i j ↦ |bitToReal (z i) * bitToReal (z j) -
              bitToReal (z' i) * bitToReal (z' j)|,
            fun i j ↦ by dsimp only; ring_nf⟩ e := by rfl

@[simp]
theorem pairDiffCount_self {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ZMod 2) :
    pairDiffCount Q z z = 0 := by
  rw [pairDiffCount_def]
  have h1 : (∑ i : Fin n, |bitToReal (z i) - bitToReal (z i)|) = 0 := by simp
  have h2 : (∑ e ∈ (precisionGraph Q).edgeFinset,
      Sym2.lift ⟨fun i j ↦ |bitToReal (z i) * bitToReal (z j) -
          bitToReal (z i) * bitToReal (z j)|,
        fun i j ↦ by dsimp only; ring_nf⟩ e) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by induction e using Sym2.ind with | _ i j => simp
  rw [h1, h2, add_zero]

/-- Symmetry `D_Q(z, z') = D_Q(z', z)` of `pairDiffCount`. -/
theorem pairDiffCount_comm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (z z' : Fin n → ZMod 2) : pairDiffCount Q z z' = pairDiffCount Q z' z := by
  rw [pairDiffCount_def, pairDiffCount_def]; congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ i j => exact abs_sub_comm _ _

/-- Nonnegativity of `pairDiffCount`. -/
theorem pairDiffCount_nonneg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (z z' : Fin n → ZMod 2) : 0 ≤ pairDiffCount Q z z' := by
  rw [pairDiffCount_def]
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.sum_nonneg fun e _ ↦ ?_)
  induction e using Sym2.ind with | _ i j => exact abs_nonneg _

/-- The unary sum in `pairDiffCount` equals the Hamming distance `(hammingDist z z' : ℝ)`. -/
theorem sum_abs_bitToReal_sub_eq_hammingDist {n : ℕ} (z z' : Fin n → ZMod 2) :
    (∑ i : Fin n, |bitToReal (z i) - bitToReal (z' i)|) = (hammingDist z z' : ℝ) := by
  simp_rw [abs_bitToReal_sub_eq_ite]
  have hite : ∀ i : Fin n,
      (if z i = z' i then (0 : ℝ) else 1) = if z i ≠ z' i then (1 : ℝ) else 0 :=
    fun i ↦ by by_cases h : z i = z' i <;> simp [h]
  simp_rw [hite]; rw [Finset.sum_boole, hammingDist]

/-- Pair-specific dominance bound `D_Q(z, z') ≤ M_Q`, showing that the pair-specific quantization
bound is never weaker than the uniform bound. -/
theorem pairDiffCount_le_coeffCount {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (z z' : Fin n → ZMod 2) : pairDiffCount Q z z' ≤ (coeffCount Q : ℝ) := by
  rw [pairDiffCount_def, coeffCount_def, Nat.cast_add]; refine add_le_add ?_ ?_
  · refine (Finset.sum_le_sum fun i _ ↦ (?_ : _ ≤ (1 : ℝ))).trans_eq (by simp)
    rcases abs_bitToReal_sub_eq_zero_or_one (z i) (z' i) with h | h <;> rw [h]
    norm_num
  · refine (Finset.sum_le_sum fun e _ ↦ (?_ : _ ≤ (1 : ℝ))).trans_eq (by simp)
    induction e using Sym2.ind with
    | _ i j =>
      simp only [Sym2.lift_mk]
      have h1 := mul_nonneg (bitToReal_nonneg (z i)) (bitToReal_nonneg (z j))
      have h2 := (mul_le_mul (bitToReal_le_one (z i)) (bitToReal_le_one (z j))
        (bitToReal_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have h3 := mul_nonneg (bitToReal_nonneg (z' i)) (bitToReal_nonneg (z' j))
      have h4 := (mul_le_mul (bitToReal_le_one (z' i)) (bitToReal_le_one (z' j))
        (bitToReal_nonneg _) zero_le_one).trans_eq (one_mul 1)
      rw [abs_le]; constructor <;> linarith

/-- Pair-specific quantization gap bound:
`|(W_{r,Δ}^q(z) - W_{r,Δ}^q(z')) - (W_r(z) - W_r(z'))| ≤ (Δ / 2) * D_Q(z, z')`. -/
theorem abs_rescaledQuantizedMetric_gap_sub_quadMetric_gap_le {n : ℕ} {rnd : ℝ → ℤ}
    (hrnd : IsNearestIntRounding rnd) {Δ : ℝ} (hΔ : 0 < Δ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (r : EuclideanSpace ℝ (Fin n))
    (z z' : Fin n → ZMod 2) :
    |(rescaledQuantizedMetric rnd Δ Q r z - rescaledQuantizedMetric rnd Δ Q r z') -
        (quadMetric Q r z - quadMetric Q r z')| ≤
      (Δ / 2) * pairDiffCount Q z z' := by
  rw [show (rescaledQuantizedMetric rnd Δ Q r z - rescaledQuantizedMetric rnd Δ Q r z') -
        (quadMetric Q r z - quadMetric Q r z') =
      -((quadMetric Q r z - rescaledQuantizedMetric rnd Δ Q r z) -
        (quadMetric Q r z' - rescaledQuantizedMetric rnd Δ Q r z')) by ring,
    abs_neg, quadMetric_sub_rescaledQuantizedMetric_eq rnd Δ hQ r z,
    quadMetric_sub_rescaledQuantizedMetric_eq rnd Δ hQ r z',
    add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    pairDiffCount_def, mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← mul_sub, abs_mul, quantizedUnary_def]
    exact mul_le_mul_of_nonneg_right (hrnd.abs_sub_mul_le_half hΔ _) (abs_nonneg _)
  · rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
    induction e using Sym2.ind with
    | _ i j =>
      simp only [Sym2.lift_mk, ← mul_sub, abs_mul, quantizedPairwise_def]
      exact mul_le_mul_of_nonneg_right (hrnd.abs_sub_mul_le_half hΔ _) (abs_nonneg _)

/-- Pair-specific strict-order and sign certificate: if
`(Δ / 2) * D_Q(z, z') < |W_r(z) - W_r(z')|`, then `W_r` and `W_{r,Δ}^q` agree on both
`Real.sign` of the pairwise gap and strict `<` ordering. -/
theorem sign_quadMetric_sub_eq_sign_rescaledQuantizedMetric_sub_of_pairDiffCount {n : ℕ}
    {rnd : ℝ → ℤ} (hrnd : IsNearestIntRounding rnd) {Δ : ℝ} (hΔ : 0 < Δ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (r : EuclideanSpace ℝ (Fin n))
    {z z' : Fin n → ZMod 2}
    (hcert : (Δ / 2) * pairDiffCount Q z z' < |quadMetric Q r z - quadMetric Q r z'|) :
    Real.sign (quadMetric Q r z - quadMetric Q r z') =
        Real.sign (rescaledQuantizedMetric rnd Δ Q r z -
          rescaledQuantizedMetric rnd Δ Q r z') ∧
      (quadMetric Q r z < quadMetric Q r z' ↔
        rescaledQuantizedMetric rnd Δ Q r z < rescaledQuantizedMetric rnd Δ Q r z') := by
  have hpert :=
    (abs_rescaledQuantizedMetric_gap_sub_quadMetric_gap_le hrnd hΔ hQ r z z').trans_lt hcert
  exact ⟨sign_eq_of_abs_sub_lt hpert, lt_iff_lt_of_abs_gap_sub_lt hpert⟩

/-- Concrete non-realizability witness: under independent IEEE-754 ties-to-even rounding
`FloatingPoint.roundEven`, there exist a symmetric positive-definite `2 × 2` precision matrix
`Q`, received observation `r`, and step size `Δ > 0` whose rescaled quantized coefficients
`(Δ α̃_0, Δ α̃_1, Δ β̃_{01})` cannot be realized as
`(unaryCoeff Q' r' 0, unaryCoeff Q' r' 1, pairwiseCoeff Q' r' 0 1)` for any symmetric
positive-definite `Q'` and observation `r'`. -/
theorem exists_quantized_coeffs_not_realizable_posDef :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (r : EuclideanSpace ℝ (Fin 2)) (Δ : ℝ),
      Q.PosDef ∧ 0 < Δ ∧
      ¬ ∃ (Q' : Matrix (Fin 2) (Fin 2) ℝ) (r' : EuclideanSpace ℝ (Fin 2)),
        Q'.PosDef ∧
        (∀ i : Fin 2, unaryCoeff Q' r' i =
          Δ * (quantizedUnary FloatingPoint.roundEven Δ Q r i : ℝ)) ∧
        pairwiseCoeff Q' r' 0 1 =
          Δ * (quantizedPairwise FloatingPoint.roundEven Δ Q r 0 1 : ℝ) := by
  let Q := benchmarkPrecision
  let r : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else (4 : ℝ))
  refine ⟨Q, r, 10, benchmarkPrecision_posDef, by norm_num, ?_⟩
  rintro ⟨Q', r', hQ', hunary, hpair⟩
  have hs0 : hardDecisionRef r 0 = 1 := by rw [hardDecisionRef_apply]; simp [r]
  have hs1 : hardDecisionRef r 1 = 1 := by rw [hardDecisionRef_apply]; simp [r]
  have hbeta : pairwiseCoeff Q r 0 1 = -4 := by rw [pairwiseCoeff_def, hs0, hs1]; simp [Q]
  have halpha0 : unaryCoeff Q r 0 = -6 := by
    rw [unaryCoeff_def, hs0]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, residualRef_apply, hs0, hs1]
    simp [Q, r]; norm_num
  have hq_beta : quantizedPairwise FloatingPoint.roundEven 10 Q r 0 1 = 0 := by
    rw [quantizedPairwise_def, hbeta]
    exact FloatingPoint.roundEven_eq_of_abs_sub_lt_half (by norm_num)
  have hq_alpha0 : quantizedUnary FloatingPoint.roundEven 10 Q r 0 = -1 := by
    rw [quantizedUnary_def, halpha0]
    exact FloatingPoint.roundEven_eq_of_abs_sub_lt_half (by norm_num)
  rw [hq_beta, Int.cast_zero, mul_zero, pairwiseCoeff_def] at hpair
  have hQ'01 : Q' 0 1 = 0 := (mul_eq_zero.mp hpair).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) (hardDecisionRef_ne_zero r' 0))
      (hardDecisionRef_ne_zero r' 1))
  have hQ'00_pos : 0 < Q' 0 0 := hQ'.diag_pos (i := 0)
  have hu0_nonneg : 0 ≤ unaryCoeff Q' r' 0 := by
    rw [unaryCoeff_def]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, residualRef_apply, hQ'01, zero_mul,
      add_zero]
    have hid : 2 * hardDecisionRef r' 0 * (Q' 0 0 * (r' 0 - hardDecisionRef r' 0)) + 2 * Q' 0 0 =
        2 * Q' 0 0 * |r' 0| := by
      calc 2 * hardDecisionRef r' 0 * (Q' 0 0 * (r' 0 - hardDecisionRef r' 0)) + 2 * Q' 0 0
          = 2 * Q' 0 0 * (hardDecisionRef r' 0 * r' 0 - hardDecisionRef r' 0 ^ 2 + 1) := by ring
        _ = 2 * Q' 0 0 * |r' 0| := by rw [hardDecisionRef_mul_self, hardDecisionRef_sq]; ring
    rw [hid]; positivity
  have hu0_eq := hunary 0; rw [hq_alpha0] at hu0_eq; norm_num at hu0_eq; linarith

/-- First-order Gauss–Markov coefficient count in the correlated case `ρ ≠ 0`: for `1 ≤ n`,
`0 < σSq`, `|ρ| < 1`, and `ρ ≠ 0`, `M_Q = 2 n - 1`. -/
theorem coeffCount_gmPrec_of_ne_zero {n : ℕ} (hn : 1 ≤ n) {σSq ρ : ℝ}
    (hσ : 0 < σSq) (hρ : |ρ| < 1) (hρ0 : ρ ≠ 0) :
    coeffCount (gmPrec n σSq ρ) = 2 * n - 1 := by
  rw [coeffCount_def, edgeFinset_precisionGraph_gmPrec_card hσ hρ hρ0]; omega

/-- First-order Gauss–Markov quantization error bound in the correlated case (`ρ ≠ 0`, `2 ≤ n`):
`|W_r(z) - W_{r,Δ}^q(z)| ≤ (Δ / 2) * (2 n - 1)`. -/
theorem abs_quadMetric_gmPrec_sub_rescaledQuantizedMetric_le {n : ℕ} (hn : 2 ≤ n)
    {rnd : ℝ → ℤ} (hrnd : IsNearestIntRounding rnd) {Δ : ℝ} (hΔ : 0 < Δ)
    {σSq ρ : ℝ} (hσ : 0 < σSq) (hρ : |ρ| < 1) (hρ0 : ρ ≠ 0)
    (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    |quadMetric (gmPrec n σSq ρ) r z -
        rescaledQuantizedMetric rnd Δ (gmPrec n σSq ρ) r z| ≤
      (Δ / 2) * (2 * (n : ℝ) - 1) := by
  have hbound := abs_quadMetric_sub_rescaledQuantizedMetric_le hrnd hΔ
    (gmPrec_isSymm n σSq ρ) r z
  rw [coeffCount_gmPrec_of_ne_zero (by omega) hσ hρ hρ0] at hbound
  have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rwa [hcast] at hbound

/-- First-order Gauss–Markov coefficient count in the memoryless case `ρ = 0`: `M_Q = n`. -/
theorem coeffCount_gmPrec_zero (n : ℕ) (σSq : ℝ) :
    coeffCount (gmPrec n σSq 0) = n := by
  rw [coeffCount_def, edgeFinset_precisionGraph_gmPrec_zero, Finset.card_empty, add_zero]

/-- First-order Gauss–Markov quantization error bound in the memoryless case `ρ = 0`:
`|W_r(z) - W_{r,Δ}^q(z)| ≤ Δ n / 2`. -/
theorem abs_quadMetric_gmPrec_zero_sub_rescaledQuantizedMetric_le {n : ℕ}
    {rnd : ℝ → ℤ} (hrnd : IsNearestIntRounding rnd) {Δ : ℝ} (hΔ : 0 < Δ)
    (σSq : ℝ) (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    |quadMetric (gmPrec n σSq 0) r z -
        rescaledQuantizedMetric rnd Δ (gmPrec n σSq 0) r z| ≤
      Δ * (n : ℝ) / 2 := by
  have hbound := abs_quadMetric_sub_rescaledQuantizedMetric_le hrnd hΔ
    (gmPrec_isSymm n σSq 0) r z
  rw [coeffCount_gmPrec_zero] at hbound; linarith

end CoefficientQuantization

section PrecisionMatrixMismatch

private theorem dotProduct_mulVec_eq_inner_toEuclideanLin {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    dotProduct u.ofLp (M *ᵥ v.ofLp) = inner ℝ u (M.toEuclideanLin v) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change u.ofLp i * (M *ᵥ v.ofLp) i = (M *ᵥ v.ofLp) i * u.ofLp i; ring

private theorem abs_dotProduct_mulVec_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    |dotProduct u.ofLp (M *ᵥ v.ofLp)| ≤ ‖M‖ * ‖u‖ * ‖v‖ := by
  rw [dotProduct_mulVec_eq_inner_toEuclideanLin]
  exact (abs_real_inner_le_norm u (M.toEuclideanLin v)).trans
    ((mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le M v)
      (norm_nonneg u)).trans_eq (by ring))

/-- Euclidean norm bound `‖r - x_z‖ ≤ ‖r‖ + √n` for any BPSK residual vector. -/
theorem norm_sub_bpskNoiseEffect_le {n : ℕ} (r : EuclideanSpace ℝ (Fin n))
    (z : Fin n → ZMod 2) : ‖r - bpskNoiseEffect r z‖ ≤ ‖r‖ + Real.sqrt n :=
  (norm_sub_le r _).trans_eq (by rw [norm_bpskNoiseEffect])

/-- Residual-dependent candidate-energy perturbation bound: if `‖Q - Qhat‖ ≤ ε`, then
`|E_r(z) - Ê_r(z)| ≤ (ε / 2) * ‖r - x_z‖²`. -/
theorem abs_candidateEnergy_sub_le_residual {n : ℕ}
    {Q Qhat : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ} (hQ : ‖Q - Qhat‖ ≤ ε)
    (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    |candidateEnergy Q r z - candidateEnergy Qhat r z| ≤
      (ε / 2) * ‖r - bpskNoiseEffect r z‖ ^ 2 := by
  let v : EuclideanSpace ℝ (Fin n) := r - bpskNoiseEffect r z
  have hdiff : candidateEnergy Q r z - candidateEnergy Qhat r z =
      (1 / 2 : ℝ) * dotProduct v.ofLp ((Q - Qhat) *ᵥ v.ofLp) := by
    rw [candidateEnergy_def, candidateEnergy_def]
    dsimp only [v]
    rw [WithLp.ofLp_sub, Matrix.sub_mulVec, dotProduct_sub]; ring
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2 : ℝ) * |dotProduct v.ofLp ((Q - Qhat) *ᵥ v.ofLp)|
      ≤ (1 / 2 : ℝ) * (‖Q - Qhat‖ * ‖v‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (abs_dotProduct_mulVec_le (Q - Qhat) v v) (by positivity)
    _ = (‖Q - Qhat‖ / 2) * ‖v‖ ^ 2 := by ring
    _ ≤ (ε / 2) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖v‖)

/-- Uniform candidate-energy mismatch bound: if `‖Q - Qhat‖ ≤ ε`, then
`|E_r(z) - Ê_r(z)| ≤ (ε / 2) * (‖r‖ + √n)²` for every `z`. -/
theorem abs_candidateEnergy_sub_le {n : ℕ}
    {Q Qhat : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ} (hQ : ‖Q - Qhat‖ ≤ ε)
    (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    |candidateEnergy Q r z - candidateEnergy Qhat r z| ≤
      (ε / 2) * (‖r‖ + Real.sqrt n) ^ 2 := by
  have hε : 0 ≤ ε := (norm_nonneg (Q - Qhat)).trans hQ
  exact (abs_candidateEnergy_sub_le_residual hQ r z).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_bpskNoiseEffect_le r z) 2) (by positivity))

/-- Uniform pairwise energy-gap perturbation bound: if `‖Q - Qhat‖ ≤ ε`, then
`|(Ê_r(z) - Ê_r(z')) - (E_r(z) - E_r(z'))| ≤ ε * (‖r‖ + √n)²`. -/
theorem abs_candidateEnergy_gap_sub_le_uniform {n : ℕ}
    {Q Qhat : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ} (hQ : ‖Q - Qhat‖ ≤ ε)
    (r : EuclideanSpace ℝ (Fin n)) (z z' : Fin n → ZMod 2) :
    |(candidateEnergy Qhat r z - candidateEnergy Qhat r z') -
        (candidateEnergy Q r z - candidateEnergy Q r z')| ≤
      ε * (‖r‖ + Real.sqrt n) ^ 2 := by
  have hz := abs_sub_comm (candidateEnergy Q r z) (candidateEnergy Qhat r z) ▸
    abs_candidateEnergy_sub_le hQ r z
  have hz' := abs_candidateEnergy_sub_le hQ r z'
  rw [show (candidateEnergy Qhat r z - candidateEnergy Qhat r z') -
      (candidateEnergy Q r z - candidateEnergy Q r z') =
    (candidateEnergy Qhat r z - candidateEnergy Q r z) +
      (candidateEnergy Q r z' - candidateEnergy Qhat r z') by ring]
  exact (abs_add_le _ _).trans ((add_le_add hz hz').trans_eq (by ring))

/-- Uniform sufficient condition for sign and strict-order preservation under precision-matrix
mismatch: if `‖Q - Qhat‖ ≤ ε` and `ε * (‖r‖ + √n)² < |E_r(z) - E_r(z')|`, then `E_r` and `Ê_r`
agree on both `Real.sign` of the energy gap and strict `<` ordering. -/
theorem sign_candidateEnergy_sub_eq_of_mismatch {n : ℕ}
    {Q Qhat : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ} (hQ : ‖Q - Qhat‖ ≤ ε)
    (r : EuclideanSpace ℝ (Fin n)) {z z' : Fin n → ZMod 2}
    (hgap : ε * (‖r‖ + Real.sqrt n) ^ 2 < |candidateEnergy Q r z - candidateEnergy Q r z'|) :
    Real.sign (candidateEnergy Q r z - candidateEnergy Q r z') =
        Real.sign (candidateEnergy Qhat r z - candidateEnergy Qhat r z') ∧
      (candidateEnergy Q r z < candidateEnergy Q r z' ↔
        candidateEnergy Qhat r z < candidateEnergy Qhat r z') := by
  have hpert := (abs_candidateEnergy_gap_sub_le_uniform hQ r z z').trans_lt hgap
  exact ⟨sign_eq_of_abs_sub_lt hpert, lt_iff_lt_of_abs_gap_sub_lt hpert⟩

/-- Exact bilinear factorization of the pairwise energy-gap perturbation
`(Ê_r(z) - Ê_r(z')) - (E_r(z) - E_r(z'))` as
`(1 / 2) * (x_z - x_{z'})ᵀ (Q̂ - Q) (x_z + x_{z'} - 2 r)` when `Q` and `Qhat` are symmetric. -/
theorem candidateEnergy_gap_sub_eq {n : ℕ} {Q Qhat : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (hQhat : Qhat.IsSymm) (r : EuclideanSpace ℝ (Fin n))
    (z z' : Fin n → ZMod 2) :
    (candidateEnergy Qhat r z - candidateEnergy Qhat r z') -
        (candidateEnergy Q r z - candidateEnergy Q r z') =
      (1 / 2 : ℝ) * dotProduct ((bpskNoiseEffect r z - bpskNoiseEffect r z').ofLp)
        ((Qhat - Q) *ᵥ (bpskNoiseEffect r z + bpskNoiseEffect r z' - (2 : ℝ) • r).ofLp) := by
  let ΔQ : Matrix (Fin n) (Fin n) ℝ := Qhat - Q
  have hΔ : ΔQ.IsSymm := hQhat.sub hQ
  let a : Fin n → ℝ := r.ofLp - (bpskNoiseEffect r z).ofLp
  let b : Fin n → ℝ := r.ofLp - (bpskNoiseEffect r z').ofLp
  have hquad : (candidateEnergy Qhat r z - candidateEnergy Qhat r z') -
      (candidateEnergy Q r z - candidateEnergy Q r z') =
      (1 / 2 : ℝ) * (dotProduct a (ΔQ *ᵥ a) - dotProduct b (ΔQ *ᵥ b)) := by
    rw [candidateEnergy_def, candidateEnergy_def, candidateEnergy_def, candidateEnergy_def]
    dsimp only [ΔQ, a, b]
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_sub, dotProduct_sub]; ring
  have hsymm : dotProduct b (ΔQ *ᵥ a) = dotProduct a (ΔQ *ᵥ b) := by
    conv_lhs => rw [Matrix.dotProduct_mulVec, ← hΔ.eq, Matrix.vecMul_transpose, dotProduct_comm]
  have hdiff_sq : dotProduct a (ΔQ *ᵥ a) - dotProduct b (ΔQ *ᵥ b) =
      dotProduct (a - b) (ΔQ *ᵥ (a + b)) := by
    rw [Matrix.mulVec_add, dotProduct_add, sub_dotProduct a b, sub_dotProduct a b, hsymm]; ring
  have hab1 : (bpskNoiseEffect r z - bpskNoiseEffect r z').ofLp = -(a - b) := by
    ext i; change bpskNoiseEffect r z i - bpskNoiseEffect r z' i =
      -((r i - bpskNoiseEffect r z i) - (r i - bpskNoiseEffect r z' i)); ring
  have hab2 : (bpskNoiseEffect r z + bpskNoiseEffect r z' - (2 : ℝ) • r).ofLp = -(a + b) := by
    ext i; change bpskNoiseEffect r z i + bpskNoiseEffect r z' i - 2 * r i =
      -((r i - bpskNoiseEffect r z i) + (r i - bpskNoiseEffect r z' i)); ring
  rw [hquad, hdiff_sq, hab1, hab2, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

/-- Pair-specific energy-gap perturbation bound: for symmetric `Q` and `Qhat`,
`|(Ê_r(z) - Ê_r(z')) - (E_r(z) - E_r(z'))|` is bounded by
`(‖Qhat - Q‖ / 2) * ‖x_z - x_{z'}‖ * ‖x_z + x_{z'} - 2 r‖`. -/
theorem abs_candidateEnergy_gap_sub_le {n : ℕ} {Q Qhat : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (hQhat : Qhat.IsSymm) (r : EuclideanSpace ℝ (Fin n))
    (z z' : Fin n → ZMod 2) :
    |(candidateEnergy Qhat r z - candidateEnergy Qhat r z') -
        (candidateEnergy Q r z - candidateEnergy Q r z')| ≤
      (‖Qhat - Q‖ / 2) * ‖bpskNoiseEffect r z - bpskNoiseEffect r z'‖ *
        ‖bpskNoiseEffect r z + bpskNoiseEffect r z' - (2 : ℝ) • r‖ := by
  rw [candidateEnergy_gap_sub_eq hQ hQhat r z z', abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact (mul_le_mul_of_nonneg_left (abs_dotProduct_mulVec_le (Qhat - Q) _ _)
    (by positivity)).trans_eq (by ring)

/-- Pair-specific strict-order and sign certificate under precision-matrix mismatch: if
`(‖Qhat - Q‖ / 2) * ‖x_z - x_{z'}‖ * ‖x_z + x_{z'} - 2 r‖ < |E_r(z) - E_r(z')|`, then `E_r` and
`Ê_r` agree on both `Real.sign` of the energy gap and strict `<` ordering. -/
theorem sign_candidateEnergy_sub_eq_of_pair_mismatch {n : ℕ}
    {Q Qhat : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (hQhat : Qhat.IsSymm)
    (r : EuclideanSpace ℝ (Fin n)) {z z' : Fin n → ZMod 2}
    (hcert : (‖Qhat - Q‖ / 2) * ‖bpskNoiseEffect r z - bpskNoiseEffect r z'‖ *
        ‖bpskNoiseEffect r z + bpskNoiseEffect r z' - (2 : ℝ) • r‖ <
      |candidateEnergy Q r z - candidateEnergy Q r z'|) :
    Real.sign (candidateEnergy Q r z - candidateEnergy Q r z') =
        Real.sign (candidateEnergy Qhat r z - candidateEnergy Qhat r z') ∧
      (candidateEnergy Q r z < candidateEnergy Q r z' ↔
        candidateEnergy Qhat r z < candidateEnergy Qhat r z') := by
  have hpert := (abs_candidateEnergy_gap_sub_le hQ hQhat r z z').trans_lt hcert
  exact ⟨sign_eq_of_abs_sub_lt hpert, lt_iff_lt_of_abs_gap_sub_lt hpert⟩

/-- Squared Euclidean distance identity `‖x_z - x_{z'}‖² = 4 * d_H(z, z')` between BPSK
noise-effect vectors. -/
theorem norm_sq_bpskNoiseEffect_sub_eq_four_mul_hammingDist {n : ℕ}
    (r : EuclideanSpace ℝ (Fin n)) (z z' : Fin n → ZMod 2) :
    ‖bpskNoiseEffect r z - bpskNoiseEffect r z'‖ ^ 2 = 4 * (hammingDist z z' : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq, ← sum_abs_bitToReal_sub_eq_hammingDist z z', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  change (bpskNoiseEffect r z i - bpskNoiseEffect r z' i) ^ 2 =
    4 * |bitToReal (z i) - bitToReal (z' i)|
  rw [bpskNoiseEffect_apply_eq_hadamard, bpskNoiseEffect_apply_eq_hadamard,
    show (hardDecisionRef r i * (1 - 2 * bitToReal (z i)) -
        hardDecisionRef r i * (1 - 2 * bitToReal (z' i))) ^ 2 =
      4 * hardDecisionRef r i ^ 2 * |bitToReal (z i) - bitToReal (z' i)| ^ 2 by rw [sq_abs]; ring,
    hardDecisionRef_sq, mul_one]
  rcases abs_bitToReal_sub_eq_zero_or_one (z i) (z' i) with h | h <;> rw [h] <;> norm_num

/-- Exact BPSK-to-Hamming Euclidean distance identity: `‖x_z - x_{z'}‖ = 2 * √(d_H(z, z'))`. -/
theorem norm_bpskNoiseEffect_sub_eq_two_mul_sqrt_hammingDist {n : ℕ}
    (r : EuclideanSpace ℝ (Fin n)) (z z' : Fin n → ZMod 2) :
    ‖bpskNoiseEffect r z - bpskNoiseEffect r z'‖ = 2 * Real.sqrt (hammingDist z z') := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_bpskNoiseEffect_sub_eq_four_mul_hammingDist,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- Hamming-distance form of the pair-specific precision-mismatch bound:
`|(Ê_r(z) - Ê_r(z')) - (E_r(z) - E_r(z'))|` is at most
`‖Qhat - Q‖ * √(d_H(z, z')) * ‖x_z + x_{z'} - 2 r‖`. -/
theorem abs_candidateEnergy_gap_sub_le_hammingDist {n : ℕ}
    {Q Qhat : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (hQhat : Qhat.IsSymm)
    (r : EuclideanSpace ℝ (Fin n)) (z z' : Fin n → ZMod 2) :
    |(candidateEnergy Qhat r z - candidateEnergy Qhat r z') -
        (candidateEnergy Q r z - candidateEnergy Q r z')| ≤
      ‖Qhat - Q‖ * Real.sqrt (hammingDist z z') *
        ‖bpskNoiseEffect r z + bpskNoiseEffect r z' - (2 : ℝ) • r‖ := by
  refine (abs_candidateEnergy_gap_sub_le hQ hQhat r z z').trans_eq ?_
  rw [norm_bpskNoiseEffect_sub_eq_two_mul_sqrt_hammingDist]; ring

/-- Dominance of the uniform energy-gap perturbation bound over the pair-specific bound via
`2 u v ≤ u² + v²` and the Euclidean parallelogram identity. -/
theorem pair_specific_mismatch_bound_le_uniform {n : ℕ}
    (Q Qhat : Matrix (Fin n) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin n))
    (z z' : Fin n → ZMod 2) :
    (‖Qhat - Q‖ / 2) * ‖bpskNoiseEffect r z - bpskNoiseEffect r z'‖ *
        ‖bpskNoiseEffect r z + bpskNoiseEffect r z' - (2 : ℝ) • r‖ ≤
      ‖Qhat - Q‖ * (‖r‖ + Real.sqrt n) ^ 2 := by
  let a : EuclideanSpace ℝ (Fin n) := r - bpskNoiseEffect r z
  let b : EuclideanSpace ℝ (Fin n) := r - bpskNoiseEffect r z'
  have hab_sub : bpskNoiseEffect r z - bpskNoiseEffect r z' = -(a - b) := by dsimp [a, b]; abel
  have hab_add : bpskNoiseEffect r z + bpskNoiseEffect r z' - (2 : ℝ) • r = -(a + b) := by
    ext i; dsimp only [a, b]
    change bpskNoiseEffect r z i + bpskNoiseEffect r z' i - 2 * r i =
      -((r i - bpskNoiseEffect r z i) + (r i - bpskNoiseEffect r z' i)); ring
  rw [hab_sub, norm_neg, hab_add, norm_neg]
  have hamgm : 2 * (‖a - b‖ * ‖a + b‖) ≤ ‖a - b‖ ^ 2 + ‖a + b‖ ^ 2 := by
    nlinarith [sq_nonneg (‖a - b‖ - ‖a + b‖)]
  have hpara := parallelogram_law_with_norm ℝ a b
  have ha_le := pow_le_pow_left₀ (norm_nonneg a) (norm_sub_bpskNoiseEffect_le r z) 2
  have hb_le := pow_le_pow_left₀ (norm_nonneg b) (norm_sub_bpskNoiseEffect_le r z') 2
  have hprod : ‖a - b‖ * ‖a + b‖ ≤ 2 * (‖r‖ + Real.sqrt n) ^ 2 := by linarith
  exact (show (‖Qhat - Q‖ / 2) * ‖a - b‖ * ‖a + b‖ = (‖Qhat - Q‖ / 2) * (‖a - b‖ * ‖a + b‖) by
    ring).trans_le ((mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (by ring))

/-- Under `‖Q - Qhat‖ ≤ ε`, the pair-specific mismatch bound does not exceed `ε * (‖r‖ + √n)²`. -/
theorem pair_specific_mismatch_bound_le_eps {n : ℕ}
    {Q Qhat : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ} (hQ : ‖Q - Qhat‖ ≤ ε)
    (r : EuclideanSpace ℝ (Fin n)) (z z' : Fin n → ZMod 2) :
    (‖Qhat - Q‖ / 2) * ‖bpskNoiseEffect r z - bpskNoiseEffect r z'‖ *
        ‖bpskNoiseEffect r z + bpskNoiseEffect r z' - (2 : ℝ) • r‖ ≤
      ε * (‖r‖ + Real.sqrt n) ^ 2 := by
  have hnorm : ‖Qhat - Q‖ ≤ ε := by rwa [← neg_sub Q Qhat, norm_neg]
  exact (pair_specific_mismatch_bound_le_uniform Q Qhat r z z').trans
    (mul_le_mul_of_nonneg_right hnorm (sq_nonneg _))

end PrecisionMatrixMismatch

section OrderingRobustnessStatistics

/-- Top-`K` candidate set `S_K(V) = {z_V^{(1)}, ..., z_V^{(K)}}` of an enumeration
`seq : Fin L → α`. -/
def topKSet {α : Type*} [DecidableEq α] {L : ℕ} (seq : Fin L → α) (K : ℕ) : Finset α :=
  (Finset.univ.filter (fun q : Fin L ↦ (q : ℕ) < K)).image seq

/-- Definitional unfolding lemma for `topKSet`. -/
theorem topKSet_def {α : Type*} [DecidableEq α] {L : ℕ} (seq : Fin L → α) (K : ℕ) :
    topKSet seq K = (Finset.univ.filter (fun q : Fin L ↦ (q : ℕ) < K)).image seq := by rfl

@[simp]
theorem mem_topKSet {α : Type*} [DecidableEq α] {L : ℕ} (seq : Fin L → α) (K : ℕ) (x : α) :
    x ∈ topKSet seq K ↔ ∃ q : Fin L, (q : ℕ) < K ∧ seq q = x := by simp [topKSet_def]

/-- Upper bound `(topKSet seq K).card ≤ K` for any enumeration `seq` and any `K : ℕ`. -/
theorem card_topKSet_le {α : Type*} [DecidableEq α] {L : ℕ} (seq : Fin L → α) (K : ℕ) :
    (topKSet seq K).card ≤ K := by
  rw [topKSet_def]
  refine Finset.card_image_le.trans ((Finset.card_le_card_of_injOn (fun q : Fin L ↦ (q : ℕ))
    (fun q hq ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq (Finset.card_range K))
  rw [Finset.mem_coe] at hq ⊢
  exact Finset.mem_range.mpr (Finset.mem_filter.mp hq).2

/-- Exact cardinality `(topKSet seq K).card = K` when `seq` is injective and `K ≤ L`. -/
theorem card_topKSet {α : Type*} [DecidableEq α] {L : ℕ} {seq : Fin L → α}
    (hseq : Function.Injective seq) {K : ℕ} (hKL : K ≤ L) :
    (topKSet seq K).card = K := by
  rw [topKSet_def, Finset.card_image_of_injective _ hseq]
  have heq : Finset.univ.filter (fun q : Fin L ↦ (q : ℕ) < K) =
      Finset.univ.image (Fin.castLE hKL) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hq ↦ ⟨⟨(q : ℕ), hq⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
  rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective hKL), Finset.card_univ,
    Fintype.card_fin]

/-- Union `U_K(W, Ŵ) = S_K(W) ∪ S_K(Ŵ)` of the top-`K` candidate sets of two enumerations. -/
def topKUnion {α : Type*} [DecidableEq α] {L : ℕ} (seq₁ seq₂ : Fin L → α) (K : ℕ) : Finset α :=
  topKSet seq₁ K ∪ topKSet seq₂ K

/-- Definitional unfolding lemma for `topKUnion`. -/
theorem topKUnion_def {α : Type*} [DecidableEq α] {L : ℕ} (seq₁ seq₂ : Fin L → α) (K : ℕ) :
    topKUnion seq₁ seq₂ K = topKSet seq₁ K ∪ topKSet seq₂ K := by rfl

@[simp] theorem mem_topKUnion {α : Type*} [DecidableEq α] {L : ℕ}
    (seq₁ seq₂ : Fin L → α) (K : ℕ) (x : α) :
    x ∈ topKUnion seq₁ seq₂ K ↔ x ∈ topKSet seq₁ K ∨ x ∈ topKSet seq₂ K := Finset.mem_union

private def untiedSym2 {α : Type*} (W₁ W₂ : α → ℝ) : Sym2 α → Prop :=
  Sym2.lift ⟨fun x y ↦ W₁ x ≠ W₁ y ∧ W₂ x ≠ W₂ y,
    fun x y ↦ by dsimp only; rw [ne_comm (a := W₁ x), ne_comm (a := W₂ x)]⟩

private def tiedSym2 {α : Type*} (W₁ W₂ : α → ℝ) : Sym2 α → Prop :=
  Sym2.lift ⟨fun x y ↦ W₁ x = W₁ y ∨ W₂ x = W₂ y,
    fun x y ↦ by dsimp only; rw [eq_comm (a := W₁ x), eq_comm (a := W₂ x)]⟩

/-- Unordered distinct pairs `{x, y} ⊆ U` (`x ≠ y`) that are untied under both `W₁` and `W₂`. -/
noncomputable def comparablePairs {α : Type*} (W₁ W₂ : α → ℝ) (U : Finset α) :
    Finset (Sym2 α) :=
  @Finset.filter (Sym2 α) (fun e ↦ ¬ e.IsDiag ∧ untiedSym2 W₁ W₂ e)
    (fun _ ↦ Classical.propDecidable _) U.sym2

/-- Definitional unfolding lemma for `comparablePairs`. -/
theorem comparablePairs_def {α : Type*} (W₁ W₂ : α → ℝ) (U : Finset α) :
    comparablePairs W₁ W₂ U =
      @Finset.filter (Sym2 α)
        (fun e ↦ ¬ e.IsDiag ∧
          Sym2.lift ⟨fun x y ↦ W₁ x ≠ W₁ y ∧ W₂ x ≠ W₂ y,
            fun x y ↦ by dsimp only; rw [ne_comm (a := W₁ x), ne_comm (a := W₂ x)]⟩ e)
        (fun _ ↦ Classical.propDecidable _) U.sym2 := by rfl

@[simp] theorem mem_comparablePairs_mk {α : Type*} (W₁ W₂ : α → ℝ) (U : Finset α) (x y : α) :
    s(x, y) ∈ comparablePairs W₁ W₂ U ↔
      x ∈ U ∧ y ∈ U ∧ x ≠ y ∧ W₁ x ≠ W₁ y ∧ W₂ x ≠ W₂ y := by
  classical
  change s(x, y) ∈ @Finset.filter (Sym2 α) (fun e ↦ ¬ e.IsDiag ∧ untiedSym2 W₁ W₂ e)
    (fun _ ↦ Classical.propDecidable _) U.sym2 ↔ _
  rw [@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _), Finset.mem_sym2_iff,
    Sym2.mk_isDiag_iff]
  change (∀ a ∈ s(x, y), a ∈ U) ∧ x ≠ y ∧ (W₁ x ≠ W₁ y ∧ W₂ x ≠ W₂ y) ↔ _
  refine ⟨fun ⟨hm, hne, h1, h2⟩ ↦ ⟨hm x (Sym2.mem_mk_left x y), hm y (Sym2.mem_mk_right x y),
    hne, h1, h2⟩, fun ⟨hx, hy, hne, h1, h2⟩ ↦ ⟨fun a ha ↦ ?_, hne, h1, h2⟩⟩
  rcases Sym2.mem_iff.mp ha with rfl | rfl <;> assumption

/-- Unordered distinct pairs `{x, y} ⊆ U` (`x ≠ y`) tied under `W₁` or `W₂`. -/
noncomputable def tiedPairs {α : Type*} (W₁ W₂ : α → ℝ) (U : Finset α) : Finset (Sym2 α) :=
  @Finset.filter (Sym2 α) (fun e ↦ ¬ e.IsDiag ∧ tiedSym2 W₁ W₂ e)
    (fun _ ↦ Classical.propDecidable _) U.sym2

/-- Definitional unfolding lemma for `tiedPairs`. -/
theorem tiedPairs_def {α : Type*} (W₁ W₂ : α → ℝ) (U : Finset α) :
    tiedPairs W₁ W₂ U =
      @Finset.filter (Sym2 α)
        (fun e ↦ ¬ e.IsDiag ∧
          Sym2.lift ⟨fun x y ↦ W₁ x = W₁ y ∨ W₂ x = W₂ y,
            fun x y ↦ by dsimp only; rw [eq_comm (a := W₁ x), eq_comm (a := W₂ x)]⟩ e)
        (fun _ ↦ Classical.propDecidable _) U.sym2 := by rfl

@[simp] theorem mem_tiedPairs_mk {α : Type*} (W₁ W₂ : α → ℝ) (U : Finset α) (x y : α) :
    s(x, y) ∈ tiedPairs W₁ W₂ U ↔
      x ∈ U ∧ y ∈ U ∧ x ≠ y ∧ (W₁ x = W₁ y ∨ W₂ x = W₂ y) := by
  classical
  change s(x, y) ∈ @Finset.filter (Sym2 α) (fun e ↦ ¬ e.IsDiag ∧ tiedSym2 W₁ W₂ e)
    (fun _ ↦ Classical.propDecidable _) U.sym2 ↔ _
  rw [@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _), Finset.mem_sym2_iff,
    Sym2.mk_isDiag_iff]
  change (∀ a ∈ s(x, y), a ∈ U) ∧ x ≠ y ∧ (W₁ x = W₁ y ∨ W₂ x = W₂ y) ↔ _
  refine ⟨fun ⟨hm, hne, ht⟩ ↦ ⟨hm x (Sym2.mem_mk_left x y), hm y (Sym2.mem_mk_right x y),
    hne, ht⟩, fun ⟨hx, hy, hne, ht⟩ ↦ ⟨fun a ha ↦ ?_, hne, ht⟩⟩
  rcases Sym2.mem_iff.mp ha with rfl | rfl <;> assumption

private theorem card_offDiag_sym2 {α : Type*} (U : Finset α) :
    (@Finset.filter (Sym2 α) (fun e ↦ ¬ e.IsDiag)
      (fun _ ↦ Classical.propDecidable _) U.sym2).card = U.card.choose 2 := by
  classical
  let D := U.sym2.filter Sym2.IsDiag
  let O := @Finset.filter (Sym2 α) (fun e ↦ ¬ e.IsDiag)
    (fun _ ↦ Classical.propDecidable _) U.sym2
  have hunion : D ∪ O = U.sym2 := by
    ext e; simp only [D, O, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint D O := by
    rw [Finset.disjoint_left]; intro e hD hO
    simp only [D, O, Finset.mem_filter] at hD hO; exact hO.2 hD.2
  have hD_eq : D = U.image Sym2.diag := by
    ext e; simp only [D, Finset.mem_filter, Finset.mem_image, Finset.mem_sym2_iff]
    induction e using Sym2.ind with
    | _ x y =>
      rw [Sym2.mk_isDiag_iff]
      refine ⟨?_, fun ⟨a, ha, heq⟩ ↦ ?_⟩
      · rintro ⟨hm, rfl⟩
        exact ⟨x, hm x (Sym2.mem_mk_left x x), rfl⟩
      · rcases Sym2.eq_iff.mp (heq : s(a, a) = s(x, y)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          refine ⟨fun b hb ↦ ?_, rfl⟩ <;>
          (rcases Sym2.mem_iff.mp hb with rfl | rfl <;> exact ha)
  have hcardD : D.card = U.card := by
    rw [hD_eq, Finset.card_image_of_injective _ Sym2.diag_injective]
  have hsum : D.card + O.card = U.sym2.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [hcardD, Finset.card_sym2, Nat.choose_succ_succ U.card 1, Nat.choose_one_right] at hsum
  exact Nat.add_left_cancel hsum

/-- Tie-exclusion count identity: `binom(|U|, 2) - |P_K(W₁, W₂)|` equals the exact number of
unordered distinct pairs in `U` tied under `W₁` or `W₂`. -/
theorem choose_two_sub_card_comparablePairs_eq_card_tiedPairs {α : Type*}
    (W₁ W₂ : α → ℝ) (U : Finset α) :
    U.card.choose 2 - (comparablePairs W₁ W₂ U).card = (tiedPairs W₁ W₂ U).card := by
  classical
  let O := @Finset.filter (Sym2 α) (fun e ↦ ¬ e.IsDiag)
    (fun _ ↦ Classical.propDecidable _) U.sym2
  have hunion : comparablePairs W₁ W₂ U ∪ tiedPairs W₁ W₂ U = O := by
    ext e; induction e using Sym2.ind with
    | _ x y =>
      simp only [O, Finset.mem_union, mem_comparablePairs_mk, mem_tiedPairs_mk,
        Finset.mem_filter, Finset.mem_sym2_iff, Sym2.mk_isDiag_iff]
      refine ⟨fun h ↦ ?_, fun ⟨hm, hne⟩ ↦ ?_⟩
      · rcases h with ⟨hx, hy, hne, _⟩ | ⟨hx, hy, hne, _⟩ <;>
          refine ⟨fun a ha ↦ ?_, hne⟩ <;>
          (rcases Sym2.mem_iff.mp ha with rfl | rfl <;> assumption)
      · have hx := hm x (Sym2.mem_mk_left x y)
        have hy := hm y (Sym2.mem_mk_right x y)
        by_cases h1 : W₁ x = W₁ y
        · exact Or.inr ⟨hx, hy, hne, Or.inl h1⟩
        · by_cases h2 : W₂ x = W₂ y
          · exact Or.inr ⟨hx, hy, hne, Or.inr h2⟩
          · exact Or.inl ⟨hx, hy, hne, h1, h2⟩
  have hdisj : Disjoint (comparablePairs W₁ W₂ U) (tiedPairs W₁ W₂ U) := by
    rw [Finset.disjoint_left]; intro e hc ht
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_comparablePairs_mk] at hc; rw [mem_tiedPairs_mk] at ht
      exact ht.2.2.2.elim hc.2.2.2.1 hc.2.2.2.2
  have hcard : (comparablePairs W₁ W₂ U).card + (tiedPairs W₁ W₂ U).card = U.card.choose 2 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_offDiag_sym2]
  omega

/-- Symmetry of the product of gap signs `s_W(x, y) * s_{Ŵ}(x, y)` under swapping `x` and `y`. -/
theorem isInvertedPair_symm {α : Type*} (W₁ W₂ : α → ℝ) (x y : α) :
    @decide (Real.sign (W₁ x - W₁ y) * Real.sign (W₂ x - W₂ y) < 0)
        (Classical.propDecidable _) =
      @decide (Real.sign (W₁ y - W₁ x) * Real.sign (W₂ y - W₂ x) < 0)
        (Classical.propDecidable _) := by
  have hs : Real.sign (W₁ y - W₁ x) * Real.sign (W₂ y - W₂ x) =
      Real.sign (W₁ x - W₁ y) * Real.sign (W₂ x - W₂ y) := by
    rw [show W₁ y - W₁ x = -(W₁ x - W₁ y) by ring, show W₂ y - W₂ x = -(W₂ x - W₂ y) by ring,
      Real.sign_neg, Real.sign_neg, neg_mul_neg]
  simp only [hs]

/-- Symmetric pairwise inversion indicator on `Sym2 α`, returning `true` iff
`Real.sign (W₁ x - W₁ y) * Real.sign (W₂ x - W₂ y) < 0`. -/
noncomputable def isInvertedPair {α : Type*} (W₁ W₂ : α → ℝ) : Sym2 α → Bool :=
  Sym2.lift ⟨fun x y ↦
    @decide (Real.sign (W₁ x - W₁ y) * Real.sign (W₂ x - W₂ y) < 0)
      (Classical.propDecidable _), isInvertedPair_symm W₁ W₂⟩

/-- Definitional unfolding lemma for `isInvertedPair`. -/
theorem isInvertedPair_def {α : Type*} (W₁ W₂ : α → ℝ) (e : Sym2 α) :
    isInvertedPair W₁ W₂ e =
      Sym2.lift ⟨fun x y ↦
        @decide (Real.sign (W₁ x - W₁ y) * Real.sign (W₂ x - W₂ y) < 0)
          (Classical.propDecidable _), isInvertedPair_symm W₁ W₂⟩ e := by rfl

@[simp] theorem isInvertedPair_mk {α : Type*} (W₁ W₂ : α → ℝ) (x y : α) :
    isInvertedPair W₁ W₂ s(x, y) = true ↔
      Real.sign (W₁ x - W₁ y) * Real.sign (W₂ x - W₂ y) < 0 := by
  rw [isInvertedPair_def, Sym2.lift_mk]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Union-restricted pairwise inversion rate `I_K(W₁, W₂)`, returning `0` when
`comparablePairs` is empty. -/
noncomputable def unionInversionRate {α : Type*} [DecidableEq α] {L : ℕ}
    (W₁ W₂ : α → ℝ) (seq₁ seq₂ : Fin L → α) (K : ℕ) : ℝ :=
  let P := comparablePairs W₁ W₂ (topKUnion seq₁ seq₂ K)
  ((P.filter (fun e ↦ isInvertedPair W₁ W₂ e = true)).card : ℝ) / (P.card : ℝ)

/-- Definitional unfolding lemma for `unionInversionRate`. -/
theorem unionInversionRate_def {α : Type*} [DecidableEq α] {L : ℕ}
    (W₁ W₂ : α → ℝ) (seq₁ seq₂ : Fin L → α) (K : ℕ) :
    unionInversionRate W₁ W₂ seq₁ seq₂ K =
      let P := comparablePairs W₁ W₂ (topKUnion seq₁ seq₂ K)
      ((P.filter (fun e ↦ isInvertedPair W₁ W₂ e = true)).card : ℝ) / (P.card : ℝ) := by rfl

/-- Indicator-sum quotient representation of `unionInversionRate` over `comparablePairs`. -/
theorem unionInversionRate_eq_sum_div {α : Type*} [DecidableEq α] {L : ℕ}
    (W₁ W₂ : α → ℝ) (seq₁ seq₂ : Fin L → α) (K : ℕ) :
    unionInversionRate W₁ W₂ seq₁ seq₂ K =
      (∑ e ∈ comparablePairs W₁ W₂ (topKUnion seq₁ seq₂ K),
        if isInvertedPair W₁ W₂ e = true then (1 : ℝ) else 0) /
        ((comparablePairs W₁ W₂ (topKUnion seq₁ seq₂ K)).card : ℝ) := by
  rw [unionInversionRate_def, Finset.sum_boole]

/-- Unit-interval bounds `0 ≤ I_K(W₁, W₂) ≤ 1` for `unionInversionRate`. -/
theorem unionInversionRate_mem_Icc {α : Type*} [DecidableEq α] {L : ℕ}
    (W₁ W₂ : α → ℝ) (seq₁ seq₂ : Fin L → α) (K : ℕ) :
    0 ≤ unionInversionRate W₁ W₂ seq₁ seq₂ K ∧
      unionInversionRate W₁ W₂ seq₁ seq₂ K ≤ 1 := by
  rw [unionInversionRate_def]; dsimp only
  set P := comparablePairs W₁ W₂ (topKUnion seq₁ seq₂ K)
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos P.card with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]; norm_num
  · exact (div_le_one (Nat.cast_pos.mpr hpos)).mpr (Nat.cast_le.mpr (Finset.card_filter_le _ _))

/-- Order-equivalent metrics have zero union-restricted inversion rate (`I_K(W₁, W₂) = 0`). -/
theorem unionInversionRate_eq_zero_of_areOrderEquivalent {α : Type*} [DecidableEq α] {L : ℕ}
    {W₁ W₂ : α → ℝ} (hEq : AreOrderEquivalent W₁ W₂)
    (seq₁ seq₂ : Fin L → α) (K : ℕ) :
    unionInversionRate W₁ W₂ seq₁ seq₂ K = 0 := by
  obtain ⟨η, hη, κ, hW⟩ := (areOrderEquivalent_iff W₁ W₂).mp hEq
  rw [unionInversionRate_def]; dsimp only
  have hempty : (comparablePairs W₁ W₂ (topKUnion seq₁ seq₂ K)).filter
      (fun e ↦ isInvertedPair W₁ W₂ e = true) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro e _
    induction e using Sym2.ind with
    | _ x y =>
      rw [isInvertedPair_mk, not_lt,
        show W₂ x - W₂ y = η * (W₁ x - W₁ y) by rw [hW x, hW y]; ring]
      rcases lt_trichotomy (W₁ x - W₁ y) 0 with hlt | hz | hgt
      · rw [Real.sign_of_neg hlt, Real.sign_of_neg (mul_neg_of_pos_of_neg hη hlt)]; norm_num
      · rw [hz, mul_zero, Real.sign_zero, mul_zero]
      · rw [Real.sign_of_pos hgt, Real.sign_of_pos (mul_pos hη hgt)]; norm_num
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Top-`K` overlap statistic `O_K(W₁, W₂) = |S_K(W₁) ∩ S_K(W₂)| / K`. -/
noncomputable def topKOverlap {α : Type*} [DecidableEq α] {L : ℕ}
    (seq₁ seq₂ : Fin L → α) (K : ℕ) : ℝ :=
  ((topKSet seq₁ K ∩ topKSet seq₂ K).card : ℝ) / (K : ℝ)

/-- Definitional unfolding lemma for `topKOverlap`. -/
theorem topKOverlap_def {α : Type*} [DecidableEq α] {L : ℕ}
    (seq₁ seq₂ : Fin L → α) (K : ℕ) :
    topKOverlap seq₁ seq₂ K = ((topKSet seq₁ K ∩ topKSet seq₂ K).card : ℝ) / (K : ℝ) := by rfl

/-- Unit-interval bounds `0 ≤ O_K ≤ 1` for `topKOverlap`. -/
theorem topKOverlap_mem_Icc {α : Type*} [DecidableEq α] {L : ℕ}
    (seq₁ seq₂ : Fin L → α) (K : ℕ) :
    0 ≤ topKOverlap seq₁ seq₂ K ∧ topKOverlap seq₁ seq₂ K ≤ 1 := by
  rw [topKOverlap_def]
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · exact (div_le_one (Nat.cast_pos.mpr hK)).mpr
      (Nat.cast_le.mpr ((Finset.card_le_card Finset.inter_subset_left).trans
        (card_topKSet_le seq₁ K)))

/-- Matched-enumeration identity `O_K(seq, seq) = 1` when `1 ≤ K ≤ L` and `seq` is injective. -/
theorem topKOverlap_self {α : Type*} [DecidableEq α] {L : ℕ} {seq : Fin L → α}
    (hseq : Function.Injective seq) {K : ℕ} (hK : 1 ≤ K) (hKL : K ≤ L) :
    topKOverlap seq seq K = 1 := by
  rw [topKOverlap_def, Finset.inter_self, card_topKSet hseq hKL]
  exact div_self (Nat.cast_ne_zero.mpr (by omega))

end OrderingRobustnessStatistics

section BenchmarkWitness

/-- Non-vacuity benchmark witness on `benchmarkPrecision` (`2 × 2` SPD tridiagonal precision)
verifying jointly: positive definiteness, `coeffCount = 3`, strict quantization order
preservation under `FloatingPoint.roundEven`, BPSK-Hamming distance `2 * √2` on antipodal binary
patterns, and matched `topKOverlap = 1` with `unionInversionRate = 0`. -/
theorem ordering_stability_benchmark_witness :
    let Q := benchmarkPrecision
    let r : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (3 : ℝ) else (3 : ℝ))
    let z₀ : Fin 2 → ZMod 2 := 0
    let z₁ : Fin 2 → ZMod 2 := fun _ ↦ 1
    let seq : Fin 2 → (Fin 2 → ZMod 2) := fun i ↦ if i = 0 then z₀ else z₁
    Q.PosDef ∧
      coeffCount Q = 3 ∧
      (quadMetric Q r z₀ < quadMetric Q r z₁ ↔
        intQuantizedMetric FloatingPoint.roundEven 1 Q r z₀ <
          intQuantizedMetric FloatingPoint.roundEven 1 Q r z₁) ∧
      ‖bpskNoiseEffect r z₀ - bpskNoiseEffect r z₁‖ = 2 * Real.sqrt 2 ∧
      topKOverlap seq seq 1 = 1 ∧
      unionInversionRate (quadMetric Q r) (quadMetric Q r) seq seq 1 = 0 := by
  intro Q r z₀ z₁ seq
  have hadj01 : (precisionGraph Q).Adj 0 1 :=
    (precisionGraph_adj_iff benchmarkPrecision_isSymm).mpr ⟨by decide, by simp⟩
  have hedge : (precisionGraph Q).edgeFinset = {s((0 : Fin 2), 1)} := by
    ext e; rw [SimpleGraph.mem_edgeFinset, Finset.mem_singleton]
    induction e using Sym2.ind with
    | _ i j =>
      change (precisionGraph Q).Adj i j ↔ s(i, j) = s(0, 1)
      fin_cases i <;> fin_cases j
      · exact ⟨fun h ↦ False.elim ((precisionGraph Q).loopless.irrefl 0 h), by decide⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ hadj01⟩
      · exact ⟨fun _ ↦ Sym2.eq_swap, fun _ ↦ hadj01.symm⟩
      · exact ⟨fun h ↦ False.elim ((precisionGraph Q).loopless.irrefl 1 h), by decide⟩
  have hcount : coeffCount Q = 3 := by rw [coeffCount_def, hedge, Finset.card_singleton]
  have hs0 : hardDecisionRef r 0 = 1 := by rw [hardDecisionRef_apply]; simp [r]
  have hs1 : hardDecisionRef r 1 = 1 := by rw [hardDecisionRef_apply]; simp [r]
  have hW1 : quadMetric Q r z₁ = 12 := by
    rw [quadMetric_eq_sum_edgeFinset benchmarkPrecision_isSymm r z₁, hedge, Finset.sum_singleton,
      Sym2.lift_mk, Fin.sum_univ_two]
    simp only [unaryCoeff_def, pairwiseCoeff_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      residualRef_apply, hs0, hs1]
    simp [r, z₁]
    norm_num
  have hgap : (1 : ℝ) * (coeffCount Q : ℝ) < |quadMetric Q r z₀ - quadMetric Q r z₁| := by
    rw [hcount, quadMetric_zero, hW1]; norm_num
  have hseq_inj : Function.Injective seq := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try rfl
    · have := congrFun hij 0; simp [seq, z₀, z₁] at this
    · have := congrFun hij 0; simp [seq, z₀, z₁] at this
  refine ⟨benchmarkPrecision_posDef, hcount,
    quadMetric_lt_iff_intQuantizedMetric_lt isNearestIntRounding_roundEven one_pos
      benchmarkPrecision_isSymm r hgap, ?_,
    topKOverlap_self hseq_inj (le_refl 1) (by omega),
    unionInversionRate_eq_zero_of_areOrderEquivalent (AreOrderEquivalent.refl _) seq seq 1⟩
  rw [norm_bpskNoiseEffect_sub_eq_two_mul_sqrt_hammingDist]
  have hhd : hammingDist z₀ z₁ = 2 := by decide
  rw [hhd, Nat.cast_ofNat]

end BenchmarkWitness

end Papers.arxiv_2607_28363
