module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rondelli, "Z-Sigil: A Public-Key
   Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys",
   arXiv:2609.38668 (v1), https://arxiv.org/abs/2609.38668. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.Moments.Bernstein
import TauCeti.Probability.Moments.Pi
import TauCeti.Probability.Moments.SubGaussian
import TauCeti.Probability.Moments.Variance

/-!
# Centered Binomial Distribution and Tail Bounds for Z-Sigil

This module formalizes the centered binomial distribution `CBD_η`, its combinatorial weights,
exact `η = 2` profile, moments, hyperbolic-cosine moment-generating function, sub-Gaussian variance
proxy, and multi-coordinate Chernoff and Bernstein tail inequalities used in the correctness and
decryption-failure analysis of Z-Sigil.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2609.38668»`.

* `uniformPMF`: uniform probability mass function on a nonempty finite type.
* `cbdEval`: integer difference between the Hamming weights of two `η`-bit vectors.
* `cbdPMF`: centered binomial distribution `CBD_η` on `ℤ`.
* `cbdPMF_support`, `cbdPMF_apply_eq_zero_of_lt`, `cbdPMF_apply_eq_zero_of_gt`, `cbdPMF_neg`,
  `cbdPMF_apply_eq_choose`: support characterization, symmetry, and exact binomial mass formula on
  `[-η, η]`.
* `cbdPMF_two_values`, `cbdTwoSqExpectation`, `cbdTwoSqSecondMoment`, `cbdTwoSq_pgf`: exact
  `η = 2` masses, moments of `Z^2`, and probability-generating function `(6 + 8 u + 2 u ^ 4) / 16`
  for `Z^2`.
* `cbd_expectation_eq_zero`, `cbd_variance_eq`, `cbd_mgf_eq_cosh_pow`, `cosh_le_exp_half_sq`,
  `cbd_mgf_le_exp`, `hasSubgaussianMGF_cbd`: zero mean, variance `η / 2`, exact MGF
  `cosh (t / 2) ^ (2 * η)`, quadratic exponential bound, and `HasSubgaussianMGF` with variance
  proxy `η / 2`.
* `weightedCbdSum_expectation`, `weightedCbdSum_variance`, `weightedCbdSum_tail`: expectation,
  variance, and two-sided Chernoff tail bound for fixed-weight sums of independent `CBD_η`
  variables.
* `cbdInnerPlusSingle`, `cbdInnerPlusSingle_expectation`, `cbdInnerPlusSingle_variance`,
  `cbdInnerPlusSingle_bernstein`: expectation, variance, and two-sided Bernstein tail bound for
  signed inner products of independent `CBD_η` pairs plus an independent `CBD_η` term.

## Source correspondence

* Section 4.1 (`\label{sec:keygen}`): `cbdEval`, `cbdPMF`, `cbdPMF_support`, `cbdPMF_neg`,
  `cbdPMF_apply_eq_choose`, `cbdPMF_two_values`, `cbd_expectation_eq_zero`, `cbd_variance_eq`.
* Section 6.2 (`\label{eq:var}`, `\label{eq:bernstein}`): `cbdInnerPlusSingle`,
  `cbdInnerPlusSingle_expectation`, `cbdInnerPlusSingle_variance`, `cbdInnerPlusSingle_bernstein`.
* Section 6.3 (`\label{lem:fixedkey}`, `\label{eq:fixedkey}`, `\label{eq:Slaw}`):
  `cbd_mgf_eq_cosh_pow`, `cosh_le_exp_half_sq`, `cbd_mgf_le_exp`, `hasSubgaussianMGF_cbd`,
  `cbdTwoSqExpectation`, `cbdTwoSqSecondMoment`, `cbdTwoSq_pgf`, `weightedCbdSum_expectation`,
  `weightedCbdSum_variance`, `weightedCbdSum_tail`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2609_38668

section UniformPMF

/-- Uniform probability mass function on a nonempty finite type. -/
def uniformPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ : α ↦ (Fintype.card α : ℝ≥0∞)⁻¹)
    (by simp [ENNReal.mul_inv_cancel, Fintype.card_ne_zero])

/-- Unfolding formula for `uniformPMF`. -/
theorem uniformPMF_def (α : Type*) [Fintype α] [Nonempty α] :
    uniformPMF α =
      PMF.ofFintype (fun _ : α ↦ (Fintype.card α : ℝ≥0∞)⁻¹)
        (by simp [ENNReal.mul_inv_cancel, Fintype.card_ne_zero]) := rfl

/-- Pointwise mass of `uniformPMF`. -/
@[simp]
theorem uniformPMF_apply {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    uniformPMF α a = (Fintype.card α : ℝ≥0∞)⁻¹ :=
  PMF.ofFintype_apply _ a

/-- Real-valued pointwise mass of `uniformPMF`. -/
theorem toReal_uniformPMF_apply {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    (uniformPMF α a).toReal = (Fintype.card α : ℝ)⁻¹ := by simp

/-- The support of `uniformPMF` is the entire type. -/
@[simp]
theorem support_uniformPMF (α : Type*) [Fintype α] [Nonempty α] :
    (uniformPMF α).support = Set.univ := by
  ext a; simp [PMF.mem_support_iff]

end UniformPMF

section CbdDefinition

/-- Evaluation map for `CBD_η`: the difference between the Hamming weights of two `η`-bit
vectors. -/
def cbdEval (η : ℕ) (bits : (Fin η → Bool) × (Fin η → Bool)) : ℤ :=
  (∑ i : Fin η, if bits.1 i then (1 : ℤ) else 0) -
    (∑ i : Fin η, if bits.2 i then (1 : ℤ) else 0)

/-- Unfolding formula for `cbdEval`. -/
theorem cbdEval_def (η : ℕ) (bits : (Fin η → Bool) × (Fin η → Bool)) :
    cbdEval η bits =
      (∑ i : Fin η, if bits.1 i then (1 : ℤ) else 0) -
        (∑ i : Fin η, if bits.2 i then (1 : ℤ) else 0) := rfl

/-- At parameter `0`, `cbdEval 0` is identically zero. -/
@[simp]
theorem cbdEval_zero (bits : (Fin 0 → Bool) × (Fin 0 → Bool)) :
    cbdEval 0 bits = 0 := by simp [cbdEval_def]

/-- Swapping the two bit vectors negates `cbdEval`. -/
@[simp]
theorem cbdEval_swap (η : ℕ) (bits : (Fin η → Bool) × (Fin η → Bool)) :
    cbdEval η bits.swap = -cbdEval η bits := by
  simp only [cbdEval_def, Prod.fst_swap, Prod.snd_swap, neg_sub]

private lemma sum_bool_ite_mem_Icc (η : ℕ) (v : Fin η → Bool) :
    0 ≤ (∑ i : Fin η, if v i then (1 : ℤ) else 0) ∧
      (∑ i : Fin η, if v i then (1 : ℤ) else 0) ≤ η := by
  refine ⟨Finset.sum_nonneg fun i _ ↦ by split_ifs <;> omega, ?_⟩
  calc ∑ i : Fin η, (if v i then (1 : ℤ) else 0)
      ≤ ∑ _i : Fin η, (1 : ℤ) := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
    _ = η := by simp

/-- Every output of `cbdEval η` lies in the integer interval `[-(η : ℤ), η]`. -/
theorem cbdEval_mem_Icc (η : ℕ) (bits : (Fin η → Bool) × (Fin η → Bool)) :
    -(η : ℤ) ≤ cbdEval η bits ∧ cbdEval η bits ≤ η := by
  have h1 := sum_bool_ite_mem_Icc η bits.1
  have h2 := sum_bool_ite_mem_Icc η bits.2
  rw [cbdEval_def]; omega

/-- Centered binomial distribution `CBD_η` on `ℤ`, defined as the pushforward of the uniform
distribution on pairs of `η`-bit vectors under `cbdEval η`. -/
def cbdPMF (η : ℕ) : PMF ℤ :=
  (uniformPMF ((Fin η → Bool) × (Fin η → Bool))).map (cbdEval η)

/-- Unfolding formula for `cbdPMF`. -/
theorem cbdPMF_def (η : ℕ) :
    cbdPMF η = (uniformPMF ((Fin η → Bool) × (Fin η → Bool))).map (cbdEval η) := rfl

/-- Pointwise mass of `cbdPMF η` as the normalized count of bit-vector pairs evaluating to
`z`. -/
theorem cbdPMF_apply (η : ℕ) (z : ℤ) :
    cbdPMF η z =
      ((Finset.univ.filter fun bits ↦ cbdEval η bits = z).card : ℝ≥0∞) *
        ((2 ^ (2 * η) : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  rw [cbdPMF_def, PMF.map_apply, tsum_fintype]
  simp only [uniformPMF_apply, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, ← pow_add, ← two_mul]
  have hsum :
      (∑ x : (Fin η → Bool) × (Fin η → Bool),
        if z = cbdEval η x then ((2 ^ (2 * η) : ℕ) : ℝ≥0∞)⁻¹ else 0) =
      ∑ _x ∈ Finset.univ.filter (fun bits ↦ cbdEval η bits = z),
        ((2 ^ (2 * η) : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [eq_comm]
  rw [hsum, Finset.sum_const, nsmul_eq_mul]

/-- Symmetry of `cbdPMF`: `cbdPMF η (-z) = cbdPMF η z` for every integer `z`. -/
theorem cbdPMF_neg (η : ℕ) (z : ℤ) : cbdPMF η (-z) = cbdPMF η z := by
  rw [cbdPMF_def, PMF.map_apply, PMF.map_apply,
    ← (Equiv.prodComm (Fin η → Bool) (Fin η → Bool)).tsum_eq]
  refine tsum_congr fun bits ↦ ?_
  simp only [Equiv.prodComm_apply, cbdEval_swap, uniformPMF_apply]
  simp [neg_inj]

private def twoMulFinEquiv (η : ℕ) : Fin η ⊕ Fin η ≃ Fin (2 * η) :=
  finSumFinEquiv.trans (Fin.castOrderIso (two_mul η).symm).toEquiv

private def bitPairsEquivFinset (η : ℕ) :
    (Fin η → Bool) × (Fin η → Bool) ≃ Finset (Fin (2 * η)) where
  toFun p := Finset.univ.filter fun i ↦
    Sum.elim p.1 (fun j ↦ !(p.2 j)) ((twoMulFinEquiv η).symm i) = true
  invFun s :=
    (fun j ↦ decide (twoMulFinEquiv η (Sum.inl j) ∈ s),
     fun j ↦ !(decide (twoMulFinEquiv η (Sum.inr j) ∈ s)))
  left_inv p := by ext j <;> simp
  right_inv s := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases h : (twoMulFinEquiv η).symm i with j | j
    · obtain rfl : i = twoMulFinEquiv η (Sum.inl j) := (Equiv.symm_apply_eq _).1 h
      simp
    · obtain rfl : i = twoMulFinEquiv η (Sum.inr j) := (Equiv.symm_apply_eq _).1 h
      simp

private lemma card_bitPairsEquivFinset (η : ℕ) (bits : (Fin η → Bool) × (Fin η → Bool)) :
    ((bitPairsEquivFinset η bits).card : ℤ) = cbdEval η bits + η := by
  rcases bits with ⟨a, b⟩
  change ((Finset.univ.filter fun i : Fin (2 * η) ↦
    Sum.elim a (fun j ↦ !(b j)) ((twoMulFinEquiv η).symm i) = true).card : ℤ) =
    cbdEval η (a, b) + η
  rw [Finset.card_filter,
    Fintype.sum_equiv (twoMulFinEquiv η).symm _
      (fun x : Fin η ⊕ Fin η ↦ if Sum.elim a (fun j ↦ !(b j)) x = true then 1 else 0)
      (fun _ ↦ rfl),
    Fintype.sum_sum_type]
  have h1 :
      (∑ x : Fin η, ((if Sum.elim a (fun j ↦ !(b j)) (Sum.inl x) = true then 1 else 0 : ℕ) : ℤ)) =
        ∑ x : Fin η, if a x then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Sum.elim_inl]
    split_ifs with h <;> simp [h]
  have h2 :
      (∑ x : Fin η, ((if Sum.elim a (fun j ↦ !(b j)) (Sum.inr x) = true then 1 else 0 : ℕ) : ℤ)) =
        (η : ℤ) - ∑ x : Fin η, if b x then (1 : ℤ) else 0 := by
    have hpt : ∀ x : Fin η,
        ((if Sum.elim a (fun j ↦ !(b j)) (Sum.inr x) = true then 1 else 0 : ℕ) : ℤ) =
          1 - (if b x then (1 : ℤ) else 0) := by
      intro x
      simp only [Sum.elim_inr]
      split_ifs with h <;> simp_all
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum, h1, h2, cbdEval_def]
  ring

/-- Explicit binomial mass formula for `cbdPMF η` at any integer `z` in `[-η, η]`. -/
theorem cbdPMF_apply_eq_choose (η : ℕ) (z : ℤ) (hz : -(η : ℤ) ≤ z ∧ z ≤ η) :
    (cbdPMF η z).toReal =
      (Nat.choose (2 * η) (Int.toNat (z + η)) : ℝ) / (2 : ℝ) ^ (2 * η) := by
  classical
  set k : ℕ := Int.toNat (z + η)
  have hk : (k : ℤ) = z + η := Int.toNat_of_nonneg (by omega)
  have hbij :
      (Finset.univ.filter fun bits : (Fin η → Bool) × (Fin η → Bool) ↦ cbdEval η bits = z).card =
        (Finset.univ.powersetCard k : Finset (Finset (Fin (2 * η)))).card := by
    refine Finset.card_bij (fun bits _ ↦ bitPairsEquivFinset η bits) ?_ ?_ ?_
    · intro bits hbits
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbits
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
      have hcz := card_bitPairsEquivFinset η bits; omega
    · exact fun _ _ _ _ h ↦ (bitPairsEquivFinset η).injective h
    · intro s hs
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
      refine ⟨(bitPairsEquivFinset η).symm s, ?_, (bitPairsEquivFinset η).apply_symm_apply s⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hcz := card_bitPairsEquivFinset η ((bitPairsEquivFinset η).symm s)
      rw [(bitPairsEquivFinset η).apply_symm_apply s] at hcz; omega
  rw [cbdPMF_apply, hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv]
  norm_num [div_eq_mul_inv]

/-- Support characterization of `cbdPMF η`: `z` has positive mass if and only if
`-(η : ℤ) ≤ z ∧ z ≤ η`. -/
theorem cbdPMF_support (η : ℕ) (z : ℤ) :
    z ∈ (cbdPMF η).support ↔ -(η : ℤ) ≤ z ∧ z ≤ η := by
  rw [PMF.mem_support_iff]
  constructor
  · intro hne
    by_contra hnot
    have hempty : (Finset.univ.filter fun bits ↦ cbdEval η bits = z) = ∅ := by
      ext bits
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro heq
      have hmem := cbdEval_mem_Icc η bits; omega
    rw [cbdPMF_apply, hempty] at hne; simp at hne
  · intro hz
    have hpos : 0 < (cbdPMF η z).toReal := by
      rw [cbdPMF_apply_eq_choose η z hz]
      have hch : 0 < Nat.choose (2 * η) (Int.toNat (z + η)) := Nat.choose_pos (by omega)
      positivity
    intro hzero
    rw [hzero, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos

/-- Outside the lower bound `-(η : ℤ)`, `cbdPMF η` vanishes. -/
@[simp]
theorem cbdPMF_apply_eq_zero_of_lt {η : ℕ} {z : ℤ} (hz : z < -(η : ℤ)) :
    cbdPMF η z = 0 := by rw [PMF.apply_eq_zero_iff, cbdPMF_support]; omega

/-- Above the upper bound `η`, `cbdPMF η` vanishes. -/
@[simp]
theorem cbdPMF_apply_eq_zero_of_gt {η : ℕ} {z : ℤ} (hz : (η : ℤ) < z) :
    cbdPMF η z = 0 := by rw [PMF.apply_eq_zero_iff, cbdPMF_support]; omega

end CbdDefinition

section EtaTwoValues

private lemma cbdPMF_two_of_mem {z : ℤ} (hz1 : -2 ≤ z) (hz2 : z ≤ 2) :
    (cbdPMF 2 z).toReal = (Nat.choose 4 (Int.toNat (z + 2)) : ℝ) / 16 := by
  rw [cbdPMF_apply_eq_choose 2 z ⟨hz1, hz2⟩]
  norm_num only [Nat.reduceMul, Nat.reducePow, Int.cast_ofNat]

/-- Pointwise real mass of `CBD_2` at `0`. -/
theorem cbdPMF_two_zero : (cbdPMF 2 0).toReal = 6 / 16 := by
  rw [cbdPMF_two_of_mem (by omega) (by omega)]; norm_num [Nat.choose]

/-- Pointwise real mass of `CBD_2` at `1`. -/
theorem cbdPMF_two_one : (cbdPMF 2 1).toReal = 4 / 16 := by
  rw [cbdPMF_two_of_mem (by omega) (by omega)]; norm_num [Nat.choose]

/-- Pointwise real mass of `CBD_2` at `-1`. -/
theorem cbdPMF_two_neg_one : (cbdPMF 2 (-1)).toReal = 4 / 16 := by
  rw [cbdPMF_two_of_mem (by omega) (by omega)]; norm_num [Nat.choose]

/-- Pointwise real mass of `CBD_2` at `2`. -/
theorem cbdPMF_two_two : (cbdPMF 2 2).toReal = 1 / 16 := by
  rw [cbdPMF_two_of_mem (by omega) (by omega)]; norm_num [Nat.choose]

/-- Pointwise real mass of `CBD_2` at `-2`. -/
theorem cbdPMF_two_neg_two : (cbdPMF 2 (-2)).toReal = 1 / 16 := by
  rw [cbdPMF_two_of_mem (by omega) (by omega)]; norm_num [Nat.choose]

/-- Exact pointwise real probabilities of `CBD_2` on its support `{-2, -1, 0, 1, 2}`. -/
theorem cbdPMF_two_values :
    (cbdPMF 2 0).toReal = 6 / 16 ∧ (cbdPMF 2 1).toReal = 4 / 16 ∧
      (cbdPMF 2 (-1)).toReal = 4 / 16 ∧ (cbdPMF 2 2).toReal = 1 / 16 ∧
      (cbdPMF 2 (-2)).toReal = 1 / 16 :=
  ⟨cbdPMF_two_zero, cbdPMF_two_one, cbdPMF_two_neg_one, cbdPMF_two_two, cbdPMF_two_neg_two⟩

private lemma tsum_cbdPMF_two_smul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] (f : ℤ → E) :
    ∑' z : ℤ, (cbdPMF 2 z).toReal • f z =
      (6 / 16 : ℝ) • f 0 + (4 / 16 : ℝ) • f 1 + (4 / 16 : ℝ) • f (-1) +
        (1 / 16 : ℝ) • f 2 + (1 / 16 : ℝ) • f (-2) := by
  have hsupp : ∀ z : ℤ, z ∉ ({-2, -1, 0, 1, 2} : Finset ℤ) →
      (cbdPMF 2 z).toReal • f z = 0 := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    have hzero : cbdPMF 2 z = 0 := by
      rcases show z < -2 ∨ 2 < z by omega with hlt | hgt
      · exact cbdPMF_apply_eq_zero_of_lt hlt
      · exact cbdPMF_apply_eq_zero_of_gt hgt
    simp [hzero]
  rw [tsum_eq_sum hsupp, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [cbdPMF_two_zero, cbdPMF_two_one, cbdPMF_two_neg_one, cbdPMF_two_two,
    cbdPMF_two_neg_two]
  abel

/-- First moment `𝔼[Z^2] = 1` for `Z ~ CBD_2`. -/
theorem cbdTwoSqExpectation :
    ∑' z : ℤ, (cbdPMF 2 z).toReal * (z : ℝ) ^ 2 = 1 := by
  simpa only [smul_eq_mul] using
    (tsum_cbdPMF_two_smul (fun z : ℤ ↦ (z : ℝ) ^ 2)).trans (by norm_num)

/-- Second raw moment `𝔼[(Z^2)^2] = 5 / 2` for `Z ~ CBD_2`. -/
theorem cbdTwoSqSecondMoment :
    ∑' z : ℤ, (cbdPMF 2 z).toReal * ((z : ℝ) ^ 2) ^ 2 = 5 / 2 := by
  simpa only [smul_eq_mul] using
    (tsum_cbdPMF_two_smul (fun z : ℤ ↦ ((z : ℝ) ^ 2) ^ 2)).trans (by norm_num)

/-- Exact probability-generating function of `Z^2` for `Z ~ CBD_2`:
`∑' z, Pr(Z = z) * u ^ (z.natAbs ^ 2) = (6 + 8 * u + 2 * u ^ 4) / 16`. -/
theorem cbdTwoSq_pgf (u : ℂ) :
    ∑' z : ℤ, ((cbdPMF 2 z).toReal : ℂ) * u ^ z.natAbs ^ 2 =
      (6 + 8 * u + 2 * u ^ 4) / 16 := by
  have h := tsum_cbdPMF_two_smul (fun z : ℤ ↦ u ^ z.natAbs ^ 2)
  simp only [Complex.real_smul] at h
  rw [h]; norm_num; ring

end EtaTwoValues

section MomentsAndSubGaussian

private def bitPairDiff (p : Bool × Bool) : ℤ :=
  (if p.1 then 1 else 0) - (if p.2 then 1 else 0)

private lemma bitPairDiff_cast (p : Bool × Bool) :
    (bitPairDiff p : ℝ) = (if p.1 then 1 else 0) - (if p.2 then 1 else 0) := by
  rcases p with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> norm_num [bitPairDiff]

private def bitPairsProdEquiv (η : ℕ) :
    (Fin η → Bool × Bool) ≃ (Fin η → Bool) × (Fin η → Bool) where
  toFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma cbdEval_bitPairsProdEquiv (η : ℕ) (f : Fin η → Bool × Bool) :
    cbdEval η (bitPairsProdEquiv η f) = ∑ i : Fin η, bitPairDiff (f i) := by
  simp only [cbdEval_def, bitPairsProdEquiv, Equiv.coe_fn_mk, bitPairDiff, Finset.sum_sub_distrib]

private lemma tsum_cbdPMF_mul (η : ℕ) (φ : ℤ → ℝ) :
    ∑' z : ℤ, (cbdPMF η z).toReal * φ z =
      ((2 : ℝ) ^ (2 * η))⁻¹ *
        ∑ bits : (Fin η → Bool) × (Fin η → Bool), φ (cbdEval η bits) := by
  classical
  have hsupp : ∀ z : ℤ, z ∉ Finset.Icc (-(η : ℤ)) η →
      (cbdPMF η z).toReal * φ z = 0 := by
    intro z hz
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hz
    rcases hz with hlt | hgt <;> simp [cbdPMF_apply_eq_zero_of_lt, cbdPMF_apply_eq_zero_of_gt, *]
  rw [tsum_eq_sum hsupp]
  have hterm : ∀ z : ℤ, (cbdPMF η z).toReal * φ z =
      ((2 : ℝ) ^ (2 * η))⁻¹ *
        ∑ bits ∈ Finset.univ.filter (fun bits : (Fin η → Bool) × (Fin η → Bool) ↦
          cbdEval η bits = z), φ (cbdEval η bits) := by
    intro z
    rw [cbdPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat]
    have hcongr :
        (∑ bits ∈ Finset.univ.filter (fun bits : (Fin η → Bool) × (Fin η → Bool) ↦
          cbdEval η bits = z), φ (cbdEval η bits)) =
        (Finset.univ.filter (fun bits : (Fin η → Bool) × (Fin η → Bool) ↦
          cbdEval η bits = z)).card • φ z :=
      Finset.sum_eq_card_nsmul fun bits hbits ↦ by rw [(Finset.mem_filter.1 hbits).2]
    rw [hcongr, nsmul_eq_mul]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  exact Finset.sum_fiberwise_of_maps_to (fun bits _ ↦ Finset.mem_Icc.2 (cbdEval_mem_Icc η bits)) _

private lemma tsum_cbdPMF_eq_integral_pi (η : ℕ) (φ : ℤ → ℝ) :
    ∑' z : ℤ, (cbdPMF η z).toReal * φ z =
      ∫ f : Fin η → Bool × Bool, φ (∑ i : Fin η, (bitPairDiff (f i) : ℤ))
        ∂(Measure.pi fun _ : Fin η ↦ (uniformPMF (Bool × Bool)).toMeasure) := by
  let μ₀ : Measure (Fin η → Bool × Bool) :=
    Measure.pi fun _ : Fin η ↦ (uniformPMF (Bool × Bool)).toMeasure
  have hint : ∫ f : Fin η → Bool × Bool, φ (∑ i : Fin η, bitPairDiff (f i)) ∂μ₀ =
      ((2 : ℝ) ^ (2 * η))⁻¹ *
        ∑ f : Fin η → Bool × Bool, φ (∑ i : Fin η, bitPairDiff (f i)) := by
    rw [integral_fintype .of_finite]
    have hmass : ∀ f : Fin η → Bool × Bool, μ₀.real {f} = ((2 : ℝ) ^ (2 * η))⁻¹ := by
      intro f
      rw [measureReal_def, Measure.pi_singleton]
      simp only [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
        uniformPMF_apply, Fintype.card_prod, Fintype.card_bool]
      norm_num [ENNReal.toReal_inv, pow_mul]; rw [one_div, inv_pow]
    simp_rw [hmass, smul_eq_mul, ← Finset.mul_sum]
  rw [hint, tsum_cbdPMF_mul]
  congr 1
  refine (Fintype.sum_equiv (bitPairsProdEquiv η)
    (fun f ↦ φ (∑ i : Fin η, bitPairDiff (f i)))
    (fun bits ↦ φ (cbdEval η bits)) fun f ↦ ?_).symm
  rw [cbdEval_bitPairsProdEquiv]

private lemma ae_mem_support_cbdPMF (η : ℕ) :
    ∀ᵐ z ∂(cbdPMF η).toMeasure, z ∈ (cbdPMF η).support := by
  rw [ae_iff]
  change (cbdPMF η).toMeasure (cbdPMF η).supportᶜ = 0
  have hs : MeasurableSet (cbdPMF η).supportᶜ :=
    MeasurableSet.compl (MeasurableSet.of_discrete (α := ℤ))
  rw [PMF.toMeasure_apply_eq_zero_iff (cbdPMF η) hs]
  exact @disjoint_compl_right (Set ℤ) _ (cbdPMF η).support

private lemma integrable_cbdPMF (η : ℕ) (φ : ℤ → ℝ) :
    Integrable φ (cbdPMF η).toMeasure := by
  let B : ℝ := ∑ k ∈ Finset.Icc (-(η : ℤ)) η, ‖φ k‖
  refine Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) B ?_
  filter_upwards [ae_mem_support_cbdPMF η] with z hz
  rw [cbdPMF_support] at hz
  exact Finset.single_le_sum (fun k _ ↦ norm_nonneg (φ k)) (Finset.mem_Icc.2 hz)

private lemma memLp_cbdPMF (η : ℕ) (φ : ℤ → ℝ) :
    MemLp φ 2 (cbdPMF η).toMeasure := by
  let B : ℝ := ∑ k ∈ Finset.Icc (-(η : ℤ)) η, ‖φ k‖
  refine MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable) B ?_
  filter_upwards [ae_mem_support_cbdPMF η] with z hz
  rw [cbdPMF_support] at hz
  exact Finset.single_le_sum (fun k _ ↦ norm_nonneg (φ k)) (Finset.mem_Icc.2 hz)

private lemma integral_cbdPMF (η : ℕ) (φ : ℤ → ℝ) :
    ∫ z : ℤ, φ z ∂(cbdPMF η).toMeasure = ∑' z : ℤ, (cbdPMF η z).toReal * φ z := by
  simpa only [smul_eq_mul] using PMF.integral_eq_tsum (cbdPMF η) φ (integrable_cbdPMF η φ)

/-- Expectation of `CBD_η` is zero for every `η : ℕ`. -/
theorem cbd_expectation_eq_zero (η : ℕ) :
    ∑' z : ℤ, (cbdPMF η z).toReal * (z : ℝ) = 0 := by
  have hsymm :
      ∑' z : ℤ, (cbdPMF η z).toReal * (z : ℝ) =
        -∑' z : ℤ, (cbdPMF η z).toReal * (z : ℝ) := by
    rw [← tsum_neg]
    refine ((Equiv.neg ℤ).tsum_eq
      (fun z : ℤ ↦ (cbdPMF η z).toReal * (z : ℝ))).symm.trans ?_
    refine tsum_congr fun z ↦ ?_
    simp only [Equiv.neg_apply, cbdPMF_neg, Int.cast_neg, mul_neg]
  linarith

private lemma integral_uniformBoolProd (g : Bool × Bool → ℝ) :
    ∫ p : Bool × Bool, g p ∂(uniformPMF (Bool × Bool)).toMeasure =
      (g (false, false) + g (false, true) + g (true, false) + g (true, true)) / 4 := by
  rw [PMF.integral_eq_sum]
  simp only [smul_eq_mul, toReal_uniformPMF_apply, Fintype.card_prod, Fintype.card_bool]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  norm_num; ring

/-- Variance of `CBD_η` is `η / 2` for every `η : ℕ`. -/
theorem cbd_variance_eq (η : ℕ) :
    ∑' z : ℤ, (cbdPMF η z).toReal * (z : ℝ) ^ 2 = (η : ℝ) / 2 := by
  rw [tsum_cbdPMF_eq_integral_pi η (fun z : ℤ ↦ (z : ℝ) ^ 2)]
  let ν : Measure (Bool × Bool) := (uniformPMF (Bool × Bool)).toMeasure
  let μ₀ : Measure (Fin η → Bool × Bool) := Measure.pi fun _ : Fin η ↦ ν
  let X : Fin η → (Fin η → Bool × Bool) → ℝ := fun i f ↦ (bitPairDiff (f i) : ℝ)
  have hsum_cast : (fun f : Fin η → Bool × Bool ↦
      ((∑ i : Fin η, bitPairDiff (f i) : ℤ) : ℝ) ^ 2) =
      fun f ↦ (∑ i : Fin η, (1 : ℝ) * X i f) ^ 2 := by ext f; simp [X]
  rw [hsum_cast]
  have hX_mem : ∀ i : Fin η, MemLp (X i) 2 μ₀ := by
    intro i
    have hbase : MemLp (fun p : Bool × Bool ↦ (bitPairDiff p : ℝ)) 2 ν :=
      MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1 (ae_of_all ν fun p ↦ by
        rw [Real.norm_eq_abs, bitPairDiff_cast]
        rcases p with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> norm_num)
    exact hbase.comp_measurePreserving (measurePreserving_eval (fun _ : Fin η ↦ ν) i)
  have hX_indep : iIndepFun X μ₀ :=
    iIndepFun_pi (μ := fun _ : Fin η ↦ ν) (X := fun _ p ↦ (bitPairDiff p : ℝ))
      fun _ ↦ Measurable.of_discrete.aemeasurable
  have hX_mean : ∀ i : Fin η, ∫ f, X i f ∂μ₀ = 0 := fun i ↦ by
    rw [integral_comp_eval (μ := fun _ : Fin η ↦ ν)
      (f := fun p : Bool × Bool ↦ (bitPairDiff p : ℝ)) (i := i)
      Measurable.of_discrete.aestronglyMeasurable, integral_uniformBoolProd]
    simp [bitPairDiff_cast]
  have hX_var : ∀ i : Fin η, Var[X i; μ₀] = 1 / 2 := fun i ↦ by
    rw [variance_eq_integral (hX_mem i).aemeasurable, hX_mean i]
    simp only [sub_zero]
    rw [integral_comp_eval (μ := fun _ : Fin η ↦ ν)
      (f := fun p : Bool × Bool ↦ (bitPairDiff p : ℝ) ^ 2) (i := i)
      Measurable.of_discrete.aestronglyMeasurable, integral_uniformBoolProd]
    simp [bitPairDiff_cast]; norm_num
  have hS_mean : ∫ f, (∑ i : Fin η, (1 : ℝ) * X i f) ∂μ₀ = 0 := by
    rw [integral_finsetSum _ fun i _ ↦ (hX_mem i).integrable one_le_two |>.const_mul 1]
    simp [hX_mean]
  have hS_mem : MemLp (fun f ↦ ∑ i : Fin η, (1 : ℝ) * X i f) 2 μ₀ := by
    simpa only [Finset.sum_fn] using memLp_finsetSum' Finset.univ fun i _ ↦ (hX_mem i).const_mul 1
  have hvar_eq : ∫ f, (∑ i : Fin η, (1 : ℝ) * X i f) ^ 2 ∂μ₀ =
      Var[fun f ↦ ∑ i : Fin η, (1 : ℝ) * X i f; μ₀] := by
    rw [variance_eq_integral hS_mem.aemeasurable, hS_mean]; simp only [sub_zero]
  rw [hvar_eq, TauCeti.Probability.variance_weighted_coordinate_sum
    (fun _ : Fin η ↦ (1 : ℝ)) hX_mem (fun _ _ hij ↦ hX_indep.indepFun hij)]
  simp [hX_var, div_eq_mul_inv]

/-- Exact moment-generating function of `CBD_η`:
`∑' z, Pr(Z = z) * exp (t * z) = cosh (t / 2) ^ (2 * η)`. -/
theorem cbd_mgf_eq_cosh_pow (η : ℕ) (t : ℝ) :
    ∑' z : ℤ, (cbdPMF η z).toReal * Real.exp (t * (z : ℝ)) =
      Real.cosh (t / 2) ^ (2 * η) := by
  rw [tsum_cbdPMF_eq_integral_pi η (fun z : ℤ ↦ Real.exp (t * (z : ℝ)))]
  let ν : Measure (Bool × Bool) := (uniformPMF (Bool × Bool)).toMeasure
  let μ₀ : Measure (Fin η → Bool × Bool) := Measure.pi fun _ : Fin η ↦ ν
  have hsum_cast : (fun f : Fin η → Bool × Bool ↦
      Real.exp (t * ((∑ i : Fin η, bitPairDiff (f i) : ℤ) : ℝ))) =
      fun f ↦ Real.exp (t * ∑ i : Fin η, (bitPairDiff (f i) : ℝ)) := by ext f; simp
  change (∫ f : Fin η → Bool × Bool,
      Real.exp (t * ((∑ i : Fin η, bitPairDiff (f i) : ℤ) : ℝ)) ∂μ₀) = _
  rw [hsum_cast]
  change mgf (fun f : Fin η → Bool × Bool ↦ ∑ i : Fin η, (bitPairDiff (f i) : ℝ)) μ₀ t = _
  rw [TauCeti.mgf_sum_pi (μ := fun _ : Fin η ↦ ν)
    (fun (_ : Fin η) (p : Bool × Bool) ↦ (bitPairDiff p : ℝ)) t]
  have hfactor :
      mgf (fun p : Bool × Bool ↦ (bitPairDiff p : ℝ)) ν t = Real.cosh (t / 2) ^ 2 := by
    rw [mgf, integral_uniformBoolProd]
    simp only [bitPairDiff_cast]
    norm_num
    rw [Real.cosh_eq]
    have hexp1 : Real.exp (t / 2) ^ 2 = Real.exp t := by rw [← Real.exp_nat_mul]; ring_nf
    have hexp2 : Real.exp (-(t / 2)) ^ 2 = Real.exp (-t) := by rw [← Real.exp_nat_mul]; ring_nf
    have hexp3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (1 + Real.exp (-t) + Real.exp t + 1) / 4
        = (Real.exp t + 2 * 1 + Real.exp (-t)) / 4 := by ring
      _ = (Real.exp (t / 2) ^ 2 + 2 * (Real.exp (t / 2) * Real.exp (-(t / 2))) +
            Real.exp (-(t / 2)) ^ 2) / 4 := by rw [hexp1, hexp2, hexp3]
      _ = ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2) ^ 2 := by ring
  simp only [hfactor, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

/-- Quadratic exponential upper bound `Real.cosh x ≤ Real.exp (x ^ 2 / 2)` for all `x : ℝ`. -/
theorem cosh_le_exp_half_sq (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) :=
  Real.cosh_le_exp_half_sq x

/-- Sub-Gaussian MGF upper bound for `CBD_η`:
`∑' z, Pr(Z = z) * exp (t * z) ≤ exp (η * t ^ 2 / 4)`. -/
theorem cbd_mgf_le_exp (η : ℕ) (t : ℝ) :
    ∑' z : ℤ, (cbdPMF η z).toReal * Real.exp (t * (z : ℝ)) ≤
      Real.exp ((η : ℝ) * t ^ 2 / 4) := by
  rw [cbd_mgf_eq_cosh_pow]
  calc Real.cosh (t / 2) ^ (2 * η)
      ≤ Real.exp ((t / 2) ^ 2 / 2) ^ (2 * η) :=
        pow_le_pow_left₀ (Real.cosh_pos _).le (cosh_le_exp_half_sq (t / 2)) (2 * η)
    _ = Real.exp (((2 * η : ℕ) : ℝ) * ((t / 2) ^ 2 / 2)) :=
        (Real.exp_nat_mul ((t / 2) ^ 2 / 2) (2 * η)).symm
    _ = Real.exp ((η : ℝ) * t ^ 2 / 4) := by push_cast; ring_nf

/-- A random variable distributed according to `CBD_η` has sub-Gaussian moment-generating
function with variance proxy `Real.toNNReal ((η : ℝ) / 2)`. -/
theorem hasSubgaussianMGF_cbd (η : ℕ) :
    ProbabilityTheory.HasSubgaussianMGF (fun z : ℤ ↦ (z : ℝ))
      (Real.toNNReal ((η : ℝ) / 2)) (cbdPMF η).toMeasure where
  integrable_exp_mul t := integrable_cbdPMF η (fun z : ℤ ↦ Real.exp (t * (z : ℝ)))
  mgf_le t := by
    rw [mgf, integral_cbdPMF]
    refine (cbd_mgf_le_exp η t).trans_eq ?_
    rw [Real.coe_toNNReal ((η : ℝ) / 2) (by positivity)]
    ring_nf

end MomentsAndSubGaussian

section WeightedSumAndBernstein

/-- Expectation of a fixed-weight linear combination of `M` independent `CBD_η` variables is
zero. -/
theorem weightedCbdSum_expectation (M η : ℕ) (w : Fin M → ℤ) :
    ∫ ω : Fin M → ℤ, (∑ i : Fin M, (w i : ℝ) * (ω i : ℝ))
        ∂(Measure.pi fun _ : Fin M ↦ (cbdPMF η).toMeasure) = 0 := by
  let μ : Measure (Fin M → ℤ) := Measure.pi fun _ : Fin M ↦ (cbdPMF η).toMeasure
  have hint : ∀ i : Fin M, Integrable (fun ω : Fin M → ℤ ↦ (w i : ℝ) * (ω i : ℝ)) μ :=
    fun i ↦ (integrable_comp_eval (μ := fun _ : Fin M ↦ (cbdPMF η).toMeasure) (i := i)
      (integrable_cbdPMF η (fun z : ℤ ↦ (z : ℝ)))).const_mul (w i : ℝ)
  change ∫ ω : Fin M → ℤ, (∑ i : Fin M, (w i : ℝ) * (ω i : ℝ)) ∂μ = 0
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_const_mul,
    integral_comp_eval (μ := fun _ : Fin M ↦ (cbdPMF η).toMeasure) (f := fun z : ℤ ↦ (z : ℝ))
      (i := i) Measurable.of_discrete.aestronglyMeasurable,
    integral_cbdPMF, cbd_expectation_eq_zero, mul_zero]

/-- Variance of a fixed-weight linear combination of `M` independent `CBD_η` variables is
`(η / 2) * ∑ i, w_i^2`. -/
theorem weightedCbdSum_variance (M η : ℕ) (w : Fin M → ℤ) :
    ∫ ω : Fin M → ℤ, (∑ i : Fin M, (w i : ℝ) * (ω i : ℝ)) ^ 2
        ∂(Measure.pi fun _ : Fin M ↦ (cbdPMF η).toMeasure) =
      ((η : ℝ) / 2) * ∑ i : Fin M, (w i : ℝ) ^ 2 := by
  let μ : Measure (Fin M → ℤ) := Measure.pi fun _ : Fin M ↦ (cbdPMF η).toMeasure
  let X : Fin M → (Fin M → ℤ) → ℝ := fun i ω ↦ (ω i : ℝ)
  have hX_mem : ∀ i : Fin M, MemLp (X i) 2 μ := fun i ↦
    (memLp_cbdPMF η (fun z : ℤ ↦ (z : ℝ))).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin M ↦ (cbdPMF η).toMeasure) i)
  have hX_indep : iIndepFun X μ :=
    iIndepFun_pi (μ := fun _ : Fin M ↦ (cbdPMF η).toMeasure) (X := fun _ (z : ℤ) ↦ (z : ℝ))
      fun _ ↦ Measurable.of_discrete.aemeasurable
  have hX_mean : ∀ i : Fin M, ∫ ω, X i ω ∂μ = 0 := fun i ↦ by
    change ∫ ω, (ω i : ℝ) ∂μ = 0
    rw [integral_comp_eval (μ := fun _ : Fin M ↦ (cbdPMF η).toMeasure)
      (f := fun z : ℤ ↦ (z : ℝ)) (i := i) Measurable.of_discrete.aestronglyMeasurable,
      integral_cbdPMF, cbd_expectation_eq_zero]
  have hX_var : ∀ i : Fin M, Var[X i; μ] = (η : ℝ) / 2 := fun i ↦ by
    rw [variance_eq_integral (hX_mem i).aemeasurable, hX_mean i]; simp only [sub_zero]
    change ∫ ω, (ω i : ℝ) ^ 2 ∂μ = (η : ℝ) / 2
    rw [integral_comp_eval (μ := fun _ : Fin M ↦ (cbdPMF η).toMeasure)
      (f := fun z : ℤ ↦ (z : ℝ) ^ 2) (i := i) Measurable.of_discrete.aestronglyMeasurable,
      integral_cbdPMF, cbd_variance_eq]
  have hS_mem : MemLp (fun ω ↦ ∑ i : Fin M, (w i : ℝ) * X i ω) 2 μ := by
    simpa only [Finset.sum_fn] using
      memLp_finsetSum' Finset.univ fun i _ ↦ (hX_mem i).const_mul (w i : ℝ)
  have hvar_eq : ∫ ω, (∑ i : Fin M, (w i : ℝ) * X i ω) ^ 2 ∂μ =
      Var[fun ω ↦ ∑ i : Fin M, (w i : ℝ) * X i ω; μ] := by
    rw [variance_eq_integral hS_mem.aemeasurable, weightedCbdSum_expectation M η w]
    simp only [sub_zero]
  change ∫ ω, (∑ i : Fin M, (w i : ℝ) * X i ω) ^ 2 ∂μ = _
  rw [hvar_eq, TauCeti.Probability.variance_weighted_coordinate_sum (fun i ↦ (w i : ℝ)) hX_mem
    (fun _ _ hij ↦ hX_indep.indepFun hij)]
  simp only [hX_var, ← Finset.sum_mul, mul_comm]

/-- Two-sided Chernoff tail bound for a fixed-weight sum of `M` independent `CBD_η` variables:
`Pr(|∑ i, w_i * ω_i| ≥ a) ≤ 2 * exp (-a ^ 2 / (η * ∑ i, w_i ^ 2))`. -/
theorem weightedCbdSum_tail (M η : ℕ) (w : Fin M → ℤ) {a : ℝ} (ha : 0 ≤ a) :
    (Measure.pi fun _ : Fin M ↦ (cbdPMF η).toMeasure).real
        {ω | a ≤ |∑ i : Fin M, (w i : ℝ) * (ω i : ℝ)|} ≤
      2 * Real.exp (-a ^ 2 / ((η : ℝ) * ∑ i : Fin M, (w i : ℝ) ^ 2)) := by
  let μ : Measure (Fin M → ℤ) := Measure.pi fun _ : Fin M ↦ (cbdPMF η).toMeasure
  let X : Fin M → (Fin M → ℤ) → ℝ := fun i ω ↦ (ω i : ℝ)
  have hX_indep : iIndepFun X μ :=
    iIndepFun_pi (μ := fun _ : Fin M ↦ (cbdPMF η).toMeasure) (X := fun _ (z : ℤ) ↦ (z : ℝ))
      fun _ ↦ Measurable.of_discrete.aemeasurable
  have hX_subG : ∀ i : Fin M,
      ProbabilityTheory.HasSubgaussianMGF (X i) (Real.toNNReal ((η : ℝ) / 2)) μ := by
    intro i
    have hmap : μ.map (X i) = ((cbdPMF η).toMeasure).map (fun z : ℤ ↦ (z : ℝ)) := by
      have hev : μ.map (fun ω : Fin M → ℤ ↦ ω i) = (cbdPMF η).toMeasure :=
        (measurePreserving_eval (fun _ : Fin M ↦ (cbdPMF η).toMeasure) i).map_eq
      have hcomp : X i = (fun z : ℤ ↦ (z : ℝ)) ∘ (fun ω : Fin M → ℤ ↦ ω i) := rfl
      rw [hcomp, ← Measure.map_map (f := fun ω : Fin M → ℤ ↦ ω i) (g := fun z : ℤ ↦ (z : ℝ))
        Measurable.of_discrete (measurable_pi_apply i), hev]
    rw [← HasSubgaussianMGF.id_map_iff Measurable.of_discrete.aemeasurable, hmap,
      HasSubgaussianMGF.id_map_iff Measurable.of_discrete.aemeasurable]
    exact hasSubgaussianMGF_cbd η
  have htail := hX_indep.measureReal_abs_sum_mul_ge_le_of_iIndepFun_const hX_subG
    (fun i ↦ (w i : ℝ)) ha
  refine htail.trans_eq ?_
  rw [Real.coe_toNNReal ((η : ℝ) / 2) (by positivity)]
  ring_nf

/-- Signed inner product of `M` pairs of `CBD_η` samples plus one independent `CBD_η` term,
modeling the unreduced decryption noise `⟨e_t, r⟩_c - ⟨s_t, f⟩_c + g_c`. -/
def cbdInnerPlusSingle {M : ℕ} (s : Fin M → ℝ) (ω : (Fin M → ℤ × ℤ) × ℤ) : ℝ :=
  (∑ i : Fin M, s i * ((ω.1 i).1 : ℝ) * ((ω.1 i).2 : ℝ)) + (ω.2 : ℝ)

/-- Unfolding formula for `cbdInnerPlusSingle`. -/
theorem cbdInnerPlusSingle_def {M : ℕ} (s : Fin M → ℝ) (ω : (Fin M → ℤ × ℤ) × ℤ) :
    cbdInnerPlusSingle s ω =
      (∑ i : Fin M, s i * ((ω.1 i).1 : ℝ) * ((ω.1 i).2 : ℝ)) + (ω.2 : ℝ) := rfl

private def cbdInnerPlusSingleTerm {M : ℕ} (s : Fin M → ℝ) (idx : Option (Fin M))
    (ω : (Fin M → ℤ × ℤ) × ℤ) : ℝ :=
  match idx with
  | none => (ω.2 : ℝ)
  | some i => s i * ((ω.1 i).1 : ℝ) * ((ω.1 i).2 : ℝ)

private lemma cbdInnerPlusSingle_apply_eq_sum_option {M : ℕ} (s : Fin M → ℝ)
    (ω : (Fin M → ℤ × ℤ) × ℤ) :
    cbdInnerPlusSingle s ω = ∑ idx : Option (Fin M), cbdInnerPlusSingleTerm s idx ω := by
  rw [Fintype.sum_option, add_comm]; rfl

private lemma iIndepFun_option_prod {ι : Type*} {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {Z : ι → Ω₁ → ℝ} (hZ : iIndepFun Z μ₁) {W : Ω₂ → ℝ} :
    iIndepFun (fun idx : Option ι ↦ fun ω : Ω₁ × Ω₂ ↦
        match idx with | none => W ω.2 | some i => Z i ω.1) (μ₁.prod μ₂) := by
  classical
  let Y : Option ι → Ω₁ × Ω₂ → ℝ := fun idx ω ↦
    match idx with | none => W ω.2 | some i => Z i ω.1
  change iIndepFun Y (μ₁.prod μ₂)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hZ_mul := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hZ)
  have hmeas_some : ∀ i ∈ S.eraseNone, MeasurableSet (sets (some i)) :=
    fun i hi ↦ hsets (some i) (Finset.mem_eraseNone.1 hi)
  have h_some_pre : ∀ (i : ι) (A : Set ℝ), Y (some i) ⁻¹' A = (Z i ⁻¹' A) ×ˢ Set.univ :=
    fun i A ↦ by ext ⟨_, _⟩; simp [Y]
  have h_none_pre : ∀ A : Set ℝ, Y none ⁻¹' A = Set.univ ×ˢ (W ⁻¹' A) :=
    fun A ↦ by ext ⟨_, _⟩; simp [Y]
  have hμ_some : ∀ (i : ι) (A : Set ℝ), (μ₁.prod μ₂) (Y (some i) ⁻¹' A) = μ₁ (Z i ⁻¹' A) :=
    fun i A ↦ by rw [h_some_pre, Measure.prod_prod, measure_univ, mul_one]
  have hμ_none : ∀ A : Set ℝ, (μ₁.prod μ₂) (Y none ⁻¹' A) = μ₂ (W ⁻¹' A) :=
    fun A ↦ by rw [h_none_pre, Measure.prod_prod, measure_univ, one_mul]
  have hinter_some :
      (⋂ i ∈ S.eraseNone, Y (some i) ⁻¹' sets (some i)) =
        (⋂ i ∈ S.eraseNone, Z i ⁻¹' sets (some i)) ×ˢ Set.univ := by ext ⟨_, _⟩; simp [Y]
  by_cases hnone : none ∈ S
  · have hsplit : (⋂ idx ∈ S, Y idx ⁻¹' sets idx) =
        (Y none ⁻¹' sets none) ∩ (⋂ i ∈ S.eraseNone, Y (some i) ⁻¹' sets (some i)) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Finset.mem_eraseNone]
      refine ⟨fun h ↦ ⟨h none hnone, fun i hi ↦ h (some i) hi⟩, fun ⟨hn, hs⟩ x hx ↦ ?_⟩
      rcases x with _ | i <;> [exact hn; exact hs i hx]
    rw [hsplit, h_none_pre, hinter_some, Set.prod_inter_prod, Set.univ_inter, Set.inter_univ,
      Measure.prod_prod, mul_comm, hZ_mul S.eraseNone (sets := fun i ↦ sets (some i)) hmeas_some]
    have hS_eq : S = insert none (S.eraseNone.image some) := by
      ext x; rcases x with _ | i <;> simp [hnone]
    conv_rhs => rw [hS_eq, Finset.prod_insert (by simp),
      Finset.prod_image (fun a _ b _ h ↦ Option.some.inj h)]
    rw [hμ_none (sets none)]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ (hμ_some i (sets (some i))).symm
  · have hsplit : (⋂ idx ∈ S, Y idx ⁻¹' sets idx) =
        ⋂ i ∈ S.eraseNone, Y (some i) ⁻¹' sets (some i) := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Finset.mem_eraseNone]
      refine ⟨fun h i hi ↦ h (some i) hi, fun h x hx ↦ ?_⟩
      rcases x with _ | i <;> [exact absurd hx hnone; exact h i hx]
    rw [hsplit, hinter_some, Measure.prod_prod, measure_univ, mul_one,
      hZ_mul S.eraseNone (sets := fun i ↦ sets (some i)) hmeas_some]
    have hS_eq : S = S.eraseNone.image some := by ext x; rcases x with _ | i <;> simp [hnone]
    conv_rhs => rw [hS_eq, Finset.prod_image (fun a _ b _ h ↦ Option.some.inj h)]
    exact Finset.prod_congr rfl fun i _ ↦ (hμ_some i (sets (some i))).symm

private lemma ae_mem_support_cbdProd (η : ℕ) :
    ∀ᵐ p : ℤ × ℤ ∂((cbdPMF η).toMeasure.prod (cbdPMF η).toMeasure),
      p.1 ∈ (cbdPMF η).support ∧ p.2 ∈ (cbdPMF η).support :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_mem_support_cbdPMF η)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_mem_support_cbdPMF η))

private lemma memLp_cbdProd (η : ℕ) (f : ℤ × ℤ → ℝ) :
    MemLp f 2 ((cbdPMF η).toMeasure.prod (cbdPMF η).toMeasure) := by
  let B : ℝ := ∑ q ∈ Finset.Icc (-(η : ℤ)) η ×ˢ Finset.Icc (-(η : ℤ)) η, ‖f q‖
  refine MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable) B ?_
  filter_upwards [ae_mem_support_cbdProd η] with p ⟨hp1, hp2⟩
  rw [cbdPMF_support] at hp1 hp2
  exact Finset.single_le_sum (fun q _ ↦ norm_nonneg (f q))
    (Finset.mem_product.2 ⟨Finset.mem_Icc.2 hp1, Finset.mem_Icc.2 hp2⟩)

private lemma cbdProd_pair_mean (η : ℕ) (c : ℝ) :
    ∫ p : ℤ × ℤ, c * (p.1 : ℝ) * (p.2 : ℝ)
        ∂((cbdPMF η).toMeasure.prod (cbdPMF η).toMeasure) = 0 := by
  have hprod :
      (∫ p : ℤ × ℤ, (c * (p.1 : ℝ)) * (p.2 : ℝ)
          ∂((cbdPMF η).toMeasure.prod (cbdPMF η).toMeasure)) =
        (∫ x : ℤ, c * (x : ℝ) ∂(cbdPMF η).toMeasure) *
          (∫ y : ℤ, (y : ℝ) ∂(cbdPMF η).toMeasure) :=
    integral_prod_mul (fun x : ℤ ↦ c * (x : ℝ)) (fun y : ℤ ↦ (y : ℝ))
  rw [hprod, integral_const_mul, integral_cbdPMF, cbd_expectation_eq_zero]; simp

private lemma cbdProd_pair_sq_mean (η : ℕ) {c : ℝ} (hc : |c| = 1) :
    ∫ p : ℤ × ℤ, (c * (p.1 : ℝ) * (p.2 : ℝ)) ^ 2
        ∂((cbdPMF η).toMeasure.prod (cbdPMF η).toMeasure) = (η : ℝ) ^ 2 / 4 := by
  have hc2 : c ^ 2 = 1 := by rw [← sq_abs c, hc, one_pow]
  have hfun : (fun p : ℤ × ℤ ↦ (c * (p.1 : ℝ) * (p.2 : ℝ)) ^ 2) =
      fun p : ℤ × ℤ ↦ (p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2 := by
    ext p; calc (c * (p.1 : ℝ) * (p.2 : ℝ)) ^ 2
        = c ^ 2 * (p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2 := by ring
      _ = (p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2 := by rw [hc2, one_mul]
  rw [hfun, integral_prod_mul (fun x : ℤ ↦ (x : ℝ) ^ 2) (fun y : ℤ ↦ (y : ℝ) ^ 2),
    integral_cbdPMF, cbd_variance_eq]
  ring

private lemma iIndepFun_cbdInnerPlusSingleTerm (M η : ℕ) (s : Fin M → ℝ) :
    iIndepFun (cbdInnerPlusSingleTerm s)
      ((Measure.pi fun _ : Fin M ↦ (cbdPMF η).toMeasure.prod (cbdPMF η).toMeasure).prod
        (cbdPMF η).toMeasure) := by
  let μp : Measure (ℤ × ℤ) := (cbdPMF η).toMeasure.prod (cbdPMF η).toMeasure
  let μ₁ : Measure (Fin M → ℤ × ℤ) := Measure.pi fun _ : Fin M ↦ μp
  let Z : Fin M → (Fin M → ℤ × ℤ) → ℝ :=
    fun i ω₁ ↦ s i * ((ω₁ i).1 : ℝ) * ((ω₁ i).2 : ℝ)
  have hZ : iIndepFun Z μ₁ :=
    iIndepFun_pi (μ := fun _ : Fin M ↦ μp)
      (X := fun i (p : ℤ × ℤ) ↦ s i * (p.1 : ℝ) * (p.2 : ℝ))
      fun _ ↦ Measurable.of_discrete.aemeasurable
  have hopt := iIndepFun_option_prod (μ₁ := μ₁) (μ₂ := (cbdPMF η).toMeasure)
    (Z := Z) (W := fun z : ℤ ↦ (z : ℝ)) hZ
  convert hopt using 1
  ext idx ω; rcases idx with _ | i <;> rfl

private lemma memLp_cbdInnerPlusSingleTerm (M η : ℕ) (s : Fin M → ℝ)
    (idx : Option (Fin M)) :
    MemLp (cbdInnerPlusSingleTerm s idx) 2
      ((Measure.pi fun _ : Fin M ↦ (cbdPMF η).toMeasure.prod (cbdPMF η).toMeasure).prod
        (cbdPMF η).toMeasure) := by
  let μp : Measure (ℤ × ℤ) := (cbdPMF η).toMeasure.prod (cbdPMF η).toMeasure
  let μ₁ : Measure (Fin M → ℤ × ℤ) := Measure.pi fun _ : Fin M ↦ μp
  rcases idx with _ | i
  · exact (memLp_cbdPMF η (fun z : ℤ ↦ (z : ℝ))).comp_snd μ₁
  · exact ((memLp_cbdProd η (fun p : ℤ × ℤ ↦ s i * (p.1 : ℝ) * (p.2 : ℝ))).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin M ↦ μp) i)).comp_fst (cbdPMF η).toMeasure

private lemma integral_cbdInnerPlusSingleTerm (M η : ℕ) (s : Fin M → ℝ)
    (idx : Option (Fin M)) :
    ∫ ω : (Fin M → ℤ × ℤ) × ℤ, cbdInnerPlusSingleTerm s idx ω
        ∂((Measure.pi fun _ : Fin M ↦ (cbdPMF η).toMeasure.prod (cbdPMF η).toMeasure).prod
          (cbdPMF η).toMeasure) = 0 := by
  let μp : Measure (ℤ × ℤ) := (cbdPMF η).toMeasure.prod (cbdPMF η).toMeasure
  let μ₁ : Measure (Fin M → ℤ × ℤ) := Measure.pi fun _ : Fin M ↦ μp
  rcases idx with _ | i
  · change ∫ ω : (Fin M → ℤ × ℤ) × ℤ, (ω.2 : ℝ) ∂(μ₁.prod (cbdPMF η).toMeasure) = 0
    rw [integral_fun_snd (fun z : ℤ ↦ (z : ℝ)), probReal_univ, one_smul,
      integral_cbdPMF, cbd_expectation_eq_zero]
  · change ∫ ω : (Fin M → ℤ × ℤ) × ℤ,
        s i * ((ω.1 i).1 : ℝ) * ((ω.1 i).2 : ℝ) ∂(μ₁.prod (cbdPMF η).toMeasure) = 0
    rw [integral_fun_fst (fun ω₁ : Fin M → ℤ × ℤ ↦ s i * ((ω₁ i).1 : ℝ) * ((ω₁ i).2 : ℝ)),
      probReal_univ, one_smul,
      integral_comp_eval (μ := fun _ : Fin M ↦ μp)
        (f := fun p : ℤ × ℤ ↦ s i * (p.1 : ℝ) * (p.2 : ℝ)) (i := i)
        Measurable.of_discrete.aestronglyMeasurable]
    exact cbdProd_pair_mean η (s i)

private lemma integral_sq_cbdInnerPlusSingleTerm (M η : ℕ) {s : Fin M → ℝ}
    (hs : ∀ i, |s i| = 1) (idx : Option (Fin M)) :
    ∫ ω : (Fin M → ℤ × ℤ) × ℤ, cbdInnerPlusSingleTerm s idx ω ^ 2
        ∂((Measure.pi fun _ : Fin M ↦ (cbdPMF η).toMeasure.prod (cbdPMF η).toMeasure).prod
          (cbdPMF η).toMeasure) =
      match idx with | none => (η : ℝ) / 2 | some _ => (η : ℝ) ^ 2 / 4 := by
  let μp : Measure (ℤ × ℤ) := (cbdPMF η).toMeasure.prod (cbdPMF η).toMeasure
  let μ₁ : Measure (Fin M → ℤ × ℤ) := Measure.pi fun _ : Fin M ↦ μp
  rcases idx with _ | i
  · change ∫ ω : (Fin M → ℤ × ℤ) × ℤ, (ω.2 : ℝ) ^ 2 ∂(μ₁.prod (cbdPMF η).toMeasure) =
      (η : ℝ) / 2
    rw [integral_fun_snd (fun z : ℤ ↦ (z : ℝ) ^ 2), probReal_univ, one_smul,
      integral_cbdPMF, cbd_variance_eq]
  · change ∫ ω : (Fin M → ℤ × ℤ) × ℤ,
        (s i * ((ω.1 i).1 : ℝ) * ((ω.1 i).2 : ℝ)) ^ 2 ∂(μ₁.prod (cbdPMF η).toMeasure) =
      (η : ℝ) ^ 2 / 4
    rw [integral_fun_fst (fun ω₁ : Fin M → ℤ × ℤ ↦
        (s i * ((ω₁ i).1 : ℝ) * ((ω₁ i).2 : ℝ)) ^ 2),
      probReal_univ, one_smul,
      integral_comp_eval (μ := fun _ : Fin M ↦ μp)
        (f := fun p : ℤ × ℤ ↦ (s i * (p.1 : ℝ) * (p.2 : ℝ)) ^ 2) (i := i)
        Measurable.of_discrete.aestronglyMeasurable]
    exact cbdProd_pair_sq_mean η (hs i)

/-- Expectation of `cbdInnerPlusSingle s` is zero. -/
theorem cbdInnerPlusSingle_expectation (M η : ℕ) (s : Fin M → ℝ) :
    ∫ ω : (Fin M → ℤ × ℤ) × ℤ, cbdInnerPlusSingle s ω
        ∂((Measure.pi fun _ : Fin M ↦ (cbdPMF η).toMeasure.prod (cbdPMF η).toMeasure).prod
          (cbdPMF η).toMeasure) = 0 := by
  simp_rw [cbdInnerPlusSingle_apply_eq_sum_option]
  rw [integral_finsetSum _ fun idx _ ↦
    (memLp_cbdInnerPlusSingleTerm M η s idx).integrable one_le_two]
  exact Finset.sum_eq_zero fun idx _ ↦ integral_cbdInnerPlusSingleTerm M η s idx

/-- Variance (second raw moment) of `cbdInnerPlusSingle s` when `∀ i, |s i| = 1`:
`𝔼[cbdInnerPlusSingle s ^ 2] = M * (η ^ 2 / 4) + η / 2`. -/
theorem cbdInnerPlusSingle_variance (M η : ℕ) (s : Fin M → ℝ) (hs : ∀ i, |s i| = 1) :
    ∫ ω : (Fin M → ℤ × ℤ) × ℤ, cbdInnerPlusSingle s ω ^ 2
        ∂((Measure.pi fun _ : Fin M ↦ (cbdPMF η).toMeasure.prod (cbdPMF η).toMeasure).prod
          (cbdPMF η).toMeasure) =
      (M : ℝ) * ((η : ℝ) ^ 2 / 4) + (η : ℝ) / 2 := by
  let μ : Measure ((Fin M → ℤ × ℤ) × ℤ) :=
    (Measure.pi fun _ : Fin M ↦ (cbdPMF η).toMeasure.prod (cbdPMF η).toMeasure).prod
      (cbdPMF η).toMeasure
  have hmem : ∀ idx : Option (Fin M), MemLp (cbdInnerPlusSingleTerm s idx) 2 μ :=
    memLp_cbdInnerPlusSingleTerm M η s
  have hindep : iIndepFun (cbdInnerPlusSingleTerm s) μ :=
    iIndepFun_cbdInnerPlusSingleTerm M η s
  have hS_mem : MemLp (fun ω ↦ ∑ idx : Option (Fin M), cbdInnerPlusSingleTerm s idx ω) 2 μ := by
    simpa only [Finset.sum_fn] using memLp_finsetSum' Finset.univ fun idx _ ↦ hmem idx
  have hS_mean : ∫ ω, (∑ idx : Option (Fin M), cbdInnerPlusSingleTerm s idx ω) ∂μ = 0 := by
    simp_rw [← cbdInnerPlusSingle_apply_eq_sum_option]; exact cbdInnerPlusSingle_expectation M η s
  have hvar : ∀ idx : Option (Fin M),
      Var[cbdInnerPlusSingleTerm s idx; μ] = ∫ ω, cbdInnerPlusSingleTerm s idx ω ^ 2 ∂μ := by
    intro idx
    rw [variance_eq_integral (hmem idx).aemeasurable, integral_cbdInnerPlusSingleTerm M η s idx]
    simp only [sub_zero]
  simp_rw [cbdInnerPlusSingle_apply_eq_sum_option]
  change ∫ ω, (∑ idx : Option (Fin M), cbdInnerPlusSingleTerm s idx ω) ^ 2 ∂μ = _
  have hvar_eq : ∫ ω, (∑ idx : Option (Fin M), cbdInnerPlusSingleTerm s idx ω) ^ 2 ∂μ =
      Var[fun ω ↦ ∑ idx : Option (Fin M), cbdInnerPlusSingleTerm s idx ω; μ] := by
    rw [variance_eq_integral hS_mem.aemeasurable, hS_mean]; simp only [sub_zero]
  have hsum_fn : (fun ω ↦ ∑ idx : Option (Fin M), cbdInnerPlusSingleTerm s idx ω) =
      ∑ idx : Option (Fin M), cbdInnerPlusSingleTerm s idx := by ext ω; simp
  rw [hvar_eq, hsum_fn,
    IndepFun.variance_sum (fun idx _ ↦ hmem idx) (fun i _ j _ hij ↦ hindep.indepFun hij)]
  have hterm_sq : ∀ idx : Option (Fin M),
      Var[cbdInnerPlusSingleTerm s idx; μ] =
        match idx with | none => (η : ℝ) / 2 | some _ => (η : ℝ) ^ 2 / 4 := fun idx ↦ by
    rw [hvar idx]; exact integral_sq_cbdInnerPlusSingleTerm M η hs idx
  simp_rw [hterm_sq, Fintype.sum_option]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Two-sided Bernstein tail bound for `cbdInnerPlusSingle s` (for `1 ≤ η` and `0 ≤ a`). -/
theorem cbdInnerPlusSingle_bernstein (M η : ℕ) (hη : 1 ≤ η) (s : Fin M → ℝ)
    (hs : ∀ i, |s i| = 1) {a : ℝ} (ha : 0 ≤ a) :
    ((Measure.pi fun _ : Fin M ↦ (cbdPMF η).toMeasure.prod (cbdPMF η).toMeasure).prod
        (cbdPMF η).toMeasure).real {ω | a ≤ |cbdInnerPlusSingle s ω|} ≤
      2 * Real.exp (-a ^ 2 /
        (2 * ((M : ℝ) * ((η : ℝ) ^ 2 / 4) + (η : ℝ) / 2 + ((η : ℝ) ^ 2 * a) / 3))) := by
  let μp : Measure (ℤ × ℤ) := (cbdPMF η).toMeasure.prod (cbdPMF η).toMeasure
  let μ₁ : Measure (Fin M → ℤ × ℤ) := Measure.pi fun _ : Fin M ↦ μp
  let μ : Measure ((Fin M → ℤ × ℤ) × ℤ) := μ₁.prod (cbdPMF η).toMeasure
  have hY_meas : ∀ idx ∈ (Finset.univ : Finset (Option (Fin M))),
      AEMeasurable (cbdInnerPlusSingleTerm s idx) μ := by
    rintro (rfl | i) _
    · exact ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp measurable_snd).aemeasurable
    · have hm : Measurable (fun ω : (Fin M → ℤ × ℤ) × ℤ ↦
          s i * ((ω.1 i).1 : ℝ) * ((ω.1 i).2 : ℝ)) :=
        (Measurable.of_discrete (f := fun p : ℤ × ℤ ↦ s i * (p.1 : ℝ) * (p.2 : ℝ))).comp
          ((measurable_pi_apply i).comp measurable_fst)
      exact hm.aemeasurable
  have hη_le : (η : ℝ) ≤ (η : ℝ) ^ 2 := by
    have hη1 : (1 : ℝ) ≤ η := by exact_mod_cast hη
    nlinarith
  have hY_bound : ∀ idx ∈ (Finset.univ : Finset (Option (Fin M))),
      ∀ᵐ ω ∂μ, |cbdInnerPlusSingleTerm s idx ω| ≤ (η : ℝ) ^ 2 := by
    rintro (rfl | i) _
    · have hbase : ∀ᵐ z : ℤ ∂(cbdPMF η).toMeasure, |(z : ℝ)| ≤ (η : ℝ) ^ 2 := by
        filter_upwards [ae_mem_support_cbdPMF η] with z hz
        rw [cbdPMF_support] at hz
        exact (abs_le.2 ⟨by exact_mod_cast hz.1, by exact_mod_cast hz.2⟩).trans hη_le
      exact Measure.quasiMeasurePreserving_snd.ae hbase
    · have hbase : ∀ᵐ p : ℤ × ℤ ∂μp, |s i * (p.1 : ℝ) * (p.2 : ℝ)| ≤ (η : ℝ) ^ 2 := by
        filter_upwards [ae_mem_support_cbdProd η] with p ⟨hp1, hp2⟩
        rw [cbdPMF_support] at hp1 hp2
        have h1 : |(p.1 : ℝ)| ≤ η := abs_le.2 ⟨by exact_mod_cast hp1.1, by exact_mod_cast hp1.2⟩
        have h2 : |(p.2 : ℝ)| ≤ η := abs_le.2 ⟨by exact_mod_cast hp2.1, by exact_mod_cast hp2.2⟩
        calc |s i * (p.1 : ℝ) * (p.2 : ℝ)|
            = |s i| * |(p.1 : ℝ)| * |(p.2 : ℝ)| := by simp only [abs_mul]
          _ ≤ 1 * (η : ℝ) * (η : ℝ) := by rw [hs i]; gcongr
          _ = (η : ℝ) ^ 2 := by ring
      exact Measure.quasiMeasurePreserving_fst.ae
        ((Measure.quasiMeasurePreserving_eval (fun _ : Fin M ↦ μp) i).ae hbase)
  have hbern := (iIndepFun_cbdInnerPlusSingleTerm M η s).measureReal_abs_sum_ge_le_of_abs_le
    (s := Finset.univ) (b := (η : ℝ) ^ 2) (ε := a) hY_meas
    (fun idx _ ↦ integral_cbdInnerPlusSingleTerm M η s idx) hY_bound ha
  change μ.real {ω | a ≤ |cbdInnerPlusSingle s ω|} ≤ _
  simp_rw [cbdInnerPlusSingle_apply_eq_sum_option]
  refine hbern.trans_eq ?_
  simp_rw [integral_sq_cbdInnerPlusSingleTerm M η hs, Fintype.sum_option]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf

end WeightedSumAndBernstein

end Papers.arxiv_2609_38668
