module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Atreya Vedantam and Radha Krishna Ganti, "Characterization of Blind Code Rate Recovery in Linear
Block Codes", arXiv:2603.02031 (v1), https://arxiv.org/abs/2603.02031. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Moments.Variance
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.InformationSet
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Gaussian.Basic
import TauCeti.InformationTheory.Coding.Systematic.RowReduction
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# BPSK-AWGN Channel Model and Soft-Reliability Bit Probabilities

This module formalizes the linear block code encoder, BPSK modulation, AWGN channel model, hard
decision thresholding, unreliable-bit zone probabilities, and conditional error probabilities from
Vedantam and Ganti, *Characterization of Blind Code Rate Recovery in Linear Block Codes*
(`arXiv:2603.02031v1`).

## Main declarations

- `Papers.arxiv_2603_02031.encodeMessage`, `Papers.arxiv_2603_02031.linearCode`,
  `Papers.arxiv_2603_02031.codeRate`: binary linear block encoding `c = m G` over `ZMod 2`
  and code rate `k / n`.
- `Papers.arxiv_2603_02031.injective_encodeMessage_iff_rank`,
  `Papers.arxiv_2603_02031.exists_informationSet_card_eq`,
  `Papers.arxiv_2603_02031.card_encodeMessage_eq_of_col_ne_zero`: injectivity of full-rank
  encoding, existence of a `k`-element information set, and uniform bit marginals on nonzero
  columns.
- `Papers.arxiv_2603_02031.bpskSymbol`, `Papers.arxiv_2603_02031.bpskVec`,
  `Papers.arxiv_2603_02031.awgnBitLaw`, `Papers.arxiv_2603_02031.awgnCodewordLaw`,
  `Papers.arxiv_2603_02031.awgnUniformSymbolLaw`: BPSK mapping `b = 1 - 2c` and additive Gaussian
  noise laws `r = b + v`.
- `Papers.arxiv_2603_02031.variance_awgnUniformSymbolLaw`,
  `Papers.arxiv_2603_02031.variance_add_bpsk_gaussian`: variance additivity `Var(R) = 1 + σ²` for
  independent BPSK symbols and zero-mean Gaussian noise.
- `Papers.arxiv_2603_02031.hardDecision`, `Papers.arxiv_2603_02031.hardDecisionVec`,
  `Papers.arxiv_2603_02031.bitErrorProb`, `Papers.arxiv_2603_02031.measureReal_hardDecision_ne`:
  hard decision rule and exact bit error probability `p_e = Q(1 / σ)`.
- `Papers.arxiv_2603_02031.isUnreliableBit`, `Papers.arxiv_2603_02031.unreliableProb`,
  `Papers.arxiv_2603_02031.reliableProb`, `Papers.arxiv_2603_02031.measureReal_isUnreliableBit`:
  soft-reliability zone `|r| < t₁` and exact unreliable bit probability
  `p_u = Q((1 - t₁) / σ) - Q((1 + t₁) / σ)`.
- `Papers.arxiv_2603_02031.condErrorProbGivenUnreliable`,
  `Papers.arxiv_2603_02031.condErrorProbGivenReliable`,
  `Papers.arxiv_2603_02031.condErrorProb_total_probability`,
  `Papers.arxiv_2603_02031.condErrorProbGivenReliable_lt_bitErrorProb`: conditional error
  probabilities `p_{e|u}` and `p_{e|r}`, law of total probability
  `p_{e|u} p_u + p_{e|r} p_r = p_e`, and strict ordering `p_{e|r} < p_e < p_{e|u}`.

## Source correspondence

- `withappendices.tex`: Section II (`Mathematical Model`,
  `\eqref{1}`), Section III Step 1 variance identity, and Section IV Theorem 2 part (1)
  (`\eqref{pu}`) with Appendix B (lines 343–412, proof of part (1) and conditional error
  probabilities).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_02031

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

/-! ### Linear block codes over `ZMod 2` -/

/-- Binary linear block encoder `c = m G` mapping a `k`-bit message to an `n`-bit codeword. -/
def encodeMessage {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (m : Fin k → ZMod 2) : Fin n → ZMod 2 :=
  Matrix.vecMul m G

/-- Definitional expansion of `Papers.arxiv_2603_02031.encodeMessage`. -/
theorem encodeMessage_def {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (m : Fin k → ZMod 2) : encodeMessage G m = Matrix.vecMul m G := rfl

/-- Coordinate formula for `Papers.arxiv_2603_02031.encodeMessage`. -/
@[simp]
theorem encodeMessage_apply {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (m : Fin k → ZMod 2) (j : Fin n) :
    encodeMessage G m j = ∑ i : Fin k, m i * G i j := by
  simp [encodeMessage_def, Matrix.vecMul, dotProduct]

/-- Encoding the zero message yields the zero codeword. -/
@[simp]
theorem encodeMessage_zero {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    encodeMessage G 0 = 0 := by
  simp [encodeMessage_def]

/-- Encoding is additive over `ZMod 2`. -/
@[simp]
theorem encodeMessage_add {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (m₁ m₂ : Fin k → ZMod 2) :
    encodeMessage G (m₁ + m₂) = encodeMessage G m₁ + encodeMessage G m₂ := by
  simp [encodeMessage_def, Matrix.add_vecMul]

/-- The `[n, k]` linear block code generated by `G` as a `TauCeti.LinearCode` over `ZMod 2`. -/
def linearCode {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    TauCeti.LinearCode (ZMod 2) (Fin n) :=
  G.generatedBy

/-- Definitional expansion of `Papers.arxiv_2603_02031.linearCode`. -/
theorem linearCode_def {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    linearCode G = G.generatedBy := rfl

/-- Membership in `linearCode G` characterizes encoded messages. -/
theorem mem_linearCode_iff {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (c : Fin n → ZMod 2) : c ∈ linearCode G ↔ ∃ m, encodeMessage G m = c :=
  Matrix.mem_generatedBy_iff

/-- Code rate `ρ = k / n` of an `[n, k]` linear block code. -/
def codeRate (k n : ℕ) : ℝ := (k : ℝ) / (n : ℝ)

/-- Definitional expansion of `Papers.arxiv_2603_02031.codeRate`. -/
theorem codeRate_def (k n : ℕ) : codeRate k n = (k : ℝ) / (n : ℝ) := rfl

/-- Code rate is always nonnegative. -/
theorem codeRate_nonneg (k n : ℕ) : 0 ≤ codeRate k n := by
  rw [codeRate_def]
  positivity

/-- Code rate is at most `1` whenever `k ≤ n`. -/
theorem codeRate_le_one {k n : ℕ} (hk : k ≤ n) : codeRate k n ≤ 1 := by
  rw [codeRate_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact div_le_one_of_le₀ (Nat.cast_le.mpr hk) (Nat.cast_nonneg n)

/-- Encoding `m ↦ m G` is injective if and only if `G` has rank `k`. -/
theorem injective_encodeMessage_iff_rank {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    Function.Injective (encodeMessage G) ↔ G.rank = k := by
  let L : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) := Matrix.vecMulLinear G
  have hL : (L : (Fin k → ZMod 2) → (Fin n → ZMod 2)) = encodeMessage G := rfl
  have hrange : LinearMap.range L = linearCode G := by
    ext c
    simp only [LinearMap.mem_range, hL, mem_linearCode_iff]
  have hrank : Module.finrank (ZMod 2) (LinearMap.range L) = G.rank := by
    rw [hrange, linearCode_def, Matrix.finrank_generatedBy]
  have hdim := LinearMap.finrank_range_add_finrank_ker L
  rw [hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  have hker : L.ker = ⊥ ↔ Module.finrank (ZMod 2) L.ker = 0 :=
    Submodule.finrank_eq_zero.symm
  rw [← hL, ← LinearMap.ker_eq_bot, hker]
  omega

/-- Every generator matrix of rank `k` admits a `k`-element information set of independent message
coordinates, leaving `n - k` dependent parity-check coordinates. -/
theorem exists_informationSet_card_eq {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (hrank : G.rank = k) :
    ∃ s : Set (Fin n), ∃ _ : Fintype s,
      TauCeti.IsInformationSet (linearCode G) s ∧ Fintype.card s = k := by
  obtain ⟨s, hsfin, hs⟩ := TauCeti.exists_isInformationSet (linearCode G)
  let _ : Fintype s := hsfin.fintype
  refine ⟨s, inferInstance, hs, ?_⟩
  rw [Set.fintypeCard_eq_ncard, hs.ncard_eq_finrank, linearCode_def, Matrix.finrank_generatedBy,
    hrank]

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [left; right] <;> rfl

/-- If column `j` of `G` is nonzero, then over all `2^k` uniformly chosen messages `m`, exactly
half produce `(m G) j = 0` and half produce `(m G) j = 1`. -/
theorem card_encodeMessage_eq_of_col_ne_zero {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) {j : Fin n} (hcol : ∃ i : Fin k, G i j ≠ 0)
    (b : ZMod 2) :
    2 * (Finset.univ.filter fun m : Fin k → ZMod 2 ↦ encodeMessage G m j = b).card = 2 ^ k := by
  classical
  obtain ⟨i₀, hi₀⟩ := hcol
  have hi₀_one : G i₀ j = 1 := (zmod2_eq_zero_or_one (G i₀ j)).resolve_left hi₀
  have htwo : (1 + 1 : ZMod 2) = 0 := by decide
  let φ : (Fin k → ZMod 2) → (Fin k → ZMod 2) := fun m ↦ Function.update m i₀ (m i₀ + 1)
  have hφ_inv : Function.Involutive φ := by
    intro m
    ext i
    by_cases hi : i = i₀
    · subst hi
      simp [φ, add_assoc, htwo]
    · simp [φ, hi]
  have hφ_flip : ∀ m, encodeMessage G (φ m) j = encodeMessage G m j + 1 := by
    intro m
    simp only [encodeMessage_apply]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, φ m i * G i j =
        ∑ i ∈ Finset.univ.erase i₀, m i * G i j := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [φ, (Finset.mem_erase.mp hi).1]
    rw [hrest]
    simp only [φ, Function.update_self, hi₀_one, mul_one]
    ring
  set s₀ := Finset.univ.filter fun m : Fin k → ZMod 2 ↦ encodeMessage G m j = b
  set s₁ := Finset.univ.filter fun m : Fin k → ZMod 2 ↦ encodeMessage G m j = b + 1
  have hcard_eq : s₀.card = s₁.card := by
    refine Finset.card_bij (fun m _ ↦ φ m) (fun m hm ↦ ?_) (fun m₁ _ m₂ _ h ↦ hφ_inv.injective h)
      (fun m hm ↦ ⟨φ m, ?_, hφ_inv m⟩)
    · simp only [s₀, s₁, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      rw [hφ_flip, hm]
    · simp only [s₀, s₁, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      rw [hφ_flip, hm, add_assoc, htwo, add_zero]
  have hdisj : Disjoint s₀ s₁ := by
    rw [Finset.disjoint_left]
    intro m hm₀ hm₁
    simp only [s₀, s₁, Finset.mem_filter, Finset.mem_univ, true_and] at hm₀ hm₁
    rw [hm₀] at hm₁
    have hone : (0 : ZMod 2) = 1 := add_left_cancel (a := b) (by simp at hm₁)
    exact zero_ne_one hone
  have hunion : s₀ ∪ s₁ = Finset.univ := by
    ext m
    simp only [s₀, s₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases zmod2_eq_zero_or_one (encodeMessage G m j - b) with h | h
    · left; exact sub_eq_zero.mp h
    · right; exact eq_add_of_sub_eq' h
  have hsum : (s₀ ∪ s₁).card = (Finset.univ : Finset (Fin k → ZMod 2)).card :=
    congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, ← hcard_eq, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, ZMod.card] at hsum
  omega

/-! ### BPSK modulation, AWGN channel, and variance additivity -/

/-- Binary Phase Shift Keying (BPSK) symbol mapping `b = 1 - 2c`, sending `0 ↦ 1` and `1 ↦ -1`. -/
def bpskSymbol (c : ZMod 2) : ℝ := 1 - 2 * (c.val : ℝ)

/-- Definitional expansion of `Papers.arxiv_2603_02031.bpskSymbol`. -/
theorem bpskSymbol_def (c : ZMod 2) : bpskSymbol c = 1 - 2 * (c.val : ℝ) := rfl

/-- BPSK modulation of `0` is `1`. -/
@[simp]
theorem bpskSymbol_zero : bpskSymbol 0 = 1 := by
  norm_num [bpskSymbol_def]

/-- BPSK modulation of `1` is `-1`. -/
@[simp]
theorem bpskSymbol_one : bpskSymbol 1 = -1 := by
  rw [bpskSymbol_def, ZMod.val_one]
  norm_num

/-- Every BPSK symbol has unit square `b² = 1`. -/
@[simp]
theorem bpskSymbol_sq (c : ZMod 2) : bpskSymbol c ^ 2 = 1 := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp

/-- Every BPSK symbol has unit absolute value `|b| = 1`. -/
@[simp]
theorem abs_bpskSymbol (c : ZMod 2) : |bpskSymbol c| = 1 := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp

/-- A BPSK symbol is negative if and only if the transmitted bit is `1`. -/
@[simp]
theorem bpskSymbol_lt_zero_iff (c : ZMod 2) : bpskSymbol c < 0 ↔ c = 1 := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp

/-- A BPSK symbol is nonnegative if and only if the transmitted bit is `0`. -/
@[simp]
theorem zero_le_bpskSymbol_iff (c : ZMod 2) : 0 ≤ bpskSymbol c ↔ c = 0 := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp

/-- Componentwise BPSK modulation of an `n`-bit codeword. -/
def bpskVec {n : ℕ} (c : Fin n → ZMod 2) : Fin n → ℝ := fun i ↦ bpskSymbol (c i)

/-- Definitional expansion of `Papers.arxiv_2603_02031.bpskVec`. -/
theorem bpskVec_def {n : ℕ} (c : Fin n → ZMod 2) : bpskVec c = fun i ↦ bpskSymbol (c i) := rfl

/-- Coordinate evaluation of `Papers.arxiv_2603_02031.bpskVec`. -/
@[simp]
theorem bpskVec_apply {n : ℕ} (c : Fin n → ZMod 2) (i : Fin n) :
    bpskVec c i = bpskSymbol (c i) := rfl

/-- Linear Signal-to-Noise Ratio `SNR = 10^(SNR_dB / 10)` from decibels. -/
def snrOfDb (snrDb : ℝ) : ℝ := (10 : ℝ) ^ (snrDb / 10)

/-- Definitional expansion of `Papers.arxiv_2603_02031.snrOfDb`. -/
theorem snrOfDb_def (snrDb : ℝ) : snrOfDb snrDb = (10 : ℝ) ^ (snrDb / 10) := rfl

/-- Linear SNR converted from decibels is strictly positive. -/
theorem snrOfDb_pos (snrDb : ℝ) : 0 < snrOfDb snrDb := by
  rw [snrOfDb_def]
  positivity

/-- Law of a single received AWGN symbol `r = b + v` given transmitted bit `c` and noise variance
`v = σ²`. -/
def awgnBitLaw (c : ZMod 2) (v : ℝ≥0) : Measure ℝ :=
  gaussianReal (bpskSymbol c) v

/-- Definitional expansion of `Papers.arxiv_2603_02031.awgnBitLaw`. -/
theorem awgnBitLaw_def (c : ZMod 2) (v : ℝ≥0) :
    awgnBitLaw c v = gaussianReal (bpskSymbol c) v := rfl

instance instIsProbabilityMeasureAwgnBitLaw (c : ZMod 2) (v : ℝ≥0) :
    IsProbabilityMeasure (awgnBitLaw c v) := by
  rw [awgnBitLaw_def]
  infer_instance

/-- Additive noise shift representation `r = b + v` of `awgnBitLaw`. -/
theorem awgnBitLaw_eq_map_add (c : ZMod 2) (v : ℝ≥0) :
    awgnBitLaw c v = (gaussianReal 0 v).map (fun x ↦ bpskSymbol c + x) := by
  rw [awgnBitLaw_def, gaussianReal_map_const_add, zero_add]

/-- Product AWGN channel law on `ℝ^n` for a transmitted codeword `c : Fin n → ZMod 2`. -/
def awgnCodewordLaw {n : ℕ} (c : Fin n → ZMod 2) (v : ℝ≥0) : Measure (Fin n → ℝ) :=
  Measure.pi fun i ↦ awgnBitLaw (c i) v

/-- Definitional expansion of `Papers.arxiv_2603_02031.awgnCodewordLaw`. -/
theorem awgnCodewordLaw_def {n : ℕ} (c : Fin n → ZMod 2) (v : ℝ≥0) :
    awgnCodewordLaw c v = Measure.pi fun i ↦ awgnBitLaw (c i) v := rfl

instance instIsProbabilityMeasureAwgnCodewordLaw {n : ℕ} (c : Fin n → ZMod 2) (v : ℝ≥0) :
    IsProbabilityMeasure (awgnCodewordLaw c v) := by
  rw [awgnCodewordLaw_def]
  infer_instance

/-- Marginal received symbol law when the transmitted bit is equally likely to be `0` or `1`. -/
def awgnUniformSymbolLaw (v : ℝ≥0) : Measure ℝ :=
  ((2 : ℝ≥0∞)⁻¹) • awgnBitLaw 0 v + ((2 : ℝ≥0∞)⁻¹) • awgnBitLaw 1 v

/-- Definitional expansion of `Papers.arxiv_2603_02031.awgnUniformSymbolLaw`. -/
theorem awgnUniformSymbolLaw_def (v : ℝ≥0) :
    awgnUniformSymbolLaw v = ((2 : ℝ≥0∞)⁻¹) • awgnBitLaw 0 v + ((2 : ℝ≥0∞)⁻¹) • awgnBitLaw 1 v :=
  rfl

instance instIsProbabilityMeasureAwgnUniformSymbolLaw (v : ℝ≥0) :
    IsProbabilityMeasure (awgnUniformSymbolLaw v) where
  measure_univ := by
    rw [awgnUniformSymbolLaw_def, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
      measure_univ, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two

/-- Expected value of a received symbol given transmitted bit `c`. -/
theorem integral_awgnBitLaw (c : ZMod 2) (v : ℝ≥0) :
    ∫ r, r ∂awgnBitLaw c v = bpskSymbol c := by
  rw [awgnBitLaw_def]
  exact integral_id_gaussianReal

/-- Second raw moment of a received symbol given transmitted bit `c` is `1 + v`. -/
theorem integral_sq_awgnBitLaw (c : ZMod 2) (v : ℝ≥0) :
    ∫ r, r ^ 2 ∂awgnBitLaw c v = 1 + (v : ℝ) := by
  rw [awgnBitLaw_def, TauCeti.Probability.integral_sq_gaussianReal, bpskSymbol_sq, add_comm]

/-- Conditional variance of a received symbol given transmitted bit `c` is `v`. -/
theorem variance_awgnBitLaw (c : ZMod 2) (v : ℝ≥0) :
    variance id (awgnBitLaw c v) = (v : ℝ) := by
  rw [awgnBitLaw_def]
  exact variance_id_gaussianReal

/-- Expected value of a received symbol for an equally likely bit is `0`. -/
theorem integral_awgnUniformSymbolLaw (v : ℝ≥0) :
    ∫ r, r ∂awgnUniformSymbolLaw v = 0 := by
  have htop : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  have hint0 : Integrable (fun r : ℝ ↦ r) (((2 : ℝ≥0∞)⁻¹) • awgnBitLaw 0 v) := by
    rw [awgnBitLaw_def, bpskSymbol_zero]
    exact ((memLp_id_gaussianReal 1 (μ := 1) (v := v)).integrable le_rfl).smul_measure htop
  have hint1 : Integrable (fun r : ℝ ↦ r) (((2 : ℝ≥0∞)⁻¹) • awgnBitLaw 1 v) := by
    rw [awgnBitLaw_def, bpskSymbol_one]
    exact ((memLp_id_gaussianReal 1 (μ := -1) (v := v)).integrable le_rfl).smul_measure htop
  rw [awgnUniformSymbolLaw_def, integral_add_measure hint0 hint1, integral_smul_measure,
    integral_smul_measure, integral_awgnBitLaw, integral_awgnBitLaw, bpskSymbol_zero,
    bpskSymbol_one]
  simp

/-- Second raw moment of a received symbol for an equally likely bit is `1 + v`. -/
theorem integral_sq_awgnUniformSymbolLaw (v : ℝ≥0) :
    ∫ r, r ^ 2 ∂awgnUniformSymbolLaw v = 1 + (v : ℝ) := by
  have htop : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  have hmem0 : MemLp (fun r : ℝ ↦ r) 2 (awgnBitLaw 0 v) := by
    rw [awgnBitLaw_def, bpskSymbol_zero]
    exact memLp_id_gaussianReal 2
  have hmem1 : MemLp (fun r : ℝ ↦ r) 2 (awgnBitLaw 1 v) := by
    rw [awgnBitLaw_def, bpskSymbol_one]
    exact memLp_id_gaussianReal 2
  have hint0 : Integrable (fun r : ℝ ↦ r ^ 2) (((2 : ℝ≥0∞)⁻¹) • awgnBitLaw 0 v) :=
    hmem0.integrable_sq.smul_measure htop
  have hint1 : Integrable (fun r : ℝ ↦ r ^ 2) (((2 : ℝ≥0∞)⁻¹) • awgnBitLaw 1 v) :=
    hmem1.integrable_sq.smul_measure htop
  rw [awgnUniformSymbolLaw_def, integral_add_measure hint0 hint1, integral_smul_measure,
    integral_smul_measure, integral_sq_awgnBitLaw, integral_sq_awgnBitLaw]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- Variance of a received symbol for an equally likely bit is `1 + v = 1 + σ²`. -/
theorem variance_awgnUniformSymbolLaw (v : ℝ≥0) :
    variance id (awgnUniformSymbolLaw v) = 1 + (v : ℝ) := by
  have htop : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  have hmem0 : MemLp (fun r : ℝ ↦ r) 2 (awgnBitLaw 0 v) := by
    rw [awgnBitLaw_def, bpskSymbol_zero]
    exact memLp_id_gaussianReal 2
  have hmem1 : MemLp (fun r : ℝ ↦ r) 2 (awgnBitLaw 1 v) := by
    rw [awgnBitLaw_def, bpskSymbol_one]
    exact memLp_id_gaussianReal 2
  have hmem : MemLp (fun r : ℝ ↦ r) 2 (awgnUniformSymbolLaw v) := by
    rw [awgnUniformSymbolLaw_def]
    exact (hmem0.smul_measure htop).add_measure (hmem1.smul_measure htop)
  change variance (fun r : ℝ ↦ r) (awgnUniformSymbolLaw v) = 1 + (v : ℝ)
  rw [variance_eq_sub hmem]
  simp only [Pi.pow_apply, integral_sq_awgnUniformSymbolLaw, integral_awgnUniformSymbolLaw]
  ring

/-- Independent sum `R = B + V` of a uniform `{±1}` BPSK symbol `B` and Gaussian noise
`V ~ N(0, v)` has variance `Var(R) = Var(B) + Var(V) = 1 + v`. -/
theorem variance_add_bpsk_gaussian (v : ℝ≥0) :
    variance (fun p : ℝ × ℝ ↦ p.1 + p.2)
      (Measure.prod (((2 : ℝ≥0∞)⁻¹) • Measure.dirac 1 + ((2 : ℝ≥0∞)⁻¹) • Measure.dirac (-1))
        (gaussianReal 0 v)) = 1 + (v : ℝ) := by
  let μB : Measure ℝ := ((2 : ℝ≥0∞)⁻¹) • Measure.dirac 1 + ((2 : ℝ≥0∞)⁻¹) • Measure.dirac (-1)
  let μV : Measure ℝ := gaussianReal 0 v
  have hmap : (Measure.prod μB μV).map (fun p : ℝ × ℝ ↦ p.1 + p.2) = awgnUniformSymbolLaw v := by
    ext s hs
    rw [Measure.map_apply measurable_add hs, Measure.prod_apply (hs.preimage measurable_add)]
    simp only [μB, _root_.add_apply, _root_.smul_apply, lintegral_add_measure,
      lintegral_smul_measure, lintegral_dirac, awgnUniformSymbolLaw_def,
      awgnBitLaw_eq_map_add 0 v, awgnBitLaw_eq_map_add 1 v,
      Measure.map_apply (measurable_const_add _) hs, bpskSymbol_zero, bpskSymbol_one]
    rfl
  have haemeas : AEMeasurable (fun p : ℝ × ℝ ↦ p.1 + p.2) (Measure.prod μB μV) :=
    measurable_add.aemeasurable
  have hcomp : (fun p : ℝ × ℝ ↦ p.1 + p.2) = id ∘ (fun p : ℝ × ℝ ↦ p.1 + p.2) := rfl
  rw [hcomp, ← variance_map aemeasurable_id haemeas, hmap, variance_awgnUniformSymbolLaw]

/-! ### Hard decision decoding and bit error probability -/

/-- Hard decision decoder mapping `r < 0` to `1` and `r ≥ 0` to `0`. -/
def hardDecision (r : ℝ) : ZMod 2 := if r < 0 then 1 else 0

/-- Definitional expansion of `Papers.arxiv_2603_02031.hardDecision`. -/
theorem hardDecision_def (r : ℝ) : hardDecision r = if r < 0 then 1 else 0 := rfl

/-- Hard decision outputs `1` if and only if `r < 0`. -/
@[simp]
theorem hardDecision_eq_one_iff (r : ℝ) : hardDecision r = 1 ↔ r < 0 := by
  rw [hardDecision_def]
  split_ifs with h <;> simp [h]

/-- Hard decision outputs `0` if and only if `0 ≤ r`. -/
@[simp]
theorem hardDecision_eq_zero_iff (r : ℝ) : hardDecision r = 0 ↔ 0 ≤ r := by
  rw [hardDecision_def]
  split_ifs with h
  · exact ⟨fun h0 ↦ absurd h0 one_ne_zero, fun hle ↦ absurd h (not_lt.mpr hle)⟩
  · exact ⟨fun _ ↦ le_of_not_gt h, fun _ ↦ rfl⟩

/-- Hard decision is measurable. -/
@[fun_prop]
theorem measurable_hardDecision : Measurable hardDecision := by
  rw [funext hardDecision_def]
  exact Measurable.ite measurableSet_Iio measurable_const measurable_const

/-- Componentwise hard decision decoder on `ℝ^n`. -/
def hardDecisionVec {n : ℕ} (r : Fin n → ℝ) : Fin n → ZMod 2 :=
  fun i ↦ hardDecision (r i)

/-- Definitional expansion of `Papers.arxiv_2603_02031.hardDecisionVec`. -/
theorem hardDecisionVec_def {n : ℕ} (r : Fin n → ℝ) :
    hardDecisionVec r = fun i ↦ hardDecision (r i) := rfl

/-- Coordinate evaluation of `Papers.arxiv_2603_02031.hardDecisionVec`. -/
@[simp]
theorem hardDecisionVec_apply {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    hardDecisionVec r i = hardDecision (r i) := rfl

/-- Componentwise hard decision is measurable. -/
@[fun_prop]
theorem measurable_hardDecisionVec {n : ℕ} : Measurable (hardDecisionVec (n := n)) :=
  Measurable.of_eval fun i ↦ measurable_hardDecision.comp (measurable_pi_apply i)

/-- Theoretical BPSK-AWGN bit error probability `p_e = Q(1 / σ)`. -/
def bitErrorProb (σ : ℝ) : ℝ := ProbabilityTheory.gaussianQ (1 / σ)

/-- Definitional expansion of `Papers.arxiv_2603_02031.bitErrorProb`. -/
theorem bitErrorProb_def (σ : ℝ) : bitErrorProb σ = ProbabilityTheory.gaussianQ (1 / σ) := rfl

/-- Bit error probability is strictly positive for all `σ`. -/
theorem bitErrorProb_pos (σ : ℝ) : 0 < bitErrorProb σ := by
  rw [bitErrorProb_def]
  exact ProbabilityTheory.gaussianQ_pos (1 / σ)

/-- Bit error probability is strictly less than `1 / 2` for `σ > 0`. -/
theorem bitErrorProb_lt_half {σ : ℝ} (hσ : 0 < σ) : bitErrorProb σ < 1 / 2 := by
  rw [bitErrorProb_def, ← ProbabilityTheory.gaussianQ_zero]
  exact ProbabilityTheory.strictAnti_gaussianQ (div_pos one_pos hσ)

/-- For `σ > 0` and any transmitted bit `c ∈ ZMod 2`, the hard-decision bit error probability
equals `p_e = Q(1 / σ)`. -/
theorem measureReal_hardDecision_ne (c : ZMod 2) {σ : ℝ} (hσ : 0 < σ) :
    (awgnBitLaw c ⟨σ ^ 2, sq_nonneg σ⟩).real {r | hardDecision r ≠ c} = bitErrorProb σ := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (sq_pos_of_pos hσ).ne'
  have hsqrt : √(v : ℝ) = σ := Real.sqrt_sq hσ.le
  rw [awgnBitLaw_def, bitErrorProb_def, ProbabilityTheory.gaussianQ_eq_cdf_neg]
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simp only [bpskSymbol_zero, ne_eq, hardDecision_eq_zero_iff, not_le]
    have hset : {r : ℝ | r < 0} = Set.Iio 0 := rfl
    have := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := (1 : ℝ)) hv
    rw [hset, measureReal_congr MeasureTheory.Iio_ae_eq_Iic,
      ← ProbabilityTheory.cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 1 hv 0,
      hsqrt, zero_sub, neg_div]
  · simp only [bpskSymbol_one, ne_eq, hardDecision_eq_one_iff, not_lt]
    have hset : {r : ℝ | 0 ≤ r} = Set.Ici 0 := rfl
    have := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := (-1 : ℝ)) hv
    rw [hset, measureReal_congr MeasureTheory.Ioi_ae_eq_Ici.symm,
      TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf (-1) hv 0, hsqrt, sub_zero, neg_div]

/-! ### Soft-reliability region and conditional error probabilities -/

/-- Unreliable bit predicate `|r| < t₁` parameterized by threshold `t₁`. -/
def isUnreliableBit (t₁ r : ℝ) : Prop := |r| < t₁

/-- Definitional expansion of `Papers.arxiv_2603_02031.isUnreliableBit`. -/
theorem isUnreliableBit_def (t₁ r : ℝ) : isUnreliableBit t₁ r ↔ |r| < t₁ := Iff.rfl

/-- Characterization of the unreliable region as the open interval `(-t₁, t₁)`. -/
theorem isUnreliableBit_iff_mem_Ioo (t₁ r : ℝ) :
    isUnreliableBit t₁ r ↔ r ∈ Set.Ioo (-t₁) t₁ := by
  rw [isUnreliableBit_def, abs_lt, Set.mem_Ioo]

/-- The unreliable set `{r | isUnreliableBit t₁ r}` is measurable. -/
theorem measurableSet_isUnreliableBit (t₁ : ℝ) :
    MeasurableSet {r : ℝ | isUnreliableBit t₁ r} := by
  have hset : {r : ℝ | isUnreliableBit t₁ r} = Set.Ioo (-t₁) t₁ := by
    ext r
    exact isUnreliableBit_iff_mem_Ioo t₁ r
  rw [hset]
  exact measurableSet_Ioo

/-- Probability of a bit falling in the unreliable zone `|r| < t₁`:
`p_u = Q((1 - t₁) / σ) - Q((1 + t₁) / σ)`. -/
def unreliableProb (t₁ σ : ℝ) : ℝ :=
  ProbabilityTheory.gaussianQ ((1 - t₁) / σ) - ProbabilityTheory.gaussianQ ((1 + t₁) / σ)

/-- Definitional expansion of `Papers.arxiv_2603_02031.unreliableProb`. -/
theorem unreliableProb_def (t₁ σ : ℝ) :
    unreliableProb t₁ σ =
      ProbabilityTheory.gaussianQ ((1 - t₁) / σ) - ProbabilityTheory.gaussianQ ((1 + t₁) / σ) :=
  rfl

/-- Probability of a bit falling in the reliable zone `|r| ≥ t₁`: `p_r = 1 - p_u`. -/
def reliableProb (t₁ σ : ℝ) : ℝ := 1 - unreliableProb t₁ σ

/-- Definitional expansion of `Papers.arxiv_2603_02031.reliableProb`. -/
theorem reliableProb_def (t₁ σ : ℝ) : reliableProb t₁ σ = 1 - unreliableProb t₁ σ := rfl

/-- Unreliable and reliable probabilities sum to `1`. -/
@[simp]
theorem unreliableProb_add_reliableProb (t₁ σ : ℝ) :
    unreliableProb t₁ σ + reliableProb t₁ σ = 1 := by
  rw [reliableProb_def]
  ring

/-- At threshold `t₁ = 0`, the unreliable probability vanishes. -/
@[simp]
theorem unreliableProb_zero (σ : ℝ) : unreliableProb 0 σ = 0 := by
  simp [unreliableProb_def]

/-- For `t₁ ≥ 0` and `σ > 0`, the probability that a received bit is unreliable is independent of
whether `0` or `1` was transmitted and equals `p_u = Q((1 - t₁) / σ) - Q((1 + t₁) / σ)`. -/
theorem measureReal_isUnreliableBit (c : ZMod 2) {t₁ σ : ℝ} (ht₁ : 0 ≤ t₁) (hσ : 0 < σ) :
    (awgnBitLaw c ⟨σ ^ 2, sq_nonneg σ⟩).real {r | isUnreliableBit t₁ r} = unreliableProb t₁ σ := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (sq_pos_of_pos hσ).ne'
  have hsqrt : √(v : ℝ) = σ := Real.sqrt_sq hσ.le
  have hset : {r : ℝ | isUnreliableBit t₁ r} = Set.Ioo (-t₁) t₁ := by
    ext r
    exact isUnreliableBit_iff_mem_Ioo t₁ r
  rw [awgnBitLaw_def, hset,
    TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one (bpskSymbol c) hv
      (l := -t₁) (r := t₁) (by linarith) Subset.rfl Ioo_subset_Icc_self, hsqrt, unreliableProb_def]
  have hcdf : ∀ x : ℝ, cdf (gaussianReal 0 1) x = 1 - ProbabilityTheory.gaussianQ x := fun x ↦ by
    rw [ProbabilityTheory.gaussianQ_eq_one_sub_cdf]
    ring
  rw [hcdf, hcdf]
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simp only [bpskSymbol_zero]
    rw [show (t₁ - 1) / σ = -((1 - t₁) / σ) by ring,
      show (-t₁ - 1) / σ = -((1 + t₁) / σ) by ring,
      ProbabilityTheory.gaussianQ_neg, ProbabilityTheory.gaussianQ_neg]
    ring
  · simp only [bpskSymbol_one]
    rw [show (t₁ - -1) / σ = (1 + t₁) / σ by ring,
      show (-t₁ - -1) / σ = (1 - t₁) / σ by ring]
    ring

/-- Integral representation of `unreliableProb`:
`p_u = ∫ x in Ioo (1 - t₁) (1 + t₁), gaussianPDFReal 0 σ² x`. -/
theorem unreliableProb_eq_integral {t₁ σ : ℝ} (ht₁ : 0 ≤ t₁) (hσ : 0 < σ) :
    unreliableProb t₁ σ =
      ∫ x in Set.Ioo (1 - t₁) (1 + t₁), gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ x := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (sq_pos_of_pos hσ).ne'
  have hsqrt : √(v : ℝ) = σ := Real.sqrt_sq hσ.le
  have hint : ∫ x in Set.Ioo (1 - t₁) (1 + t₁), gaussianPDFReal 0 v x =
      (gaussianReal 0 v).real (Set.Ioo (1 - t₁) (1 + t₁)) := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 hv, ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Ioo fun x _ ↦ gaussianPDFReal_nonneg 0 v x)]
  rw [hint, TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one (m := 0) hv
    (l := 1 - t₁) (r := 1 + t₁) (by linarith) Subset.rfl Ioo_subset_Icc_self,
    hsqrt, sub_zero, sub_zero, unreliableProb_def,
    ProbabilityTheory.gaussianQ_eq_one_sub_cdf, ProbabilityTheory.gaussianQ_eq_one_sub_cdf]
  ring

/-- Unreliable probability is nonnegative for `t₁ ≥ 0` and `σ > 0`. -/
theorem unreliableProb_nonneg {t₁ σ : ℝ} (ht₁ : 0 ≤ t₁) (hσ : 0 < σ) :
    0 ≤ unreliableProb t₁ σ := by
  rw [unreliableProb_def]
  exact sub_nonneg.mpr (ProbabilityTheory.antitone_gaussianQ
    (div_le_div_of_nonneg_right (by linarith) hσ.le))

/-- Unreliable probability is strictly positive for `t₁ > 0` and `σ > 0`. -/
theorem unreliableProb_pos {t₁ σ : ℝ} (ht₁ : 0 < t₁) (hσ : 0 < σ) :
    0 < unreliableProb t₁ σ := by
  rw [unreliableProb_def]
  exact sub_pos.mpr (ProbabilityTheory.strictAnti_gaussianQ
    (div_lt_div_of_pos_right (by linarith) hσ))

/-- Unreliable probability is strictly less than `1`. -/
theorem unreliableProb_lt_one {t₁ σ : ℝ} :
    unreliableProb t₁ σ < 1 := by
  rw [unreliableProb_def]
  have h1 : ProbabilityTheory.gaussianQ ((1 - t₁) / σ) < 1 :=
    ProbabilityTheory.gaussianQ_lt_one _
  have h2 : 0 < ProbabilityTheory.gaussianQ ((1 + t₁) / σ) :=
    ProbabilityTheory.gaussianQ_pos _
  linarith

/-- Reliable probability is strictly positive. -/
theorem reliableProb_pos {t₁ σ : ℝ} :
    0 < reliableProb t₁ σ := by
  rw [reliableProb_def]
  linarith [unreliableProb_lt_one (t₁ := t₁) (σ := σ)]

/-- Reliable probability is at most `1` for `t₁ ≥ 0` and `σ > 0`. -/
theorem reliableProb_le_one {t₁ σ : ℝ} (ht₁ : 0 ≤ t₁) (hσ : 0 < σ) :
    reliableProb t₁ σ ≤ 1 := by
  rw [reliableProb_def]
  linarith [unreliableProb_nonneg ht₁ hσ]

/-- For fixed `σ > 0`, `t₁ ↦ unreliableProb t₁ σ` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_unreliableProb {σ : ℝ} (hσ : 0 < σ) :
    StrictMonoOn (fun t₁ ↦ unreliableProb t₁ σ) (Set.Ici 0) := by
  intro a _ b _ hab
  dsimp only
  rw [unreliableProb_def, unreliableProb_def]
  have h1 : ProbabilityTheory.gaussianQ ((1 - a) / σ) <
      ProbabilityTheory.gaussianQ ((1 - b) / σ) :=
    ProbabilityTheory.strictAnti_gaussianQ (div_lt_div_of_pos_right (by linarith) hσ)
  have h2 : ProbabilityTheory.gaussianQ ((1 + b) / σ) <
      ProbabilityTheory.gaussianQ ((1 + a) / σ) :=
    ProbabilityTheory.strictAnti_gaussianQ (div_lt_div_of_pos_right (by linarith) hσ)
  linarith

/-- Joint probability that a bit is both in error and unreliable:
`P(error ∩ unreliable) = Q(1 / σ) - Q((1 + t₁) / σ)`. -/
def unreliableErrorJointProb (t₁ σ : ℝ) : ℝ :=
  ProbabilityTheory.gaussianQ (1 / σ) - ProbabilityTheory.gaussianQ ((1 + t₁) / σ)

/-- Definitional expansion of `Papers.arxiv_2603_02031.unreliableErrorJointProb`. -/
theorem unreliableErrorJointProb_def (t₁ σ : ℝ) :
    unreliableErrorJointProb t₁ σ =
      ProbabilityTheory.gaussianQ (1 / σ) - ProbabilityTheory.gaussianQ ((1 + t₁) / σ) := rfl

/-- Joint probability that a bit is both in error and reliable:
`P(error ∩ reliable) = Q((1 + t₁) / σ)`. -/
def reliableErrorJointProb (t₁ σ : ℝ) : ℝ :=
  ProbabilityTheory.gaussianQ ((1 + t₁) / σ)

/-- Definitional expansion of `Papers.arxiv_2603_02031.reliableErrorJointProb`. -/
theorem reliableErrorJointProb_def (t₁ σ : ℝ) :
    reliableErrorJointProb t₁ σ = ProbabilityTheory.gaussianQ ((1 + t₁) / σ) := rfl

/-- Conditional bit error probability given unreliability:
`p_{e|u} = P(error ∩ unreliable) / p_u`. -/
def condErrorProbGivenUnreliable (t₁ σ : ℝ) : ℝ :=
  unreliableErrorJointProb t₁ σ / unreliableProb t₁ σ

/-- Definitional expansion of `Papers.arxiv_2603_02031.condErrorProbGivenUnreliable`. -/
theorem condErrorProbGivenUnreliable_def (t₁ σ : ℝ) :
    condErrorProbGivenUnreliable t₁ σ =
      unreliableErrorJointProb t₁ σ / unreliableProb t₁ σ := rfl

/-- Conditional bit error probability given reliability:
`p_{e|r} = P(error ∩ reliable) / p_r`. -/
def condErrorProbGivenReliable (t₁ σ : ℝ) : ℝ :=
  reliableErrorJointProb t₁ σ / reliableProb t₁ σ

/-- Definitional expansion of `Papers.arxiv_2603_02031.condErrorProbGivenReliable`. -/
theorem condErrorProbGivenReliable_def (t₁ σ : ℝ) :
    condErrorProbGivenReliable t₁ σ = reliableErrorJointProb t₁ σ / reliableProb t₁ σ := rfl

/-- Exact AWGN joint probability of a bit being both in error and unreliable. -/
theorem measureReal_error_and_unreliable (c : ZMod 2) {t₁ σ : ℝ} (ht₁ : 0 ≤ t₁) (hσ : 0 < σ) :
    (awgnBitLaw c ⟨σ ^ 2, sq_nonneg σ⟩).real
      {r | hardDecision r ≠ c ∧ isUnreliableBit t₁ r} = unreliableErrorJointProb t₁ σ := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (sq_pos_of_pos hσ).ne'
  have hsqrt : √(v : ℝ) = σ := Real.sqrt_sq hσ.le
  have hcdf : ∀ x : ℝ, cdf (gaussianReal 0 1) x = 1 - ProbabilityTheory.gaussianQ x := fun x ↦ by
    rw [ProbabilityTheory.gaussianQ_eq_one_sub_cdf]
    ring
  rw [awgnBitLaw_def, unreliableErrorJointProb_def]
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · have hset : {r : ℝ | hardDecision r ≠ 0 ∧ isUnreliableBit t₁ r} = Set.Ioo (-t₁) 0 := by
      ext r
      simp only [Set.mem_ofPred_eq, ne_eq, hardDecision_eq_zero_iff, not_le,
        isUnreliableBit_def, abs_lt, Set.mem_Ioo]
      exact ⟨fun ⟨hr0, hlt, _⟩ ↦ ⟨hlt, hr0⟩, fun ⟨hlt, hr0⟩ ↦ ⟨hr0, hlt, by linarith⟩⟩
    rw [bpskSymbol_zero, hset, TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 1 hv
      (l := -t₁) (r := 0) (by linarith) Subset.rfl Ioo_subset_Icc_self, hsqrt,
      hcdf, hcdf, show (0 - 1 : ℝ) / σ = -(1 / σ) by ring,
      show (-t₁ - 1) / σ = -((1 + t₁) / σ) by ring,
      ProbabilityTheory.gaussianQ_neg, ProbabilityTheory.gaussianQ_neg]
    ring
  · have hset : {r : ℝ | hardDecision r ≠ 1 ∧ isUnreliableBit t₁ r} = Set.Ico 0 t₁ := by
      ext r
      simp only [Set.mem_ofPred_eq, ne_eq, hardDecision_eq_one_iff, not_lt,
        isUnreliableBit_def, abs_lt, Set.mem_Ico]
      exact ⟨fun ⟨h0, _, ht⟩ ↦ ⟨h0, ht⟩, fun ⟨h0, ht⟩ ↦ ⟨h0, by linarith, ht⟩⟩
    rw [bpskSymbol_one, hset, TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one (-1) hv
      (l := 0) (r := t₁) ht₁ Ioo_subset_Ico_self Ico_subset_Icc_self, hsqrt,
      hcdf, hcdf, show (t₁ - -1) / σ = (1 + t₁) / σ by ring,
      show (0 - -1 : ℝ) / σ = 1 / σ by ring]
    ring

/-- Exact AWGN joint probability of a bit being both in error and reliable. -/
theorem measureReal_error_and_reliable (c : ZMod 2) {t₁ σ : ℝ} (ht₁ : 0 ≤ t₁) (hσ : 0 < σ) :
    (awgnBitLaw c ⟨σ ^ 2, sq_nonneg σ⟩).real
      {r | hardDecision r ≠ c ∧ ¬ isUnreliableBit t₁ r} = reliableErrorJointProb t₁ σ := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (sq_pos_of_pos hσ).ne'
  have hsqrt : √(v : ℝ) = σ := Real.sqrt_sq hσ.le
  rw [awgnBitLaw_def, reliableErrorJointProb_def]
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · rw [bpskSymbol_zero]
    have hsub₁ : Set.Iio (-t₁) ⊆ {r : ℝ | hardDecision r ≠ 0 ∧ ¬ isUnreliableBit t₁ r} := by
      intro r hr
      rw [Set.mem_Iio] at hr
      rw [Set.mem_ofPred_eq, ne_eq, hardDecision_eq_zero_iff, not_le, isUnreliableBit_def, not_lt]
      refine ⟨by linarith, ?_⟩
      rw [abs_of_neg (by linarith)]
      linarith
    have hsub₂ : {r : ℝ | hardDecision r ≠ 0 ∧ ¬ isUnreliableBit t₁ r} ⊆ Set.Iic (-t₁) := by
      intro r hr
      rw [Set.mem_ofPred_eq, ne_eq, hardDecision_eq_zero_iff, not_le, isUnreliableBit_def,
        not_lt] at hr
      rw [Set.mem_Iic]
      rw [abs_of_neg hr.1] at hr
      linarith
    have := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := (1 : ℝ)) hv
    have hle₁ := measureReal_mono (μ := gaussianReal 1 v) hsub₁
    have hle₂ := measureReal_mono (μ := gaussianReal 1 v) hsub₂
    rw [measureReal_congr MeasureTheory.Iio_ae_eq_Iic] at hle₁
    have heq : (gaussianReal 1 v).real
        {r : ℝ | hardDecision r ≠ 0 ∧ ¬ isUnreliableBit t₁ r} =
        (gaussianReal 1 v).real (Set.Iic (-t₁)) := le_antisymm hle₂ hle₁
    rw [heq, ← ProbabilityTheory.cdf_eq_real,
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 1 hv (-t₁), hsqrt,
      show (-t₁ - 1) / σ = -((1 + t₁) / σ) by ring, ProbabilityTheory.gaussianQ_eq_cdf_neg]
  · rw [bpskSymbol_one]
    have hsub₁ : Set.Ioi t₁ ⊆ {r : ℝ | hardDecision r ≠ 1 ∧ ¬ isUnreliableBit t₁ r} := by
      intro r hr
      rw [Set.mem_Ioi] at hr
      rw [Set.mem_ofPred_eq, ne_eq, hardDecision_eq_one_iff, not_lt, isUnreliableBit_def, not_lt]
      refine ⟨by linarith, ?_⟩
      rw [abs_of_nonneg (by linarith)]
      exact hr.le
    have hsub₂ : {r : ℝ | hardDecision r ≠ 1 ∧ ¬ isUnreliableBit t₁ r} ⊆ Set.Ici t₁ := by
      intro r hr
      rw [Set.mem_ofPred_eq, ne_eq, hardDecision_eq_one_iff, not_lt, isUnreliableBit_def,
        not_lt] at hr
      rw [Set.mem_Ici]
      rw [abs_of_nonneg hr.1] at hr
      exact hr.2
    have := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := (-1 : ℝ)) hv
    have hle₁ := measureReal_mono (μ := gaussianReal (-1) v) hsub₁
    have hle₂ := measureReal_mono (μ := gaussianReal (-1) v) hsub₂
    rw [measureReal_congr MeasureTheory.Ioi_ae_eq_Ici.symm] at hle₂
    have heq : (gaussianReal (-1) v).real
        {r : ℝ | hardDecision r ≠ 1 ∧ ¬ isUnreliableBit t₁ r} =
        (gaussianReal (-1) v).real (Set.Ioi t₁) := le_antisymm hle₂ hle₁
    rw [heq, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf (-1) hv t₁, hsqrt,
      show (-1 - t₁) / σ = -((1 + t₁) / σ) by ring, ProbabilityTheory.gaussianQ_eq_cdf_neg]

/-- Law of total probability decomposition `p_{e|u} p_u + p_{e|r} p_r = p_e` for `t₁ > 0`
and `σ > 0`. -/
theorem condErrorProb_total_probability {t₁ σ : ℝ} (ht₁ : 0 < t₁) (hσ : 0 < σ) :
    condErrorProbGivenUnreliable t₁ σ * unreliableProb t₁ σ +
      condErrorProbGivenReliable t₁ σ * reliableProb t₁ σ = bitErrorProb σ := by
  have hpu : unreliableProb t₁ σ ≠ 0 := (unreliableProb_pos ht₁ hσ).ne'
  have hpr : reliableProb t₁ σ ≠ 0 := (reliableProb_pos (t₁ := t₁) (σ := σ)).ne'
  rw [condErrorProbGivenUnreliable_def, condErrorProbGivenReliable_def,
    div_mul_cancel₀ _ hpu, div_mul_cancel₀ _ hpr, unreliableErrorJointProb_def,
    reliableErrorJointProb_def, bitErrorProb_def]
  ring

/-- `condErrorProbGivenUnreliable` lies in `[0, 1]` for `t₁ > 0` and `σ > 0`. -/
theorem condErrorProbGivenUnreliable_nonneg {t₁ σ : ℝ} (ht₁ : 0 < t₁) (hσ : 0 < σ) :
    0 ≤ condErrorProbGivenUnreliable t₁ σ := by
  rw [condErrorProbGivenUnreliable_def, unreliableErrorJointProb_def]
  exact div_nonneg (sub_nonneg.mpr (ProbabilityTheory.antitone_gaussianQ
    (div_le_div_of_nonneg_right (by linarith) hσ.le))) (unreliableProb_pos ht₁ hσ).le

/-- `condErrorProbGivenUnreliable` is at most `1` for `t₁ > 0` and `σ > 0`. -/
theorem condErrorProbGivenUnreliable_le_one {t₁ σ : ℝ} (ht₁ : 0 < t₁) (hσ : 0 < σ) :
    condErrorProbGivenUnreliable t₁ σ ≤ 1 := by
  have hpu : 0 < unreliableProb t₁ σ := unreliableProb_pos ht₁ hσ
  rw [condErrorProbGivenUnreliable_def, div_le_one hpu, unreliableErrorJointProb_def,
    unreliableProb_def]
  linarith [ProbabilityTheory.strictAnti_gaussianQ
    (div_lt_div_of_pos_right (by linarith : 1 - t₁ < 1) hσ)]

/-- `condErrorProbGivenUnreliable` is strictly less than `1` for `t₁ > 0` and `σ > 0`. -/
theorem condErrorProbGivenUnreliable_lt_one {t₁ σ : ℝ} (ht₁ : 0 < t₁) (hσ : 0 < σ) :
    condErrorProbGivenUnreliable t₁ σ < 1 := by
  have hpu : 0 < unreliableProb t₁ σ := unreliableProb_pos ht₁ hσ
  rw [condErrorProbGivenUnreliable_def, div_lt_one hpu, unreliableErrorJointProb_def,
    unreliableProb_def]
  linarith [ProbabilityTheory.strictAnti_gaussianQ
    (div_lt_div_of_pos_right (by linarith : 1 - t₁ < 1) hσ)]

/-- `condErrorProbGivenReliable` is strictly positive. -/
theorem condErrorProbGivenReliable_pos {t₁ σ : ℝ} :
    0 < condErrorProbGivenReliable t₁ σ := by
  rw [condErrorProbGivenReliable_def, reliableErrorJointProb_def]
  exact div_pos (ProbabilityTheory.gaussianQ_pos _) reliableProb_pos

/-- `condErrorProbGivenReliable` is at most `1`. -/
theorem condErrorProbGivenReliable_le_one {t₁ σ : ℝ} :
    condErrorProbGivenReliable t₁ σ ≤ 1 := by
  have hpr : 0 < reliableProb t₁ σ := reliableProb_pos
  rw [condErrorProbGivenReliable_def, div_le_one hpr, reliableErrorJointProb_def, reliableProb_def,
    unreliableProb_def]
  linarith [ProbabilityTheory.gaussianQ_lt_one ((1 - t₁) / σ)]

/-- Strict error-rate ordering `p_{e|r} < p_e < p_{e|u}` for all `t₁ > 0` and `σ > 0`: filtering out
unreliable bits strictly reduces the bit error probability. -/
theorem condErrorProbGivenReliable_lt_bitErrorProb {t₁ σ : ℝ} (ht₁ : 0 < t₁) (hσ : 0 < σ) :
    condErrorProbGivenReliable t₁ σ < bitErrorProb σ ∧
      bitErrorProb σ < condErrorProbGivenUnreliable t₁ σ := by
  have hpu : 0 < unreliableProb t₁ σ := unreliableProb_pos ht₁ hσ
  have hpr : 0 < reliableProb t₁ σ := reliableProb_pos
  set x : ℝ := 1 / σ
  set δ : ℝ := t₁ / σ
  have hx_pos : 0 < x := div_pos one_pos hσ
  have hδ_pos : 0 < δ := div_pos ht₁ hσ
  set a := ProbabilityTheory.gaussianQ ((1 - t₁) / σ)
  set b := ProbabilityTheory.gaussianQ (1 / σ)
  set c := ProbabilityTheory.gaussianQ ((1 + t₁) / σ)
  have hb0 : 0 < b := ProbabilityTheory.gaussianQ_pos _
  have hc0 : 0 < c := ProbabilityTheory.gaussianQ_pos _
  have ha1 : a < 1 := ProbabilityTheory.gaussianQ_lt_one _
  have hb1 : b < 1 := ProbabilityTheory.gaussianQ_lt_one _
  let negLogDiff : ℝ → ℝ :=
    fun t ↦ Real.log (ProbabilityTheory.gaussianQ t) -
      Real.log (ProbabilityTheory.gaussianQ (t + δ))
  have hderiv : ∀ t : ℝ,
      HasDerivAt negLogDiff
        ((ProbabilityTheory.millsRatio (t + δ))⁻¹ - (ProbabilityTheory.millsRatio t)⁻¹) t := by
    intro t
    have hq1 : HasDerivAt (fun u : ℝ ↦ ProbabilityTheory.gaussianQ u)
        (-ProbabilityTheory.gaussianPDFReal 0 1 t) t :=
      ProbabilityTheory.hasDerivAt_gaussianQ t
    have hq2 : HasDerivAt (fun u : ℝ ↦ ProbabilityTheory.gaussianQ (u + δ))
        (-ProbabilityTheory.gaussianPDFReal 0 1 (t + δ) * 1) t :=
      (ProbabilityTheory.hasDerivAt_gaussianQ (t + δ)).comp t ((hasDerivAt_id t).add_const δ)
    refine ((hq1.log (ProbabilityTheory.gaussianQ_pos t).ne').sub
      (hq2.log (ProbabilityTheory.gaussianQ_pos (t + δ)).ne')).congr_deriv ?_
    rw [ProbabilityTheory.millsRatio_def, ProbabilityTheory.millsRatio_def, inv_div, inv_div]
    ring
  have hmono : StrictMono negLogDiff := by
    refine strictMono_of_hasDerivAt_pos hderiv fun t ↦ sub_pos.mpr ?_
    exact inv_strictAnti₀ (ProbabilityTheory.millsRatio_pos (t + δ))
      (ProbabilityTheory.strictAnti_millsRatio (lt_add_of_pos_right t hδ_pos))
  have hneg_lt : negLogDiff (-x) < negLogDiff x := hmono (by linarith)
  have hqx_add : x + δ = (1 + t₁) / σ := by dsimp [x, δ]; ring
  have hqnegx_add : -x + δ = -((1 - t₁) / σ) := by dsimp [x, δ]; ring
  have hneg_eq : negLogDiff (-x) = Real.log (1 - b) - Real.log (1 - a) := by
    dsimp [negLogDiff, a, b]
    rw [hqnegx_add, show (-x : ℝ) = -(1 / σ) from rfl]
    simp_rw [ProbabilityTheory.gaussianQ_neg]
  have hpos_eq : negLogDiff x = Real.log b - Real.log c := by
    dsimp [negLogDiff, b, c]
    rw [hqx_add, show x = 1 / σ by rfl]
  rw [hneg_eq, hpos_eq, ← Real.log_div (sub_pos.mpr hb1).ne' (sub_pos.mpr ha1).ne',
    ← Real.log_div hb0.ne' hc0.ne'] at hneg_lt
  have hratio : (1 - b) / (1 - a) < b / c := by
    have hexp := Real.exp_lt_exp.mpr hneg_lt
    rwa [Real.exp_log (div_pos (sub_pos.mpr hb1) (sub_pos.mpr ha1)),
      Real.exp_log (div_pos hb0 hc0)] at hexp
  have hcross : (1 - b) * c < b * (1 - a) :=
    (div_lt_div_iff₀ (sub_pos.mpr ha1) hc0).mp hratio
  have hlt₁ : condErrorProbGivenReliable t₁ σ < bitErrorProb σ := by
    rw [condErrorProbGivenReliable_def, reliableErrorJointProb_def, bitErrorProb_def,
      div_lt_iff₀ hpr]
    change c < b * (1 - (a - c))
    linear_combination hcross
  have hlt₂ : bitErrorProb σ < condErrorProbGivenUnreliable t₁ σ := by
    have htot := condErrorProb_total_probability ht₁ hσ
    have hpu_add_pr : unreliableProb t₁ σ + reliableProb t₁ σ = 1 :=
      unreliableProb_add_reliableProb t₁ σ
    have hpr_mul : condErrorProbGivenReliable t₁ σ * reliableProb t₁ σ <
        bitErrorProb σ * reliableProb t₁ σ :=
      mul_lt_mul_of_pos_right hlt₁ hpr
    have hpu_mul : bitErrorProb σ * unreliableProb t₁ σ <
        condErrorProbGivenUnreliable t₁ σ * unreliableProb t₁ σ := by
      have hdecomp : bitErrorProb σ * unreliableProb t₁ σ + bitErrorProb σ * reliableProb t₁ σ =
          bitErrorProb σ := by
        linear_combination bitErrorProb σ * hpu_add_pr
      linarith
    exact lt_of_mul_lt_mul_right hpu_mul hpu.le
  exact ⟨hlt₁, hlt₂⟩

end

end Papers.arxiv_2603_02031

end
