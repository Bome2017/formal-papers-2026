module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishant Garg, "Engineering Practical
   Succinct Bit Vectors: A Space-Time Pareto Analysis on Apple Silicon ARM64 Cores",
   arXiv:2605.25528, https://arxiv.org/abs/2605.25528. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2605_25528.Basic
public import Papers.arxiv_2605_25528.TwoLevelBitVec
public import Papers.arxiv_2605_25528.RRRBlockCoding
public import Papers.arxiv_2605_25528.RRRBitVec

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Binomial Offset Space Model, Entropy Bounds, and Select Window Analysis

Formalization of the probabilistic and information-theoretic models from Sections 3.3.1, 5.2, and
5.3 of Ishant Garg, *"Engineering Practical Succinct Bit Vectors: A Space-Time Pareto Analysis on
Apple Silicon ARM64 Cores"* (`arXiv:2605.25528`).

## Main definitions

* `Papers.arxiv_2605_25528.classProb`: binomial class probability `C(b, c) p^c (1 - p)^{b - c}`
  (Equation (5), `main.tex:118`).
* `Papers.arxiv_2605_25528.expectedOffsetWidth` / `Papers.arxiv_2605_25528.expectedOffsetBpe`:
  expected RRR offset space `E[W](p)` in bits per 15-bit block and bits per element
  (Equation (6), `main.tex:122`).
* `Papers.arxiv_2605_25528.binaryEntropyBits`: base-2 binary entropy `H₂(p)` built on Mathlib's
  `Real.binEntropy`.
* `Papers.arxiv_2605_25528.expectedCandidateSuperblocks`: density-dependent expected candidate
  superblock window `R / (240 d)` (Equation (10), `main.tex:309`).
* `Papers.arxiv_2605_25528.selectSampleBpe` / `Papers.arxiv_2605_25528.expectedTotalRRRBpe`:
  component and total `RRRBitVec` expected space footprint (Table 3, `main.tex:247-266`).

## Main results

* `Papers.arxiv_2605_25528.bernoulliAverage_weight_eq` and
  `Papers.arxiv_2605_25528.classProb_eq_binomial_measure`: derivation of Equation (5) from i.i.d.
  Bernoulli(`p`) bit strings (`Cslib.BitString.bernoulliAverage`) and equivalence with Mathlib's
  `ProbabilityTheory.binomial`.
* `Papers.arxiv_2605_25528.bernoulliAverage_rrrOffsetWidth`: derivation of Equation (6) from
  i.i.d. Bernoulli(`p`) 15-bit blocks.
* `Papers.arxiv_2605_25528.expectedOffsetWidth_one_sub`,
  `Papers.arxiv_2605_25528.expectedOffsetWidth_strictMonoOn`,
  `Papers.arxiv_2605_25528.expectedOffsetWidth_strictAntiOn`, and
  `Papers.arxiv_2605_25528.expectedOffsetWidth_lt_half_of_ne`: exact symmetry around `p = 1/2`,
  bell-curve unimodality, and unique global maximum at `p = 1/2` (§3.3.1, §5.2).
* `Papers.arxiv_2605_25528.expectedOffsetWidth_half`,
  `Papers.arxiv_2605_25528.expectedOffsetWidth_half_bounds`,
  `Papers.arxiv_2605_25528.expectedOffsetWidth_one_percent_bounds`, and
  `Papers.arxiv_2605_25528.expectedOffsetBpe_ten_percent_bounds`: exact rational and numerical
  verification matching §3.3.1 and Table 3.
* `Papers.arxiv_2605_25528.expectedOffsetWidth_le_binEntropy_add`: zeroth-order entropy bound
  `E[W](p) ≤ 15 H₂(p) + (1 - (1 - p)^15 - p^15)`.
* `Papers.arxiv_2605_25528.expectedCandidateSuperblocks_rrr`,
  `Papers.arxiv_2605_25528.expected_superblock_ones`, and
  `Papers.arxiv_2605_25528.candidateSuperblocks_deterministic_bound`: Equation (10) analysis and
  sub-bit footprint verification (`rrr_sub_bit_footprint_extreme_densities`).
-/

public section

namespace Papers.arxiv_2605_25528

open Cslib

/-! ### Equation (5): Binomial Class Distribution on i.i.d. Bernoulli(`p`) Blocks -/

/-- Binomial probability that a `b`-bit i.i.d. Bernoulli(`p`) block falls in class `c`
(Equation (5), `main.tex:118`): `P(C = c) = C(b, c) * p^c * (1 - p)^{b - c}`. -/
def classProb (b c : ℕ) (p : ℝ) : ℝ :=
  (Nat.choose b c : ℝ) * p ^ c * (1 - p) ^ (b - c)

/-- **Equation (5)** derived from i.i.d. Bernoulli(`p`) bit strings via upstream
`Cslib.BitString.bernoulliAverage`: the probability of weight `c` equals `classProb b c p`. -/
theorem bernoulliAverage_weight_eq (b c : ℕ) (p : ℝ) :
    BitString.bernoulliAverage p
        (fun x : BitString b ↦ if BitString.weight x = c then (1 : ℝ) else 0) =
      classProb b c p := by
  unfold BitString.bernoulliAverage classProb
  have hfilter :
      (∑ x : BitString b,
          BitString.bernoulliWeight p x * (if BitString.weight x = c then (1 : ℝ) else 0)) =
        ∑ x ∈ BitString.weightLayer b c, BitString.bernoulliWeight p x := by
    have hite :
        (∑ x : BitString b,
            BitString.bernoulliWeight p x * (if BitString.weight x = c then (1 : ℝ) else 0)) =
          ∑ x : BitString b,
            if BitString.weight x = c then BitString.bernoulliWeight p x else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp
    rw [hite, ← Finset.sum_filter]
    rfl
  rw [hfilter]
  have hconst :
      (∑ x ∈ BitString.weightLayer b c, BitString.bernoulliWeight p x) =
        ∑ _x ∈ BitString.weightLayer b c, p ^ c * (1 - p) ^ (b - c) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hw : BitString.weight x = c := BitString.mem_weightLayer.mp hx
    rw [BitString.bernoulliWeight_eq_pow_mul_pow, Fintype.card_fin, hw]
  rw [hconst, Finset.sum_const, BitString.card_weightLayer, nsmul_eq_mul, mul_assoc]

/-- Exact equivalence between `classProb` and Mathlib's `ProbabilityTheory.binomial` measure. -/
theorem classProb_eq_binomial_measure (b c : ℕ) (p : unitInterval) :
    classProb b c (p : ℝ) = (ProbabilityTheory.binomial b p).real {c} := by
  rw [ProbabilityTheory.binomial_real_singleton, classProb]

/-- Non-negativity of `classProb` on `p ∈ [0, 1]`. -/
theorem classProb_nonneg (b c : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ classProb b c p := by
  unfold classProb
  have : 0 ≤ 1 - p := by linarith
  positivity

/-- The binomial class probabilities sum to `1`. -/
theorem sum_classProb_eq_one (b : ℕ) (p : ℝ) :
    ∑ c ∈ Finset.range (b + 1), classProb b c p = 1 := by
  have h := add_pow p (1 - p) b
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  unfold classProb
  ring

/-- Symmetry of the binomial class distribution: `classProb b (b - c) (1 - p) = classProb b c p`.
-/
theorem classProb_symm {b c : ℕ} (hcb : c ≤ b) (p : ℝ) :
    classProb b (b - c) (1 - p) = classProb b c p := by
  unfold classProb
  rw [Nat.choose_symm hcb, Nat.sub_sub_self hcb, sub_sub_cancel]
  ring

/-- Expectation of any class-dependent function `g (weight x)` under i.i.d. Bernoulli(`p`) bits
equals the binomial weighted sum `∑ c ≤ b, classProb b c p * g c`. -/
theorem bernoulliAverage_comp_weight (b : ℕ) (p : ℝ) (g : ℕ → ℝ) :
    BitString.bernoulliAverage p (fun x : BitString b ↦ g (BitString.weight x)) =
      ∑ c ∈ Finset.range (b + 1), classProb b c p * g c := by
  have hdecomp : ∀ x : BitString b,
      g (BitString.weight x) =
        ∑ c ∈ Finset.range (b + 1),
          g c * (if BitString.weight x = c then (1 : ℝ) else 0) := by
    intro x
    rw [Finset.sum_eq_single (BitString.weight x)]
    · simp
    · intro c _ hne
      simp [hne.symm]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (BitString.weight_le_length x)))).elim
  calc BitString.bernoulliAverage p (fun x : BitString b ↦ g (BitString.weight x))
      = BitString.bernoulliAverage p (fun x : BitString b ↦
          ∑ c ∈ Finset.range (b + 1), g c * (if BitString.weight x = c then (1 : ℝ) else 0)) := by
        congr 1
        funext x
        exact hdecomp x
    _ = ∑ c ∈ Finset.range (b + 1),
          g c * BitString.bernoulliAverage p
            (fun x : BitString b ↦ if BitString.weight x = c then (1 : ℝ) else 0) := by
        rw [BitString.bernoulliAverage_sum]
        refine Finset.sum_congr rfl fun c _ ↦ BitString.bernoulliAverage_const_mul p (g c) _
    _ = ∑ c ∈ Finset.range (b + 1), classProb b c p * g c := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [bernoulliAverage_weight_eq, mul_comm]

/-- Expected Hamming weight of an i.i.d. Bernoulli(`p`) `b`-bit block is `b * p`. -/
theorem bernoulliAverage_weight_nat (b : ℕ) (p : ℝ) :
    BitString.bernoulliAverage p (fun x : BitString b ↦ (BitString.weight x : ℝ)) =
      (b : ℝ) * p := by
  have hsum : ∀ x : BitString b,
      (BitString.weight x : ℝ) = ∑ i : Fin b, if x i then (1 : ℝ) else 0 := by
    intro x
    rw [BitString.weight_eq_sum_toNat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases x i <;> simp
  calc BitString.bernoulliAverage p (fun x : BitString b ↦ (BitString.weight x : ℝ))
      = BitString.bernoulliAverage p (fun x : BitString b ↦
          ∑ i : Fin b, if x i then (1 : ℝ) else 0) := by
        congr 1; funext x; exact hsum x
    _ = ∑ i : Fin b, BitString.bernoulliAverage p (fun x : BitString b ↦ if x i then 1 else 0) :=
        BitString.bernoulliAverage_sum Finset.univ p _
    _ = ∑ _i : Fin b, p := Finset.sum_congr rfl fun i _ ↦ BitString.bernoulliAverage_coordinate p i
    _ = (b : ℝ) * p := by simp

/-- Mean of the binomial distribution: `∑ c ≤ b, classProb b c p * c = b * p`. -/
theorem sum_classProb_mul_eq (b : ℕ) (p : ℝ) :
    ∑ c ∈ Finset.range (b + 1), classProb b c p * (c : ℝ) = (b : ℝ) * p := by
  rw [← bernoulliAverage_comp_weight b p (fun c ↦ (c : ℝ)), bernoulliAverage_weight_nat]

/-! ### Equation (6): Expected RRR Offset Space `E[W](p)`, Symmetry, and Bell-Curve Unimodality -/

/-- **Equation (6)** (`main.tex:122`): expected offset space `E[W](p)` in bits per 15-bit block
under i.i.d. Bernoulli(`p`) bits. -/
def expectedOffsetWidth (p : ℝ) : ℝ :=
  ∑ c ∈ Finset.range 16, classProb 15 c p * (rrrOffsetWidth15 c : ℝ)

/-- Expected offset space per bit (bits per element, bpe): `E[W](p) / 15` (`main.tex:124`,
Table 3). -/
noncomputable def expectedOffsetBpe (p : ℝ) : ℝ :=
  expectedOffsetWidth p / 15

/-- **Equation (6)** derived from i.i.d. Bernoulli(`p`) 15-bit blocks via
`Cslib.BitString.bernoulliAverage`. -/
theorem bernoulliAverage_rrrOffsetWidth (p : ℝ) :
    BitString.bernoulliAverage p
        (fun x : BitString 15 ↦ (rrrOffsetWidth15 (BitString.weight x) : ℝ)) =
      expectedOffsetWidth p :=
  bernoulliAverage_comp_weight 15 p (fun c ↦ (rrrOffsetWidth15 c : ℝ))

/-- Exact symmetry of `E[W](p)` around `p = 1/2` (`main.tex:124`): `E[W](1 - p) = E[W](p)`. -/
theorem expectedOffsetWidth_one_sub (p : ℝ) :
    expectedOffsetWidth (1 - p) = expectedOffsetWidth p := by
  rw [← bernoulliAverage_rrrOffsetWidth, BitString.bernoulliAverage_one_sub,
    ← bernoulliAverage_rrrOffsetWidth]
  congr 1
  funext x
  have hw : BitString.weight (fun i ↦ !x i) = 15 - BitString.weight x := by
    simpa [Fintype.card_fin] using BitString.weight_not x
  rw [hw]
  have hle : BitString.weight x ≤ rrrBlockSize := by
    rw [rrrBlockSize_eq]
    exact BitString.weight_le_length x
  have hsym := rrrOffsetWidth15_symm hle
  rw [rrrBlockSize_eq] at hsym
  rw [hsym]

/-- Reflection symmetry around `p = 1/2`: `E[W](1/2 + δ) = E[W](1/2 - δ)` (`main.tex:124`). -/
theorem expectedOffsetWidth_symm_half (δ : ℝ) :
    expectedOffsetWidth (1 / 2 + δ) = expectedOffsetWidth (1 / 2 - δ) := by
  have h := expectedOffsetWidth_one_sub (1 / 2 - δ)
  have heq : (1 : ℝ) - (1 / 2 - δ) = 1 / 2 + δ := by ring
  rwa [heq] at h

/-- Boundary vanishing (`main.tex:124`): `E[W](0) = 0` and `E[W](1) = 0`. -/
theorem expectedOffsetWidth_zero_and_one :
    expectedOffsetWidth 0 = 0 ∧ expectedOffsetWidth 1 = 0 := by
  have h0 : expectedOffsetWidth 0 = 0 := by
    rw [← bernoulliAverage_rrrOffsetWidth, BitString.bernoulliAverage_zero]
    have hw : BitString.weight (fun _ : Fin 15 ↦ false) = 0 := by
      simp [BitString.weight_eq_sum_toNat]
    rw [hw, rrrOffsetWidth15_boundaries_and_peaks.1]
    simp
  have h1 : expectedOffsetWidth 1 = 0 := by
    have hs := expectedOffsetWidth_one_sub 0
    norm_num at hs
    rw [hs, h0]
  exact ⟨h0, h1⟩

/-- Closed-form Bernstein derivative of `expectedOffsetWidth`, pairing symmetric forward differences
`W(c + 1) - W(c)` for `c = 0, ..., 6`. -/
def expectedOffsetWidthDeriv (p : ℝ) : ℝ :=
  15 * ∑ c ∈ Finset.range 7,
    (Nat.choose 14 c : ℝ) * ((rrrOffsetWidth15 (c + 1) : ℝ) - (rrrOffsetWidth15 c : ℝ)) *
      (p * (1 - p)) ^ c * ((1 - p) ^ (14 - 2 * c) - p ^ (14 - 2 * c))

private theorem rrrOffsetWidth15_vals_aux :
    rrrOffsetWidth15 0 = 0 ∧ rrrOffsetWidth15 1 = 4 ∧ rrrOffsetWidth15 2 = 7 ∧
    rrrOffsetWidth15 3 = 9 ∧ rrrOffsetWidth15 4 = 11 ∧ rrrOffsetWidth15 5 = 12 ∧
    rrrOffsetWidth15 6 = 13 ∧ rrrOffsetWidth15 7 = 13 ∧ rrrOffsetWidth15 8 = 13 ∧
    rrrOffsetWidth15 9 = 13 ∧ rrrOffsetWidth15 10 = 12 ∧ rrrOffsetWidth15 11 = 11 ∧
    rrrOffsetWidth15 12 = 9 ∧ rrrOffsetWidth15 13 = 7 ∧ rrrOffsetWidth15 14 = 4 ∧
    rrrOffsetWidth15 15 = 0 := by
  have hget : ∀ k : Fin 16,
      some (rrrOffsetWidth15 k.val) =
        ([0, 4, 7, 9, 11, 12, 13, 13, 13, 13, 12, 11, 9, 7, 4, 0] : List ℕ)[k.val]? := by
    intro k
    have h := congrArg (·[k.val]?) rrrOffsetWidth15_table
    simpa only [List.getElem?_ofFn, k.isLt, ↓reduceDIte] using h
  refine ⟨Option.some.inj (hget 0), Option.some.inj (hget 1), Option.some.inj (hget 2),
    Option.some.inj (hget 3), Option.some.inj (hget 4), Option.some.inj (hget 5),
    Option.some.inj (hget 6), Option.some.inj (hget 7), Option.some.inj (hget 8),
    Option.some.inj (hget 9), Option.some.inj (hget 10), Option.some.inj (hget 11),
    Option.some.inj (hget 12), Option.some.inj (hget 13), Option.some.inj (hget 14),
    Option.some.inj (hget 15)⟩

private theorem expectedOffsetWidth_poly (p : ℝ) :
    expectedOffsetWidth p =
      60 * p * (1 - p) ^ 14 +
      735 * p ^ 2 * (1 - p) ^ 13 +
      4095 * p ^ 3 * (1 - p) ^ 12 +
      15015 * p ^ 4 * (1 - p) ^ 11 +
      36036 * p ^ 5 * (1 - p) ^ 10 +
      65065 * p ^ 6 * (1 - p) ^ 9 +
      83655 * p ^ 7 * (1 - p) ^ 8 +
      83655 * p ^ 8 * (1 - p) ^ 7 +
      65065 * p ^ 9 * (1 - p) ^ 6 +
      36036 * p ^ 10 * (1 - p) ^ 5 +
      15015 * p ^ 11 * (1 - p) ^ 4 +
      4095 * p ^ 12 * (1 - p) ^ 3 +
      735 * p ^ 13 * (1 - p) ^ 2 +
      60 * p ^ 14 * (1 - p) := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15⟩ :=
    rrrOffsetWidth15_vals_aux
  unfold expectedOffsetWidth classProb
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15]
  norm_num [Nat.choose]
  ring

private theorem hasDerivAt_term (a b : ℕ) (k p : ℝ) :
    HasDerivAt (fun x : ℝ ↦ k * x ^ a * (1 - x) ^ b)
      (k * ((a : ℝ) * p ^ (a - 1) * (1 - p) ^ b -
        p ^ a * ((b : ℝ) * (1 - p) ^ (b - 1)))) p := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ a) ((a : ℝ) * p ^ (a - 1)) p := hasDerivAt_pow a p
  have h2 := (hasDerivAt_pow b (1 - p)).comp p ((hasDerivAt_id p).const_sub (1 : ℝ))
  have hprod := (h1.const_mul k).mul h2
  convert hprod using 1
  · funext x; rfl
  · dsimp only [Function.comp_apply]; ring

/-- Exact derivative of `expectedOffsetWidth` at every `p : ℝ`. -/
theorem hasDerivAt_expectedOffsetWidth (p : ℝ) :
    HasDerivAt expectedOffsetWidth (expectedOffsetWidthDeriv p) p := by
  have hfun : expectedOffsetWidth = fun x : ℝ ↦
      60 * x ^ 1 * (1 - x) ^ 14 +
      735 * x ^ 2 * (1 - x) ^ 13 +
      4095 * x ^ 3 * (1 - x) ^ 12 +
      15015 * x ^ 4 * (1 - x) ^ 11 +
      36036 * x ^ 5 * (1 - x) ^ 10 +
      65065 * x ^ 6 * (1 - x) ^ 9 +
      83655 * x ^ 7 * (1 - x) ^ 8 +
      83655 * x ^ 8 * (1 - x) ^ 7 +
      65065 * x ^ 9 * (1 - x) ^ 6 +
      36036 * x ^ 10 * (1 - x) ^ 5 +
      15015 * x ^ 11 * (1 - x) ^ 4 +
      4095 * x ^ 12 * (1 - x) ^ 3 +
      735 * x ^ 13 * (1 - x) ^ 2 +
      60 * x ^ 14 * (1 - x) ^ 1 := by
    funext x
    rw [expectedOffsetWidth_poly]
    ring
  rw [hfun]
  have hd :=
    ((((((((((((
      (hasDerivAt_term 1 14 60 p).add (hasDerivAt_term 2 13 735 p)).add
      (hasDerivAt_term 3 12 4095 p)).add
      (hasDerivAt_term 4 11 15015 p)).add
      (hasDerivAt_term 5 10 36036 p)).add
      (hasDerivAt_term 6 9 65065 p)).add
      (hasDerivAt_term 7 8 83655 p)).add
      (hasDerivAt_term 8 7 83655 p)).add
      (hasDerivAt_term 9 6 65065 p)).add
      (hasDerivAt_term 10 5 36036 p)).add
      (hasDerivAt_term 11 4 15015 p)).add
      (hasDerivAt_term 12 3 4095 p)).add
      (hasDerivAt_term 13 2 735 p)).add
      (hasDerivAt_term 14 1 60 p)
  convert hd using 1
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, _, _, _, _, _, _, _, _⟩ := rrrOffsetWidth15_vals_aux
  unfold expectedOffsetWidthDeriv
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    w0, w1, w2, w3, w4, w5, w6, w7]
  norm_num [Nat.choose]
  ring

/-- `expectedOffsetWidth` is continuous everywhere on `ℝ`. -/
theorem continuous_expectedOffsetWidth : Continuous expectedOffsetWidth :=
  continuous_iff_continuousAt.mpr fun p ↦ (hasDerivAt_expectedOffsetWidth p).continuousAt

/-- The derivative of `expectedOffsetWidth` is strictly positive on `(0, 1 / 2)`. -/
theorem expectedOffsetWidthDeriv_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    0 < expectedOffsetWidthDeriv p := by
  unfold expectedOffsetWidthDeriv
  have hlt : p < 1 - p := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hsum_pos :
      0 < ∑ c ∈ Finset.range 7,
        (Nat.choose 14 c : ℝ) * ((rrrOffsetWidth15 (c + 1) : ℝ) - (rrrOffsetWidth15 c : ℝ)) *
          (p * (1 - p)) ^ c * ((1 - p) ^ (14 - 2 * c) - p ^ (14 - 2 * c)) := by
    refine Finset.sum_pos' (fun c hc ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    · have hc7 : c < 7 := Finset.mem_range.mp hc
      have hdiff : 0 ≤ (rrrOffsetWidth15 (c + 1) : ℝ) - (rrrOffsetWidth15 c : ℝ) := by
        have hm := rrrOffsetWidth15_mono_le_seven hc7
        have hcast : (rrrOffsetWidth15 c : ℝ) ≤ (rrrOffsetWidth15 (c + 1) : ℝ) := by
          exact_mod_cast hm
        linarith
      have hpow_diff : 0 ≤ (1 - p) ^ (14 - 2 * c) - p ^ (14 - 2 * c) := by
        have hle : p ^ (14 - 2 * c) ≤ (1 - p) ^ (14 - 2 * c) :=
          pow_le_pow_left₀ (le_of_lt hp0) (le_of_lt hlt) _
        linarith
      positivity
    · obtain ⟨w0, w1, _⟩ := rrrOffsetWidth15_vals_aux
      simp only [Nat.choose_zero_right, Nat.cast_one, w1, w0, Nat.cast_zero, sub_zero,
        pow_zero, mul_one, mul_zero, Nat.sub_zero, one_mul, Nat.cast_ofNat]
      have hpow_lt : p ^ 14 < (1 - p) ^ 14 := pow_lt_pow_left₀ hlt (le_of_lt hp0) (by omega)
      linarith
  linarith

/-- Bell-curve left ascent (`main.tex:124, 243`): `E[W](p)` is strictly increasing on `[0, 1/2]`.
-/
theorem expectedOffsetWidth_strictMonoOn :
    StrictMonoOn expectedOffsetWidth (Set.Icc 0 (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
    continuous_expectedOffsetWidth.continuousOn fun p hp ↦ ?_
  rw [interior_Icc] at hp
  rw [(hasDerivAt_expectedOffsetWidth p).deriv]
  exact expectedOffsetWidthDeriv_pos hp.1 hp.2

/-- Bell-curve right descent (`main.tex:124, 243`): `E[W](p)` is strictly decreasing on `[1/2, 1]`.
-/
theorem expectedOffsetWidth_strictAntiOn :
    StrictAntiOn expectedOffsetWidth (Set.Icc (1 / 2) 1) := by
  intro a ha b hb hab
  have ha' : 1 - b ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hb' : 1 - a ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hlt := expectedOffsetWidth_strictMonoOn ha' hb' (by linarith)
  rwa [expectedOffsetWidth_one_sub, expectedOffsetWidth_one_sub] at hlt

/-- **Bell-Curve Global Maximum** (`main.tex:124, 243`): on `[0, 1]`, `E[W](p)` is bounded above
by its uniform-density peak `E[W](1/2)`, with strict inequality for every `p ≠ 1/2`. -/
theorem expectedOffsetWidth_le_half {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expectedOffsetWidth p ≤ expectedOffsetWidth (1 / 2) := by
  rcases le_total p (1 / 2) with hle | hge
  · exact expectedOffsetWidth_strictMonoOn.monotoneOn ⟨hp0, hle⟩ ⟨by norm_num, le_rfl⟩ hle
  · exact expectedOffsetWidth_strictAntiOn.antitoneOn ⟨le_rfl, by norm_num⟩ ⟨hge, hp1⟩ hge

/-- Strict global maximum at `p = 1/2`: every `p ∈ [0, 1]` with `p ≠ 1/2` satisfies
`E[W](p) < E[W](1/2)`. -/
theorem expectedOffsetWidth_lt_half_of_ne {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hne : p ≠ 1 / 2) :
    expectedOffsetWidth p < expectedOffsetWidth (1 / 2) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact expectedOffsetWidth_strictMonoOn ⟨hp0, le_of_lt hlt⟩ ⟨by norm_num, le_rfl⟩ hlt
  · exact expectedOffsetWidth_strictAntiOn ⟨le_rfl, by norm_num⟩ ⟨le_of_lt hgt, hp1⟩ hgt

/-! ### Exact Rational Evaluations Matching §3.3.1 (L124) and Table 3 (L258-262) -/

/-- Exact rational peak value at uniform density `p = 1/2`: `E[W](1/2) = 204661 / 16384`
(`= 12.491516...` bits/block, `0.832767...` bpe; `main.tex:124, 260`). -/
theorem expectedOffsetWidth_half : expectedOffsetWidth (1 / 2) = 204661 / 16384 := by
  rw [expectedOffsetWidth_poly]
  norm_num

/-- Numerical verification at `p = 1/2` matching `≈ 12.49` bits/block and `0.8328` bpe
(`main.tex:124, 260`). -/
theorem expectedOffsetWidth_half_bounds :
    12.49 < expectedOffsetWidth (1 / 2) ∧ expectedOffsetWidth (1 / 2) < 12.50 ∧
      0.8327 < expectedOffsetBpe (1 / 2) ∧ expectedOffsetBpe (1 / 2) < 0.8328 := by
  unfold expectedOffsetBpe
  rw [expectedOffsetWidth_half]
  norm_num

/-- Numerical verification at extreme densities `p = 1%` and `p = 99%` matching `≈ 0.59`
bits/block and `0.0393` bpe (`main.tex:124, 258, 262`). -/
theorem expectedOffsetWidth_one_percent_bounds :
    0.589 < expectedOffsetWidth (1 / 100) ∧ expectedOffsetWidth (1 / 100) < 0.590 ∧
      0.0393 < expectedOffsetBpe (1 / 100) ∧ expectedOffsetBpe (1 / 100) < 0.0394 ∧
      expectedOffsetBpe (99 / 100) = expectedOffsetBpe (1 / 100) := by
  have hsym : expectedOffsetBpe (99 / 100) = expectedOffsetBpe (1 / 100) := by
    unfold expectedOffsetBpe
    have h1 : (99 / 100 : ℝ) = 1 - 1 / 100 := by norm_num
    rw [h1, expectedOffsetWidth_one_sub]
  refine ⟨?_, ?_, ?_, ?_, hsym⟩
  · rw [expectedOffsetWidth_poly]; norm_num
  · rw [expectedOffsetWidth_poly]; norm_num
  · unfold expectedOffsetBpe; rw [expectedOffsetWidth_poly]; norm_num
  · unfold expectedOffsetBpe; rw [expectedOffsetWidth_poly]; norm_num

/-- Numerical verification at `p = 10%` and `p = 90%` matching `0.3349` bpe in Table 3
(`main.tex:259, 261`). -/
theorem expectedOffsetBpe_ten_percent_bounds :
    0.3349 < expectedOffsetBpe (1 / 10) ∧ expectedOffsetBpe (1 / 10) < 0.3350 ∧
      expectedOffsetBpe (9 / 10) = expectedOffsetBpe (1 / 10) := by
  have hsym : expectedOffsetBpe (9 / 10) = expectedOffsetBpe (1 / 10) := by
    unfold expectedOffsetBpe
    have h1 : (9 / 10 : ℝ) = 1 - 1 / 10 := by norm_num
    rw [h1, expectedOffsetWidth_one_sub]
  refine ⟨?_, ?_, hsym⟩ <;>
    · unfold expectedOffsetBpe
      rw [expectedOffsetWidth_poly]
      norm_num

/-! ### Zeroth-Order Binary Entropy Bound (§1 L58, §3.3.1, §5.2 L247) -/

/-- Base-2 binary entropy `H₂(p) = (-p log p - (1 - p) log(1 - p)) / log 2` built directly on
Mathlib's `Real.binEntropy`. -/
noncomputable def binaryEntropyBits (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- Expected exact information content `H(X | C) = ∑ c, P(C = c) log₂ C(15, c)` of the RRR offset
field. -/
noncomputable def expectedLogChoose (p : ℝ) : ℝ :=
  ∑ c ∈ Finset.range 16, classProb 15 c p * Real.logb 2 (Nat.choose 15 c : ℝ)

/-- Information-theoretic upper bound: the conditional offset entropy `H(X | C)` never exceeds
`15 * H₂(p)` for any `p ∈ [0, 1]` (with gap equal to the class entropy `H(C) ≥ 0`). -/
theorem expectedLogChoose_le_binEntropy {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expectedLogChoose p ≤ 15 * binaryEntropyBits p := by
  by_cases h0 : p = 0
  · subst h0
    unfold expectedLogChoose binaryEntropyBits classProb
    rw [Real.binEntropy_zero]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.choose]
  by_cases h1 : p = 1
  · subst h1
    unfold expectedLogChoose binaryEntropyBits classProb
    rw [Real.binEntropy_one]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.choose]
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
  have h1p_pos : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 h1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm_nonneg : ∀ c ∈ Finset.range 16,
      0 ≤ -classProb 15 c p * Real.logb 2 (classProb 15 c p) := by
    intro c hc
    have hcb : c ≤ 15 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
    have hcp_pos : 0 < classProb 15 c p := by
      unfold classProb
      have hch : (0 : ℝ) < (Nat.choose 15 c : ℝ) := by
        exact_mod_cast Nat.choose_pos hcb
      positivity
    have hcp_le_one : classProb 15 c p ≤ 1 := by
      rw [← sum_classProb_eq_one 15 p]
      exact Finset.single_le_sum (fun k _ ↦ classProb_nonneg 15 k hp0 hp1) hc
    have hlog_nonpos : Real.logb 2 (classProb 15 c p) ≤ 0 :=
      Real.logb_nonpos (by norm_num) (le_of_lt hcp_pos) hcp_le_one
    nlinarith
  have hH_nonneg :
      0 ≤ ∑ c ∈ Finset.range 16, -classProb 15 c p * Real.logb 2 (classProb 15 c p) :=
    Finset.sum_nonneg hterm_nonneg
  have hdecomp :
      (∑ c ∈ Finset.range 16, -classProb 15 c p * Real.logb 2 (classProb 15 c p)) =
        15 * binaryEntropyBits p - expectedLogChoose p := by
    have hlog_expand : ∀ c ∈ Finset.range 16,
        -classProb 15 c p * Real.logb 2 (classProb 15 c p) =
          -classProb 15 c p * Real.logb 2 (Nat.choose 15 c : ℝ) -
            (classProb 15 c p * (c : ℝ)) * Real.logb 2 p -
            (classProb 15 c p * ((15 - c : ℕ) : ℝ)) * Real.logb 2 (1 - p) := by
      intro c hc
      have hcb : c ≤ 15 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
      have hch_ne : (Nat.choose 15 c : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos hcb).ne'
      have hpc_ne : p ^ c ≠ 0 := pow_ne_zero c hp_pos.ne'
      have hq_ne : (1 - p) ^ (15 - c) ≠ 0 := pow_ne_zero (15 - c) h1p_pos.ne'
      unfold classProb
      rw [Real.logb_mul (mul_ne_zero hch_ne hpc_ne) hq_ne,
        Real.logb_mul hch_ne hpc_ne, Real.logb_pow, Real.logb_pow]
      ring
    rw [Finset.sum_congr rfl hlog_expand, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul]
    have hmean1 : ∑ c ∈ Finset.range 16, classProb 15 c p * (c : ℝ) = 15 * p := by
      simpa using sum_classProb_mul_eq 15 p
    have hmean0 :
        ∑ c ∈ Finset.range 16, classProb 15 c p * ((15 - c : ℕ) : ℝ) = 15 * (1 - p) := by
      have hsub : ∀ c ∈ Finset.range 16,
          classProb 15 c p * ((15 - c : ℕ) : ℝ) =
            15 * classProb 15 c p - classProb 15 c p * (c : ℝ) := by
        intro c hc
        have hcb : c ≤ 15 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
        rw [Nat.cast_sub hcb]
        norm_num
        ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_classProb_eq_one, hmean1]
      ring
    have hneg_log :
        (∑ c ∈ Finset.range 16, -classProb 15 c p * Real.logb 2 (Nat.choose 15 c : ℝ)) =
          -expectedLogChoose p := by
      unfold expectedLogChoose
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hneg_log, hmean1, hmean0]
    unfold binaryEntropyBits
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
      Real.logb, Real.logb]
    field_simp [hlog2_pos.ne']
    ring
  linarith

/-- Lower bound: the integer-rounded offset width satisfies `H(X | C) ≤ E[W](p)`. -/
theorem expectedLogChoose_le_expectedOffsetWidth {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expectedLogChoose p ≤ expectedOffsetWidth p := by
  unfold expectedLogChoose expectedOffsetWidth
  refine Finset.sum_le_sum fun c hc ↦ ?_
  have hcb : c ≤ 15 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
  have hle : Real.logb 2 (Nat.choose 15 c : ℝ) ≤ (rrrOffsetWidth15 c : ℝ) := by
    have hceil := rrrOffsetWidth15_eq_ceil_logb hcb
    have h1 : Real.logb 2 (Nat.choose 15 c : ℝ) ≤ ((⌈Real.logb 2 (Nat.choose 15 c : ℝ)⌉ : ℤ) : ℝ) :=
      Int.le_ceil _
    have h2 : ((⌈Real.logb 2 (Nat.choose 15 c : ℝ)⌉ : ℤ) : ℝ) = (rrrOffsetWidth15 c : ℝ) := by
      exact_mod_cast hceil.symm
    linarith
  exact mul_le_mul_of_nonneg_left hle (classProb_nonneg 15 c hp0 hp1)

/-- Sharp zeroth-order entropy upper bound for `E[W](p)` (`main.tex:58, 124`): ceiling rounding
adds at most `1 - (1 - p)^15 - p^15` bits per 15-bit block (zero at the boundary classes `c = 0`
and `c = 15`), so `E[W](p) / 15 ≤ H₂(p) + 1 / 15`. -/
theorem expectedOffsetWidth_le_binEntropy_add {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expectedOffsetWidth p ≤ 15 * binaryEntropyBits p + (1 - (1 - p) ^ 15 - p ^ 15) := by
  have hstep : expectedOffsetWidth p ≤ expectedLogChoose p + (1 - (1 - p) ^ 15 - p ^ 15) := by
    have hdiff :
        expectedOffsetWidth p - expectedLogChoose p ≤
          ∑ c ∈ Finset.range 16,
            classProb 15 c p * (if c = 0 ∨ c = 15 then (0 : ℝ) else 1) := by
      unfold expectedOffsetWidth expectedLogChoose
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun c hc ↦ ?_
      have hcb : c ≤ 15 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (classProb_nonneg 15 c hp0 hp1)
      split_ifs with hbd
      · rcases hbd with rfl | rfl
        · rw [rrrOffsetWidth15_boundaries_and_peaks.1]
          simp
        · rw [rrrOffsetWidth15_boundaries_and_peaks.2.1]
          simp
      · have hceil := rrrOffsetWidth15_eq_ceil_logb hcb
        have hlt : ((⌈Real.logb 2 (Nat.choose 15 c : ℝ)⌉ : ℤ) : ℝ) <
            Real.logb 2 (Nat.choose 15 c : ℝ) + 1 := Int.ceil_lt_add_one _
        have h2 : ((⌈Real.logb 2 (Nat.choose 15 c : ℝ)⌉ : ℤ) : ℝ) = (rrrOffsetWidth15 c : ℝ) := by
          exact_mod_cast hceil.symm
        linarith
    have hsum_nonbd :
        (∑ c ∈ Finset.range 16,
            classProb 15 c p * (if c = 0 ∨ c = 15 then (0 : ℝ) else 1)) =
          1 - (1 - p) ^ 15 - p ^ 15 := by
      have hall := sum_classProb_eq_one 15 p
      have hsplit :
          (∑ c ∈ Finset.range 16,
              classProb 15 c p * (if c = 0 ∨ c = 15 then (0 : ℝ) else 1)) +
            classProb 15 0 p + classProb 15 15 p =
            ∑ c ∈ Finset.range 16, classProb 15 c p := by
        have h015 :
            classProb 15 0 p + classProb 15 15 p =
              ∑ c ∈ Finset.range 16,
                classProb 15 c p * (if c = 0 ∨ c = 15 then (1 : ℝ) else 0) := by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
          norm_num
        rw [add_assoc, h015, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        split_ifs <;> ring
      have h0 : classProb 15 0 p = (1 - p) ^ 15 := by simp [classProb]
      have h15 : classProb 15 15 p = p ^ 15 := by simp [classProb]
      linarith
    linarith
  have hent := expectedLogChoose_le_binEntropy hp0 hp1
  linarith

/-- Per-element entropy bound: `E[W](p) / 15 ≤ H₂(p) + 1 / 15` for all `p ∈ [0, 1]`. -/
theorem expectedOffsetBpe_le_binEntropy_add {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expectedOffsetBpe p ≤ binaryEntropyBits p + 1 / 15 := by
  have h := expectedOffsetWidth_le_binEntropy_add hp0 hp1
  have hp15 : 0 ≤ p ^ 15 := by positivity
  have h1p15 : 0 ≤ (1 - p) ^ 15 := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  unfold expectedOffsetBpe
  linarith

/-! ### Equation (10): Density-Dependent Candidate Superblock Window & Table 3 Total Space -/

/-- **Equation (10)** (`main.tex:309`): expected number of candidate superblocks spanned by a
select sample bucket at sampling rate `R`, superblock size `S`, and bit density `d`. -/
noncomputable def expectedCandidateSuperblocks (R S : ℕ) (d : ℝ) : ℝ :=
  (R : ℝ) / ((S : ℝ) * d)

/-- Exact simplification for `RRRBitVec` (`R = 256`, `S = 240`, Equation (10), `main.tex:309`):
`256 / (240 * d) = 16 / (15 * d)`. -/
theorem expectedCandidateSuperblocks_rrr (d : ℝ) :
    expectedCandidateSuperblocks selectSampleRate rrrSuperblockSize d = 16 / (15 * d) := by
  unfold expectedCandidateSuperblocks
  rw [selectSampleRate_eq, rrrSuperblockSize_eq_240]
  ring

/-- Higher density strictly shrinks the expected candidate superblock window (`main.tex:311, 335`).
-/
theorem expectedCandidateSuperblocks_strictAntiOn :
    StrictAntiOn (expectedCandidateSuperblocks selectSampleRate rrrSuperblockSize) (Set.Ioi 0) := by
  intro a ha b _ hab
  rw [expectedCandidateSuperblocks_rrr, expectedCandidateSuperblocks_rrr]
  have ha' : 0 < a := ha
  exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)

/-- Numerical evaluations from `main.tex:311, 339, 341`:
* At `d = 1%`: `240 * d = 2.4` set bits per superblock and `256 / (240 * d) = 320 / 3 ≈ 106.67`
  candidate superblocks.
* At `d = 99%`: `240 * d = 237.6` set bits per superblock and
  `256 / (240 * d) = 320 / 297 ≈ 1.0774` candidate superblocks. -/
theorem expectedCandidateSuperblocks_sparse_and_dense :
    (240 : ℝ) * (1 / 100) = 2.4 ∧
      expectedCandidateSuperblocks selectSampleRate rrrSuperblockSize (1 / 100) = 320 / 3 ∧
      (240 : ℝ) * (99 / 100) = 237.6 ∧
      expectedCandidateSuperblocks selectSampleRate rrrSuperblockSize (99 / 100) = 320 / 297 := by
  rw [expectedCandidateSuperblocks_rrr, expectedCandidateSuperblocks_rrr]
  norm_num

/-- Probabilistic derivation of the `240 * d` denominator in Equation (10): under i.i.d.
Bernoulli(`d`) bits, the expected number of set bits in a 240-bit RRR superblock is `240 * d`. -/
theorem expected_superblock_ones (d : ℝ) :
    BitString.bernoulliAverage d
        (fun sb : BitString rrrSuperblockSize ↦ (BitString.weight sb : ℝ)) =
      240 * d := by
  rw [bernoulliAverage_weight_nat, rrrSuperblockSize_eq_240]
  norm_num

/-- Deterministic candidate superblock span bound: if every superblock in `[lo, hi)` contains at
least `m` set bits and the total number of set bits across `[lo, hi)` is at most `R`, then
`(hi - lo) * m ≤ R`. -/
theorem candidateSuperblocks_deterministic_bound {N : ℕ} (bits : BitString N)
    {lo hi m R : ℕ} (hle : lo ≤ hi)
    (hmin : ∀ s, lo ≤ s → s < hi →
      m ≤ rangePopcount bits (s * rrrSuperblockSize) ((s + 1) * rrrSuperblockSize))
    (hspan : rangePopcount bits (lo * rrrSuperblockSize) (hi * rrrSuperblockSize) ≤ R) :
    (hi - lo) * m ≤ R := by
  have hsum_le :
      (hi - lo) * m ≤
        ∑ k ∈ Finset.range (hi - lo),
          rangePopcount bits ((lo + k) * rrrSuperblockSize) ((lo + k + 1) * rrrSuperblockSize) :=
    by
      calc (hi - lo) * m
          = ∑ _k ∈ Finset.range (hi - lo), m := by simp
        _ ≤ ∑ k ∈ Finset.range (hi - lo),
              rangePopcount bits ((lo + k) * rrrSuperblockSize)
                ((lo + k + 1) * rrrSuperblockSize) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk' := Finset.mem_range.mp hk
          exact hmin (lo + k) (Nat.le_add_right lo k) (by omega)
  have htele : ∀ t : ℕ,
      (∑ k ∈ Finset.range t,
          rangePopcount bits ((lo + k) * rrrSuperblockSize) ((lo + k + 1) * rrrSuperblockSize)) =
        rangePopcount bits (lo * rrrSuperblockSize) ((lo + t) * rrrSuperblockSize) := by
    intro t
    induction t with
    | zero => simp [rangePopcount_of_ge]
    | succ t ih =>
      rw [Finset.sum_range_succ, ih,
        ← rangePopcount_add bits (Nat.mul_le_mul_right _ (Nat.le_add_right lo t))
          (Nat.mul_le_mul_right _ (Nat.le_succ (lo + t)))]
      rfl
  rw [htele (hi - lo), Nat.add_sub_cancel' hle] at hsum_le
  exact hsum_le.trans hspan

/-- Select sample directory overhead in bits per element for 32-bit superblock indices sampled at
rate `R = 256` (`main.tex:247`, Table 3): `32 * d / 256 = d / 8`. -/
noncomputable def selectSampleBpe (d : ℝ) : ℝ :=
  (32 : ℝ) * d / (selectSampleRate : ℝ)

/-- Exact verification of Table 3's select-sample bpe values at all five densities
(`1%, 10%, 50%, 90%, 99%`, `main.tex:258-262`). -/
theorem selectSampleBpe_table3 :
    selectSampleBpe (1 / 100) = 0.00125 ∧
      selectSampleBpe (1 / 10) = 0.0125 ∧
      selectSampleBpe (1 / 2) = 0.0625 ∧
      selectSampleBpe (9 / 10) = 0.1125 ∧
      selectSampleBpe (99 / 100) = 0.12375 := by
  unfold selectSampleBpe
  rw [selectSampleRate_eq]
  norm_num

/-- Total expected `RRRBitVec` space footprint in bits per element combining expected offsets,
structural index (`0.8` bpe), and select samples (`d / 8` bpe; Table 3, `main.tex:247-266`). -/
noncomputable def expectedTotalRRRBpe (p : ℝ) : ℝ :=
  expectedOffsetBpe p + rrrStructuralOverhead + selectSampleBpe p

/-- Sub-bit total `RRRBitVec` space footprint at extreme densities (`main.tex:247`, Table 3):
both `p = 1%` (`≈ 0.8406` bpe) and `p = 99%` (`≈ 0.9631` bpe) strictly beat `1.0` bit per element.
-/
theorem rrr_sub_bit_footprint_extreme_densities :
    0.84 < expectedTotalRRRBpe (1 / 100) ∧ expectedTotalRRRBpe (1 / 100) < 0.841 ∧
      0.963 < expectedTotalRRRBpe (99 / 100) ∧ expectedTotalRRRBpe (99 / 100) < 0.964 ∧
      expectedTotalRRRBpe (1 / 100) < 1 ∧ expectedTotalRRRBpe (99 / 100) < 1 := by
  have h1 := expectedOffsetWidth_one_percent_bounds
  have hs := selectSampleBpe_table3
  have hst := rrrStructuralOverhead_eq
  unfold expectedTotalRRRBpe
  rw [h1.2.2.2.2, hst, hs.1, hs.2.2.2.2]
  constructor <;> [linarith [h1.2.2.1]; skip]
  constructor <;> [linarith [h1.2.2.2.1]; skip]
  constructor <;> [linarith [h1.2.2.1]; skip]
  constructor <;> [linarith [h1.2.2.2.1]; skip]
  constructor <;> linarith [h1.2.2.2.1]

end Papers.arxiv_2605_25528
