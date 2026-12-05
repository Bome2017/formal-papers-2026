module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Takumi Takahashi,
   "Three-Module SC-VAMP for LDPC-Coded Nonlinear Channels", arXiv:2604.19061 (v1),
   https://arxiv.org/abs/2604.19061v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.UniformOn
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import TauCeti.Probability.Distributions.Gaussian.Basic

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Channel Model, BPSK Parity-Check Codes, and Markov Chain

Formalization of the system model, BPSK modulation, binary parity-check code constraints,
nonlinear Gaussian observation likelihood, Markov chain structure $X \to W \to Y$, and i.i.d.
Gaussian mixing matrix ensemble for `arXiv:2604.19061v1` ("Three-Module SC-VAMP for LDPC-Coded
Nonlinear Channels" by Tadashi Wadayama and Takumi Takahashi).

## Main declarations

- **BPSK modulation, hard decision, and error metrics**: `bpskBit`, `bpskVec`, `unbpskBit`,
  `unbpskVec`, `IsBpskVec`, `bpskSign`, `bpskHardDecision`, `bitErrorRate`, `meanSquaredError`,
  and `meanSquaredError_eq_four_mul_bitErrorRate` ($\mathrm{MSE} = 4 \cdot \mathrm{BER}$ on BPSK
  vectors).
- **Parity-check codes and uniform codeword prior**: `ParityCheckCode`, `IsBinaryCodeword`,
  `IsCodeword`, `isCodeword_bpskVec_iff`, `isCodeword_iff_exists_isBinaryCodeword`,
  `codewordFinset`, `uniformCodewordMeasure`, `isProbabilityMeasure_uniformCodewordMeasure`, and
  `ae_isCodeword_uniformCodewordMeasure`.
- **Nonlinear Gaussian channel and Markov chain**: `NonlinearChannel`, `NonlinearChannel.noiseVar`,
  `NonlinearChannel.snr`, `latentW`, `isotropicGaussianPDF`, `isotropicGaussianPDF_eq_exp`,
  `isotropicGaussianPDF_comm`, `measurable_isotropicGaussianPDF`, `integrable_isotropicGaussianPDF`,
  `integral_isotropicGaussianPDF_eq_one`, `channelLikelihoodPDF`, `latentWKernel`,
  `channelNoiseKernel`, `channelNoiseKernel_eq_withDensity`, `integral_channelNoiseKernel_eq`,
  `jointChannelMeasure`, `isProbabilityMeasure_jointChannelMeasure`, and
  `condIndepFun_jointChannelMeasure` ($X \perp\!\!\!\perp Y \mid W$).
- **Random mixing matrix and concrete rate-1/2 code witness**: `iidGaussianMatrixMeasure`,
  `isProbabilityMeasure_iidGaussianMatrixMeasure`, `integral_iidGaussianMatrixMeasure_entry`,
  `variance_iidGaussianMatrixMeasure_entry`, `concreteRateHalfCode`, `concreteCodeword`, and
  `isCodeword_concreteCodeword`.

## Source correspondence

- Section II-A (Notation) and Section IV (BER and MSE metrics): `bpskBit`, `bpskVec`,
  `IsBpskVec`, `bpskHardDecision`, `bitErrorRate`, `meanSquaredError`,
  `meanSquaredError_eq_four_mul_bitErrorRate`.
- Section II-B (System Model, Eq. 1): `ParityCheckCode`, `IsBinaryCodeword`, `IsCodeword`,
  `uniformCodewordMeasure`, `NonlinearChannel`, `latentW`, `iidGaussianMatrixMeasure`.
- Section II-B (Markov chain and joint factorization, Eq. 2): `isotropicGaussianPDF`,
  `channelLikelihoodPDF`, `latentWKernel`, `channelNoiseKernel`, `jointChannelMeasure`,
  `condIndepFun_jointChannelMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2604_19061

/-! ### BPSK Modulation, Hard Decision, and Error Metrics -/

/-- BPSK bit mapping sending `0 : ZMod 2` to `+1` and `1 : ZMod 2` to `-1`. -/
def bpskBit (b : ZMod 2) : ℝ :=
  if b = 0 then 1 else -1

@[simp, grind =]
theorem bpskBit_zero : bpskBit 0 = 1 := by
  simp [bpskBit]

@[simp, grind =]
theorem bpskBit_one : bpskBit 1 = -1 := by
  simp [bpskBit]

private lemma zmod2_eq_zero_or_one : ∀ b : ZMod 2, b = 0 ∨ b = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

@[simp, grind =]
theorem bpskBit_sq (b : ZMod 2) : bpskBit b ^ 2 = 1 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> norm_num

@[simp, grind =]
theorem bpskBit_add (a b : ZMod 2) : bpskBit (a + b) = bpskBit a * bpskBit b := by
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp [h11]

@[simp]
theorem bpskBit_ne_zero (b : ZMod 2) : bpskBit b ≠ 0 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> norm_num

@[simp, grind =]
theorem abs_bpskBit (b : ZMod 2) : |bpskBit b| = 1 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> norm_num

/-- Every BPSK-modulated bit takes value `1` or `-1`. -/
theorem bpskBit_eq_one_or_neg_one (b : ZMod 2) : bpskBit b = 1 ∨ bpskBit b = -1 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp

@[simp, grind =]
theorem bpskBit_eq_one_iff {b : ZMod 2} : bpskBit b = 1 ↔ b = 0 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> norm_num

@[simp, grind =]
theorem bpskBit_eq_neg_one_iff {b : ZMod 2} : bpskBit b = -1 ↔ b = 1 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> norm_num

/-- The BPSK bit mapping is injective on `ZMod 2`. -/
theorem bpskBit_injective : Function.Injective bpskBit := by
  intro a b hab
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp at hab ⊢ <;> norm_num at hab

@[simp, grind =]
theorem bpskBit_inj {a b : ZMod 2} : bpskBit a = bpskBit b ↔ a = b :=
  bpskBit_injective.eq_iff

/-- Componentwise BPSK modulation of a binary vector of length `N`. -/
def bpskVec {N : ℕ} (b : Fin N → ZMod 2) : Fin N → ℝ :=
  fun i ↦ bpskBit (b i)

@[simp, grind =]
theorem bpskVec_apply {N : ℕ} (b : Fin N → ZMod 2) (i : Fin N) :
    bpskVec b i = bpskBit (b i) :=
  rfl

/-- Componentwise BPSK modulation is injective on binary vectors. -/
theorem bpskVec_injective {N : ℕ} : Function.Injective (bpskVec (N := N)) := by
  intro a b hab
  ext i
  exact bpskBit_injective (congrFun hab i)

@[simp, grind =]
theorem bpskVec_inj {N : ℕ} {a b : Fin N → ZMod 2} : bpskVec a = bpskVec b ↔ a = b :=
  bpskVec_injective.eq_iff

/-- Scalar BPSK demodulator mapping nonnegative reals to `0` and negative reals to `1`. -/
noncomputable def unbpskBit (x : ℝ) : ZMod 2 :=
  if 0 ≤ x then 0 else 1

@[simp, grind =]
theorem unbpskBit_one : unbpskBit 1 = 0 := by
  simp [unbpskBit]

@[simp, grind =]
theorem unbpskBit_neg_one : unbpskBit (-1) = 1 := by
  norm_num [unbpskBit]

@[simp, grind =]
theorem unbpskBit_bpskBit (b : ZMod 2) : unbpskBit (bpskBit b) = b := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp

/-- Componentwise BPSK demodulator for real vectors of length `N`. -/
noncomputable def unbpskVec {N : ℕ} (x : Fin N → ℝ) : Fin N → ZMod 2 :=
  fun i ↦ unbpskBit (x i)

@[simp, grind =]
theorem unbpskVec_apply {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    unbpskVec x i = unbpskBit (x i) :=
  rfl

@[simp, grind =]
theorem unbpskVec_bpskVec {N : ℕ} (b : Fin N → ZMod 2) : unbpskVec (bpskVec b) = b := by
  ext i
  simp

/-- Predicate characterizing real vectors whose entries all belong to `{+1, -1}`. -/
def IsBpskVec {N : ℕ} (x : Fin N → ℝ) : Prop :=
  ∀ i, x i = 1 ∨ x i = -1

/-- Definitional characterization of `IsBpskVec`. -/
theorem isBpskVec_def {N : ℕ} (x : Fin N → ℝ) :
    IsBpskVec x ↔ ∀ i, x i = 1 ∨ x i = -1 :=
  Iff.rfl

@[simp, grind =]
theorem isBpskVec_iff {N : ℕ} (x : Fin N → ℝ) :
    IsBpskVec x ↔ ∀ i, x i = 1 ∨ x i = -1 :=
  Iff.rfl

/-- Every BPSK-modulated binary vector satisfies `IsBpskVec`. -/
theorem isBpskVec_bpskVec {N : ℕ} (b : Fin N → ZMod 2) : IsBpskVec (bpskVec b) :=
  fun i ↦ bpskBit_eq_one_or_neg_one (b i)

/-- Every coordinate of a BPSK vector squares to `1`. -/
theorem IsBpskVec.sq_eq_one {N : ℕ} {x : Fin N → ℝ} (hx : IsBpskVec x) (i : Fin N) :
    x i ^ 2 = 1 := by
  rcases hx i with h | h <;> simp [h]

/-- Characterization of BPSK vectors by coordinatewise unit square. -/
theorem isBpskVec_iff_sq_eq_one {N : ℕ} (x : Fin N → ℝ) :
    IsBpskVec x ↔ ∀ i, x i ^ 2 = 1 := by
  simp only [isBpskVec_iff, sq_eq_one_iff]

/-- The squared Euclidean norm `x ⬝ᵥ x` of a BPSK vector of length `N` equals `N`. -/
theorem IsBpskVec.dotProduct_self_eq {N : ℕ} {x : Fin N → ℝ} (hx : IsBpskVec x) :
    x ⬝ᵥ x = N := by
  rw [dotProduct]
  simp_rw [← sq, hx.sq_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]

/-- Binary demodulation followed by BPSK modulation recovers any BPSK vector. -/
theorem IsBpskVec.bpskVec_unbpskVec {N : ℕ} {x : Fin N → ℝ} (hx : IsBpskVec x) :
    bpskVec (unbpskVec x) = x := by
  ext i
  rcases hx i with h | h <;> simp [h]

/-- A real vector is a BPSK vector if and only if it is the BPSK modulation of some binary
vector. -/
theorem isBpskVec_iff_exists_bpskVec {N : ℕ} (x : Fin N → ℝ) :
    IsBpskVec x ↔ ∃ b, bpskVec b = x :=
  ⟨fun hx ↦ ⟨unbpskVec x, hx.bpskVec_unbpskVec⟩, by rintro ⟨b, rfl⟩; exact isBpskVec_bpskVec b⟩

/-- Scalar hard-decision sign function returning `+1` on `[0, ∞)` and `-1` on `(-∞, 0)`. -/
noncomputable def bpskSign (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else -1

@[simp, grind =]
theorem bpskSign_of_nonneg {x : ℝ} (hx : 0 ≤ x) : bpskSign x = 1 := by
  simp [bpskSign, hx]

@[simp, grind =]
theorem bpskSign_of_neg {x : ℝ} (hx : x < 0) : bpskSign x = -1 := by
  simp [bpskSign, hx.not_ge]

/-- Componentwise BPSK hard-decision operator on real vectors of length `N`. -/
noncomputable def bpskHardDecision {N : ℕ} (x : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ bpskSign (x i)

@[simp, grind =]
theorem bpskHardDecision_apply {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    bpskHardDecision x i = bpskSign (x i) :=
  rfl

/-- Hard decision factors through binary demodulation followed by BPSK modulation. -/
theorem bpskHardDecision_eq_bpskVec_unbpskVec {N : ℕ} (x : Fin N → ℝ) :
    bpskHardDecision x = bpskVec (unbpskVec x) := by
  ext i
  by_cases h : 0 ≤ x i <;> simp [bpskSign, unbpskBit, h]

/-- The BPSK hard decision of any real vector satisfies `IsBpskVec`. -/
theorem isBpskVec_bpskHardDecision {N : ℕ} (x : Fin N → ℝ) :
    IsBpskVec (bpskHardDecision x) := by
  intro i
  by_cases h : 0 ≤ x i
  · exact Or.inl (bpskSign_of_nonneg h)
  · exact Or.inr (bpskSign_of_neg (lt_of_not_ge h))

/-- BPSK hard decision acts as the identity on BPSK vectors. -/
theorem IsBpskVec.bpskHardDecision_eq {N : ℕ} {x : Fin N → ℝ} (hx : IsBpskVec x) :
    bpskHardDecision x = x := by
  ext i
  rcases hx i with h | h <;> norm_num [bpskSign, h]

/-- Bit error rate (BER) between an estimate `xhat` and transmitted vector `x` of length `N`. -/
noncomputable def bitErrorRate {N : ℕ} (xhat x : Fin N → ℝ) : ℝ :=
  ((Finset.univ.filter fun i ↦ xhat i ≠ x i).card : ℝ) / N

/-- Mean squared error (MSE) between an estimate `xhat` and transmitted vector `x` of length
`N`. -/
noncomputable def meanSquaredError {N : ℕ} (xhat x : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, (xhat i - x i) ^ 2) / N

private lemma sq_sub_eq_ite_four {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (a - b) ^ 2 = if a ≠ b then (4 : ℝ) else 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- On BPSK vectors, the mean squared error is exactly four times the bit error rate. -/
theorem meanSquaredError_eq_four_mul_bitErrorRate {N : ℕ} {xhat x : Fin N → ℝ}
    (hxhat : IsBpskVec xhat) (hx : IsBpskVec x) :
    meanSquaredError xhat x = 4 * bitErrorRate xhat x := by
  classical
  rw [meanSquaredError, bitErrorRate]
  have hsum : (∑ i : Fin N, (xhat i - x i) ^ 2) =
      4 * ((Finset.univ.filter fun i ↦ xhat i ≠ x i).card : ℝ) := by
    calc
      (∑ i : Fin N, (xhat i - x i) ^ 2)
          = ∑ i : Fin N, (if xhat i ≠ x i then (4 : ℝ) else 0) :=
        Finset.sum_congr rfl fun i _ ↦ sq_sub_eq_ite_four (hxhat i) (hx i)
      _ = ∑ _i ∈ Finset.univ.filter (fun i ↦ xhat i ≠ x i), (4 : ℝ) := by
        rw [Finset.sum_filter]
      _ = ((Finset.univ.filter fun i ↦ xhat i ≠ x i).card : ℝ) * 4 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = 4 * ((Finset.univ.filter fun i ↦ xhat i ≠ x i).card : ℝ) := mul_comm _ _
  rw [hsum, mul_div_assoc]

/-- The bit error rate is always nonnegative. -/
theorem bitErrorRate_nonneg {N : ℕ} (xhat x : Fin N → ℝ) :
    0 ≤ bitErrorRate xhat x := by
  unfold bitErrorRate
  positivity

/-- The bit error rate is at most `1`. -/
theorem bitErrorRate_le_one {N : ℕ} (xhat x : Fin N → ℝ) :
    bitErrorRate xhat x ≤ 1 := by
  classical
  unfold bitErrorRate
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hcard : ((Finset.univ.filter fun i ↦ xhat i ≠ x i).card : ℝ) ≤ N := by
      exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin N)
    exact (div_le_one (by exact_mod_cast hN)).mpr hcard

/-- The mean squared error is always nonnegative. -/
theorem meanSquaredError_nonneg {N : ℕ} (xhat x : Fin N → ℝ) :
    0 ≤ meanSquaredError xhat x := by
  unfold meanSquaredError
  positivity

/-- On BPSK vectors, the mean squared error is at most `4`. -/
theorem meanSquaredError_le_four {N : ℕ} {xhat x : Fin N → ℝ}
    (hxhat : IsBpskVec xhat) (hx : IsBpskVec x) :
    meanSquaredError xhat x ≤ 4 := by
  rw [meanSquaredError_eq_four_mul_bitErrorRate hxhat hx]
  linarith [bitErrorRate_le_one xhat x]

/-! ### Parity-Check Codes, BPSK Codewords, and Uniform Codeword Prior -/

/-- A binary linear parity-check code of block length `N` defined by `J` parity-check equations,
represented by its `J × N` parity-check matrix over `ZMod 2`. -/
@[ext]
structure ParityCheckCode (J N : ℕ) where
  /-- The binary `J × N` parity-check matrix `H`. -/
  parityMatrix : Matrix (Fin J) (Fin N) (ZMod 2)

/-- The `TauCeti.LinearCode` checked by `code.parityMatrix`. -/
noncomputable def ParityCheckCode.linearCode {J N : ℕ} (code : ParityCheckCode J N) :
    TauCeti.LinearCode (ZMod 2) (Fin N) :=
  code.parityMatrix.checkedBy

/-- A binary vector `b : Fin N → ZMod 2` is a binary codeword of `code` when `H *ᵥ b = 0`. -/
def IsBinaryCodeword {J N : ℕ} (code : ParityCheckCode J N) (b : Fin N → ZMod 2) : Prop :=
  code.parityMatrix *ᵥ b = 0

/-- Definitional characterization of `IsBinaryCodeword`. -/
theorem isBinaryCodeword_def {J N : ℕ} (code : ParityCheckCode J N) (b : Fin N → ZMod 2) :
    IsBinaryCodeword code b ↔ code.parityMatrix *ᵥ b = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isBinaryCodeword_iff_mem_checkedBy {J N : ℕ} (code : ParityCheckCode J N)
    (b : Fin N → ZMod 2) :
    IsBinaryCodeword code b ↔ b ∈ code.parityMatrix.checkedBy :=
  (Matrix.mem_checkedBy_iff (H := code.parityMatrix) (x := b)).symm

/-- Binary codewords of `code` are equivalently elements of the Euclidean dual of the row space of
`code.parityMatrix`. -/
theorem isBinaryCodeword_iff_mem_euclideanDual {J N : ℕ} (code : ParityCheckCode J N)
    (b : Fin N → ZMod 2) :
    IsBinaryCodeword code b ↔ b ∈ code.parityMatrix.generatedBy.euclideanDual := by
  rw [isBinaryCodeword_iff_mem_checkedBy, Matrix.checkedBy_eq_euclideanDual_generatedBy]

/-- Coordinatewise parity-check characterization of `IsBinaryCodeword`. -/
theorem isBinaryCodeword_iff_forall_sum_eq_zero {J N : ℕ} (code : ParityCheckCode J N)
    (b : Fin N → ZMod 2) :
    IsBinaryCodeword code b ↔ ∀ j : Fin J, (∑ i : Fin N, code.parityMatrix j i * b i) = 0 := by
  simp only [isBinaryCodeword_def, funext_iff, Matrix.mulVec_apply, dotProduct, Pi.zero_apply]
  rfl

/-- A real vector `x : Fin N → ℝ` is a BPSK codeword of `code` when `x ∈ {+1, -1}^N` and every
parity check `j` satisfies `∏ i, (x i) ^ (H j i).val = 1`. -/
def IsCodeword {J N : ℕ} (code : ParityCheckCode J N) (x : Fin N → ℝ) : Prop :=
  IsBpskVec x ∧ ∀ j : Fin J, (∏ i : Fin N, (x i) ^ (code.parityMatrix j i).val) = 1

/-- Definitional characterization of `IsCodeword`. -/
theorem isCodeword_def {J N : ℕ} (code : ParityCheckCode J N) (x : Fin N → ℝ) :
    IsCodeword code x ↔
      IsBpskVec x ∧ ∀ j : Fin J, (∏ i : Fin N, (x i) ^ (code.parityMatrix j i).val) = 1 :=
  Iff.rfl

private lemma bpskBit_pow_val (a b : ZMod 2) :
    bpskBit b ^ a.val = bpskBit (a * b) := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp [ZMod.val_one]

private lemma prod_bpskBit_eq_bpskBit_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (∏ i ∈ s, bpskBit (f i)) = bpskBit (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, bpskBit_add]

@[simp, grind =]
theorem isCodeword_bpskVec_iff {J N : ℕ} (code : ParityCheckCode J N) (b : Fin N → ZMod 2) :
    IsCodeword code (bpskVec b) ↔ IsBinaryCodeword code b := by
  rw [isCodeword_def, isBinaryCodeword_iff_forall_sum_eq_zero]
  refine ⟨fun ⟨_, h⟩ j ↦ ?_, fun h ↦ ⟨isBpskVec_bpskVec b, fun j ↦ ?_⟩⟩
  · have hj := h j
    simp_rw [bpskVec_apply, bpskBit_pow_val, prod_bpskBit_eq_bpskBit_sum, bpskBit_eq_one_iff] at hj
    exact hj
  · simp_rw [bpskVec_apply, bpskBit_pow_val, prod_bpskBit_eq_bpskBit_sum, bpskBit_eq_one_iff]
    exact h j

/-- A BPSK-modulated vector `bpskVec b` is a codeword of `code` if and only if `b` belongs to
`code.parityMatrix.checkedBy`. -/
theorem isCodeword_bpskVec_iff_mem_checkedBy {J N : ℕ} (code : ParityCheckCode J N)
    (b : Fin N → ZMod 2) :
    IsCodeword code (bpskVec b) ↔ b ∈ code.parityMatrix.checkedBy := by
  rw [isCodeword_bpskVec_iff, isBinaryCodeword_iff_mem_checkedBy]

/-- A real vector `x` is a BPSK codeword of `code` if and only if `x = bpskVec b` for some binary
codeword `b` of `code`. -/
theorem isCodeword_iff_exists_isBinaryCodeword {J N : ℕ} (code : ParityCheckCode J N)
    (x : Fin N → ℝ) :
    IsCodeword code x ↔ ∃ b, IsBinaryCodeword code b ∧ x = bpskVec b := by
  refine ⟨fun hx ↦ ⟨unbpskVec x, ?_, hx.1.bpskVec_unbpskVec.symm⟩, ?_⟩
  · rw [← isCodeword_bpskVec_iff, hx.1.bpskVec_unbpskVec]
    exact hx
  · rintro ⟨b, hb, rfl⟩
    exact (isCodeword_bpskVec_iff code b).mpr hb

/-- Finite set of all binary codewords of `code` in `Fin N → ZMod 2`. -/
def binaryCodewordFinset {J N : ℕ} (code : ParityCheckCode J N) : Finset (Fin N → ZMod 2) :=
  Finset.univ.filter fun b ↦ code.parityMatrix *ᵥ b = 0

@[simp, grind =]
theorem mem_binaryCodewordFinset_iff {J N : ℕ} (code : ParityCheckCode J N)
    (b : Fin N → ZMod 2) :
    b ∈ binaryCodewordFinset code ↔ IsBinaryCodeword code b := by
  simp only [binaryCodewordFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    isBinaryCodeword_def]

/-- Constructive finite set enumerating all BPSK codewords of `code` in `Fin N → ℝ`. -/
noncomputable def codewordFinset {J N : ℕ} (code : ParityCheckCode J N) : Finset (Fin N → ℝ) :=
  (binaryCodewordFinset code).image bpskVec

@[simp, grind =]
theorem mem_codewordFinset_iff {J N : ℕ} (code : ParityCheckCode J N) (x : Fin N → ℝ) :
    x ∈ codewordFinset code ↔ IsCodeword code x := by
  rw [codewordFinset, Finset.mem_image, isCodeword_iff_exists_isBinaryCodeword]
  refine exists_congr fun b ↦ ?_
  rw [mem_binaryCodewordFinset_iff, eq_comm]

/-- Every parity-check code has at least one BPSK codeword (the modulation of the zero word). -/
theorem codewordFinset_nonempty {J N : ℕ} (code : ParityCheckCode J N) :
    (codewordFinset code).Nonempty := by
  refine ⟨bpskVec 0, (mem_codewordFinset_iff code _).mpr ?_⟩
  rw [isCodeword_bpskVec_iff, isBinaryCodeword_def, Matrix.mulVec_zero]

/-- Uniform probability measure over the BPSK codewords of `code`. -/
noncomputable def uniformCodewordMeasure {J N : ℕ} (code : ParityCheckCode J N)
    (_hne : (codewordFinset code).Nonempty) : Measure (Fin N → ℝ) :=
  ProbabilityTheory.uniformOn (codewordFinset code : Set (Fin N → ℝ))

/-- The uniform distribution on a nonempty BPSK codeword set is a probability measure. -/
instance isProbabilityMeasure_uniformCodewordMeasure {J N : ℕ} (code : ParityCheckCode J N)
    (hne : (codewordFinset code).Nonempty) :
    IsProbabilityMeasure (uniformCodewordMeasure code hne) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn (codewordFinset code).finite_toSet hne

/-- Almost every sample under `uniformCodewordMeasure` is a valid BPSK codeword of `code`. -/
theorem ae_isCodeword_uniformCodewordMeasure {J N : ℕ} (code : ParityCheckCode J N)
    (hne : (codewordFinset code).Nonempty) :
    ∀ᵐ x ∂(uniformCodewordMeasure code hne), IsCodeword code x := by
  rw [ae_iff, uniformCodewordMeasure]
  have hset : {x | ¬ IsCodeword code x} = (codewordFinset code : Set (Fin N → ℝ))ᶜ := by
    ext x
    simp
  rw [hset, ProbabilityTheory.uniformOn_eq_zero_iff (codewordFinset code).finite_toSet,
    Set.inter_compl_self]

/-- Point-mass evaluation of `uniformCodewordMeasure` at a codeword. -/
theorem uniformCodewordMeasure_apply_singleton_of_isCodeword {J N : ℕ}
    (code : ParityCheckCode J N) (hne : (codewordFinset code).Nonempty)
    {x : Fin N → ℝ} (hx : IsCodeword code x) :
    uniformCodewordMeasure code hne {x} = ((codewordFinset code).card : ℝ≥0∞)⁻¹ := by
  classical
  have hx' : x ∈ codewordFinset code := (mem_codewordFinset_iff code x).mpr hx
  have hsing : ({x} : Set (Fin N → ℝ)) = (({x} : Finset (Fin N → ℝ)) : Set (Fin N → ℝ)) := by
    simp
  rw [uniformCodewordMeasure, hsing, ProbabilityTheory.uniformOn_apply_finset]
  simp [hx']

/-- Point-mass evaluation of `uniformCodewordMeasure` outside the code. -/
theorem uniformCodewordMeasure_apply_singleton_of_not_isCodeword {J N : ℕ}
    (code : ParityCheckCode J N) (hne : (codewordFinset code).Nonempty)
    {x : Fin N → ℝ} (hx : ¬ IsCodeword code x) :
    uniformCodewordMeasure code hne {x} = 0 := by
  classical
  have hx' : x ∉ codewordFinset code := by rwa [mem_codewordFinset_iff]
  have hinter : codewordFinset code ∩ {x} = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_right.mpr hx')
  have hsing : ({x} : Set (Fin N → ℝ)) = (({x} : Finset (Fin N → ℝ)) : Set (Fin N → ℝ)) := by
    simp
  rw [uniformCodewordMeasure, hsing, ProbabilityTheory.uniformOn_apply_finset, hinter]
  simp

/-! ### Nonlinear Gaussian Channel and Joint Markov Chain $X \to W \to Y$ -/

/-- Nonlinear Gaussian observation channel `Y = f(W) + Z` with nonlinearity `f` and scalar noise
standard deviation `σ`. -/
@[ext]
structure NonlinearChannel (M : ℕ) where
  /-- Deterministic channel nonlinearity `f : ℝ^M → ℝ^M`. -/
  nonlinearity : (Fin M → ℝ) → (Fin M → ℝ)
  /-- Additive white Gaussian noise standard deviation `σ`. -/
  noiseStd : ℝ

/-- Channel noise variance `σ^2`. -/
def NonlinearChannel.noiseVar {M : ℕ} (ch : NonlinearChannel M) : ℝ :=
  ch.noiseStd ^ 2

/-- Channel signal-to-noise ratio `SNR = 1 / σ^2`. -/
noncomputable def NonlinearChannel.snr {M : ℕ} (ch : NonlinearChannel M) : ℝ :=
  (ch.noiseStd ^ 2)⁻¹

theorem NonlinearChannel.noiseVar_def {M : ℕ} (ch : NonlinearChannel M) :
    ch.noiseVar = ch.noiseStd ^ 2 :=
  rfl

theorem NonlinearChannel.snr_def {M : ℕ} (ch : NonlinearChannel M) :
    ch.snr = (ch.noiseStd ^ 2)⁻¹ :=
  rfl

/-- Channel noise variance is strictly positive when `0 < ch.noiseStd`. -/
theorem NonlinearChannel.noiseVar_pos {M : ℕ} {ch : NonlinearChannel M} (hσ : 0 < ch.noiseStd) :
    0 < ch.noiseVar :=
  sq_pos_of_pos hσ

/-- Channel SNR is strictly positive when `0 < ch.noiseStd`. -/
theorem NonlinearChannel.snr_pos {M : ℕ} {ch : NonlinearChannel M} (hσ : 0 < ch.noiseStd) :
    0 < ch.snr :=
  inv_pos.mpr (ch.noiseVar_pos hσ)

@[simp]
theorem NonlinearChannel.snr_mul_noiseVar {M : ℕ} {ch : NonlinearChannel M}
    (hσ : 0 < ch.noiseStd) :
    ch.snr * ch.noiseVar = 1 :=
  inv_mul_cancel₀ (ch.noiseVar_pos hσ).ne'

@[simp]
theorem NonlinearChannel.noiseVar_mul_snr {M : ℕ} {ch : NonlinearChannel M}
    (hσ : 0 < ch.noiseStd) :
    ch.noiseVar * ch.snr = 1 :=
  mul_inv_cancel₀ (ch.noiseVar_pos hσ).ne'

/-- Componentwise nonlinear Gaussian channel `[f(w)]_m = f(w_m)`. -/
def componentwiseChannel {M : ℕ} (f : ℝ → ℝ) (σ : ℝ) : NonlinearChannel M where
  nonlinearity w m := f (w m)
  noiseStd := σ

@[simp, grind =]
theorem componentwiseChannel_nonlinearity {M : ℕ} (f : ℝ → ℝ) (σ : ℝ) (w : Fin M → ℝ)
    (m : Fin M) :
    (componentwiseChannel (M := M) f σ).nonlinearity w m = f (w m) :=
  rfl

@[simp, grind =]
theorem componentwiseChannel_noiseStd {M : ℕ} (f : ℝ → ℝ) (σ : ℝ) :
    (componentwiseChannel (M := M) f σ).noiseStd = σ :=
  rfl

/-- Latent linear mixing stage `W = H *ᵥ X`. -/
def latentW {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (x : Fin N → ℝ) : Fin M → ℝ :=
  H *ᵥ x

@[simp, grind =]
theorem latentW_apply {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (x : Fin N → ℝ) (m : Fin M) :
    latentW H x m = ∑ n : Fin N, H m n * x n := by
  rw [latentW, Matrix.mulVec_apply, dotProduct]
  rfl

@[fun_prop]
theorem measurable_latentW {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) :
    Measurable (latentW H) := by
  refine measurable_pi_iff.mpr fun m ↦ ?_
  simp only [latentW_apply]
  exact Finset.measurable_sum Finset.univ fun n _ ↦ measurable_const.mul (measurable_pi_apply n)

/-- Isotropic `n`-dimensional Gaussian probability density function `N(r; μ, v I_n)`. -/
noncomputable def isotropicGaussianPDF {n : ℕ} (r μ : Fin n → ℝ) (v : ℝ) : ℝ :=
  ∏ i : Fin n, ProbabilityTheory.gaussianPDFReal (μ i) v.toNNReal (r i)

/-- Definitional characterization of `isotropicGaussianPDF`. -/
theorem isotropicGaussianPDF_def {n : ℕ} (r μ : Fin n → ℝ) (v : ℝ) :
    isotropicGaussianPDF r μ v =
      ∏ i : Fin n, ProbabilityTheory.gaussianPDFReal (μ i) v.toNNReal (r i) :=
  rfl

/-- The isotropic Gaussian density is nonnegative everywhere. -/
theorem isotropicGaussianPDF_nonneg {n : ℕ} (r μ : Fin n → ℝ) (v : ℝ) :
    0 ≤ isotropicGaussianPDF r μ v :=
  Finset.prod_nonneg fun _ _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg _ _ _

/-- The isotropic Gaussian density is strictly positive whenever `0 < v`. -/
theorem isotropicGaussianPDF_pos {n : ℕ} (r μ : Fin n → ℝ) {v : ℝ} (hv : 0 < v) :
    0 < isotropicGaussianPDF r μ v := by
  have hv' : v.toNNReal ≠ 0 := by simpa [pos_iff_ne_zero] using hv
  exact Finset.prod_pos fun _ _ ↦ ProbabilityTheory.gaussianPDFReal_pos _ _ _ hv'

/-- Closed-form exponential expression for the isotropic `n`-dimensional Gaussian density
`(2π v)^{-n/2} exp(-‖r - μ‖² / (2v))` when `0 < v`. -/
theorem isotropicGaussianPDF_eq_exp {n : ℕ} (r μ : Fin n → ℝ) {v : ℝ} (hv : 0 < v) :
    isotropicGaussianPDF r μ v =
      (2 * Real.pi * v) ^ (-(n : ℝ) / 2) * Real.exp (-((r - μ) ⬝ᵥ (r - μ)) / (2 * v)) := by
  have hcoe : (v.toNNReal : ℝ) = v := Real.coe_toNNReal v hv.le
  have ha : 0 < 2 * Real.pi * v := by positivity
  rw [isotropicGaussianPDF_def]
  simp_rw [ProbabilityTheory.gaussianPDFReal_def, hcoe, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
  congr 1
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ha.le, ← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    congr 1
    ring
  · congr 1
    have hdot : -((r - μ) ⬝ᵥ (r - μ)) / (2 * v) =
        ∑ i : Fin n, -(r i - μ i) ^ 2 / (2 * v) := by
      simp only [dotProduct, Pi.sub_apply, sq, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact hdot.symm

/-- Symmetry of the isotropic Gaussian density in evaluation point `r` and mean `μ`. -/
theorem isotropicGaussianPDF_comm {n : ℕ} (r μ : Fin n → ℝ) (v : ℝ) :
    isotropicGaussianPDF r μ v = isotropicGaussianPDF μ r v := by
  simp only [isotropicGaussianPDF_def, ProbabilityTheory.gaussianPDFReal_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← neg_sub (r i) (μ i), neg_sq]

@[fun_prop]
theorem measurable_isotropicGaussianPDF {n : ℕ} :
    Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦
      isotropicGaussianPDF p.1 p.2.1 p.2.2 := by
  simp only [isotropicGaussianPDF_def, ProbabilityTheory.gaussianPDFReal_def]
  refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  fun_prop

@[fun_prop]
theorem integrable_isotropicGaussianPDF {n : ℕ} (μ : Fin n → ℝ) (v : ℝ) :
    Integrable fun r : Fin n → ℝ ↦ isotropicGaussianPDF r μ v :=
  Integrable.fin_nat_prod fun i ↦ ProbabilityTheory.integrable_gaussianPDFReal (μ i) v.toNNReal

/-- The isotropic `n`-dimensional Gaussian density integrates to `1` over `ℝ^n` for `0 < v`. -/
theorem integral_isotropicGaussianPDF_eq_one {n : ℕ} (μ : Fin n → ℝ) {v : ℝ} (hv : 0 < v) :
    ∫ r : Fin n → ℝ, isotropicGaussianPDF r μ v = 1 := by
  have hv' : v.toNNReal ≠ 0 := by simpa [pos_iff_ne_zero] using hv
  simp_rw [isotropicGaussianPDF_def]
  rw [MeasureTheory.integral_fin_nat_prod_volume_eq_prod]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one (μ i) hv'

/-- Lebesgue integral of the isotropic `n`-dimensional Gaussian density equals `1` for `0 < v`. -/
theorem lintegral_isotropicGaussianPDF_eq_one {n : ℕ} (μ : Fin n → ℝ) {v : ℝ} (hv : 0 < v) :
    ∫⁻ r : Fin n → ℝ, ENNReal.ofReal (isotropicGaussianPDF r μ v) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_isotropicGaussianPDF μ v)
    (ae_of_all _ fun r ↦ isotropicGaussianPDF_nonneg r μ v),
    integral_isotropicGaussianPDF_eq_one μ hv, ENNReal.ofReal_one]

/-- Channel likelihood density `p_{Y|W}(y | w) = N(y; f(w), σ^2 I_M)`. -/
noncomputable def channelLikelihoodPDF {M : ℕ} (ch : NonlinearChannel M)
    (y w : Fin M → ℝ) : ℝ :=
  isotropicGaussianPDF y (ch.nonlinearity w) (ch.noiseStd ^ 2)

/-- Definitional characterization of `channelLikelihoodPDF`. -/
theorem channelLikelihoodPDF_def {M : ℕ} (ch : NonlinearChannel M) (y w : Fin M → ℝ) :
    channelLikelihoodPDF ch y w =
      isotropicGaussianPDF y (ch.nonlinearity w) (ch.noiseStd ^ 2) :=
  rfl

/-- The channel likelihood density is nonnegative. -/
theorem channelLikelihoodPDF_nonneg {M : ℕ} (ch : NonlinearChannel M) (y w : Fin M → ℝ) :
    0 ≤ channelLikelihoodPDF ch y w :=
  isotropicGaussianPDF_nonneg y (ch.nonlinearity w) (ch.noiseStd ^ 2)

/-- The channel likelihood density is strictly positive when `0 < ch.noiseStd`. -/
theorem channelLikelihoodPDF_pos {M : ℕ} (ch : NonlinearChannel M) {y w : Fin M → ℝ}
    (hσ : 0 < ch.noiseStd) :
    0 < channelLikelihoodPDF ch y w :=
  isotropicGaussianPDF_pos y (ch.nonlinearity w) (sq_pos_of_pos hσ)

/-- Closed-form exponential expression for the nonlinear Gaussian channel likelihood density. -/
theorem channelLikelihoodPDF_eq_exp {M : ℕ} (ch : NonlinearChannel M) (y w : Fin M → ℝ)
    (hσ : 0 < ch.noiseStd) :
    channelLikelihoodPDF ch y w =
      (2 * Real.pi * ch.noiseStd ^ 2) ^ (-(M : ℝ) / 2) *
        Real.exp (-((y - ch.nonlinearity w) ⬝ᵥ (y - ch.nonlinearity w)) /
          (2 * ch.noiseStd ^ 2)) :=
  isotropicGaussianPDF_eq_exp y (ch.nonlinearity w) (sq_pos_of_pos hσ)

/-- The channel likelihood density integrates to `1` over `y : Fin M → ℝ` when
`0 < ch.noiseStd`. -/
theorem integral_channelLikelihoodPDF_eq_one {M : ℕ} (ch : NonlinearChannel M)
    (w : Fin M → ℝ) (hσ : 0 < ch.noiseStd) :
    ∫ y : Fin M → ℝ, channelLikelihoodPDF ch y w = 1 :=
  integral_isotropicGaussianPDF_eq_one (ch.nonlinearity w) (sq_pos_of_pos hσ)

/-- Deterministic Markov kernel mapping `x` to the Dirac measure at `W = H *ᵥ x`. -/
noncomputable def latentWKernel {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) :
    Kernel (Fin N → ℝ) (Fin M → ℝ) :=
  Kernel.deterministic (latentW H) (measurable_latentW H)

@[simp]
theorem latentWKernel_apply {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (x : Fin N → ℝ) :
    latentWKernel H x = Measure.dirac (latentW H x) :=
  rfl

instance isMarkovKernel_latentWKernel {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) :
    IsMarkovKernel (latentWKernel H) := by
  rw [latentWKernel]
  infer_instance

private noncomputable def piKernel {α : Type*} [MeasurableSpace α] :
    ∀ {M : ℕ}, (Fin M → Kernel α ℝ) → Kernel α (Fin M → ℝ)
  | 0, _ => Kernel.const α (Measure.dirac isEmptyElim)
  | _ + 1, κ =>
    ((κ 0) ×ₖ piKernel fun j ↦ κ j.succ).map
      (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm

private instance isMarkovKernel_piKernel {α : Type*} [MeasurableSpace α] :
    ∀ {M : ℕ} (κ : Fin M → Kernel α ℝ) [∀ m, IsMarkovKernel (κ m)],
      IsMarkovKernel (piKernel κ)
  | 0, _, _ => by rw [piKernel]; infer_instance
  | _ + 1, κ, hκ => by
    rw [piKernel]
    let _ := isMarkovKernel_piKernel (fun j ↦ κ j.succ)
    exact Kernel.IsMarkovKernel.map _
      (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm.measurable

private lemma piKernel_apply {α : Type*} [MeasurableSpace α] :
    ∀ {M : ℕ} (κ : Fin M → Kernel α ℝ) [∀ m, IsMarkovKernel (κ m)] (a : α),
      piKernel κ a = Measure.pi fun m ↦ κ m a
  | 0, κ, _, a => by
    rw [piKernel, Kernel.const_apply, Measure.pi_of_empty]
  | M + 1, κ, hκ, a => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℝ) 0
    have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun m ↦ κ m a) 0).symm
    rw [piKernel, Kernel.map_apply _ e.symm.measurable, Kernel.prod_apply,
      piKernel_apply (fun j ↦ κ j.succ) a]
    exact hmp.map_eq

/-- Markov transition kernel `p_{Y|W}(· | w)` mapping latent `w` to the product Gaussian measure
`⨂_m N([f(w)]_m, σ^2)`. -/
noncomputable def channelNoiseKernel {M : ℕ} (ch : NonlinearChannel M)
    (hf : Measurable ch.nonlinearity) : Kernel (Fin M → ℝ) (Fin M → ℝ) where
  toFun w := Measure.pi fun m ↦
    ProbabilityTheory.gaussianReal (ch.nonlinearity w m) (ch.noiseStd ^ 2).toNNReal
  measurable' := by
    let κ : Fin M → Kernel (Fin M → ℝ) ℝ := fun m ↦
      { toFun := fun w ↦
          ProbabilityTheory.gaussianReal (ch.nonlinearity w m) (ch.noiseStd ^ 2).toNNReal
        measurable' := by
          have hm : Measurable fun w ↦ (ch.nonlinearity w m, (ch.noiseStd ^ 2).toNNReal) :=
            ((measurable_pi_apply m).comp hf).prodMk measurable_const
          exact ProbabilityTheory.measurable_gaussianReal.comp hm }
    have hκ : ∀ m, IsMarkovKernel (κ m) := fun m ↦
      ⟨fun w ↦ by change IsProbabilityMeasure (ProbabilityTheory.gaussianReal _ _); infer_instance⟩
    have heq : (fun w ↦ Measure.pi fun m ↦
        ProbabilityTheory.gaussianReal (ch.nonlinearity w m) (ch.noiseStd ^ 2).toNNReal) =
        ⇑(piKernel κ) :=
      funext fun w ↦ (piKernel_apply κ w).symm
    rw [heq]
    exact (piKernel κ).measurable

@[simp]
theorem channelNoiseKernel_apply {M : ℕ} (ch : NonlinearChannel M)
    (hf : Measurable ch.nonlinearity) (w : Fin M → ℝ) :
    channelNoiseKernel ch hf w = Measure.pi fun m ↦
      ProbabilityTheory.gaussianReal (ch.nonlinearity w m) (ch.noiseStd ^ 2).toNNReal :=
  rfl

/-- `channelNoiseKernel` is a Markov kernel for any measurable channel nonlinearity. -/
instance isMarkovKernel_channelNoiseKernel {M : ℕ} (ch : NonlinearChannel M)
    (hf : Measurable ch.nonlinearity) :
    IsMarkovKernel (channelNoiseKernel ch hf) :=
  ⟨fun w ↦ by rw [channelNoiseKernel_apply]; infer_instance⟩

private lemma measurable_ennreal_channelLikelihoodPDF {M : ℕ} (ch : NonlinearChannel M)
    (w : Fin M → ℝ) :
    Measurable fun y : Fin M → ℝ ↦ ENNReal.ofReal (channelLikelihoodPDF ch y w) := by
  refine Measurable.ennreal_ofReal ?_
  simp_rw [channelLikelihoodPDF_def, isotropicGaussianPDF_def]
  exact Finset.measurable_prod Finset.univ fun m _ ↦
    (ProbabilityTheory.measurable_gaussianPDFReal _ _).comp (measurable_pi_apply m)

/-- When `0 < ch.noiseStd`, the channel transition measure at `w` has Lebesgue density
`channelLikelihoodPDF ch · w`. -/
theorem channelNoiseKernel_eq_withDensity {M : ℕ} (ch : NonlinearChannel M)
    (hf : Measurable ch.nonlinearity) (hσ : 0 < ch.noiseStd) (w : Fin M → ℝ) :
    channelNoiseKernel ch hf w =
      volume.withDensity fun y ↦ ENNReal.ofReal (channelLikelihoodPDF ch y w) := by
  have hv : (ch.noiseStd ^ 2).toNNReal ≠ 0 := by simp [hσ.ne']
  rw [channelNoiseKernel_apply]
  refine Measure.pi_eq fun s hs ↦ ?_
  have hmeas_pdf := measurable_ennreal_channelLikelihoodPDF ch w
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  let g : Fin M → ℝ → ℝ := fun m x ↦
    (s m).indicator (ProbabilityTheory.gaussianPDFReal (ch.nonlinearity w m)
      (ch.noiseStd ^ 2).toNNReal) x
  have hg_nonneg : ∀ m x, 0 ≤ g m x := fun m x ↦
    Set.indicator_nonneg (fun _ _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg _ _ _) x
  have hg_int : ∀ m, Integrable (g m) := fun m ↦
    (ProbabilityTheory.integrable_gaussianPDFReal _ _).indicator (hs m)
  have hind_eq : (Set.univ.pi s).indicator
      (fun y ↦ ENNReal.ofReal (channelLikelihoodPDF ch y w)) =
      fun y ↦ ENNReal.ofReal (∏ m : Fin M, g m (y m)) := by
    ext y
    by_cases hy : y ∈ Set.univ.pi s
    · have hym : ∀ m, y m ∈ s m := fun m ↦ hy m (Set.mem_univ m)
      simp [hy, hym, g, channelLikelihoodPDF_def, isotropicGaussianPDF_def]
    · obtain ⟨m₀, _, hm₀⟩ : ∃ m ∈ Set.univ, y m ∉ s m := by
        simpa [Set.mem_pi] using hy
      have hprod_zero : (∏ m : Fin M, g m (y m)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ m₀) (by simp [g, hm₀])
      simp [hy, hprod_zero]
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs), hind_eq]
  have hprod_int : Integrable (fun y : Fin M → ℝ ↦ ∏ m : Fin M, g m (y m)) :=
    Integrable.fin_nat_prod hg_int
  have hprod_nonneg : 0 ≤ᵐ[volume] fun y : Fin M → ℝ ↦ ∏ m : Fin M, g m (y m) :=
    ae_of_all _ fun y ↦ Finset.prod_nonneg fun m _ ↦ hg_nonneg m (y m)
  rw [← ofReal_integral_eq_lintegral_ofReal hprod_int hprod_nonneg,
    MeasureTheory.integral_fin_nat_prod_volume_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun m _ ↦ integral_nonneg (hg_nonneg m))]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero _ hv, withDensity_apply _ (hs m),
    ← lintegral_indicator (hs m)]
  have h_ind_m : (s m).indicator (ProbabilityTheory.gaussianPDF (ch.nonlinearity w m)
      (ch.noiseStd ^ 2).toNNReal) = fun x ↦ ENNReal.ofReal (g m x) := by
    ext x
    by_cases hx : x ∈ s m <;> simp [g, hx, ProbabilityTheory.gaussianPDF_def]
  rw [h_ind_m, ofReal_integral_eq_lintegral_ofReal (hg_int m) (ae_of_all _ (hg_nonneg m))]

/-- Bochner integration against `channelNoiseKernel` reduces to Lebesgue integration weighted by
`channelLikelihoodPDF` whenever `0 < ch.noiseStd`. -/
theorem integral_channelNoiseKernel_eq {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ch : NonlinearChannel M) (hf : Measurable ch.nonlinearity) (hσ : 0 < ch.noiseStd)
    (w : Fin M → ℝ) (g : (Fin M → ℝ) → E) :
    ∫ y, g y ∂(channelNoiseKernel ch hf w) =
      ∫ y, channelLikelihoodPDF ch y w • g y := by
  rw [channelNoiseKernel_eq_withDensity ch hf hσ w,
    integral_withDensity_eq_integral_toReal_smul (measurable_ennreal_channelLikelihoodPDF ch w)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (channelLikelihoodPDF_nonneg ch y w)]

/-- Joint probability measure of `(X, W, Y)` on `(Fin N → ℝ) × (Fin M → ℝ) × (Fin M → ℝ)`
factoring as `P_X(dx) · δ_{H x}(dw) · p_{Y|W}(dy | w)`. -/
noncomputable def jointChannelMeasure {M N : ℕ} (P_X : Measure (Fin N → ℝ))
    (H : Matrix (Fin M) (Fin N) ℝ) (ch : NonlinearChannel M)
    (hf : Measurable ch.nonlinearity) :
    Measure ((Fin N → ℝ) × (Fin M → ℝ) × (Fin M → ℝ)) :=
  P_X ⊗ₘ (latentWKernel H ⊗ₖ (channelNoiseKernel ch hf).prodMkLeft (Fin N → ℝ))

/-- When `P_X` is a probability measure and `ch.nonlinearity` is measurable, `jointChannelMeasure`
is a probability measure. -/
instance isProbabilityMeasure_jointChannelMeasure {M N : ℕ} (P_X : Measure (Fin N → ℝ))
    [IsProbabilityMeasure P_X] (H : Matrix (Fin M) (Fin N) ℝ) (ch : NonlinearChannel M)
    (hf : Measurable ch.nonlinearity) :
    IsProbabilityMeasure (jointChannelMeasure P_X H ch hf) := by
  unfold jointChannelMeasure
  infer_instance

/-- The first marginal of `jointChannelMeasure` recovers the prior `P_X`. -/
theorem fst_jointChannelMeasure {M N : ℕ} (P_X : Measure (Fin N → ℝ))
    [IsProbabilityMeasure P_X] (H : Matrix (Fin M) (Fin N) ℝ) (ch : NonlinearChannel M)
    (hf : Measurable ch.nonlinearity) :
    (jointChannelMeasure P_X H ch hf).fst = P_X := by
  rw [jointChannelMeasure, Measure.fst_compProd]

/-- Almost surely under `jointChannelMeasure`, the latent variable equals `W = H *ᵥ X`. -/
theorem ae_latentW_jointChannelMeasure {M N : ℕ} (P_X : Measure (Fin N → ℝ))
    (H : Matrix (Fin M) (Fin N) ℝ) (ch : NonlinearChannel M)
    (hf : Measurable ch.nonlinearity) :
    ∀ᵐ ω ∂(jointChannelMeasure P_X H ch hf), ω.2.1 = latentW H ω.1 := by
  rw [jointChannelMeasure]
  refine Measure.ae_compProd_of_ae_ae ?_ ?_
  · exact measurableSet_eq_fun (measurable_fst.comp measurable_snd)
      ((measurable_latentW H).comp measurable_fst)
  · refine ae_of_all _ fun x ↦ ?_
    rw [Kernel.compProd_apply_eq_compProd_sectR, latentWKernel_apply]
    have hae : ∀ᵐ w ∂(Measure.dirac (latentW H x)), w = latentW H x := by simp
    exact Measure.ae_compProd_of_ae_fst
      ((Kernel.prodMkLeft (Fin N → ℝ) (channelNoiseKernel ch hf)).sectR x)
      (p := fun w : Fin M → ℝ ↦ w = latentW H x)
      (measurableSet_eq_fun measurable_id measurable_const) hae

/-- **Markov chain property `X ⊥ᵢ Y | W`**: under `jointChannelMeasure`, the transmitted signal `X`
and the received signal `Y` are conditionally independent given the latent linear mixture `W`. -/
theorem condIndepFun_jointChannelMeasure {M N : ℕ} (P_X : Measure (Fin N → ℝ))
    [IsProbabilityMeasure P_X] (H : Matrix (Fin M) (Fin N) ℝ) (ch : NonlinearChannel M)
    (hf : Measurable ch.nonlinearity) :
    (fun ω : (Fin N → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) ↦ ω.1)
      ⟂ᵢ[fun ω ↦ ω.2.1, measurable_fst.comp measurable_snd;
        jointChannelMeasure P_X H ch hf]
      (fun ω ↦ ω.2.2) := by
  let μ := jointChannelMeasure P_X H ch hf
  let X : (Fin N → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) → (Fin N → ℝ) := Prod.fst
  let W : (Fin N → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) → (Fin M → ℝ) := fun ω ↦ ω.2.1
  let Y : (Fin N → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) → (Fin M → ℝ) := fun ω ↦ ω.2.2
  have hX : Measurable X := measurable_fst
  have hW : Measurable W := measurable_fst.comp measurable_snd
  have hY : Measurable Y := measurable_snd.comp measurable_snd
  rw [condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hY hX hW]
  let κ₁ := latentWKernel H
  let κ₂ := channelNoiseKernel ch hf
  let ν := P_X ⊗ₘ κ₁
  have h_assoc : μ.map MeasurableEquiv.prodAssoc.symm =
      ν ⊗ₘ κ₂.prodMkLeft (Fin N → ℝ) :=
    Measure.compProd_assoc
  have h_wxy : μ.map (fun ω ↦ ((W ω, X ω), Y ω)) =
      ν.map Prod.swap ⊗ₘ κ₂.prodMkRight (Fin N → ℝ) := by
    have hcomp : (fun ω ↦ ((W ω, X ω), Y ω)) =
        (Prod.map Prod.swap id) ∘ MeasurableEquiv.prodAssoc.symm := by
      ext ω <;> rfl
    rw [hcomp, ← Measure.map_map (measurable_swap.prodMap measurable_id)
      MeasurableEquiv.prodAssoc.symm.measurable, h_assoc]
    have hcomap : κ₂.prodMkLeft (Fin N → ℝ) =
        (κ₂.prodMkRight (Fin N → ℝ)).comap Prod.swap measurable_swap :=
      rfl
    rw [hcomap]
    exact Measure.map_prodMap_compProd_comap ν (κ₂.prodMkRight (Fin N → ℝ)) measurable_swap
  have h_wx : μ.map (fun ω ↦ (W ω, X ω)) = ν.map Prod.swap := by
    have hfst : (fun ω ↦ (W ω, X ω)) = Prod.fst ∘ (fun ω ↦ ((W ω, X ω), Y ω)) := rfl
    rw [hfst, ← Measure.map_map measurable_fst ((hW.prodMk hX).prodMk hY), h_wxy]
    exact Measure.fst_compProd (ν.map Prod.swap) (κ₂.prodMkRight (Fin N → ℝ))
  have h_cd_wx : condDistrib Y (fun ω ↦ (W ω, X ω)) μ =ᵐ[μ.map (fun ω ↦ (W ω, X ω))]
      κ₂.prodMkRight (Fin N → ℝ) := by
    refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (hW.prodMk hX) hY ?_
    rw [h_wxy, h_wx]
  have h_wy : μ.map (fun ω ↦ (W ω, Y ω)) = μ.map W ⊗ₘ κ₂ := by
    have hcomp : (fun ω ↦ (W ω, Y ω)) =
        (Prod.map Prod.fst id) ∘ (fun ω ↦ ((W ω, X ω), Y ω)) :=
      rfl
    rw [hcomp, ← Measure.map_map (measurable_fst.prodMap measurable_id)
      ((hW.prodMk hX).prodMk hY), h_wxy, ← h_wx]
    have hcomap : κ₂.prodMkRight (Fin N → ℝ) = κ₂.comap Prod.fst measurable_fst := rfl
    rw [hcomap, Measure.map_prodMap_compProd_comap _ κ₂ measurable_fst,
      Measure.map_map measurable_fst (hW.prodMk hX)]
    rfl
  have h_cd_w : condDistrib Y W μ =ᵐ[μ.map W] κ₂ :=
    condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hW hY h_wy
  have h_cd_w_lift : (condDistrib Y W μ).prodMkRight (Fin N → ℝ) =ᵐ[μ.map (fun ω ↦ (W ω, X ω))]
      κ₂.prodMkRight (Fin N → ℝ) := by
    have hw_fst : μ.map W = (μ.map (fun ω ↦ (W ω, X ω))).map Prod.fst := by
      rw [Measure.map_map measurable_fst (hW.prodMk hX)]
      rfl
    rw [hw_fst] at h_cd_w
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h_cd_w] with p hp
    simp only [Kernel.prodMkRight_apply, hp]
  exact h_cd_wx.trans h_cd_w_lift.symm

/-! ### Random Mixing Matrix Measure and Concrete Rate-1/2 Code Witness -/

/-- Probability measure on `M × N` real matrices with i.i.d. `N(0, 1/M)` entries. -/
noncomputable def iidGaussianMatrixMeasure (M N : ℕ) : Measure (Matrix (Fin M) (Fin N) ℝ) :=
  (Measure.pi fun _ : Fin M × Fin N ↦
    ProbabilityTheory.gaussianReal 0 ((M : ℝ)⁻¹).toNNReal).map
    fun f ↦ Matrix.of fun i j ↦ f (i, j)

private lemma measurable_toMatrix (M N : ℕ) :
    Measurable fun f : Fin M × Fin N → ℝ ↦ Matrix.of fun i j ↦ f (i, j) :=
  Matrix.measurable_iff.mpr fun i j ↦ measurable_pi_apply (i, j)

/-- `iidGaussianMatrixMeasure M N` is a probability measure for all dimensions `M, N`. -/
instance isProbabilityMeasure_iidGaussianMatrixMeasure (M N : ℕ) :
    IsProbabilityMeasure (iidGaussianMatrixMeasure M N) :=
  ⟨by rw [iidGaussianMatrixMeasure, Measure.map_apply (measurable_toMatrix M N) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Each entry `(i, j)` of a matrix drawn from `iidGaussianMatrixMeasure M N` has law
`N(0, 1/M)`. -/
theorem hasLaw_iidGaussianMatrixMeasure_entry (M N : ℕ) (i : Fin M) (j : Fin N) :
    HasLaw (fun H : Matrix (Fin M) (Fin N) ℝ ↦ H i j)
      (ProbabilityTheory.gaussianReal 0 ((M : ℝ)⁻¹).toNNReal)
      (iidGaussianMatrixMeasure M N) := by
  refine ⟨Matrix.measurable_apply.aemeasurable, ?_⟩
  rw [iidGaussianMatrixMeasure, AEMeasurable.map_map_of_aemeasurable
    Matrix.measurable_apply.aemeasurable (measurable_toMatrix M N).aemeasurable]
  exact (MeasureTheory.measurePreserving_eval _ (i, j)).map_eq

/-- Every entry of a matrix drawn from `iidGaussianMatrixMeasure M N` has mean `0`. -/
theorem integral_iidGaussianMatrixMeasure_entry (M N : ℕ) (i : Fin M) (j : Fin N) :
    ∫ H : Matrix (Fin M) (Fin N) ℝ, H i j ∂(iidGaussianMatrixMeasure M N) = 0 := by
  rw [(hasLaw_iidGaussianMatrixMeasure_entry M N i j).integral_eq,
    ProbabilityTheory.integral_id_gaussianReal]

/-- Every entry of a matrix drawn from `iidGaussianMatrixMeasure M N` has variance `1 / M`. -/
theorem variance_iidGaussianMatrixMeasure_entry (M N : ℕ) (i : Fin M) (j : Fin N) :
    Var[fun H : Matrix (Fin M) (Fin N) ℝ ↦ H i j; iidGaussianMatrixMeasure M N] =
      1 / (M : ℝ) := by
  rw [(hasLaw_iidGaussianMatrixMeasure_entry M N i j).variance_eq,
    ProbabilityTheory.variance_id_gaussianReal, Real.coe_toNNReal _ (by positivity), one_div]

/-- For `0 < M`, every entry of a matrix drawn from `iidGaussianMatrixMeasure M N` has strictly
positive variance `1 / M`. -/
theorem variance_iidGaussianMatrixMeasure_entry_pos {M N : ℕ} (hM : 0 < M)
    (i : Fin M) (j : Fin N) :
    0 < Var[fun H : Matrix (Fin M) (Fin N) ℝ ↦ H i j; iidGaussianMatrixMeasure M N] := by
  rw [variance_iidGaussianMatrixMeasure_entry]
  positivity

/-- The entries of a matrix drawn from `iidGaussianMatrixMeasure M N` are mutually independent. -/
theorem iIndepFun_iidGaussianMatrixMeasure_entry (M N : ℕ) :
    iIndepFun (fun p : Fin M × Fin N ↦ fun H : Matrix (Fin M) (Fin N) ℝ ↦ H p.1 p.2)
      (iidGaussianMatrixMeasure M N) := by
  rw [ProbabilityTheory.iIndepFun_iff_hasLaw_pi_pi
    (X := fun (p : Fin M × Fin N) (H : Matrix (Fin M) (Fin N) ℝ) ↦ H p.1 p.2)
    (fun p ↦ hasLaw_iidGaussianMatrixMeasure_entry M N p.1 p.2)]
  refine ⟨Measurable.aemeasurable (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply), ?_⟩
  rw [iidGaussianMatrixMeasure, Measure.map_map
    (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply) (measurable_toMatrix M N)]
  have hid : ((fun (H : Matrix (Fin M) (Fin N) ℝ) (p : Fin M × Fin N) ↦ H p.1 p.2) ∘
      fun f : Fin M × Fin N → ℝ ↦ Matrix.of fun i j ↦ f (i, j)) = id := by
    ext f ⟨i, j⟩
    rfl
  rw [hid, Measure.map_id]

/-- Concrete `[6, 3, 3]_2` systematic rate-1/2 parity-check code with parity-check matrix
`[A | I_3]` over `ZMod 2`. -/
def concreteRateHalfCode : ParityCheckCode 3 6 where
  parityMatrix := Matrix.of fun j i ↦
    match j.1, i.1 with
    | 0, 1 | 0, 2 | 0, 3 => 1
    | 1, 0 | 1, 2 | 1, 4 => 1
    | 2, 0 | 2, 1 | 2, 5 => 1
    | _, _ => 0

/-- The rows of `concreteRateHalfCode.parityMatrix` are linearly independent over `ZMod 2`. -/
theorem concreteRateHalfCode_linearIndependent_row :
    LinearIndependent (ZMod 2) concreteRateHalfCode.parityMatrix.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hcol (c : Fin 6) : (∑ r : Fin 3, g r * concreteRateHalfCode.parityMatrix r c) = 0 := by
    have := congrFun hg c
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  fin_cases j
  · simpa [concreteRateHalfCode, Fin.sum_univ_three] using hcol 3
  · simpa [concreteRateHalfCode, Fin.sum_univ_three] using hcol 4
  · simpa [concreteRateHalfCode, Fin.sum_univ_three] using hcol 5

/-- The parity-check matrix of `concreteRateHalfCode` has full row rank `3`. -/
theorem concreteRateHalfCode_rank :
    concreteRateHalfCode.parityMatrix.rank = 3 := by
  rw [Matrix.rank_eq_finrank_span_row,
    finrank_span_eq_card concreteRateHalfCode_linearIndependent_row, Fintype.card_fin]

/-- Explicit nonzero binary codeword `(1, 0, 0, 0, 1, 1)` of `concreteRateHalfCode`. -/
def concreteBinaryCodeword : Fin 6 → ZMod 2
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 1

/-- Explicit non-constant BPSK codeword `(-1, +1, +1, +1, -1, -1)` of `concreteRateHalfCode`. -/
def concreteCodeword : Fin 6 → ℝ :=
  bpskVec concreteBinaryCodeword

theorem isBinaryCodeword_concreteBinaryCodeword :
    IsBinaryCodeword concreteRateHalfCode concreteBinaryCodeword := by
  rw [isBinaryCodeword_iff_forall_sum_eq_zero]
  intro j
  fin_cases j <;> decide

/-- `concreteCodeword` is a valid BPSK codeword of `concreteRateHalfCode`. -/
theorem isCodeword_concreteCodeword :
    IsCodeword concreteRateHalfCode concreteCodeword :=
  (isCodeword_bpskVec_iff concreteRateHalfCode concreteBinaryCodeword).mpr
    isBinaryCodeword_concreteBinaryCodeword

/-- `concreteCodeword` is not the all-ones vector. -/
theorem concreteCodeword_ne_all_one :
    concreteCodeword ≠ fun _ ↦ 1 := by
  intro h
  have h0 := congrFun h 0
  norm_num [concreteCodeword, concreteBinaryCodeword] at h0

/-- The BPSK codeword finset of `concreteRateHalfCode` is nonempty. -/
theorem nonempty_codewordFinset_concreteRateHalfCode :
    (codewordFinset concreteRateHalfCode).Nonempty :=
  ⟨concreteCodeword, (mem_codewordFinset_iff _ _).mpr isCodeword_concreteCodeword⟩

end Papers.arxiv_2604_19061
