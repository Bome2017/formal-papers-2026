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

public import PaperLib.Analysis.Toeplitz.Basic
public import PaperLib.NumericalAnalysis.SaddlePoint.Stabilized
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# BPSK Channel Model and Quadratic Gaussian Noise-Effect Metric

Formalizes the BPSK transmission model over correlated additive Gaussian noise
(`arXiv:2607.28363v1`), the equivalence of maximum-likelihood (ML), maximum a posteriori (MAP)
under a uniform codebook prior, and minimum-energy decoding using
`TauCeti.Probability.multivariateGaussianPDFReal`, the exact quadratic pseudo-Boolean
representation of the Gaussian negative log-likelihood over binary noise-effect patterns, the
precision-induced interaction graph, the banded expansion for bounded half-bandwidth precision
matrices, and affine order-equivalence of candidate metrics.

## Main declarations
- `bitToReal`, `bpskMod`, `hardDecision`, `hardDecisionRef`, `candidateWord`,
  `candidateWordEquiv`, `bpskNoiseEffect`
- `quadEnergy`, `candidateEnergy`, `codewordEnergy`, `IsMLCodeword`, `uniformPosterior`,
  `IsMAPCodeword`, `IsMinEnergyCodeword`
- `isMLCodeword_iff_isMinEnergyCodeword`, `isMAPCodeword_iff_isMLCodeword`,
  `neg_log_multivariateGaussianPDFReal_eq`
- `residualRef`, `unaryCoeff`, `pairwiseCoeff`, `quadMetric`,
  `candidateEnergy_eq_zero_add_quadMetric`
- `precisionGraph`, `pairwiseCoeff_ne_zero_iff`, `abs_pairwiseCoeff_eq`,
  `quadMetric_eq_sum_edgeFinset`
- `quadMetric_eq_banded`, `AreOrderEquivalent`
- `benchmarkPrecision`, `benchmark_witness`

## Source correspondence
- Channel model, hard decision, and Hadamard noise-effect factorization (`arXiv:2607.28363v1`):
  `sec:model`, `eq:xz_def`
- Gaussian negative log-likelihood and ML/MAP decision rule: `eq:energy`, `eq:ml_codeword`
- Quadratic pseudo-Boolean expansion and coefficients: `sec:metric`, `eq:residual_linear`,
  `eq:energy_expand`, `prop:quadratic_metric`, `eq:energy_decomposition`, `eq:quadratic_metric`,
  `eq:alpha`, `eq:beta`, `app:proof_prop_quadratic_metric`
- Precision-induced interaction graph: `rem:precision_graph`
- Half-bandwidth and banded energy expansion: `def:half_bandwidth`, `eq:banded_metric`
- Order-equivalent candidate metrics: `rem:finite_block_metric_equivalence`

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2607_28363

open scoped BigOperators Matrix RealInnerProductSpace
open TauCeti.Probability

section BinaryAndBPSK

/-- Embeds a binary coordinate `b : ZMod 2` into `ℝ` as `0` or `1`. -/
def bitToReal (b : ZMod 2) : ℝ := (b.val : ℝ)

/-- Definitional unfolding lemma for `bitToReal`. -/
theorem bitToReal_def (b : ZMod 2) : bitToReal b = (b.val : ℝ) := by rfl

@[simp]
theorem bitToReal_zero : bitToReal 0 = 0 := by
  rw [bitToReal_def, ZMod.val_zero, Nat.cast_zero]

@[simp]
theorem bitToReal_one : bitToReal 1 = 1 := by
  have h : (1 : ZMod 2).val = 1 := by decide
  rw [bitToReal_def, h, Nat.cast_one]

/-- Every embedded binary coordinate equals `0` or `1`. -/
theorem bitToReal_eq_zero_or_one (b : ZMod 2) : bitToReal b = 0 ∨ bitToReal b = 1 := by
  have hlt : b.val < 2 := ZMod.val_lt b
  rcases (by omega : b.val = 0 ∨ b.val = 1) with h | h
  · left; simp [bitToReal_def, h]
  · right; simp [bitToReal_def, h]

/-- Binary idempotence in `ℝ`: `bitToReal b ^ 2 = bitToReal b`. -/
@[simp]
theorem bitToReal_sq (b : ZMod 2) : bitToReal b ^ 2 = bitToReal b := by
  rcases bitToReal_eq_zero_or_one b with h | h <;> rw [h] <;> norm_num

/-- Product of an embedded binary coordinate with itself equals itself. -/
@[simp]
theorem bitToReal_mul_self (b : ZMod 2) : bitToReal b * bitToReal b = bitToReal b := by
  rw [← sq, bitToReal_sq]

/-- Embedded binary coordinates are nonnegative. -/
theorem bitToReal_nonneg (b : ZMod 2) : 0 ≤ bitToReal b := by
  rcases bitToReal_eq_zero_or_one b with h | h
  · rw [h]
  · rw [h]; norm_num

/-- Embedded binary coordinates are at most `1`. -/
theorem bitToReal_le_one (b : ZMod 2) : bitToReal b ≤ 1 := by
  rcases bitToReal_eq_zero_or_one b with h | h
  · rw [h]; norm_num
  · rw [h]

/-- Injectivity of `bitToReal`. -/
theorem bitToReal_injective : Function.Injective bitToReal :=
  fun _ _ h ↦ ZMod.val_injective 2 (Nat.cast_injective h)

/-- Multiplicative character identity relating `ZMod 2` addition to `{-1, 1}` multiplication. -/
theorem one_sub_two_mul_bitToReal_add (a b : ZMod 2) :
    1 - 2 * bitToReal (a + b) = (1 - 2 * bitToReal a) * (1 - 2 * bitToReal b) := by
  have ha : a = 0 ∨ a = 1 := by
    have := ZMod.val_lt a
    rcases (by omega : a.val = 0 ∨ a.val = 1) with h | h
    · left; exact ZMod.val_injective 2 h
    · right; exact ZMod.val_injective 2 h
  have hb : b = 0 ∨ b = 1 := by
    have := ZMod.val_lt b
    rcases (by omega : b.val = 0 ∨ b.val = 1) with h | h
    · left; exact ZMod.val_injective 2 h
    · right; exact ZMod.val_injective 2 h
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp
  · simp
  · simp
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, bitToReal_zero, bitToReal_one]; norm_num

/-- Absolute difference of embedded binary coordinates lies in `{0, 1}`. -/
theorem abs_bitToReal_sub_eq_zero_or_one (a b : ZMod 2) :
    |bitToReal a - bitToReal b| = 0 ∨ |bitToReal a - bitToReal b| = 1 := by
  rcases bitToReal_eq_zero_or_one a with ha | ha <;>
    rcases bitToReal_eq_zero_or_one b with hb | hb <;> rw [ha, hb] <;> norm_num

/-- Absolute difference of embedded binary coordinates equals `1` if and only if they differ. -/
theorem abs_bitToReal_sub_eq_ite (a b : ZMod 2) :
    |bitToReal a - bitToReal b| = if a = b then 0 else 1 := by
  by_cases h : a = b
  · subst h; simp
  · simp only [h, ↓reduceIte]
    rcases bitToReal_eq_zero_or_one a with ha | ha <;>
      rcases bitToReal_eq_zero_or_one b with hb | hb
    · exact absurd (bitToReal_injective (ha.trans hb.symm)) h
    · rw [ha, hb]; norm_num
    · rw [ha, hb]; norm_num
    · exact absurd (bitToReal_injective (ha.trans hb.symm)) h

/-- BPSK modulation mapping `x(c) = (1 - 2 c_0, ..., 1 - 2 c_{n-1})ᵀ` into
`EuclideanSpace ℝ (Fin n)`. -/
def bpskMod {n : ℕ} (c : Fin n → ZMod 2) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ 1 - 2 * bitToReal (c i))

/-- Definitional unfolding lemma for `bpskMod`. -/
theorem bpskMod_def {n : ℕ} (c : Fin n → ZMod 2) :
    bpskMod c = WithLp.toLp 2 (fun i ↦ 1 - 2 * bitToReal (c i)) := by rfl

@[simp]
theorem bpskMod_apply {n : ℕ} (c : Fin n → ZMod 2) (i : Fin n) :
    bpskMod c i = 1 - 2 * bitToReal (c i) := by rfl

/-- Each coordinate of `bpskMod c` lies in `{1, -1}`. -/
theorem bpskMod_apply_eq_one_or_neg_one {n : ℕ} (c : Fin n → ZMod 2) (i : Fin n) :
    bpskMod c i = 1 ∨ bpskMod c i = -1 := by
  rcases bitToReal_eq_zero_or_one (c i) with h | h
  · left; rw [bpskMod_apply, h]; norm_num
  · right; rw [bpskMod_apply, h]; norm_num

theorem bpskMod_apply_sq {n : ℕ} (c : Fin n → ZMod 2) (i : Fin n) :
    bpskMod c i ^ 2 = 1 := by
  rcases bpskMod_apply_eq_one_or_neg_one c i with h | h <;> rw [h] <;> norm_num

theorem abs_bpskMod_apply {n : ℕ} (c : Fin n → ZMod 2) (i : Fin n) :
    |bpskMod c i| = 1 := by
  rcases bpskMod_apply_eq_one_or_neg_one c i with h | h <;> rw [h] <;> norm_num

/-- Squared Euclidean norm of any BPSK-modulated vector equals `n`. -/
theorem norm_sq_bpskMod {n : ℕ} (c : Fin n → ZMod 2) :
    ‖bpskMod c‖ ^ 2 = (n : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs, sq_abs, bpskMod_apply_sq]
  simp

/-- Euclidean norm of any BPSK-modulated vector equals `Real.sqrt n`. -/
theorem norm_bpskMod {n : ℕ} (c : Fin n → ZMod 2) :
    ‖bpskMod c‖ = Real.sqrt n := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_bpskMod]

/-- Injectivity of BPSK modulation `bpskMod`. -/
theorem bpskMod_injective {n : ℕ} : Function.Injective (bpskMod (n := n)) := by
  intro c₁ c₂ h
  ext i
  have hi : bpskMod c₁ i = bpskMod c₂ i := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) h
  simp only [bpskMod_apply, sub_right_inj, mul_eq_mul_left_iff, OfNat.ofNat_ne_zero,
    or_false] at hi
  exact bitToReal_injective hi

/-- BPSK modulation turns componentwise `ZMod 2` addition into coordinatewise real
multiplication. -/
theorem bpskMod_add {n : ℕ} (a b : Fin n → ZMod 2) (i : Fin n) :
    bpskMod (a + b) i = bpskMod a i * bpskMod b i := by
  rw [bpskMod_apply, bpskMod_apply, bpskMod_apply]
  exact one_sub_two_mul_bitToReal_add (a i) (b i)

/-- Coordinatewise hard-decision binary word `y` for a received real vector `r`, resolving ties
`r i = 0` to `0`. -/
noncomputable def hardDecision {n : ℕ} (r : EuclideanSpace ℝ (Fin n)) : Fin n → ZMod 2 :=
  fun i ↦ if 0 ≤ r i then 0 else 1

/-- Definitional unfolding lemma for `hardDecision`. -/
theorem hardDecision_def {n : ℕ} (r : EuclideanSpace ℝ (Fin n)) :
    hardDecision r = fun i ↦ if 0 ≤ r i then 0 else 1 := by rfl

@[simp]
theorem hardDecision_apply {n : ℕ} (r : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hardDecision r i = if 0 ≤ r i then 0 else 1 := by rfl

/-- BPSK-modulated hard-decision reference vector `s = x(y)` associated with `r`. -/
noncomputable def hardDecisionRef {n : ℕ} (r : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  bpskMod (hardDecision r)

/-- Definitional unfolding lemma for `hardDecisionRef`. -/
theorem hardDecisionRef_def {n : ℕ} (r : EuclideanSpace ℝ (Fin n)) :
    hardDecisionRef r = bpskMod (hardDecision r) := by rfl

@[simp]
theorem hardDecisionRef_apply {n : ℕ} (r : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hardDecisionRef r i = if 0 ≤ r i then 1 else -1 := by
  rw [hardDecisionRef_def, bpskMod_apply, hardDecision_apply]
  split_ifs <;> norm_num

/-- Multiplying the hard-decision reference sign `s_i` by `r_i` yields `|r_i|`. -/
theorem hardDecisionRef_mul_self {n : ℕ} (r : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hardDecisionRef r i * r i = |r i| := by
  rw [hardDecisionRef_apply]
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

theorem hardDecisionRef_sq {n : ℕ} (r : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hardDecisionRef r i ^ 2 = 1 := by
  rw [hardDecisionRef_def, bpskMod_apply_sq]

theorem abs_hardDecisionRef_apply {n : ℕ} (r : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |hardDecisionRef r i| = 1 := by
  rw [hardDecisionRef_def, abs_bpskMod_apply]

theorem hardDecisionRef_ne_zero {n : ℕ} (r : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hardDecisionRef r i ≠ 0 := by
  intro h
  have hsq := hardDecisionRef_sq r i
  rw [h] at hsq
  norm_num at hsq

/-- Candidate binary word `y + z` induced by hard-decision word `y` and binary noise-effect
pattern `z`. -/
def candidateWord {n : ℕ} (y z : Fin n → ZMod 2) : Fin n → ZMod 2 := y + z

/-- Definitional unfolding lemma for `candidateWord`. -/
theorem candidateWord_def {n : ℕ} (y z : Fin n → ZMod 2) :
    candidateWord y z = y + z := by rfl

@[simp]
theorem candidateWord_apply {n : ℕ} (y z : Fin n → ZMod 2) (i : Fin n) :
    candidateWord y z i = y i + z i := by rfl

@[simp]
theorem candidateWord_zero {n : ℕ} (y : Fin n → ZMod 2) :
    candidateWord y 0 = y := by
  rw [candidateWord_def, add_zero]

@[simp]
theorem candidateWord_self {n : ℕ} (y : Fin n → ZMod 2) :
    candidateWord y y = 0 := by
  ext i
  rw [candidateWord_apply, Pi.zero_apply, CharTwo.add_self_eq_zero]

/-- Adding a fixed binary word `y` over `ZMod 2` is an involution. -/
theorem candidateWord_involutive {n : ℕ} (y : Fin n → ZMod 2) :
    Function.Involutive (candidateWord y) := by
  intro z
  ext i
  rw [candidateWord_apply, candidateWord_apply, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- Bijection on `Fin n → ZMod 2` mapping a noise-effect pattern `z` to `y + z`. -/
def candidateWordEquiv {n : ℕ} (y : Fin n → ZMod 2) :
    (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) where
  toFun := candidateWord y
  invFun := candidateWord y
  left_inv := candidateWord_involutive y
  right_inv := candidateWord_involutive y

@[simp]
theorem candidateWordEquiv_apply {n : ℕ} (y z : Fin n → ZMod 2) :
    candidateWordEquiv y z = candidateWord y z := by rfl

@[simp]
theorem candidateWordEquiv_symm {n : ℕ} (y : Fin n → ZMod 2) :
    (candidateWordEquiv y).symm = candidateWordEquiv y := by rfl

/-- Observation-dependent parameterization property: `z = y(r) + c` equals `1` at coordinate `i`
if and only if `c` differs from `y(r)` at coordinate `i`. -/
theorem candidateWord_eq_one_iff_ne {n : ℕ} (y c : Fin n → ZMod 2) (i : Fin n) :
    candidateWord y c i = 1 ↔ c i ≠ y i := by
  rw [candidateWord_apply]
  have hy : y i = 0 ∨ y i = 1 := by
    have := ZMod.val_lt (y i)
    rcases (by omega : (y i).val = 0 ∨ (y i).val = 1) with h | h
    · left; exact ZMod.val_injective 2 h
    · right; exact ZMod.val_injective 2 h
  have hc : c i = 0 ∨ c i = 1 := by
    have := ZMod.val_lt (c i)
    rcases (by omega : (c i).val = 0 ∨ (c i).val = 1) with h | h
    · left; exact ZMod.val_injective 2 h
    · right; exact ZMod.val_injective 2 h
  rcases hy with hy | hy <;> rcases hc with hc | hc <;> rw [hy, hc] <;> decide

/-- BPSK-modulated vector `x_z = x(y + z)` associated with received vector `r` and binary
noise-effect pattern `z`. -/
noncomputable def bpskNoiseEffect {n : ℕ} (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    EuclideanSpace ℝ (Fin n) :=
  bpskMod (candidateWord (hardDecision r) z)

/-- Definitional unfolding lemma for `bpskNoiseEffect`. -/
theorem bpskNoiseEffect_def {n : ℕ} (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    bpskNoiseEffect r z = bpskMod (candidateWord (hardDecision r) z) := by rfl

/-- Hadamard product representation `x_z = s ⊙ (1 - 2 zᵀ)` of the noise-effect BPSK vector. -/
theorem bpskNoiseEffect_apply_eq_hadamard {n : ℕ} (r : EuclideanSpace ℝ (Fin n))
    (z : Fin n → ZMod 2) (i : Fin n) :
    bpskNoiseEffect r z i = hardDecisionRef r i * (1 - 2 * bitToReal (z i)) := by
  rw [bpskNoiseEffect_def, candidateWord_def, bpskMod_add, bpskMod_apply z i,
    ← hardDecisionRef_def]

@[simp]
theorem bpskNoiseEffect_zero {n : ℕ} (r : EuclideanSpace ℝ (Fin n)) :
    bpskNoiseEffect r 0 = hardDecisionRef r := by
  rw [bpskNoiseEffect_def, candidateWord_zero, hardDecisionRef_def]

@[simp]
theorem bpskNoiseEffect_apply_sq {n : ℕ} (r : EuclideanSpace ℝ (Fin n))
    (z : Fin n → ZMod 2) (i : Fin n) :
    bpskNoiseEffect r z i ^ 2 = 1 := by
  rw [bpskNoiseEffect_def, bpskMod_apply_sq]

/-- Squared Euclidean norm of `bpskNoiseEffect r z` equals `n`. -/
theorem norm_sq_bpskNoiseEffect {n : ℕ} (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    ‖bpskNoiseEffect r z‖ ^ 2 = (n : ℝ) := by
  rw [bpskNoiseEffect_def, norm_sq_bpskMod]

/-- Euclidean norm of `bpskNoiseEffect r z` equals `Real.sqrt n`. -/
theorem norm_bpskNoiseEffect {n : ℕ} (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    ‖bpskNoiseEffect r z‖ = Real.sqrt n := by
  rw [bpskNoiseEffect_def, norm_bpskMod]

end BinaryAndBPSK

section GaussianLikelihoodAndML

/-- General Euclidean quadratic energy `(1 / 2) * (r - x)ᵀ Q (r - x)` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def quadEnergy {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (r.ofLp - x.ofLp) (Q *ᵥ (r.ofLp - x.ofLp))

/-- Definitional unfolding lemma for `quadEnergy`. -/
theorem quadEnergy_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r x : EuclideanSpace ℝ (Fin n)) :
    quadEnergy Q r x =
      (1 / 2 : ℝ) * dotProduct (r.ofLp - x.ofLp) (Q *ᵥ (r.ofLp - x.ofLp)) := by rfl

@[simp]
theorem quadEnergy_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r x : EuclideanSpace ℝ (Fin n)) :
    quadEnergy Q r x =
      (1 / 2 : ℝ) * dotProduct (r.ofLp - x.ofLp) (Q *ᵥ (r.ofLp - x.ofLp)) := by rfl

/-- Candidate-dependent quadratic energy `(1 / 2) * (r - x_z)ᵀ Q (r - x_z)` in the Gaussian
negative log-likelihood for precision matrix `Q`, received vector `r`, and pattern `z`. -/
noncomputable def candidateEnergy {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) : ℝ :=
  quadEnergy Q r (bpskNoiseEffect r z)

/-- Definitional unfolding lemma for `candidateEnergy`. -/
theorem candidateEnergy_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    candidateEnergy Q r z =
      (1 / 2 : ℝ) * dotProduct (r.ofLp - (bpskNoiseEffect r z).ofLp)
        (Q *ᵥ (r.ofLp - (bpskNoiseEffect r z).ofLp)) := by rfl

theorem candidateEnergy_eq_quadEnergy {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    candidateEnergy Q r z = quadEnergy Q r (bpskNoiseEffect r z) := by rfl

/-- Quadratic Gaussian decoding energy `(1 / 2) * (r - x(c))ᵀ Q (r - x(c))` associated with
candidate binary codeword `c`. -/
noncomputable def codewordEnergy {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (c : Fin n → ZMod 2) : ℝ :=
  quadEnergy Q r (bpskMod c)

/-- Definitional unfolding lemma for `codewordEnergy`. -/
theorem codewordEnergy_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (c : Fin n → ZMod 2) :
    codewordEnergy Q r c =
      (1 / 2 : ℝ) * dotProduct (r.ofLp - (bpskMod c).ofLp)
        (Q *ᵥ (r.ofLp - (bpskMod c).ofLp)) := by rfl

theorem codewordEnergy_eq_quadEnergy {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (c : Fin n → ZMod 2) :
    codewordEnergy Q r c = quadEnergy Q r (bpskMod c) := by rfl

/-- Equivalence between `candidateEnergy` on `z` and `codewordEnergy` on `y + z`. -/
theorem candidateEnergy_eq_codewordEnergy {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    candidateEnergy Q r z = codewordEnergy Q r (candidateWord (hardDecision r) z) := by
  rw [candidateEnergy_def, codewordEnergy_def, bpskNoiseEffect_def]

/-- Equivalence between `codewordEnergy` on `c` and `candidateEnergy` on `y + c`. -/
theorem codewordEnergy_eq_candidateEnergy {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (c : Fin n → ZMod 2) :
    codewordEnergy Q r c = candidateEnergy Q r (candidateWord (hardDecision r) c) := by
  rw [candidateEnergy_eq_codewordEnergy, candidateWord_involutive]

private theorem inner_toEuclideanLin_eq_dotProduct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u (Matrix.toEuclideanLin A u) = dotProduct u.ofLp (A *ᵥ u.ofLp) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (A *ᵥ u.ofLp) i * u.ofLp i = u.ofLp i * (A *ᵥ u.ofLp) i
  ring

/-- Factorization of the canonical Gaussian density `multivariateGaussianPDFReal` into a
mean-independent prefactor and `exp (- quadEnergy cov⁻¹ r m)`. -/
theorem multivariateGaussianPDFReal_eq_scale_mul_exp {n : ℕ} (cov : Matrix (Fin n) (Fin n) ℝ)
    (m r : EuclideanSpace ℝ (Fin n)) :
    multivariateGaussianPDFReal m cov r =
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) * cov.det ^ (-(1 : ℝ) / 2)) *
        Real.exp (- quadEnergy cov⁻¹ r m) := by
  have hdef := congrFun (multivariateGaussianPDFReal_def m cov) r
  rw [hdef, Fintype.card_fin]
  have hinner : inner ℝ (r - m) (Matrix.toEuclideanLin cov⁻¹ (r - m)) =
      dotProduct (r.ofLp - m.ofLp) (cov⁻¹ *ᵥ (r.ofLp - m.ofLp)) :=
    inner_toEuclideanLin_eq_dotProduct cov⁻¹ (r - m)
  rw [hinner, quadEnergy_def]
  congr 1
  congr 1
  ring

/-- Exact formula for the Gaussian negative log-likelihood `- log f_{R|C}(r | y + z)` in terms of
`candidateEnergy cov⁻¹ r z` when `cov` is positive definite. -/
theorem neg_log_multivariateGaussianPDFReal_eq {n : ℕ} {cov : Matrix (Fin n) (Fin n) ℝ}
    (hcov : cov.PosDef) (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    - Real.log (multivariateGaussianPDFReal (bpskNoiseEffect r z) cov r) =
      candidateEnergy cov⁻¹ r z + (n : ℝ) / 2 * Real.log (2 * Real.pi) +
        (1 / 2 : ℝ) * Real.log cov.det := by
  rw [multivariateGaussianPDFReal_eq_scale_mul_exp, ← candidateEnergy_eq_quadEnergy]
  have hpi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have ha : (2 * Real.pi) ^ (-(n : ℝ) / 2) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hpi_pos _)
  have hb : cov.det ^ (-(1 : ℝ) / 2) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hcov.det_pos _)
  have hc : Real.exp (- candidateEnergy cov⁻¹ r z) ≠ 0 :=
    ne_of_gt (Real.exp_pos _)
  rw [Real.log_mul (mul_ne_zero ha hb) hc, Real.log_mul ha hb,
    Real.log_rpow hpi_pos, Real.log_rpow hcov.det_pos, Real.log_exp]
  ring

/-- Predicate stating that `c` is a maximum-likelihood (ML) codeword in codebook `C` for Gaussian
covariance `cov` and received vector `r`. -/
def IsMLCodeword {n : ℕ} (cov : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (C : Finset (Fin n → ZMod 2))
    (c : Fin n → ZMod 2) : Prop :=
  c ∈ C ∧ ∀ c' ∈ C,
    multivariateGaussianPDFReal (bpskMod c') cov r ≤
      multivariateGaussianPDFReal (bpskMod c) cov r

@[simp]
theorem isMLCodeword_iff {n : ℕ} (cov : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (C : Finset (Fin n → ZMod 2))
    (c : Fin n → ZMod 2) :
    IsMLCodeword cov r C c ↔
      c ∈ C ∧ ∀ c' ∈ C,
        multivariateGaussianPDFReal (bpskMod c') cov r ≤
          multivariateGaussianPDFReal (bpskMod c) cov r := by rfl

/-- Posterior probability assigned to `c` under a uniform prior `1 / C.card` on `C` given
observation `r` and Gaussian noise covariance `cov`. -/
noncomputable def uniformPosterior {n : ℕ} (cov : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (C : Finset (Fin n → ZMod 2))
    (c : Fin n → ZMod 2) : ℝ :=
  if c ∈ C then
    ((1 / (C.card : ℝ)) * multivariateGaussianPDFReal (bpskMod c) cov r) /
      ∑ c' ∈ C, (1 / (C.card : ℝ)) * multivariateGaussianPDFReal (bpskMod c') cov r
  else 0

/-- Definitional unfolding lemma for `uniformPosterior`. -/
theorem uniformPosterior_def {n : ℕ} (cov : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (C : Finset (Fin n → ZMod 2))
    (c : Fin n → ZMod 2) :
    uniformPosterior cov r C c =
      if c ∈ C then
        ((1 / (C.card : ℝ)) * multivariateGaussianPDFReal (bpskMod c) cov r) /
          ∑ c' ∈ C, (1 / (C.card : ℝ)) * multivariateGaussianPDFReal (bpskMod c') cov r
      else 0 := by rfl

/-- Predicate stating that `c` is a maximum a posteriori (MAP) codeword in codebook `C` under the
uniform prior `1 / C.card` for covariance `cov` and received vector `r`. -/
def IsMAPCodeword {n : ℕ} (cov : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (C : Finset (Fin n → ZMod 2))
    (c : Fin n → ZMod 2) : Prop :=
  c ∈ C ∧ ∀ c' ∈ C, uniformPosterior cov r C c' ≤ uniformPosterior cov r C c

@[simp]
theorem isMAPCodeword_iff {n : ℕ} (cov : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (C : Finset (Fin n → ZMod 2))
    (c : Fin n → ZMod 2) :
    IsMAPCodeword cov r C c ↔
      c ∈ C ∧ ∀ c' ∈ C, uniformPosterior cov r C c' ≤ uniformPosterior cov r C c := by rfl

/-- Predicate stating that `c` minimizes the quadratic decoding energy over `C` for precision
matrix `Q` and received vector `r`. -/
def IsMinEnergyCodeword {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (C : Finset (Fin n → ZMod 2))
    (c : Fin n → ZMod 2) : Prop :=
  c ∈ C ∧ ∀ c' ∈ C, codewordEnergy Q r c ≤ codewordEnergy Q r c'

@[simp]
theorem isMinEnergyCodeword_iff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (C : Finset (Fin n → ZMod 2))
    (c : Fin n → ZMod 2) :
    IsMinEnergyCodeword Q r C c ↔
      c ∈ C ∧ ∀ c' ∈ C, codewordEnergy Q r c ≤ codewordEnergy Q r c' := by rfl

/-- Equivalence between maximum-likelihood codewords and minimum-energy codewords when `cov` is
positive definite. -/
theorem isMLCodeword_iff_isMinEnergyCodeword {n : ℕ} {cov : Matrix (Fin n) (Fin n) ℝ}
    (hcov : cov.PosDef) (r : EuclideanSpace ℝ (Fin n)) (C : Finset (Fin n → ZMod 2))
    (c : Fin n → ZMod 2) :
    IsMLCodeword cov r C c ↔ IsMinEnergyCodeword cov⁻¹ r C c := by
  have hK : 0 < (2 * Real.pi) ^ (-(n : ℝ) / 2) * cov.det ^ (-(1 : ℝ) / 2) :=
    mul_pos (Real.rpow_pos_of_pos (mul_pos two_pos Real.pi_pos) _)
      (Real.rpow_pos_of_pos hcov.det_pos _)
  rw [isMLCodeword_iff, isMinEnergyCodeword_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun c' _ ↦ ?_
  rw [multivariateGaussianPDFReal_eq_scale_mul_exp cov (bpskMod c') r,
    multivariateGaussianPDFReal_eq_scale_mul_exp cov (bpskMod c) r,
    ← codewordEnergy_eq_quadEnergy, ← codewordEnergy_eq_quadEnergy,
    mul_le_mul_iff_right₀ hK, Real.exp_le_exp, neg_le_neg_iff]

/-- Equivalence between MAP codewords under the uniform prior `1 / C.card` and ML codewords
when `cov` is positive definite. -/
theorem isMAPCodeword_iff_isMLCodeword {n : ℕ} {cov : Matrix (Fin n) (Fin n) ℝ}
    (hcov : cov.PosDef) (r : EuclideanSpace ℝ (Fin n)) (C : Finset (Fin n → ZMod 2))
    (c : Fin n → ZMod 2) :
    IsMAPCodeword cov r C c ↔ IsMLCodeword cov r C c := by
  rw [isMAPCodeword_iff, isMLCodeword_iff]
  refine ⟨fun ⟨hc, hmap⟩ ↦ ⟨hc, fun c' hc' ↦ ?_⟩, fun ⟨hc, hml⟩ ↦ ⟨hc, fun c' hc' ↦ ?_⟩⟩
  · have hcard : (0 : ℝ) < 1 / (C.card : ℝ) :=
      one_div_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨c, hc⟩))
    have hZ : 0 < ∑ x ∈ C, (1 / (C.card : ℝ)) * multivariateGaussianPDFReal (bpskMod x) cov r :=
      Finset.sum_pos
        (fun x _ ↦ mul_pos hcard (multivariateGaussianPDFReal_pos hcov.det_pos _ r)) ⟨c, hc⟩
    have hle := hmap c' hc'
    simp only [uniformPosterior_def, hc, hc', ↓reduceIte] at hle
    rwa [div_le_div_iff_of_pos_right hZ, mul_le_mul_iff_right₀ hcard] at hle
  · have hcard : (0 : ℝ) < 1 / (C.card : ℝ) :=
      one_div_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨c, hc⟩))
    have hZ : 0 < ∑ x ∈ C, (1 / (C.card : ℝ)) * multivariateGaussianPDFReal (bpskMod x) cov r :=
      Finset.sum_pos
        (fun x _ ↦ mul_pos hcard (multivariateGaussianPDFReal_pos hcov.det_pos _ r)) ⟨c, hc⟩
    simp only [uniformPosterior_def, hc, hc', ↓reduceIte]
    rw [div_le_div_iff_of_pos_right hZ, mul_le_mul_iff_right₀ hcard]
    exact hml c' hc'

/-- Existence of an ML codeword in any nonempty binary codebook `C`. -/
theorem exists_isMLCodeword {n : ℕ} (cov : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) {C : Finset (Fin n → ZMod 2)} (hC : C.Nonempty) :
    ∃ c, IsMLCodeword cov r C c :=
  Finset.exists_max_image C (fun c ↦ multivariateGaussianPDFReal (bpskMod c) cov r) hC

/-- Existence of a MAP codeword under the uniform prior in any nonempty binary codebook `C`. -/
theorem exists_isMAPCodeword {n : ℕ} {cov : Matrix (Fin n) (Fin n) ℝ} (hcov : cov.PosDef)
    (r : EuclideanSpace ℝ (Fin n)) {C : Finset (Fin n → ZMod 2)} (hC : C.Nonempty) :
    ∃ c, IsMAPCodeword cov r C c := by
  rcases exists_isMLCodeword cov r hC with ⟨c, hc⟩
  exact ⟨c, (isMAPCodeword_iff_isMLCodeword hcov r C c).mpr hc⟩

end GaussianLikelihoodAndML

section QuadraticPseudoBooleanMetric

/-- Residual vector `a = r - s` between received vector `r` and hard-decision BPSK reference
vector `s = hardDecisionRef r`. -/
noncomputable def residualRef {n : ℕ} (r : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  r - hardDecisionRef r

/-- Definitional unfolding lemma for `residualRef`. -/
theorem residualRef_def {n : ℕ} (r : EuclideanSpace ℝ (Fin n)) :
    residualRef r = r - hardDecisionRef r := by rfl

@[simp]
theorem residualRef_apply {n : ℕ} (r : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    residualRef r i = r i - hardDecisionRef r i := by rfl

/-- Linear dependence of the residual `r - x_z = a + 2 D_s zᵀ` on `z`. -/
theorem sub_bpskNoiseEffect_apply {n : ℕ} (r : EuclideanSpace ℝ (Fin n))
    (z : Fin n → ZMod 2) (i : Fin n) :
    (r - bpskNoiseEffect r z) i =
      residualRef r i + 2 * hardDecisionRef r i * bitToReal (z i) := by
  change r i - bpskNoiseEffect r z i =
    (r i - hardDecisionRef r i) + 2 * hardDecisionRef r i * bitToReal (z i)
  rw [bpskNoiseEffect_apply_eq_hadamard]
  ring

/-- Quadratic expansion `E_r(z) = E_r(0) + 2 z D_s Q a + 2 z D_s Q D_s zᵀ` for symmetric `Q`. -/
theorem candidateEnergy_expand {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    candidateEnergy Q r z = candidateEnergy Q r 0 +
      2 * dotProduct (fun i ↦ hardDecisionRef r i * bitToReal (z i))
        (Q *ᵥ (residualRef r).ofLp) +
      2 * dotProduct (fun i ↦ hardDecisionRef r i * bitToReal (z i))
        (Q *ᵥ (fun i ↦ hardDecisionRef r i * bitToReal (z i))) := by
  let a : Fin n → ℝ := (residualRef r).ofLp
  let u : Fin n → ℝ := fun i ↦ hardDecisionRef r i * bitToReal (z i)
  have hdiff : r.ofLp - (bpskNoiseEffect r z).ofLp = a + (2 : ℝ) • u := by
    ext i
    have hi := sub_bpskNoiseEffect_apply r z i
    change (r - bpskNoiseEffect r z) i = a i + 2 * u i
    rw [hi]
    dsimp only [a, u]
    ring
  have hdiff0 : r.ofLp - (bpskNoiseEffect r 0).ofLp = a := by
    rw [bpskNoiseEffect_zero]
    dsimp only [a]
    rw [residualRef_def]
    rfl
  have hsymm : dotProduct a (Q *ᵥ u) = dotProduct u (Q *ᵥ a) := by
    conv_lhs => rw [Matrix.dotProduct_mulVec, ← hQ.eq, Matrix.vecMul_transpose, dotProduct_comm]
  rw [candidateEnergy_def, candidateEnergy_def, hdiff, hdiff0]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, hsymm]
  simp only [smul_eq_mul]
  ring

/-- Unary pseudo-Boolean coefficient `α_i = 2 s_i (Q a)_i + 2 Q_{ii}` at coordinate `i`. -/
noncomputable def unaryCoeff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  2 * hardDecisionRef r i * (Q *ᵥ (residualRef r).ofLp) i + 2 * Q i i

/-- Definitional unfolding lemma for `unaryCoeff`. -/
theorem unaryCoeff_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    unaryCoeff Q r i =
      2 * hardDecisionRef r i * (Q *ᵥ (residualRef r).ofLp) i + 2 * Q i i := by rfl

/-- Pairwise pseudo-Boolean coefficient `β_{ij} = 4 s_i s_j Q_{ij}` for coordinates `i, j`. -/
noncomputable def pairwiseCoeff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (i j : Fin n) : ℝ :=
  4 * hardDecisionRef r i * hardDecisionRef r j * Q i j

/-- Definitional unfolding lemma for `pairwiseCoeff`. -/
theorem pairwiseCoeff_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    pairwiseCoeff Q r i j = 4 * hardDecisionRef r i * hardDecisionRef r j * Q i j := by rfl

/-- Symmetry of `pairwiseCoeff Q r` when `Q` is symmetric. -/
theorem pairwiseCoeff_symm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (r : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    pairwiseCoeff Q r j i = pairwiseCoeff Q r i j := by
  rw [pairwiseCoeff_def, pairwiseCoeff_def, hQ.apply i j]
  ring

/-- Observation-dependent quadratic pseudo-Boolean energy `W_r(z)` over binary noise-effect
patterns `z : Fin n → ZMod 2`. -/
noncomputable def quadMetric {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) : ℝ :=
  (∑ i : Fin n, unaryCoeff Q r i * bitToReal (z i)) +
    ∑ i : Fin n, ∑ j : Fin n with i < j,
      pairwiseCoeff Q r i j * bitToReal (z i) * bitToReal (z j)

/-- Definitional unfolding lemma for `quadMetric`. -/
theorem quadMetric_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    quadMetric Q r z =
      (∑ i : Fin n, unaryCoeff Q r i * bitToReal (z i)) +
        ∑ i : Fin n, ∑ j : Fin n with i < j,
          pairwiseCoeff Q r i j * bitToReal (z i) * bitToReal (z j) := by rfl

@[simp]
theorem quadMetric_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) :
    quadMetric Q r 0 = 0 := by
  simp [quadMetric_def]

private theorem sum_split_lt_eq_lt {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, f i j) =
      (∑ i : Fin n, f i i) +
        (∑ i : Fin n, ∑ j : Fin n with i < j, (f i j + f j i)) := by
  have hinner : ∀ i : Fin n, (∑ j : Fin n, f i j) =
      f i i + (∑ j : Fin n with i < j, f i j) + (∑ j : Fin n with j < i, f i j) := by
    intro i
    have hpart : (Finset.univ : Finset (Fin n)) =
        insert i ((Finset.univ.filter (fun j : Fin n ↦ i < j)) ∪
          (Finset.univ.filter (fun j : Fin n ↦ j < i))) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact Or.inr (Or.inl hij)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hji)
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n ↦ i < j))
        (Finset.univ.filter (fun j : Fin n ↦ j < i)) := by
      rw [Finset.disjoint_filter]
      intro j _ hij hji
      exact lt_asymm hij hji
    have hnotmem : i ∉ (Finset.univ.filter (fun j : Fin n ↦ i < j)) ∪
        (Finset.univ.filter (fun j : Fin n ↦ j < i)) := by
      simp
    conv_lhs => rw [hpart, Finset.sum_insert hnotmem, Finset.sum_union hdisj]
    ring
  simp_rw [hinner, Finset.sum_add_distrib]
  simp only [Finset.sum_filter]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then f j i else 0 :=
    Finset.sum_comm
  rw [hswap]
  have hcomb : (∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if i < j then f j i else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then f i j + f j i else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  linarith

/-- Quadratic pseudo-Boolean representation `E_r(z) = E_r(0) + W_r(z)` for symmetric `Q`. -/
theorem candidateEnergy_eq_zero_add_quadMetric {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    candidateEnergy Q r z = candidateEnergy Q r 0 + quadMetric Q r z := by
  rw [candidateEnergy_expand hQ r z, quadMetric_def]
  have hlin : 2 * dotProduct (fun i ↦ hardDecisionRef r i * bitToReal (z i))
      (Q *ᵥ (residualRef r).ofLp) =
      ∑ i : Fin n, 2 * hardDecisionRef r i * (Q *ᵥ (residualRef r).ofLp) i * bitToReal (z i) := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hquad : 2 * dotProduct (fun i ↦ hardDecisionRef r i * bitToReal (z i))
      (Q *ᵥ (fun i ↦ hardDecisionRef r i * bitToReal (z i))) =
      ∑ i : Fin n, ∑ j : Fin n,
        2 * hardDecisionRef r i * hardDecisionRef r j * Q i j *
          bitToReal (z i) * bitToReal (z j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hlin, hquad, sum_split_lt_eq_lt]
  have hdiag : (∑ i : Fin n,
      2 * hardDecisionRef r i * hardDecisionRef r i * Q i i *
        bitToReal (z i) * bitToReal (z i)) =
      ∑ i : Fin n, 2 * Q i i * bitToReal (z i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs : hardDecisionRef r i * hardDecisionRef r i = 1 := by
      rw [← sq, hardDecisionRef_sq]
    calc
      2 * hardDecisionRef r i * hardDecisionRef r i * Q i i *
          bitToReal (z i) * bitToReal (z i)
        = 2 * (hardDecisionRef r i * hardDecisionRef r i) * Q i i *
            (bitToReal (z i) * bitToReal (z i)) := by ring
      _ = 2 * Q i i * bitToReal (z i) := by rw [hs, bitToReal_mul_self]; ring
  have hoff : (∑ i : Fin n, ∑ j : Fin n with i < j,
      (2 * hardDecisionRef r i * hardDecisionRef r j * Q i j *
          bitToReal (z i) * bitToReal (z j) +
        2 * hardDecisionRef r j * hardDecisionRef r i * Q j i *
          bitToReal (z j) * bitToReal (z i))) =
      ∑ i : Fin n, ∑ j : Fin n with i < j,
        pairwiseCoeff Q r i j * bitToReal (z i) * bitToReal (z j) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pairwiseCoeff_def, hQ.apply i j]
    ring
  rw [hdiag, hoff]
  have hunary : (∑ i : Fin n,
      2 * hardDecisionRef r i * (Q *ᵥ (residualRef r).ofLp) i * bitToReal (z i)) +
      (∑ i : Fin n, 2 * Q i i * bitToReal (z i)) =
      ∑ i : Fin n, unaryCoeff Q r i * bitToReal (z i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [unaryCoeff_def]
    ring
  linarith

/-- Equivalence between ML codewords and noise-effect patterns minimizing `quadMetric cov⁻¹ r z`
when `cov` is positive definite. -/
theorem isMLCodeword_candidateWord_iff_quadMetric {n : ℕ} {cov : Matrix (Fin n) (Fin n) ℝ}
    (hcov : cov.PosDef) (r : EuclideanSpace ℝ (Fin n)) (C : Finset (Fin n → ZMod 2))
    (z : Fin n → ZMod 2) :
    IsMLCodeword cov r C (candidateWord (hardDecision r) z) ↔
      candidateWord (hardDecision r) z ∈ C ∧
        ∀ z' : Fin n → ZMod 2, candidateWord (hardDecision r) z' ∈ C →
          quadMetric cov⁻¹ r z ≤ quadMetric cov⁻¹ r z' := by
  rw [isMLCodeword_iff_isMinEnergyCodeword hcov, isMinEnergyCodeword_iff]
  have hQ : (cov⁻¹).IsSymm := hcov.inv.isHermitian.isSymm
  refine and_congr_right fun _ ↦ ⟨fun h z' hz' ↦ ?_, fun h c' hc' ↦ ?_⟩
  · have hle := h (candidateWord (hardDecision r) z') hz'
    rw [codewordEnergy_eq_candidateEnergy, codewordEnergy_eq_candidateEnergy,
      candidateWord_involutive, candidateWord_involutive] at hle
    have hz1 := candidateEnergy_eq_zero_add_quadMetric hQ r z
    have hz2 := candidateEnergy_eq_zero_add_quadMetric hQ r z'
    linarith
  · have hle := h (candidateWord (hardDecision r) c')
      (by rwa [candidateWord_involutive])
    rw [codewordEnergy_eq_candidateEnergy, codewordEnergy_eq_candidateEnergy,
      candidateWord_involutive]
    have hz1 := candidateEnergy_eq_zero_add_quadMetric hQ r z
    have hz2 := candidateEnergy_eq_zero_add_quadMetric hQ r (candidateWord (hardDecision r) c')
    linarith

end QuadraticPseudoBooleanMetric

section PrecisionGraphAndBanded

/-- Undirected precision-induced interaction graph on `Fin n` with an edge between distinct
coordinates `i ≠ j` whenever `Q i j ≠ 0 ∨ Q j i ≠ 0`. -/
def precisionGraph {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (Q i j ≠ 0 ∨ Q j i ≠ 0)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Classical decidability instance for adjacency in `precisionGraph Q`. -/
noncomputable instance instDecidableRelPrecisionGraphAdj {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) : DecidableRel (precisionGraph Q).Adj :=
  fun _ _ ↦ Classical.propDecidable _

@[simp]
theorem precisionGraph_adj_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (precisionGraph Q).Adj i j ↔ i ≠ j ∧ (Q i j ≠ 0 ∨ Q j i ≠ 0) := by rfl

/-- Characterization of adjacency in `precisionGraph Q` when `Q` is symmetric. -/
theorem precisionGraph_adj_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {i j : Fin n} :
    (precisionGraph Q).Adj i j ↔ i ≠ j ∧ Q i j ≠ 0 := by
  rw [precisionGraph_adj_def, hQ.apply i j, or_self]

/-- Nonzero pairwise coefficients `β_{ij}` (`i < j`) correspond bijectively to edges of
`precisionGraph Q` when `Q` is symmetric. -/
theorem pairwiseCoeff_ne_zero_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (r : EuclideanSpace ℝ (Fin n)) {i j : Fin n} (hij : i < j) :
    pairwiseCoeff Q r i j ≠ 0 ↔ (precisionGraph Q).Adj i j := by
  rw [pairwiseCoeff_def, precisionGraph_adj_iff hQ]
  have hs1 : hardDecisionRef r i ≠ 0 := hardDecisionRef_ne_zero r i
  have hs2 : hardDecisionRef r j ≠ 0 := hardDecisionRef_ne_zero r j
  constructor
  · intro h
    refine ⟨hij.ne, fun hQij ↦ h ?_⟩
    rw [hQij, mul_zero]
  · intro ⟨_, hQij⟩
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs1) hs2) hQij

/-- Magnitude `|β_{ij}| = 4 |Q_{ij}|` of every pairwise coefficient is independent of `r`. -/
theorem abs_pairwiseCoeff_eq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    |pairwiseCoeff Q r i j| = 4 * |Q i j| := by
  rw [pairwiseCoeff_def, abs_mul, abs_mul, abs_mul, abs_hardDecisionRef_apply,
    abs_hardDecisionRef_apply]
  norm_num

/-- Representation of `quadMetric Q r z` as a sum over vertices `Fin n` plus a sum over edges
`(precisionGraph Q).edgeFinset` when `Q` is symmetric. -/
theorem quadMetric_eq_sum_edgeFinset {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    quadMetric Q r z = (∑ i : Fin n, unaryCoeff Q r i * bitToReal (z i)) +
      ∑ e ∈ (precisionGraph Q).edgeFinset,
        Sym2.lift ⟨fun i j ↦ pairwiseCoeff Q r i j * bitToReal (z i) * bitToReal (z j),
          fun i j ↦ by simp only [pairwiseCoeff_def, hQ.apply i j]; ring⟩ e := by
  rw [quadMetric_def]
  congr 1
  let f : Fin n → Fin n → ℝ :=
    fun i j ↦ pairwiseCoeff Q r i j * bitToReal (z i) * bitToReal (z j)
  have hf_symm : ∀ i j : Fin n, f i j = f j i := fun i j ↦ by
    simp only [f, pairwiseCoeff_def, hQ.apply i j]; ring
  let F : {g : Fin n → Fin n → ℝ // ∀ x y, g x y = g y x} := ⟨f, hf_symm⟩
  let S : Finset (Fin n × Fin n) :=
    (Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ (precisionGraph Q).Adj p.1 p.2)
  have hfilter : (∑ i : Fin n, ∑ j : Fin n with i < j, f i j) =
      ∑ p ∈ S, f p.1 p.2 := by
    simp only [S, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h1 h2 h2
    · rfl
    · have hzero : pairwiseCoeff Q r i j = 0 := by
        by_contra hne
        exact h2 ⟨h1, (pairwiseCoeff_ne_zero_iff hQ r h1).mp hne⟩
      dsimp only [f]
      rw [hzero, zero_mul, zero_mul]
    · exact False.elim (h1 h2.1)
    · rfl
  rw [hfilter]
  change ∑ p ∈ S, f p.1 p.2 = ∑ e ∈ (precisionGraph Q).edgeFinset, Sym2.lift F e
  refine Finset.sum_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    exact (SimpleGraph.mem_edgeFinset (G := precisionGraph Q)).mpr hp.2
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp₁ hp₂
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact False.elim (lt_asymm hp₁.1 (h1 ▸ h2 ▸ hp₂.1))
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : (precisionGraph Q).Adj a b :=
        (SimpleGraph.mem_edgeFinset (G := precisionGraph Q)).mp he
      rcases lt_trichotomy a b with hab | rfl | hba
      · refine ⟨(a, b), ?_, rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ⟨hab, hadj⟩
      · exact False.elim ((precisionGraph Q).loopless.irrefl a hadj)
      · refine ⟨(b, a), ?_, Sym2.eq_swap⟩
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ⟨hba, hadj.symm⟩
  · intro p _
    exact (Sym2.lift_mk F p.1 p.2).symm

/-- Banded quadratic metric expansion for precision matrices with half-bandwidth at most `ν`. -/
theorem quadMetric_eq_banded {n ν : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hBW : Matrix.HasBandwidth Q ν) (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    quadMetric Q r z = (∑ i : Fin n, unaryCoeff Q r i * bitToReal (z i)) +
      ∑ i : Fin n, ∑ d ∈ Finset.Icc 1 (min ν (i : ℕ)),
        pairwiseCoeff Q r ⟨(i : ℕ) - d, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ i *
          bitToReal (z ⟨(i : ℕ) - d, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) *
          bitToReal (z i) := by
  rw [quadMetric_def]
  congr 1
  let g : Fin n → Fin n → ℝ :=
    fun k i ↦ pairwiseCoeff Q r k i * bitToReal (z k) * bitToReal (z i)
  have hswap : (∑ i : Fin n, ∑ j : Fin n with i < j, g i j) =
      ∑ i : Fin n, ∑ k : Fin n with k < i, g k i := by
    simp only [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfilt : (∑ k : Fin n with k < i, g k i) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i ∧ (i : ℕ) - (k : ℕ) ≤ ν), g k i := by
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with h1 h2 h2
    · rfl
    · have hdist : ν < Int.natAbs ((k : ℤ) - (i : ℤ)) := by
        have hlt : (k : ℕ) < (i : ℕ) := h1
        omega
      have hQ0 : Q k i = 0 := hBW.apply_eq_zero hdist
      dsimp only [g]
      rw [pairwiseCoeff_def, hQ0]
      ring
    · exact False.elim (h1 h2.1)
    · rfl
  rw [hfilt]
  refine Finset.sum_bij (fun k _ ↦ (i : ℕ) - (k : ℕ)) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hlt : (k : ℕ) < (i : ℕ) := hk.1
    rw [Finset.mem_Icc]
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    have hlt₁ : (k₁ : ℕ) < (i : ℕ) := hk₁.1
    have hlt₂ : (k₂ : ℕ) < (i : ℕ) := hk₂.1
    exact Fin.ext (by omega)
  · intro d hd
    rw [Finset.mem_Icc] at hd
    refine ⟨⟨(i : ℕ) - d, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      omega
    · dsimp only
      omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hlt : (k : ℕ) < (i : ℕ) := hk.1
    have hk_eq : (⟨(i : ℕ) - ((i : ℕ) - (k : ℕ)),
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin n) = k :=
      Fin.ext (by dsimp only; omega)
    simp only [g, hk_eq]

/-- Bridge equivalence between `Matrix.HasBandwidth` (`Stabilized`) and `Matrix.IsBanded`
(`Toeplitz.Basic`). -/
theorem hasBandwidth_iff_isBanded {n ν : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.HasBandwidth Q ν ↔ Q.IsBanded ν := by
  rw [Matrix.hasBandwidth_def, Matrix.isBanded_def]
  exact forall₂_congr fun i j ↦ ⟨fun h hij ↦ h (by omega), fun h hij ↦ h (by omega)⟩

end PrecisionGraphAndBanded

section OrderEquivalence

/-- Two candidate metrics `E₁` and `E₂` on `α` are order-equivalent if `E₂(x) = η E₁(x) + κ` for
some `η > 0` and `κ : ℝ` independent of `x`. -/
def AreOrderEquivalent {α : Type*} (E₁ E₂ : α → ℝ) : Prop :=
  ∃ η > 0, ∃ κ : ℝ, ∀ x, E₂ x = η * E₁ x + κ

/-- Definitional unfolding lemma for `AreOrderEquivalent`. -/
theorem areOrderEquivalent_def {α : Type*} (E₁ E₂ : α → ℝ) :
    AreOrderEquivalent E₁ E₂ ↔ ∃ η > 0, ∃ κ : ℝ, ∀ x, E₂ x = η * E₁ x + κ := by rfl

@[simp]
theorem areOrderEquivalent_iff {α : Type*} (E₁ E₂ : α → ℝ) :
    AreOrderEquivalent E₁ E₂ ↔ ∃ η > 0, ∃ κ : ℝ, ∀ x, E₂ x = η * E₁ x + κ := by rfl

/-- Reflexivity of `AreOrderEquivalent`. -/
theorem AreOrderEquivalent.refl {α : Type*} (E : α → ℝ) : AreOrderEquivalent E E :=
  ⟨1, one_pos, 0, fun _ ↦ by ring⟩

/-- Symmetry of `AreOrderEquivalent`. -/
theorem AreOrderEquivalent.symm {α : Type*} {E₁ E₂ : α → ℝ} (h : AreOrderEquivalent E₁ E₂) :
    AreOrderEquivalent E₂ E₁ := by
  obtain ⟨η, hη, κ, heq⟩ := h
  refine ⟨η⁻¹, inv_pos.mpr hη, -(κ / η), fun x ↦ ?_⟩
  rw [heq x]
  field_simp [hη.ne']
  ring

/-- Transitivity of `AreOrderEquivalent`. -/
theorem AreOrderEquivalent.trans {α : Type*} {E₁ E₂ E₃ : α → ℝ}
    (h₁₂ : AreOrderEquivalent E₁ E₂) (h₂₃ : AreOrderEquivalent E₂ E₃) :
    AreOrderEquivalent E₁ E₃ := by
  obtain ⟨η₁, hη₁, κ₁, heq₁⟩ := h₁₂
  obtain ⟨η₂, hη₂, κ₂, heq₂⟩ := h₂₃
  refine ⟨η₂ * η₁, mul_pos hη₂ hη₁, η₂ * κ₁ + κ₂, fun x ↦ ?_⟩
  rw [heq₂ x, heq₁ x]
  ring

/-- Order-equivalent metrics preserve strict pairwise inequalities. -/
theorem AreOrderEquivalent.lt_iff {α : Type*} {E₁ E₂ : α → ℝ}
    (h : AreOrderEquivalent E₁ E₂) (x y : α) : E₂ x < E₂ y ↔ E₁ x < E₁ y := by
  obtain ⟨η, hη, κ, heq⟩ := h
  rw [heq x, heq y, add_lt_add_iff_right, mul_lt_mul_iff_right₀ hη]

/-- Order-equivalent metrics preserve nonstrict pairwise inequalities. -/
theorem AreOrderEquivalent.le_iff {α : Type*} {E₁ E₂ : α → ℝ}
    (h : AreOrderEquivalent E₁ E₂) (x y : α) : E₂ x ≤ E₂ y ↔ E₁ x ≤ E₁ y := by
  obtain ⟨η, hη, κ, heq⟩ := h
  rw [heq x, heq y, add_le_add_iff_right, mul_le_mul_iff_right₀ hη]

/-- Order-equivalent metrics preserve tie classes. -/
theorem AreOrderEquivalent.eq_iff {α : Type*} {E₁ E₂ : α → ℝ}
    (h : AreOrderEquivalent E₁ E₂) (x y : α) : E₂ x = E₂ y ↔ E₁ x = E₁ y := by
  obtain ⟨η, hη, κ, heq⟩ := h
  rw [heq x, heq y, add_right_cancel_iff, mul_right_inj' hη.ne']

/-- Order-equivalent metrics have identical sets of minimizers on any subset `S`. -/
theorem AreOrderEquivalent.isMinOn_iff {α : Type*} {E₁ E₂ : α → ℝ}
    (h : AreOrderEquivalent E₁ E₂) (S : Set α) (x : α) :
    IsMinOn E₂ S x ↔ IsMinOn E₁ S x :=
  ⟨fun hx y hy ↦ (h.le_iff x y).mp (hx hy), fun hx y hy ↦ (h.le_iff x y).mpr (hx hy)⟩

end OrderEquivalence

section BenchmarkWitness

/-- Concrete `2 × 2` tridiagonal symmetric positive-definite precision matrix
`[[2, -1], [-1, 2]]` used as a non-vacuity benchmark witness. -/
def benchmarkPrecision : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else -1

/-- Definitional unfolding lemma for `benchmarkPrecision`. -/
theorem benchmarkPrecision_def :
    benchmarkPrecision = Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else -1 := by rfl

@[simp]
theorem benchmarkPrecision_apply (i j : Fin 2) :
    benchmarkPrecision i j = if i = j then 2 else -1 := by rfl

/-- Symmetry of `benchmarkPrecision`. -/
theorem benchmarkPrecision_isSymm : benchmarkPrecision.IsSymm := by
  ext i j
  fin_cases i <;> (fin_cases j <;> simp [benchmarkPrecision_apply])

/-- Positive definiteness of `benchmarkPrecision`. -/
theorem benchmarkPrecision_posDef : benchmarkPrecision.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos benchmarkPrecision_isSymm fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ benchmarkPrecision *ᵥ x =
      x 0 ^ 2 + x 1 ^ 2 + (x 0 - x 1) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      benchmarkPrecision_apply]
    norm_num
    ring
  rw [hquad]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  rcases hne with h0 | h1
  · have hpos : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
    positivity
  · have hpos : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
    positivity

/-- Non-vacuity benchmark witness establishing that `benchmarkPrecision` is positive definite,
has an edge `{0, 1}` in `precisionGraph`, has half-bandwidth `1`, and satisfies the quadratic
pseudo-Boolean decomposition `E_r(z) = E_r(0) + W_r(z)` on a non-trivial observation and pattern. -/
theorem benchmark_witness :
    benchmarkPrecision.PosDef ∧
      (precisionGraph benchmarkPrecision).Adj 0 1 ∧
      Matrix.HasBandwidth benchmarkPrecision 1 ∧
      let r : EuclideanSpace ℝ (Fin 2) :=
        WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else (-1 / 2 : ℝ))
      let z : Fin 2 → ZMod 2 := fun _ ↦ 1
      candidateEnergy benchmarkPrecision r z =
        candidateEnergy benchmarkPrecision r 0 + quadMetric benchmarkPrecision r z := by
  refine ⟨benchmarkPrecision_posDef, ?_, ?_, ?_⟩
  · rw [precisionGraph_adj_iff benchmarkPrecision_isSymm]
    refine ⟨by decide, ?_⟩
    norm_num
  · rw [Matrix.hasBandwidth_def]
    intro i j hij
    fin_cases i <;> (fin_cases j <;> simp at hij)
  · intro r z
    exact candidateEnergy_eq_zero_add_quadMetric benchmarkPrecision_isSymm r z

end BenchmarkWitness

end Papers.arxiv_2607_28363
