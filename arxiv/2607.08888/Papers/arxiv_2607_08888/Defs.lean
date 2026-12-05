module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Bun, Mandar Juvekar, Samuel King, "QMA
   Lower Bounds for Batch Verification via Approximate Degree", arXiv:2607.08888,
   https://arxiv.org/abs/2607.08888, DOI: https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2026.69.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.CommunicationComplexity.IndexPatternMatrix
public import PaperLib.Computability.CommunicationComplexity.QuantumCommAmplification
public import PaperLib.Computability.QueryComplexity.AndOrTree
public import PaperLib.Computability.QueryComplexity.ApproxDegBenchmarks
public import PaperLib.Computability.QueryComplexity.ApproximateDegreeDual
public import PaperLib.Computability.QueryComplexity.DNFBatchSearch
public import PaperLib.Computability.QueryComplexity.DNFLargeError
public import PaperLib.Computability.QueryComplexity.KDistinctnessLower
public import PaperLib.Computability.QueryComplexity.MarriottWatrous
public import PaperLib.Computability.QueryComplexity.QuantumQueryQMA
public import PaperLib.Computability.QueryComplexity.SmallErrorAnd
public import PaperLib.Computability.QueryComplexity.SurjectivityLower

import CslibFrontier.Foundations.BooleanAnalysis.Degree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions for `arxiv-2607.08888`

Core definitions and canonical `PaperLib` recalls for Mark Bun, Mandar Juvekar, and Samuel King,
*QMA Lower Bounds for Batch Verification via Approximate Degree* (`arXiv:2607.08888`), including
SBQP polynomial approximations, relaxed SBQP dual polynomials, and the Boolean function conventions
used throughout Sections 2–5.
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.BitString PaperLib.QueryComplexity PaperLib.CommunicationComplexity

namespace Papers.arxiv_2607_08888

/-! ### Boolean functions and canonical recalls -/

/-- The `m`-bit AND function (`threshold m m`), evaluating to `true` (`-1`) iff all bits are
`true` (`-1`). -/
abbrev andFun (m : ℕ) : BooleanFunction m := threshold m m

/-- The `n`-bit OR function (`threshold n 1`), evaluating to `true` (`-1`) iff at least one bit
is `true` (`-1`). -/
abbrev orFun (n : ℕ) : BooleanFunction n := threshold n 1

/-- Sign-valued real representation `x ↦ signVal (f x)` of a Boolean function `f`. -/
@[expose] def signFun {n : ℕ} (f : BooleanFunction n) : BitString n → ℝ :=
  fun x => signVal (f x)

lemma andFun_eq_threshold (m : ℕ) : andFun m = threshold m m := by rfl

lemma orFun_eq_threshold (n : ℕ) : orFun n = threshold n 1 := by rfl

lemma andFun_apply {m : ℕ} (x : BitString m) : andFun m x = decide (m ≤ weight x) := by
  exact threshold_apply m x

lemma orFun_apply {n : ℕ} (x : BitString n) : orFun n x = decide (1 ≤ weight x) := by
  exact threshold_apply 1 x

@[simp]
lemma signFun_of_true {n : ℕ} {f : BooleanFunction n} {x : BitString n} (h : f x = true) :
    signFun f x = -1 := by
  change signVal (f x) = -1
  rw [h, signVal_true]

@[simp]
lemma signFun_of_false {n : ℕ} {f : BooleanFunction n} {x : BitString n} (h : f x = false) :
    signFun f x = 1 := by
  change signVal (f x) = 1
  rw [h, signVal_false]

lemma signFun_eq_signVal {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    signFun f x = signVal (f x) := by rfl

/-! ### SBQP polynomial approximation and relaxed SBQP duals (Section 3) -/

/-- Definition (Section 3, `sbqp-lower-bound.tex:4-10`): a real polynomial `p`
`(M, ε)`-SBQP-approximates `f : BitString n → Bool` (under `true ↔ -1`, `false ↔ +1`) if:
1. whenever `f x = true` (`-1`), `-M - 1 - ε ≤ p x ≤ -1 + ε`;
2. whenever `f x = false` (`+1`), `1 - ε ≤ p x ≤ 1 + ε`. -/
@[expose] def IsSBQPApprox {n : ℕ} (M ε : ℝ) (f : BooleanFunction n) (p : BitString n → ℝ) :
    Prop :=
  ∀ x : BitString n,
    (f x = true → -M - 1 - ε ≤ p x ∧ p x ≤ -1 + ε) ∧
    (f x = false → 1 - ε ≤ p x ∧ p x ≤ 1 + ε)

/-- A degree-`d` `(M, ε)`-SBQP approximation to `f` exists. -/
@[expose] def HasSBQPApproxDeg {n : ℕ} (d : ℕ) (M ε : ℝ) (f : BooleanFunction n) : Prop :=
  ∃ p : BitString n → ℝ, p ∈ lowDegree ℝ (Fin n) d ∧ IsSBQPApprox M ε f p

/-- Relaxed `(M, ε, d)`-SBQP dual polynomial for `f` (strict correlation repair of Lemma 3.1 /
`l:sbqp-dual`, `sbqp-lower-bound.tex:12-20`):
1. `⟨φ, f⟩ > 2 * ε` (strict inequality; see `sbqp_dual_nonstrict_counterexample` for the equality
   edge case in the literal source statement),
2. `‖φ‖₁ ≤ 1`,
3. `PureHighDegree φ d`,
4. `∑_{x : f x = true ∧ φ x > 0} φ x ≤ ε / M`. -/
structure RelaxedSBQPDual {n : ℕ} (M ε : ℝ) (d : ℕ) (f : BooleanFunction n)
    (φ : BitString n → ℝ) : Prop where
  corr_gt : 2 * ε < innerSum (signFun f) φ
  l1_le : l1Norm φ ≤ 1
  phd : PureHighDegree φ d
  oneSidedErr : ∑ x : BitString n with f x = true ∧ 0 < φ x, φ x ≤ ε / M

lemma IsSBQPApprox.mono_M {n : ℕ} {M₁ M₂ ε : ℝ} {f : BooleanFunction n} {p : BitString n → ℝ}
    (h : IsSBQPApprox M₁ ε f p) (hM : M₁ ≤ M₂) : IsSBQPApprox M₂ ε f p := by
  intro x
  refine ⟨fun hx => ⟨by linarith [(h x).1 hx |>.1], (h x).1 hx |>.2⟩, (h x).2⟩

lemma HasSBQPApproxDeg.mono_M {n : ℕ} {d : ℕ} {M₁ M₂ ε : ℝ} {f : BooleanFunction n}
    (h : HasSBQPApproxDeg d M₁ ε f) (hM : M₁ ≤ M₂) : HasSBQPApproxDeg d M₂ ε f :=
  let ⟨p, hp, happrox⟩ := h
  ⟨p, hp, happrox.mono_M hM⟩

lemma HasSBQPApproxDeg.mono_deg {n : ℕ} {d₁ d₂ : ℕ} {M ε : ℝ} {f : BooleanFunction n}
    (h : HasSBQPApproxDeg d₁ M ε f) (hd : d₁ ≤ d₂) : HasSBQPApproxDeg d₂ M ε f :=
  let ⟨p, hp, happrox⟩ := h
  ⟨p, lowDegree_mono hd hp, happrox⟩

lemma pureHighDegree_innerSum_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ p : (ι → Bool) → ℝ} {d : ℕ} (hφ : PureHighDegree φ d) (hp : p ∈ lowDegree ℝ ι d) :
    innerSum φ p = 0 := by
  have hφ' := (pureHighDegree_iff_fourierCoeff φ d).mp hφ
  have hp' := (mem_lowDegree_iff_fourierCoeff_eq_zero (f := p)).mp hp
  rw [innerSum_eq_sum]
  have hexp : ∑ x, φ x * p x = ∑ x, φ x * (∑ S, fourierCoeff p S * chi ℝ S x) :=
    Finset.sum_congr rfl fun x _ => by rw [sum_fourierCoeff_mul_chi]
  rw [hexp]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases hS : #S ≤ d
  · have h1 : ∑ x, φ x * (fourierCoeff p S * chi ℝ S x) =
        fourierCoeff p S * innerSum φ (chi ℝ S) := by
      rw [innerSum_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h1, innerSum_chi_eq_two_pow_mul_fourierCoeff, hφ' S hS, mul_zero, mul_zero]
  · simp [hp' S (Nat.lt_of_not_ge hS)]

end Papers.arxiv_2607_08888
