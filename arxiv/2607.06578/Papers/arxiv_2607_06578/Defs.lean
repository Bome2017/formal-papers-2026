module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Durán, Mario Pérez, Juan L.
   Varona, "Zeros of GKP sequences of polynomials", arXiv:2607.06578 (v1),
   https://arxiv.org/abs/2607.06578. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Algebraic Identities for GKP Polynomial Sequences

Defines the general Graham–Knuth–Patashnik (GKP) polynomial sequences `gkpPoly` and their
normalized form `gkpSeq` ($s_n^{\phi, \psi}$), establishes degree, leading-coefficient,
coefficient-recurrence, affine-normalization, endpoint-evaluation, and common-root factorizations,
and introduces the interlacing relation `Interlaces` on finite sets of real numbers together with
canonical ordered-root selectors on `ℝ[X]`.

## Main declarations

* `Papers.«arxiv-2607.06578».gkpPoly`, `Papers.«arxiv-2607.06578».gkpSeq`: general and normalized
  GKP sequences of real polynomials (`\eqref{sn+1i}`, `\eqref{sn+1}`).
* `Papers.«arxiv-2607.06578».natDegree_gkpPoly`, `Papers.«arxiv-2607.06578».leadingCoeff_gkpPoly`,
  `Papers.«arxiv-2607.06578».natDegree_gkpSeq`, `Papers.«arxiv-2607.06578».leadingCoeff_gkpSeq`:
  exact degrees and leading coefficients.
* `Papers.«arxiv-2607.06578».coeff_gkpPoly_succ`,
  `Papers.«arxiv-2607.06578».coeff_gkpPoly_of_gkpRecurrence`: two-index coefficient recurrences
  (`\eqref{gkp1}`, `\eqref{gkp2}`).
* `Papers.«arxiv-2607.06578».gkpPoly_eq_comp_gkpSeq`: affine normalization connecting `gkpPoly`
  and `gkpSeq` (Remark `\ref{misi}`).
* `Papers.«arxiv-2607.06578».eval_neg_one_gkpSeq`, `Papers.«arxiv-2607.06578».eval_one_gkpSeq`,
  `Papers.«arxiv-2607.06578».gkpSeq_add_two_eq_of_eval_pm_one`: endpoint evaluations and
  removal of common roots at `±1` (`\eqref{va-1}`, `\eqref{va1}`, `\eqref{zemm}`).
* `Papers.«arxiv-2607.06578».Interlaces`, `Papers.«arxiv-2607.06578».interlaces_card_and_max`,
  `Papers.«arxiv-2607.06578».realZeroSet`, `Papers.«arxiv-2607.06578».AllRealSimpleZeros`,
  `Papers.«arxiv-2607.06578».nthAscZero`, `Papers.«arxiv-2607.06578».rightmostZero`: interlacing
  predicate (Definition `\ref{dip}`) and canonical zero enumerations.

## Source correspondence

* `GKP-pol-para-arxiv.tex`:
  - Section 1, Definition 1.1 (`\eqref{sn+1i}`), `\eqref{gkp1}`, `\eqref{gkp2}`, Definition 1.2
    (`\eqref{sn+1}`).
  - Section 2, Remark `\ref{misi}`, `\eqref{va-1}`, `\eqref{va1}`, `\eqref{zemm}`.
  - Section 3, Definition `\ref{dip}`.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace Papers.arxiv_2607_06578

section GKPDefinitions

/-- The general GKP sequence of polynomials `p_n(x)` associated to quadratic coefficients
`a, b, c : ℝ` and parameter sequences `φ, ψ : ℕ → ℝ` (indexed from `1`), defined by `p_0 = 1` and
`p_{n+1}(x) = (a x^2 + b x + c) p_n'(x) + (φ_{n+1} + ψ_{n+1} x) p_n(x)`. -/
def gkpPoly (a b c : ℝ) (φ ψ : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 =>
    (C a * X ^ 2 + C b * X + C c) * (gkpPoly a b c φ ψ n).derivative +
      (C (φ (n + 1)) + C (ψ (n + 1)) * X) * gkpPoly a b c φ ψ n

/-- Base value `gkpPoly a b c φ ψ 0 = 1`. -/
@[simp]
theorem gkpPoly_zero (a b c : ℝ) (φ ψ : ℕ → ℝ) : gkpPoly a b c φ ψ 0 = 1 := rfl

/-- Recursive step for `gkpPoly`. -/
@[simp]
theorem gkpPoly_succ (a b c : ℝ) (φ ψ : ℕ → ℝ) (n : ℕ) :
    gkpPoly a b c φ ψ (n + 1) =
      (C a * X ^ 2 + C b * X + C c) * (gkpPoly a b c φ ψ n).derivative +
        (C (φ (n + 1)) + C (ψ (n + 1)) * X) * gkpPoly a b c φ ψ n := rfl

/-- The normalized GKP sequence of polynomials `s_n^{φ, ψ}(x)`, defined by `s_0^{φ, ψ} = 1` and
`s_{n+1}^{φ, ψ}(x) = (1 - x^2) (s_n^{φ, ψ})'(x) + (φ_{n+1} + ψ_{n+1} x) s_n^{φ, ψ}(x)`. -/
def gkpSeq (φ ψ : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 =>
    (1 - X ^ 2) * (gkpSeq φ ψ n).derivative +
      (C (φ (n + 1)) + C (ψ (n + 1)) * X) * gkpSeq φ ψ n

/-- Base value `gkpSeq φ ψ 0 = 1`. -/
@[simp]
theorem gkpSeq_zero (φ ψ : ℕ → ℝ) : gkpSeq φ ψ 0 = 1 := rfl

/-- Recursive step for `gkpSeq`. -/
@[simp]
theorem gkpSeq_succ (φ ψ : ℕ → ℝ) (n : ℕ) :
    gkpSeq φ ψ (n + 1) =
      (1 - X ^ 2) * (gkpSeq φ ψ n).derivative +
        (C (φ (n + 1)) + C (ψ (n + 1)) * X) * gkpSeq φ ψ n := rfl

/-- `gkpSeq φ ψ` is the specialization of `gkpPoly` to `a = -1, b = 0, c = 1`. -/
theorem gkpSeq_eq_gkpPoly (φ ψ : ℕ → ℝ) (n : ℕ) :
    gkpSeq φ ψ n = gkpPoly (-1) 0 1 φ ψ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gkpSeq_succ, gkpPoly_succ, ih, map_neg, map_one, map_zero]
    ring

/-- Evaluation of `gkpSeq φ ψ (n + 1)` at any point `x : ℝ`. -/
theorem eval_gkpSeq_succ (φ ψ : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    (gkpSeq φ ψ (n + 1)).eval x =
      (1 - x ^ 2) * (gkpSeq φ ψ n).derivative.eval x +
        (φ (n + 1) + ψ (n + 1) * x) * (gkpSeq φ ψ n).eval x := by
  simp [gkpSeq_succ]

end GKPDefinitions

section DegreeAndCoefficients

/-- For any `a, b, c, φ, ψ`, the natural degree of `gkpPoly a b c φ ψ n` is at most `n`. -/
theorem natDegree_gkpPoly_le (a b c : ℝ) (φ ψ : ℕ → ℝ) (n : ℕ) :
    (gkpPoly a b c φ ψ n).natDegree ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [gkpPoly_succ]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · refine natDegree_mul_le.trans ?_
        have hq : (C a * X ^ 2 + C b * X + C c).natDegree ≤ 2 := by compute_degree!
        have hd : (gkpPoly a b c φ ψ n).derivative.natDegree ≤ n - 1 :=
          (natDegree_derivative_le (gkpPoly a b c φ ψ n)).trans (Nat.sub_le_sub_right ih 1)
        omega
    · refine natDegree_mul_le.trans ?_
      have hl : (C (φ (n + 1)) + C (ψ (n + 1)) * X).natDegree ≤ 1 := by compute_degree!
      omega

/-- Exact degree and `n`-th coefficient formula for `gkpPoly a b c φ ψ n`. -/
theorem coeff_gkpPoly_self (a b c : ℝ) (φ ψ : ℕ → ℝ) (n : ℕ) :
    (gkpPoly a b c φ ψ n).coeff n = ∏ j ∈ Icc 1 n, (a * ((j : ℝ) - 1) + ψ j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [gkpPoly_succ, coeff_add]
    have h1 : ((C a * X ^ 2 + C b * X + C c) * (gkpPoly a b c φ ψ n).derivative).coeff (n + 1) =
        a * (n : ℝ) * (gkpPoly a b c φ ψ n).coeff n := by
      rcases n with _ | m
      · simp
      · have hder_gt : (gkpPoly a b c φ ψ (m + 1)).derivative.coeff (m + 2) = 0 := by
          rw [coeff_derivative,
            coeff_eq_zero_of_natDegree_lt
              ((natDegree_gkpPoly_le a b c φ ψ (m + 1)).trans_lt (by omega))]
          simp
        have hder_n : (gkpPoly a b c φ ψ (m + 1)).derivative.coeff (m + 1) = 0 := by
          rw [coeff_derivative,
            coeff_eq_zero_of_natDegree_lt
              ((natDegree_gkpPoly_le a b c φ ψ (m + 1)).trans_lt (by omega))]
          simp
        have hder_n1 : (gkpPoly a b c φ ψ (m + 1)).derivative.coeff m =
            ((m + 1 : ℕ) : ℝ) * (gkpPoly a b c φ ψ (m + 1)).coeff (m + 1) := by
          rw [coeff_derivative]
          push_cast
          ring
        simp only [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_pow_mul, coeff_X_mul]
        rw [hder_gt, hder_n, hder_n1]
        ring
    have h2 : ((C (φ (n + 1)) + C (ψ (n + 1)) * X) * gkpPoly a b c φ ψ n).coeff (n + 1) =
        ψ (n + 1) * (gkpPoly a b c φ ψ n).coeff n := by
      have hgt : (gkpPoly a b c φ ψ n).coeff (n + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt
          ((natDegree_gkpPoly_le a b c φ ψ n).trans_lt (Nat.lt_succ_self n))
      simp [add_mul, mul_assoc, hgt]
    have hicc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext k; simp; omega
    rw [h1, h2, ih, hicc, prod_insert (by simp)]
    push_cast
    ring

/-- Under the non-degeneracy condition `ψ_j ≠ -a (j - 1)` for `1 ≤ j ≤ n`, `gkpPoly a b c φ ψ n`
has exact degree `n` and leading coefficient `∏_{j=1}^n (a (j - 1) + ψ_j)`. -/
theorem natDegree_and_leadingCoeff_gkpPoly {a b c : ℝ} {φ ψ : ℕ → ℝ} {n : ℕ}
    (hψ : ∀ j ∈ Icc 1 n, ψ j ≠ -a * ((j : ℝ) - 1)) :
    (gkpPoly a b c φ ψ n).natDegree = n ∧
      (gkpPoly a b c φ ψ n).leadingCoeff = ∏ j ∈ Icc 1 n, (a * ((j : ℝ) - 1) + ψ j) := by
  have hne : (gkpPoly a b c φ ψ n).coeff n ≠ 0 := by
    rw [coeff_gkpPoly_self, prod_ne_zero_iff]
    intro j hj
    have h := hψ j hj
    intro heq
    apply h
    linarith
  have hdeg : (gkpPoly a b c φ ψ n).natDegree = n :=
    le_antisymm (natDegree_gkpPoly_le a b c φ ψ n) (le_natDegree_of_ne_zero hne)
  refine ⟨hdeg, ?_⟩
  rw [leadingCoeff, hdeg, coeff_gkpPoly_self]

/-- Exact degree of `gkpPoly a b c φ ψ n` when `ψ_j ≠ -a (j - 1)` for `1 ≤ j ≤ n`. -/
theorem natDegree_gkpPoly {a b c : ℝ} {φ ψ : ℕ → ℝ} {n : ℕ}
    (hψ : ∀ j ∈ Icc 1 n, ψ j ≠ -a * ((j : ℝ) - 1)) :
    (gkpPoly a b c φ ψ n).natDegree = n :=
  (natDegree_and_leadingCoeff_gkpPoly hψ).1

/-- Leading coefficient of `gkpPoly a b c φ ψ n` when `ψ_j ≠ -a (j - 1)` for `1 ≤ j ≤ n`. -/
theorem leadingCoeff_gkpPoly {a b c : ℝ} {φ ψ : ℕ → ℝ} {n : ℕ}
    (hψ : ∀ j ∈ Icc 1 n, ψ j ≠ -a * ((j : ℝ) - 1)) :
    (gkpPoly a b c φ ψ n).leadingCoeff = ∏ j ∈ Icc 1 n, (a * ((j : ℝ) - 1) + ψ j) :=
  (natDegree_and_leadingCoeff_gkpPoly hψ).2

/-- Exact degree and leading coefficient of `gkpSeq φ ψ n` when `ψ_j ≠ j - 1` for `1 ≤ j ≤ n`. -/
theorem natDegree_and_leadingCoeff_gkpSeq {φ ψ : ℕ → ℝ} {n : ℕ}
    (hψ : ∀ j ∈ Icc 1 n, ψ j ≠ (j : ℝ) - 1) :
    (gkpSeq φ ψ n).natDegree = n ∧
      (gkpSeq φ ψ n).leadingCoeff = ∏ j ∈ Icc 1 n, (-((j : ℝ) - 1) + ψ j) := by
  rw [gkpSeq_eq_gkpPoly]
  have hψ' : ∀ j ∈ Icc 1 n, ψ j ≠ -(-1 : ℝ) * ((j : ℝ) - 1) := by
    intro j hj
    simpa using hψ j hj
  obtain ⟨hd, hl⟩ := natDegree_and_leadingCoeff_gkpPoly (a := -1) (b := 0) (c := 1) (φ := φ) hψ'
  refine ⟨hd, hl.trans (prod_congr rfl fun j _ ↦ by ring)⟩

/-- Exact degree of `gkpSeq φ ψ n` under `ψ_j ≠ j - 1` for `1 ≤ j ≤ n`. -/
theorem natDegree_gkpSeq {φ ψ : ℕ → ℝ} {n : ℕ} (hψ : ∀ j ∈ Icc 1 n, ψ j ≠ (j : ℝ) - 1) :
    (gkpSeq φ ψ n).natDegree = n :=
  (natDegree_and_leadingCoeff_gkpSeq hψ).1

/-- Leading coefficient of `gkpSeq φ ψ n` under `ψ_j ≠ j - 1` for `1 ≤ j ≤ n`. -/
theorem leadingCoeff_gkpSeq {φ ψ : ℕ → ℝ} {n : ℕ} (hψ : ∀ j ∈ Icc 1 n, ψ j ≠ (j : ℝ) - 1) :
    (gkpSeq φ ψ n).leadingCoeff = ∏ j ∈ Icc 1 n, (-((j : ℝ) - 1) + ψ j) :=
  (natDegree_and_leadingCoeff_gkpSeq hψ).2

/-- Under `|φ_j| + ψ_j < 0` for all `j ≥ 1`, `gkpSeq φ ψ n` has degree `n` and is nonzero. -/
theorem natDegree_gkpSeq_of_abs_add_lt {φ ψ : ℕ → ℝ} (h : ∀ j ≥ 1, |φ j| + ψ j < 0) (n : ℕ) :
    (gkpSeq φ ψ n).natDegree = n := by
  refine natDegree_gkpSeq fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  have hlt := h j hj1
  have habs : 0 ≤ |φ j| := abs_nonneg _
  have hjr : (0 : ℝ) ≤ (j : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    linarith
  linarith

/-- Under `|φ_j| + ψ_j < 0` for all `j ≥ 1`, `gkpSeq φ ψ n ≠ 0` for every `n : ℕ`. -/
theorem gkpSeq_ne_zero_of_abs_add_lt {φ ψ : ℕ → ℝ} (h : ∀ j ≥ 1, |φ j| + ψ j < 0) (n : ℕ) :
    gkpSeq φ ψ n ≠ 0 := by
  intro hz
  rcases n with _ | m
  · simp at hz
  · have hd := natDegree_gkpSeq_of_abs_add_lt h (m + 1)
    rw [hz, natDegree_zero] at hd
    omega

/-- Two-index coefficient recurrence for `gkpPoly` (`\eqref{gkp1}`): for `n ≥ 1` and `j ≥ 1`,
`a_{n, j} = c (j + 1) a_{n-1, j+1} + (b j + φ_n) a_{n-1, j} + (a j + ψ_n - a) a_{n-1, j-1}`. -/
theorem coeff_gkpPoly_succ (a b c : ℝ) (φ ψ : ℕ → ℝ) (n j : ℕ) :
    (gkpPoly a b c φ ψ (n + 1)).coeff (j + 1) =
      c * ((j : ℝ) + 2) * (gkpPoly a b c φ ψ n).coeff (j + 2) +
        (b * ((j : ℝ) + 1) + φ (n + 1)) * (gkpPoly a b c φ ψ n).coeff (j + 1) +
        (a * ((j : ℝ) + 1) + ψ (n + 1) - a) * (gkpPoly a b c φ ψ n).coeff j := by
  rw [gkpPoly_succ]
  simp only [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul, coeff_derivative]
  rcases j with _ | j
  · have hx0 : (X ^ 2 * (gkpPoly a b c φ ψ n).derivative).coeff 1 = 0 := by
      rw [sq, mul_assoc, coeff_X_mul, coeff_X_mul_zero]
    rw [hx0]
    push_cast
    ring
  · rw [coeff_X_pow_mul, coeff_derivative]
    push_cast
    ring

/-- Constant-term recurrence for `gkpPoly`: `a_{n+1, 0} = c a_{n, 1} + φ_{n+1} a_{n, 0}`. -/
theorem coeff_gkpPoly_succ_zero (a b c : ℝ) (φ ψ : ℕ → ℝ) (n : ℕ) :
    (gkpPoly a b c φ ψ (n + 1)).coeff 0 =
      c * (gkpPoly a b c φ ψ n).coeff 1 + φ (n + 1) * (gkpPoly a b c φ ψ n).coeff 0 := by
  rw [gkpPoly_succ]
  simp [add_mul, mul_assoc, coeff_derivative]

/-- Solution to the Graham–Knuth–Patashnik two-parameter recurrence (`\eqref{gkp2}`) when
`B' ≠ 0`: setting `c = 0`, `b = B`, `a = B'`, `φ_n = A n + C`, `ψ_n = A' n + B' + C'`, the
coefficients `a_{n, j} = (gkpPoly B' B 0 φ ψ n).coeff j` satisfy
`a_{n+1, j+1} = (A (n + 1) + B (j + 1) + C) a_{n, j+1} + (A' (n + 1) + B' (j + 1) + C') a_{n, j}`.
-/
theorem coeff_gkpPoly_of_gkpRecurrence (A B C A' B' C' : ℝ) (n j : ℕ) :
    let φ : ℕ → ℝ := fun k ↦ A * (k : ℝ) + C
    let ψ : ℕ → ℝ := fun k ↦ A' * (k : ℝ) + B' + C'
    (gkpPoly B' B 0 φ ψ (n + 1)).coeff (j + 1) =
      (A * ((n : ℝ) + 1) + B * ((j : ℝ) + 1) + C) * (gkpPoly B' B 0 φ ψ n).coeff (j + 1) +
        (A' * ((n : ℝ) + 1) + B' * ((j : ℝ) + 1) + C') * (gkpPoly B' B 0 φ ψ n).coeff j := by
  dsimp only
  rw [coeff_gkpPoly_succ]
  push_cast
  ring

end DegreeAndCoefficients

section AffineAndEndpoints

/-- Affine normalization connecting any general GKP sequence `gkpPoly a b c φ ψ` (where `a ≠ 0`
and `a x^2 + b x + c` has two distinct real roots `ω₁ < ω₂`) to the normalized sequence
`gkpSeq φ' ψ'` on `[-1, 1]` (Remark `\ref{misi}`). -/
theorem gkpPoly_eq_comp_gkpSeq {a b c ω₁ ω₂ : ℝ} (ha : a ≠ 0) (hω : ω₁ < ω₂)
    (hquad : C a * X ^ 2 + C b * X + C c = C a * (X - C ω₁) * (X - C ω₂))
    (φ ψ : ℕ → ℝ) (n : ℕ) :
    let γ : ℝ := -a / 2 * (ω₂ - ω₁)
    let μ : ℝ := 2 / (ω₂ - ω₁)
    let ν : ℝ := -(ω₂ + ω₁) / (ω₂ - ω₁)
    let φ' : ℕ → ℝ := fun k ↦ -1 / (a * (ω₂ - ω₁)) * (2 * φ k + (ω₂ + ω₁) * ψ k)
    let ψ' : ℕ → ℝ := fun k ↦ -1 / a * ψ k
    gkpPoly a b c φ ψ n = C (γ ^ n) * (gkpSeq φ' ψ' n).comp (C μ * X + C ν) := by
  dsimp only
  have hdiff : ω₂ - ω₁ ≠ 0 := sub_ne_zero.mpr hω.ne'
  set Y : ℝ[X] := C (2 / (ω₂ - ω₁)) * X + C (-(ω₂ + ω₁) / (ω₂ - ω₁))
  have hpoly : (C a * X ^ 2 + C b * X + C c) * C (2 / (ω₂ - ω₁)) =
      C (-a / 2 * (ω₂ - ω₁)) * (1 - Y ^ 2) := by
    rw [hquad]
    have hquad_exp : C a * (X - C ω₁) * (X - C ω₂) * C (2 / (ω₂ - ω₁)) =
        C (a * ω₁ * ω₂ * (2 / (ω₂ - ω₁))) +
          C (-a * (ω₁ + ω₂) * (2 / (ω₂ - ω₁))) * X +
          C (a * (2 / (ω₂ - ω₁))) * X ^ 2 := by
      simp only [map_mul, map_add, map_neg]
      ring
    have hrhs_exp : C (-a / 2 * (ω₂ - ω₁)) * (1 - Y ^ 2) =
        C ((-a / 2 * (ω₂ - ω₁)) * (1 - (-(ω₂ + ω₁) / (ω₂ - ω₁)) ^ 2)) +
          C ((-a / 2 * (ω₂ - ω₁)) * (-2 * (2 / (ω₂ - ω₁)) * (-(ω₂ + ω₁) / (ω₂ - ω₁)))) * X +
          C ((-a / 2 * (ω₂ - ω₁)) * (-(2 / (ω₂ - ω₁)) ^ 2)) * X ^ 2 := by
      simp only [Y, map_mul, map_sub, map_neg, map_one, map_pow, map_ofNat]
      ring
    rw [hquad_exp, hrhs_exp]
    have hc0 : a * ω₁ * ω₂ * (2 / (ω₂ - ω₁)) =
        (-a / 2 * (ω₂ - ω₁)) * (1 - (-(ω₂ + ω₁) / (ω₂ - ω₁)) ^ 2) := by
      field_simp [hdiff]; ring
    have hc1 : -a * (ω₁ + ω₂) * (2 / (ω₂ - ω₁)) =
        (-a / 2 * (ω₂ - ω₁)) * (-2 * (2 / (ω₂ - ω₁)) * (-(ω₂ + ω₁) / (ω₂ - ω₁))) := by
      field_simp [hdiff]; ring
    have hc2 : a * (2 / (ω₂ - ω₁)) =
        (-a / 2 * (ω₂ - ω₁)) * (-(2 / (ω₂ - ω₁)) ^ 2) := by
      field_simp [hdiff]
    rw [hc0, hc1, hc2]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [gkpPoly_succ, gkpSeq_succ, ih]
    set φ' : ℕ → ℝ := fun k ↦ -1 / (a * (ω₂ - ω₁)) * (2 * φ k + (ω₂ + ω₁) * ψ k)
    set ψ' : ℕ → ℝ := fun k ↦ -1 / a * ψ k
    set c_n : ℝ[X] := C ((-a / 2 * (ω₂ - ω₁)) ^ n)
    set c_n1 : ℝ[X] := C ((-a / 2 * (ω₂ - ω₁)) ^ (n + 1))
    have hder : (c_n * (gkpSeq φ' ψ' n).comp Y).derivative =
        c_n * ((gkpSeq φ' ψ' n).derivative.comp Y) * C (2 / (ω₂ - ω₁)) := by
      rw [derivative_C_mul, derivative_comp]
      simp only [Y, derivative_add, derivative_C_mul, derivative_X, mul_one, derivative_C,
        add_zero]
      ring
    rw [hder]
    simp only [add_comp, sub_comp, mul_comp, pow_comp, X_comp, one_comp, C_comp]
    have hc_step : c_n1 = c_n * C (-a / 2 * (ω₂ - ω₁)) := by
      simp only [c_n, c_n1, pow_succ, map_mul]
    have hlin : (C (φ (n + 1)) + C (ψ (n + 1)) * X) * c_n =
        c_n1 * (C (φ' (n + 1)) + C (ψ' (n + 1)) * Y) := by
      rw [hc_step]
      have hlhs : (C (φ (n + 1)) + C (ψ (n + 1)) * X) * c_n =
          c_n * (C (φ (n + 1)) + C (ψ (n + 1)) * X) := by ring
      have hrhs : c_n * C (-a / 2 * (ω₂ - ω₁)) * (C (φ' (n + 1)) + C (ψ' (n + 1)) * Y) =
          c_n * (C ((-a / 2 * (ω₂ - ω₁)) * (φ' (n + 1) + ψ' (n + 1) * (-(ω₂ + ω₁) / (ω₂ - ω₁)))) +
            C ((-a / 2 * (ω₂ - ω₁)) * (ψ' (n + 1) * (2 / (ω₂ - ω₁)))) * X) := by
        simp only [Y, map_mul, map_add]
        ring
      have h0 : φ (n + 1) =
          (-a / 2 * (ω₂ - ω₁)) * (φ' (n + 1) + ψ' (n + 1) * (-(ω₂ + ω₁) / (ω₂ - ω₁))) := by
        dsimp only [φ', ψ']
        field_simp [ha, hdiff]; ring
      have h1 : ψ (n + 1) =
          (-a / 2 * (ω₂ - ω₁)) * (ψ' (n + 1) * (2 / (ω₂ - ω₁))) := by
        dsimp only [ψ']
        field_simp [ha, hdiff]
      rw [hlhs, hrhs, h0, h1]
    have hstep1 : (C a * X ^ 2 + C b * X + C c) *
        (c_n * ((gkpSeq φ' ψ' n).derivative.comp Y) * C (2 / (ω₂ - ω₁))) =
        c_n1 * ((1 - Y ^ 2) * ((gkpSeq φ' ψ' n).derivative.comp Y)) := by
      rw [hc_step]
      calc (C a * X ^ 2 + C b * X + C c) *
              (c_n * ((gkpSeq φ' ψ' n).derivative.comp Y) * C (2 / (ω₂ - ω₁)))
          = ((C a * X ^ 2 + C b * X + C c) * C (2 / (ω₂ - ω₁))) * c_n *
              ((gkpSeq φ' ψ' n).derivative.comp Y) := by ring
        _ = (C (-a / 2 * (ω₂ - ω₁)) * (1 - Y ^ 2)) * c_n *
              ((gkpSeq φ' ψ' n).derivative.comp Y) := by rw [hpoly]
        _ = _ := by ring
    calc (C a * X ^ 2 + C b * X + C c) *
            (c_n * ((gkpSeq φ' ψ' n).derivative.comp Y) * C (2 / (ω₂ - ω₁))) +
          (C (φ (n + 1)) + C (ψ (n + 1)) * X) * (c_n * (gkpSeq φ' ψ' n).comp Y)
        = c_n1 * ((1 - Y ^ 2) * ((gkpSeq φ' ψ' n).derivative.comp Y)) +
            ((C (φ (n + 1)) + C (ψ (n + 1)) * X) * c_n) * (gkpSeq φ' ψ' n).comp Y := by
            rw [hstep1]; ring
      _ = c_n1 * ((1 - Y ^ 2) * ((gkpSeq φ' ψ' n).derivative.comp Y)) +
            c_n1 * ((C (φ' (n + 1)) + C (ψ' (n + 1)) * Y) * (gkpSeq φ' ψ' n).comp Y) := by
            rw [hlin]; ring
      _ = _ := by rw [← mul_add]

/-- Boundary evaluation at `x = -1`: `s_n^{φ, ψ}(-1) = ∏_{j=1}^n (φ_j - ψ_j)` (`\eqref{va-1}`). -/
theorem eval_neg_one_gkpSeq (φ ψ : ℕ → ℝ) (n : ℕ) :
    (gkpSeq φ ψ n).eval (-1) = ∏ j ∈ Icc 1 n, (φ j - ψ j) := by
  have hicc : ∀ m, Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := fun m ↦ by
    ext k; simp; omega
  induction n with
  | zero => simp
  | succ n ih =>
    rw [eval_gkpSeq_succ, ih, hicc n, prod_insert (by simp)]
    ring

/-- Boundary evaluation at `x = 1`: `s_n^{φ, ψ}(1) = ∏_{j=1}^n (φ_j + ψ_j)` (`\eqref{va1}`). -/
theorem eval_one_gkpSeq (φ ψ : ℕ → ℝ) (n : ℕ) :
    (gkpSeq φ ψ n).eval 1 = ∏ j ∈ Icc 1 n, (φ j + ψ j) := by
  have hicc : ∀ m, Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := fun m ↦ by
    ext k; simp; omega
  induction n with
  | zero => simp
  | succ n ih =>
    rw [eval_gkpSeq_succ, ih, hicc n, prod_insert (by simp)]
    ring

/-- Explicit formula for `s_2^{φ, ψ}` separating out the `1 - X^2` factor. -/
theorem gkpSeq_two_eq (φ ψ : ℕ → ℝ) :
    gkpSeq φ ψ 2 =
      C (ψ 1 * (1 - ψ 2)) * (1 - X ^ 2) +
        C (φ 1 * φ 2 + ψ 1 * ψ 2) + C (φ 1 * ψ 2 + φ 2 * ψ 1) * X := by
  simp only [gkpSeq_succ, gkpSeq_zero, derivative_one, mul_zero, zero_add, mul_one,
    derivative_C, derivative_C_mul, derivative_X, map_add, map_mul, map_sub, map_one]
  ring

/-- If `s_2^{φ, ψ}(±1) = 0`, then `s_2^{φ, ψ}(x) = ψ_1 (1 - ψ_2) (1 - x^2)`. -/
theorem gkpSeq_two_eq_of_eval_pm_one {φ ψ : ℕ → ℝ}
    (hm1 : (gkpSeq φ ψ 2).eval (-1) = 0) (hp1 : (gkpSeq φ ψ 2).eval 1 = 0) :
    gkpSeq φ ψ 2 = C (ψ 1 * (1 - ψ 2)) * (1 - X ^ 2) := by
  have h2 := gkpSeq_two_eq φ ψ
  have hev1 : (gkpSeq φ ψ 2).eval 1 =
      (φ 1 * φ 2 + ψ 1 * ψ 2) + (φ 1 * ψ 2 + φ 2 * ψ 1) := by
    rw [h2]; simp
  have hevm1 : (gkpSeq φ ψ 2).eval (-1) =
      (φ 1 * φ 2 + ψ 1 * ψ 2) - (φ 1 * ψ 2 + φ 2 * ψ 1) := by
    rw [h2]; simp; ring
  have hc0 : φ 1 * φ 2 + ψ 1 * ψ 2 = 0 := by linarith
  have hc1 : φ 1 * ψ 2 + φ 2 * ψ 1 = 0 := by linarith
  rw [h2, hc0, hc1]
  simp

/-- Factorization removing common roots at `±1` (`\eqref{zemm}`): if `s_2^{φ, ψ}(±1) = 0`, then
`s_{n+2}^{φ, ψ}(x) = ψ_1 (1 - ψ_2) (1 - x^2) s_n^{φ', ψ'}(x)` where `φ'_i = φ_{i+2}` and
`ψ'_i = ψ_{i+2} - 2`. -/
theorem gkpSeq_add_two_eq_of_eval_pm_one {φ ψ : ℕ → ℝ}
    (hm1 : (gkpSeq φ ψ 2).eval (-1) = 0) (hp1 : (gkpSeq φ ψ 2).eval 1 = 0) (n : ℕ) :
    gkpSeq φ ψ (n + 2) =
      C (ψ 1 * (1 - ψ 2)) * (1 - X ^ 2) *
        gkpSeq (fun i ↦ φ (i + 2)) (fun i ↦ ψ (i + 2) - 2) n := by
  induction n with
  | zero =>
    simpa using gkpSeq_two_eq_of_eval_pm_one hm1 hp1
  | succ n ih =>
    rw [show n + 1 + 2 = n + 2 + 1 by omega, gkpSeq_succ, ih, gkpSeq_succ]
    have hder : (C (ψ 1 * (1 - ψ 2)) * (1 - X ^ 2) *
        gkpSeq (fun i ↦ φ (i + 2)) (fun i ↦ ψ (i + 2) - 2) n).derivative =
        C (ψ 1 * (1 - ψ 2)) * (-(C (2 : ℝ) * X) *
          gkpSeq (fun i ↦ φ (i + 2)) (fun i ↦ ψ (i + 2) - 2) n +
          (1 - X ^ 2) * (gkpSeq (fun i ↦ φ (i + 2)) (fun i ↦ ψ (i + 2) - 2) n).derivative) := by
      rw [derivative_mul, derivative_C_mul, derivative_sub, derivative_one, derivative_X_pow]
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_sub]
      ring
    rw [hder]
    simp only [map_sub, map_ofNat]
    ring

end AffineAndEndpoints

section InterlacingAndOrderedRoots

/-- Interlacing relation on finite sets of real numbers (Definition `\ref{dip}`): `U` interlaces `V`
when `U` and `V` have elements `u_0 < u_1 < ...` and `v_0 < v_1 < ...` alternating as
`u_0 < v_0 < u_1 < v_1 < ...` with `|U| = |V|` or `|U| = |V| + 1`. -/
def Interlaces (U V : Finset ℝ) : Prop :=
  ∃ hcard : U.card = V.card ∨ U.card = V.card + 1,
    (∀ i : Fin V.card,
      U.orderEmbOfFin rfl ⟨i.1, by omega⟩ < V.orderEmbOfFin rfl i) ∧
    (∀ i : Fin (U.card - 1),
      V.orderEmbOfFin rfl ⟨i.1, by omega⟩ < U.orderEmbOfFin rfl ⟨i.1 + 1, by omega⟩)

/-- Definitional unfolding of `Interlaces`. -/
theorem interlaces_def (U V : Finset ℝ) :
    Interlaces U V =
      ∃ hcard : U.card = V.card ∨ U.card = V.card + 1,
        (∀ i : Fin V.card,
          U.orderEmbOfFin rfl ⟨i.1, by omega⟩ < V.orderEmbOfFin rfl i) ∧
        (∀ i : Fin (U.card - 1),
          V.orderEmbOfFin rfl ⟨i.1, by omega⟩ < U.orderEmbOfFin rfl ⟨i.1 + 1, by omega⟩) := rfl

/-- A singleton `{x}` interlaces the empty set `∅`. -/
theorem interlaces_singleton_empty (x : ℝ) : Interlaces {x} ∅ :=
  ⟨Or.inr rfl, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

private lemma exists_orderEmbOfFin_eq {S : Finset ℝ} {y : ℝ} (hy : y ∈ S) :
    ∃ k : Fin S.card, S.orderEmbOfFin rfl k = y := by
  have hmem : y ∈ Set.range (S.orderEmbOfFin rfl) := by
    rw [range_orderEmbOfFin]
    exact hy
  exact hmem

/-- If `U` interlaces `V` and `V` is nonempty, then `min U < min V`. -/
theorem interlaces_min_lt_min {U V : Finset ℝ} (h : Interlaces U V) (hV : V.Nonempty) :
    have hU : U.Nonempty := card_pos.mp (by obtain ⟨hc, _⟩ := h; have := hV.card_pos; omega)
    U.min' hU < V.min' hV := by
  dsimp only
  obtain ⟨hcard, hUV, _⟩ := h
  have hU : U.Nonempty := card_pos.mp (by have := hV.card_pos; omega)
  have h0 : 0 < V.card := hV.card_pos
  have hminU : U.min' hU = U.orderEmbOfFin rfl ⟨0, by omega⟩ := by
    refine le_antisymm (Finset.min'_le _ _ (orderEmbOfFin_mem _ _ _))
      (Finset.le_min' U hU _ fun y hy ↦ ?_)
    obtain ⟨k, rfl⟩ := exists_orderEmbOfFin_eq hy
    exact (U.orderEmbOfFin rfl).monotone (Nat.zero_le _)
  have hminV : V.min' hV = V.orderEmbOfFin rfl ⟨0, h0⟩ := by
    refine le_antisymm (Finset.min'_le _ _ (orderEmbOfFin_mem _ _ _))
      (Finset.le_min' V hV _ fun y hy ↦ ?_)
    obtain ⟨k, rfl⟩ := exists_orderEmbOfFin_eq hy
    exact (V.orderEmbOfFin rfl).monotone (Nat.zero_le _)
  rw [hminU, hminV]
  exact hUV ⟨0, h0⟩

/-- If `U` interlaces `V`, then `U` and `V` are disjoint (`U ∩ V = ∅`). -/
theorem interlaces_disjoint {U V : Finset ℝ} (h : Interlaces U V) : Disjoint U V := by
  obtain ⟨hcard, hUV, hVU⟩ := h
  rw [disjoint_left]
  intro x hxU hxV
  obtain ⟨i, rfl⟩ := exists_orderEmbOfFin_eq hxU
  obtain ⟨j, hj⟩ := exists_orderEmbOfFin_eq hxV
  rcases lt_trichotomy i.1 j.1 with hij | hij | hij
  · have h0 : U.orderEmbOfFin rfl i < V.orderEmbOfFin rfl ⟨i.1, by omega⟩ :=
      hUV ⟨i.1, by omega⟩
    have h1 : V.orderEmbOfFin rfl ⟨i.1, by omega⟩ ≤ V.orderEmbOfFin rfl j :=
      (V.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (Nat.le_of_lt hij))
    rw [hj] at h1
    linarith
  · have hji : (⟨j.1, by omega⟩ : Fin U.card) = i := Fin.ext hij.symm
    have hlt := hUV j
    rw [hji, ← hj] at hlt
    exact lt_irrefl _ hlt
  · have hstep1 : U.orderEmbOfFin rfl ⟨j.1, by omega⟩ < V.orderEmbOfFin rfl j := hUV j
    have hstep2 : V.orderEmbOfFin rfl j ≤ V.orderEmbOfFin rfl ⟨i.1 - 1, by omega⟩ :=
      (V.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (by omega))
    have hstep3 : V.orderEmbOfFin rfl ⟨i.1 - 1, by omega⟩ <
        U.orderEmbOfFin rfl ⟨i.1 - 1 + 1, by omega⟩ := hVU ⟨i.1 - 1, by omega⟩
    have hi1 : 1 ≤ i.1 := by omega
    have hi2 : i.1 < U.card := i.2
    have hval : i.1 - 1 + 1 = i.1 := by omega
    have hi_eq : (⟨i.1 - 1 + 1, by omega⟩ : Fin U.card) = i := Fin.ext hval
    rw [hi_eq, ← hj] at hstep3
    linarith

/-- Dichotomy of cardinality and maximum when `U` interlaces a nonempty `V`: either
`card U = card V` and `max U < max V`, or `card U = card V + 1` and `max V < max U`. -/
theorem interlaces_card_and_max {U V : Finset ℝ} (h : Interlaces U V) (hV : V.Nonempty) :
    have hU : U.Nonempty := card_pos.mp (by obtain ⟨hc, _⟩ := h; have := hV.card_pos; omega)
    (U.card = V.card ∧ U.max' hU < V.max' hV) ∨
      (U.card = V.card + 1 ∧ V.max' hV < U.max' hU) := by
  dsimp only
  obtain ⟨hcard, hUV, hVU⟩ := h
  have hU : U.Nonempty := card_pos.mp (by have := hV.card_pos; omega)
  have hUpos : 0 < U.card := hU.card_pos
  have hVpos : 0 < V.card := hV.card_pos
  have hmaxU : U.max' hU = U.orderEmbOfFin rfl ⟨U.card - 1, Nat.sub_lt hUpos zero_lt_one⟩ := by
    refine le_antisymm (Finset.max'_le U hU _ fun y hy ↦ ?_)
      (Finset.le_max' _ _ (orderEmbOfFin_mem _ _ _))
    obtain ⟨k, rfl⟩ := exists_orderEmbOfFin_eq hy
    exact (U.orderEmbOfFin rfl).monotone (Nat.le_sub_one_of_lt k.2)
  have hmaxV : V.max' hV = V.orderEmbOfFin rfl ⟨V.card - 1, Nat.sub_lt hVpos zero_lt_one⟩ := by
    refine le_antisymm (Finset.max'_le V hV _ fun y hy ↦ ?_)
      (Finset.le_max' _ _ (orderEmbOfFin_mem _ _ _))
    obtain ⟨k, rfl⟩ := exists_orderEmbOfFin_eq hy
    exact (V.orderEmbOfFin rfl).monotone (Nat.le_sub_one_of_lt k.2)
  rcases hcard with hcard | hcard
  · left
    refine ⟨hcard, ?_⟩
    rw [hmaxU, hmaxV]
    have hlt := hUV ⟨V.card - 1, Nat.sub_lt hVpos zero_lt_one⟩
    have hidx : (⟨V.card - 1, by omega⟩ : Fin U.card) =
        ⟨U.card - 1, Nat.sub_lt hUpos zero_lt_one⟩ := Fin.ext (by dsimp; omega)
    rwa [hidx] at hlt
  · right
    refine ⟨hcard, ?_⟩
    rw [hmaxU, hmaxV]
    have hlt := hVU ⟨V.card - 1, by omega⟩
    have hidx : (⟨V.card - 1 + 1, by omega⟩ : Fin U.card) =
        ⟨U.card - 1, Nat.sub_lt hUpos zero_lt_one⟩ := Fin.ext (by dsimp; omega)
    rwa [hidx] at hlt

/-- The finite set of distinct real zeros of a polynomial `p : ℝ[X]`. -/
def realZeroSet (p : ℝ[X]) : Finset ℝ :=
  p.roots.toFinset

/-- Definitional characterization of `realZeroSet`. -/
theorem realZeroSet_def (p : ℝ[X]) : realZeroSet p = p.roots.toFinset := rfl

/-- Membership in `realZeroSet p` for a nonzero polynomial `p : ℝ[X]`. -/
theorem mem_realZeroSet_iff {p : ℝ[X]} (hp : p ≠ 0) {x : ℝ} :
    x ∈ realZeroSet p ↔ p.eval x = 0 := by
  simp [realZeroSet, mem_roots hp]

/-- A nonzero polynomial `p : ℝ[X]` has only real and simple zeros. -/
def AllRealSimpleZeros (p : ℝ[X]) : Prop :=
  p ≠ 0 ∧ p.Splits ∧ p.roots.Nodup

/-- Definitional unfolding of `AllRealSimpleZeros`. -/
theorem allRealSimpleZeros_def (p : ℝ[X]) :
    AllRealSimpleZeros p = (p ≠ 0 ∧ p.Splits ∧ p.roots.Nodup) := rfl

/-- `AllRealSimpleZeros p` is equivalent to `p ≠ 0` and `(realZeroSet p).card = p.natDegree`. -/
theorem allRealSimpleZeros_iff_card_eq_natDegree {p : ℝ[X]} :
    AllRealSimpleZeros p ↔ p ≠ 0 ∧ (realZeroSet p).card = p.natDegree := by
  constructor
  · rintro ⟨hp, hsp, hnodup⟩
    refine ⟨hp, ?_⟩
    rw [realZeroSet_def, Multiset.toFinset_card_of_nodup hnodup, ← splits_iff_card_roots]
    exact hsp
  · rintro ⟨hp, hcard⟩
    have hle1 : (realZeroSet p).card ≤ p.roots.card := Multiset.toFinset_card_le _
    have hle2 : p.roots.card ≤ p.natDegree := card_roots' p
    have heq1 : p.roots.card = p.natDegree := by omega
    have heq2 : p.roots.toFinset.card = p.roots.card := by
      rw [← realZeroSet_def]; omega
    exact ⟨hp, splits_iff_card_roots.mpr heq1, Multiset.toFinset_card_eq_card_iff_nodup.mp heq2⟩

/-- The `k`-th smallest distinct real zero of `p : ℝ[X]` (0-indexed), defaulting to `0` if
`k ≥ (realZeroSet p).card`. -/
def nthAscZero (p : ℝ[X]) (k : ℕ) : ℝ :=
  if hk : k < (realZeroSet p).card then
    (realZeroSet p).orderEmbOfFin rfl ⟨k, hk⟩
  else 0

/-- Definitional unfolding of `nthAscZero`. -/
theorem nthAscZero_def (p : ℝ[X]) (k : ℕ) :
    nthAscZero p k =
      if hk : k < (realZeroSet p).card then
        (realZeroSet p).orderEmbOfFin rfl ⟨k, hk⟩
      else 0 := rfl

/-- `nthAscZero p` is strictly increasing for `k < (realZeroSet p).card`. -/
theorem strictMonoOn_nthAscZero (p : ℝ[X]) :
    StrictMonoOn (nthAscZero p) {k | k < (realZeroSet p).card} := by
  intro i hi j hj hij
  have hi' : i < (realZeroSet p).card := hi
  have hj' : j < (realZeroSet p).card := hj
  simp only [nthAscZero_def, hi', hj', ↓reduceDIte]
  exact ((realZeroSet p).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)

/-- Every `nthAscZero p k` for `k < (realZeroSet p).card` is a root of `p`. -/
theorem eval_nthAscZero {p : ℝ[X]} (hp : p ≠ 0) {k : ℕ} (hk : k < (realZeroSet p).card) :
    p.eval (nthAscZero p k) = 0 := by
  simp only [nthAscZero_def, hk, ↓reduceDIte]
  exact (mem_realZeroSet_iff hp).mp (orderEmbOfFin_mem _ _ _)

/-- The `j`-th largest distinct real zero of `p : ℝ[X]` (1-indexed, `j ≥ 1`, so `j = 1` is the
rightmost real zero), defaulting to `0` if `j = 0` or `j > (realZeroSet p).card`. -/
def rightmostZero (p : ℝ[X]) (j : ℕ) : ℝ :=
  if hj : 1 ≤ j ∧ j ≤ (realZeroSet p).card then
    (realZeroSet p).orderEmbOfFin rfl ⟨(realZeroSet p).card - j, by omega⟩
  else 0

/-- Definitional unfolding of `rightmostZero`. -/
theorem rightmostZero_def (p : ℝ[X]) (j : ℕ) :
    rightmostZero p j =
      if hj : 1 ≤ j ∧ j ≤ (realZeroSet p).card then
        (realZeroSet p).orderEmbOfFin rfl ⟨(realZeroSet p).card - j, by omega⟩
      else 0 := rfl

/-- Every `rightmostZero p j` for `1 ≤ j ≤ (realZeroSet p).card` is a root of `p`. -/
theorem eval_rightmostZero {p : ℝ[X]} (hp : p ≠ 0) {j : ℕ}
    (hj : 1 ≤ j ∧ j ≤ (realZeroSet p).card) :
    p.eval (rightmostZero p j) = 0 := by
  simp only [rightmostZero_def, hj]
  exact (mem_realZeroSet_iff hp).mp (orderEmbOfFin_mem _ _ _)

end InterlacingAndOrderedRoots

end Papers.arxiv_2607_06578
