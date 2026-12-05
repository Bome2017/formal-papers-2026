module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mario DeFranco, "On the leading and penultimate leading coefficients for NRS(2) applied to a cubic
polynomial", arXiv:2603.10728 (2026-03-11), https://arxiv.org/abs/2603.10728. Original paper
copyright (c) 2026 Mario DeFranco, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/
public import Papers.arxiv_2603_10728.MultisetCone

/-!
# Leading and Penultimate Leading Coefficients for NRS(2) on a Cubic Polynomial

This module formalizes Section 4 (`\label{s formulas}`) of Mario DeFranco,
*On the leading and penultimate leading coefficients for NRS(2) applied to a cubic polynomial*
(`arXiv:2603.10728`), establishing the recursive definitions, constructive multiset sequences,
shift identities, parity-cone membership, and Chebyshev positivity (`IsCHPos`) for the leading
and penultimate leading coefficients inside `Papers.«arxiv-2603.10728».ChebyshevShift`.

## Main declarations

- **Recursive coefficient sequences (`\label{d lc0 rec}`, `\label{d lc1 rec}`)**:
  - `Papers.«arxiv-2603.10728».ChebyshevShift.teLead`,
    `Papers.«arxiv-2603.10728».ChebyshevShift.tePen`,
    `Papers.«arxiv-2603.10728».ChebyshevShift.te`, with `teLead_def`, `tePen_def`, `te_def`,
    `te_zero`, `te_one`, `te_add_two`, and the base and step equation lemmas (`teLead_zero_*`,
    `teLead_succ_*`, `tePen_zero_*`, `tePen_succ_*`, `te_zero_*`, `te_succ_*`).
  - `Papers.«arxiv-2603.10728».ChebyshevShift.LiteralLeadStepEq` and
    `Papers.«arxiv-2603.10728».ChebyshevShift.literalLeadStepEq_def`: formalization of the literal
    self-referential equation in `\eqref{0 rec}`.
- **Constructive multiset sequences $M_{n,0}$ and $M_{n,1}$**:
  - `Papers.«arxiv-2603.10728».ChebyshevShift.leadMultiset` and
    `Papers.«arxiv-2603.10728».ChebyshevShift.penMultiset`, with `_def`, `_zero`, `_succ`.
- **Leading-coefficient structure and positivity (`\label{t 0 main}`, Corollary 1)**:
  - `Papers.«arxiv-2603.10728».ChebyshevShift.te_one_zero_eq_shift`,
    `Papers.«arxiv-2603.10728».ChebyshevShift.te_neg_one_zero_eq`,
    `Papers.«arxiv-2603.10728».ChebyshevShift.te_zero_zero_eq_tiMultiset`,
    `Papers.«arxiv-2603.10728».ChebyshevShift.leadMultiset_mem_parityCone`,
    `Papers.«arxiv-2603.10728».ChebyshevShift.te_succ_zero_zero_eq`, and
    `Papers.«arxiv-2603.10728».ChebyshevShift.proj_te_zero_mem_chPos`.
- **Penultimate-coefficient structure and positivity (`\label{t lc1 s}`, `\label{t 1 main}`,
  Corollary 2)**:
  - `Papers.«arxiv-2603.10728».ChebyshevShift.te_one_one_eq_shift`,
    `Papers.«arxiv-2603.10728».ChebyshevShift.te_neg_one_one_eq`,
    `Papers.«arxiv-2603.10728».ChebyshevShift.te_zero_one_eq_tiMultiset`,
    `Papers.«arxiv-2603.10728».ChebyshevShift.penMultiset_mem_parityCone`,
    `Papers.«arxiv-2603.10728».ChebyshevShift.penMultiset_shift_neg_one_mem_parityCone`,
    `Papers.«arxiv-2603.10728».ChebyshevShift.leadMultiset_shift_neg_two_mem_parityCone`,
    `Papers.«arxiv-2603.10728».ChebyshevShift.te_succ_zero_one_eq`, and
    `Papers.«arxiv-2603.10728».ChebyshevShift.proj_te_one_mem_chPos`.

## Source correspondence

- `NRS_2_d3_pen.tex`, Section 4 (`\label{s formulas}`,
  lines 413–642):
  - Definition `\label{d lc0 rec}` (lines 429–447): `teLead`, `te`, `LiteralLeadStepEq`.
  - Theorem 2 (`\label{t 0 main}`, `\eqref{s0}`–`\eqref{e0 form}`, lines 451–509):
    `te_one_zero_eq_shift`, `te_neg_one_zero_eq`, `te_zero_zero_eq_tiMultiset`,
    `leadMultiset_mem_parityCone`, `te_succ_zero_zero_eq`.
  - Corollary 1 (lines 510–517): `proj_te_zero_mem_chPos`.
  - Definition `\label{d lc1 rec}` (lines 528–551): `tePen`, `te`.
  - Theorem 3 (`\label{t lc1 s}`, `\eqref{lc1 1}`–`\eqref{lc1 -1}`, lines 553–582):
    `te_one_one_eq_shift`, `te_neg_one_one_eq`.
  - Theorem 4 (`\label{t 1 main}`, `\eqref{1 main form}`, lines 584–630):
    `penMultiset`, `te_zero_one_eq_tiMultiset`, `penMultiset_mem_parityCone`,
    `te_succ_zero_one_eq`.
  - Corollary 2 (lines 631–641): `proj_te_one_mem_chPos`.

## Formalization notes

- Line 417 (`NRS_2_d3_pen.tex`): `"sing"` is a typographical omission of `"Using"`.
- Definition `\label{d lc0 rec}` (lines 437–443): the right-hand sides of `\eqref{0 rec}`,
  `\eqref{1 rec}`, and the first three lines of `\te(n+1,-1,0)` print `n + 1` in place of `n`, and
  the base value `\te(0,-1,0) = \ti_1` (used in line 474) is omitted from the display on lines
  431–434.
- Proof of Theorem 2 (`\label{t 0 main}`, line 476): prints $h_2 \in \tilde{\mathrm{CH}}_2(2)$ in
  place of $\tilde{h}_2 \in \tilde{\mathrm{CH}}_2(2)$.
- Definition `\label{d lc1 rec}` (lines 545–549): lines `\eqref{d 3}` and `\eqref{d 7}` omit
  leading `+` signs in the `align` display, and line `\eqref{d 4}` writes $h_1$ (the left action
  of `Polynomial.Chebyshev.S ℤ 1`) instead of $\tilde{h}_1$.
- Theorem 3 (`\label{t lc1 s}`, lines 555, 568): equation `\eqref{lc1 1}` omits a closing
  parenthesis (`S_{-1}(\te(n,0,1)`), and line 568 states equality with $\te(n,1,1)$ instead of
  $\te(n+1,1,1)$.
- Proof of Theorem 4 (`\label{t 1 main}`, lines 607–609, 628): lines 608–609 write
  $W_0(\te(n,0,1), \te(n,0,0), \te(n,0,1))$ and $W_0(\te(n,0,0), \te(n,0,1), \te(n,0,1))$ in place
  of $W_0(\te(n,0,0), \te(n,0,0), \te(n,0,1))$ and $W_0(\te(n,0,0), \te(n,0,1), \te(n,0,0))$
  (matching `\eqref{1 main form}`), and line 628 writes $\bigcup_{i=1}^2 (M_{n,0} + M_{n,1})$ for
  the two-fold multiset sum.
- Proof of Corollary 2 (line 640): the final sentence breaks off after
  "$S_{-2}(\te(n,0,0)) \in \tilde{\mathrm{CH}}_2(c)$ with $c = 2^{n+1}-2 \geq 0$."
-/

namespace Papers.arxiv_2603_10728

open Polynomial
open scoped Polynomial

public section

namespace ChebyshevShift

/-! ### 1. Recursive definitions `\label{d lc0 rec}` and `\label{d lc1 rec}` -/

section RecurrenceDefinitions

/-- Leading-coefficient recurrence sequence $\tilde{e}(n, i, 0)$ (`teLead n i`) in
`ChebyshevShift ℤ`, where step `n + 1` depends recursively on step `n`. -/
@[expose] noncomputable def teLead : ℕ → ℤ → ChebyshevShift ℤ
  | 0, 0 => ti ℤ 2
  | 0, 1 => ti ℤ 1
  | 0, -1 => ti ℤ 1
  | 0, _ => 0
  | n + 1, 0 => teLead n 0 * (teLead n 0 * teLead n 0 - teLead n 1 * teLead n 1)
  | n + 1, 1 =>
    teLead n 1 * teLead n 0 * teLead n 0 + teLead n 0 * teLead n 0 * teLead n 1 -
      teLead n 1 * ti ℤ 1 * teLead n 0 * teLead n 1
  | n + 1, -1 =>
    teLead n 1 * teLead n 0 * teLead n 0 + teLead n 0 * teLead n 0 * teLead n 1 -
      teLead n 1 * ti ℤ 1 * teLead n 0 * teLead n 1 +
      teLead n (-1) * teLead n (-1) * (teLead n (-1) - teLead n 1)
  | _ + 1, _ => 0

/-- Penultimate leading-coefficient recurrence sequence $\tilde{e}(n, i, 1)$ (`tePen n i`) in
`ChebyshevShift ℤ`. -/
@[expose] noncomputable def tePen : ℕ → ℤ → ChebyshevShift ℤ
  | 0, 0 => 0
  | 0, 1 => 0
  | 0, -1 => ti ℤ 0
  | 0, _ => 0
  | n + 1, 0 =>
    W₀ ℤ (teLead n 0) (teLead n 0) (tePen n 0 + shift ℤ (-1) (teLead n 0)) +
      W₀ ℤ (teLead n 0) (tePen n 0) (teLead n 0) +
      W₀ ℤ (tePen n 0) (teLead n 0) (teLead n 0)
  | n + 1, 1 =>
    W₁ ℤ (teLead n 0) (teLead n 0) (tePen n 0 + shift ℤ (-1) (teLead n 0)) +
      W₁ ℤ (teLead n 0) (tePen n 0) (teLead n 0) +
      W₁ ℤ (tePen n 0) (teLead n 0) (teLead n 0)
  | n + 1, -1 =>
    W₁ ℤ (teLead n 0) (teLead n 0) (tePen n 0 + shift ℤ (-1) (teLead n 0)) +
      W₁ ℤ (teLead n 0) (tePen n 0) (teLead n 0) +
      tePen n (-1) * teLead n 0 * teLead n 0 +
      tePen n 0 * teLead n 0 * shift ℤ (-1) (teLead n 0) -
      tePen n (-1) * (Polynomial.Chebyshev.S ℤ 1 • (teLead n 0 * shift ℤ (-1) (teLead n 0))) +
      (2 : ℤ) • (shift ℤ (-1) (teLead n 0) * teLead n 0 * shift ℤ (-1) (teLead n 0)) -
      shift ℤ (-1) (teLead n 0) * ti ℤ 1 * shift ℤ (-1) (teLead n 0) * shift ℤ (-1) (teLead n 0) +
      shift ℤ (-1) (teLead n 0) * (tePen n (-1) - tePen n 1) * shift ℤ (-1) (teLead n 0)
  | _ + 1, _ => 0

/-- Definitional unfolding of `teLead`. -/
theorem teLead_def (n : ℕ) (i : ℤ) :
    teLead n i =
      match n, i with
      | 0, 0 => ti ℤ 2
      | 0, 1 => ti ℤ 1
      | 0, -1 => ti ℤ 1
      | 0, _ => 0
      | k + 1, 0 => teLead k 0 * (teLead k 0 * teLead k 0 - teLead k 1 * teLead k 1)
      | k + 1, 1 =>
        teLead k 1 * teLead k 0 * teLead k 0 + teLead k 0 * teLead k 0 * teLead k 1 -
          teLead k 1 * ti ℤ 1 * teLead k 0 * teLead k 1
      | k + 1, -1 =>
        teLead k 1 * teLead k 0 * teLead k 0 + teLead k 0 * teLead k 0 * teLead k 1 -
          teLead k 1 * ti ℤ 1 * teLead k 0 * teLead k 1 +
          teLead k (-1) * teLead k (-1) * (teLead k (-1) - teLead k 1)
      | _ + 1, _ => 0 := by
  cases n <;> rcases i with (_ | _ | _) | (_ | _) <;> rfl

/-- Definitional unfolding of `tePen`. -/
theorem tePen_def (n : ℕ) (i : ℤ) :
    tePen n i =
      match n, i with
      | 0, 0 => 0
      | 0, 1 => 0
      | 0, -1 => ti ℤ 0
      | 0, _ => 0
      | k + 1, 0 =>
        W₀ ℤ (teLead k 0) (teLead k 0) (tePen k 0 + shift ℤ (-1) (teLead k 0)) +
          W₀ ℤ (teLead k 0) (tePen k 0) (teLead k 0) +
          W₀ ℤ (tePen k 0) (teLead k 0) (teLead k 0)
      | k + 1, 1 =>
        W₁ ℤ (teLead k 0) (teLead k 0) (tePen k 0 + shift ℤ (-1) (teLead k 0)) +
          W₁ ℤ (teLead k 0) (tePen k 0) (teLead k 0) +
          W₁ ℤ (tePen k 0) (teLead k 0) (teLead k 0)
      | k + 1, -1 =>
        W₁ ℤ (teLead k 0) (teLead k 0) (tePen k 0 + shift ℤ (-1) (teLead k 0)) +
          W₁ ℤ (teLead k 0) (tePen k 0) (teLead k 0) +
          tePen k (-1) * teLead k 0 * teLead k 0 +
          tePen k 0 * teLead k 0 * shift ℤ (-1) (teLead k 0) -
          tePen k (-1) *
            (Polynomial.Chebyshev.S ℤ 1 • (teLead k 0 * shift ℤ (-1) (teLead k 0))) +
          (2 : ℤ) • (shift ℤ (-1) (teLead k 0) * teLead k 0 * shift ℤ (-1) (teLead k 0)) -
          shift ℤ (-1) (teLead k 0) * ti ℤ 1 * shift ℤ (-1) (teLead k 0) *
            shift ℤ (-1) (teLead k 0) +
          shift ℤ (-1) (teLead k 0) * (tePen k (-1) - tePen k 1) * shift ℤ (-1) (teLead k 0)
      | _ + 1, _ => 0 := by
  cases n <;> rcases i with (_ | _ | _) | (_ | _) <;> rfl

/-- Step equation for `teLead (n + 1) 0`. -/
theorem teLead_succ_zero (n : ℕ) :
    teLead (n + 1) 0 =
      teLead n 0 * (teLead n 0 * teLead n 0 - teLead n 1 * teLead n 1) := rfl

/-- Step equation for `teLead (n + 1) 1`. -/
theorem teLead_succ_one (n : ℕ) :
    teLead (n + 1) 1 =
      teLead n 1 * teLead n 0 * teLead n 0 + teLead n 0 * teLead n 0 * teLead n 1 -
        teLead n 1 * ti ℤ 1 * teLead n 0 * teLead n 1 := rfl

/-- Step equation for `teLead (n + 1) (-1)`. -/
theorem teLead_succ_neg_one (n : ℕ) :
    teLead (n + 1) (-1) =
      teLead n 1 * teLead n 0 * teLead n 0 + teLead n 0 * teLead n 0 * teLead n 1 -
        teLead n 1 * ti ℤ 1 * teLead n 0 * teLead n 1 +
        teLead n (-1) * teLead n (-1) * (teLead n (-1) - teLead n 1) := rfl

/-- Step equation for `tePen (n + 1) 0`. -/
theorem tePen_succ_zero (n : ℕ) :
    tePen (n + 1) 0 =
      W₀ ℤ (teLead n 0) (teLead n 0) (tePen n 0 + shift ℤ (-1) (teLead n 0)) +
        W₀ ℤ (teLead n 0) (tePen n 0) (teLead n 0) +
        W₀ ℤ (tePen n 0) (teLead n 0) (teLead n 0) := rfl

/-- Step equation for `tePen (n + 1) 1`. -/
theorem tePen_succ_one (n : ℕ) :
    tePen (n + 1) 1 =
      W₁ ℤ (teLead n 0) (teLead n 0) (tePen n 0 + shift ℤ (-1) (teLead n 0)) +
        W₁ ℤ (teLead n 0) (tePen n 0) (teLead n 0) +
        W₁ ℤ (tePen n 0) (teLead n 0) (teLead n 0) := rfl

/-- Step equation for `tePen (n + 1) (-1)`. -/
theorem tePen_succ_neg_one (n : ℕ) :
    tePen (n + 1) (-1) =
      W₁ ℤ (teLead n 0) (teLead n 0) (tePen n 0 + shift ℤ (-1) (teLead n 0)) +
        W₁ ℤ (teLead n 0) (tePen n 0) (teLead n 0) +
        tePen n (-1) * teLead n 0 * teLead n 0 +
        tePen n 0 * teLead n 0 * shift ℤ (-1) (teLead n 0) -
        tePen n (-1) *
          (Polynomial.Chebyshev.S ℤ 1 • (teLead n 0 * shift ℤ (-1) (teLead n 0))) +
        (2 : ℤ) • (shift ℤ (-1) (teLead n 0) * teLead n 0 * shift ℤ (-1) (teLead n 0)) -
        shift ℤ (-1) (teLead n 0) * ti ℤ 1 * shift ℤ (-1) (teLead n 0) *
          shift ℤ (-1) (teLead n 0) +
        shift ℤ (-1) (teLead n 0) * (tePen n (-1) - tePen n 1) * shift ℤ (-1) (teLead n 0) :=
  rfl

/-- Unified recursive family $\tilde{e}(n, i, j)$ in `ChebyshevShift ℤ` (`j = 0` for leading
coefficients, `j = 1` for penultimate leading coefficients, and `0` otherwise). -/
@[expose] noncomputable def te (n : ℕ) (i : ℤ) : ℕ → ChebyshevShift ℤ
  | 0 => teLead n i
  | 1 => tePen n i
  | _ + 2 => 0

/-- Definitional unfolding of `te`. -/
theorem te_def (n : ℕ) (i : ℤ) (j : ℕ) :
    te n i j = match j with | 0 => teLead n i | 1 => tePen n i | _ + 2 => 0 := rfl

@[simp, grind =] theorem te_zero (n : ℕ) (i : ℤ) : te n i 0 = teLead n i := rfl
@[simp, grind =] theorem te_one (n : ℕ) (i : ℤ) : te n i 1 = tePen n i := rfl
@[simp] theorem te_add_two (n : ℕ) (i : ℤ) (j : ℕ) : te n i (j + 2) = 0 := rfl

@[simp] theorem teLead_zero_zero : teLead 0 0 = ti ℤ 2 := rfl
@[simp] theorem teLead_zero_one : teLead 0 1 = ti ℤ 1 := rfl
@[simp] theorem teLead_zero_neg_one : teLead 0 (-1) = ti ℤ 1 := rfl
@[simp] theorem tePen_zero_zero : tePen 0 0 = 0 := rfl
@[simp] theorem tePen_zero_one : tePen 0 1 = 0 := rfl
@[simp] theorem tePen_zero_neg_one : tePen 0 (-1) = ti ℤ 0 := rfl

/-- Base equation `te 0 0 0 = ti ℤ 2`. -/
theorem te_zero_zero_zero : te 0 0 0 = ti ℤ 2 := rfl
/-- Base equation `te 0 1 0 = ti ℤ 1`. -/
theorem te_zero_one_zero : te 0 1 0 = ti ℤ 1 := rfl
/-- Base equation `te 0 (-1) 0 = ti ℤ 1`. -/
theorem te_zero_neg_one_zero : te 0 (-1) 0 = ti ℤ 1 := rfl

/-- Step equation for `te (n + 1) 0 0`. -/
theorem te_succ_zero_zero (n : ℕ) :
    te (n + 1) 0 0 = te n 0 0 * (te n 0 0 * te n 0 0 - te n 1 0 * te n 1 0) := rfl

/-- Step equation for `te (n + 1) 1 0`. -/
theorem te_succ_one_zero (n : ℕ) :
    te (n + 1) 1 0 =
      te n 1 0 * te n 0 0 * te n 0 0 + te n 0 0 * te n 0 0 * te n 1 0 -
        te n 1 0 * ti ℤ 1 * te n 0 0 * te n 1 0 := rfl

/-- Step equation for `te (n + 1) (-1) 0`. -/
theorem te_succ_neg_one_zero (n : ℕ) :
    te (n + 1) (-1) 0 =
      te n 1 0 * te n 0 0 * te n 0 0 + te n 0 0 * te n 0 0 * te n 1 0 -
        te n 1 0 * ti ℤ 1 * te n 0 0 * te n 1 0 +
        te n (-1) 0 * te n (-1) 0 * (te n (-1) 0 - te n 1 0) := rfl

/-- Base equation `te 0 0 1 = 0`. -/
theorem te_zero_zero_one : te 0 0 1 = 0 := rfl
/-- Base equation `te 0 1 1 = 0`. -/
theorem te_zero_one_one : te 0 1 1 = 0 := rfl
/-- Base equation `te 0 (-1) 1 = ti ℤ 0`. -/
theorem te_zero_neg_one_one : te 0 (-1) 1 = ti ℤ 0 := rfl

/-- Step equation for `te (n + 1) 0 1`. -/
theorem te_succ_zero_one (n : ℕ) :
    te (n + 1) 0 1 =
      W₀ ℤ (te n 0 0) (te n 0 0) (te n 0 1 + shift ℤ (-1) (te n 0 0)) +
        W₀ ℤ (te n 0 0) (te n 0 1) (te n 0 0) +
        W₀ ℤ (te n 0 1) (te n 0 0) (te n 0 0) := rfl

/-- Step equation for `te (n + 1) 1 1`. -/
theorem te_succ_one_one (n : ℕ) :
    te (n + 1) 1 1 =
      W₁ ℤ (te n 0 0) (te n 0 0) (te n 0 1 + shift ℤ (-1) (te n 0 0)) +
        W₁ ℤ (te n 0 0) (te n 0 1) (te n 0 0) +
        W₁ ℤ (te n 0 1) (te n 0 0) (te n 0 0) := rfl

/-- Step equation for `te (n + 1) (-1) 1`. -/
theorem te_succ_neg_one_one (n : ℕ) :
    te (n + 1) (-1) 1 =
      W₁ ℤ (te n 0 0) (te n 0 0) (te n 0 1 + shift ℤ (-1) (te n 0 0)) +
        W₁ ℤ (te n 0 0) (te n 0 1) (te n 0 0) +
        te n (-1) 1 * te n 0 0 * te n 0 0 +
        te n 0 1 * te n 0 0 * shift ℤ (-1) (te n 0 0) -
        te n (-1) 1 * (Polynomial.Chebyshev.S ℤ 1 • (te n 0 0 * shift ℤ (-1) (te n 0 0))) +
        (2 : ℤ) • (shift ℤ (-1) (te n 0 0) * te n 0 0 * shift ℤ (-1) (te n 0 0)) -
        shift ℤ (-1) (te n 0 0) * ti ℤ 1 * shift ℤ (-1) (te n 0 0) * shift ℤ (-1) (te n 0 0) +
        shift ℤ (-1) (te n 0 0) * (te n (-1) 1 - te n 1 1) * shift ℤ (-1) (te n 0 0) := rfl

/-- The self-referential fixed-point relation `x = x * (x * x - y * y)` in
`ChebyshevShift ℤ`. -/
def LiteralLeadStepEq (x y : ChebyshevShift ℤ) : Prop :=
  x = x * (x * x - y * y)

/-- Definitional characterization of `LiteralLeadStepEq`. -/
theorem literalLeadStepEq_def (x y : ChebyshevShift ℤ) :
    LiteralLeadStepEq x y ↔ x = x * (x * x - y * y) := Iff.rfl

end RecurrenceDefinitions

/-! ### 2. Constructive multiset sequences `leadMultiset` and `penMultiset` -/

section MultisetSequences

/-- Constructive multiset sequence $M_{n,0}$ for $\tilde{e}(n, 0, 0) = \tilde{h}(M_{n,0})$. -/
@[expose] def leadMultiset : ℕ → Multiset ℤ
  | 0 => {2}
  | n + 1 =>
    liftConeMul (leadMultiset n) (minkowskiAdd (leadMultiset n) (leadMultiset n))

/-- Definitional unfolding of `leadMultiset`. -/
theorem leadMultiset_def (n : ℕ) :
    leadMultiset n =
      match n with
      | 0 => {2}
      | k + 1 =>
        liftConeMul (leadMultiset k) (minkowskiAdd (leadMultiset k) (leadMultiset k)) := by
  cases n <;> rfl

@[simp, grind =] theorem leadMultiset_zero : leadMultiset 0 = {2} := rfl

/-- Step equation for `leadMultiset`. -/
theorem leadMultiset_succ (n : ℕ) :
    leadMultiset (n + 1) =
      liftConeMul (leadMultiset n) (minkowskiAdd (leadMultiset n) (leadMultiset n)) := rfl

/-- Constructive multiset sequence $M_{n,1}$ for $\tilde{e}(n, 0, 1) = \tilde{h}(M_{n,1})$. -/
@[expose] def penMultiset : ℕ → Multiset ℤ
  | 0 => 0
  | n + 1 =>
    liftConeMul (leadMultiset n)
        (minkowskiAdd (leadMultiset n) (multisetShift (-1) (leadMultiset n))) +
      (2 : ℕ) •
        liftConeMul (leadMultiset n) (minkowskiAdd (leadMultiset n) (penMultiset n)) +
      liftConeMul (penMultiset n) (minkowskiAdd (leadMultiset n) (leadMultiset n))

/-- Definitional unfolding of `penMultiset`. -/
theorem penMultiset_def (n : ℕ) :
    penMultiset n =
      match n with
      | 0 => 0
      | k + 1 =>
        liftConeMul (leadMultiset k)
            (minkowskiAdd (leadMultiset k) (multisetShift (-1) (leadMultiset k))) +
          (2 : ℕ) •
            liftConeMul (leadMultiset k) (minkowskiAdd (leadMultiset k) (penMultiset k)) +
          liftConeMul (penMultiset k) (minkowskiAdd (leadMultiset k) (leadMultiset k)) := by
  cases n <;> rfl

@[simp, grind =] theorem penMultiset_zero : penMultiset 0 = 0 := rfl

/-- Step equation for `penMultiset`. -/
theorem penMultiset_succ (n : ℕ) :
    penMultiset (n + 1) =
      liftConeMul (leadMultiset n)
          (minkowskiAdd (leadMultiset n) (multisetShift (-1) (leadMultiset n))) +
        (2 : ℕ) •
          liftConeMul (leadMultiset n) (minkowskiAdd (leadMultiset n) (penMultiset n)) +
        liftConeMul (penMultiset n) (minkowskiAdd (leadMultiset n) (leadMultiset n)) :=
  rfl

end MultisetSequences

/-! ### 3. Leading-coefficient structure and positivity (`\label{t 0 main}`, Corollary 1) -/

section LeadingCoefficients

private theorem two_pow_succ_ge_two (n : ℕ) : (2 : ℤ) ≤ 2 ^ (n + 1) := by
  have : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  rw [pow_succ]; omega

/-- Symmetry identity `te n (-1) 0 = te n 1 0` ($\tilde{e}(n, -1, 0) = \tilde{e}(n, 1, 0)$) for
all `n : ℕ`. -/
theorem te_neg_one_zero_eq (n : ℕ) : te n (-1) 0 = te n 1 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [te_succ_neg_one_zero, te_succ_one_zero, ih, sub_self, mul_zero, add_zero]

/-- Shift identity `te n 1 0 = shift ℤ (-1) (te n 0 0)`
($\tilde{e}(n, 1, 0) = S_{-1}(\tilde{e}(n, 0, 0))$) for all `n : ℕ`. -/
theorem te_one_zero_eq_shift (n : ℕ) : te n 1 0 = shift ℤ (-1) (te n 0 0) := by
  induction n with
  | zero =>
    rw [te_zero_one_zero, te_zero_zero_zero, shift_ti]
    norm_num
  | succ n ih =>
    have h0 : te (n + 1) 0 0 = W₀ ℤ (te n 0 0) (te n 0 0) (te n 0 0) := by
      rw [te_succ_zero_zero, W₀_def, ← ih]
    have h1 : te (n + 1) 1 0 = W₁ ℤ (te n 0 0) (te n 0 0) (te n 0 0) := by
      rw [te_succ_one_zero, W₁_def, ← ih]
    rw [h0, h1, W₁_eq_shift_neg_one_W₀]

/-- Parity-cone membership `ParityCone (2 ^ (n + 1)) (leadMultiset n)` for all `n : ℕ`. -/
theorem leadMultiset_mem_parityCone (n : ℕ) :
    ParityCone (2 ^ (n + 1)) (leadMultiset n) := by
  induction n with
  | zero =>
    rw [leadMultiset_zero, zero_add, pow_one]
    exact singleton_mem_parityCone le_rfl
  | succ n ih =>
    rw [leadMultiset_succ]
    have hadd :
        ParityCone (2 ^ (n + 1 + 1)) (minkowskiAdd (leadMultiset n) (leadMultiset n)) := by
      rw [show (2 : ℤ) ^ (n + 1 + 1) = 2 ^ (n + 1) + 2 ^ (n + 1) by ring]
      exact ih.minkowskiAdd ih
    exact hadd.liftConeMul (leadMultiset n)

/-- Multiset representation `te n 0 0 = tiMultiset (leadMultiset n)`
($\tilde{e}(n, 0, 0) = \tilde{h}(M_{n,0})$) for all `n : ℕ`. -/
theorem te_zero_zero_eq_tiMultiset (n : ℕ) : te n 0 0 = tiMultiset (leadMultiset n) := by
  induction n with
  | zero => simp [leadMultiset_zero]
  | succ n ih =>
    have h0 : te (n + 1) 0 0 = W₀ ℤ (te n 0 0) (te n 0 0) (te n 0 0) := by
      rw [te_succ_zero_zero, W₀_def, ← te_one_zero_eq_shift]
    rw [h0, ih, W₀_tiMultiset_eq_proj_smul,
      proj_tiMultiset_smul_tiMultiset (by positivity) (leadMultiset_mem_parityCone n),
      leadMultiset_succ]

/-- Action recurrence expressing `te (n + 1) 0 0` as
`proj ℤ (te n 0 0) • tiMultiset (minkowskiAdd (leadMultiset n) (leadMultiset n))`. -/
theorem te_succ_zero_zero_eq (n : ℕ) :
    te (n + 1) 0 0 =
      proj ℤ (te n 0 0) • tiMultiset (minkowskiAdd (leadMultiset n) (leadMultiset n)) := by
  have h0 : te (n + 1) 0 0 = W₀ ℤ (te n 0 0) (te n 0 0) (te n 0 0) := by
    rw [te_succ_zero_zero, W₀_def, ← te_one_zero_eq_shift]
  rw [h0, te_zero_zero_eq_tiMultiset n, W₀_tiMultiset_eq_proj_smul]

/-- Chebyshev positivity of the projected leading coefficients: for `i ∈ {-1, 0, 1}`,
`proj ℤ (te n i 0)` lies in `IsCHPos`. -/
theorem proj_te_zero_mem_chPos (n : ℕ) {i : ℤ} (hi : i ∈ ({-1, 0, 1} : Set ℤ)) :
    IsCHPos (proj ℤ (te n i 0)) := by
  rcases hi with rfl | rfl | rfl
  · rw [te_neg_one_zero_eq, te_one_zero_eq_shift, te_zero_zero_eq_tiMultiset, shift_tiMultiset]
    exact proj_tiMultiset_mem_chPos (c := 2 ^ (n + 1) + (-1))
      (by have := two_pow_succ_ge_two n; omega)
      ((leadMultiset_mem_parityCone n).multisetShift (-1))
  · rw [te_zero_zero_eq_tiMultiset]
    exact proj_tiMultiset_mem_chPos (by positivity) (leadMultiset_mem_parityCone n)
  · rw [te_one_zero_eq_shift, te_zero_zero_eq_tiMultiset, shift_tiMultiset]
    exact proj_tiMultiset_mem_chPos (c := 2 ^ (n + 1) + (-1))
      (by have := two_pow_succ_ge_two n; omega)
      ((leadMultiset_mem_parityCone n).multisetShift (-1))

end LeadingCoefficients

/-! ### 4. Penultimate-coefficient structure (`\label{t lc1 s}`, `\label{t 1 main}`, Corollary 2) -/

section PenultimateCoefficients

private theorem ti_one_mul_shift_neg_one (g : ChebyshevShift ℤ) :
    ti ℤ 1 * shift ℤ (-1) g = shift ℤ (-2) g + g := by
  rw [← chebyshevS_smul_eq_ti_mul, Polynomial.Chebyshev.S_one, X_smul, shift_shift, shift_shift]
  norm_num

/-- Shift identity `te n 1 1 = shift ℤ (-1) (te n 0 1)`
($\tilde{e}(n, 1, 1) = S_{-1}(\tilde{e}(n, 0, 1))$) for all `n : ℕ`. -/
theorem te_one_one_eq_shift (n : ℕ) : te n 1 1 = shift ℤ (-1) (te n 0 1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [te_succ_one_one, te_succ_zero_one, map_add, map_add, W₁_eq_shift_neg_one_W₀,
      W₁_eq_shift_neg_one_W₀, W₁_eq_shift_neg_one_W₀]

/-- Penultimate shift identity
`te n (-1) 1 = shift ℤ (-1) (te n 0 1) + shift ℤ (-2) (te n 0 0)`
($\tilde{e}(n, -1, 1) = S_{-1}(\tilde{e}(n, 0, 1)) + S_{-2}(\tilde{e}(n, 0, 0))$)
for all `n : ℕ`. -/
theorem te_neg_one_one_eq (n : ℕ) :
    te n (-1) 1 = shift ℤ (-1) (te n 0 1) + shift ℤ (-2) (te n 0 0) := by
  induction n with
  | zero =>
    rw [te_zero_neg_one_one, te_zero_zero_one, te_zero_zero_zero, map_zero, zero_add, shift_ti]
    norm_num
  | succ n ih =>
    let g := te n 0 0
    let p := te n 0 1
    let g₁ := shift ℤ (-1) g
    let g₂ := shift ℤ (-2) g
    have hpen1 : te n 1 1 = shift ℤ (-1) p := te_one_one_eq_shift n
    have hsub : te n (-1) 1 - te n 1 1 = g₂ := by rw [ih, hpen1]; abel
    have ih' : te n (-1) 1 = shift ℤ (-1) p + g₂ := ih
    have hW1p : W₁ ℤ p g g =
        shift ℤ (-1) p * g * g + p * g * g₁ - shift ℤ (-1) p * ti ℤ 1 * g * g₁ := W₁_def p g g
    have hW1g1 : W₁ ℤ g₁ g g = g₂ * g * g + g₁ * g * g₁ - g₂ * ti ℤ 1 * g * g₁ := by
      rw [W₁_def, show shift ℤ (-1) g₁ = g₂ by simp [g₁, g₂]]
    have hmid : (2 : ℤ) • (g₁ * g * g₁) - g₁ * ti ℤ 1 * g₁ * g₁ + g₁ * g₂ * g₁ = g₁ * g * g₁ := by
      have hti : g₁ * ti ℤ 1 * g₁ * g₁ = g₁ * g₂ * g₁ + g₁ * g * g₁ := by
        rw [mul_assoc g₁ (ti ℤ 1) g₁, ti_one_mul_shift_neg_one g, mul_add, add_mul]
      rw [two_zsmul, hti]; abel
    have hsucc0 : te (n + 1) 0 0 = W₀ ℤ g g g := by
      rw [te_succ_zero_zero, W₀_def, ← te_one_zero_eq_shift]
    have hW1g1_eq : W₁ ℤ g₁ g g = shift ℤ (-2) (te (n + 1) 0 0) := by
      rw [W₁_eq_shift_neg_one_W₀, W₀_shift_left, hsucc0, shift_shift]; norm_num
    have hstep1 : te (n + 1) 1 1 = W₁ ℤ g g (p + g₁) + W₁ ℤ g p g +
        (shift ℤ (-1) p * g * g + p * g * g₁ - shift ℤ (-1) p * ti ℤ 1 * g * g₁) := by
      rw [te_succ_one_one, ← hW1p]
    rw [te_succ_neg_one_one, ← te_one_one_eq_shift (n + 1), ← hW1g1_eq]
    change W₁ ℤ g g (p + g₁) + W₁ ℤ g p g + te n (-1) 1 * g * g + p * g * g₁ -
        te n (-1) 1 * (Polynomial.Chebyshev.S ℤ 1 • (g * g₁)) +
        (2 : ℤ) • (g₁ * g * g₁) - g₁ * ti ℤ 1 * g₁ * g₁ +
        g₁ * (te n (-1) 1 - te n 1 1) * g₁ = te (n + 1) 1 1 + W₁ ℤ g₁ g g
    rw [hsub, ih', add_mul (shift ℤ (-1) p) g₂ g, add_mul (shift ℤ (-1) p * g) (g₂ * g) g,
      chebyshevS_smul_eq_ti_mul, add_mul (shift ℤ (-1) p) g₂ (ti ℤ 1 * (g * g₁)), hstep1, hW1g1]
    simp only [mul_assoc] at *
    have hrearr :
        W₁ ℤ g g (p + g₁) + W₁ ℤ g p g + (shift ℤ (-1) p * (g * g) + g₂ * (g * g)) +
            p * (g * g₁) -
            (shift ℤ (-1) p * (ti ℤ 1 * (g * g₁)) + g₂ * (ti ℤ 1 * (g * g₁))) +
            (2 : ℤ) • (g₁ * (g * g₁)) - g₁ * (ti ℤ 1 * (g₁ * g₁)) + g₁ * (g₂ * g₁) =
          (W₁ ℤ g g (p + g₁) + W₁ ℤ g p g +
              (shift ℤ (-1) p * (g * g) + p * (g * g₁) - shift ℤ (-1) p * (ti ℤ 1 * (g * g₁)))) +
            (g₂ * (g * g) +
              ((2 : ℤ) • (g₁ * (g * g₁)) - g₁ * (ti ℤ 1 * (g₁ * g₁)) + g₁ * (g₂ * g₁)) -
              g₂ * (ti ℤ 1 * (g * g₁))) := by abel
    rw [hrearr, hmid]

/-- Parity-cone membership `ParityCone (2 ^ (n + 1) - 1) (penMultiset n)` for all `n : ℕ`. -/
theorem penMultiset_mem_parityCone (n : ℕ) :
    ParityCone (2 ^ (n + 1) - 1) (penMultiset n) := by
  induction n with
  | zero =>
    rw [penMultiset_zero]
    exact parityCone_zero _
  | succ n ih =>
    have hlead := leadMultiset_mem_parityCone n
    have h1 :
        ParityCone (2 ^ (n + 1 + 1) - 1)
          (liftConeMul (leadMultiset n)
            (minkowskiAdd (leadMultiset n) (multisetShift (-1) (leadMultiset n)))) := by
      rw [show (2 : ℤ) ^ (n + 1 + 1) - 1 = 2 ^ (n + 1) + (2 ^ (n + 1) + (-1)) by ring]
      exact (hlead.minkowskiAdd (hlead.multisetShift (-1))).liftConeMul (leadMultiset n)
    have h2 :
        ParityCone (2 ^ (n + 1 + 1) - 1)
          (liftConeMul (leadMultiset n) (minkowskiAdd (leadMultiset n) (penMultiset n))) := by
      rw [show (2 : ℤ) ^ (n + 1 + 1) - 1 = 2 ^ (n + 1) + (2 ^ (n + 1) - 1) by ring]
      exact (hlead.minkowskiAdd ih).liftConeMul (leadMultiset n)
    have h3 :
        ParityCone (2 ^ (n + 1 + 1) - 1)
          (liftConeMul (penMultiset n) (minkowskiAdd (leadMultiset n) (leadMultiset n))) := by
      refine ParityCone.liftConeMul ?_ (penMultiset n)
      apply parityCone_succ_subset
      rw [show (2 : ℤ) ^ (n + 1 + 1) - 1 + 1 = 2 ^ (n + 1) + 2 ^ (n + 1) by ring]
      exact hlead.minkowskiAdd hlead
    rw [penMultiset_succ]
    refine (h1.add ?_).add h3
    rw [two_nsmul]
    exact h2.add h2

/-- Multiset representation `te n 0 1 = tiMultiset (penMultiset n)`
($\tilde{e}(n, 0, 1) = \tilde{h}(M_{n,1})$) for all `n : ℕ`. -/
theorem te_zero_one_eq_tiMultiset (n : ℕ) : te n 0 1 = tiMultiset (penMultiset n) := by
  induction n with
  | zero => simp [penMultiset_zero]
  | succ n ih =>
    have hc0 : (0 : ℤ) ≤ 2 ^ (n + 1) := by positivity
    have hc1 : (0 : ℤ) ≤ 2 ^ (n + 1) - 1 := by
      have := two_pow_succ_ge_two n
      omega
    have hlead := leadMultiset_mem_parityCone n
    have hpen := penMultiset_mem_parityCone n
    rw [te_succ_zero_one, te_zero_zero_eq_tiMultiset, ih, W₀_add_right,
      W₀_comm_left_right (tiMultiset (penMultiset n)), shift_tiMultiset,
      W₀_tiMultiset_eq_proj_smul, W₀_tiMultiset_eq_proj_smul, W₀_tiMultiset_eq_proj_smul,
      proj_tiMultiset_smul_tiMultiset hc0 hlead, proj_tiMultiset_smul_tiMultiset hc0 hlead,
      proj_tiMultiset_smul_tiMultiset hc1 hpen, penMultiset_succ, tiMultiset_add, tiMultiset_add,
      two_nsmul, tiMultiset_add]
    abel

/-- Action recurrence expressing `te (n + 1) 0 1` in terms of `proj ℤ` actions on
Minkowski-summed `tiMultiset` generators built from `leadMultiset n` and `penMultiset n`. -/
theorem te_succ_zero_one_eq (n : ℕ) :
    te (n + 1) 0 1 =
      proj ℤ (tiMultiset (leadMultiset n)) •
          tiMultiset
            (minkowskiAdd (leadMultiset n) (multisetShift (-1) (leadMultiset n))) +
        (2 : ℤ) •
          (proj ℤ (tiMultiset (leadMultiset n)) •
            tiMultiset (minkowskiAdd (leadMultiset n) (penMultiset n))) +
        proj ℤ (tiMultiset (penMultiset n)) •
          tiMultiset (minkowskiAdd (leadMultiset n) (leadMultiset n)) := by
  rw [te_succ_zero_one, te_zero_zero_eq_tiMultiset, te_zero_one_eq_tiMultiset, W₀_add_right,
    W₀_comm_left_right (tiMultiset (penMultiset n)), shift_tiMultiset, W₀_tiMultiset_eq_proj_smul,
    W₀_tiMultiset_eq_proj_smul, W₀_tiMultiset_eq_proj_smul, two_zsmul]
  abel

/-- Shifted parity-cone membership
`ParityCone (2 ^ (n + 1) - 2) (multisetShift (-1) (penMultiset n))` for all `n : ℕ`. -/
theorem penMultiset_shift_neg_one_mem_parityCone (n : ℕ) :
    ParityCone (2 ^ (n + 1) - 2) (multisetShift (-1) (penMultiset n)) := by
  have h := (penMultiset_mem_parityCone n).multisetShift (-1)
  rwa [show (2 : ℤ) ^ (n + 1) - 1 + (-1) = 2 ^ (n + 1) - 2 by ring] at h

/-- Shifted parity-cone membership
`ParityCone (2 ^ (n + 1) - 2) (multisetShift (-2) (leadMultiset n))` for all `n : ℕ`. -/
theorem leadMultiset_shift_neg_two_mem_parityCone (n : ℕ) :
    ParityCone (2 ^ (n + 1) - 2) (multisetShift (-2) (leadMultiset n)) := by
  have h := (leadMultiset_mem_parityCone n).multisetShift (-2)
  rwa [show (2 : ℤ) ^ (n + 1) + (-2) = 2 ^ (n + 1) - 2 by ring] at h

/-- Chebyshev positivity of the projected penultimate leading coefficients: for `i ∈ {-1, 0, 1}`,
`proj ℤ (te n i 1)` lies in `IsCHPos`. -/
theorem proj_te_one_mem_chPos (n : ℕ) {i : ℤ} (hi : i ∈ ({-1, 0, 1} : Set ℤ)) :
    IsCHPos (proj ℤ (te n i 1)) := by
  have hge1 : (0 : ℤ) ≤ 2 ^ (n + 1) - 1 := by have := two_pow_succ_ge_two n; omega
  have hge2 : (0 : ℤ) ≤ 2 ^ (n + 1) - 2 := by have := two_pow_succ_ge_two n; omega
  rcases hi with rfl | rfl | rfl
  · rw [te_neg_one_one_eq, te_zero_one_eq_tiMultiset, te_zero_zero_eq_tiMultiset, map_add,
      shift_tiMultiset, shift_tiMultiset]
    exact (proj_tiMultiset_mem_chPos hge2 (penMultiset_shift_neg_one_mem_parityCone n)).add
      (proj_tiMultiset_mem_chPos hge2 (leadMultiset_shift_neg_two_mem_parityCone n))
  · rw [te_zero_one_eq_tiMultiset]
    exact proj_tiMultiset_mem_chPos hge1 (penMultiset_mem_parityCone n)
  · rw [te_one_one_eq_shift, te_zero_one_eq_tiMultiset, shift_tiMultiset]
    exact proj_tiMultiset_mem_chPos hge2 (penMultiset_shift_neg_one_mem_parityCone n)

end PenultimateCoefficients

end ChebyshevShift

end

end Papers.arxiv_2603_10728
