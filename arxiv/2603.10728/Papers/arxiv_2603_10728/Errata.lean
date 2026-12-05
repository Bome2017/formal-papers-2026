module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mario DeFranco, "On the leading and penultimate leading coefficients for NRS(2) applied to a cubic
polynomial", arXiv:2603.10728 (2026-03-11), https://arxiv.org/abs/2603.10728. Original paper
copyright (c) 2026 Mario DeFranco, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/
public import Papers.arxiv_2603_10728.Positivity

/-!
# Source Statement Discrepancies and Concrete Benchmarks for `arXiv:2603.10728`

This module records executable counterexamples refuting literal readings of three source statement
discrepancies in Mario DeFranco, *On the leading and penultimate leading coefficients for NRS(2)
applied to a cubic polynomial* (`arXiv:2603.10728`), together with concrete intended-domain
non-vacuity benchmarks at `n = 0` and `n = 1`, inside
`Papers.«arxiv-2603.10728».ChebyshevShift`.

## Main declarations

- **Discrepancy 1 (`W₁Literal` vs. `\label{t W}`)**:
  - `Papers.«arxiv-2603.10728».ChebyshevShift.erratum_W₁Literal_counterexample_one`: refutes the
    shift identity for `W₁Literal` at `(ti ℤ 1, ti ℤ 0, ti ℤ 1)`.
  - `Papers.«arxiv-2603.10728».ChebyshevShift.erratum_W₁Literal_counterexample_two`: refutes the
    shift identity for `W₁Literal` at `(ti ℤ 2, ti ℤ 2, ti ℤ 2)`.
- **Discrepancy 2 (`LiteralPaperRc` vs. `\eqref{Rc}`, `\label{l left Rc}`, `\label{t 0 main}`,
  `\label{t 1 main}`)**:
  - `Papers.«arxiv-2603.10728».ChebyshevShift.erratum_literalRc_interval_counterexample`: shows
    `[-1, 1]` does not satisfy `LiteralPaperRc 0`.
  - `Papers.«arxiv-2603.10728».ChebyshevShift.erratum_literalRc_left_mul_counterexample`: shows
    `ti ℤ 1 * tiMultiset {0}` is not `tiMultiset M` for any `M` in `LiteralPaperRc 0`.
  - `Papers.«arxiv-2603.10728».ChebyshevShift.leadMultiset_one_eq` and
    `Papers.«arxiv-2603.10728».ChebyshevShift.te_one_zero_zero_eq`: explicit `n = 1` evaluations
    `leadMultiset 1 = {2, 4, 6}` and `te 1 0 0 = ti ℤ 2 + ti ℤ 4 + ti ℤ 6`.
  - `Papers.«arxiv-2603.10728».ChebyshevShift.erratum_literalRc_leadMultiset_one_counterexample`:
    shows `te 1 0 0` is not `tiMultiset M` for any `M` in `LiteralPaperRc (2 ^ (1 + 1))`.
  - `Papers.«arxiv-2603.10728».ChebyshevShift.penMultiset_one_eq` and
    `Papers.«arxiv-2603.10728».ChebyshevShift.te_one_zero_one_eq`: explicit `n = 1` evaluations
    `penMultiset 1 = {1, 3, 5}` and `te 1 0 1 = ti ℤ 1 + ti ℤ 3 + ti ℤ 5`.
  - `Papers.«arxiv-2603.10728».ChebyshevShift.erratum_literalRc_penMultiset_one_counterexample`:
    shows `te 1 0 1` is not `tiMultiset M` for any `M` in `LiteralPaperRc (2 ^ (1 + 1) - 1)`.
- **Discrepancy 3 (`\label{d lc0 rec}` fixed-point equation and omitted base case)**:
  - `Papers.«arxiv-2603.10728».ChebyshevShift.erratum_literalLeadStepEq_zero_spurious`: shows `0` is
    always a spurious solution to `LiteralLeadStepEq`.
  - `Papers.«arxiv-2603.10728».ChebyshevShift.erratum_literalLeadStepEq_te_one_counterexample`:
    shows `(te 1 0 0, te 1 1 0)` does not satisfy `LiteralLeadStepEq`.
  - `Papers.«arxiv-2603.10728».ChebyshevShift.erratum_te_zero_neg_one_zero_ne_zero`: verifies
    `te 0 (-1) 0 ≠ 0`.
- **Intended-domain concrete non-vacuity checks (`n = 0, 1`)**:
  - `Papers.«arxiv-2603.10728».ChebyshevShift.proj_te_zero_zero_zero_eq`,
    `Papers.«arxiv-2603.10728».ChebyshevShift.proj_te_zero_neg_one_one_eq`, and
    `Papers.«arxiv-2603.10728».ChebyshevShift` nonnegativity/non-vanishing checks at `n = 0, 1`
    (`coeff_homogBivar_te_zero_zero_zero_nonneg_and_ne_zero`,
    `coeff_homogBivar_te_zero_neg_one_one_nonneg_and_ne_zero`,
    `coeff_homogBivar_te_one_zero_zero_nonneg_and_ne_zero`,
    `coeff_homogBivar_te_one_zero_one_nonneg_and_ne_zero`, plus `proj_te_one_zero_zero_eq` and
    `proj_te_one_zero_one_eq`).

## Source correspondence

- `NRS_2_d3_pen.tex`:
  - Section 2, `W_1` definition (line 149) vs. Theorem `\label{t W}` (line 156):
    `erratum_W₁Literal_counterexample_one`, `erratum_W₁Literal_counterexample_two`.
  - Section 3, Definition `\label{d Rc}` (line 305 vs. `\eqref{Rc}` lines 308–311) and Lemma
    `\label{l left Rc}` (lines 354–358): `erratum_literalRc_interval_counterexample`,
    `erratum_literalRc_left_mul_counterexample`.
  - Section 4, Definition `\label{d lc0 rec}` (lines 431–445), Theorem `\label{t 0 main}` (lines
    451–467), and Theorem `\label{t 1 main}` (lines 584–595): `leadMultiset_one_eq`,
    `te_one_zero_zero_eq`, `erratum_literalRc_leadMultiset_one_counterexample`,
    `penMultiset_one_eq`, `te_one_zero_one_eq`, `erratum_literalRc_penMultiset_one_counterexample`,
    `erratum_literalLeadStepEq_zero_spurious`, `erratum_literalLeadStepEq_te_one_counterexample`,
    `erratum_te_zero_neg_one_zero_ne_zero`.

## Formalization notes

- **Discrepancy 1 (line 149 vs. Theorem 1 on line 156)**: Line 149 defines
  $W_1(g_1, g_2, g_3)$ without the middle factor $\tilde{h}_1$ in the third term (`W₁Literal`).
  With that literal formula, Theorem 1 fails at $(\tilde{h}_1, \tilde{h}_0, \tilde{h}_1)$ and
  $(\tilde{h}_2, \tilde{h}_2, \tilde{h}_2)$. Including $\tilde{h}_1$ (as used on line 174)
  restores Theorem 1.
- **Discrepancy 2 (line 305 vs. Eq. (10), Lemma 6, Theorem 2, Theorem 4)**: Line 305 prints the
  step-1 inequality $\mathrm{mult}(c - i - 1, M) \le \mathrm{mult}(c - i, M)$ (`LiteralPaperRc`)
  instead of the step-2 parity condition $\mathrm{mult}(c - i - 2, M) \le \mathrm{mult}(c - i, M)$
  (`ParityCone`). Under `LiteralPaperRc`, `[-1, 1]` fails membership at `c = 0`, left
  multiplication by $\tilde{h}_1$ on $\tilde{h}(\{0\})$ exits the cone, and the `n = 1` multisets
  $M_{1,0} = \{2, 4, 6\}$ and $M_{1,1} = \{1, 3, 5\}$ do not witness membership in
  `LiteralPaperRc 4` and `LiteralPaperRc 3`.
- **Discrepancy 3 (Definition 7, lines 431–445)**: Lines 437–443 print $n + 1$ in place of $n$ on
  the right-hand sides (`LiteralLeadStepEq`), admitting the spurious solution `0` and failing for
  `(te 1 0 0, te 1 1 0)`. In addition, lines 431–434 omit the nonzero base value
  $\tilde{e}(0, -1, 0) = \tilde{h}_1$ used on line 474.
- **Additional formalization notes**: For minor display/citation slips in the proofs of Section 2
  (lines 174, 176), Section 3 (lines 332, 337, 343, 363, 367), and Section 4 (lines 417, 476,
  545–549, 555, 568, 608–609, 628, 640), see `Papers/arxiv_2603_10728/ShiftIdentities.lean`,
  `Papers/arxiv_2603_10728/ParityCone.lean`, `Papers/arxiv_2603_10728/MultisetCone.lean`, and
  `Papers/arxiv_2603_10728/LeadingCoefficients.lean`.
-/

namespace Papers.arxiv_2603_10728

open Polynomial
open scoped Polynomial

public section

namespace ChebyshevShift

/-! ### 1. Discrepancy 1: `W₁Literal` vs. `shift (-1) ∘ W₀` -/

section DiscrepancyOne

/-- Counterexample refuting `W₁Literal = shift (-1) ∘ W₀` at `(ti ℤ 1, ti ℤ 0, ti ℤ 1)`. -/
theorem erratum_W₁Literal_counterexample_one :
    W₁Literal ℤ (ti ℤ 1) (ti ℤ 0) (ti ℤ 1) ≠
      shift ℤ (-1) (W₀ ℤ (ti ℤ 1) (ti ℤ 0) (ti ℤ 1)) := by
  intro h
  have hc := congrArg (fun g : ChebyshevShift ℤ ↦ g.toFinsupp 0) h
  have h10 : ti ℤ 1 * ti ℤ 0 = ti ℤ (-1) + ti ℤ 1 := by
    rw [← chebyshevS_smul_eq_ti_mul, Polynomial.Chebyshev.S_one, X_smul_ti]
    simp [sub_eq_add_neg]
  have hlhs : W₁Literal ℤ (ti ℤ 1) (ti ℤ 0) (ti ℤ 1) =
      ti ℤ 1 + (ti ℤ (-1) + ti ℤ 1) - ti ℤ 0 := by
    rw [W₁Literal_def, shift_ti, show (1 : ℤ) + -1 = 0 by omega, ti_zero_mul, ti_zero_mul,
      h10, add_mul, ti_neg_one_mul, ti_zero_mul, zero_add, h10]
  have hrhs : shift ℤ (-1) (W₀ ℤ (ti ℤ 1) (ti ℤ 0) (ti ℤ 1)) = ti ℤ 1 := by
    rw [W₀_ti, ti_zero_mul, shift_ti, show (1 : ℤ) + 1 + -1 = 1 by omega]
  rw [hlhs, hrhs] at hc
  simp [toFinsupp_ti] at hc

/-- Counterexample refuting `W₁Literal = shift (-1) ∘ W₀` at `(ti ℤ 2, ti ℤ 2, ti ℤ 2)`. -/
theorem erratum_W₁Literal_counterexample_two :
    W₁Literal ℤ (ti ℤ 2) (ti ℤ 2) (ti ℤ 2) ≠
      shift ℤ (-1) (W₀ ℤ (ti ℤ 2) (ti ℤ 2) (ti ℤ 2)) := by
  intro h
  have hdiff : W₁ ℤ (ti ℤ 2) (ti ℤ 2) (ti ℤ 2) = W₁Literal ℤ (ti ℤ 2) (ti ℤ 2) (ti ℤ 2) := by
    rw [h, ← W₁_eq_shift_neg_one_W₀]
  have hproj := congrArg (fun g ↦ (proj ℤ g).eval 2) hdiff
  simp only [W₁_def, W₁Literal_def, shift_ti, show (2 : ℤ) + -1 = 1 by omega, map_sub,
    map_add, proj_mul, proj_ti, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.Chebyshev.S_eval_two] at hproj
  norm_num at hproj

end DiscrepancyOne

/-! ### 2. Discrepancy 2: `LiteralPaperRc` counterexamples -/

section DiscrepancyTwo

private lemma posWitnessMultiset_singleton_two : posWitnessMultiset {2} = {2} := by
  ext n
  rw [count_posWitnessMultiset, Multiset.count_singleton, Multiset.count_singleton,
    Multiset.count_singleton]
  split_ifs <;> omega

private lemma stepTwoInterval_neg_two_two :
    stepTwoInterval (-2) 2 = {-2, 0, 2} := by
  ext x
  rw [count_stepTwoInterval]
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, Int.even_iff]
  split_ifs <;> omega

/-- Counterexample showing that `[-1, 1]` fails `LiteralPaperRc 0`. -/
theorem erratum_literalRc_interval_counterexample :
    ¬ LiteralPaperRc 0 (stepTwoInterval (-1) 1) := by
  intro h
  have h0 := ((literalPaperRc_def 0 _).mp h 0).1
  rw [count_stepTwoInterval, count_stepTwoInterval] at h0
  simp only [Int.even_iff] at h0
  split_ifs at h0 <;> omega

/-- Counterexample showing that left multiplication by `ti ℤ 1` on `tiMultiset {0}` does not land
in `tiMultiset '' LiteralPaperRc 0`. -/
theorem erratum_literalRc_left_mul_counterexample :
    ¬ ∃ M : Multiset ℤ, LiteralPaperRc 0 M ∧ ti ℤ 1 * tiMultiset {0} = tiMultiset M := by
  rintro ⟨M, hM, heq⟩
  have hmul : ti ℤ 1 * tiMultiset {0} = tiMultiset (stepTwoInterval (-1) 1) := by
    have h1 : ti ℤ 1 * tiMultiset ({0} : Multiset ℤ) =
        tiMultiset (minkowskiAdd (stepTwoInterval (-((1 : ℕ) : ℤ)) 1) {0}) :=
      ti_nat_mul_tiMultiset 1 {0}
    rw [h1, minkowskiAdd_singleton]
    simp
  rw [hmul] at heq
  have hMeq : stepTwoInterval (-1) 1 = M := tiMultiset_injective heq
  exact erratum_literalRc_interval_counterexample (hMeq ▸ hM)

/-- Concrete evaluation of `leadMultiset 1` as `{2, 4, 6}`. -/
theorem leadMultiset_one_eq : leadMultiset 1 = {2, 4, 6} := by
  rw [leadMultiset_succ, leadMultiset_zero, singleton_minkowskiAdd,
    Multiset.map_singleton, show (2 : ℤ) + 2 = 4 by norm_num, liftConeMul_def,
    posWitnessMultiset_singleton_two, Multiset.map_singleton, Multiset.sum_singleton,
    Nat.cast_ofNat, stepTwoInterval_neg_two_two, minkowskiAdd_singleton]
  simp [Multiset.insert_eq_cons]

/-- Concrete evaluation of `te 1 0 0` as `ti ℤ 2 + ti ℤ 4 + ti ℤ 6`. -/
theorem te_one_zero_zero_eq : te 1 0 0 = ti ℤ 2 + ti ℤ 4 + ti ℤ 6 := by
  rw [te_zero_zero_eq_tiMultiset, leadMultiset_one_eq, tiMultiset_def]
  simp [Multiset.insert_eq_cons, add_assoc]

/-- Counterexample showing `te 1 0 0` has no multiset witness in `LiteralPaperRc 4`. -/
theorem erratum_literalRc_leadMultiset_one_counterexample :
    ¬ ∃ M : Multiset ℤ, LiteralPaperRc (2 ^ (1 + 1)) M ∧ te 1 0 0 = tiMultiset M := by
  rintro ⟨M, hM, heq⟩
  rw [te_zero_zero_eq_tiMultiset, leadMultiset_one_eq] at heq
  have hMeq : ({2, 4, 6} : Multiset ℤ) = M := tiMultiset_injective heq
  rw [← hMeq] at hM
  have h1 := ((literalPaperRc_def (2 ^ (1 + 1)) _).mp hM 1).1
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at h1
  norm_num at h1

/-- Concrete evaluation of `penMultiset 1` as `{1, 3, 5}`. -/
theorem penMultiset_one_eq : penMultiset 1 = {1, 3, 5} := by
  rw [penMultiset_succ, penMultiset_zero, leadMultiset_zero, minkowskiAdd_zero,
    liftConeMul_zero_right, liftConeMul_zero_left, nsmul_zero, add_zero, add_zero,
    multisetShift_eq_map, Multiset.map_singleton, show (2 : ℤ) + -1 = 1 by norm_num,
    singleton_minkowskiAdd, Multiset.map_singleton, show (2 : ℤ) + 1 = 3 by norm_num,
    liftConeMul_def, posWitnessMultiset_singleton_two, Multiset.map_singleton,
    Multiset.sum_singleton, Nat.cast_ofNat, stepTwoInterval_neg_two_two,
    minkowskiAdd_singleton]
  simp [Multiset.insert_eq_cons]

/-- Concrete evaluation of `te 1 0 1` as `ti ℤ 1 + ti ℤ 3 + ti ℤ 5`. -/
theorem te_one_zero_one_eq : te 1 0 1 = ti ℤ 1 + ti ℤ 3 + ti ℤ 5 := by
  rw [te_zero_one_eq_tiMultiset, penMultiset_one_eq, tiMultiset_def]
  simp [Multiset.insert_eq_cons, add_assoc]

/-- Counterexample showing `te 1 0 1` has no multiset witness in `LiteralPaperRc 3`. -/
theorem erratum_literalRc_penMultiset_one_counterexample :
    ¬ ∃ M : Multiset ℤ, LiteralPaperRc (2 ^ (1 + 1) - 1) M ∧ te 1 0 1 = tiMultiset M := by
  rintro ⟨M, hM, heq⟩
  rw [te_zero_one_eq_tiMultiset, penMultiset_one_eq] at heq
  have hMeq : ({1, 3, 5} : Multiset ℤ) = M := tiMultiset_injective heq
  rw [← hMeq] at hM
  have h1 := ((literalPaperRc_def (2 ^ (1 + 1) - 1) _).mp hM 1).1
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at h1
  norm_num at h1

end DiscrepancyTwo

/-! ### 3. Discrepancy 3: `LiteralLeadStepEq` and base case `te 0 (-1) 0` -/

section DiscrepancyThree

/-- Spurious fixed-point solution `0` for `LiteralLeadStepEq 0 (te 1 1 0)`. -/
theorem erratum_literalLeadStepEq_zero_spurious : LiteralLeadStepEq 0 (te 1 1 0) := by
  rw [literalLeadStepEq_def, zero_mul]

/-- Concrete `n = 1` counterexample refuting `LiteralLeadStepEq (te 1 0 0) (te 1 1 0)`. -/
theorem erratum_literalLeadStepEq_te_one_counterexample :
    ¬ LiteralLeadStepEq (te 1 0 0) (te 1 1 0) := by
  intro h
  rw [literalLeadStepEq_def] at h
  have hev := congrArg (fun g : ChebyshevShift ℤ ↦ (proj ℤ g).eval 2) h
  have h0 : (proj ℤ (te 1 0 0)).eval 2 = 15 := by
    rw [te_one_zero_zero_eq, map_add, map_add, proj_ti, proj_ti, proj_ti,
      Polynomial.eval_add, Polynomial.eval_add, Polynomial.Chebyshev.S_eval_two,
      Polynomial.Chebyshev.S_eval_two, Polynomial.Chebyshev.S_eval_two]
    norm_num
  have h1 : (proj ℤ (te 1 1 0)).eval 2 = 12 := by
    rw [te_one_zero_eq_shift, te_one_zero_zero_eq]
    simp only [map_add, shift_ti, proj_ti, Polynomial.eval_add, Polynomial.Chebyshev.S_eval_two]
    norm_num
  simp only [proj_mul, map_sub, Polynomial.eval_mul, Polynomial.eval_sub, h0, h1] at hev
  norm_num at hev

/-- Non-vanishing of the base element `te 0 (-1) 0 = ti ℤ 1`. -/
theorem erratum_te_zero_neg_one_zero_ne_zero : te 0 (-1) 0 ≠ 0 := by
  intro h
  have hc := congrArg (fun g : ChebyshevShift ℤ ↦ g.toFinsupp 1) h
  rw [te_zero_neg_one_zero, toFinsupp_ti, toFinsupp_zero] at hc
  simp at hc

end DiscrepancyThree

/-! ### 4. Intended-domain concrete non-vacuity checks (`n = 0, 1`) -/

section ConcreteBenchmarks

/-- Concrete `n = 0` leading polynomial `proj ℤ (te 0 0 0) = S ℤ 2`. -/
theorem proj_te_zero_zero_zero_eq : proj ℤ (te 0 0 0) = Polynomial.Chebyshev.S ℤ 2 := by
  rw [te_zero_zero_zero, proj_ti]

/-- Concrete `n = 0` penultimate polynomial `proj ℤ (te 0 (-1) 1) = S ℤ 0`. -/
theorem proj_te_zero_neg_one_one_eq : proj ℤ (te 0 (-1) 1) = Polynomial.Chebyshev.S ℤ 0 := by
  rw [te_zero_neg_one_one, proj_ti]

/-- Concrete `n = 0` bivariate nonnegativity and non-vanishing for `te 0 0 0`. -/
theorem coeff_homogBivar_te_zero_zero_zero_nonneg_and_ne_zero :
    (∀ α, 0 ≤ (homogBivar 2 (proj ℤ (te 0 0 0))).coeff α) ∧
      homogBivar 2 (proj ℤ (te 0 0 0)) ≠ 0 := by
  have h1 := coeff_homogBivar_proj_te_zero_nonneg 0 (i := 0) (by simp)
  have h2 := homogBivar_proj_te_zero_ne_zero 0 (i := 0) (by simp)
  rw [show 2 * 3 ^ 0 = 2 by norm_num] at h1 h2
  exact ⟨h1, h2⟩

/-- Concrete `n = 0` bivariate nonnegativity and non-vanishing for `te 0 (-1) 1`. -/
theorem coeff_homogBivar_te_zero_neg_one_one_nonneg_and_ne_zero :
    (∀ α, 0 ≤ (homogBivar 1 (proj ℤ (te 0 (-1) 1))).coeff α) ∧
      homogBivar 1 (proj ℤ (te 0 (-1) 1)) ≠ 0 := by
  have h1 := coeff_homogBivar_proj_te_one_nonneg 0 (i := -1) (by simp)
  have h2 := homogBivar_proj_te_neg_one_one_ne_zero 0
  rw [show 2 * 3 ^ 0 - 1 = 1 by norm_num] at h1 h2
  exact ⟨h1, h2⟩

/-- Concrete `n = 1` leading polynomial `proj ℤ (te 1 0 0) = S ℤ 2 + S ℤ 4 + S ℤ 6`. -/
theorem proj_te_one_zero_zero_eq :
    proj ℤ (te 1 0 0) =
      Polynomial.Chebyshev.S ℤ 2 + Polynomial.Chebyshev.S ℤ 4 + Polynomial.Chebyshev.S ℤ 6 := by
  rw [te_one_zero_zero_eq, map_add, map_add, proj_ti, proj_ti, proj_ti]

/-- Concrete `n = 1` penultimate polynomial `proj ℤ (te 1 0 1) = S ℤ 1 + S ℤ 3 + S ℤ 5`. -/
theorem proj_te_one_zero_one_eq :
    proj ℤ (te 1 0 1) =
      Polynomial.Chebyshev.S ℤ 1 + Polynomial.Chebyshev.S ℤ 3 + Polynomial.Chebyshev.S ℤ 5 := by
  rw [te_one_zero_one_eq, map_add, map_add, proj_ti, proj_ti, proj_ti]

/-- Concrete `n = 1` bivariate nonnegativity and non-vanishing for `te 1 0 0`. -/
theorem coeff_homogBivar_te_one_zero_zero_nonneg_and_ne_zero :
    (∀ α, 0 ≤ (homogBivar 6 (proj ℤ (te 1 0 0))).coeff α) ∧
      homogBivar 6 (proj ℤ (te 1 0 0)) ≠ 0 := by
  have h1 := coeff_homogBivar_proj_te_zero_nonneg 1 (i := 0) (by simp)
  have h2 := homogBivar_proj_te_zero_ne_zero 1 (i := 0) (by simp)
  rw [show 2 * 3 ^ 1 = 6 by norm_num] at h1 h2
  exact ⟨h1, h2⟩

/-- Concrete `n = 1` bivariate nonnegativity and non-vanishing for `te 1 0 1`. -/
theorem coeff_homogBivar_te_one_zero_one_nonneg_and_ne_zero :
    (∀ α, 0 ≤ (homogBivar 5 (proj ℤ (te 1 0 1))).coeff α) ∧
      homogBivar 5 (proj ℤ (te 1 0 1)) ≠ 0 := by
  have h1 := coeff_homogBivar_proj_te_one_nonneg 1 (i := 0) (by simp)
  have h2 := homogBivar_proj_te_one_ne_zero_of_pos (n := 1) le_rfl (i := 0) (by simp)
  rw [show 2 * 3 ^ 1 - 1 = 5 by norm_num] at h1 h2
  exact ⟨h1, h2⟩

end ConcreteBenchmarks

end ChebyshevShift

end

end Papers.arxiv_2603_10728
