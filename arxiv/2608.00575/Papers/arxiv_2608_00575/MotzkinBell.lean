module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "The finitude of the
   fibers of the complementary Bell numbers", arXiv:2608.00575,
   https://arxiv.org/abs/2608.00575. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import PaperLib.Combinatorics.LatticePath.Motzkin
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Int.ModEq
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Bell Polynomials, Complementary Bell Numbers, and Weighted Motzkin Paths

This module formalizes the combinatorial, number-theoretic, and finite-difference foundations of
John M. Campbell's proof of the finitude of the fibers of the complementary Bell numbers
(`arXiv:2608.00575`):

1. **Bell polynomials and complementary Bell numbers**: single-variable Bell polynomials
   $B_n(x) = \sum_{k=0}^n \genfrac{\{}{\}}{0pt}{}{n}{k} x^k$ in `ℤ[X]`, Touchard and Bell-number
   evaluations, binomial recurrence, complementary Bell numbers $f(n) = B_n(-1)$, exact evaluation
   of $f(0), \dots, f(23)$, and the separation $|f(a)| \le 2180 < 17731 \le |f(a + 12)|$ for
   $0 \le a < 12$.
2. **Multiplicative partitions and Dirichlet series**: unordered factorizations into distinct
   integers $\ge 2$, the signed multiplicative partition sequence $e^\ast(n)$, the squarefree
   prime-product specialization $e^\ast(p_1 \cdots p_k) = f(k)$ via set partitions, and the
   analytic Euler-type product identity $\prod_{n=2}^\infty (1 - n^{-s}) =
   1 + \sum_{n=2}^\infty e^\ast(n) n^{-s}$ for $\mathrm{Re}(s) > 1$.
3. **Shift and forward-difference operators**: the forward-shift operator $\mathcal{S}$ and its
   connection with Mathlib's iterated forward-difference operator $\Delta_h^r$.
4. **Weighted partial Motzkin paths and An's congruence**: Campbell's step weights
   $(\beta_h, \gamma_h, \delta_h)$, path weights $\mathrm{wt}(P)$, the weighted Motzkin array
   $W_{n, k}$, three-term recurrences, the rescaled falling-factorial Stirling expansion giving
   $f(n) = W_{n, 0}$, and An's $2$-adic congruence $\Delta_{6(2t - 1)}^r W_{n, k} \equiv 0
   \pmod{2^r}$ proved under standard Lean axioms via the period-$6$ modulo-$2$ block structure of
   the tridiagonal transfer operator.

## Main declarations

- `Papers.arxiv_2608_00575.bellPoly`, `Papers.arxiv_2608_00575.complementaryBell`,
  `Papers.arxiv_2608_00575.complementaryBell_eq_neg_sum`,
  `Papers.arxiv_2608_00575.abs_complementaryBell_lt_add_twelve`,
  `Papers.arxiv_2608_00575.complementaryBell_ne_add_twelve`: Bell polynomials, complementary Bell
  numbers, recurrence, and separation modulo $12$.
- `Papers.arxiv_2608_00575.distinctFactorizations`, `Papers.arxiv_2608_00575.estar`,
  `Papers.arxiv_2608_00575.estar_prod_primes`,
  `Papers.arxiv_2608_00575.tprod_one_sub_cpow_eq_one_add_tsum_estar`: distinct multiplicative
  factorizations, prime-product identity, and Dirichlet series expansion.
- `Papers.arxiv_2608_00575.shiftOp`, `Papers.arxiv_2608_00575.fwdDiff_one_eq_shiftOp_sub`,
  `Papers.arxiv_2608_00575.fwdDiff_iterate_nat_apply`: shift and forward-difference operators.
- `Papers.arxiv_2608_00575.PartialMotzkinPath`, `Papers.arxiv_2608_00575.betaWeight`,
  `Papers.arxiv_2608_00575.gammaWeight`, `Papers.arxiv_2608_00575.deltaWeight`,
  `Papers.arxiv_2608_00575.campbellPathWeight`, `Papers.arxiv_2608_00575.motzkinArray`:
  weighted partial Motzkin paths and array $W_{n, k}$.
- `Papers.arxiv_2608_00575.two_pow_half_mul_motzkinArray`,
  `Papers.arxiv_2608_00575.complementaryBell_eq_motzkinArray_zero`: rescaled Stirling identity and
  $f(n) = W_{n, 0}$.
- `Papers.arxiv_2608_00575.two_pow_dvd_fwdDiff_six_odd_motzkinArray`,
  `Papers.arxiv_2608_00575.fwdDiff_six_odd_motzkinArray_modEq_zero`: An's congruence for iterated
  forward differences of $W_{n, k}$.

## Source correspondence

Source file: `ComplementaryV197.tex` (`arXiv:2608.00575`):

- Section 1, `\eqref{defineestar}` and `\eqref{interpretestar}` (lines 49–62):
  `distinctFactorizations`, `mem_distinctFactorizations_iff`, `estar`, `estar_prod_primes`,
  `estar_prod_primes_fin`, `summable_estar_mul_cpow`,
  `tprod_one_sub_cpow_eq_one_add_tsum_estar`.
- Section 1, `\eqref{defineBnx}` (lines 78–86) and Section 3, Lemma 4 proof (lines 658–679):
  `bellPoly`, `eval_bellPoly`, `eval_bellPoly_one`, `eval_bellPoly_succ`, `complementaryBell`,
  `complementaryBell_succ`, `complementaryBell_eq_neg_sum`, `complementaryBell_values`,
  `abs_complementaryBell_le_of_lt_twelve`, `le_abs_complementaryBell_add_twelve`,
  `abs_complementaryBell_lt_add_twelve`, `complementaryBell_ne_add_twelve`.
- Section 2, `\eqref{definecalS}` and `\eqref{Deltahgn}` (lines 143–156):
  `shiftOp`, `shiftOp_iterate_apply`, `fwdDiff_nat_apply`, `fwdDiff_one_eq_shiftOp_sub`,
  `fwdDiff_iterate_nat_apply`.
- Section 2.1, Definitions 1–3, Examples 1–3, Figure 1, `\eqref{infinitearray}`–`\eqref{connectfW}`,
  and Lemma 1 (`\label{Anlemma}`, lines 158–367): `PartialMotzkinPath`, `betaWeight`, `gammaWeight`,
  `deltaWeight`, `campbellStepWeight`, `campbellPathWeight`, `examplePathFig1`, `motzkinArray`,
  `motzkinArray_succ_zero`, `motzkinArray_succ_succ`, `motzkinArray_fin_seven`,
  `two_pow_half_mul_motzkinArray`, `complementaryBell_eq_motzkinArray_zero`,
  `two_pow_dvd_fwdDiff_six_odd_motzkinArray`, `fwdDiff_six_odd_motzkinArray_modEq_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2608_00575

/-! ### 1. Bell polynomials and complementary Bell numbers -/

/-- The $n$-th single-variable Bell polynomial
$B_n(X) = \sum_{k=0}^n \genfrac{\{}{\}}{0pt}{}{n}{k} X^k$ in `ℤ[X]`. -/
noncomputable def bellPoly (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (Nat.stirlingSecond n k : ℤ) * Polynomial.X ^ k

/-- Definitional unfolding of `bellPoly`. -/
theorem bellPoly_def (n : ℕ) :
    bellPoly n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (Nat.stirlingSecond n k : ℤ) * Polynomial.X ^ k := rfl

/-- Zeroth Bell polynomial $B_0(X) = 1$. -/
@[simp, grind =]
theorem bellPoly_zero : bellPoly 0 = 1 := by
  simp [bellPoly_def]

/-- Evaluating `bellPoly n` at `x : ℤ` agrees with `Combinatorics.touchardBellPoly n x`. -/
@[simp, grind =]
theorem eval_bellPoly (n : ℕ) (x : ℤ) :
    (bellPoly n).eval x = Combinatorics.touchardBellPoly n x := by
  rw [bellPoly_def, Combinatorics.touchardBellPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- Explicit Stirling sum formula for `(bellPoly n).eval x`. -/
theorem eval_bellPoly_eq_sum (n : ℕ) (x : ℤ) :
    (bellPoly n).eval x = ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : ℤ) * x ^ k := by
  rw [eval_bellPoly, Combinatorics.touchardBellPoly_def]

/-- Evaluating `bellPoly n` at `x = 1` recovers the $n$-th Bell number `Nat.bell n`. -/
theorem eval_bellPoly_one (n : ℕ) : (bellPoly n).eval 1 = (Nat.bell n : ℤ) := by
  rw [eval_bellPoly_eq_sum, Nat.bell_eq_sum_stirlingSecond, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one]

/-- Binomial recurrence for Stirling numbers of the second kind:
$\genfrac{\{}{\}}{0pt}{}{n+1}{k+1} = \sum_{j=0}^n \binom{n}{j} \genfrac{\{}{\}}{0pt}{}{j}{k}$. -/
theorem stirlingSecond_succ_succ_eq_sum_choose (n k : ℕ) :
    Nat.stirlingSecond (n + 1) (k + 1) =
      ∑ j ∈ Finset.range (n + 1), n.choose j * Nat.stirlingSecond j k := by
  have hq := Combinatorics.incompleteBellPoly_succ_succ n k (fun _ ↦ (1 : ℚ))
  simp only [Combinatorics.incompleteBellPoly_const_one, mul_one] at hq
  rw [← Finset.sum_range_reflect] at hq
  have hq' : (Nat.stirlingSecond (n + 1) (k + 1) : ℚ) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℚ) * (Nat.stirlingSecond j k : ℚ) := by
    rw [hq]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.add_sub_cancel, Nat.choose_symm hjn, Nat.sub_sub_self hjn]
  exact_mod_cast hq'

/-- Polynomial binomial recurrence
$B_{n+1}(X) = X \sum_{j=0}^n \binom{n}{j} B_j(X)$ in `ℤ[X]`. -/
theorem bellPoly_succ (n : ℕ) :
    bellPoly (n + 1) =
      Polynomial.X * ∑ j ∈ Finset.range (n + 1), Polynomial.C (n.choose j : ℤ) * bellPoly j := by
  rw [bellPoly_def, Finset.sum_range_succ', Nat.stirlingSecond_succ_zero, Nat.cast_zero, map_zero,
    zero_mul, add_zero]
  have hlhs :
      ∑ k ∈ Finset.range (n + 1),
          Polynomial.C (Nat.stirlingSecond (n + 1) (k + 1) : ℤ) * Polynomial.X ^ (k + 1) =
        ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          Polynomial.X * (Polynomial.C (n.choose j : ℤ) *
            (Polynomial.C (Nat.stirlingSecond j k : ℤ) * Polynomial.X ^ k)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [stirlingSecond_succ_succ_eq_sum_choose, Nat.cast_sum, map_sum, Finset.sum_mul, pow_succ']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.cast_mul, map_mul]
    ring
  rw [hlhs, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← Finset.mul_sum, bellPoly_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hjn))
  intro k _ hkj
  have hlt : j < k := by simp only [Finset.mem_range, not_lt] at hkj; omega
  simp [Nat.stirlingSecond_eq_zero_of_lt hlt]

/-- Evaluation recurrence $B_{n+1}(x) = x \sum_{j=0}^n \binom{n}{j} B_j(x)$ for all
$x \in \mathbb{Z}$. -/
theorem eval_bellPoly_succ (n : ℕ) (x : ℤ) :
    (bellPoly (n + 1)).eval x =
      x * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ) * (bellPoly j).eval x := by
  rw [bellPoly_succ, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_finsetSum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.eval_mul, Polynomial.eval_C]

/-- The $n$-th complementary Bell number $f(n) = B_n(-1)$ (Uppuluri–Carpenter number). -/
noncomputable def complementaryBell (n : ℕ) : ℤ :=
  (bellPoly n).eval (-1)

/-- Definitional unfolding of `complementaryBell`. -/
theorem complementaryBell_def (n : ℕ) : complementaryBell n = (bellPoly n).eval (-1) := rfl

/-- Initial value $f(0) = 1$. -/
@[simp, grind =]
theorem complementaryBell_zero : complementaryBell 0 = 1 := by
  simp [complementaryBell_def]

/-- Alternating Stirling sum formula $f(n) = \sum_{k=0}^n \genfrac{\{}{\}}{0pt}{}{n}{k} (-1)^k$. -/
theorem complementaryBell_eq_sum_stirlingSecond (n : ℕ) :
    complementaryBell n =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : ℤ) * (-1 : ℤ) ^ k :=
  eval_bellPoly_eq_sum n (-1)

/-- Identification of `complementaryBell n` with `Combinatorics.touchardBellPoly n (-1)`. -/
theorem complementaryBell_eq_touchardBellPoly (n : ℕ) :
    complementaryBell n = Combinatorics.touchardBellPoly n (-1 : ℤ) :=
  eval_bellPoly n (-1)

/-- Vanishing value $f(2) = 0$. -/
theorem complementaryBell_two : complementaryBell 2 = 0 := by
  rw [complementaryBell_eq_sum_stirlingSecond]
  decide

/-- Successor binomial recurrence $f(n + 1) = -\sum_{j=0}^n \binom{n}{j} f(j)$. -/
theorem complementaryBell_succ (n : ℕ) :
    complementaryBell (n + 1) =
      -∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ) * complementaryBell j := by
  rw [complementaryBell_def, eval_bellPoly_succ, neg_one_mul]
  rfl

/-- Positive-index binomial recurrence $f(n) = -\sum_{j=0}^{n-1} \binom{n-1}{j} f(j)$ for
$n \ge 1$. -/
theorem complementaryBell_eq_neg_sum {n : ℕ} (hn : 1 ≤ n) :
    complementaryBell n =
      -∑ j ∈ Finset.range n, ((n - 1).choose j : ℤ) * complementaryBell j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using complementaryBell_succ m

/-! #### Fast dynamic-programming evaluation of `complementaryBell 0 .. 23` -/

private def stirlingRowStep : ℕ → ℕ → List ℕ → List ℕ
  | _, prev, [] => [prev]
  | k, prev, x :: xs => (k * x + prev) :: stirlingRowStep (k + 1) x xs

private def stirlingRow : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => stirlingRowStep 0 0 (stirlingRow n)

private lemma stirlingRowStep_eq_map (n : ℕ) :
    ∀ (m k : ℕ), n < k + 1 + m →
      stirlingRowStep (k + 1) (Nat.stirlingSecond n k)
          ((List.range' (k + 1) m).map (Nat.stirlingSecond n)) =
        (List.range' (k + 1) (m + 1)).map (Nat.stirlingSecond (n + 1))
  | 0, k, hlt => by
    simp only [List.range', List.map, stirlingRowStep, Nat.stirlingSecond_succ_succ,
      Nat.stirlingSecond_eq_zero_of_lt (by omega : n < k + 1), mul_zero, zero_add]
  | m + 1, k, hlt => by
    simp only [List.range'_succ, List.map, stirlingRowStep, Nat.stirlingSecond_succ_succ]
    congr 1
    exact stirlingRowStep_eq_map n m (k + 1) (by omega)

private lemma stirlingRow_eq_map_range' :
    ∀ n : ℕ, stirlingRow n = (List.range' 0 (n + 1)).map (Nat.stirlingSecond n)
  | 0 => rfl
  | n + 1 => by
    rw [stirlingRow, stirlingRow_eq_map_range' n, List.range'_succ (s := 0) (n := n),
      List.map_cons, stirlingRowStep, zero_mul, add_zero, stirlingRowStep_eq_map n n 0 (by omega),
      List.range'_succ (s := 0) (n := n + 1), List.map_cons, Nat.stirlingSecond_succ_zero]

private def altIntSum : ℤ → List ℕ → ℤ
  | _, [] => 0
  | s, x :: xs => (x : ℤ) * s + altIntSum (-s) xs

private lemma altIntSum_map_range' (f : ℕ → ℕ) :
    ∀ (m k : ℕ) (s : ℤ),
      altIntSum s ((List.range' k m).map f) =
        ∑ i ∈ Finset.range m, (f (k + i) : ℤ) * (s * (-1 : ℤ) ^ i)
  | 0, _, _ => by simp [altIntSum]
  | m + 1, k, s => by
    rw [List.range'_succ, List.map_cons, altIntSum, altIntSum_map_range' f m (k + 1) (-s),
      Finset.sum_range_succ']
    simp only [add_zero, pow_zero, mul_one]
    rw [add_comm _ ((f k : ℤ) * s)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show k + 1 + i = k + (i + 1) by omega, pow_succ']
    ring

private def fastComplementaryBell (n : ℕ) : ℤ :=
  altIntSum 1 (stirlingRow n)

private lemma fastComplementaryBell_eq (n : ℕ) :
    fastComplementaryBell n = complementaryBell n := by
  rw [fastComplementaryBell, stirlingRow_eq_map_range', altIntSum_map_range',
    complementaryBell_eq_sum_stirlingSecond]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- Exact lookup table of the first $24$ complementary Bell numbers $f(0), \dots, f(23)$. -/
def complementaryBellTable : Fin 24 → ℤ :=
  ![1, -1, 0, 1, 1, -2, -9, -9, 50, 267, 413, -2180,
    -17731, -50533, 110176, 1966797, 9938669, 8638718,
    -278475061, -2540956509, -9816860358, 27172288399, 725503033401, 5592543175252]

/-- Verification that `complementaryBell i.1 = complementaryBellTable i` for all $0 \le i < 24$. -/
theorem complementaryBell_values (i : Fin 24) :
    complementaryBell i.1 = complementaryBellTable i := by
  rw [← fastComplementaryBell_eq]
  revert i
  decide

/-- Explicit verification of the initial $12$ values $f(0), \dots, f(11)$. -/
theorem complementaryBell_first_twelve :
    List.ofFn (fun i : Fin 12 ↦ complementaryBell i.1) =
      [1, -1, 0, 1, 1, -2, -9, -9, 50, 267, 413, -2180] := by
  simp_rw [← fastComplementaryBell_eq]
  decide

/-- Explicit verification of the next $12$ values $f(12), \dots, f(23)$. -/
theorem complementaryBell_next_twelve :
    List.ofFn (fun i : Fin 12 ↦ complementaryBell (i.1 + 12)) =
      [-17731, -50533, 110176, 1966797, 9938669, 8638718,
        -278475061, -2540956509, -9816860358, 27172288399, 725503033401, 5592543175252] := by
  simp_rw [← fastComplementaryBell_eq]
  decide

/-- Sharpness value $|f(11)| = 2180$. -/
theorem abs_complementaryBell_eleven : |complementaryBell 11| = 2180 := by
  rw [← fastComplementaryBell_eq]
  decide

/-- Upper bound $|f(a)| \le 2180$ for all $0 \le a < 12$. -/
theorem abs_complementaryBell_le_of_lt_twelve {a : ℕ} (ha : a < 12) :
    |complementaryBell a| ≤ 2180 := by
  have hfin : ∀ i : Fin 12, |fastComplementaryBell i.1| ≤ 2180 := by decide
  simpa [fastComplementaryBell_eq] using hfin ⟨a, ha⟩

/-- Sharpness value $|f(12)| = 17731$. -/
theorem abs_complementaryBell_twelve : |complementaryBell 12| = 17731 := by
  rw [← fastComplementaryBell_eq]
  decide

/-- Lower bound $17731 \le |f(a + 12)|$ for all $0 \le a < 12$. -/
theorem le_abs_complementaryBell_add_twelve {a : ℕ} (ha : a < 12) :
    17731 ≤ |complementaryBell (a + 12)| := by
  have hfin : ∀ i : Fin 12, 17731 ≤ |fastComplementaryBell (i.1 + 12)| := by decide
  simpa [fastComplementaryBell_eq] using hfin ⟨a, ha⟩

/-- Strict magnitude separation $|f(a)| < |f(a + 12)|$ for all $0 \le a < 12$. -/
theorem abs_complementaryBell_lt_add_twelve {a : ℕ} (ha : a < 12) :
    |complementaryBell a| < |complementaryBell (a + 12)| :=
  lt_of_le_of_lt (abs_complementaryBell_le_of_lt_twelve ha)
    (lt_of_lt_of_le (by decide : (2180 : ℤ) < 17731) (le_abs_complementaryBell_add_twelve ha))

/-- Non-constancy witness $f(a) \ne f(a + 12)$ for every residue class $0 \le a < 12$. -/
theorem complementaryBell_ne_add_twelve {a : ℕ} (ha : a < 12) :
    complementaryBell a ≠ complementaryBell (a + 12) :=
  fun heq ↦ (abs_complementaryBell_lt_add_twelve ha).ne (congrArg abs heq)

/-! ### 2. Multiplicative partition sequence `estar` and Euler–Dirichlet product -/

/-- Unordered factorizations of `n` into distinct integers $\ge 2$, represented as subsets `F` of
`n.divisors.erase 1` whose product equals `n`. -/
def distinctFactorizations (n : ℕ) : Finset (Finset ℕ) :=
  (n.divisors.erase 1).powerset.filter (fun F ↦ ∏ d ∈ F, d = n)

/-- Definitional unfolding of `distinctFactorizations`. -/
theorem distinctFactorizations_def (n : ℕ) :
    distinctFactorizations n =
      (n.divisors.erase 1).powerset.filter (fun F ↦ ∏ d ∈ F, d = n) := rfl

/-- Characterization of `distinctFactorizations n` for $n \ge 1$: a finite set `F` of natural
numbers belongs to `distinctFactorizations n` if and only if every $d \in F$ satisfies $d \ge 2$
and $\prod_{d \in F} d = n$. -/
theorem mem_distinctFactorizations_iff {n : ℕ} (hn : 1 ≤ n) (F : Finset ℕ) :
    F ∈ distinctFactorizations n ↔ (∀ d ∈ F, 2 ≤ d) ∧ ∏ d ∈ F, d = n := by
  rw [distinctFactorizations_def, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun ⟨hsub, hprod⟩ ↦ ⟨fun d hd ↦ ?_, hprod⟩, fun ⟨hge, hprod⟩ ↦ ⟨fun d hd ↦ ?_, hprod⟩⟩
  · have hmem := hsub hd
    rw [Finset.mem_erase, Nat.mem_divisors] at hmem
    have hd0 : d ≠ 0 := fun h0 ↦ by subst h0; exact hmem.2.2 (zero_dvd_iff.mp hmem.2.1)
    omega
  · rw [Finset.mem_erase, Nat.mem_divisors]
    have hd2 := hge d hd
    exact ⟨by omega, hprod ▸ Finset.dvd_prod_of_mem id hd, by omega⟩

/-- The signed distinct-factorization counting sequence
$e^\ast(n) = \sum_{F \in \mathrm{distinctFactorizations}(n)} (-1)^{|F|}$. -/
def estar (n : ℕ) : ℤ :=
  ∑ F ∈ distinctFactorizations n, (-1 : ℤ) ^ F.card

/-- Definitional unfolding of `estar`. -/
theorem estar_def (n : ℕ) :
    estar n = ∑ F ∈ distinctFactorizations n, (-1 : ℤ) ^ F.card := rfl

/-- Unit evaluation $e^\ast(1) = 1$, corresponding to the unique empty factorization. -/
@[simp, grind =]
theorem estar_one : estar 1 = 1 := by
  rw [estar_def]
  decide

private lemma prime_dvd_finset_prod {α : Type*} {s : Finset α} {f : α → ℕ} {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ x ∈ s, f x) : ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (hp.not_dvd_one hdvd)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨x, hxs, hpx⟩ := ih hps
      exact ⟨x, Finset.mem_insert_of_mem hxs, hpx⟩

private lemma prime_dvd_prod_iff_mem {P B : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hBP : B ⊆ P)
    {p : ℕ} (hp : p ∈ P) : p ∣ (∏ q ∈ B, q) ↔ p ∈ B := by
  refine ⟨fun hdvd ↦ ?_, fun hmem ↦ Finset.dvd_prod_of_mem (fun x ↦ x) hmem⟩
  obtain ⟨q, hqB, hpq⟩ := prime_dvd_finset_prod (hP p hp) hdvd
  have hqp : p = q := (((hP q (hBP hqB)).dvd_iff_eq (hP p hp).ne_one).mp hpq).symm
  exact hqp ▸ hqB

private lemma prod_eq_imp_eq_of_subset_primes {P B₁ B₂ : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hB₁ : B₁ ⊆ P) (hB₂ : B₂ ⊆ P) (heq : ∏ q ∈ B₁, q = ∏ q ∈ B₂, q) : B₁ = B₂ := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hdvd : x ∣ ∏ q ∈ B₂, q := heq ▸ Finset.dvd_prod_of_mem (fun y ↦ y) hx
    exact (prime_dvd_prod_iff_mem hP hB₂ (hB₁ hx)).mp hdvd
  · have hdvd : x ∣ ∏ q ∈ B₁, q := heq.symm ▸ Finset.dvd_prod_of_mem (fun y ↦ y) hx
    exact (prime_dvd_prod_iff_mem hP hB₁ (hB₂ hx)).mp hdvd

private lemma not_prime_mul_self_dvd_prod {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {p : ℕ}
    (hp : p ∈ P) : ¬ (p * p ∣ ∏ q ∈ P, q) := by
  intro hdvd
  rw [← Finset.mul_prod_erase P (fun x ↦ x) hp] at hdvd
  have hdvd' : p ∣ ∏ q ∈ P.erase p, q := Nat.dvd_of_mul_dvd_mul_left (hP p hp).pos hdvd
  have hmem := (prime_dvd_prod_iff_mem hP (Finset.erase_subset p P) hp).mp hdvd'
  exact Finset.notMem_erase p P hmem

private lemma prod_dvd_of_primes {S : Finset ℕ} {d : ℕ} (hpr : ∀ p ∈ S, p.Prime)
    (hdvd : ∀ p ∈ S, p ∣ d) : (∏ p ∈ S, p) ∣ d := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have ha_pr : a.Prime := hpr a (Finset.mem_insert_self a S)
    have hcop : a.Coprime (∏ p ∈ S, p) :=
      Nat.Coprime.prod_right fun p hp ↦
        ha_pr.coprime_iff_not_dvd.mpr fun hap ↦ by
          have hp_pr := hpr p (Finset.mem_insert_of_mem hp)
          have heq := ((hp_pr.dvd_iff_eq ha_pr.ne_one).mp hap).symm
          exact ha (heq ▸ hp)
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a S))
      (ih (fun p hp ↦ hpr p (Finset.mem_insert_of_mem hp))
        (fun p hp ↦ hdvd p (Finset.mem_insert_of_mem hp)))

private lemma prod_eq_of_le_of_prod_eq {α : Type*} {s : Finset α} {u v : α → ℕ}
    (hpos : ∀ x ∈ s, 0 < u x) (hle : ∀ x ∈ s, u x ≤ v x) (hprod : ∏ x ∈ s, u x = ∏ x ∈ s, v x) :
    ∀ x ∈ s, u x = v x := by
  classical
  induction s using Finset.induction_on with
  | empty => intro x hx; exact False.elim (Finset.notMem_empty x hx)
  | insert a s ha ih =>
    have hua : 0 < u a := hpos a (Finset.mem_insert_self a s)
    have hus_pos : 0 < ∏ x ∈ s, u x :=
      Finset.prod_pos fun x hx ↦ hpos x (Finset.mem_insert_of_mem hx)
    have hus_le : ∏ x ∈ s, u x ≤ ∏ x ∈ s, v x :=
      Finset.prod_le_prod fun x hx ↦ hle x (Finset.mem_insert_of_mem hx)
    have hva_le : u a ≤ v a := hle a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha] at hprod
    have ha_eq : u a = v a := by
      by_contra hne
      have hlt : u a < v a := lt_of_le_of_ne hva_le hne
      have hmul_lt : u a * ∏ x ∈ s, u x < v a * ∏ x ∈ s, v x :=
        calc
          u a * ∏ x ∈ s, u x < v a * ∏ x ∈ s, u x := Nat.mul_lt_mul_of_pos_right hlt hus_pos
          _ ≤ v a * ∏ x ∈ s, v x := Nat.mul_le_mul_left (v a) hus_le
      exact hmul_lt.ne hprod
    have hs_prod : ∏ x ∈ s, u x = ∏ x ∈ s, v x :=
      Nat.eq_of_mul_eq_mul_left hua (by rwa [← ha_eq] at hprod)
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact ha_eq
    · exact ih (fun y hy ↦ hpos y (Finset.mem_insert_of_mem hy))
        (fun y hy ↦ hle y (Finset.mem_insert_of_mem hy)) hs_prod x hxs

/-- For any finite set `P` of primes, $e^\ast(\prod_{p \in P} p) = f(|P|)$. -/
theorem estar_prod_primes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    estar (∏ p ∈ P, p) = complementaryBell P.card := by
  have hprod_pos : 1 ≤ ∏ p ∈ P, p :=
    Finset.one_le_prod fun p hp ↦ (hP p hp).one_lt.le
  let φ : Finpartition P → Finset ℕ := fun Q ↦ Q.parts.image (fun B ↦ ∏ q ∈ B, q)
  have hφ_injOn : ∀ Q : Finpartition P,
      Set.InjOn (fun B : Finset ℕ ↦ ∏ q ∈ B, q) (Q.parts : Set (Finset ℕ)) :=
    fun Q B₁ hB₁ B₂ hB₂ heq ↦ prod_eq_imp_eq_of_subset_primes hP (Q.le hB₁) (Q.le hB₂) heq
  have hbij : ∑ F ∈ distinctFactorizations (∏ p ∈ P, p), (-1 : ℤ) ^ F.card =
      ∑ Q ∈ (Finset.univ : Finset (Finpartition P)), (-1 : ℤ) ^ Q.parts.card := by
    symm
    refine Finset.sum_bij (fun Q _ ↦ φ Q) ?_ ?_ ?_ ?_
    · intro Q _
      rw [mem_distinctFactorizations_iff hprod_pos]
      refine ⟨fun d hd ↦ ?_, ?_⟩
      · obtain ⟨B, hBQ, rfl⟩ := Finset.mem_image.mp hd
        obtain ⟨q₀, hq₀⟩ := Q.nonempty_of_mem_parts hBQ
        rw [← Finset.mul_prod_erase B (fun x ↦ x) hq₀]
        have hq₀2 : 2 ≤ q₀ := (hP q₀ (Q.le hBQ hq₀)).two_le
        have hrest : 1 ≤ ∏ q ∈ B.erase q₀, q :=
          Finset.one_le_prod fun q hq ↦ (hP q (Q.le hBQ (Finset.mem_of_mem_erase hq))).one_lt.le
        exact le_trans hq₀2 (Nat.le_mul_of_pos_right q₀ hrest)
      · rw [Finset.prod_image (hφ_injOn Q)]
        change ∏ B ∈ Q.parts, ∏ q ∈ id B, q = ∏ p ∈ P, p
        rw [← Finset.prod_biUnion Q.disjoint, ← Finset.sup_eq_biUnion, Q.sup_parts]
    · intro Q₁ _ Q₂ _ heq
      ext B
      refine ⟨fun hB₁ ↦ ?_, fun hB₂ ↦ ?_⟩
      · have himg : (∏ q ∈ B, q) ∈ φ Q₂ := heq ▸ Finset.mem_image_of_mem _ hB₁
        obtain ⟨C, hC₂, hBC⟩ := Finset.mem_image.mp himg
        exact prod_eq_imp_eq_of_subset_primes hP (Q₁.le hB₁) (Q₂.le hC₂) hBC.symm ▸ hC₂
      · have himg : (∏ q ∈ B, q) ∈ φ Q₁ := heq.symm ▸ Finset.mem_image_of_mem _ hB₂
        obtain ⟨C, hC₁, hBC⟩ := Finset.mem_image.mp himg
        exact prod_eq_imp_eq_of_subset_primes hP (Q₂.le hB₂) (Q₁.le hC₁) hBC.symm ▸ hC₁
    · intro F hF
      obtain ⟨hd2, hFprod⟩ := (mem_distinctFactorizations_iff hprod_pos F).mp hF
      let B : ℕ → Finset ℕ := fun d ↦ P.filter (fun p ↦ p ∣ d)
      have hdisjF : (F : Set ℕ).PairwiseDisjoint B := by
        intro d₁ hd₁ d₂ hd₂ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp₁ hp₂
        rw [Finset.mem_filter] at hp₁ hp₂
        have hpair : d₁ * d₂ ∣ ∏ d ∈ F, d := by
          rw [← Finset.mul_prod_erase F (fun x ↦ x) hd₁,
            ← Finset.mul_prod_erase (F.erase d₁) (fun x ↦ x)
              (Finset.mem_erase.mpr ⟨hne.symm, hd₂⟩),
            ← mul_assoc]
          exact dvd_mul_right (d₁ * d₂) _
        have hpp : p * p ∣ ∏ q ∈ P, q :=
          dvd_trans (mul_dvd_mul hp₁.2 hp₂.2) (hFprod ▸ hpair)
        exact not_prime_mul_self_dvd_prod hP hp₁.1 hpp
      have hbiP : F.biUnion B = P := by
        ext p
        simp only [B, Finset.mem_biUnion, Finset.mem_filter]
        refine ⟨fun ⟨_, _, hpP, _⟩ ↦ hpP, fun hpP ↦ ?_⟩
        have hdvd : p ∣ ∏ d ∈ F, d := hFprod ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hpP
        obtain ⟨d, hdF, hpd⟩ := prime_dvd_finset_prod (hP p hpP) hdvd
        exact ⟨d, hdF, hpP, hpd⟩
      have hdvd_B : ∀ d ∈ F, (∏ p ∈ B d, p) ∣ d := fun d _ ↦
        prod_dvd_of_primes (fun p hp ↦ hP p (Finset.mem_filter.mp hp).1)
          (fun p hp ↦ (Finset.mem_filter.mp hp).2)
      have hprod_B_eq : ∀ d ∈ F, ∏ p ∈ B d, p = d := by
        refine prod_eq_of_le_of_prod_eq
          (fun d _ ↦ Finset.prod_pos fun p hp ↦ (hP p (Finset.mem_filter.mp hp).1).pos)
          (fun d hd ↦ Nat.le_of_dvd (by have := hd2 d hd; omega) (hdvd_B d hd)) ?_
        rw [← Finset.prod_biUnion hdisjF, hbiP, hFprod]
      let Q : Finpartition P :=
        { parts := F.image B
          supIndep := by
            rw [Finset.supIndep_iff_pairwiseDisjoint]
            intro C₁ hC₁ C₂ hC₂ hne
            obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₁)
            obtain ⟨d₂, hd₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₂)
            exact hdisjF hd₁ hd₂ (fun h ↦ hne (congrArg B h))
          sup_parts := by
            rw [Finset.sup_eq_biUnion]
            ext x
            simp [← hbiP]
          bot_notMem := by
            rw [Finset.bot_eq_empty, Finset.mem_image]
            rintro ⟨d, hdF, hemp⟩
            have h1 : ∏ p ∈ B d, p = 1 := by rw [hemp, Finset.prod_empty]
            have h2 := hd2 d hdF
            have h3 := hprod_B_eq d hdF
            omega }
      refine ⟨Q, Finset.mem_univ Q, ?_⟩
      dsimp only [φ, Q]
      rw [Finset.image_image]
      calc
        F.image ((fun C ↦ ∏ q ∈ C, q) ∘ B) = F.image id :=
          Finset.image_congr fun d hd ↦ hprod_B_eq d hd
        _ = F := Finset.image_id
    · intro Q _
      rw [Finset.card_image_of_injOn (hφ_injOn Q)]
  rw [estar_def, hbij, complementaryBell_eq_sum_stirlingSecond]
  have hmaps : ∀ Q ∈ (Finset.univ : Finset (Finpartition P)),
      Q.parts.card ∈ Finset.range (P.card + 1) :=
    fun Q _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le Q.card_parts_le_card)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst :
      ∑ Q ∈ Finset.univ.filter (fun Q : Finpartition P ↦ Q.parts.card = k),
          (-1 : ℤ) ^ Q.parts.card =
        ∑ _ ∈ Finset.univ.filter (fun Q : Finpartition P ↦ Q.parts.card = k), (-1 : ℤ) ^ k :=
    Finset.sum_congr rfl fun Q hQ ↦ by rw [(Finset.mem_filter.mp hQ).2]
  rw [hconst, Finset.sum_const, Finpartition.card_filter_card_parts_eq, nsmul_eq_mul]

/-- Tuple form of the squarefree prime-product specialization: for $k$ distinct primes
$p_0, \dots, p_{k-1}$, $e^\ast(p_0 \cdots p_{k-1}) = f(k)$. -/
theorem estar_prod_primes_fin {k : ℕ} {p : Fin k → ℕ} (hinj : Function.Injective p)
    (hp : ∀ i, (p i).Prime) :
    estar (∏ i : Fin k, p i) = complementaryBell k := by
  let P : Finset ℕ := Finset.univ.image p
  have hprod : ∏ q ∈ P, q = ∏ i : Fin k, p i :=
    Finset.prod_image fun i _ j _ h ↦ hinj h
  have hcard : P.card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hP : ∀ q ∈ P, q.Prime := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact hp i
  rw [← hprod, estar_prod_primes hP, hcard]

private lemma prod_natCast_cpow {α : Type*} (S : Finset α) (f : α → ℕ) (w : ℂ) :
    ∏ x ∈ S, (f x : ℂ) ^ w = ((∏ x ∈ S, f x : ℕ) : ℂ) ^ w := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Complex.one_cpow]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow, ih]

private def geTwoEquivNat : {m : ℕ // 2 ≤ m} ≃ ℕ where
  toFun m := m.1 - 2
  invFun k := ⟨k + 2, by omega⟩
  left_inv m := Subtype.ext (by have := m.2; dsimp; omega)
  right_inv _ := rfl

private def geTwoFiberEquiv {n : ℕ} (hn1 : 1 ≤ n) :
    ((fun S : Finset {m : ℕ // 2 ≤ m} ↦ ∏ m ∈ S, m.1) ⁻¹' {n}) ≃
      {F : Finset ℕ // F ∈ distinctFactorizations n} where
  toFun := fun ⟨S, hS⟩ ↦
    ⟨S.image Subtype.val, by
      rw [mem_distinctFactorizations_iff hn1]
      refine ⟨fun d hd ↦ ?_, ?_⟩
      · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hd; exact m.2
      · rw [Finset.prod_image (fun _ _ _ _ h ↦ Subtype.ext h)]
        exact hS⟩
  invFun := fun ⟨F, hF⟩ ↦
    let hmem := (mem_distinctFactorizations_iff hn1 F).mp hF
    let liftF : {d : ℕ // d ∈ F} → {m : ℕ // 2 ≤ m} := fun d ↦ ⟨d.1, hmem.1 d.1 d.2⟩
    ⟨F.attach.image liftF, by
      have hinj : Set.InjOn liftF (F.attach : Set {d : ℕ // d ∈ F}) :=
        fun x _ y _ h ↦ Subtype.ext (congrArg (Subtype.val : {m : ℕ // 2 ≤ m} → ℕ) h)
      have hprod : ∏ m ∈ F.attach.image liftF, m.1 = ∏ d ∈ F.attach, d.1 :=
        Finset.prod_image hinj
      rw [Set.mem_preimage, Set.mem_singleton_iff, hprod, Finset.prod_attach F (fun x ↦ x)]
      exact hmem.2⟩
  left_inv := fun ⟨S, _⟩ ↦ Subtype.ext <| Finset.ext fun m ↦ by
    constructor
    · intro hm
      obtain ⟨d, _, hd_eq⟩ := Finset.mem_image.mp hm
      obtain ⟨m', hm'S, hm'_eq⟩ := Finset.mem_image.mp d.2
      have hmm' : m' = m := Subtype.ext (hm'_eq.trans (congrArg Subtype.val hd_eq))
      exact hmm' ▸ hm'S
    · intro hmS
      have hmF : m.1 ∈ S.image Subtype.val := Finset.mem_image_of_mem Subtype.val hmS
      exact Finset.mem_image.mpr ⟨⟨m.1, hmF⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  right_inv := fun ⟨F, _⟩ ↦ Subtype.ext <| Finset.ext fun d ↦ by
    constructor
    · intro hd
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨d', _, hd'_eq⟩ := Finset.mem_image.mp hm
      have hdd' : d'.1 = m.1 := congrArg Subtype.val hd'_eq
      exact hdd' ▸ d'.2
    · intro hdF
      have hm : (⟨d, ((mem_distinctFactorizations_iff hn1 F).mp ‹_›).1 d hdF⟩ :
          {m : ℕ // 2 ≤ m}) ∈ F.attach.image (fun x : {x : ℕ // x ∈ F} ↦
            (⟨x.1, ((mem_distinctFactorizations_iff hn1 F).mp ‹_›).1 x.1 x.2⟩ :
              {m : ℕ // 2 ≤ m})) :=
        Finset.mem_image.mpr ⟨⟨d, hdF⟩, Finset.mem_attach _ _, rfl⟩
      exact Finset.mem_image.mpr ⟨_, hm, rfl⟩

private lemma hasSum_estar_dirichlet_aux {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ if n = 0 then (0 : ℂ) else (estar n : ℂ) * (n : ℂ) ^ (-s))
      (∏' m : {m : ℕ // 2 ≤ m}, (1 - (m.1 : ℂ) ^ (-s))) := by
  let ι : Type := {m : ℕ // 2 ≤ m}
  let g : ι → ℂ := fun m ↦ -((m.1 : ℂ) ^ (-s))
  have hnorm_g : Summable (fun m : ι ↦ ‖g m‖) := by
    have hnat : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-s.re)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    refine (hnat.comp_injective Subtype.val_injective).congr fun m ↦ ?_
    have hm0 : 0 < m.1 := by have := m.2; omega
    dsimp only [g, Function.comp_apply]
    rw [norm_neg, Complex.norm_natCast_cpow_of_pos hm0, Complex.neg_re]
  have hsum_prod : Summable (fun S : Finset ι ↦ ∏ m ∈ S, g m) :=
    summable_finsetProd_of_summable_norm hnorm_g
  have htprod : ∏' m : ι, (1 - (m.1 : ℂ) ^ (-s)) = ∑' S : Finset ι, ∏ m ∈ S, g m := by
    have hsub : (fun m : ι ↦ 1 - (m.1 : ℂ) ^ (-s)) = fun m : ι ↦ 1 + g m := by
      ext m; simp [g, sub_eq_add_neg]
    rw [hsub, tprod_one_add hsum_prod]
  let π : Finset ι → ℕ := fun S ↦ ∏ m ∈ S, m.1
  have hfib := hsum_prod.hasSum.tsum_fiberwise π
  rw [← htprod] at hfib
  refine hfib.congr_fun fun n ↦ ?_
  by_cases hn0 : n = 0
  · subst hn0
    have : IsEmpty (π ⁻¹' {0}) :=
      ⟨fun ⟨S, hS⟩ ↦ by
        have hpos : 0 < π S := Finset.prod_pos fun m _ ↦ by have := m.2; omega
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hS
        omega⟩
    simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    rw [ite_eq_right hn0]
    let e := geTwoFiberEquiv hn1
    let _ : Fintype (π ⁻¹' {n}) := Fintype.ofEquiv _ e.symm
    rw [tsum_fintype]
    have hterm : ∀ x : π ⁻¹' {n},
        (∏ m ∈ x.1, g m) = (-1 : ℂ) ^ (e x).1.card * (n : ℂ) ^ (-s) := by
      intro ⟨S, hS⟩
      have hcard : (S.image Subtype.val).card = S.card :=
        Finset.card_image_of_injective S Subtype.val_injective
      have hg_rw : ∏ m ∈ S, g m = (-1 : ℂ) ^ S.card * ∏ m ∈ S, (m.1 : ℂ) ^ (-s) := by
        have hfun : ∀ m ∈ S, g m = (-1 : ℂ) * (m.1 : ℂ) ^ (-s) := fun _ _ ↦ by simp [g]
        rw [Finset.prod_congr rfl hfun, Finset.prod_mul_distrib, Finset.prod_const]
      have hSn : ∏ m ∈ S, m.1 = n := hS
      have he : (e ⟨S, hS⟩).1 = S.image Subtype.val := rfl
      rw [hg_rw, prod_natCast_cpow, hSn, he, hcard]
    simp_rw [hterm]
    rw [e.sum_comp (fun y : {F : Finset ℕ // F ∈ distinctFactorizations n} ↦
        (-1 : ℂ) ^ y.1.card * (n : ℂ) ^ (-s)),
      Finset.sum_coe_sort (distinctFactorizations n)
        (fun F ↦ (-1 : ℂ) ^ F.card * (n : ℂ) ^ (-s)), ← Finset.sum_mul, estar_def]
    push_cast
    rfl

/-- Absolute/unconditional summability of the Dirichlet series $\sum_{n \ge 2} e^\ast(n) n^{-s}$
for $\mathrm{Re}(s) > 1$. -/
theorem summable_estar_mul_cpow {s : ℂ} (hs : 1 < s.re) :
    Summable (fun m : {m : ℕ // 2 ≤ m} ↦ (estar m.1 : ℂ) * (m.1 : ℂ) ^ (-s)) := by
  have hsum := (hasSum_estar_dirichlet_aux hs).summable
  have hshift : Summable (fun k : ℕ ↦ (estar (k + 2) : ℂ) * ((k + 2 : ℕ) : ℂ) ^ (-s)) := by
    have h2 := (summable_nat_add_iff 2).mpr hsum
    exact h2.congr fun k ↦ by simp
  exact (geTwoEquivNat.summable_iff.mpr hshift).congr fun m ↦ by
    have hm := m.2
    have heq : m.1 - 2 + 2 = m.1 := by omega
    dsimp [geTwoEquivNat]
    rw [heq]

/-- Analytic Euler-type product and Dirichlet series identity
$\prod_{m \ge 2} (1 - m^{-s}) = 1 + \sum_{m \ge 2} e^\ast(m) m^{-s}$ for $\mathrm{Re}(s) > 1$. -/
theorem tprod_one_sub_cpow_eq_one_add_tsum_estar {s : ℂ} (hs : 1 < s.re) :
    ∏' m : {m : ℕ // 2 ≤ m}, (1 - (m.1 : ℂ) ^ (-s)) =
      1 + ∑' m : {m : ℕ // 2 ≤ m}, (estar m.1 : ℂ) * (m.1 : ℂ) ^ (-s) := by
  have hhas := hasSum_estar_dirichlet_aux hs
  have hsum0 := hhas.summable
  have hsum1 : Summable (fun k : ℕ ↦
      if k + 1 = 0 then (0 : ℂ) else (estar (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ) ^ (-s)) :=
    (summable_nat_add_iff 1).mpr hsum0
  rw [← hhas.tsum_eq, hsum0.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
  simp only [ ↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false, estar_one,
    Int.cast_one, Nat.cast_one, Complex.one_cpow, mul_one]
  congr 1
  rw [← geTwoEquivNat.tsum_eq (fun k : ℕ ↦ (estar (k + 2) : ℂ) * ((k + 2 : ℕ) : ℂ) ^ (-s))]
  refine tsum_congr fun m ↦ ?_
  have hm := m.2
  have heq : m.1 - 2 + 2 = m.1 := by omega
  dsimp [geTwoEquivNat]
  rw [heq]

/-! ### 3. Forward-shift and forward-difference operators -/

/-- The forward-shift operator $(\mathcal{S} g)(n) = g(n + 1)$ on sequences indexed by `ℕ`. -/
def shiftOp {α : Type*} (g : ℕ → α) : ℕ → α :=
  fun n ↦ g (n + 1)

/-- Definitional unfolding of `shiftOp`. -/
theorem shiftOp_def {α : Type*} (g : ℕ → α) : shiftOp g = fun n ↦ g (n + 1) := rfl

/-- Pointwise evaluation of `shiftOp`. -/
@[simp, grind =]
theorem shiftOp_apply {α : Type*} (g : ℕ → α) (n : ℕ) : shiftOp g n = g (n + 1) := rfl

/-- Iterated forward shift $(\mathcal{S}^r g)(n) = g(n + r)$. -/
@[simp, grind =]
theorem shiftOp_iterate_apply {α : Type*} (r : ℕ) (g : ℕ → α) (n : ℕ) :
    (shiftOp^[r] g) n = g (n + r) := by
  induction r generalizing g n with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply, ih, shiftOp_apply, Nat.add_assoc]

/-- Pointwise evaluation of Mathlib's `fwdDiff h` on `ℕ → G`:
$(\Delta_h g)(n) = g(n + h) - g(n)$. -/
@[simp, grind =]
theorem fwdDiff_nat_apply {G : Type*} [AddCommGroup G] (h : ℕ) (g : ℕ → G) (n : ℕ) :
    fwdDiff h g n = g (n + h) - g n := rfl

/-- Unit-step forward difference as $\Delta_1 g = \mathcal{S} g - g$. -/
theorem fwdDiff_one_eq_shiftOp_sub {G : Type*} [AddCommGroup G] (g : ℕ → G) :
    fwdDiff 1 g = shiftOp g - g := rfl

/-- Binomial expansion of the iterated forward-difference operator on `ℕ`:
$\Delta_h^r g(n) = \sum_{j=0}^r (-1)^{r-j} \binom{r}{j} g(n + h j)$. -/
theorem fwdDiff_iterate_nat_apply {G : Type*} [AddCommGroup G] (h r : ℕ) (g : ℕ → G) (n : ℕ) :
    (fwdDiff h)^[r] g n =
      ∑ j ∈ Finset.range (r + 1), ((-1 : ℤ) ^ (r - j) * (r.choose j : ℤ)) • g (n + h * j) := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, mul_comm j h]

/-! ### 4. Weighted partial Motzkin paths, Motzkin array, and An's congruence -/

/-- A partial Motzkin path of length `n` ending at height `k`, modeled as a lattice path
`Combinatorics.MotzkinPath n 0 k` from `(0, 0)` to `(n, k)` staying weakly above the horizontal
axis with steps `(1, 1)`, `(1, 0)`, and `(1, -1)`. -/
abbrev PartialMotzkinPath (n k : ℕ) : Type :=
  Combinatorics.MotzkinPath n 0 k

/-- Up-step weight $\beta_h$: equals $-(h + 1)$ if $h$ is even, and $-(h + 1)/2$ if $h$ is odd. -/
def betaWeight (h : ℕ) : ℤ :=
  if Even h then -((h : ℤ) + 1) else -(((h : ℤ) + 1) / 2)

/-- Definitional unfolding of `betaWeight`. -/
theorem betaWeight_def (h : ℕ) :
    betaWeight h = if Even h then -((h : ℤ) + 1) else -(((h : ℤ) + 1) / 2) := rfl

/-- Exact agreement of `betaWeight h` in `ℚ` with exact rational division (zero truncation on odd
heights). -/
theorem cast_betaWeight_rat (h : ℕ) :
    (betaWeight h : ℚ) = if Even h then -((h : ℚ) + 1) else -(((h : ℚ) + 1) / 2) := by
  rw [betaWeight_def]
  split_ifs with hev
  · push_cast; rfl
  · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hev
    have hdiv : (((2 * m + 1 : ℕ) : ℤ) + 1) / 2 = (m : ℤ) + 1 := by omega
    rw [hdiv]
    push_cast
    ring

/-- Horizontal-step weight $\gamma_h = h - 1$. -/
def gammaWeight (h : ℕ) : ℤ :=
  (h : ℤ) - 1

/-- Definitional unfolding of `gammaWeight`. -/
theorem gammaWeight_def (h : ℕ) : gammaWeight h = (h : ℤ) - 1 := rfl

/-- Down-step weight $\delta_h$: equals $1$ if $h$ is even, and $2$ if $h$ is odd. -/
def deltaWeight (h : ℕ) : ℤ :=
  if Even h then 1 else 2

/-- Definitional unfolding of `deltaWeight`. -/
theorem deltaWeight_def (h : ℕ) : deltaWeight h = if Even h then 1 else 2 := rfl

/-- Product identity $\beta_h \delta_h = -(h + 1)$ for all $h \in \mathbb{N}$. -/
@[simp, grind =]
theorem betaWeight_mul_deltaWeight (h : ℕ) :
    betaWeight h * deltaWeight h = -((h : ℤ) + 1) := by
  rcases Nat.even_or_odd h with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    simp [betaWeight_def, deltaWeight_def, hev]
  · have hnev : ¬ Even (2 * m + 1) := by
      rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩
    simp only [betaWeight_def, deltaWeight_def, hnev, ↓reduceIte]
    omega

private lemma two_pow_succ_div_two (k : ℕ) :
    (2 : ℤ) ^ ((k + 1) / 2) = deltaWeight k * (2 : ℤ) ^ (k / 2) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    have hd1 : (m + m + 1) / 2 = m := by omega
    have hd0 : (m + m) / 2 = m := by omega
    simp [deltaWeight_def, hev, hd1, hd0]
  · have hnev : ¬ Even (2 * m + 1) := by
      rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩
    have hd1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have hd0 : (2 * m + 1) / 2 = m := by omega
    simp [deltaWeight_def, hnev, hd1, hd0, pow_succ']

/-- Step weight of a Motzkin step from height `j` to height `k`: $\beta_j$ for an up-step,
$\gamma_j$ for a horizontal step, and $\delta_k$ (indexed by the lower endpoint height `k`) for a
down-step. -/
def campbellStepWeight (j k : ℕ) : Combinatorics.MotzkinStep → ℤ
  | .up => betaWeight j
  | .level => gammaWeight j
  | .down => deltaWeight k

/-- Up-step evaluation of `campbellStepWeight`. -/
@[simp, grind =]
theorem campbellStepWeight_up (j k : ℕ) : campbellStepWeight j k .up = betaWeight j := rfl

/-- Horizontal-step evaluation of `campbellStepWeight`. -/
@[simp, grind =]
theorem campbellStepWeight_level (j k : ℕ) : campbellStepWeight j k .level = gammaWeight j := rfl

/-- Down-step evaluation of `campbellStepWeight`. -/
@[simp, grind =]
theorem campbellStepWeight_down (j k : ℕ) : campbellStepWeight j k .down = deltaWeight k := rfl

/-- Multiplicative path weight $\mathrm{wt}(P)$ of a Motzkin path `P`, assigning weight `1` to the
empty path and multiplying `campbellStepWeight` over all steps. -/
def campbellPathWeight {p j l : ℕ} : Combinatorics.MotzkinPath p j l → ℤ
  | .nil _ => 1
  | .cons (j := j) (k := k) s _ tail => campbellStepWeight j k s * campbellPathWeight tail

/-- Empty-path evaluation of `campbellPathWeight`. -/
@[simp, grind =]
theorem campbellPathWeight_nil (j : ℕ) :
    campbellPathWeight (Combinatorics.MotzkinPath.nil j) = 1 := rfl

/-- Left-step recursion for `campbellPathWeight`. -/
@[simp, grind =]
theorem campbellPathWeight_cons {p j k l : ℕ} (s : Combinatorics.MotzkinStep)
    (hs : s.nextHeight? j = some k) (tail : Combinatorics.MotzkinPath p k l) :
    campbellPathWeight (Combinatorics.MotzkinPath.cons s hs tail) =
      campbellStepWeight j k s * campbellPathWeight tail := rfl

/-- Right-step multiplicativity of `campbellPathWeight` under `MotzkinPath.snoc`. -/
@[simp, grind =]
theorem campbellPathWeight_snoc {p j k l : ℕ} (ω : Combinatorics.MotzkinPath p j k)
    (s : Combinatorics.MotzkinStep) (hs : s.nextHeight? k = some l) :
    campbellPathWeight (ω.snoc s hs) = campbellPathWeight ω * campbellStepWeight k l s := by
  induction ω with
  | nil _ => simp
  | cons s₀ hs₀ tail ih => simp [ih, mul_assoc]

/-- Product-over-steps formula $\mathrm{wt}(P) = \prod_{t=0}^{p-1} \mathrm{wt}(s_t)$ for a Motzkin
path `P` of length `p`. -/
theorem campbellPathWeight_eq_prod {p j l : ℕ} (ω : Combinatorics.MotzkinPath p j l) :
    campbellPathWeight ω =
      ∏ t : Fin p, campbellStepWeight (ω.height t.castSucc) (ω.height t.succ) (ω.step t) := by
  induction ω with
  | nil _ => simp
  | cons s hs tail ih =>
    rw [campbellPathWeight_cons, Fin.prod_univ_succ, ih]
    simp only [Fin.castSucc_zero, ← Fin.succ_castSucc,
      Combinatorics.MotzkinPath.height_cons_succ, Combinatorics.MotzkinPath.height_zero,
      Combinatorics.MotzkinPath.step_cons_zero, Combinatorics.MotzkinPath.step_cons_succ]

/-- Illustrative partial Motzkin path $P = UUHDU \in \mathcal{M}_{5, 2}$ of length $5$ ending at
height $2$. -/
def examplePathFig1 : PartialMotzkinPath 5 2 :=
  .cons .up rfl (.cons .up rfl (.cons .level rfl (.cons .down rfl (.cons .up rfl (.nil 2)))))

/-- Vertex height sequence `(0, 1, 2, 2, 1, 2)` of `examplePathFig1`. -/
theorem examplePathFig1_heights :
    List.ofFn examplePathFig1.height = [0, 1, 2, 2, 1, 2] := rfl

/-- Factorization and exact evaluation $\mathrm{wt}(UUHDU) =
\beta_0 \beta_1 \gamma_2 \delta_1 \beta_1 = -2$ for `examplePathFig1`. -/
theorem campbellPathWeight_examplePathFig1 :
    campbellPathWeight examplePathFig1 =
        betaWeight 0 * betaWeight 1 * gammaWeight 2 * deltaWeight 1 * betaWeight 1 ∧
      campbellPathWeight examplePathFig1 = -2 := by
  decide

/-! #### Weighted Motzkin array `W_{n, k}` and three-term recurrences -/

/-- The weighted partial Motzkin array
$W_{n, k} = \sum_{P \in \mathcal{M}_{n, k}} \mathrm{wt}(P)$. -/
def motzkinArray (n k : ℕ) : ℤ :=
  ∑ P : PartialMotzkinPath n k, campbellPathWeight P

/-- Definitional unfolding of `motzkinArray`. -/
theorem motzkinArray_def (n k : ℕ) :
    motzkinArray n k = ∑ P : PartialMotzkinPath n k, campbellPathWeight P := rfl

/-- Boundary base value $W_{0, 0} = 1$. -/
@[simp, grind =]
theorem motzkinArray_zero_zero : motzkinArray 0 0 = 1 := by
  rw [motzkinArray_def]
  decide

/-- Boundary vanishing $W_{0, k} = 0$ for $k \ge 1$. -/
theorem motzkinArray_zero_of_pos {k : ℕ} (hk : 1 ≤ k) : motzkinArray 0 k = 0 := by
  rw [motzkinArray_def]
  have : IsEmpty (PartialMotzkinPath 0 k) := ⟨fun P ↦ by cases P; omega⟩
  simp

private lemma motzkinPath_end_le_start_add {p j l : ℕ} (ω : Combinatorics.MotzkinPath p j l) :
    l ≤ j + p := by
  induction ω with
  | nil _ => omega
  | @cons p j k l s hs _ ih =>
    cases s with
    | up => obtain rfl : j + 1 = k := Option.some.inj hs; omega
    | level => obtain rfl : j = k := Option.some.inj hs; omega
    | down =>
      cases j with
      | zero => simp at hs
      | succ j' => obtain rfl : j' = k := Option.some.inj hs; omega

/-- Above-diagonal vanishing $W_{n, k} = 0$ whenever $n < k$. -/
theorem motzkinArray_eq_zero_of_lt {n k : ℕ} (h : n < k) : motzkinArray n k = 0 := by
  rw [motzkinArray_def]
  have : IsEmpty (PartialMotzkinPath n k) :=
    ⟨fun P ↦ by have hle := motzkinPath_end_le_start_add P; omega⟩
  simp

/-- Bottom-row recurrence $W_{n+1, 0} = \gamma_0 W_{n, 0} + \delta_0 W_{n, 1}$. -/
theorem motzkinArray_succ_zero (n : ℕ) :
    motzkinArray (n + 1) 0 =
      gammaWeight 0 * motzkinArray n 0 + deltaWeight 0 * motzkinArray n 1 := by
  rw [motzkinArray_def]
  let _ : Fintype (Empty ⊕ PartialMotzkinPath n 0 ⊕ PartialMotzkinPath n 1) := inferInstance
  rw [← Fintype.sum_equiv (Combinatorics.MotzkinPath.equivSuccRight n 0 0).symm _
    campbellPathWeight (fun _ ↦ rfl), Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_empty, zero_add, motzkinArray_def, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun ω _ ↦ ?_) (Finset.sum_congr rfl fun ω _ ↦ ?_)
  · exact (campbellPathWeight_snoc ω .level rfl).trans (mul_comm _ _)
  · exact (campbellPathWeight_snoc ω .down rfl).trans (mul_comm _ _)

/-- Interior three-term recurrence
$W_{n+1, k+1} = \beta_k W_{n, k} + \gamma_{k+1} W_{n, k+1} + \delta_{k+1} W_{n, k+2}$. -/
@[simp, grind =]
theorem motzkinArray_succ_succ (n k : ℕ) :
    motzkinArray (n + 1) (k + 1) =
      betaWeight k * motzkinArray n k + gammaWeight (k + 1) * motzkinArray n (k + 1) +
        deltaWeight (k + 1) * motzkinArray n (k + 2) := by
  rw [motzkinArray_def]
  let _ : Fintype (PartialMotzkinPath n k ⊕ PartialMotzkinPath n (k + 1) ⊕
      PartialMotzkinPath n (k + 2)) := inferInstance
  rw [← Fintype.sum_equiv (Combinatorics.MotzkinPath.equivSuccRight n 0 (k + 1)).symm _
    campbellPathWeight (fun _ ↦ rfl), Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [motzkinArray_def, Finset.mul_sum, add_assoc]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun ω _ ↦ ?_)
    (congrArg₂ (· + ·) (Finset.sum_congr rfl fun ω _ ↦ ?_)
      (Finset.sum_congr rfl fun ω _ ↦ ?_))
  · exact (campbellPathWeight_snoc ω .up rfl).trans (mul_comm _ _)
  · exact (campbellPathWeight_snoc ω .level rfl).trans (mul_comm _ _)
  · exact (campbellPathWeight_snoc ω .down rfl).trans (mul_comm _ _)

/-- Positive-height three-term recurrence
$W_{n+1, k} = \beta_{k-1} W_{n, k-1} + \gamma_k W_{n, k} + \delta_k W_{n, k+1}$ for $k \ge 1$. -/
theorem motzkinArray_succ_of_pos (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    motzkinArray (n + 1) k =
      betaWeight (k - 1) * motzkinArray n (k - 1) + gammaWeight k * motzkinArray n k +
        deltaWeight k * motzkinArray n (k + 1) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp

private def fastMotzkinStep (v : ℕ → ℤ) : ℕ → ℤ
  | 0 => gammaWeight 0 * v 0 + deltaWeight 0 * v 1
  | k + 1 => betaWeight k * v k + gammaWeight (k + 1) * v (k + 1) + deltaWeight (k + 1) * v (k + 2)

private def motzkinInitVec : ℕ → ℤ
  | 0 => 1
  | _ + 1 => 0

private lemma motzkinArray_eq_fastMotzkinStep (n k : ℕ) :
    motzkinArray n k = (fastMotzkinStep^[n] motzkinInitVec) k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [motzkinInitVec]
    | succ k => simp [motzkinInitVec, motzkinArray_zero_of_pos (Nat.succ_pos k)]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    cases k with
    | zero => rw [motzkinArray_succ_zero, ih 0, ih 1]; rfl
    | succ k => rw [motzkinArray_succ_succ, ih k, ih (k + 1), ih (k + 2)]; rfl

/-- Verification of the $7 \times 7$ principal submatrix `(W_{i, j})_{0 \le i, j < 7}` of the
weighted Motzkin array. -/
theorem motzkinArray_fin_seven :
    Matrix.of (fun i j : Fin 7 ↦ motzkinArray i.1 j.1) =
      Matrix.of
        ![![1, 0, 0, 0, 0, 0, 0],
          ![-1, -1, 0, 0, 0, 0, 0],
          ![0, 1, 1, 0, 0, 0, 0],
          ![1, 2, 0, -3, 0, 0, 0],
          ![1, -1, -5, -6, 6, 0, 0],
          ![-2, -11, -10, 15, 30, -30, 0],
          ![-9, -18, 16, 120, 30, -270, 90]] := by
  ext i j
  simp only [Matrix.of_apply, motzkinArray_eq_fastMotzkinStep]
  revert j i
  decide

/-! #### Rescaled Stirling–Motzkin identity and $f(n) = W_{n, 0}$ -/

private lemma cast_mul_descFactorial (j k : ℕ) :
    (j : ℤ) * (j.descFactorial k : ℤ) =
      (j.descFactorial (k + 1) : ℤ) + (k : ℤ) * (j.descFactorial k : ℤ) := by
  rw [Nat.descFactorial_succ]
  by_cases hlt : j < k
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
  · have hkj : k ≤ j := Nat.le_of_not_lt hlt
    push_cast [hkj]
    ring

private lemma cast_succ_descFactorial_succ (j k : ℕ) :
    ((j + 1).descFactorial (k + 1) : ℤ) =
      (j.descFactorial (k + 1) : ℤ) + ((k : ℤ) + 1) * (j.descFactorial k : ℤ) := by
  rw [Nat.succ_descFactorial_succ]
  push_cast
  have h := cast_mul_descFactorial j k
  linarith

private lemma stirlingDescSum_succ (n m : ℕ) :
    (∑ j ∈ Finset.range (n + 2),
        (-1 : ℤ) ^ j * (j.descFactorial m : ℤ) * (Nat.stirlingSecond (n + 1) j : ℤ)) =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ j * ((j : ℤ) * (j.descFactorial m : ℤ) - ((j + 1).descFactorial m : ℤ)) *
          (Nat.stirlingSecond n j : ℤ) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, mul_zero, add_zero,
    Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  have hsplit :
      (∑ j ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (j + 1) * ((j + 1).descFactorial m : ℤ) *
            (((j : ℤ) + 1) * (Nat.stirlingSecond n (j + 1) : ℤ) +
              (Nat.stirlingSecond n j : ℤ))) =
        (∑ j ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ (j + 1) * ((j + 1).descFactorial m : ℤ) * ((j : ℤ) + 1) *
              (Nat.stirlingSecond n (j + 1) : ℤ)) +
          ∑ j ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ (j + 1) * ((j + 1).descFactorial m : ℤ) *
              (Nat.stirlingSecond n j : ℤ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit]
  have hshift :
      (∑ j ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (j + 1) * ((j + 1).descFactorial m : ℤ) * ((j : ℤ) + 1) *
            (Nat.stirlingSecond n (j + 1) : ℤ)) =
        ∑ j ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ j * (j.descFactorial m : ℤ) * (j : ℤ) * (Nat.stirlingSecond n j : ℤ) := by
    let term : ℕ → ℤ := fun j ↦
      (-1 : ℤ) ^ j * (j.descFactorial m : ℤ) * (j : ℤ) * (Nat.stirlingSecond n j : ℤ)
    have h1 :
        ∑ j ∈ Finset.range (n + 2), term j = term 0 + ∑ j ∈ Finset.range (n + 1), term (j + 1) := by
      rw [Finset.sum_range_succ' term (n + 1), add_comm]
    have h2 : ∑ j ∈ Finset.range (n + 2), term j =
        (∑ j ∈ Finset.range (n + 1), term j) + term (n + 1) := Finset.sum_range_succ term (n + 1)
    have ht0 : term 0 = 0 := by simp [term]
    have htn : term (n + 1) = 0 := by
      simp [term, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)]
    rw [ht0, zero_add] at h1
    rw [htn, add_zero] at h2
    exact (h1.symm.trans h2).trans (Finset.sum_congr rfl fun j _ ↦ rfl)
  rw [hshift, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_succ]
  ring

/-- Exact rescaled falling-factorial Stirling formula for the weighted Motzkin array:
$2^{\lfloor k/2 \rfloor} W_{n, k} =
\sum_{j=0}^n (-1)^j j^{\underline{k}} \genfrac{\{}{\}}{0pt}{}{n}{j}$ for all
$n, k \in \mathbb{N}$. -/
theorem two_pow_half_mul_motzkinArray (n k : ℕ) :
    (2 : ℤ) ^ (k / 2) * motzkinArray n k =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ j * (j.descFactorial k : ℤ) * (Nat.stirlingSecond n j : ℤ) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [motzkinArray_zero_of_pos (Nat.succ_pos k)]
  | succ n ih =>
    rw [stirlingDescSum_succ]
    cases k with
    | zero =>
      have hlhs : (2 : ℤ) ^ (0 / 2) * motzkinArray (n + 1) 0 =
          -((2 : ℤ) ^ (0 / 2) * motzkinArray n 0) + (2 : ℤ) ^ (1 / 2) * motzkinArray n 1 := by
        rw [motzkinArray_succ_zero, gammaWeight_def, deltaWeight_def]
        simp
      rw [hlhs, ih 0, ih 1, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Nat.descFactorial_zero, Nat.descFactorial_one, Nat.cast_one]
      ring
    | succ k =>
      have hlhs :
          (2 : ℤ) ^ ((k + 1) / 2) * motzkinArray (n + 1) (k + 1) =
            -((k : ℤ) + 1) * ((2 : ℤ) ^ (k / 2) * motzkinArray n k) +
              (k : ℤ) * ((2 : ℤ) ^ ((k + 1) / 2) * motzkinArray n (k + 1)) +
              (2 : ℤ) ^ ((k + 2) / 2) * motzkinArray n (k + 2) := by
        rw [motzkinArray_succ_succ, mul_add, mul_add]
        have h1 : (2 : ℤ) ^ ((k + 1) / 2) * (betaWeight k * motzkinArray n k) =
            -((k : ℤ) + 1) * ((2 : ℤ) ^ (k / 2) * motzkinArray n k) := by
          calc
            (2 : ℤ) ^ ((k + 1) / 2) * (betaWeight k * motzkinArray n k)
              = (betaWeight k * deltaWeight k) * ((2 : ℤ) ^ (k / 2) * motzkinArray n k) := by
                rw [two_pow_succ_div_two k]; ring
            _ = -((k : ℤ) + 1) * ((2 : ℤ) ^ (k / 2) * motzkinArray n k) := by
                rw [betaWeight_mul_deltaWeight]
        have h2 : (2 : ℤ) ^ ((k + 1) / 2) * (gammaWeight (k + 1) * motzkinArray n (k + 1)) =
            (k : ℤ) * ((2 : ℤ) ^ ((k + 1) / 2) * motzkinArray n (k + 1)) := by
          rw [gammaWeight_def]; push_cast; ring
        have h3 : (2 : ℤ) ^ ((k + 1) / 2) * (deltaWeight (k + 1) * motzkinArray n (k + 2)) =
            (2 : ℤ) ^ ((k + 2) / 2) * motzkinArray n (k + 2) := by
          rw [two_pow_succ_div_two (k + 1)]; ring
        rw [h1, h2, h3]
      rw [hlhs, ih k, ih (k + 1), ih (k + 2), Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hd1 := cast_mul_descFactorial j (k + 1)
      have hd2 := cast_succ_descFactorial_succ j k
      push_cast at hd1 ⊢
      linear_combination (-1 : ℤ) ^ j * (Nat.stirlingSecond n j : ℤ) * (hd2 - hd1)

/-- Connection identity $f(n) = W_{n, 0}$ expressing the $n$-th complementary Bell number as the
total weight of all Motzkin excursions of length $n$. -/
theorem complementaryBell_eq_motzkinArray_zero (n : ℕ) :
    complementaryBell n = motzkinArray n 0 := by
  have h := two_pow_half_mul_motzkinArray n 0
  have h00 : (0 : ℕ) / 2 = 0 := rfl
  rw [h00, pow_zero, one_mul] at h
  rw [complementaryBell_eq_sum_stirlingSecond, h]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.descFactorial_zero, Nat.cast_one]; ring

/-! #### An's $2$-adic forward-difference congruence via the tridiagonal transfer operator -/

private def motzkinStepEnd : Module.End ℤ (ℕ → ℤ) where
  toFun := fastMotzkinStep
  map_add' u v := by
    ext k; cases k <;> simp [fastMotzkinStep] <;> ring
  map_smul' c v := by
    ext k; cases k <;> simp [fastMotzkinStep] <;> ring

private lemma motzkinArray_eq_motzkinStepEnd_pow (n k : ℕ) :
    motzkinArray n k = ((motzkinStepEnd ^ n) motzkinInitVec) k := by
  rw [motzkinArray_eq_fastMotzkinStep, pow_apply_eq_iterate]
  rfl

private lemma fwdDiff_iterate_motzkinArray_eq_end (h r n k : ℕ) :
    (fwdDiff h)^[r] (fun m ↦ motzkinArray m k) n =
      (((motzkinStepEnd ^ h - 1) ^ r) ((motzkinStepEnd ^ n) motzkinInitVec)) k := by
  induction r generalizing n with
  | zero =>
    simpa using motzkinArray_eq_motzkinStepEnd_pow n k
  | succ r ih =>
    rw [Function.iterate_succ_apply', fwdDiff_nat_apply, ih (n + h), ih n, pow_succ',
      mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, Pi.sub_apply,
      pow_add motzkinStepEnd n h]
    have hc : Commute ((motzkinStepEnd ^ h - 1) ^ r) (motzkinStepEnd ^ h) :=
      ((Commute.refl (motzkinStepEnd ^ h)).sub_left (Commute.one_left _)).pow_left r
    have heq : ((motzkinStepEnd ^ h - 1) ^ r)
          (((motzkinStepEnd ^ n) * (motzkinStepEnd ^ h)) motzkinInitVec) =
        (motzkinStepEnd ^ h) (((motzkinStepEnd ^ h - 1) ^ r)
          ((motzkinStepEnd ^ n) motzkinInitVec)) := by
      rw [← pow_add, add_comm n h, pow_add, ← mul_apply_eq_comp, ← mul_assoc, hc.eq, mul_assoc,
        mul_apply_eq_comp, mul_apply_eq_comp]
    rw [heq]

private def mod2BlockMatrix : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of ![![1, 1, 0, 0], ![1, 0, 0, 0], ![0, 1, 1, 1], ![0, 0, 1, 0]]

private lemma mod2BlockMatrix_pow_six : mod2BlockMatrix ^ 6 = 1 := by
  decide

private lemma zmod2_cast_two_mul (z : ℤ) : ((2 * z : ℤ) : ZMod 2) = 0 := by
  rw [Int.cast_mul, Int.cast_ofNat, show (2 : ZMod 2) = 0 by decide, zero_mul]

private lemma motzkinStepEnd_mod2_block (v : ℕ → ℤ) (q : ℕ) :
    (fun i : Fin 4 ↦ (((motzkinStepEnd v) (4 * q + i.1) : ℤ) : ZMod 2)) =
      mod2BlockMatrix.mulVec (fun j : Fin 4 ↦ (v (4 * q + j.1) : ZMod 2)) := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  fin_cases i
  · -- i = 0
    dsimp [mod2BlockMatrix]
    cases q with
    | zero =>
      change ((gammaWeight 0 * v 0 + deltaWeight 0 * v 1 : ℤ) : ZMod 2) = _
      have hg : ((gammaWeight 0 : ℤ) : ZMod 2) = 1 := by decide
      have hd : ((deltaWeight 0 : ℤ) : ZMod 2) = 1 := by decide
      push_cast
      rw [hg, hd]
      ring
    | succ q =>
      have hk : 4 * (q + 1) = (4 * q + 3) + 1 := by omega
      have h4 : 4 * (q + 1) + 1 = 4 * q + 5 := by omega
      rw [h4, hk]
      change ((betaWeight (4 * q + 3) * v (4 * q + 3) +
        gammaWeight (4 * q + 4) * v (4 * q + 4) +
        deltaWeight (4 * q + 4) * v (4 * q + 5) : ℤ) : ZMod 2) = _
      have hb : ((betaWeight (4 * q + 3) : ℤ) : ZMod 2) = 0 := by
        have hnev : ¬ Even (4 * q + 3) := by rw [Nat.not_even_iff_odd]; exact ⟨2 * q + 1, by omega⟩
        have hval : betaWeight (4 * q + 3) = 2 * (-((q : ℤ) + 1)) := by
          simp only [betaWeight_def, hnev, ↓reduceIte]; push_cast; omega
        rw [hval, zmod2_cast_two_mul]
      have hg : ((gammaWeight (4 * q + 4) : ℤ) : ZMod 2) = 1 := by
        have hval : gammaWeight (4 * q + 4) = 2 * (2 * (q : ℤ) + 1) + 1 := by
          rw [gammaWeight_def]; push_cast; omega
        rw [hval, Int.cast_add, zmod2_cast_two_mul, zero_add, Int.cast_one]
      have hd : ((deltaWeight (4 * q + 4) : ℤ) : ZMod 2) = 1 := by
        have hev : Even (4 * q + 4) := ⟨2 * q + 2, by omega⟩
        simp [deltaWeight_def, hev]
      push_cast
      rw [hb, hg, hd, show 4 * q + 3 + 1 = 4 * q + 4 by omega]
      ring
  · -- i = 1
    dsimp [mod2BlockMatrix]
    change ((betaWeight (4 * q) * v (4 * q) + gammaWeight (4 * q + 1) * v (4 * q + 1) +
      deltaWeight (4 * q + 1) * v (4 * q + 2) : ℤ) : ZMod 2) = _
    have hb : ((betaWeight (4 * q) : ℤ) : ZMod 2) = 1 := by
      have hev : Even (4 * q) := ⟨2 * q, by omega⟩
      have hval : betaWeight (4 * q) = 2 * (-2 * (q : ℤ) - 1) + 1 := by
        simp only [betaWeight_def, hev, ↓reduceIte]; push_cast; omega
      rw [hval, Int.cast_add, zmod2_cast_two_mul, zero_add, Int.cast_one]
    have hg : ((gammaWeight (4 * q + 1) : ℤ) : ZMod 2) = 0 := by
      have hval : gammaWeight (4 * q + 1) = 2 * (2 * (q : ℤ)) := by
        rw [gammaWeight_def]; push_cast; omega
      rw [hval, zmod2_cast_two_mul]
    have hd : ((deltaWeight (4 * q + 1) : ℤ) : ZMod 2) = 0 := by
      have hnev : ¬ Even (4 * q + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨2 * q, by omega⟩
      rw [deltaWeight_def, ite_eq_right hnev]
      decide
    push_cast
    rw [hb, hg, hd]
    ring
  · -- i = 2
    dsimp [mod2BlockMatrix]
    change ((betaWeight (4 * q + 1) * v (4 * q + 1) +
      gammaWeight (4 * q + 2) * v (4 * q + 2) +
      deltaWeight (4 * q + 2) * v (4 * q + 3) : ℤ) : ZMod 2) = _
    have hb : ((betaWeight (4 * q + 1) : ℤ) : ZMod 2) = 1 := by
      have hnev : ¬ Even (4 * q + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨2 * q, by omega⟩
      have hval : betaWeight (4 * q + 1) = 2 * (-(q : ℤ) - 1) + 1 := by
        simp only [betaWeight_def, hnev, ↓reduceIte]; push_cast; omega
      rw [hval, Int.cast_add, zmod2_cast_two_mul, zero_add, Int.cast_one]
    have hg : ((gammaWeight (4 * q + 2) : ℤ) : ZMod 2) = 1 := by
      have hval : gammaWeight (4 * q + 2) = 2 * (2 * (q : ℤ)) + 1 := by
        rw [gammaWeight_def]; push_cast; omega
      rw [hval, Int.cast_add, zmod2_cast_two_mul, zero_add, Int.cast_one]
    have hd : ((deltaWeight (4 * q + 2) : ℤ) : ZMod 2) = 1 := by
      have hev : Even (4 * q + 2) := ⟨2 * q + 1, by omega⟩
      simp [deltaWeight_def, hev]
    push_cast
    rw [hb, hg, hd]
    ring
  · -- i = 3
    dsimp [mod2BlockMatrix]
    change ((betaWeight (4 * q + 2) * v (4 * q + 2) +
      gammaWeight (4 * q + 3) * v (4 * q + 3) +
      deltaWeight (4 * q + 3) * v (4 * q + 4) : ℤ) : ZMod 2) = _
    have hb : ((betaWeight (4 * q + 2) : ℤ) : ZMod 2) = 1 := by
      have hev : Even (4 * q + 2) := ⟨2 * q + 1, by omega⟩
      have hval : betaWeight (4 * q + 2) = 2 * (-2 * (q : ℤ) - 2) + 1 := by
        simp only [betaWeight_def, hev, ↓reduceIte]; push_cast; omega
      rw [hval, Int.cast_add, zmod2_cast_two_mul, zero_add, Int.cast_one]
    have hg : ((gammaWeight (4 * q + 3) : ℤ) : ZMod 2) = 0 := by
      have hval : gammaWeight (4 * q + 3) = 2 * (2 * (q : ℤ) + 1) := by
        rw [gammaWeight_def]; push_cast; omega
      rw [hval, zmod2_cast_two_mul]
    have hd : ((deltaWeight (4 * q + 3) : ℤ) : ZMod 2) = 0 := by
      have hnev : ¬ Even (4 * q + 3) := by rw [Nat.not_even_iff_odd]; exact ⟨2 * q + 1, by omega⟩
      rw [deltaWeight_def, ite_eq_right hnev]
      decide
    push_cast
    rw [hb, hg, hd]
    ring

private lemma motzkinStepEnd_pow_mod2_block (m : ℕ) (v : ℕ → ℤ) (q : ℕ) :
    (fun i : Fin 4 ↦ ((((motzkinStepEnd ^ m) v) (4 * q + i.1) : ℤ) : ZMod 2)) =
      (mod2BlockMatrix ^ m).mulVec (fun j : Fin 4 ↦ (v (4 * q + j.1) : ZMod 2)) := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp, ih (motzkinStepEnd v), motzkinStepEnd_mod2_block,
      Matrix.mulVec_mulVec, ← pow_succ]

private lemma two_dvd_motzkinStepEnd_pow_six_sub_one (v : ℕ → ℤ) (k : ℕ) :
    (2 : ℤ) ∣ ((motzkinStepEnd ^ 6 - 1 : Module.End ℤ (ℕ → ℤ)) v) k := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  let q := k / 4
  let i : Fin 4 := ⟨k % 4, Nat.mod_lt k (by decide)⟩
  have hk : 4 * q + i.1 = k := Nat.div_add_mod k 4
  have hblk := congrFun (motzkinStepEnd_pow_mod2_block 6 v q) i
  rw [mod2BlockMatrix_pow_six, Matrix.one_mulVec, hk] at hblk
  rw [LinearMap.sub_apply, one_apply_eq_self, Pi.sub_apply, Int.cast_sub, hblk, sub_self]

private lemma two_dvd_motzkinStepEnd_six_odd_sub_one {t : ℕ} (ht : 1 ≤ t) (v : ℕ → ℤ) (k : ℕ) :
    (2 : ℤ) ∣ ((motzkinStepEnd ^ (6 * (2 * t - 1)) - 1 : Module.End ℤ (ℕ → ℤ)) v) k := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hsub : 2 * (t' + 1) - 1 = 2 * t' + 1 := by omega
  rw [hsub]
  clear ht hsub
  let B : Module.End ℤ (ℕ → ℤ) := motzkinStepEnd ^ 6 - 1
  induction t' generalizing v k with
  | zero =>
    simpa using two_dvd_motzkinStepEnd_pow_six_sub_one v k
  | succ m ih =>
    let u₁ : ℕ → ℤ := (motzkinStepEnd ^ (6 * (2 * m + 1))) v
    let u₂ : ℕ → ℤ := (motzkinStepEnd ^ 6) u₁
    have hexp : 6 + 6 + 6 * (2 * m + 1) = 6 * (2 * (m + 1) + 1) := by omega
    have hpow : (motzkinStepEnd ^ (6 * (2 * (m + 1) + 1))) v = (motzkinStepEnd ^ 6) u₂ := by
      dsimp only [u₂, u₁]
      rw [← mul_apply_eq_comp, ← pow_add, ← mul_apply_eq_comp, ← pow_add, hexp]
    have hsplit :
        ((motzkinStepEnd ^ (6 * (2 * (m + 1) + 1)) - 1 : Module.End ℤ (ℕ → ℤ)) v) k =
          (B u₂) k + (B u₁) k +
            ((motzkinStepEnd ^ (6 * (2 * m + 1)) - 1 : Module.End ℤ (ℕ → ℤ)) v) k := by
      simp only [B, LinearMap.sub_apply, one_apply_eq_self, Pi.sub_apply, hpow]
      change ((motzkinStepEnd ^ 6) u₂) k - v k =
        (((motzkinStepEnd ^ 6) u₂) k - u₂ k) + (u₂ k - u₁ k) + (u₁ k - v k)
      ring
    rw [hsplit]
    exact dvd_add (dvd_add (two_dvd_motzkinStepEnd_pow_six_sub_one u₂ k)
      (two_dvd_motzkinStepEnd_pow_six_sub_one u₁ k)) (ih v k)

private lemma two_pow_dvd_motzkinStepEnd_six_odd_pow {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    ∀ (v : ℕ → ℤ) (k : ℕ),
      (2 : ℤ) ^ r ∣ (((motzkinStepEnd ^ (6 * (2 * t - 1)) - 1) ^ r) v) k := by
  refine Nat.le_induction ?_ ?_ r hr
  · intro v k
    simpa using two_dvd_motzkinStepEnd_six_odd_sub_one ht v k
  · intro m _ ih v k
    let A : Module.End ℤ (ℕ → ℤ) := motzkinStepEnd ^ (6 * (2 * t - 1)) - 1
    let u : ℕ → ℤ := (A ^ m) v
    let w : ℕ → ℤ := fun j ↦ u j / (2 : ℤ) ^ m
    have hu : u = (2 : ℤ) ^ m • w := by
      ext j
      rw [Pi.smul_apply, smul_eq_mul, mul_comm]
      exact (Int.ediv_mul_cancel (ih v j)).symm
    change (2 : ℤ) ^ (m + 1) ∣ ((A ^ (m + 1)) v) k
    rw [pow_succ' A m, mul_apply_eq_comp, show (A ^ m) v = u from rfl, hu, map_smul, Pi.smul_apply,
      smul_eq_mul, pow_succ (2 : ℤ) m]
    exact mul_dvd_mul_left ((2 : ℤ) ^ m) (two_dvd_motzkinStepEnd_six_odd_sub_one ht w k)

/-- An's divisibility lemma: for all $n, k \in \mathbb{N}$ and all $r \ge 1$, $t \ge 1$,
$2^r$ divides $\Delta_{6(2t - 1)}^r W_{n, k}$. -/
theorem two_pow_dvd_fwdDiff_six_odd_motzkinArray (n k : ℕ) {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    (2 : ℤ) ^ r ∣ (fwdDiff (6 * (2 * t - 1)))^[r] (fun m ↦ motzkinArray m k) n := by
  rw [fwdDiff_iterate_motzkinArray_eq_end]
  exact two_pow_dvd_motzkinStepEnd_six_odd_pow hr ht ((motzkinStepEnd ^ n) motzkinInitVec) k

/-- An's modular congruence: for all $n, k \in \mathbb{N}$ and all $r \ge 1$, $t \ge 1$,
$\Delta_{6(2t - 1)}^r W_{n, k} \equiv 0 \pmod{2^r}$. -/
theorem fwdDiff_six_odd_motzkinArray_modEq_zero (n k : ℕ) {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    (fwdDiff (6 * (2 * t - 1)))^[r] (fun m ↦ motzkinArray m k) n ≡ 0 [ZMOD (2 : ℤ) ^ r] :=
  Int.modEq_zero_iff_dvd.mpr (two_pow_dvd_fwdDiff_six_odd_motzkinArray n k hr ht)

/-- Specialization of An's divisibility lemma at $t = 1$ and $k = 0$: for all $n \in \mathbb{N}$
and $r \ge 1$, $2^r$ divides $\Delta_6^r f(n)$. -/
theorem two_pow_dvd_fwdDiff_six_complementaryBell (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (2 : ℤ) ^ r ∣ (fwdDiff 6)^[r] complementaryBell n := by
  have hfun : complementaryBell = fun m ↦ motzkinArray m 0 :=
    funext complementaryBell_eq_motzkinArray_zero
  rw [hfun]
  simpa using two_pow_dvd_fwdDiff_six_odd_motzkinArray n 0 hr (le_refl 1)

end Papers.arxiv_2608_00575
