module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia Huang, "Moments for generalizations of
   a coin flip game", arXiv:2605.19904, https://arxiv.org/abs/2605.19904. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import PaperLib.Combinatorics.Enumerative.BooleanChainBound

/-!
# Extended Eulerian Numbers, Carlitz–Worpitzky Identities, and Fubini Sums

This module formalizes Section 2 of *Moments for generalizations of a coin flip game* by Jia Huang
(`arXiv:2605.19904`, `CoinMoment.tex`, lines 107–268),
developing:

* **1-indexed Eulerian numbers `CoinMoment.eulerianNum`**: defined by $e_{0,0} = 1$,
  $e_{n,i} = 0$ for $i = 0 < n$ or $i > n$, and $e_{n,i} = i e_{n-1,i} + (n - i + 1) e_{n-1,i-1}$,
  bridged to `Nat.eulerianNumber` via `CoinMoment.eulerianNum_succ_succ_eq_eulerianNumber`,
  with palindromic symmetry and Table 1 spot evaluations ($n = 0, \dots, 7$).
* **One-parameter extended Eulerian polynomials and numbers**: `CoinMoment.extEulerianPoly` in
  $\mathbb{Z}[X]$ and `CoinMoment.extEulerian` over arbitrary rings $R$, specializing at $k = 0$ to
  $e_{n,i+1}$ for $(n, i) \ne (0, 0)$, with boundary formulas $e_{n,0}^k = (1 + k)^n$ and
  $e_{i,i}^k = (-1)^i k^i$, exact degree $n$ for $i \le n$, leading coefficient
  $(-1)^i \binom{n}{i}$, and Table 2 evaluations ($n = 0, \dots, 4$).
* **Finite and infinite Carlitz–Worpitzky identities**: the cleared-denominator and field finite
  weighted-power sums (`CoinMoment.sum_range_pow_mul_one_sub_eq`,
  `CoinMoment.sum_range_pow_mul_eq`), Carlitz's infinite series identity and tail formula for
  $|x| < 1$ (`CoinMoment.hasSum_pow_mul_carlitz`, `CoinMoment.hasSum_pow_mul_Ici_succ`), the
  explicit alternating-sum closed forms (`CoinMoment.extEulerian_eq_sum_choose`,
  `CoinMoment.eulerianNum_succ_eq_sum_choose`), and the extended Worpitzky identity
  (`CoinMoment.sum_extEulerian_mul_choose`).
* **Ordered Bell (Fubini) series and partial sums**: identification of `Nat.orderedBell` with
  $\sum_{i=0}^n e_{n,i} 2^{n-i}$ and $\sum_{i=0}^\infty i^n / 2^{i+1}$, the Fubini coefficients
  `CoinMoment.fubiniCoeff`, the general partial-sum formula
  `CoinMoment.sum_range_pow_div_two_eq_fubiniCoeff`, explicit evaluations for $n = 0, \dots, 5$, and
  clarification of the boundary identity $c_{n,n} = 2 b_n$ for $n \ge 1$.

## Main declarations

* `CoinMoment.eulerianNum`, `CoinMoment.eulerianNum_def`, `CoinMoment.eulerianNum_zero_zero`,
  `CoinMoment.eulerianNum_succ_zero`, `CoinMoment.eulerianNum_zero_succ`,
  `CoinMoment.eulerianNum_succ_succ`, `CoinMoment.eulerianNum_eq_zero_of_lt`,
  `CoinMoment.eulerianNum_succ_succ_eq_eulerianNumber`, `CoinMoment.eulerianNum_symm`.
* `CoinMoment.extEulerianPoly`, `CoinMoment.extEulerianPoly_def`, `CoinMoment.extEulerian`,
  `CoinMoment.extEulerian_def`, `CoinMoment.extEulerian_zero_eq_eulerianNum`,
  `CoinMoment.extEulerian_zero_zero_ne_eulerianNum`, `CoinMoment.extEulerian_right_zero`,
  `CoinMoment.extEulerian_diag`, `CoinMoment.coeff_extEulerianPoly_top`,
  `CoinMoment.natDegree_extEulerianPoly`.
* `CoinMoment.sum_range_pow_mul_one_sub_eq`, `CoinMoment.sum_range_pow_mul_eq`,
  `CoinMoment.hasSum_pow_mul_carlitz`, `CoinMoment.hasSum_pow_mul_Ici_succ`,
  `CoinMoment.extEulerian_eq_sum_choose`, `CoinMoment.eulerianNum_succ_eq_sum_choose`,
  `CoinMoment.sum_extEulerian_mul_choose`.
* `CoinMoment.orderedBell_eq_sum_eulerianNum`, `CoinMoment.orderedBell_five_to_seven`,
  `CoinMoment.hasSum_pow_div_two_succ_eq_orderedBell`, `CoinMoment.fubiniCoeff`,
  `CoinMoment.fubiniCoeff_def`, `CoinMoment.sum_range_pow_div_two_eq_fubiniCoeff`,
  `CoinMoment.sum_range_pow_zero_div_two` through `CoinMoment.sum_range_pow_five_div_two`,
  `CoinMoment.fubiniCoeff_zero_zero`, `CoinMoment.fubiniCoeff_one_one_ne_orderedBell_one`,
  `CoinMoment.fubiniCoeff_self_eq_two_mul_orderedBell`,
  `CoinMoment.fubiniCoeff_self_ne_orderedBell`.

## Source correspondence

* `CoinMoment.tex` (Section `\label{sec:sum}`, lines 107–268):
  * Lines 113–141: `CoinMoment.eulerianNum` and Table 1 spot evaluations.
  * Lines 144–172, 204: `CoinMoment.extEulerianPoly`, `CoinMoment.extEulerian`,
    boundary/degree formulas, and Table 2 evaluations.
  * `\label{prop:Carlitz}` (lines 178–202): `CoinMoment.sum_range_pow_mul_one_sub_eq` and
    `CoinMoment.sum_range_pow_mul_eq`.
  * Lines 205–206 and `\label{cor:sum}` (lines 211–216): `CoinMoment.hasSum_pow_mul_carlitz` and
    `CoinMoment.hasSum_pow_mul_Ici_succ`.
  * `\label{cor:ek}` (lines 220–230): `CoinMoment.extEulerian_eq_sum_choose` and
    `CoinMoment.eulerianNum_succ_eq_sum_choose`.
  * `\label{cor:Worpitzky}` (lines 235–240): `CoinMoment.sum_extEulerian_mul_choose`.
  * Remark and `\label{eq:Fubini}` (lines 242–268): `CoinMoment.orderedBell_eq_sum_eulerianNum`,
    `CoinMoment.hasSum_pow_div_two_succ_eq_orderedBell`, `CoinMoment.fubiniCoeff`,
    `CoinMoment.sum_range_pow_div_two_eq_fubiniCoeff`, explicit cases $n = 0, \dots, 5$, and the
    $c_{n,n}$ boundary lemmas.

## Formalization Notes

* `CoinMoment.tex`, Section 2, line 251: the remark writes
  `"since $c_{n,n} = b_n$"`. While $c_{0,0} = b_0 = 1$ (`CoinMoment.fubiniCoeff_zero_zero`), for
  every $n \ge 1$ the alternating sum satisfies $c_{n,n} = 2 b_n$
  (`CoinMoment.fubiniCoeff_self_eq_two_mul_orderedBell`) and therefore $c_{n,n} \ne b_n$
  (`CoinMoment.fubiniCoeff_one_one_ne_orderedBell_one`,
  `CoinMoment.fubiniCoeff_self_ne_orderedBell`). This matches the paper's own explicit formulas for
  $n = 1, \dots, 5$ in lines 263–267, where the constant term in the numerator over $2^k$ equals
  $2 b_n = 2, 6, 26, 150, 1082$.
-/

@[expose] public section

open scoped Polynomial Topology

namespace CoinMoment

/-! ### 1. Classical 1-indexed Eulerian numbers and bridge to `Nat.eulerianNumber` -/

/-- The 1-indexed Eulerian number $e_{n,i}$ with base value $e_{0,0} = 1$, boundary vanishing
$e_{n+1,0} = 0$ and $e_{0,i+1} = 0$, and recurrence
$e_{n+1,i+1} = (i + 1) e_{n,i+1} + (n + 1 - i) e_{n,i}$. -/
def eulerianNum : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | _ + 1, 0 => 0
  | 0, _ + 1 => 0
  | n + 1, i + 1 => (i + 1) * eulerianNum n (i + 1) + (n + 1 - i) * eulerianNum n i

/-- Definitional pattern-matching expansion of `CoinMoment.eulerianNum`. -/
theorem eulerianNum_def (n i : ℕ) :
    eulerianNum n i =
      match n, i with
      | 0, 0 => 1
      | _ + 1, 0 => 0
      | 0, _ + 1 => 0
      | n' + 1, i' + 1 =>
        (i' + 1) * eulerianNum n' (i' + 1) + (n' + 1 - i') * eulerianNum n' i' := by
  cases n <;> cases i <;> rfl

/-- Base value $e_{0,0} = 1$. -/
@[simp, grind =]
theorem eulerianNum_zero_zero : eulerianNum 0 0 = 1 := rfl

/-- Left boundary vanishing $e_{n+1,0} = 0$ for all $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem eulerianNum_succ_zero (n : ℕ) : eulerianNum (n + 1) 0 = 0 := rfl

/-- Top boundary vanishing $e_{0,i+1} = 0$ for all $i \in \mathbb{N}$. -/
@[simp, grind =]
theorem eulerianNum_zero_succ (i : ℕ) : eulerianNum 0 (i + 1) = 0 := rfl

/-- Linear recurrence $e_{n+1,i+1} = (i + 1) e_{n,i+1} + (n + 1 - i) e_{n,i}$. -/
@[simp, grind =]
theorem eulerianNum_succ_succ (n i : ℕ) :
    eulerianNum (n + 1) (i + 1) =
      (i + 1) * eulerianNum n (i + 1) + (n + 1 - i) * eulerianNum n i := rfl

/-- Vanishing above the diagonal: $e_{n,i} = 0$ whenever $n < i$. -/
@[grind <=]
theorem eulerianNum_eq_zero_of_lt {n i : ℕ} (h : n < i) : eulerianNum n i = 0 := by
  induction n generalizing i with
  | zero =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact eulerianNum_zero_succ j
  | succ n ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [eulerianNum_succ_succ, ih (by omega : n < j + 1), ih (by omega : n < j),
      Nat.sub_eq_zero_of_le (by omega : n + 1 ≤ j)]
    simp

/-- Index-shift bridge equating `CoinMoment.eulerianNum (n + 1) (i + 1)` with
`Nat.eulerianNumber (n + 1) i`. -/
theorem eulerianNum_succ_succ_eq_eulerianNumber (n i : ℕ) :
    eulerianNum (n + 1) (i + 1) = (n + 1).eulerianNumber i := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => simp
    | succ j =>
      rw [eulerianNum_eq_zero_of_lt (by omega),
        Nat.eulerianNumber_eq_zero_of_le (by omega) (by omega)]
  | succ n ih =>
    cases i with
    | zero =>
      rw [eulerianNum_succ_succ, eulerianNum_succ_zero, ih 0, Nat.eulerianNumber_succ_zero,
        Nat.eulerianNumber_succ_zero, Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.one_mul]
    | succ j =>
      rw [eulerianNum_succ_succ, Nat.eulerianNumber_succ_succ, ih (j + 1), ih j]
      simp [Nat.add_assoc]

/-- Palindromic symmetry $e_{n, n + 1 - i} = e_{n, i}$ for $1 \le i \le n$. -/
theorem eulerianNum_symm {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    eulerianNum n (n + 1 - i) = eulerianNum n i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hi1.trans hin)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi1
  rw [show m + 1 + 1 - (j + 1) = (m - j) + 1 by omega,
    eulerianNum_succ_succ_eq_eulerianNumber, eulerianNum_succ_succ_eq_eulerianNumber]
  simpa only [Nat.succ_sub_one] using
    Nat.eulerianNumber_sub (Nat.succ_pos m) (show j < m + 1 by omega)

/-- Table 1 spot evaluations of `CoinMoment.eulerianNum` for rows $n = 0, \dots, 4$. -/
theorem eulerianNum_table_zero_to_four :
    eulerianNum 0 0 = 1 ∧ eulerianNum 1 1 = 1 ∧
    eulerianNum 2 1 = 1 ∧ eulerianNum 2 2 = 1 ∧
    eulerianNum 3 1 = 1 ∧ eulerianNum 3 2 = 4 ∧ eulerianNum 3 3 = 1 ∧
    eulerianNum 4 1 = 1 ∧ eulerianNum 4 2 = 11 ∧ eulerianNum 4 3 = 11 ∧
    eulerianNum 4 4 = 1 := by
  decide

/-- Table 1 spot evaluations of `CoinMoment.eulerianNum` for rows $n = 5, 6, 7$. -/
theorem eulerianNum_table_five_to_seven :
    eulerianNum 5 1 = 1 ∧ eulerianNum 5 2 = 26 ∧ eulerianNum 5 3 = 66 ∧
    eulerianNum 5 4 = 26 ∧ eulerianNum 5 5 = 1 ∧
    eulerianNum 6 1 = 1 ∧ eulerianNum 6 2 = 57 ∧ eulerianNum 6 3 = 302 ∧
    eulerianNum 6 4 = 302 ∧ eulerianNum 6 5 = 57 ∧ eulerianNum 6 6 = 1 ∧
    eulerianNum 7 1 = 1 ∧ eulerianNum 7 2 = 120 ∧ eulerianNum 7 3 = 1191 ∧
    eulerianNum 7 4 = 2416 ∧ eulerianNum 7 5 = 1191 ∧ eulerianNum 7 6 = 120 ∧
    eulerianNum 7 7 = 1 := by
  decide

/-! ### 2. Extended Eulerian polynomials and numbers `e_{n,i}^k` -/

/-- The extended Eulerian polynomial $e_{n,i}^X \in \mathbb{Z}[X]$ in the parameter $X$, defined
by $e_{0,0}^X = 1$, $e_{0,i+1}^X = 0$, $e_{n+1,0}^X = (X + 1) e_{n,0}^X$, and for $i \le n$,
$e_{n+1,i+1}^X = (X + i + 2) e_{n,i+1}^X + (n - i - X) e_{n,i}^X$ (and $0$ for $n < i$). -/
noncomputable def extEulerianPoly : ℕ → ℕ → ℤ[X]
  | 0, 0 => 1
  | n + 1, 0 => (Polynomial.X + 1) * extEulerianPoly n 0
  | 0, _ + 1 => 0
  | n + 1, i + 1 =>
    if i ≤ n then
      (Polynomial.X + Polynomial.C ((i + 2 : ℕ) : ℤ)) * extEulerianPoly n (i + 1) +
        (Polynomial.C ((n : ℤ) - i) - Polynomial.X) * extEulerianPoly n i
    else 0

/-- Definitional pattern-matching expansion of `CoinMoment.extEulerianPoly`. -/
theorem extEulerianPoly_def (n i : ℕ) :
    extEulerianPoly n i =
      match n, i with
      | 0, 0 => 1
      | n' + 1, 0 => (Polynomial.X + 1) * extEulerianPoly n' 0
      | 0, _ + 1 => 0
      | n' + 1, i' + 1 =>
        if i' ≤ n' then
          (Polynomial.X + Polynomial.C ((i' + 2 : ℕ) : ℤ)) * extEulerianPoly n' (i' + 1) +
            (Polynomial.C ((n' : ℤ) - i') - Polynomial.X) * extEulerianPoly n' i'
        else 0 := by
  cases n <;> cases i <;> rfl

/-- Base polynomial $e_{0,0}^X = 1$. -/
@[simp, grind =]
theorem extEulerianPoly_zero_zero : extEulerianPoly 0 0 = 1 := rfl

/-- Top boundary polynomial $e_{0,i+1}^X = 0$. -/
@[simp, grind =]
theorem extEulerianPoly_zero_succ (i : ℕ) : extEulerianPoly 0 (i + 1) = 0 := rfl

/-- Left boundary polynomial recurrence $e_{n+1,0}^X = (X + 1) e_{n,0}^X$. -/
@[simp, grind =]
theorem extEulerianPoly_succ_zero (n : ℕ) :
    extEulerianPoly (n + 1) 0 = (Polynomial.X + 1) * extEulerianPoly n 0 := rfl

/-- Vanishing above the diagonal for `extEulerianPoly`: $e_{n,i}^X = 0$ whenever $n < i$. -/
@[grind <=]
theorem extEulerianPoly_eq_zero_of_lt {n i : ℕ} (h : n < i) : extEulerianPoly n i = 0 := by
  cases n with
  | zero =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact extEulerianPoly_zero_succ j
  | succ n =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    change (if j ≤ n then _ else 0) = 0
    exact ite_eq_right (by omega : ¬ j ≤ n)

/-- Recurrence for `extEulerianPoly` on $i \le n$:
$e_{n+1,i+1}^X = (X + i + 2) e_{n,i+1}^X + (n - i - X) e_{n,i}^X$. -/
@[simp]
theorem extEulerianPoly_succ_succ {n i : ℕ} (hi : i ≤ n) :
    extEulerianPoly (n + 1) (i + 1) =
      (Polynomial.X + Polynomial.C ((i + 2 : ℕ) : ℤ)) * extEulerianPoly n (i + 1) +
        (Polynomial.C ((n : ℤ) - i) - Polynomial.X) * extEulerianPoly n i := by
  change (if i ≤ n then _ else 0) = _
  exact ite_eq_left hi

/-- The extended Eulerian number $e_{n,i}^k$ evaluated at $k \in R$ in any ring $R$. -/
noncomputable def extEulerian {R : Type*} [Ring R] (k : R) (n i : ℕ) : R :=
  Polynomial.eval₂ (Int.castRingHom R) k (extEulerianPoly n i)

/-- Definitional evaluation formula for `CoinMoment.extEulerian`. -/
theorem extEulerian_def {R : Type*} [Ring R] (k : R) (n i : ℕ) :
    extEulerian k n i = Polynomial.eval₂ (Int.castRingHom R) k (extEulerianPoly n i) := rfl

private lemma extEulerian_int_eval (k : ℤ) (n i : ℕ) :
    extEulerian k n i = (extEulerianPoly n i).eval k := by
  rw [extEulerian_def, Polynomial.eval]
  congr 1

private noncomputable def evalIntHom {R : Type*} [Ring R] (k : R) : ℤ[X] →+* R :=
  Polynomial.eval₂RingHom' (Int.castRingHom R) k fun a ↦ Int.cast_commute a k

private lemma evalIntHom_apply {R : Type*} [Ring R] (k : R) (p : ℤ[X]) :
    evalIntHom k p = Polynomial.eval₂ (Int.castRingHom R) k p := rfl

/-- Ring homomorphisms preserve `CoinMoment.extEulerian`. -/
theorem map_extEulerian {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (k : R) (n i : ℕ) :
    f (extEulerian k n i) = extEulerian (f k) n i := by
  rw [extEulerian_def, extEulerian_def, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

/-- Casting an integer extended Eulerian number into any ring $R$. -/
theorem extEulerian_intCast {R : Type*} [Ring R] (k : ℤ) (n i : ℕ) :
    ((extEulerian k n i : ℤ) : R) = extEulerian (k : R) n i := by
  simpa only [eq_intCast] using map_extEulerian (Int.castRingHom R) k n i

/-- Base evaluation $e_{0,0}^k = 1$ in any ring $R$. -/
@[simp, grind =]
theorem extEulerian_zero_zero {R : Type*} [Ring R] (k : R) : extEulerian k 0 0 = 1 := by
  simp [extEulerian_def]

/-- Top boundary vanishing $e_{0,i+1}^k = 0$ in any ring $R$. -/
@[simp, grind =]
theorem extEulerian_zero_succ {R : Type*} [Ring R] (k : R) (i : ℕ) :
    extEulerian k 0 (i + 1) = 0 := by
  simp [extEulerian_def]

/-- Vanishing above the diagonal: $e_{n,i}^k = 0$ in any ring $R$ whenever $n < i$. -/
@[grind <=]
theorem extEulerian_eq_zero_of_lt {R : Type*} [Ring R] (k : R) {n i : ℕ} (h : n < i) :
    extEulerian k n i = 0 := by
  rw [extEulerian_def, extEulerianPoly_eq_zero_of_lt h, Polynomial.eval₂_zero]

/-- Left boundary recurrence $e_{n+1,0}^k = (k + 1) e_{n,0}^k$ in any ring $R$. -/
@[simp, grind =]
theorem extEulerian_succ_zero {R : Type*} [Ring R] (k : R) (n : ℕ) :
    extEulerian k (n + 1) 0 = (k + 1) * extEulerian k n 0 := by
  rw [extEulerian_def, extEulerianPoly_succ_zero, ← evalIntHom_apply, map_mul, map_add, map_one,
    evalIntHom_apply, evalIntHom_apply, Polynomial.eval₂_X, extEulerian_def]

/-- Recurrence for `CoinMoment.extEulerian` on $i \le n$ in any ring $R$:
$e_{n+1,i+1}^k = (k + i + 2) e_{n,i+1}^k + (n - i - k) e_{n,i}^k$. -/
@[simp]
theorem extEulerian_succ_succ {R : Type*} [Ring R] (k : R) {n i : ℕ} (hi : i ≤ n) :
    extEulerian k (n + 1) (i + 1) =
      (k + (i : R) + 2) * extEulerian k n (i + 1) +
        ((n : R) - (i : R) - k) * extEulerian k n i := by
  rw [extEulerian_def, extEulerianPoly_succ_succ hi, ← evalIntHom_apply, map_add, map_mul,
    map_mul, map_add, map_sub]
  simp only [evalIntHom_apply, Polynomial.eval₂_X, Polynomial.eval₂_C]
  simp only [eq_intCast]
  push_cast
  rw [extEulerian_def, extEulerian_def, add_assoc]

/-- Specialization $k = 0$: for $(n, i) \ne (0, 0)$ in any ring $R$, $e_{n,i}^0 = e_{n,i+1}$. -/
theorem extEulerian_zero_eq_eulerianNum {R : Type*} [Ring R] {n i : ℕ} (hni : n ≠ 0 ∨ i ≠ 0) :
    extEulerian (0 : R) n i = (eulerianNum n (i + 1) : R) := by
  induction n generalizing i with
  | zero =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hni.resolve_left (by omega))
    simp
  | succ n ih =>
    cases i with
    | zero =>
      cases n with
      | zero => simp
      | succ m =>
        rw [extEulerian_succ_zero, zero_add, one_mul, ih (Or.inl (Nat.succ_ne_zero m)),
          eulerianNum_succ_succ (m + 1) 0, eulerianNum_succ_zero, mul_zero, add_zero, zero_add,
          one_mul]
    | succ j =>
      by_cases hj : j ≤ n
      · rw [extEulerian_succ_succ (0 : R) hj, zero_add, sub_zero, eulerianNum_succ_succ]
        rcases eq_or_ne n 0 with rfl | hn0
        · have hj0 : j = 0 := by omega
          subst hj0
          simp
        · rw [ih (Or.inr (Nat.succ_ne_zero j)), ih (Or.inl hn0), Nat.succ_sub_succ, Nat.cast_add,
            Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_sub hj,
            show j + 1 + 1 = 1 + (j + 1) by omega, add_assoc (j : R) 1 1, one_add_one_eq_two]
      · have hlt : n + 1 < j + 1 := by omega
        rw [extEulerian_eq_zero_of_lt (0 : R) hlt,
          eulerianNum_eq_zero_of_lt (Nat.lt_succ_of_lt hlt), Nat.cast_zero]

/-- Sharpness witness for `CoinMoment.extEulerian_zero_eq_eulerianNum`: at $(n, i) = (0, 0)$,
$e_{0,0}^0 = 1 \ne 0 = e_{0,1}$. -/
theorem extEulerian_zero_zero_ne_eulerianNum :
    extEulerian (0 : ℤ) 0 0 ≠ (eulerianNum 0 1 : ℤ) := by
  simp

/-- Right boundary evaluation $e_{n,0}^k = (1 + k)^n$ in any ring $R$. -/
theorem extEulerian_right_zero {R : Type*} [Ring R] (k : R) (n : ℕ) :
    extEulerian k n 0 = (1 + k) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [extEulerian_succ_zero, ih, add_comm k 1, pow_succ']

/-- Diagonal evaluation $e_{i,i}^k = (-1)^i k^i$ in any ring $R$. -/
theorem extEulerian_diag {R : Type*} [Ring R] (k : R) (i : ℕ) :
    extEulerian k i i = (-1 : R) ^ i * k ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hcomm : k * (-1 : R) ^ i = (-1 : R) ^ i * k :=
      ((Commute.one_left k).neg_left.pow_left i).symm.eq
    rw [extEulerian_succ_succ k (le_refl i), extEulerian_eq_zero_of_lt k (Nat.lt_succ_self i),
      mul_zero, zero_add, sub_self, zero_sub, ih, neg_mul, ← mul_assoc, hcomm, mul_assoc,
      ← pow_succ', ← neg_one_mul, ← mul_assoc, ← pow_succ']

/-- Degree upper bound: $\deg(e_{n,i}^X) \le n$ for all $n, i \in \mathbb{N}$. -/
theorem natDegree_extEulerianPoly_le (n i : ℕ) : (extEulerianPoly n i).natDegree ≤ n := by
  induction n generalizing i with
  | zero => cases i <;> simp
  | succ n ih =>
    cases i with
    | zero =>
      rw [extEulerianPoly_succ_zero]
      refine (Polynomial.natDegree_mul_le).trans ?_
      have hX : (Polynomial.X + 1 : ℤ[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (by simp)
      have ih0 := ih 0
      omega
    | succ j =>
      by_cases hj : j ≤ n
      · rw [extEulerianPoly_succ_succ hj]
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine (Polynomial.natDegree_mul_le).trans ?_
          have h1 : (Polynomial.X + Polynomial.C ((j + 2 : ℕ) : ℤ)).natDegree ≤ 1 :=
            (Polynomial.natDegree_add_le _ _).trans
              (by simp only [Polynomial.natDegree_X, Polynomial.natDegree_C]; omega)
          have ih1 := ih (j + 1)
          omega
        · refine (Polynomial.natDegree_mul_le).trans ?_
          have h2 : (Polynomial.C ((n : ℤ) - j) - Polynomial.X).natDegree ≤ 1 :=
            (Polynomial.natDegree_sub_le _ _).trans
              (by simp only [Polynomial.natDegree_X, Polynomial.natDegree_C]; omega)
          have ih2 := ih j
          omega
      · rw [extEulerianPoly_eq_zero_of_lt (by omega : n + 1 < j + 1)]
        simp

/-- Leading degree-$n$ coefficient of $e_{n,i}^X$: $[X^n] e_{n,i}^X = (-1)^i \binom{n}{i}$. -/
theorem coeff_extEulerianPoly_top (n i : ℕ) :
    (extEulerianPoly n i).coeff n = (-1 : ℤ) ^ i * (n.choose i : ℤ) := by
  induction n generalizing i with
  | zero => cases i <;> simp
  | succ n ih =>
    cases i with
    | zero =>
      rw [extEulerianPoly_succ_zero, add_mul, one_mul, Polynomial.coeff_add,
        Polynomial.coeff_X_mul, ih 0,
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (natDegree_extEulerianPoly_le n 0) (Nat.lt_succ_self n))]
      simp
    | succ j =>
      by_cases hj : j ≤ n
      · rw [extEulerianPoly_succ_succ hj, Polynomial.coeff_add, add_mul, sub_mul,
          Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
          Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
        have htop1 : (extEulerianPoly n (j + 1)).coeff (n + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (natDegree_extEulerianPoly_le n (j + 1)) (Nat.lt_succ_self n))
        have htop2 : (extEulerianPoly n j).coeff (n + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (natDegree_extEulerianPoly_le n j) (Nat.lt_succ_self n))
        rw [htop1, htop2, ih (j + 1), ih j, mul_zero, add_zero, mul_zero, zero_sub,
          Nat.choose_succ_succ, Nat.cast_add, pow_succ (-1 : ℤ) j]
        ring
      · have hlt : n + 1 < j + 1 := by omega
        rw [extEulerianPoly_eq_zero_of_lt hlt, Polynomial.coeff_zero,
          Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]

/-- Exact degree: for $i \le n$, $\deg(e_{n,i}^X) = n$. -/
theorem natDegree_extEulerianPoly {n i : ℕ} (hi : i ≤ n) :
    (extEulerianPoly n i).natDegree = n := by
  refine le_antisymm (natDegree_extEulerianPoly_le n i) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [coeff_extEulerianPoly_top]
  exact mul_ne_zero (pow_ne_zero i (by norm_num)) (Int.natCast_ne_zero.mpr (Nat.choose_pos hi).ne')

/-- Table 2 evaluations of `CoinMoment.extEulerianPoly` for $n = 0, 1, 2$. -/
theorem extEulerianPoly_table_zero_to_two :
    extEulerianPoly 0 0 = 1 ∧
    extEulerianPoly 1 0 = 1 + Polynomial.X ∧
    extEulerianPoly 1 1 = -Polynomial.X ∧
    extEulerianPoly 2 0 = (1 + Polynomial.X) ^ 2 ∧
    extEulerianPoly 2 1 = 1 - 2 * Polynomial.X - 2 * Polynomial.X ^ 2 ∧
    extEulerianPoly 2 2 = Polynomial.X ^ 2 := by
  simp only [extEulerianPoly_succ_succ (by omega : 0 ≤ 1),
    extEulerianPoly_succ_succ (by omega : 1 ≤ 1),
    extEulerianPoly_succ_succ (by omega : 0 ≤ 0),
    extEulerianPoly_succ_zero, extEulerianPoly_zero_succ, extEulerianPoly_zero_zero,
    extEulerianPoly_eq_zero_of_lt (by omega : 1 < 2), eq_intCast]
  norm_num
  repeat' constructor
  all_goals ring

/-- Table 2 evaluations of `CoinMoment.extEulerianPoly` for $n = 3$. -/
theorem extEulerianPoly_table_three :
    extEulerianPoly 3 0 = (1 + Polynomial.X) ^ 3 ∧
    extEulerianPoly 3 1 = 4 - 6 * Polynomial.X ^ 2 - 3 * Polynomial.X ^ 3 ∧
    extEulerianPoly 3 2 = 1 - 3 * Polynomial.X + 3 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 ∧
    extEulerianPoly 3 3 = -Polynomial.X ^ 3 := by
  have h2 := extEulerianPoly_table_zero_to_two
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [extEulerianPoly_succ_zero, h2.2.2.2.1]; ring
  · rw [extEulerianPoly_succ_succ (by omega : 0 ≤ 2), h2.2.2.2.2.1, h2.2.2.2.1]
    simp only [eq_intCast]; norm_num; ring
  · rw [extEulerianPoly_succ_succ (by omega : 1 ≤ 2), h2.2.2.2.2.2, h2.2.2.2.2.1]
    simp only [eq_intCast]; norm_num; ring
  · rw [extEulerianPoly_succ_succ (by omega : 2 ≤ 2), extEulerianPoly_eq_zero_of_lt (by omega),
      mul_zero, zero_add, h2.2.2.2.2.2]
    simp only [eq_intCast]; norm_num; ring

/-- Table 2 evaluations of `CoinMoment.extEulerianPoly` for $n = 4$. -/
theorem extEulerianPoly_table_four :
    extEulerianPoly 4 0 = (1 + Polynomial.X) ^ 4 ∧
    extEulerianPoly 4 1 = 11 + 12 * Polynomial.X - 6 * Polynomial.X ^ 2 -
      12 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 4 ∧
    extEulerianPoly 4 2 = 11 - 12 * Polynomial.X - 6 * Polynomial.X ^ 2 +
      12 * Polynomial.X ^ 3 + 6 * Polynomial.X ^ 4 ∧
    extEulerianPoly 4 3 = 1 - 4 * Polynomial.X + 6 * Polynomial.X ^ 2 -
      4 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 4 ∧
    extEulerianPoly 4 4 = Polynomial.X ^ 4 := by
  have h3 := extEulerianPoly_table_three
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [extEulerianPoly_succ_zero, h3.1]; ring
  · rw [extEulerianPoly_succ_succ (by omega : 0 ≤ 3), h3.2.1, h3.1]
    simp only [eq_intCast]; norm_num; ring
  · rw [extEulerianPoly_succ_succ (by omega : 1 ≤ 3), h3.2.2.1, h3.2.1]
    simp only [eq_intCast]; norm_num; ring
  · rw [extEulerianPoly_succ_succ (by omega : 2 ≤ 3), h3.2.2.2, h3.2.2.1]
    simp only [eq_intCast]; norm_num; ring
  · rw [extEulerianPoly_succ_succ (by omega : 3 ≤ 3), extEulerianPoly_eq_zero_of_lt (by omega),
      mul_zero, zero_add, h3.2.2.2]
    simp only [eq_intCast]; norm_num; ring

/-! ### 3. Proposition `prop:Carlitz`: finite power-exponential sums -/

private lemma extEulerian_succ_succ_uncond {R : Type*} [Ring R] (k : R) (n i : ℕ) :
    extEulerian k (n + 1) (i + 1) =
      (k + (i : R) + 2) * extEulerian k n (i + 1) +
        ((n : R) - (i : R) - k) * extEulerian k n i := by
  by_cases hi : i ≤ n
  · exact extEulerian_succ_succ k hi
  · rw [extEulerian_eq_zero_of_lt k (by omega : n + 1 < i + 1),
      extEulerian_eq_zero_of_lt k (by omega : n < i + 1),
      extEulerian_eq_zero_of_lt k (by omega : n < i), mul_zero, mul_zero, add_zero]

private lemma X_mul_derivative_sum_pow (n k : ℕ) :
    Polynomial.X * Polynomial.derivative
        (∑ d ∈ Finset.range (k + 1), (d : ℤ[X]) ^ n * Polynomial.X ^ d) =
      ∑ d ∈ Finset.range (k + 1), (d : ℤ[X]) ^ (n + 1) * Polynomial.X ^ d := by
  rw [Polynomial.derivative_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  cases d with
  | zero => simp
  | succ m =>
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_natCast,
      mul_zero, zero_mul, zero_add, Polynomial.derivative_X_pow, Polynomial.C_eq_natCast]
    push_cast
    ring

private lemma carlitz_rhs_step_left (n : ℕ) :
    (1 - Polynomial.X) * Polynomial.X * Polynomial.derivative
        (∑ i ∈ Finset.range (n + 1), (eulerianNum n i : ℤ[X]) * Polynomial.X ^ i) +
      (((n : ℤ[X]) + 1) * Polynomial.X) *
        (∑ i ∈ Finset.range (n + 1), (eulerianNum n i : ℤ[X]) * Polynomial.X ^ i) =
      ∑ i ∈ Finset.range (n + 2), (eulerianNum (n + 1) i : ℤ[X]) * Polynomial.X ^ i := by
  rw [Polynomial.derivative_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hterm :
      ∑ i ∈ Finset.range (n + 1),
          ((1 - Polynomial.X) * Polynomial.X *
              Polynomial.derivative ((eulerianNum n i : ℤ[X]) * Polynomial.X ^ i) +
            ((n : ℤ[X]) + 1) * Polynomial.X * ((eulerianNum n i : ℤ[X]) * Polynomial.X ^ i)) =
        (∑ i ∈ Finset.range (n + 1),
            (i : ℤ[X]) * (eulerianNum n i : ℤ[X]) * Polynomial.X ^ i) +
          ∑ i ∈ Finset.range (n + 1),
            ((n : ℤ[X]) + 1 - (i : ℤ[X])) * (eulerianNum n i : ℤ[X]) * Polynomial.X ^ (i + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases i with
    | zero => simp; ring
    | succ m =>
      rw [Polynomial.derivative_mul, Polynomial.derivative_natCast, zero_mul, zero_add,
        Polynomial.derivative_X_pow, Polynomial.C_eq_natCast]
      push_cast
      ring
  have h1 :
      ∑ i ∈ Finset.range (n + 1), (i : ℤ[X]) * (eulerianNum n i : ℤ[X]) * Polynomial.X ^ i =
        ∑ i ∈ Finset.range (n + 2), (i : ℤ[X]) * (eulerianNum n i : ℤ[X]) * Polynomial.X ^ i := by
    rw [Finset.sum_range_succ (n := n + 1), eulerianNum_eq_zero_of_lt (Nat.lt_succ_self n),
      Nat.cast_zero, mul_zero, zero_mul, add_zero]
  have h2 :
      ∑ i ∈ Finset.range (n + 1),
          ((n : ℤ[X]) + 1 - (i : ℤ[X])) * (eulerianNum n i : ℤ[X]) * Polynomial.X ^ (i + 1) =
        ∑ i ∈ Finset.range (n + 2),
          if i = 0 then (0 : ℤ[X])
          else ((n : ℤ[X]) + 1 - ((i - 1 : ℕ) : ℤ[X])) *
            (eulerianNum n (i - 1) : ℤ[X]) * Polynomial.X ^ i := by
    rw [Finset.sum_range_succ' (n := n + 1), ite_eq_left rfl, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  rw [hterm, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases i with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, eulerianNum_succ_succ,
      Nat.cast_add, Nat.cast_mul]
    by_cases hm : m ≤ n + 1
    · rw [Nat.cast_sub hm]; push_cast; ring
    · rw [eulerianNum_eq_zero_of_lt (by omega : n < m), Nat.cast_zero, mul_zero, zero_mul,
        add_zero, mul_zero, add_zero]

private lemma carlitz_rhs_step_right (n k : ℕ) :
    (1 - Polynomial.X) * Polynomial.X * Polynomial.derivative
        (∑ i ∈ Finset.range (n + 1),
          Polynomial.C (extEulerian (k : ℤ) n i) * Polynomial.X ^ (k + i + 1)) +
      (((n : ℤ[X]) + 1) * Polynomial.X) *
        (∑ i ∈ Finset.range (n + 1),
          Polynomial.C (extEulerian (k : ℤ) n i) * Polynomial.X ^ (k + i + 1)) =
      ∑ i ∈ Finset.range (n + 2),
        Polynomial.C (extEulerian (k : ℤ) (n + 1) i) * Polynomial.X ^ (k + i + 1) := by
  rw [Polynomial.derivative_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hterm :
      ∑ i ∈ Finset.range (n + 1),
          ((1 - Polynomial.X) * Polynomial.X *
              Polynomial.derivative
                (Polynomial.C (extEulerian (k : ℤ) n i) * Polynomial.X ^ (k + i + 1)) +
            ((n : ℤ[X]) + 1) * Polynomial.X *
              (Polynomial.C (extEulerian (k : ℤ) n i) * Polynomial.X ^ (k + i + 1))) =
        (∑ i ∈ Finset.range (n + 1),
            ((k : ℤ[X]) + (i : ℤ[X]) + 1) * Polynomial.C (extEulerian (k : ℤ) n i) *
              Polynomial.X ^ (k + i + 1)) +
          ∑ i ∈ Finset.range (n + 1),
            ((n : ℤ[X]) - (i : ℤ[X]) - (k : ℤ[X])) * Polynomial.C (extEulerian (k : ℤ) n i) *
              Polynomial.X ^ (k + (i + 1) + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X_pow, Polynomial.C_eq_natCast]
    push_cast
    ring
  have h1 :
      ∑ i ∈ Finset.range (n + 1),
          ((k : ℤ[X]) + (i : ℤ[X]) + 1) * Polynomial.C (extEulerian (k : ℤ) n i) *
            Polynomial.X ^ (k + i + 1) =
        ∑ i ∈ Finset.range (n + 2),
          ((k : ℤ[X]) + (i : ℤ[X]) + 1) * Polynomial.C (extEulerian (k : ℤ) n i) *
            Polynomial.X ^ (k + i + 1) := by
    rw [Finset.sum_range_succ (n := n + 1),
      extEulerian_eq_zero_of_lt (k : ℤ) (Nat.lt_succ_self n), map_zero, mul_zero, zero_mul,
      add_zero]
  have h2 :
      ∑ i ∈ Finset.range (n + 1),
          ((n : ℤ[X]) - (i : ℤ[X]) - (k : ℤ[X])) * Polynomial.C (extEulerian (k : ℤ) n i) *
            Polynomial.X ^ (k + (i + 1) + 1) =
        ∑ i ∈ Finset.range (n + 2),
          if i = 0 then (0 : ℤ[X])
          else ((n : ℤ[X]) - ((i - 1 : ℕ) : ℤ[X]) - (k : ℤ[X])) *
            Polynomial.C (extEulerian (k : ℤ) n (i - 1)) * Polynomial.X ^ (k + i + 1) := by
    rw [Finset.sum_range_succ' (n := n + 1), ite_eq_left rfl, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  rw [hterm, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases i with
  | zero =>
    simp only [Nat.cast_zero, add_zero, ↓reduceIte, extEulerian_succ_zero, map_mul, map_add,
      map_one, eq_intCast, Int.cast_natCast]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, extEulerian_succ_succ_uncond,
      map_add, map_mul, map_sub, eq_intCast]
    push_cast
    ring

private lemma one_sub_X_mul_geom_sum_poly (k : ℕ) :
    (1 - (Polynomial.X : ℤ[X])) * ∑ d ∈ Finset.range (k + 1), (Polynomial.X : ℤ[X]) ^ d =
      1 - (Polynomial.X : ℤ[X]) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma sum_range_pow_mul_one_sub_poly_eq (n k : ℕ) :
    (1 - Polynomial.X) ^ (n + 1) *
        ∑ d ∈ Finset.range (k + 1), (d : ℤ[X]) ^ n * Polynomial.X ^ d =
      ∑ i ∈ Finset.range (n + 1),
        ((eulerianNum n i : ℤ[X]) * Polynomial.X ^ i -
          Polynomial.C (extEulerian (k : ℤ) n i) * Polynomial.X ^ (k + i + 1)) := by
  induction n with
  | zero =>
    simpa only [zero_add, pow_one, pow_zero, one_mul, Finset.sum_range_one, eulerianNum_zero_zero,
      Nat.cast_one, extEulerian_zero_zero, map_one, add_zero] using one_sub_X_mul_geom_sum_poly k
  | succ n ih =>
    have hder :
        (1 - Polynomial.X) ^ (n + 2) *
            ∑ d ∈ Finset.range (k + 1), (d : ℤ[X]) ^ (n + 1) * Polynomial.X ^ d =
          (1 - Polynomial.X) * Polynomial.X *
              Polynomial.derivative
                ((1 - Polynomial.X) ^ (n + 1) *
                  ∑ d ∈ Finset.range (k + 1), (d : ℤ[X]) ^ n * Polynomial.X ^ d) +
            (((n : ℤ[X]) + 1) * Polynomial.X) *
              ((1 - Polynomial.X) ^ (n + 1) *
                ∑ d ∈ Finset.range (k + 1), (d : ℤ[X]) ^ n * Polynomial.X ^ d) := by
      rw [← X_mul_derivative_sum_pow n k, Polynomial.derivative_mul, Polynomial.derivative_pow,
        show Polynomial.derivative (1 - Polynomial.X) = (-1 : ℤ[X]) by simp,
        Polynomial.C_eq_natCast]
      push_cast
      ring
    rw [hder, ih, Finset.sum_sub_distrib, Polynomial.derivative_sub, mul_sub, mul_sub,
      sub_add_sub_comm, carlitz_rhs_step_left, carlitz_rhs_step_right, Finset.sum_sub_distrib]

/-- Cleared-denominator finite power-exponential sum identity over any commutative ring $R$:
$(1 - x)^{n+1} \sum_{d=0}^k d^n x^d = \sum_{i=0}^n (e_{n,i} x^i - e_{n,i}^k x^{k+i+1})$. -/
theorem sum_range_pow_mul_one_sub_eq {R : Type*} [CommRing R] (x : R) (n k : ℕ) :
    (1 - x) ^ (n + 1) * ∑ d ∈ Finset.range (k + 1), (d : R) ^ n * x ^ d =
      ∑ i ∈ Finset.range (n + 1),
        ((eulerianNum n i : R) * x ^ i - extEulerian (k : R) n i * x ^ (k + i + 1)) := by
  have h := congr_arg (evalIntHom x) (sum_range_pow_mul_one_sub_poly_eq n k)
  simp only [map_mul, map_pow, map_sub, map_one, map_sum, map_natCast, evalIntHom_apply,
    Polynomial.eval₂_X, Polynomial.eval₂_C] at h
  simp only [eq_intCast, extEulerian_intCast, Int.cast_natCast] at h
  exact h

/-- Field form of the finite power-exponential sum identity for $x \ne 1$:
$\sum_{d=0}^k d^n x^d = \sum_{i=0}^n \frac{e_{n,i} x^i - e_{n,i}^k x^{k+i+1}}{(1 - x)^{n+1}}$. -/
theorem sum_range_pow_mul_eq {K : Type*} [Field K] {x : K} (hx : x ≠ 1) (n k : ℕ) :
    ∑ d ∈ Finset.range (k + 1), (d : K) ^ n * x ^ d =
      ∑ i ∈ Finset.range (n + 1),
        ((eulerianNum n i : K) * x ^ i - extEulerian (k : K) n i * x ^ (k + i + 1)) /
          (1 - x) ^ (n + 1) := by
  have hne : (1 - x) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (sub_ne_zero.mpr hx.symm)
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [eq_mul_inv_iff_mul_eq₀ hne, mul_comm]
  exact sum_range_pow_mul_one_sub_eq x n k

/-! ### 4. Carlitz identity and tail series (`|x| < 1`) -/

/-- **Carlitz's identity**: for $|x| < 1$ and $n \in \mathbb{N}$,
$\sum_{d=0}^\infty d^n x^d = \sum_{i=0}^n \frac{e_{n,i} x^i}{(1 - x)^{n+1}}$. -/
theorem hasSum_pow_mul_carlitz {n : ℕ} {x : ℝ} (hx : |x| < 1) :
    HasSum (fun d : ℕ ↦ (d : ℝ) ^ n * x ^ d)
      ((∑ i ∈ Finset.range (n + 1), (eulerianNum n i : ℝ) * x ^ i) / (1 - x) ^ (n + 1)) := by
  have hs : Summable (fun d : ℕ ↦ ‖(d : ℝ) ^ n * x ^ d‖) := by
    simpa only [Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast] using
      summable_norm_pow_mul_geometric_of_norm_lt_one n (r := x) hx
  rw [hasSum_iff_tendsto_nat_of_summable_norm hs, ← Filter.tendsto_add_atTop_iff_nat 1]
  have hx1 : x ≠ 1 := by linarith [(abs_lt.mp hx).2]
  have hrew :
      (fun k : ℕ ↦ ∑ d ∈ Finset.range (k + 1), (d : ℝ) ^ n * x ^ d) =
        fun k : ℕ ↦
          (∑ i ∈ Finset.range (n + 1), (eulerianNum n i : ℝ) * x ^ i) / (1 - x) ^ (n + 1) -
            (∑ i ∈ Finset.range (n + 1), extEulerian (k : ℝ) n i * x ^ (k + i + 1)) /
              (1 - x) ^ (n + 1) := by
    ext k
    rw [sum_range_pow_mul_eq hx1 n k]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, sub_mul]
  rw [hrew]
  have htail :
      Filter.Tendsto
        (fun k : ℕ ↦
          (∑ i ∈ Finset.range (n + 1), extEulerian (k : ℝ) n i * x ^ (k + i + 1)) /
            (1 - x) ^ (n + 1))
        Filter.atTop (𝓝 0) := by
    have hnum :
        Filter.Tendsto
          (fun k : ℕ ↦ ∑ i ∈ Finset.range (n + 1), extEulerian (k : ℝ) n i * x ^ (k + i + 1))
          Filter.atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _ ∈ Finset.range (n + 1), (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_finsetSum _ fun i _ ↦ ?_
      have hdeg : (extEulerianPoly n i).natDegree < n + 1 :=
        Nat.lt_succ_of_le (natDegree_extEulerianPoly_le n i)
      have hpoly :
          (fun k : ℕ ↦ extEulerian (k : ℝ) n i * x ^ (k + i + 1)) =
            fun k : ℕ ↦
              ∑ l ∈ Finset.range (n + 1),
                (((extEulerianPoly n i).coeff l : ℝ) * x ^ (i + 1)) *
                  ((k : ℝ) ^ l * x ^ k) := by
        ext k
        rw [extEulerian_def, Polynomial.eval₂_eq_sum_range' (Int.castRingHom ℝ) hdeg (k : ℝ),
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [eq_intCast]
        rw [show k + i + 1 = (i + 1) + k by omega, pow_add]
        ring
      rw [hpoly]
      have h0' : (0 : ℝ) = ∑ _ ∈ Finset.range (n + 1), (0 : ℝ) := by simp
      rw [h0']
      refine tendsto_finsetSum _ fun l _ ↦ ?_
      simpa only [mul_zero] using
        (tendsto_pow_const_mul_const_pow_of_abs_lt_one l hx).const_mul
          (((extEulerianPoly n i).coeff l : ℝ) * x ^ (i + 1))
    simpa only [zero_div] using hnum.div_const ((1 - x) ^ (n + 1))
  simpa only [sub_zero] using tendsto_const_nhds.sub htail

/-- Tail series identity for $|x| < 1$ and $n, k \in \mathbb{N}$:
$\sum_{d=k+1}^\infty d^n x^d = \sum_{i=0}^n \frac{e_{n,i}^k x^{k+i+1}}{(1 - x)^{n+1}}$. -/
theorem hasSum_pow_mul_Ici_succ {n k : ℕ} {x : ℝ} (hx : |x| < 1) :
    HasSum (fun d : ℕ ↦ ((k + 1 + d : ℕ) : ℝ) ^ n * x ^ (k + 1 + d))
      ((∑ i ∈ Finset.range (n + 1), extEulerian (k : ℝ) n i * x ^ (k + i + 1)) /
        (1 - x) ^ (n + 1)) := by
  have hx1 : x ≠ 1 := by linarith [(abs_lt.mp hx).2]
  have hshift :
      (fun d : ℕ ↦ ((k + 1 + d : ℕ) : ℝ) ^ n * x ^ (k + 1 + d)) =
        fun d : ℕ ↦ ((d + (k + 1) : ℕ) : ℝ) ^ n * x ^ (d + (k + 1)) := by
    ext d
    rw [Nat.add_comm (k + 1) d]
  have hval :
      (∑ i ∈ Finset.range (n + 1), extEulerian (k : ℝ) n i * x ^ (k + i + 1)) /
          (1 - x) ^ (n + 1) =
        (∑ i ∈ Finset.range (n + 1), (eulerianNum n i : ℝ) * x ^ i) / (1 - x) ^ (n + 1) -
          ∑ d ∈ Finset.range (k + 1), (d : ℝ) ^ n * x ^ d := by
    rw [sum_range_pow_mul_eq hx1 n k]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, sub_mul]
    ring
  rw [hshift, hval]
  exact (hasSum_nat_add_iff' (k + 1)).mpr (hasSum_pow_mul_carlitz hx)

/-! ### 5. Explicit alternating-sum formula and Worpitzky identity -/

private lemma extEulerian_mul_powerSeries_eq (n k : ℕ) :
    (1 - PowerSeries.X : PowerSeries ℤ) ^ (n + 1) *
        (PowerSeries.X ^ (k + 1) *
          PowerSeries.mk (fun d : ℕ ↦ ((k + 1 + d : ℕ) : ℤ) ^ n)) =
      ∑ i ∈ Finset.range (n + 1),
        PowerSeries.C (extEulerian (k : ℤ) n i) * PowerSeries.X ^ (k + i + 1) := by
  set F : PowerSeries ℤ := PowerSeries.mk (fun r : ℕ ↦ (r : ℤ) ^ n)
  set F_le : PowerSeries ℤ :=
    ∑ d ∈ Finset.range (k + 1), PowerSeries.C ((d : ℤ) ^ n) * PowerSeries.X ^ d
  set F_gt : PowerSeries ℤ :=
    PowerSeries.X ^ (k + 1) * PowerSeries.mk (fun d : ℕ ↦ ((k + 1 + d : ℕ) : ℤ) ^ n)
  have hsplit : F_le + F_gt = F := by
    ext m
    rw [map_add, map_sum, PowerSeries.coeff_mk]
    simp only [F_gt, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      mul_ite, mul_one, mul_zero, PowerSeries.coeff_X_pow_mul']
    change (∑ x ∈ Finset.range (k + 1), if m = x then (x : ℤ) ^ n else 0) + _ = (m : ℤ) ^ n
    simp only [Finset.sum_ite_eq, Finset.mem_range]
    by_cases hm : m < k + 1
    · rw [ite_eq_left hm, ite_eq_right (by omega : ¬ k + 1 ≤ m), add_zero]
    · rw [ite_eq_right hm, ite_eq_left (by omega : k + 1 ≤ m), zero_add, PowerSeries.coeff_mk,
        show k + 1 + (m - (k + 1)) = m by omega]
  have hfull :
      (1 - PowerSeries.X : PowerSeries ℤ) ^ (n + 1) * F =
        ∑ i ∈ Finset.range (n + 1), PowerSeries.C (eulerianNum n i : ℤ) * PowerSeries.X ^ i := by
    cases n with
    | zero =>
      have h1 : (1 - PowerSeries.X : PowerSeries ℤ) * F = 1 := by
        ext r
        cases r with
        | zero => simp [F, sub_mul]
        | succ m =>
          simp [F, sub_mul, PowerSeries.coeff_succ_X_mul]
      rw [zero_add, pow_one, h1, Finset.sum_range_one, eulerianNum_zero_zero, Nat.cast_one,
        map_one, pow_zero, mul_one]
    | succ m =>
      have hps := PowerSeries.one_sub_X_pow_mul_sum_pow ℤ (Nat.succ_pos m)
      have hF : F = PowerSeries.mk (fun r : ℕ ↦ (r : ℤ) ^ (m + 1)) := rfl
      rw [hF, hps]
      ext r
      rw [map_sum]
      simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_range]
      cases r with
      | zero => simp
      | succ j =>
        rw [PowerSeries.coeff_succ_X_mul, Polynomial.coeff_coe,
          Polynomial.coeff_hirzebruchEulerianPoly]
        split_ifs with hj hmem
        · rw [← eulerianNum_succ_succ_eq_eulerianNumber]
        · omega
        · omega
        · rfl
  have hle :
      (1 - PowerSeries.X : PowerSeries ℤ) ^ (n + 1) * F_le =
        ∑ i ∈ Finset.range (n + 1),
          (PowerSeries.C (eulerianNum n i : ℤ) * PowerSeries.X ^ i -
            PowerSeries.C (extEulerian (k : ℤ) n i) * PowerSeries.X ^ (k + i + 1)) := by
    have hraw := sum_range_pow_mul_one_sub_eq (PowerSeries.X : PowerSeries ℤ) n k
    have hL :
        (∑ d ∈ Finset.range (k + 1), (d : PowerSeries ℤ) ^ n * PowerSeries.X ^ d) = F_le := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← map_natCast (PowerSeries.C (R := ℤ)), ← map_pow (PowerSeries.C (R := ℤ))]
    have hR :
        (∑ i ∈ Finset.range (n + 1),
            ((eulerianNum n i : PowerSeries ℤ) * PowerSeries.X ^ i -
              extEulerian (k : PowerSeries ℤ) n i * PowerSeries.X ^ (k + i + 1))) =
          ∑ i ∈ Finset.range (n + 1),
            (PowerSeries.C (eulerianNum n i : ℤ) * PowerSeries.X ^ i -
              PowerSeries.C (extEulerian (k : ℤ) n i) * PowerSeries.X ^ (k + i + 1)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← map_natCast (PowerSeries.C (R := ℤ)) (eulerianNum n i),
        ← map_natCast (PowerSeries.C (R := ℤ)) k,
        ← map_extEulerian (PowerSeries.C (R := ℤ)) (k : ℤ) n i]
    rw [← hL, ← hR]
    exact hraw
  have hsub :
      (1 - PowerSeries.X : PowerSeries ℤ) ^ (n + 1) * F_gt =
        (1 - PowerSeries.X : PowerSeries ℤ) ^ (n + 1) * F -
          (1 - PowerSeries.X : PowerSeries ℤ) ^ (n + 1) * F_le := by
    rw [← hsplit, mul_add, add_sub_cancel_left]
  rw [hsub, hfull, hle, Finset.sum_sub_distrib, sub_sub_cancel]

private lemma coeff_one_sub_X_pow_int (n j : ℕ) :
    PowerSeries.coeff j ((1 - PowerSeries.X : PowerSeries ℤ) ^ n) =
      (-1 : ℤ) ^ j * (n.choose j : ℤ) := by
  have hcoe : (1 - PowerSeries.X : PowerSeries ℤ) ^ n =
      (((1 - Polynomial.X : ℤ[X]) ^ n : ℤ[X]) : PowerSeries ℤ) := by simp
  rw [hcoe, Polynomial.coeff_coe, sub_eq_add_neg, add_comm, add_pow, Polynomial.finsetSum_coeff]
  have hterm :
      ∑ i ∈ Finset.range (n + 1),
          ((-Polynomial.X) ^ i * (1 : ℤ[X]) ^ (n - i) * (n.choose i : ℤ[X])).coeff j =
        ∑ i ∈ Finset.range (n + 1), if j = i then (-1 : ℤ) ^ i * (n.choose i : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, mul_assoc,
      ← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
      mul_comm (Polynomial.X ^ i), ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
  rw [hterm, Finset.sum_ite_eq]
  split_ifs with hj
  · rfl
  · have hlt : n < j := by simp only [Finset.mem_range, not_lt] at hj; omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]

private lemma extEulerian_natCast_eq_sum_choose (k n i : ℕ) :
    extEulerian (k : ℤ) n i =
      ∑ j ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ j * ((n + 1).choose j : ℤ) * ((k + (i + 1 - j) : ℕ) : ℤ) ^ n := by
  have h := congr_arg (PowerSeries.coeff (k + i + 1)) (extEulerian_mul_powerSeries_eq n k)
  have hlhs :
      PowerSeries.coeff (k + i + 1)
          ((1 - PowerSeries.X : PowerSeries ℤ) ^ (n + 1) *
            (PowerSeries.X ^ (k + 1) *
              PowerSeries.mk (fun d : ℕ ↦ ((k + 1 + d : ℕ) : ℤ) ^ n))) =
        ∑ j ∈ Finset.range (i + 1),
          (-1 : ℤ) ^ j * ((n + 1).choose j : ℤ) * ((k + (i + 1 - j) : ℕ) : ℤ) ^ n := by
    rw [← mul_assoc, mul_comm ((1 - PowerSeries.X : PowerSeries ℤ) ^ (n + 1))
      (PowerSeries.X ^ (k + 1)), mul_assoc, show k + i + 1 = i + (k + 1) by omega,
      PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega : k + 1 ≤ i + (k + 1)),
      Nat.add_sub_cancel, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun j d ↦ PowerSeries.coeff j ((1 - PowerSeries.X : PowerSeries ℤ) ^ (n + 1)) *
          PowerSeries.coeff d (PowerSeries.mk (fun d : ℕ ↦ ((k + 1 + d : ℕ) : ℤ) ^ n)))]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [coeff_one_sub_X_pow_int, PowerSeries.coeff_mk,
      show k + 1 + (i - j) = k + (i + 1 - j) by omega]
  have hrhs :
      PowerSeries.coeff (k + i + 1)
          (∑ m ∈ Finset.range (n + 1),
            PowerSeries.C (extEulerian (k : ℤ) n m) * PowerSeries.X ^ (k + m + 1)) =
        extEulerian (k : ℤ) n i := by
    rw [map_sum]
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
    have hsum :
        (∑ m ∈ Finset.range (n + 1),
            if k + i + 1 = k + m + 1 then extEulerian (k : ℤ) n m else 0) =
          ∑ m ∈ Finset.range (n + 1), if i = m then extEulerian (k : ℤ) n m else 0 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [if_congr (by omega : k + i + 1 = k + m + 1 ↔ i = m) rfl rfl]
    rw [hsum, Finset.sum_ite_eq]
    split_ifs with hin
    · rfl
    · have hlt : n < i := by simp only [Finset.mem_range, not_lt] at hin; omega
      rw [extEulerian_eq_zero_of_lt (k : ℤ) hlt]
  rw [← hlhs, h, hrhs]

private lemma extEulerianPoly_eq_sum_choose (n i : ℕ) :
    extEulerianPoly n i =
      ∑ j ∈ Finset.range (i + 1),
        Polynomial.C ((-1 : ℤ) ^ j * ((n + 1).choose j : ℤ)) *
          (Polynomial.X + Polynomial.C ((i + 1 - j : ℕ) : ℤ)) ^ n := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  refine (Set.infinite_range_of_injective Nat.cast_injective).mono ?_
  rintro _ ⟨k, rfl⟩
  simp only [Set.mem_ofPred_eq, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
  simpa only [← extEulerian_int_eval, Int.cast_natCast, ← Nat.cast_add] using
    extEulerian_natCast_eq_sum_choose k n i

/-- Closed alternating-sum formula for `CoinMoment.extEulerian` in any commutative ring $R$:
$e_{n,i}^k = \sum_{j=0}^i (-1)^j \binom{n+1}{j} (k + i + 1 - j)^n$. -/
theorem extEulerian_eq_sum_choose {R : Type*} [CommRing R] (k : R) (n i : ℕ) :
    extEulerian k n i =
      ∑ j ∈ Finset.range (i + 1),
        (-1 : R) ^ j * ((n + 1).choose j : R) * (k + ((i + 1 - j : ℕ) : R)) ^ n := by
  rw [extEulerian_def, extEulerianPoly_eq_sum_choose, ← evalIntHom_apply]
  simp only [map_sum, map_mul, map_pow, map_add, evalIntHom_apply, Polynomial.eval₂_X,
    Polynomial.eval₂_C]
  simp only [eq_intCast, Int.cast_neg, Int.cast_one, Int.cast_natCast]

/-- Euler's alternating-sum formula for `CoinMoment.eulerianNum`: for $(n, i) \ne (0, 0)$ in any
commutative ring $R$,
$e_{n,i+1} = \sum_{j=0}^i (-1)^j \binom{n+1}{j} (i + 1 - j)^n$. -/
theorem eulerianNum_succ_eq_sum_choose {R : Type*} [CommRing R] {n i : ℕ}
    (hni : n ≠ 0 ∨ i ≠ 0) :
    (eulerianNum n (i + 1) : R) =
      ∑ j ∈ Finset.range (i + 1),
        (-1 : R) ^ j * ((n + 1).choose j : R) * ((i + 1 - j : ℕ) : R) ^ n := by
  rw [← extEulerian_zero_eq_eulerianNum hni, extEulerian_eq_sum_choose]
  simp only [zero_add]

/-! ### 6. Generalized Worpitzky identity -/

private lemma sum_extEulerian_natCast_mul_choose (k n j : ℕ) :
    ∑ i ∈ Finset.range (n + 1), extEulerian (k : ℤ) n i * ((n + j - i).choose n : ℤ) =
      ((k : ℤ) + ((j + 1 : ℕ) : ℤ)) ^ n := by
  have hmul := congr_arg (fun p : PowerSeries ℤ ↦
    (PowerSeries.invOneSubPow ℤ (n + 1) : PowerSeries ℤ) * p) (extEulerian_mul_powerSeries_eq n k)
  have hlhs :
      (PowerSeries.invOneSubPow ℤ (n + 1) : PowerSeries ℤ) *
          ((1 - PowerSeries.X : PowerSeries ℤ) ^ (n + 1) *
            (PowerSeries.X ^ (k + 1) *
              PowerSeries.mk (fun d : ℕ ↦ ((k + 1 + d : ℕ) : ℤ) ^ n))) =
        PowerSeries.X ^ (k + 1) *
          PowerSeries.mk (fun d : ℕ ↦ ((k + 1 + d : ℕ) : ℤ) ^ n) := by
    rw [← mul_assoc, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
      PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one, one_mul]
  have hrhs :
      (PowerSeries.invOneSubPow ℤ (n + 1) : PowerSeries ℤ) *
          ∑ i ∈ Finset.range (n + 1),
            PowerSeries.C (extEulerian (k : ℤ) n i) * PowerSeries.X ^ (k + i + 1) =
        ∑ i ∈ Finset.range (n + 1),
          PowerSeries.C (extEulerian (k : ℤ) n i) *
            (PowerSeries.X ^ (k + i + 1) *
              PowerSeries.mk (fun m : ℕ ↦ ((n + m).choose n : ℤ))) := by
    rw [Finset.mul_sum, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hlhs, hrhs] at hmul
  have hcoeff := congr_arg (PowerSeries.coeff (j + k + 1)) hmul
  have hL :
      PowerSeries.coeff (j + k + 1)
          (PowerSeries.X ^ (k + 1) *
            PowerSeries.mk (fun d : ℕ ↦ ((k + 1 + d : ℕ) : ℤ) ^ n)) =
        ((k : ℤ) + ((j + 1 : ℕ) : ℤ)) ^ n := by
    rw [show j + k + 1 = j + (k + 1) by omega, PowerSeries.coeff_X_pow_mul',
      ite_eq_left (by omega : k + 1 ≤ j + (k + 1)), Nat.add_sub_cancel, PowerSeries.coeff_mk,
      show k + 1 + j = k + (j + 1) by omega]
    push_cast
    rfl
  have hR :
      PowerSeries.coeff (j + k + 1)
          (∑ i ∈ Finset.range (n + 1),
            PowerSeries.C (extEulerian (k : ℤ) n i) *
              (PowerSeries.X ^ (k + i + 1) *
                PowerSeries.mk (fun m : ℕ ↦ ((n + m).choose n : ℤ)))) =
        ∑ i ∈ Finset.range (n + 1), extEulerian (k : ℤ) n i * ((n + j - i).choose n : ℤ) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    by_cases hij : i ≤ j
    · rw [ite_eq_left (by omega : k + i + 1 ≤ j + k + 1), PowerSeries.coeff_mk,
        show n + (j + k + 1 - (k + i + 1)) = n + j - i by omega]
    · rw [ite_eq_right (by omega : ¬ k + i + 1 ≤ j + k + 1),
        Nat.choose_eq_zero_of_lt (by omega : n + j - i < n), Nat.cast_zero, mul_zero]
  rw [← hL, hcoeff, hR]

/-- **Generalized Worpitzky identity** in any commutative ring $R$:
$\sum_{i=0}^n e_{n,i}^k \binom{n + j - i}{n} = (k + j + 1)^n$. -/
theorem sum_extEulerian_mul_choose {R : Type*} [CommRing R] (k : R) (n j : ℕ) :
    ∑ i ∈ Finset.range (n + 1), extEulerian k n i * ((n + j - i).choose n : R) =
      (k + ((j + 1 : ℕ) : R)) ^ n := by
  have hpoly :
      ∑ i ∈ Finset.range (n + 1),
          extEulerianPoly n i * Polynomial.C ((n + j - i).choose n : ℤ) =
        (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℤ)) ^ n := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    refine (Set.infinite_range_of_injective Nat.cast_injective).mono ?_
    rintro _ ⟨k', rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
    simpa only [← extEulerian_int_eval] using sum_extEulerian_natCast_mul_choose k' n j
  have heval := congr_arg (evalIntHom k) hpoly
  simp only [map_sum, map_mul, map_pow, map_add, evalIntHom_apply, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at heval
  simp only [eq_intCast, Int.cast_natCast, ← extEulerian_def] at heval
  exact heval

/-! ### 7. Ordered Bell / Fubini sums and the $c_{n,n}$ boundary discrepancy -/

/-- The infinite series $\sum_{i=0}^\infty i^n / 2^{i+1}$ converges to the ordered Bell (Fubini)
number `Nat.orderedBell n`. -/
theorem hasSum_pow_div_two_succ_eq_orderedBell (n : ℕ) :
    HasSum (fun i : ℕ ↦ (i : ℝ) ^ n / 2 ^ (i + 1)) (Nat.orderedBell n) := by
  have h := (hasSum_pow_mul_geometric_of_norm_lt_one n (r := (1 / 2 : ℝ))
    (by norm_num)).div_const (2 : ℝ)
  have hrewL :
      (fun i : ℕ ↦ (i : ℝ) ^ n * (1 / 2 : ℝ) ^ i / 2) =
        fun i : ℕ ↦ (i : ℝ) ^ n / 2 ^ (i + 1) := by
    ext i
    rw [one_div, inv_pow, pow_succ]
    ring
  have hrewR :
      (∑ j ∈ Finset.range (n + 1),
          (n.stirlingSecond j : ℝ) * (j.factorial : ℝ) * (1 / 2 : ℝ) ^ j /
            (1 - (1 / 2 : ℝ)) ^ (j + 1)) / 2 =
        (Nat.orderedBell n : ℝ) := by
    rw [Nat.orderedBell_eq_sum_factorial_mul_stirlingSecond, Nat.cast_sum,
      show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num]
    simp only [div_eq_mul_inv]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.cast_mul, mul_comm (j.factorial : ℝ) _, pow_succ']
    field_simp
  rwa [hrewL, hrewR] at h

/-- Eulerian-number expansion of ordered Bell numbers:
$\mathrm{orderedBell}(n) = \sum_{i=0}^n e_{n,i} 2^{n-i}$. -/
theorem orderedBell_eq_sum_eulerianNum (n : ℕ) :
    Nat.orderedBell n = ∑ i ∈ Finset.range (n + 1), eulerianNum n i * 2 ^ (n - i) := by
  have hc := (hasSum_pow_mul_carlitz (n := n) (x := (1 / 2 : ℝ)) (by norm_num)).div_const (2 : ℝ)
  have hrewL :
      (fun d : ℕ ↦ (d : ℝ) ^ n * (1 / 2 : ℝ) ^ d / 2) =
        fun i : ℕ ↦ (i : ℝ) ^ n / 2 ^ (i + 1) := by
    ext i
    rw [one_div, inv_pow, pow_succ]
    ring
  have hrewR :
      (∑ i ∈ Finset.range (n + 1), (eulerianNum n i : ℝ) * (1 / 2 : ℝ) ^ i) /
          (1 - (1 / 2 : ℝ)) ^ (n + 1) / 2 =
        ((∑ i ∈ Finset.range (n + 1), eulerianNum n i * 2 ^ (n - i) : ℕ) : ℝ) := by
    rw [Nat.cast_sum, show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num, one_div, inv_pow]
    simp only [div_eq_mul_inv]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (2 : ℝ) ^ i * (2 : ℝ) ^ (n - i) = (2 : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hin]
    rw [inv_pow, inv_inv, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
    rw [pow_succ', ← hpow]
    ring
  rw [hrewL, hrewR] at hc
  exact Nat.cast_injective ((hasSum_pow_div_two_succ_eq_orderedBell n).unique hc)

/-- Spot evaluations of `Nat.orderedBell` for $n = 5, 6, 7$: $541, 4683, 47293$. -/
theorem orderedBell_five_to_seven :
    Nat.orderedBell 5 = 541 ∧ Nat.orderedBell 6 = 4683 ∧ Nat.orderedBell 7 = 47293 := by
  have h5 : Nat.orderedBell 5 = 541 := by
    rw [Nat.orderedBell_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.orderedBell_zero,
      Nat.orderedBell_one, Nat.orderedBell_two, Nat.orderedBell_three, Nat.orderedBell_four]
    decide
  have h6 : Nat.orderedBell 6 = 4683 := by
    rw [Nat.orderedBell_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.orderedBell_zero,
      Nat.orderedBell_one, Nat.orderedBell_two, Nat.orderedBell_three, Nat.orderedBell_four, h5]
    decide
  have h7 : Nat.orderedBell 7 = 47293 := by
    rw [Nat.orderedBell_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.orderedBell_zero,
      Nat.orderedBell_one, Nat.orderedBell_two, Nat.orderedBell_three, Nat.orderedBell_four,
      h5, h6]
    decide
  exact ⟨h5, h6, h7⟩

/-- The Fubini partial-sum coefficient
$c_{n,\ell} = \binom{n}{\ell} \sum_{i=0}^n \sum_{j=0}^i (-1)^j \binom{n+1}{j}
(i + 1 - j)^\ell 2^{n-i}$. -/
def fubiniCoeff (n l : ℕ) : ℤ :=
  (n.choose l : ℤ) *
    ∑ i ∈ Finset.range (n + 1),
      ∑ j ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ j * ((n + 1).choose j : ℤ) * ((i + 1 - j : ℕ) : ℤ) ^ l * 2 ^ (n - i)

/-- Definitional expansion of `CoinMoment.fubiniCoeff`. -/
theorem fubiniCoeff_def (n l : ℕ) :
    fubiniCoeff n l =
      (n.choose l : ℤ) *
        ∑ i ∈ Finset.range (n + 1),
          ∑ j ∈ Finset.range (i + 1),
            (-1 : ℤ) ^ j * ((n + 1).choose j : ℤ) * ((i + 1 - j : ℕ) : ℤ) ^ l * 2 ^ (n - i) :=
  rfl

/-- Partial-sum formula in terms of ordered Bell numbers and `CoinMoment.fubiniCoeff`:
$\sum_{d=0}^k \frac{d^n}{2^d} = 2 b_n - \sum_{\ell=0}^n \frac{c_{n,\ell} k^{n-\ell}}{2^k}$. -/
theorem sum_range_pow_div_two_eq_fubiniCoeff (n k : ℕ) :
    ∑ d ∈ Finset.range (k + 1), (d : ℝ) ^ n / 2 ^ d =
      2 * (Nat.orderedBell n : ℝ) -
        ∑ l ∈ Finset.range (n + 1), (fubiniCoeff n l : ℝ) * (k : ℝ) ^ (n - l) / 2 ^ k := by
  have hcar := sum_range_pow_mul_eq (x := (1 / 2 : ℝ)) (by norm_num) n k
  have hlhs :
      ∑ d ∈ Finset.range (k + 1), (d : ℝ) ^ n * (1 / 2 : ℝ) ^ d =
        ∑ d ∈ Finset.range (k + 1), (d : ℝ) ^ n / 2 ^ d := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [one_div, inv_pow, div_eq_mul_inv]
  rw [hlhs] at hcar
  rw [hcar]
  have hsplit :
      ∑ i ∈ Finset.range (n + 1),
          ((eulerianNum n i : ℝ) * (1 / 2 : ℝ) ^ i -
            extEulerian (k : ℝ) n i * (1 / 2 : ℝ) ^ (k + i + 1)) /
            (1 - (1 / 2 : ℝ)) ^ (n + 1) =
        (∑ i ∈ Finset.range (n + 1),
            (eulerianNum n i : ℝ) * (1 / 2 : ℝ) ^ i / (1 - (1 / 2 : ℝ)) ^ (n + 1)) -
          ∑ i ∈ Finset.range (n + 1),
            extEulerian (k : ℝ) n i * (1 / 2 : ℝ) ^ (k + i + 1) / (1 - (1 / 2 : ℝ)) ^ (n + 1) := by
    simp only [sub_div, Finset.sum_sub_distrib]
  have hfirst :
      ∑ i ∈ Finset.range (n + 1),
          (eulerianNum n i : ℝ) * (1 / 2 : ℝ) ^ i / (1 - (1 / 2 : ℝ)) ^ (n + 1) =
        2 * (Nat.orderedBell n : ℝ) := by
    rw [orderedBell_eq_sum_eulerianNum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (2 : ℝ) ^ i * (2 : ℝ) ^ (n - i) = (2 : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hin]
    rw [show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num, one_div, inv_pow, inv_pow,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
    rw [pow_succ', ← hpow]
    ring
  have hsecond :
      ∑ i ∈ Finset.range (n + 1),
          extEulerian (k : ℝ) n i * (1 / 2 : ℝ) ^ (k + i + 1) / (1 - (1 / 2 : ℝ)) ^ (n + 1) =
        ∑ l ∈ Finset.range (n + 1), (fubiniCoeff n l : ℝ) * (k : ℝ) ^ (n - l) / 2 ^ k := by
    have hterm :
        ∑ i ∈ Finset.range (n + 1),
            extEulerian (k : ℝ) n i * (1 / 2 : ℝ) ^ (k + i + 1) /
              (1 - (1 / 2 : ℝ)) ^ (n + 1) =
          (∑ i ∈ Finset.range (n + 1),
            ∑ j ∈ Finset.range (i + 1),
              ∑ l ∈ Finset.range (n + 1),
                (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) *
                  ((n.choose l : ℝ) * ((i + 1 - j : ℕ) : ℝ) ^ l * (k : ℝ) ^ (n - l)) *
                    (2 : ℝ) ^ (n - i)) / (2 : ℝ) ^ k := by
      have hdiv :
          (∑ i ∈ Finset.range (n + 1),
            ∑ j ∈ Finset.range (i + 1),
              ∑ l ∈ Finset.range (n + 1),
                (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) *
                  ((n.choose l : ℝ) * ((i + 1 - j : ℕ) : ℝ) ^ l * (k : ℝ) ^ (n - l)) *
                    (2 : ℝ) ^ (n - i)) / (2 : ℝ) ^ k =
            ∑ i ∈ Finset.range (n + 1),
              (∑ j ∈ Finset.range (i + 1),
                ∑ l ∈ Finset.range (n + 1),
                  (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) *
                    ((n.choose l : ℝ) * ((i + 1 - j : ℕ) : ℝ) ^ l * (k : ℝ) ^ (n - l)) *
                      (2 : ℝ) ^ (n - i)) / (2 : ℝ) ^ k := by
        simp only [div_eq_mul_inv, Finset.sum_mul]
      rw [hdiv]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow2 :
          (1 / 2 : ℝ) ^ (k + i + 1) / (1 - (1 / 2 : ℝ)) ^ (n + 1) =
            (2 : ℝ) ^ (n - i) / (2 : ℝ) ^ k := by
        rw [show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num, one_div, inv_pow, inv_pow,
          show k + i + 1 = k + (i + 1) by omega, show n + 1 = (n - i) + (i + 1) by omega,
          pow_add _ k (i + 1), pow_add _ (n - i) (i + 1)]
        field_simp
      rw [mul_div_assoc, hpow2, ← mul_div_assoc, extEulerian_eq_sum_choose, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [add_comm (k : ℝ) ((i + 1 - j : ℕ) : ℝ), add_pow, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    have hswap :
        ∑ i ∈ Finset.range (n + 1),
            ∑ j ∈ Finset.range (i + 1),
              ∑ l ∈ Finset.range (n + 1),
                (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) *
                  ((n.choose l : ℝ) * ((i + 1 - j : ℕ) : ℝ) ^ l * (k : ℝ) ^ (n - l)) *
                    (2 : ℝ) ^ (n - i) =
          ∑ l ∈ Finset.range (n + 1), (fubiniCoeff n l : ℝ) * (k : ℝ) ^ (n - l) := by
      trans
        ∑ i ∈ Finset.range (n + 1),
          ∑ l ∈ Finset.range (n + 1),
            ∑ j ∈ Finset.range (i + 1),
              (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) *
                ((n.choose l : ℝ) * ((i + 1 - j : ℕ) : ℝ) ^ l * (k : ℝ) ^ (n - l)) *
                  (2 : ℝ) ^ (n - i)
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [fubiniCoeff_def]
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hterm, hswap]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [hsplit, hfirst, hsecond]

/-- Explicit partial-sum formula for $n = 0$: $\sum_{i=0}^k 2^{-i} = 2 - 2^{-k}$. -/
theorem sum_range_pow_zero_div_two (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (1 : ℝ) / 2 ^ i = 2 - 1 / 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- Explicit partial-sum formula for $n = 1$:
$\sum_{i=0}^k \frac{i}{2^i} = 2 - \frac{k + 2}{2^k}$. -/
theorem sum_range_pow_one_div_two (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (i : ℝ) / 2 ^ i = 2 - ((k : ℝ) + 2) / 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring

/-- Explicit partial-sum formula for $n = 2$:
$\sum_{i=0}^k \frac{i^2}{2^i} = 6 - \frac{k^2 + 4k + 6}{2^k}$. -/
theorem sum_range_pow_two_div_two (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (i : ℝ) ^ 2 / 2 ^ i =
      6 - ((k : ℝ) ^ 2 + 4 * k + 6) / 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring

/-- Explicit partial-sum formula for $n = 3$:
$\sum_{i=0}^k \frac{i^3}{2^i} = 26 - \frac{k^3 + 6k^2 + 18k + 26}{2^k}$. -/
theorem sum_range_pow_three_div_two (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (i : ℝ) ^ 3 / 2 ^ i =
      26 - ((k : ℝ) ^ 3 + 6 * k ^ 2 + 18 * k + 26) / 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring

/-- Explicit partial-sum formula for $n = 4$:
$\sum_{i=0}^k \frac{i^4}{2^i} = 150 - \frac{k^4 + 8k^3 + 36k^2 + 104k + 150}{2^k}$. -/
theorem sum_range_pow_four_div_two (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (i : ℝ) ^ 4 / 2 ^ i =
      150 - ((k : ℝ) ^ 4 + 8 * k ^ 3 + 36 * k ^ 2 + 104 * k + 150) / 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring

/-- Explicit partial-sum formula for $n = 5$:
$\sum_{i=0}^k \frac{i^5}{2^i} = 1082 - \frac{k^5 + 10k^4 + 60k^3 + 260k^2 + 750k + 1082}{2^k}$. -/
theorem sum_range_pow_five_div_two (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (i : ℝ) ^ 5 / 2 ^ i =
      1082 - ((k : ℝ) ^ 5 + 10 * k ^ 4 + 60 * k ^ 3 + 260 * k ^ 2 + 750 * k + 1082) / 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring

/-- Boundary agreement at $n = 0$: $c_{0,0} = b_0 = 1$. -/
theorem fubiniCoeff_zero_zero : fubiniCoeff 0 0 = (Nat.orderedBell 0 : ℤ) := by
  simp [fubiniCoeff_def]

/-- Counterexample witnessing $c_{1,1} \ne b_1$: $c_{1,1} = 2 \ne 1 = b_1$. -/
theorem fubiniCoeff_one_one_ne_orderedBell_one : fubiniCoeff 1 1 ≠ (Nat.orderedBell 1 : ℤ) := by
  simp [fubiniCoeff_def, Finset.sum_range_succ]

/-- Exact diagonal identity for `CoinMoment.fubiniCoeff`: for every $n \ge 1$,
$c_{n,n} = 2 \cdot \mathrm{orderedBell}(n)$. -/
theorem fubiniCoeff_self_eq_two_mul_orderedBell {n : ℕ} (hn : 1 ≤ n) :
    fubiniCoeff n n = 2 * (Nat.orderedBell n : ℤ) := by
  rw [fubiniCoeff_def, Nat.choose_self, Nat.cast_one, one_mul, orderedBell_eq_sum_eulerianNum]
  have hconv :
      ∑ i ∈ Finset.range (n + 1),
          ∑ j ∈ Finset.range (i + 1),
            (-1 : ℤ) ^ j * ((n + 1).choose j : ℤ) * ((i + 1 - j : ℕ) : ℤ) ^ n * 2 ^ (n - i) =
        ∑ i ∈ Finset.range (n + 1), (eulerianNum n (i + 1) : ℤ) * 2 ^ (n - i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, ← eulerianNum_succ_eq_sum_choose (Or.inl (by omega))]
  rw [hconv, Finset.sum_range_succ, eulerianNum_eq_zero_of_lt (Nat.lt_succ_self n),
    Nat.cast_zero, zero_mul, add_zero]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  conv_rhs => rw [Finset.sum_range_succ', eulerianNum_succ_zero, zero_mul, add_zero]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show m + 1 - i = (m - i) + 1 by omega, pow_succ]
  ring

/-- For every $n \ge 1$, $c_{n,n} \ne b_n$ (since $c_{n,n} = 2 b_n$ and $b_n > 0$). -/
theorem fubiniCoeff_self_ne_orderedBell {n : ℕ} (hn : 1 ≤ n) :
    fubiniCoeff n n ≠ (Nat.orderedBell n : ℤ) := by
  rw [fubiniCoeff_self_eq_two_mul_orderedBell hn]
  have hpos : 0 < Nat.orderedBell n := Nat.orderedBell_pos n
  omega

end CoinMoment
