module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Ashburn, "On three conjectures of
   Kimberling concerning the array $\lfloor k\varphi^n\rfloor$", arXiv:2610.05776,
   https://arxiv.org/abs/2610.05776. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Zeckendorf
public import PaperLib.NumberTheory.Beatty.SkolemBang
public import PaperLib.NumberTheory.Equidistribution.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kimberling's Golden-Ratio Array and Preliminary Identities

Foundational definitions and Section 2 preliminaries for Alex Ashburn's paper
*On three conjectures of Kimberling concerning the array $\lfloor k\varphi^n\rfloor$*
(`arXiv:2610.05776`):

- Kimberling's array `arrayEntry n k = ⌊k φ^n⌋₊`, the $n$-th row `row n = Beatty.posSet (φ^n)`,
  the row-membership set `rowSet N = {m ≥ 1 | N ∈ row m}`, and the occurrence count
  `occCount N = #(rowSet N)`.
- Algebraic golden-ratio/Fibonacci/Lucas identities (`eq:phipow`, `eq:lucas`, `eq:phineg`,
  `eq:lucas2`), irrationality of $\varphi^n$ ($n \ge 1$), Fibonacci growth bounds, and the Wythoff
  partition $R_1 \sqcup R_2 = \mathbb{N}_{\ge 1}$.
- The irrational Beatty fractional-part membership criterion (`lem:member`), the quadratic
  Diophantine lower bounds $\|q\varphi\| > 1/(3q)$ and $\|K\varphi^{-i}\| > 1/(3 K F_i)$
  (`lem:dioph`), the row-membership criterion (`eq:rowcrit`), and finiteness/positivity of
  `occCount`.

## Main declarations

- `Papers.arxiv_2610_05776.arrayEntry`, `Papers.arxiv_2610_05776.row`,
  `Papers.arxiv_2610_05776.rowSet`, `Papers.arxiv_2610_05776.occCount`
- `Papers.arxiv_2610_05776.goldenRatio_pow_eq_fib`,
  `Papers.arxiv_2610_05776.goldenRatio_pow_add_goldenConj_pow`,
  `Papers.arxiv_2610_05776.goldenRatio_inv_pow_eq_fib`,
  `Papers.arxiv_2610_05776.goldenRatio_pow_eq_lucas_sub`
- `Papers.arxiv_2610_05776.mem_beatty_iff_fract`,
  `Papers.arxiv_2610_05776.notMem_beatty_of_add_one_le`
- `Papers.arxiv_2610_05776.one_div_three_mul_lt_distInt_mul_goldenRatio`,
  `Papers.arxiv_2610_05776.one_div_three_mul_lt_distInt_mul_goldenRatio_inv_pow`
- `Papers.arxiv_2610_05776.mem_row_iff_fract`, `Papers.arxiv_2610_05776.finite_rowSet`,
  `Papers.arxiv_2610_05776.one_le_occCount`

## Source correspondence

* `kimberling_golden_array.tex` (`arXiv:2610.05776`):
  * Section 1: `arrayEntry`, `row`, `occCount`, `holderConjugate_goldenRatio_goldenRatio_sq`,
    `disjoint_row_one_two`, `row_one_union_row_two`.
  * Equations –: `goldenRatio_pow_eq_fib`,
    `goldenRatio_pow_add_goldenConj_pow`, `goldenRatio_inv_pow_eq_fib`,
    `goldenRatio_pow_eq_lucas_sub`.
  * Lemma : `mem_beatty_iff_fract`, `notMem_beatty_of_add_one_le`.
  * Lemma : `one_div_three_mul_lt_distInt_mul_goldenRatio`,
    `one_div_three_mul_lt_distInt_mul_goldenRatio_inv_pow`.
  * Equation  & Section 4: `mem_row_iff_fract`,
    `notMem_row_of_add_one_le_pow`, `rowSet`, `finite_rowSet`, `one_le_occCount`, `occCount_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_05776

open Real

/-! ### Golden ratio, Fibonacci, and Lucas identities -/

section GoldenIdentities

/-- Numerical enclosure $1.618 < \varphi < 1.619$ for the golden ratio. -/
theorem goldenRatio_bounds : (1.618 : ℝ) < Real.goldenRatio ∧ Real.goldenRatio < 1.619 := by
  rw [Real.goldenRatio]
  have hlo : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt 5 < (2.238 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

/-- For every $n \ge 1$, $1 < \varphi^n$. -/
theorem one_lt_goldenRatio_pow {n : ℕ} (hn : 1 ≤ n) : 1 < Real.goldenRatio ^ n :=
  one_lt_pow₀ Real.one_lt_goldenRatio (by omega)

private theorem goldenRatio_pow_succ_eq_fib (n : ℕ) :
    Real.goldenRatio ^ (n + 1) = (Nat.fib (n + 1) : ℝ) * Real.goldenRatio + (Nat.fib n : ℝ) := by
  simpa [mul_comm] using (Real.goldenRatio_mul_fib_succ_add_fib n).symm

/-- For every $n \ge 1$, $\varphi^n = F_n \varphi + F_{n - 1}$. -/
theorem goldenRatio_pow_eq_fib {n : ℕ} (hn : 1 ≤ n) :
    Real.goldenRatio ^ n = (Nat.fib n : ℝ) * Real.goldenRatio + (Nat.fib (n - 1) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using goldenRatio_pow_succ_eq_fib m

/-- For every $n \ge 1$, $\varphi^n$ is irrational. -/
theorem irrational_goldenRatio_pow {n : ℕ} (hn : 1 ≤ n) : Irrational (Real.goldenRatio ^ n) := by
  rw [goldenRatio_pow_eq_fib hn]
  have hfn : Nat.fib n ≠ 0 := (Nat.fib_pos.mpr (by omega)).ne'
  exact (Real.goldenRatio_irrational.natCast_mul hfn).add_natCast (Nat.fib (n - 1))

/-- For every $n \in \mathbb{N}$, $\psi^n = (-1)^n (\varphi^n)^{-1}$. -/
theorem goldenConj_pow_eq (n : ℕ) :
    Real.goldenConj ^ n = (-1 : ℝ) ^ n * (Real.goldenRatio ^ n)⁻¹ := by
  have hψ : Real.goldenConj = -Real.goldenRatio⁻¹ := by
    rw [Real.inv_goldenRatio, neg_neg]
  rw [hψ, neg_eq_neg_one_mul, mul_pow, inv_pow]

/-- Binet trace identity: for every $n \in \mathbb{N}$, $\varphi^n + \psi^n = L_n$. -/
theorem goldenRatio_pow_add_goldenConj_pow (n : ℕ) :
    Real.goldenRatio ^ n + Real.goldenConj ^ n = (Nat.lucas n : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one =>
    simp [Real.goldenRatio_add_goldenConj]
  | more n ih0 ih1 =>
    have hL : (Nat.lucas (n + 2) : ℝ) = (Nat.lucas n : ℝ) + (Nat.lucas (n + 1) : ℝ) := by
      exact_mod_cast Nat.lucas_add_two n
    have hφ : Real.goldenRatio ^ (n + 2) =
        Real.goldenRatio ^ (n + 1) + Real.goldenRatio ^ n := by
      calc Real.goldenRatio ^ (n + 2)
          = Real.goldenRatio ^ 2 * Real.goldenRatio ^ n := by ring
        _ = (Real.goldenRatio + 1) * Real.goldenRatio ^ n := by rw [Real.goldenRatio_sq]
        _ = Real.goldenRatio ^ (n + 1) + Real.goldenRatio ^ n := by ring
    have hψ : Real.goldenConj ^ (n + 2) =
        Real.goldenConj ^ (n + 1) + Real.goldenConj ^ n := by
      calc Real.goldenConj ^ (n + 2)
          = Real.goldenConj ^ 2 * Real.goldenConj ^ n := by ring
        _ = (Real.goldenConj + 1) * Real.goldenConj ^ n := by rw [Real.goldenConj_sq]
        _ = Real.goldenConj ^ (n + 1) + Real.goldenConj ^ n := by ring
    rw [hφ, hψ, hL]
    linarith

/-- For every $n \in \mathbb{N}$, $(\varphi^n)^{-1} = (-1)^n (F_{n + 1} - F_n \varphi)$. -/
theorem goldenRatio_inv_pow_eq_fib (n : ℕ) :
    (Real.goldenRatio ^ n)⁻¹ =
      (-1 : ℝ) ^ n * ((Nat.fib (n + 1) : ℝ) - (Nat.fib n : ℝ) * Real.goldenRatio) := by
  have h1 : (Real.goldenRatio ^ n)⁻¹ = (-Real.goldenConj) ^ n := by
    rw [← inv_pow, ← Real.inv_goldenRatio]
  have hψn : Real.goldenConj ^ n = (Nat.fib (n + 1) : ℝ) - (Nat.fib n : ℝ) * Real.goldenRatio := by
    simpa [mul_comm] using (Real.fib_succ_sub_goldenRatio_mul_fib n).symm
  rw [h1, neg_eq_neg_one_mul, mul_pow, hψn]

/-- For every $n \in \mathbb{N}$, $\varphi^n = L_n - (-1)^n (\varphi^n)^{-1}$. -/
theorem goldenRatio_pow_eq_lucas_sub (n : ℕ) :
    Real.goldenRatio ^ n = (Nat.lucas n : ℝ) - (-1 : ℝ) ^ n * (Real.goldenRatio ^ n)⁻¹ := by
  have h := goldenRatio_pow_add_goldenConj_pow n
  rw [goldenConj_pow_eq] at h
  linarith

/-- Growth upper bound $F_{n + 1} \le \varphi^n$ for all $n \in \mathbb{N}$. -/
theorem fib_succ_le_goldenRatio_pow (n : ℕ) : (Nat.fib (n + 1) : ℝ) ≤ Real.goldenRatio ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using Real.one_lt_goldenRatio.le
  | more k ih0 ih1 =>
    have hfib : (Nat.fib (k + 3) : ℝ) = (Nat.fib (k + 1) : ℝ) + (Nat.fib (k + 2) : ℝ) := by
      exact_mod_cast Nat.fib_add_two (n := k + 1)
    have hφ : Real.goldenRatio ^ (k + 2) = Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) := by
      calc Real.goldenRatio ^ (k + 2)
          = Real.goldenRatio ^ 2 * Real.goldenRatio ^ k := by ring
        _ = (Real.goldenRatio + 1) * Real.goldenRatio ^ k := by rw [Real.goldenRatio_sq]
        _ = Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) := by ring
    change (Nat.fib (k + 3) : ℝ) ≤ Real.goldenRatio ^ (k + 2)
    rw [hfib, hφ]
    exact add_le_add ih0 ih1

/-- Growth upper bound $F_n \le \varphi^{n - 1}$ for every $n \ge 1$. -/
theorem fib_le_goldenRatio_pow_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib n : ℝ) ≤ Real.goldenRatio ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using fib_succ_le_goldenRatio_pow m

/-- Growth lower bound $\varphi^n \le F_{n + 2}$ for all $n \in \mathbb{N}$. -/
theorem goldenRatio_pow_le_fib_add_two (n : ℕ) :
    Real.goldenRatio ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h3 : Nat.fib 3 = 2 := by decide
    rw [pow_one, h3]
    exact_mod_cast Real.goldenRatio_lt_two.le
  | more k ih0 ih1 =>
    have hfib : (Nat.fib (k + 4) : ℝ) = (Nat.fib (k + 2) : ℝ) + (Nat.fib (k + 3) : ℝ) := by
      exact_mod_cast Nat.fib_add_two (n := k + 2)
    have hφ : Real.goldenRatio ^ (k + 2) = Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) := by
      calc Real.goldenRatio ^ (k + 2)
          = Real.goldenRatio ^ 2 * Real.goldenRatio ^ k := by ring
        _ = (Real.goldenRatio + 1) * Real.goldenRatio ^ k := by rw [Real.goldenRatio_sq]
        _ = Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) := by ring
    change Real.goldenRatio ^ (k + 2) ≤ (Nat.fib (k + 4) : ℝ)
    rw [hfib, hφ]
    exact add_le_add ih0 ih1

/-- Growth lower bound $\varphi^{m - 2} \le F_m$ (in `zpow` form) for every $m \ge 1$. -/
theorem goldenRatio_zpow_sub_two_le_fib {m : ℕ} (hm : 1 ≤ m) :
    Real.goldenRatio ^ ((m : ℤ) - 2) ≤ (Nat.fib m : ℝ) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have h1 : Nat.fib 1 = 1 := rfl
    rw [h1, Nat.cast_one, show (1 : ℤ) - 2 = -1 by norm_num, zpow_neg_one]
    simpa using inv_le_one_of_one_le₀ Real.one_lt_goldenRatio.le
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by omega)
    simpa [add_comm] using goldenRatio_pow_le_fib_add_two k

end GoldenIdentities

/-! ### Kimberling's array, rows, and Wythoff partition -/

section ArrayAndRows

/-- Kimberling's array $T(n, k) = \lfloor k \varphi^n \rfloor_+$ (`OEIS A128440`). -/
noncomputable def arrayEntry (n k : ℕ) : ℕ :=
  Beatty.natSeq (Real.goldenRatio ^ n) k

/-- Definitional unfolding of `arrayEntry`. -/
theorem arrayEntry_def (n k : ℕ) : arrayEntry n k = Beatty.natSeq (Real.goldenRatio ^ n) k := by
  rfl

/-- Evaluation formula for `arrayEntry`. -/
@[simp, grind =]
theorem arrayEntry_apply (n k : ℕ) : arrayEntry n k = ⌊(k : ℝ) * Real.goldenRatio ^ n⌋₊ :=
  Beatty.natSeq_def _ _

/-- At $k = 0$, `arrayEntry n 0 = 0`. -/
theorem arrayEntry_zero_right (n : ℕ) : arrayEntry n 0 = 0 := by
  simp

/-- For every $n \ge 1$, `k ↦ arrayEntry n k` is strictly increasing. -/
theorem arrayEntry_strictMono {n : ℕ} (hn : 1 ≤ n) : StrictMono (arrayEntry n) :=
  Beatty.natSeq_strictMono (one_lt_goldenRatio_pow hn)

/-- For every $n \ge 1$ and $k \ge 1$, `0 < arrayEntry n k`. -/
theorem arrayEntry_pos {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) : 0 < arrayEntry n k :=
  Beatty.natSeq_pos (one_lt_goldenRatio_pow hn).le hk

/-- The $n$-th row $R_n = B(\varphi^n) = \{\lfloor k \varphi^n \rfloor_+ : k \ge 1\}$ of
Kimberling's array. -/
noncomputable def row (n : ℕ) : Set ℕ :=
  Beatty.posSet (Real.goldenRatio ^ n)

/-- Definitional unfolding of `row`. -/
theorem row_def (n : ℕ) : row n = Beatty.posSet (Real.goldenRatio ^ n) := by
  rfl

/-- Membership characterization for `row n`. -/
@[simp, grind =]
theorem mem_row_iff {n N : ℕ} : N ∈ row n ↔ ∃ k : ℕ, 0 < k ∧ arrayEntry n k = N := by
  rw [row_def, Beatty.mem_posSet_iff]
  simp_rw [arrayEntry_def]

/-- Every positive-index array entry `arrayEntry n k` ($k \ge 1$) lies in `row n`. -/
theorem arrayEntry_mem_row (n : ℕ) {k : ℕ} (hk : 1 ≤ k) : arrayEntry n k ∈ row n := by
  rw [row_def, arrayEntry_def]
  exact Beatty.natSeq_mem_posSet hk

/-- Every element of `row n` is strictly positive. -/
theorem pos_of_mem_row (n : ℕ) {N : ℕ} (hN : N ∈ row n) : 0 < N := by
  rw [row_def] at hN
  exact Beatty.pos_of_mem_posSet (one_le_pow₀ Real.one_lt_goldenRatio.le) hN

/-- $0$ does not belong to any row `row n`. -/
theorem zero_notMem_row (n : ℕ) : 0 ∉ row n := by
  rw [row_def]
  exact Beatty.zero_notMem_posSet (one_le_pow₀ Real.one_lt_goldenRatio.le)

/-- $(\varphi, \varphi^2)$ is a real Hölder conjugate pair: $\varphi^{-1} + \varphi^{-2} = 1$. -/
theorem holderConjugate_goldenRatio_goldenRatio_sq :
    Real.goldenRatio.HolderConjugate (Real.goldenRatio ^ 2) := by
  simpa [Beatty.fraenkelAlpha_one, Beatty.fraenkelBeta_one] using Beatty.holderConjugate_fraenkel 1

/-- Rows $1$ and $2$ (the lower and upper Wythoff sequences) are disjoint. -/
theorem disjoint_row_one_two : Disjoint (row 1) (row 2) := by
  simpa only [row_def, pow_one] using
    Beatty.disjoint_posSet_of_holderConjugate holderConjugate_goldenRatio_goldenRatio_sq
      Real.goldenRatio_irrational

/-- Rows $1$ and $2$ cover all positive integers: $R_1 \cup R_2 = \mathbb{N}_{>0}$. -/
theorem row_one_union_row_two : row 1 ∪ row 2 = Set.Ioi 0 := by
  simpa only [row_def, pow_one] using
    Beatty.posSet_union_of_holderConjugate holderConjugate_goldenRatio_goldenRatio_sq
      Real.goldenRatio_irrational

/-- For every $N \ge 1$, $N \in R_2 \iff N \notin R_1$. -/
theorem mem_row_two_iff_notMem_row_one {N : ℕ} (hN : 1 ≤ N) : N ∈ row 2 ↔ N ∉ row 1 := by
  simpa only [row_def, pow_one] using
    Beatty.mem_posSet_compl_iff_of_holderConjugate holderConjugate_goldenRatio_goldenRatio_sq
      Real.goldenRatio_irrational hN

end ArrayAndRows

/-! ### Membership criterion and Diophantine estimates -/

section MembershipAndDioph

/-- Irrational Beatty fractional-part membership criterion: for irrational $\alpha > 1$ and
$N \in \mathbb{N}$, $N \in B(\alpha)$ if and only if $\{N / \alpha\} > 1 - 1 / \alpha$. -/
theorem mem_beatty_iff_fract {α : ℝ} (hα1 : 1 < α) (hα : Irrational α) (N : ℕ) :
    N ∈ Beatty.posSet α ↔ 1 - 1 / α < Int.fract ((N : ℝ) / α) :=
  Beatty.mem_posSet_iff_fract hα1 hα

/-- Upper-bound exclusion for Beatty sets: if $\alpha \ge N + 1$, then $N \notin B(\alpha)$. -/
theorem notMem_beatty_of_add_one_le {α : ℝ} {N : ℕ} (h : (N : ℝ) + 1 ≤ α) :
    N ∉ Beatty.posSet α :=
  Beatty.notMem_posSet_of_le h

/-- Row fractional-part membership criterion: for every $m \ge 1$ and $N \in \mathbb{N}$,
$N \in R_m \iff \{N \varphi^{-m}\} > 1 - \varphi^{-m}$. -/
theorem mem_row_iff_fract {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    N ∈ row m ↔ 1 - (Real.goldenRatio ^ m)⁻¹ < Int.fract ((N : ℝ) * (Real.goldenRatio ^ m)⁻¹) := by
  rw [row_def, Beatty.mem_posSet_iff_fract (one_lt_goldenRatio_pow hm)
    (irrational_goldenRatio_pow hm), one_div, div_eq_mul_inv]

/-- Upper-bound exclusion for rows: if $\varphi^m \ge N + 1$, then $N \notin R_m$. -/
theorem notMem_row_of_add_one_le_pow {m N : ℕ} (h : (N : ℝ) + 1 ≤ Real.goldenRatio ^ m) :
    N ∉ row m := by
  rw [row_def]
  exact Beatty.notMem_posSet_of_le h

/-- Quadratic Diophantine lower bound for the golden ratio: for every integer $q \ge 1$,
$\|q\varphi\| > 1 / (3q)$. -/
theorem one_div_three_mul_lt_distInt_mul_goldenRatio {q : ℕ} (hq : 1 ≤ q) :
    1 / (3 * (q : ℝ)) < Real.distInt ((q : ℝ) * Real.goldenRatio) := by
  obtain ⟨p, hp_eq⟩ := Real.exists_int_distInt_eq ((q : ℝ) * Real.goldenRatio)
  have hp_half : |(q : ℝ) * Real.goldenRatio - (p : ℝ)| ≤ 1 / 2 :=
    hp_eq ▸ Real.distInt_le_half _
  have hφ_bounds := goldenRatio_bounds
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hp_gt : (1 : ℝ) < (p : ℝ) := by
    have h1 := (abs_le.mp hp_half).2
    nlinarith
  have hp_le : (p : ℝ) ≤ (q : ℝ) * Real.goldenRatio + 1 / 2 := by
    have h1 := (abs_le.mp hp_half).1
    linarith
  have hnorm_Z : p ^ 2 - p * (q : ℤ) - (q : ℤ) ^ 2 ≠ 0 := by
    intro h0
    have h0R : ((p : ℝ) - (q : ℝ) * Real.goldenRatio) *
        ((p : ℝ) - (q : ℝ) * Real.goldenConj) = 0 := by
      have hfac : ((p : ℝ) - (q : ℝ) * Real.goldenRatio) *
            ((p : ℝ) - (q : ℝ) * Real.goldenConj) =
          (p : ℝ) ^ 2 - (p : ℝ) * (q : ℝ) - (q : ℝ) ^ 2 := by
        have hsum := Real.goldenRatio_add_goldenConj
        have hmul := Real.goldenRatio_mul_goldenConj
        linear_combination -(p : ℝ) * (q : ℝ) * hsum + (q : ℝ) ^ 2 * hmul
      rw [hfac]
      exact_mod_cast h0
    rcases mul_eq_zero.mp h0R with hφ | hψ
    · have hrat : Real.goldenRatio = ((p / (q : ℤ) : ℚ) : ℝ) := by
        push_cast
        exact (eq_div_iff hq_pos.ne').mpr (by linarith)
      exact Real.goldenRatio_irrational ⟨p / (q : ℤ), hrat.symm⟩
    · have hrat : Real.goldenConj = ((p / (q : ℤ) : ℚ) : ℝ) := by
        push_cast
        exact (eq_div_iff hq_pos.ne').mpr (by linarith)
      exact Real.goldenConj_irrational ⟨p / (q : ℤ), hrat.symm⟩
  have hnorm_ge : (1 : ℝ) ≤ |((p : ℝ) - (q : ℝ) * Real.goldenRatio) *
      ((p : ℝ) - (q : ℝ) * Real.goldenConj)| := by
    have hfac : ((p : ℝ) - (q : ℝ) * Real.goldenRatio) *
          ((p : ℝ) - (q : ℝ) * Real.goldenConj) =
        ((p ^ 2 - p * (q : ℤ) - (q : ℤ) ^ 2 : ℤ) : ℝ) := by
      have hsum := Real.goldenRatio_add_goldenConj
      have hmul := Real.goldenRatio_mul_goldenConj
      push_cast
      linear_combination -(p : ℝ) * (q : ℝ) * hsum + (q : ℝ) ^ 2 * hmul
    rw [hfac, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hnorm_Z
  have hconj_pos : 0 < (p : ℝ) - (q : ℝ) * Real.goldenConj := by
    have hψ_neg := Real.goldenConj_neg
    nlinarith
  have hconj_lt : (p : ℝ) - (q : ℝ) * Real.goldenConj < 3 * (q : ℝ) := by
    have hsqrt5 : Real.sqrt 5 < 2.238 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hdiff : Real.goldenRatio - Real.goldenConj = Real.sqrt 5 :=
      Real.goldenRatio_sub_goldenConj
    nlinarith
  rw [abs_mul, abs_sub_comm (p : ℝ), ← hp_eq, abs_of_pos hconj_pos] at hnorm_ge
  have hdiv :
      1 / ((p : ℝ) - (q : ℝ) * Real.goldenConj) ≤ Real.distInt ((q : ℝ) * Real.goldenRatio) := by
    rw [one_div]
    exact (inv_le_iff_one_le_mul₀' hconj_pos).mpr (by linarith)
  have hlt : 1 / (3 * (q : ℝ)) < 1 / ((p : ℝ) - (q : ℝ) * Real.goldenConj) :=
    one_div_lt_one_div_of_lt hconj_pos hconj_lt
  exact lt_of_lt_of_le hlt hdiv

/-- For integers $K \ge 1$ and $i \ge 1$, $\|K\varphi^{-i}\| > 1 / (3 K F_i)$. -/
theorem one_div_three_mul_lt_distInt_mul_goldenRatio_inv_pow {K i : ℕ} (hK : 1 ≤ K) (hi : 1 ≤ i) :
    1 / (3 * (K : ℝ) * (Nat.fib i : ℝ)) <
      Real.distInt ((K : ℝ) * (Real.goldenRatio ^ i)⁻¹) := by
  have hfib_pos : 1 ≤ Nat.fib i := Nat.fib_pos.mpr (by omega)
  have hq : 1 ≤ K * Nat.fib i := Nat.mul_pos hK hfib_pos
  have hbase := one_div_three_mul_lt_distInt_mul_goldenRatio hq
  have hdist_eq : Real.distInt ((K : ℝ) * (Real.goldenRatio ^ i)⁻¹) =
      Real.distInt (((K * Nat.fib i : ℕ) : ℝ) * Real.goldenRatio) := by
    rw [goldenRatio_inv_pow_eq_fib i]
    rcases Nat.even_or_odd i with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hev : (-1 : ℝ) ^ i = 1 := by
        rw [hm, ← two_mul]
        exact Even.neg_one_pow (even_two_mul m)
      rw [hev, one_mul, mul_sub]
      have hid :
          (K : ℝ) * (Nat.fib (i + 1) : ℝ) - (K : ℝ) * ((Nat.fib i : ℝ) * Real.goldenRatio) =
          -(((K * Nat.fib i : ℕ) : ℝ) * Real.goldenRatio) + ((K * Nat.fib (i + 1) : ℤ) : ℝ) := by
        push_cast
        ring
      rw [hid, Real.distInt_add_intCast, Real.distInt_neg]
    · have hodd : (-1 : ℝ) ^ i = -1 := by rw [hm]; exact Odd.neg_one_pow ⟨m, rfl⟩
      rw [hodd, neg_one_mul, mul_neg, mul_sub]
      have hid :
          -((K : ℝ) * (Nat.fib (i + 1) : ℝ) - (K : ℝ) * ((Nat.fib i : ℝ) * Real.goldenRatio)) =
          ((K * Nat.fib i : ℕ) : ℝ) * Real.goldenRatio - ((K * Nat.fib (i + 1) : ℤ) : ℝ) := by
        push_cast
        ring
      rw [hid, Real.distInt_sub_intCast]
  rw [hdist_eq]
  simpa [Nat.cast_mul, mul_assoc] using hbase

end MembershipAndDioph

/-! ### Row membership sets and occurrence counts -/

section OccurrenceSet

/-- The set $\mathcal{M}(N) = \{m \ge 1 : N \in R_m\}$ of row indices containing $N$. -/
def rowSet (N : ℕ) : Set ℕ :=
  {m : ℕ | 1 ≤ m ∧ N ∈ row m}

/-- Definitional unfolding of `rowSet`. -/
theorem rowSet_def (N : ℕ) : rowSet N = {m : ℕ | 1 ≤ m ∧ N ∈ row m} := by
  rfl

/-- Membership characterization for `rowSet`. -/
@[simp, grind =]
theorem mem_rowSet_iff {N m : ℕ} : m ∈ rowSet N ↔ 1 ≤ m ∧ N ∈ row m := by
  rw [rowSet_def]
  rfl

/-- Zero does not occur in any row, so `rowSet 0 = ∅`. -/
@[simp]
theorem rowSet_zero : rowSet 0 = ∅ := by
  ext m
  simp [zero_notMem_row m]

/-- Upper-bound exclusion on `rowSet`: every $m \in \mathcal{M}(N)$ satisfies
$\varphi^m < N + 1$. -/
theorem pow_lt_of_mem_rowSet {N m : ℕ} (hm : m ∈ rowSet N) :
    Real.goldenRatio ^ m < (N : ℝ) + 1 := by
  by_contra hge
  push Not at hge
  exact notMem_row_of_add_one_le_pow hge (mem_rowSet_iff.mp hm).2

private theorem bernoulli_goldenRatio (m : ℕ) :
    1 + (m : ℝ) * (Real.goldenRatio - 1) ≤ Real.goldenRatio ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hmul : (1 + (k : ℝ) * (Real.goldenRatio - 1)) * Real.goldenRatio ≤
        Real.goldenRatio ^ (k + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih (by linarith [Real.one_lt_goldenRatio])
    have hstep : 1 + ((k + 1 : ℕ) : ℝ) * (Real.goldenRatio - 1) ≤
        (1 + (k : ℝ) * (Real.goldenRatio - 1)) * Real.goldenRatio := by
      have hnonneg : 0 ≤ (k : ℝ) * (Real.goldenRatio - 1) ^ 2 := by positivity
      push_cast
      nlinarith
    exact hstep.trans hmul

/-- Every element of `rowSet N` satisfies `m < 2 * N + 2`, giving an explicit finite bounding
interval. -/
theorem lt_two_mul_add_two_of_mem_rowSet {N m : ℕ} (hm : m ∈ rowSet N) : m < 2 * N + 2 := by
  have hpow := pow_lt_of_mem_rowSet hm
  have hbern := bernoulli_goldenRatio m
  have hbounds := goldenRatio_bounds
  have hhalf : (m : ℝ) / 2 < 1 + (m : ℝ) * (Real.goldenRatio - 1) := by
    nlinarith
  have hltR : (m : ℝ) < (2 * N + 2 : ℕ) := by
    push_cast
    linarith
  exact_mod_cast hltR

/-- `rowSet N` is contained in the finite interval `Finset.Icc 1 (2 * N + 1)`. -/
theorem rowSet_subset_Icc (N : ℕ) : rowSet N ⊆ (Finset.Icc 1 (2 * N + 1) : Set ℕ) := by
  intro m hm
  have hlt := lt_two_mul_add_two_of_mem_rowSet hm
  exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨(mem_rowSet_iff.mp hm).1, by omega⟩)

/-- Every row-membership set $\mathcal{M}(N)$ is finite. -/
theorem finite_rowSet (N : ℕ) : (rowSet N).Finite :=
  (Finset.Icc 1 (2 * N + 1)).finite_toSet.subset (rowSet_subset_Icc N)

/-- The occurrence count $a(N) = \#\{m \ge 1 : N \in R_m\}$ (`OEIS A358359`). -/
noncomputable def occCount (N : ℕ) : ℕ :=
  (rowSet N).ncard

/-- Definitional unfolding of `occCount`. -/
theorem occCount_def (N : ℕ) : occCount N = (rowSet N).ncard := by
  rfl

/-- At $N = 0$, `occCount 0 = 0`. -/
@[simp]
theorem occCount_zero : occCount 0 = 0 := by
  simp [occCount_def]

/-- When `rowSet N` equals a finite set `S : Finset ℕ`, `occCount N = S.card`. -/
theorem occCount_eq_finset_card {N : ℕ} {S : Finset ℕ} (hS : rowSet N = (S : Set ℕ)) :
    occCount N = S.card := by
  rw [occCount_def, hS, Set.ncard_coe_finset]

/-- `occCount N` equals the cardinality of `(finite_rowSet N).toFinset`. -/
theorem occCount_eq_toFinset_card (N : ℕ) :
    occCount N = (finite_rowSet N).toFinset.card := by
  rw [occCount_def, ← Set.ncard_coe_finset, (finite_rowSet N).coe_toFinset]

/-- Every positive integer $N \ge 1$ appears in at least one row ($a(N) \ge 1$). -/
theorem one_le_occCount {N : ℕ} (hN : 1 ≤ N) : 1 ≤ occCount N := by
  have hmem : N ∈ row 1 ∪ row 2 := by
    rw [row_one_union_row_two]
    exact hN
  have hne : (rowSet N).Nonempty := by
    rcases hmem with h1 | h2
    · exact ⟨1, mem_rowSet_iff.mpr ⟨by omega, h1⟩⟩
    · exact ⟨2, mem_rowSet_iff.mpr ⟨by omega, h2⟩⟩
  rw [occCount_def]
  by_contra hlt
  have h0 : (rowSet N).ncard = 0 := by omega
  rw [Set.ncard_eq_zero (finite_rowSet N)] at h0
  rw [h0] at hne
  exact Set.not_nonempty_empty hne

/-- For every positive integer $N \ge 1$, `0 < occCount N`. -/
theorem occCount_pos {N : ℕ} (hN : 1 ≤ N) : 0 < occCount N :=
  one_le_occCount hN

/-- `1` occurs exclusively in row `1`: $\mathcal{M}(1) = \{1\}$. -/
@[simp]
theorem rowSet_one : rowSet 1 = {1} := by
  ext m
  rw [mem_rowSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hm, hmem⟩
    rcases eq_or_lt_of_le hm with rfl | hm2
    · rfl
    · exfalso
      have hφ2 : ((1 : ℕ) : ℝ) + 1 ≤ Real.goldenRatio ^ m := by
        have hbounds := goldenRatio_bounds
        have hpow2 : (2 : ℝ) ≤ Real.goldenRatio ^ 2 := by nlinarith
        have hmono : Real.goldenRatio ^ 2 ≤ Real.goldenRatio ^ m :=
          pow_le_pow_right₀ Real.one_lt_goldenRatio.le (by omega)
        norm_num
        linarith
      exact notMem_row_of_add_one_le_pow hφ2 hmem
  · rintro rfl
    refine ⟨le_rfl, ?_⟩
    have hfl : arrayEntry 1 1 = 1 := by
      rw [arrayEntry_apply, pow_one, Nat.cast_one, one_mul, Nat.floor_eq_iff (by positivity)]
      norm_num
      exact ⟨Real.one_lt_goldenRatio.le, Real.goldenRatio_lt_two⟩
    have hmem := arrayEntry_mem_row 1 le_rfl
    rwa [hfl] at hmem

/-- `occCount 1 = 1`. -/
@[simp]
theorem occCount_one : occCount 1 = 1 := by
  rw [occCount_def, rowSet_one, Set.ncard_singleton]

/-- `2` occurs exclusively in row `2`: $\mathcal{M}(2) = \{2\}$. -/
@[simp]
theorem rowSet_two : rowSet 2 = {2} := by
  ext m
  rw [mem_rowSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hm, hmem⟩
    rcases lt_trichotomy m 2 with hm1 | rfl | hm3
    · have hm_eq : m = 1 := by omega
      subst hm_eq
      exfalso
      have h2_mem_2 : 2 ∈ row 2 := by
        have hfl : arrayEntry 2 1 = 2 := by
          rw [arrayEntry_apply, Nat.cast_one, one_mul, Real.goldenRatio_sq,
            Nat.floor_eq_iff (by positivity)]
          have hbounds := goldenRatio_bounds
          norm_num
          constructor <;> linarith
        have hmem2 := arrayEntry_mem_row 2 le_rfl
        rwa [hfl] at hmem2
      exact Set.disjoint_left.mp disjoint_row_one_two hmem h2_mem_2
    · rfl
    · exfalso
      have hφ3 : ((2 : ℕ) : ℝ) + 1 ≤ Real.goldenRatio ^ m := by
        have hbounds := goldenRatio_bounds
        have hpow2 : (2.6 : ℝ) ≤ Real.goldenRatio ^ 2 := by nlinarith
        have hpow3 : (3 : ℝ) ≤ Real.goldenRatio ^ 3 := by
          rw [show Real.goldenRatio ^ 3 = Real.goldenRatio ^ 2 * Real.goldenRatio by ring]
          nlinarith
        have hmono : Real.goldenRatio ^ 3 ≤ Real.goldenRatio ^ m :=
          pow_le_pow_right₀ Real.one_lt_goldenRatio.le (by omega)
        norm_num
        linarith
      exact notMem_row_of_add_one_le_pow hφ3 hmem
  · rintro rfl
    refine ⟨by omega, ?_⟩
    have hfl : arrayEntry 2 1 = 2 := by
      rw [arrayEntry_apply, Nat.cast_one, one_mul, Real.goldenRatio_sq,
        Nat.floor_eq_iff (by positivity)]
      have hbounds := goldenRatio_bounds
      norm_num
      constructor <;> linarith
    have hmem2 := arrayEntry_mem_row 2 le_rfl
    rwa [hfl] at hmem2

/-- `occCount 2 = 1`. -/
@[simp]
theorem occCount_two : occCount 2 = 1 := by
  rw [occCount_def, rowSet_two, Set.ncard_singleton]

end OccurrenceSet

end Papers.arxiv_2610_05776
