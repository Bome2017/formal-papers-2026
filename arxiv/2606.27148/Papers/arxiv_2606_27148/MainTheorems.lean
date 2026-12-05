module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Micah Dykhuis, Lauren Keough, Sydney
   Lipton, "Hypercups: Flipping Cups With More Than Two Sides", arXiv:2606.27148,
   https://arxiv.org/abs/2606.27148v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2606_27148.Necessity
public import Papers.arxiv_2606_27148.ThirstyAlgorithm
import Mathlib.Algebra.Ring.Parity

/-!
# Solvability Characterization and Minimum Moves for Hypercups

Main solvability and minimum-move theorems for the $(n, m, k)$ hypercup rotation problem from
Micah Dykhuis, Lauren Keough, and Sydney Lipton, *Hypercups: Flipping Cups With More Than Two
Sides* (`arXiv:2606.27148v1`).

Combining the state-sum necessity invariants with The Thirsty Algorithm establishes that for
$1 \le m \le n$ and $2 \le k$, the $(n, m, k)$ hypercup problem is solvable if and only if
$\gcd(m, k) \mid n$, and that whenever it is solvable the minimum number of moves is
$(n(k - 1) + j_\sigma k) / m$, where $j_\sigma$ is the least nonnegative integer satisfying the
divisibility and reset conditions. Specializing to $k = 2$ recovers the parity characterization and
the six-case closed-form minimum-move table of Siu and Stewart.

## Main declarations

- **Solvability characterization and $2$-hypercup parity corollaries**:
  `Hypercup.isSolvable_iff_gcd_dvd`, `Hypercup.isSolvable_two_iff_even_or_odd`,
  `Hypercup.not_isSolvable_two_iff_odd_and_even`.
- **Optimal reset count and minimum move formula**: `Hypercup.optimalResets`,
  `Hypercup.optimalResets_def`, `Hypercup.minMoves`, `Hypercup.minMoves_def`,
  `Hypercup.isLeast_minMoves`, `Hypercup.solvesIn_minMoves`,
  `Hypercup.minMoves_le_of_solvesIn`, `Hypercup.minMoves_eq_iff`,
  `Hypercup.isLeast_optimalResets`, `Hypercup.divisibility_and_reset_optimalResets`,
  `Hypercup.optimalResets_le`, `Hypercup.optimalResets_eq_iff`,
  `Hypercup.resetCondition_iff_nat`,
  `Hypercup.isLeast_solvesIn_of_isLeast_divisibility_and_reset`,
  `Hypercup.minMoves_eq`, `Hypercup.solves_thirstyMoves_optimalResets`.
- **Equal-block formula ($m \mid n$) and worked benchmarks**:
  `Hypercup.optimalResets_eq_zero_of_dvd`, `Hypercup.minMoves_eq_div_of_dvd`,
  `Hypercup.optimalResets_12_5_2`, `Hypercup.minMoves_12_5_2`,
  `Hypercup.optimalResets_8_6_2`, `Hypercup.minMoves_8_6_2`,
  `Hypercup.optimalResets_5_4_7`, `Hypercup.minMoves_5_4_7`,
  `Hypercup.initialResets_5_10`, `Hypercup.cupResets_eq_two_of_solves_5_4_7`,
  `Hypercup.optimalResets_5_3_2`, `Hypercup.minMoves_5_3_2`.
- **Six-case $2$-hypercup minimum-move formula**:
  `Hypercup.minMoves_two_even_even_of_two_mul_le`,
  `Hypercup.minMoves_two_odd_odd_of_two_mul_le`,
  `Hypercup.minMoves_two_even_odd_of_two_mul_le`,
  `Hypercup.minMoves_two_self`,
  `Hypercup.minMoves_two_same_parity_of_lt_two_mul`,
  `Hypercup.minMoves_two_even_odd_of_lt_two_mul`,
  `Hypercup.siuStewartMinMoves`, `Hypercup.siuStewartMinMoves_def`,
  `Hypercup.minMoves_two_eq_siuStewartMinMoves`,
  `Hypercup.siuStewart_table_sign_discrepancy_8_6`.

## Source correspondence

- `\label{thm:bigiff}` (solvability of the $(n, m, k)$ hypercup problem iff $\gcd(m, k) \mid n$,
  and specialization to $2$-hypercup parity): `Hypercup.isSolvable_iff_gcd_dvd`,
  `Hypercup.isSolvable_two_iff_even_or_odd`, `Hypercup.not_isSolvable_two_iff_odd_and_even`.
- `\label{thm:numberofmoves}` (minimum number of moves $M(n, m, k) = (n(k - 1) + j_\sigma k) / m$
  where $j_\sigma$ is the least nonnegative integer satisfying the divisibility and reset
  conditions): `Hypercup.optimalResets`, `Hypercup.minMoves`, `Hypercup.isLeast_minMoves`,
  `Hypercup.isLeast_optimalResets`,
  `Hypercup.isLeast_solvesIn_of_isLeast_divisibility_and_reset`, `Hypercup.minMoves_eq`,
  `Hypercup.solves_thirstyMoves_optimalResets`.
- Group-splitting minimum moves when $m \mid n$ and concrete benchmarks $(12, 5, 2)$, $(8, 6, 2)$,
  $(5, 4, 7)$, and $(5, 3, 2)$: `Hypercup.optimalResets_eq_zero_of_dvd`,
  `Hypercup.minMoves_eq_div_of_dvd`, `Hypercup.optimalResets_12_5_2`, `Hypercup.minMoves_12_5_2`,
  `Hypercup.optimalResets_8_6_2`, `Hypercup.minMoves_8_6_2`, `Hypercup.optimalResets_5_4_7`,
  `Hypercup.minMoves_5_4_7`, `Hypercup.initialResets_5_10`,
  `Hypercup.cupResets_eq_two_of_solves_5_4_7`, `Hypercup.optimalResets_5_3_2`,
  `Hypercup.minMoves_5_3_2`.
- `\label{tab:minmoves2cups}` (six-case Siu–Stewart minimum-move table for $2$-hypercups and
  agreement with `Hypercup.minMoves`): `Hypercup.minMoves_two_even_even_of_two_mul_le`,
  `Hypercup.minMoves_two_odd_odd_of_two_mul_le`,
  `Hypercup.minMoves_two_even_odd_of_two_mul_le`, `Hypercup.minMoves_two_self`,
  `Hypercup.minMoves_two_same_parity_of_lt_two_mul`,
  `Hypercup.minMoves_two_even_odd_of_lt_two_mul`, `Hypercup.siuStewartMinMoves`,
  `Hypercup.minMoves_two_eq_siuStewartMinMoves`,
  `Hypercup.siuStewart_table_sign_discrepancy_8_6`.

## Formalization Notes

- In `arXiv:2606.27148v1`, Row 2 (`2m > n`), Columns 1–2 (`n` even, `m` even; `n` odd, `m` odd) of
  `\label{tab:minmoves2cups}` print `$1$ if $m = n$` and `$3$ if $m > n$`. Under the standing
  assumption $m \le n$, the strict inequality $m > n$ is empty and reverses the intended inequality
  $m < n$; for example, on the paper's benchmark $(n, m, k) = (8, 6, 2)$ one has
  $1 \le 6 < 8 < 2 \cdot 6$ with minimum move count $3$
  (`Hypercup.siuStewart_table_sign_discrepancy_8_6`). Both
  `Hypercup.minMoves_two_same_parity_of_lt_two_mul` and `Hypercup.siuStewartMinMoves` use the
  repaired condition $m < n$.
-/

@[expose] public section

namespace Hypercup

/-! ### Solvability characterization and $2$-hypercup parity corollaries -/

/-- For $1 \le m \le n$ and $2 \le k$, the $(n, m, k)$ hypercup problem is solvable if and only if
$\gcd(m, k) \mid n$. -/
theorem isSolvable_iff_gcd_dvd {n m k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hk : 2 ≤ k) :
    IsSolvable n m k ↔ Nat.gcd m k ∣ n := by
  constructor
  · exact gcd_dvd_of_isSolvable (by omega)
  · intro hdvd
    obtain ⟨j, hdiv, hreset⟩ := exists_divisibility_and_reset_of_gcd_dvd hm hmn hk hdvd
    exact isSolvable_of_divisibility_and_reset hm hmn (by omega) hdiv hreset

/-- For $1 \le m \le n$, the $(n, m, 2)$ hypercup problem is solvable if and only if $n$ is even or
$m$ is odd. -/
theorem isSolvable_two_iff_even_or_odd {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    IsSolvable n m 2 ↔ Even n ∨ Odd m := by
  rw [isSolvable_iff_gcd_dvd hm hmn (by omega)]
  rcases Nat.even_or_odd m with hm_even | hm_odd
  · have hdvd2 : 2 ∣ m := even_iff_two_dvd.mp hm_even
    have hgcd : Nat.gcd m 2 = 2 := Nat.gcd_eq_right hdvd2
    have hnot_odd : ¬ Odd m := Nat.not_odd_iff_even.mpr hm_even
    rw [hgcd, ← even_iff_two_dvd]
    exact ⟨Or.inl, fun h ↦ h.resolve_right hnot_odd⟩
  · have hgcd : Nat.gcd m 2 = 1 := by
      have hdvd_m : Nat.gcd m 2 ∣ m := Nat.gcd_dvd_left m 2
      have hdvd_2 : Nat.gcd m 2 ∣ 2 := Nat.gcd_dvd_right m 2
      have hpos : 0 < Nat.gcd m 2 := Nat.gcd_pos_of_pos_right m (by omega)
      have hle : Nat.gcd m 2 ≤ 2 := Nat.le_of_dvd (by omega) hdvd_2
      rcases (show Nat.gcd m 2 = 1 ∨ Nat.gcd m 2 = 2 by omega) with h1 | h2
      · exact h1
      · rw [h2] at hdvd_m
        exact absurd (even_iff_two_dvd.mpr hdvd_m) (Nat.not_even_iff_odd.mpr hm_odd)
    rw [hgcd]
    exact ⟨fun _ ↦ Or.inr hm_odd, fun _ ↦ one_dvd n⟩

/-- For $1 \le m \le n$, the $(n, m, 2)$ hypercup problem is unsolvable if and only if $n$ is odd
and $m$ is even. -/
theorem not_isSolvable_two_iff_odd_and_even {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ¬ IsSolvable n m 2 ↔ Odd n ∧ Even m := by
  rw [isSolvable_two_iff_even_or_odd hm hmn, not_or, Nat.not_even_iff_odd, Nat.not_odd_iff_even]

/-! ### Optimal reset count and minimum move formula -/

/-- Least nonnegative reset count $j_\sigma$ satisfying both `DivisibilityCondition n m k j` and
`ResetCondition n m k j` (taking value `0` by `sInf` convention when no such `j` exists). -/
noncomputable def optimalResets (n m k : ℕ) : ℕ :=
  sInf {j : ℕ | DivisibilityCondition n m k j ∧ ResetCondition n m k j}

/-- Definitional unfolding of `optimalResets`. -/
theorem optimalResets_def (n m k : ℕ) :
    optimalResets n m k =
      sInf {j : ℕ | DivisibilityCondition n m k j ∧ ResetCondition n m k j} :=
  rfl

/-- Minimum number of moves $M(n, m, k)$ required to solve the $(n, m, k)$ hypercup problem
(taking value `0` by `sInf` convention when the problem is not solvable). -/
noncomputable def minMoves (n m k : ℕ) : ℕ :=
  sInf {r : ℕ | SolvesIn n m k r}

/-- Definitional unfolding of `minMoves`. -/
theorem minMoves_def (n m k : ℕ) :
    minMoves n m k = sInf {r : ℕ | SolvesIn n m k r} :=
  rfl

/-- Whenever the $(n, m, k)$ hypercup problem is solvable, `minMoves n m k` is the least natural
number `r` satisfying `SolvesIn n m k r`. -/
theorem isLeast_minMoves {n m k : ℕ} (hsol : IsSolvable n m k) :
    IsLeast {r : ℕ | SolvesIn n m k r} (minMoves n m k) := by
  have hne : {r : ℕ | SolvesIn n m k r}.Nonempty :=
    (isSolvable_iff_exists_solvesIn n m k).mp hsol
  rw [minMoves_def]
  exact ⟨Nat.sInf_mem hne, fun r hr ↦ Nat.sInf_le hr⟩

/-- Whenever the $(n, m, k)$ hypercup problem is solvable, it can be solved in `minMoves n m k`
moves. -/
theorem solvesIn_minMoves {n m k : ℕ} (hsol : IsSolvable n m k) :
    SolvesIn n m k (minMoves n m k) :=
  (isLeast_minMoves hsol).1

/-- Any move count `r` solving the $(n, m, k)$ hypercup problem satisfies `minMoves n m k ≤ r`. -/
theorem minMoves_le_of_solvesIn {n m k r : ℕ} (hr : SolvesIn n m k r) :
    minMoves n m k ≤ r := by
  rw [minMoves_def]
  exact Nat.sInf_le hr

/-- Given `SolvesIn n m k r`, the minimum move count `minMoves n m k` equals `r` if and only if
every solving move count `r'` satisfies `r ≤ r'`. -/
theorem minMoves_eq_iff {n m k r : ℕ} (hr : SolvesIn n m k r) :
    minMoves n m k = r ↔ ∀ r' : ℕ, SolvesIn n m k r' → r ≤ r' := by
  constructor
  · rintro rfl r' hr'
    exact minMoves_le_of_solvesIn hr'
  · intro hlow
    exact (isLeast_minMoves hr.isSolvable).unique ⟨hr, hlow⟩

/-- For $1 \le m \le n$ and $1 \le k$, whenever the $(n, m, k)$ hypercup problem is solvable,
`optimalResets n m k` is the least natural number `j` satisfying both
`DivisibilityCondition n m k j` and `ResetCondition n m k j`. -/
theorem isLeast_optimalResets {n m k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hk : 1 ≤ k)
    (hsol : IsSolvable n m k) :
    IsLeast {j : ℕ | DivisibilityCondition n m k j ∧ ResetCondition n m k j}
      (optimalResets n m k) := by
  obtain ⟨r, hr⟩ := (isSolvable_iff_exists_solvesIn n m k).mp hsol
  obtain ⟨j, hdiv, hreset, _⟩ := exists_divisibility_and_reset_of_solvesIn hm hmn hk hr
  have hne : {j' : ℕ | DivisibilityCondition n m k j' ∧ ResetCondition n m k j'}.Nonempty :=
    ⟨j, hdiv, hreset⟩
  rw [optimalResets_def]
  exact ⟨Nat.sInf_mem hne, fun j' hj' ↦ Nat.sInf_le hj'⟩

/-- For $1 \le m \le n$ and $1 \le k$, whenever the $(n, m, k)$ hypercup problem is solvable,
`optimalResets n m k` satisfies both `DivisibilityCondition` and `ResetCondition`. -/
theorem divisibility_and_reset_optimalResets {n m k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hk : 1 ≤ k)
    (hsol : IsSolvable n m k) :
    DivisibilityCondition n m k (optimalResets n m k) ∧
      ResetCondition n m k (optimalResets n m k) :=
  (isLeast_optimalResets hm hmn hk hsol).1

/-- Any natural number `j` satisfying both `DivisibilityCondition n m k j` and
`ResetCondition n m k j` is at least `optimalResets n m k`. -/
theorem optimalResets_le {n m k j : ℕ} (hdiv : DivisibilityCondition n m k j)
    (hreset : ResetCondition n m k j) :
    optimalResets n m k ≤ j := by
  rw [optimalResets_def]
  exact Nat.sInf_le ⟨hdiv, hreset⟩

/-- Given `j` satisfying `DivisibilityCondition n m k j` and `ResetCondition n m k j`,
`optimalResets n m k = j` if and only if no `j' < j` satisfies both conditions. -/
theorem optimalResets_eq_iff {n m k j : ℕ} (hdiv : DivisibilityCondition n m k j)
    (hreset : ResetCondition n m k j) :
    optimalResets n m k = j ↔
      ∀ j' < j, ¬ (DivisibilityCondition n m k j' ∧ ResetCondition n m k j') := by
  have hne : {j' : ℕ | DivisibilityCondition n m k j' ∧ ResetCondition n m k j'}.Nonempty :=
    ⟨j, hdiv, hreset⟩
  have hleast :
      IsLeast {j' : ℕ | DivisibilityCondition n m k j' ∧ ResetCondition n m k j'}
        (optimalResets n m k) := by
    rw [optimalResets_def]
    exact ⟨Nat.sInf_mem hne, fun j' hj' ↦ Nat.sInf_le hj'⟩
  constructor
  · rintro rfl j' hj' hcond
    have hle : optimalResets n m k ≤ j' := optimalResets_le hcond.1 hcond.2
    omega
  · intro hmin
    refine hleast.unique ⟨⟨hdiv, hreset⟩, fun j' hj' ↦ ?_⟩
    by_contra hlt
    exact hmin j' (Nat.lt_of_not_ge hlt) hj'

/-- Natural-number characterization of `ResetCondition n m k j` when $1 \le n$, rewriting
$\lceil j / n \rceil$ as $(j + n - 1) / n$. -/
theorem resetCondition_iff_nat {n m k j : ℕ} (hn : 1 ≤ n) :
    ResetCondition n m k j ↔
      (k - 1) + k * ((j + n - 1) / n) ≤ (n * (k - 1) + j * k) / m := by
  rw [resetCondition_iff, nat_ceil_div_eq j hn]

/-- For $1 \le m \le n$ and $2 \le k$, if `j` is the least natural number satisfying
`DivisibilityCondition n m k j` and `ResetCondition n m k j`, then $(n(k - 1) + j k) / m$ is the
least natural number `r` satisfying `SolvesIn n m k r`. -/
theorem isLeast_solvesIn_of_isLeast_divisibility_and_reset {n m k j : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hk : 2 ≤ k)
    (hj : IsLeast {j' : ℕ | DivisibilityCondition n m k j' ∧ ResetCondition n m k j'} j) :
    IsLeast {r : ℕ | SolvesIn n m k r} ((n * (k - 1) + j * k) / m) := by
  refine ⟨solvesIn_of_divisibility_and_reset hm hmn (by omega) hj.1.1 hj.1.2, ?_⟩
  intro r hr
  obtain ⟨j', hdiv', hreset', rfl⟩ :=
    exists_divisibility_and_reset_of_solvesIn hm hmn (by omega) hr
  have hjle : j ≤ j' := hj.2 ⟨hdiv', hreset'⟩
  exact Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_right k hjle) (n * (k - 1)))

/-- For $1 \le m \le n$ and $2 \le k$, if the $(n, m, k)$ hypercup problem is solvable, then the
minimum number of moves required is $(n(k - 1) + j_\sigma k) / m$, where
$j_\sigma = \mathrm{optimalResets}\; n\; m\; k$. -/
theorem minMoves_eq {n m k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hk : 2 ≤ k)
    (hsol : IsSolvable n m k) :
    minMoves n m k = (n * (k - 1) + optimalResets n m k * k) / m :=
  (isLeast_minMoves hsol).unique
    (isLeast_solvesIn_of_isLeast_divisibility_and_reset hm hmn hk
      (isLeast_optimalResets hm hmn (by omega) hsol))

/-- For $1 \le m \le n$ and $2 \le k$, whenever the $(n, m, k)$ hypercup problem is solvable,
`thirstyMoves n m k (optimalResets n m k)` solves the problem in `minMoves n m k` moves. -/
theorem solves_thirstyMoves_optimalResets {n m k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hk : 2 ≤ k)
    (hsol : IsSolvable n m k) :
    Solves n m k (thirstyMoves n m k (optimalResets n m k)) ∧
      (thirstyMoves n m k (optimalResets n m k)).length = minMoves n m k := by
  obtain ⟨hdiv, hreset⟩ := divisibility_and_reset_optimalResets hm hmn (by omega) hsol
  refine ⟨solves_thirstyMoves hm hmn (by omega) hdiv hreset, ?_⟩
  rw [length_thirstyMoves, minMoves_eq hm hmn hk hsol]

/-! ### Equal-block case ($m \mid n$) and concrete paper benchmarks -/

/-- When $1 \le m \le n$ and $m \mid n$, zero resets suffice (`optimalResets n m k = 0`). -/
theorem optimalResets_eq_zero_of_dvd {n m k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hdvd : m ∣ n) :
    optimalResets n m k = 0 := by
  have hdiv : DivisibilityCondition n m k 0 := by
    rw [divisibilityCondition_iff]
    simpa using dvd_mul_of_dvd_left hdvd (k - 1)
  have hreset : ResetCondition n m k 0 := by
    rw [resetCondition_iff, Nat.cast_zero, nat_ceil_div_zero_left]
    simp only [mul_zero, add_zero, zero_mul]
    calc
      k - 1 = m * (k - 1) / m := (Nat.mul_div_right (k - 1) hm).symm
      _ ≤ n * (k - 1) / m := Nat.div_le_div_right (Nat.mul_le_mul_right (k - 1) hmn)
  exact Nat.eq_zero_of_le_zero (optimalResets_le hdiv hreset)

/-- When $1 \le m$, $1 \le k$, and $m \mid n$, the minimum number of moves to solve the $(n, m, k)$
hypercup problem is $n(k - 1) / m$. -/
theorem minMoves_eq_div_of_dvd {n m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hdvd : m ∣ n) :
    minMoves n m k = n * (k - 1) / m := by
  rw [minMoves_eq_iff (solvesIn_div_of_dvd hm hk hdvd)]
  intro r hr
  obtain ⟨ms, rfl, hms⟩ := (solvesIn_def n m k r).mp hr
  exact div_le_length_of_solves hk hms

private lemma optimalResets_eq_of_nat {n m k j : ℕ} (hn : 1 ≤ n)
    (hcur : m ∣ n * (k - 1) + j * k ∧
      (k - 1) + k * ((j + n - 1) / n) ≤ (n * (k - 1) + j * k) / m)
    (hmin : ∀ j' < j, ¬ (m ∣ n * (k - 1) + j' * k ∧
      (k - 1) + k * ((j' + n - 1) / n) ≤ (n * (k - 1) + j' * k) / m)) :
    optimalResets n m k = j := by
  rw [← divisibilityCondition_iff, ← resetCondition_iff_nat hn] at hcur
  rw [optimalResets_eq_iff hcur.1 hcur.2]
  intro j' hj' hcond
  rw [divisibilityCondition_iff, resetCondition_iff_nat hn] at hcond
  exact hmin j' hj' hcond

/-- For the $(12, 5, 2)$ hypercup problem, the optimal reset count is $j_\sigma = 4$. -/
theorem optimalResets_12_5_2 : optimalResets 12 5 2 = 4 :=
  optimalResets_eq_of_nat (by omega) (by decide) (by decide)

/-- For the $(12, 5, 2)$ hypercup problem, the minimum number of moves is $4$. -/
theorem minMoves_12_5_2 : minMoves 12 5 2 = 4 := by
  have hsol : IsSolvable 12 5 2 :=
    (isSolvable_iff_gcd_dvd (by omega) (by omega) (by omega)).mpr (by decide)
  rw [minMoves_eq (by omega) (by omega) (by omega) hsol, optimalResets_12_5_2]

/-- For the $(8, 6, 2)$ hypercup problem, the optimal reset count is $j_\sigma = 5$. -/
theorem optimalResets_8_6_2 : optimalResets 8 6 2 = 5 :=
  optimalResets_eq_of_nat (by omega) (by decide) (by decide)

/-- For the $(8, 6, 2)$ hypercup problem, the minimum number of moves is $3$. -/
theorem minMoves_8_6_2 : minMoves 8 6 2 = 3 := by
  have hsol : IsSolvable 8 6 2 :=
    (isSolvable_iff_gcd_dvd (by omega) (by omega) (by omega)).mpr (by decide)
  rw [minMoves_eq (by omega) (by omega) (by omega) hsol, optimalResets_8_6_2]

/-- For the $(5, 4, 7)$ hypercup problem, the optimal reset count is $j_\sigma = 10$. -/
theorem optimalResets_5_4_7 : optimalResets 5 4 7 = 10 :=
  optimalResets_eq_of_nat (by omega) (by decide) (by decide)

/-- For the $(5, 4, 7)$ hypercup problem, the minimum number of moves is $25$. -/
theorem minMoves_5_4_7 : minMoves 5 4 7 = 25 := by
  have hsol : IsSolvable 5 4 7 :=
    (isSolvable_iff_gcd_dvd (by omega) (by omega) (by omega)).mpr (by decide)
  rw [minMoves_eq (by omega) (by omega) (by omega) hsol, optimalResets_5_4_7]

/-- Under the optimal reset budget $j_\sigma = 10$ for $n = 5$ hypercups, the balanced reset
assignment `initialResets 5 10` assigns exactly $2$ resets to every hypercup. -/
theorem initialResets_5_10 : ∀ c : Fin 5, initialResets 5 10 c = 2 := by
  intro c
  fin_cases c <;> decide

/-- In any $25$-move solution to the $(5, 4, 7)$ hypercup problem, every hypercup resets back to
state $0$ exactly twice. -/
theorem cupResets_eq_two_of_solves_5_4_7 {ms : List (Finset (Fin 5))}
    (hlen : ms.length = 25) (h : Solves 5 4 7 ms) (c : Fin 5) :
    cupResets 7 ms c = 2 := by
  have hmul := length_mul_eq_mul_pred_add_totalResets_mul (by omega) h
  have htot : totalResets (k := 7) ms = 10 := by omega
  have hsum : ∑ d : Fin 5, cupResets 7 ms d = 10 := by
    rw [sum_cupResets_eq_totalResets (by omega) h, htot]
  have hle : ∀ d ∈ (Finset.univ : Finset (Fin 5)), cupResets 7 ms d ≤ 2 := by
    intro d _
    have hrot := cupRotations_eq_pred_add_mul_cupResets (by omega) h d
    have hbd := cupRotations_le_length ms d
    omega
  have hsum_eq : ∑ d ∈ (Finset.univ : Finset (Fin 5)), cupResets 7 ms d =
      ∑ _d ∈ (Finset.univ : Finset (Fin 5)), 2 := by
    simpa using hsum
  exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq c (Finset.mem_univ c)

/-- For the $(5, 3, 2)$ hypercup problem, the optimal reset count is $j_\sigma = 2$. -/
theorem optimalResets_5_3_2 : optimalResets 5 3 2 = 2 :=
  optimalResets_eq_of_nat (by omega) (by decide) (by decide)

/-- For the $(5, 3, 2)$ hypercup problem, the minimum number of moves is $3$. -/
theorem minMoves_5_3_2 : minMoves 5 3 2 = 3 := by
  have hsol : IsSolvable 5 3 2 :=
    (isSolvable_iff_gcd_dvd (by omega) (by omega) (by omega)).mpr (by decide)
  rw [minMoves_eq (by omega) (by omega) (by omega) hsol, optimalResets_5_3_2]

/-! ### Six-case Siu–Stewart formula for $2$-hypercups -/

private lemma solvesIn_two_of_even_sub {n m r : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hle : n ≤ r * m) (heven : Even (r * m - n))
    (hres : 1 + 2 * ⌈(((r * m - n) / 2 : ℕ) : ℚ) / (n : ℚ)⌉₊ ≤ r) :
    SolvesIn n m 2 r := by
  let j : ℕ := (r * m - n) / 2
  have hj2 : j * 2 = r * m - n := by
    rcases heven with ⟨t, ht⟩
    omega
  have hsum : n * (2 - 1) + j * 2 = r * m := by omega
  have hdiv : DivisibilityCondition n m 2 j := by
    rw [divisibilityCondition_iff, hsum, Nat.mul_comm]
    exact dvd_mul_right m r
  have hdiv_eq : (n * (2 - 1) + j * 2) / m = r := by
    rw [hsum, Nat.mul_div_cancel r hm]
  have hreset : ResetCondition n m 2 j := by
    rw [resetCondition_iff, hdiv_eq]
    exact hres
  have hsol := solvesIn_of_divisibility_and_reset hm hmn (by omega) hdiv hreset
  rwa [hdiv_eq] at hsol

private lemma exists_reset_eq_of_solvesIn_two {n m r : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hr : SolvesIn n m 2 r) :
    ∃ j : ℕ, r * m = n + 2 * j ∧ 1 + 2 * ⌈(j : ℚ) / (n : ℚ)⌉₊ ≤ r := by
  obtain ⟨j, hdiv, hreset, rfl⟩ :=
    exists_divisibility_and_reset_of_solvesIn hm hmn (by omega) hr
  rw [divisibilityCondition_iff] at hdiv
  rw [resetCondition_iff] at hreset
  have hmul : (n * (2 - 1) + j * 2) / m * m = n * (2 - 1) + j * 2 := Nat.div_mul_cancel hdiv
  exact ⟨j, by omega, hreset⟩

/-- For $1 \le m$, $2 m \le n$, and $n, m$ both even, the minimum number of moves to solve the
$(n, m, 2)$ hypercup problem is $\lceil n / m \rceil$. -/
theorem minMoves_two_even_even_of_two_mul_le {n m : ℕ} (hm : 1 ≤ m) (h2m : 2 * m ≤ n)
    (hn_even : Even n) (hm_even : Even m) :
    minMoves n m 2 = ⌈(n : ℚ) / (m : ℚ)⌉₊ := by
  set r₀ : ℕ := ⌈(n : ℚ) / (m : ℚ)⌉₊
  have hn_pos : 0 < n := by omega
  have hmn : m ≤ n := by omega
  have hle : n ≤ r₀ * m := le_nat_ceil_div_mul hm
  have hr₀_ge2 : 2 ≤ r₀ := by
    have h1 : 1 < r₀ := (lt_nat_ceil_div_iff hm).mpr (by omega)
    omega
  have heven : Even (r₀ * m - n) := by
    rcases hn_even with ⟨a, ha⟩
    rcases hm_even with ⟨b, hb⟩
    have hrm : r₀ * m = r₀ * b + r₀ * b := by rw [hb]; ring
    exact ⟨r₀ * b - a, by omega⟩
  have hlt_m : r₀ * m - n < m := by
    have hsub : (r₀ - 1) * m < n := nat_ceil_div_sub_one_mul_lt hn_pos hm
    have hexp : (r₀ - 1) * m + m = r₀ * m := by
      calc
        (r₀ - 1) * m + m = (r₀ - 1 + 1) * m := (Nat.succ_mul (r₀ - 1) m).symm
        _ = r₀ * m := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have hsol₀ : SolvesIn n m 2 r₀ := by
    refine solvesIn_two_of_even_sub hm hmn hle heven ?_
    by_cases hj0 : (r₀ * m - n) / 2 = 0
    · rw [hj0, Nat.cast_zero, nat_ceil_div_zero_left]
      omega
    · have h2m_lt : 2 * m < n := by
        by_contra hge
        have heq_n : n = 2 * m := by omega
        have hr₀_le2 : r₀ ≤ 2 := (nat_ceil_div_le_iff hm).mpr (by omega)
        have hr₀_eq2 : r₀ = 2 := by omega
        have hr₀_mul : r₀ * m = 2 * m := by rw [hr₀_eq2]
        omega
      have hr₀_ge3 : 3 ≤ r₀ := by
        have h2 : 2 < r₀ := (lt_nat_ceil_div_iff hm).mpr h2m_lt
        omega
      have hceil_le1 : ⌈(((r₀ * m - n) / 2 : ℕ) : ℚ) / (n : ℚ)⌉₊ ≤ 1 :=
        (nat_ceil_div_le_iff hn_pos).mpr (by omega)
      omega
  rw [minMoves_eq_iff hsol₀]
  intro r hr
  obtain ⟨j, hrm, _⟩ := exists_reset_eq_of_solvesIn_two hm hmn hr
  exact (nat_ceil_div_le_iff hm).mpr (by omega)

/-- For $1 \le m$, $2 m \le n$, and $n, m$ both odd, the minimum number of moves to solve the
$(n, m, 2)$ hypercup problem is $2 \lceil (n - m) / (2 m) \rceil + 1$. -/
theorem minMoves_two_odd_odd_of_two_mul_le {n m : ℕ} (hm : 1 ≤ m) (h2m : 2 * m ≤ n)
    (hn_odd : Odd n) (hm_odd : Odd m) :
    minMoves n m 2 = 2 * ⌈((n - m : ℕ) : ℚ) / ((2 * m : ℕ) : ℚ)⌉₊ + 1 := by
  set q : ℕ := ⌈((n - m : ℕ) : ℚ) / ((2 * m : ℕ) : ℚ)⌉₊
  set r₀ : ℕ := 2 * q + 1
  have hn_pos : 0 < n := by omega
  have h2m_pos : 0 < 2 * m := by omega
  have hmn : m ≤ n := by omega
  have hq_pos : 0 < q := nat_ceil_div_pos (by omega) h2m_pos
  have hle_sub : n - m ≤ q * (2 * m) := le_nat_ceil_div_mul h2m_pos
  have hr₀_mul : r₀ * m = q * (2 * m) + m := by simp only [r₀]; ring
  have hle : n ≤ r₀ * m := by omega
  have heven : Even (r₀ * m - n) := by
    rcases hn_odd with ⟨a, ha⟩
    rcases hm_odd with ⟨b, hb⟩
    have hrm : r₀ * m = 2 * (2 * q * b + q + b) + 1 := by simp only [r₀, hb]; ring
    exact ⟨2 * q * b + q + b - a, by omega⟩
  have hlt_2m : r₀ * m - n < 2 * m := by
    have hsub : (q - 1) * (2 * m) < n - m :=
      nat_ceil_div_sub_one_mul_lt (j := n - m) (by omega) h2m_pos
    have hexp : (q - 1) * (2 * m) + 2 * m = q * (2 * m) := by
      calc
        (q - 1) * (2 * m) + 2 * m = (q - 1 + 1) * (2 * m) :=
          (Nat.succ_mul (q - 1) (2 * m)).symm
        _ = q * (2 * m) := by rw [Nat.sub_add_cancel hq_pos]
    omega
  have hsol₀ : SolvesIn n m 2 r₀ := by
    refine solvesIn_two_of_even_sub hm hmn hle heven ?_
    have hceil_le1 : ⌈(((r₀ * m - n) / 2 : ℕ) : ℚ) / (n : ℚ)⌉₊ ≤ 1 :=
      (nat_ceil_div_le_iff hn_pos).mpr (by omega)
    omega
  rw [minMoves_eq_iff hsol₀]
  intro r hr
  obtain ⟨j, hrm, _⟩ := exists_reset_eq_of_solvesIn_two hm hmn hr
  rcases Nat.even_or_odd r with ⟨q', rfl⟩ | ⟨q', rfl⟩
  · rcases hn_odd with ⟨a, ha⟩
    rcases hm_odd with ⟨b, hb⟩
    have hlhs : (q' + q') * m = 2 * (q' * m) := by ring
    omega
  · have hlhs : (2 * q' + 1) * m = q' * (2 * m) + m := by ring
    have hq_le : q ≤ q' := (nat_ceil_div_le_iff h2m_pos).mpr (by omega)
    omega

/-- For $1 \le m$, $2 m \le n$, $n$ even, and $m$ odd, the minimum number of moves to solve the
$(n, m, 2)$ hypercup problem is $2 \lceil n / (2 m) \rceil$. -/
theorem minMoves_two_even_odd_of_two_mul_le {n m : ℕ} (hm : 1 ≤ m) (h2m : 2 * m ≤ n)
    (hn_even : Even n) (hm_odd : Odd m) :
    minMoves n m 2 = 2 * ⌈(n : ℚ) / ((2 * m : ℕ) : ℚ)⌉₊ := by
  set q : ℕ := ⌈(n : ℚ) / ((2 * m : ℕ) : ℚ)⌉₊
  set r₀ : ℕ := 2 * q
  have hn_pos : 0 < n := by omega
  have h2m_pos : 0 < 2 * m := by omega
  have hmn : m ≤ n := by omega
  have hq_pos : 0 < q := nat_ceil_div_pos hn_pos h2m_pos
  have hr₀_mul : r₀ * m = q * (2 * m) := by simp only [r₀]; ring
  have hle : n ≤ r₀ * m := hr₀_mul ▸ le_nat_ceil_div_mul h2m_pos
  have heven : Even (r₀ * m - n) := by
    rcases hn_even with ⟨a, ha⟩
    have hrm : r₀ * m = q * m + q * m := by simp only [r₀]; ring
    exact ⟨q * m - a, by omega⟩
  have hlt_2m : r₀ * m - n < 2 * m := by
    have hsub : (q - 1) * (2 * m) < n := nat_ceil_div_sub_one_mul_lt hn_pos h2m_pos
    have hexp : (q - 1) * (2 * m) + 2 * m = q * (2 * m) := by
      calc
        (q - 1) * (2 * m) + 2 * m = (q - 1 + 1) * (2 * m) :=
          (Nat.succ_mul (q - 1) (2 * m)).symm
        _ = q * (2 * m) := by rw [Nat.sub_add_cancel hq_pos]
    omega
  have hsol₀ : SolvesIn n m 2 r₀ := by
    refine solvesIn_two_of_even_sub hm hmn hle heven ?_
    by_cases hj0 : (r₀ * m - n) / 2 = 0
    · rw [hj0, Nat.cast_zero, nat_ceil_div_zero_left]
      omega
    · have h2m_lt : 2 * m < n := by
        by_contra hge
        have heq_n : n = 2 * m := by omega
        have hq_le1 : q ≤ 1 := (nat_ceil_div_le_iff h2m_pos).mpr (by omega)
        have hq_eq1 : q = 1 := by omega
        have hr₀_eq : r₀ * m = 2 * m := by rw [hr₀_mul, hq_eq1, one_mul]
        omega
      have hq_ge2 : 2 ≤ q := by
        have h1 : 1 < q := (lt_nat_ceil_div_iff h2m_pos).mpr (by omega)
        omega
      have hceil_le1 : ⌈(((r₀ * m - n) / 2 : ℕ) : ℚ) / (n : ℚ)⌉₊ ≤ 1 :=
        (nat_ceil_div_le_iff hn_pos).mpr (by omega)
      omega
  rw [minMoves_eq_iff hsol₀]
  intro r hr
  obtain ⟨j, hrm, _⟩ := exists_reset_eq_of_solvesIn_two hm hmn hr
  rcases Nat.even_or_odd r with ⟨q', rfl⟩ | ⟨q', rfl⟩
  · have hlhs : (q' + q') * m = q' * (2 * m) := by ring
    have hq_le : q ≤ q' := (nat_ceil_div_le_iff h2m_pos).mpr (by omega)
    omega
  · rcases hn_even with ⟨a, ha⟩
    rcases hm_odd with ⟨b, hb⟩
    have hlhs : (2 * q' + 1) * m = 2 * (2 * q' * b + q' + b) + 1 := by rw [hb]; ring
    omega

/-- For $1 \le n$, the minimum number of moves to solve the $(n, n, 2)$ hypercup problem is $1$. -/
theorem minMoves_two_self {n : ℕ} (hn : 1 ≤ n) :
    minMoves n n 2 = 1 := by
  rw [minMoves_eq_div_of_dvd hn (by omega) (dvd_refl n), Nat.mul_one, Nat.div_self hn]

/-- For $1 \le m < n < 2 m$ with $n$ and $m$ of the same parity (both even or both odd), the
minimum number of moves to solve the $(n, m, 2)$ hypercup problem is $3$. -/
theorem minMoves_two_same_parity_of_lt_two_mul {n m : ℕ} (hm : 1 ≤ m) (hmlt : m < n)
    (h2m : n < 2 * m) (hpar : (Even n ∧ Even m) ∨ (Odd n ∧ Odd m)) :
    minMoves n m 2 = 3 := by
  have hn_pos : 0 < n := by omega
  have hmn : m ≤ n := by omega
  have heven : Even (3 * m - n) := by
    rcases hpar with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    · exact ⟨3 * b - a, by omega⟩
    · exact ⟨3 * b + 1 - a, by omega⟩
  have hsol₀ : SolvesIn n m 2 3 := by
    refine solvesIn_two_of_even_sub hm hmn (by omega) heven ?_
    have hceil_le1 : ⌈(((3 * m - n) / 2 : ℕ) : ℚ) / (n : ℚ)⌉₊ ≤ 1 :=
      (nat_ceil_div_le_iff hn_pos).mpr (by omega)
    omega
  rw [minMoves_eq_iff hsol₀]
  intro r hr
  obtain ⟨j, hrm, hres⟩ := exists_reset_eq_of_solvesIn_two hm hmn hr
  by_contra hlt3
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
  · omega
  · omega
  · have hj_pos : 0 < j := by omega
    have hceil_pos : 0 < ⌈(j : ℚ) / (n : ℚ)⌉₊ := nat_ceil_div_pos hj_pos hn_pos
    omega

/-- For $1 \le m \le n < 2 m$ with $n$ even and $m$ odd, the minimum number of moves to solve the
$(n, m, 2)$ hypercup problem is $2 \lceil n / (2(n - m)) \rceil$. -/
theorem minMoves_two_even_odd_of_lt_two_mul {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (h2m : n < 2 * m) (hn_even : Even n) (hm_odd : Odd m) :
    minMoves n m 2 = 2 * ⌈(n : ℚ) / ((2 * (n - m) : ℕ) : ℚ)⌉₊ := by
  have hmlt : m < n := by
    rcases hn_even with ⟨a, ha⟩
    rcases hm_odd with ⟨b, hb⟩
    omega
  have hn_pos : 0 < n := by omega
  have hd_pos : 0 < 2 * (n - m) := by omega
  set q : ℕ := ⌈(n : ℚ) / ((2 * (n - m) : ℕ) : ℚ)⌉₊
  set r₀ : ℕ := 2 * q
  have hq_ge2 : 2 ≤ q := by
    have h1 : 1 < q := (lt_nat_ceil_div_iff hd_pos).mpr (by omega)
    omega
  have hr₀_ge4 : 4 * m ≤ r₀ * m := Nat.mul_le_mul_right m (by omega)
  have hle : n ≤ r₀ * m := by omega
  have heven : Even (r₀ * m - n) := by
    rcases hn_even with ⟨a, ha⟩
    have hrm : r₀ * m = q * m + q * m := by simp only [r₀]; ring
    exact ⟨q * m - a, by omega⟩
  have hsol₀ : SolvesIn n m 2 r₀ := by
    refine solvesIn_two_of_even_sub hm hmn hle heven ?_
    have hq_mul : n ≤ q * (2 * (n - m)) := le_nat_ceil_div_mul hd_pos
    have hid1 : q * (2 * (n - m)) + r₀ * m = 2 * (q * n) := by
      calc
        q * (2 * (n - m)) + r₀ * m = 2 * (q * ((n - m) + m)) := by simp only [r₀]; ring
        _ = 2 * (q * n) := by rw [Nat.sub_add_cancel hmn]
    have hid2 : 2 * ((q - 1) * n) + 2 * n = 2 * (q * n) := by
      have hsub_add : (q - 1) * n + n = q * n := by
        calc
          (q - 1) * n + n = (q - 1 + 1) * n := (Nat.succ_mul (q - 1) n).symm
          _ = q * n := by rw [Nat.sub_add_cancel (by omega)]
      omega
    have hj_le : (r₀ * m - n) / 2 ≤ (q - 1) * n := by omega
    have hceil_le : ⌈(((r₀ * m - n) / 2 : ℕ) : ℚ) / (n : ℚ)⌉₊ ≤ q - 1 :=
      (nat_ceil_div_le_iff hn_pos).mpr hj_le
    omega
  rw [minMoves_eq_iff hsol₀]
  intro r hr
  obtain ⟨j, hrm, hres⟩ := exists_reset_eq_of_solvesIn_two hm hmn hr
  rcases Nat.even_or_odd r with ⟨q', rfl⟩ | ⟨q', rfl⟩
  · have hq'_pos : 1 ≤ q' := by omega
    have hceil_le : ⌈(j : ℚ) / (n : ℚ)⌉₊ ≤ q' - 1 := by omega
    have hj_le : j ≤ (q' - 1) * n := (nat_ceil_div_le_iff hn_pos).mp hceil_le
    have hlhs : (q' + q') * m = 2 * (q' * m) := by ring
    have hid1 : 2 * ((q' - 1) * n) + 2 * n = 2 * (q' * n) := by
      have hsub_add : (q' - 1) * n + n = q' * n := by
        calc
          (q' - 1) * n + n = (q' - 1 + 1) * n := (Nat.succ_mul (q' - 1) n).symm
          _ = q' * n := by rw [Nat.sub_add_cancel hq'_pos]
      omega
    have hid2 : q' * (2 * (n - m)) + 2 * (q' * m) = 2 * (q' * n) := by
      calc
        q' * (2 * (n - m)) + 2 * (q' * m) = 2 * (q' * ((n - m) + m)) := by ring
        _ = 2 * (q' * n) := by rw [Nat.sub_add_cancel hmn]
    have hn_le : n ≤ q' * (2 * (n - m)) := by omega
    have hq_le : q ≤ q' := (nat_ceil_div_le_iff hd_pos).mpr hn_le
    omega
  · rcases hn_even with ⟨a, ha⟩
    rcases hm_odd with ⟨b, hb⟩
    have hlhs : (2 * q' + 1) * m = 2 * (2 * q' * b + q' + b) + 1 := by rw [hb]; ring
    omega

/-- Closed-form minimum move count for the $(n, m, 2)$ hypercup problem from the six-case parity
and size-comparison formula (using the repaired condition `m < n` in the equal-parity subcase of
`n < 2 * m`, and returning `0` in the unsolvable case where `n` is odd and `m` is even). -/
def siuStewartMinMoves (n m : ℕ) : ℕ :=
  if 2 * m ≤ n then
    if Even n then
      if Even m then ⌈(n : ℚ) / (m : ℚ)⌉₊
      else 2 * ⌈(n : ℚ) / ((2 * m : ℕ) : ℚ)⌉₊
    else
      if Even m then 0
      else 2 * ⌈((n - m : ℕ) : ℚ) / ((2 * m : ℕ) : ℚ)⌉₊ + 1
  else
    if Even n then
      if Even m then
        if m = n then 1 else if m < n then 3 else 0
      else 2 * ⌈(n : ℚ) / ((2 * (n - m) : ℕ) : ℚ)⌉₊
    else
      if Even m then 0
      else
        if m = n then 1 else if m < n then 3 else 0

/-- Definitional unfolding of `siuStewartMinMoves`. -/
theorem siuStewartMinMoves_def (n m : ℕ) :
    siuStewartMinMoves n m =
      if 2 * m ≤ n then
        if Even n then
          if Even m then ⌈(n : ℚ) / (m : ℚ)⌉₊
          else 2 * ⌈(n : ℚ) / ((2 * m : ℕ) : ℚ)⌉₊
        else
          if Even m then 0
          else 2 * ⌈((n - m : ℕ) : ℚ) / ((2 * m : ℕ) : ℚ)⌉₊ + 1
      else
        if Even n then
          if Even m then
            if m = n then 1 else if m < n then 3 else 0
          else 2 * ⌈(n : ℚ) / ((2 * (n - m) : ℕ) : ℚ)⌉₊
        else
          if Even m then 0
          else
            if m = n then 1 else if m < n then 3 else 0 :=
  rfl

/-- For $1 \le m \le n$, whenever the $(n, m, 2)$ hypercup problem is solvable, `minMoves n m 2`
agrees with the six-case closed-form formula `siuStewartMinMoves n m`. -/
theorem minMoves_two_eq_siuStewartMinMoves {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hsol : IsSolvable n m 2) :
    minMoves n m 2 = siuStewartMinMoves n m := by
  have hpar := (isSolvable_two_iff_even_or_odd hm hmn).mp hsol
  rw [siuStewartMinMoves_def]
  by_cases h2m : 2 * m ≤ n
  · rw [ite_eq_left h2m]
    by_cases hn : Even n
    · rw [ite_eq_left hn]
      by_cases hm_ev : Even m
      · rw [ite_eq_left hm_ev]
        exact minMoves_two_even_even_of_two_mul_le hm h2m hn hm_ev
      · rw [ite_eq_right hm_ev]
        exact minMoves_two_even_odd_of_two_mul_le hm h2m hn (Nat.not_even_iff_odd.mp hm_ev)
    · rw [ite_eq_right hn]
      by_cases hm_ev : Even m
      · exact absurd hpar (not_or.mpr ⟨hn, Nat.not_odd_iff_even.mpr hm_ev⟩)
      · rw [ite_eq_right hm_ev]
        exact minMoves_two_odd_odd_of_two_mul_le hm h2m
          (Nat.not_even_iff_odd.mp hn) (Nat.not_even_iff_odd.mp hm_ev)
  · rw [ite_eq_right h2m]
    by_cases hn : Even n
    · rw [ite_eq_left hn]
      by_cases hm_ev : Even m
      · rw [ite_eq_left hm_ev]
        by_cases hmn_eq : m = n
        · rw [ite_eq_left hmn_eq]
          subst hmn_eq
          exact minMoves_two_self hm
        · have hmlt : m < n := by omega
          rw [ite_eq_right hmn_eq, ite_eq_left hmlt]
          exact minMoves_two_same_parity_of_lt_two_mul hm hmlt (by omega)
            (Or.inl ⟨hn, hm_ev⟩)
      · rw [ite_eq_right hm_ev]
        exact minMoves_two_even_odd_of_lt_two_mul hm hmn (by omega) hn
          (Nat.not_even_iff_odd.mp hm_ev)
    · rw [ite_eq_right hn]
      by_cases hm_ev : Even m
      · exact absurd hpar (not_or.mpr ⟨hn, Nat.not_odd_iff_even.mpr hm_ev⟩)
      · rw [ite_eq_right hm_ev]
        by_cases hmn_eq : m = n
        · rw [ite_eq_left hmn_eq]
          subst hmn_eq
          exact minMoves_two_self hm
        · have hmlt : m < n := by omega
          rw [ite_eq_right hmn_eq, ite_eq_left hmlt]
          exact minMoves_two_same_parity_of_lt_two_mul hm hmlt (by omega)
            (Or.inr ⟨Nat.not_even_iff_odd.mp hn, Nat.not_even_iff_odd.mp hm_ev⟩)

/-- Benchmark witness `(n, m, k) = (8, 6, 2)` showing that under $1 \le m \le n$ with $n < 2 m$
and $n, m$ both even, the problem is solvable in a minimum of $3$ moves even though neither
$m = n$ nor $m > n$ holds. -/
theorem siuStewart_table_sign_discrepancy_8_6 :
    1 ≤ (6 : ℕ) ∧ (6 : ℕ) ≤ 8 ∧ 8 < 2 * 6 ∧ Even 8 ∧ Even 6 ∧
      IsSolvable 8 6 2 ∧ minMoves 8 6 2 = 3 ∧ ¬ ((6 : ℕ) = 8 ∨ (6 : ℕ) > 8) := by
  refine ⟨by omega, by omega, by omega, by decide, by decide, ?_, minMoves_8_6_2, by omega⟩
  exact (isSolvable_iff_gcd_dvd (by omega) (by omega) (by omega)).mpr (by decide)

end Hypercup
