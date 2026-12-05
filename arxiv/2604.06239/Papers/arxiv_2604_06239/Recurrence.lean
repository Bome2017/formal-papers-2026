module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "The Domb Ap'ery-limit and a
   proof of the Ramanujan Machine conjecture Z2", arXiv:2604.06239,
   https://arxiv.org/abs/2604.06239. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Algebra.ContinuedFractions.Translations
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Domb Numbers, Companion Sequence, Discrete Wronskian, and Continuants

This module formalizes Sections 1 and 2 of Alex Shvets's paper *"The Domb Apéry-limit and a
proof of the Ramanujan Machine conjecture Z2"* (`arXiv:2604.06239`):

1. **Domb numbers (`dombNumber`)**: explicit binomial sum, initial values
   (`D_0 = 1, D_1 = 4, D_2 = 28, D_3 = 256`), and strict positivity (`dombNumber_pos`).
2. **Creative telescoping and three-term recurrence**: rational creative-telescoping certificate
   (`dombTelescopeCert`, `dombTelescopeCert_step`), the three-term recurrence in zero-based,
   shifted, and `1 ≤ n` forms (`dombNumber_recurrence_zero_base`, `dombNumber_recurrence`,
   `dombNumber_recurrence_shifted`), exponential upper bound `D_n ≤ 16^n`
   (`dombNumber_succ_le_sixteen_mul`, `dombNumber_le_pow_sixteen`), and polynomial-factor lower
   bound `16^n ≤ (n + 1)(2n + 1)^2 D_n` (`dombNumber_lower_bound`).
3. **Companion sequence (`dombCompanion`)**: the rational companion `B_n` with `B_0 = 0`,
   `B_1 = 1`, initial values (`B_2 = 9, B_3 = 2368 / 27`), recurrence, positivity, ratio
   monotonicity, exponential growth bound `B_n ≤ 16^n`, and uniform ratio bound.
4. **Discrete Wronskian and finite telescoping**: `dombWronskian`, closed form
   `W_n = -64^{n-1} / n^3` (`dombWronskian_eq`), increment formula (`dombCompanion_div_sub`),
   finite telescoping sum (`sum_domb_telescoping`), and summability of the series
   `∑ 64^n / (n^3 D_n D_{n-1})` (`summable_domb_telescoping_term`).
5. **Continued fraction and continuants**: `ramanujanZ2ContFract : GenContFract ℝ`, the integer-
   indexed continuant sequences `ramanujanZ2NumSeq` and `ramanujanZ2DenSeq`, identification with
   `D_{n+1}` and `B_{n+1}` (`ramanujanZ2ContFract_nums`, `ramanujanZ2ContFract_dens`,
   `ramanujanZ2ContFract_convs`), agreement with direct fraction evaluation
   (`ramanujanZ2ContFract_convs_eq_convs'`), and conditional deductions of the Domb sum and
   Ramanujan Machine conjecture Z2 from the Domb Apéry-limit (`domb_hasSum_of_apery_limit`,
   `domb_sum_of_apery_limit`, `ramanujan_z2_of_apery_limit`).

## Main declarations

- `Papers.arxiv_2604_06239.dombNumber`, `dombNumber_def`, `dombNumber_zero`, `dombNumber_one`,
  `dombNumber_two`, `dombNumber_three`, `dombNumber_pos`.
- `Papers.arxiv_2604_06239.dombTelescopeCert`, `dombTelescopeCert_step`,
  `dombNumber_recurrence_zero_base`, `dombNumber_recurrence`, `dombNumber_recurrence_shifted`,
  `dombNumber_succ_le_sixteen_mul`, `dombNumber_le_pow_sixteen`, `dombNumber_lower_bound`.
- `Papers.arxiv_2604_06239.dombCompanion`, `dombCompanion_zero`, `dombCompanion_one`,
  `dombCompanion_two`, `dombCompanion_three`, `dombCompanion_recurrence`,
  `dombCompanion_recurrence_shifted`, `dombCompanion_nonneg`, `dombCompanion_pos`,
  `dombCompanion_succ_le_sixteen_mul`, `dombCompanion_le_pow_sixteen`,
  `dombCompanion_div_dombNumber_le`.
- `Papers.arxiv_2604_06239.dombWronskian`, `dombWronskian_eq`, `dombCompanion_div_sub`,
  `sum_domb_telescoping`, `sum_domb_telescoping_real`, `summable_domb_telescoping_term`.
- `Papers.arxiv_2604_06239.ramanujanZ2ContFract`, `ramanujanZ2NumSeq`, `ramanujanZ2DenSeq`,
  `ramanujanZ2NumSeq_eq_dombNumber`, `ramanujanZ2DenSeq_eq_dombCompanion`,
  `ramanujanZ2ContFract_nums`, `ramanujanZ2ContFract_dens`, `ramanujanZ2ContFract_convs`,
  `ramanujanZ2ContFract_convs_eq_convs'`, `domb_hasSum_of_apery_limit`, `domb_sum_of_apery_limit`,
  `ramanujan_z2_of_apery_limit`.

## Source correspondence

- `domb_apery_lim.tex`, `\eqref{eq:Domb-def}`:
  `dombNumber`, `dombNumber_def`, `dombNumber_zero`, `dombNumber_one`, `dombNumber_two`,
  `dombNumber_three`, `dombNumber_pos`.
- `domb_apery_lim.tex`, `\eqref{eq:Domb-rec}` and
  `\eqref{eq:Domb-rec-shifted}`:
  `dombTelescopeCert`, `dombTelescopeCert_step`, `dombNumber_recurrence_zero_base`,
  `dombNumber_recurrence`, `dombNumber_recurrence_shifted`.
- `domb_apery_lim.tex`, `\eqref{eq:B-recurrence-intro}`:
  `dombCompanion`, `dombCompanion_zero`, `dombCompanion_one`, `dombCompanion_two`,
  `dombCompanion_recurrence`, `dombCompanion_recurrence_shifted`.
- `domb_apery_lim.tex`, `\label{lem:wronskian}` and
  `\eqref{eq:increment-ratio}`:
  `dombWronskian`, `dombWronskian_one`, `dombWronskian_succ`, `dombWronskian_eq`,
  `dombCompanion_div_sub`.
- `domb_apery_lim.tex`, `\label{cor:telescoping}` and
  `\eqref{eq:finite-telescoping}`:
  `sum_domb_telescoping`, `sum_domb_telescoping_real`.
- `domb_apery_lim.tex`,
  `\eqref{eq:continuant-rec}`, `\eqref{eq:continuants-Domb}`, `\eqref{eq:convergent-ratio}`:
  `ramanujanZ2PartDen`, `ramanujanZ2PartNum`, `ramanujanZ2ContFract`, `ramanujanZ2NumSeq`,
  `ramanujanZ2DenSeq`, `ramanujanZ2NumSeq_eq_dombNumber`, `ramanujanZ2DenSeq_eq_dombCompanion`,
  `ramanujanZ2ContFract_nums`, `ramanujanZ2ContFract_dens`, `ramanujanZ2ContFract_convs`.
- `domb_apery_lim.tex`, `\label{thm:C}` and `\label{thm:B}`
  (conditional on `\label{thm:A}`):
  `domb_hasSum_of_apery_limit`, `domb_sum_of_apery_limit`, `ramanujan_z2_of_apery_limit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_06239

/-! ### 1. Domb Numbers and Initial Values -/

/-- The `n`-th Domb number
$D_n = \sum_{k=0}^n \binom{n}{k}^2 \binom{2k}{k} \binom{2(n-k)}{n-k}$. -/
def dombNumber (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1),
    n.choose k ^ 2 * (2 * k).choose k * (2 * (n - k)).choose (n - k)

/-- Unfolding identity for `dombNumber`. -/
theorem dombNumber_def (n : ℕ) :
    dombNumber n =
      ∑ k ∈ Finset.range (n + 1),
        n.choose k ^ 2 * (2 * k).choose k * (2 * (n - k)).choose (n - k) := by
  rfl

/-- Base value $D_0 = 1$. -/
@[simp, grind =]
theorem dombNumber_zero : dombNumber 0 = 1 := by decide

/-- Value $D_1 = 4$. -/
@[simp, grind =]
theorem dombNumber_one : dombNumber 1 = 4 := by decide

/-- Value $D_2 = 28$. -/
@[simp, grind =]
theorem dombNumber_two : dombNumber 2 = 28 := by decide

/-- Value $D_3 = 256$. -/
@[simp, grind =]
theorem dombNumber_three : dombNumber 3 = 256 := by decide

/-- Every Domb number is strictly positive ($D_n \ge 1$). -/
theorem dombNumber_pos (n : ℕ) : 0 < dombNumber n := by
  rw [dombNumber_def, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, one_pow, mul_one, Nat.sub_zero, Nat.mul_zero, one_mul]
  exact Nat.add_pos_right _ (Nat.choose_pos (by omega))

/-- Every Domb number is nonzero. -/
theorem dombNumber_ne_zero (n : ℕ) : dombNumber n ≠ 0 :=
  (dombNumber_pos n).ne'

/-! ### 2. Creative Telescoping, Three-Term Recurrence, and Growth Bounds -/

/-- Creative-telescoping certificate $G(n, k) \in \mathbb{Q}$ for the Domb summands
$F(n, k) = \binom{n}{k}^2 \binom{2k}{k} \binom{2(n-k)}{n-k}$, satisfying
$(n + 1)^3 F(n + 1, k) - 2(2n + 1)(5n^2 + 5n + 2) F(n, k) + 64 n^3 F(n - 1, k)
  = G(n, k + 1) - G(n, k)$. -/
def dombTelescopeCert (n : ℕ) : ℕ → ℚ
  | 0 => 0
  | k + 1 =>
    let nz : ℚ := n
    let kz : ℚ := k
    (2 * (2 * kz + 1) *
        (-12 * nz ^ 3 + 26 * nz ^ 2 * kz + (3 + kz - 18 * kz ^ 2) * nz +
          (1 - kz + 4 * kz ^ 3)) / (2 * nz - 2 * kz - 1)) *
      ((n.choose k : ℚ) ^ 2 * ((2 * k).choose k : ℚ) * ((2 * (n - k)).choose (n - k) : ℚ))

/-- Value of `dombTelescopeCert` at $k = 0$. -/
@[simp, grind =]
theorem dombTelescopeCert_zero (n : ℕ) : dombTelescopeCert n 0 = 0 := by rfl

/-- Unfolding identity for `dombTelescopeCert` at successor indices. -/
@[simp, grind =]
theorem dombTelescopeCert_succ (n k : ℕ) :
    dombTelescopeCert n (k + 1) =
      (2 * (2 * (k : ℚ) + 1) *
          (-12 * (n : ℚ) ^ 3 + 26 * (n : ℚ) ^ 2 * (k : ℚ) +
            (3 + (k : ℚ) - 18 * (k : ℚ) ^ 2) * (n : ℚ) +
            (1 - (k : ℚ) + 4 * (k : ℚ) ^ 3)) / (2 * (n : ℚ) - 2 * (k : ℚ) - 1)) *
        ((n.choose k : ℚ) ^ 2 * ((2 * k).choose k : ℚ) * ((2 * (n - k)).choose (n - k) : ℚ)) := by
  rfl

private lemma rat_succ_choose_succ (a b : ℕ) :
    ((b : ℚ) + 1) * ((a + 1).choose (b + 1) : ℚ) = ((a : ℚ) + 1) * (a.choose b : ℚ) := by
  have hq : (((a + 1) * a.choose b : ℕ) : ℚ) = (((a + 1).choose (b + 1) * (b + 1) : ℕ) : ℚ) :=
    congrArg Nat.cast (Nat.add_one_mul_choose_eq a b)
  push_cast at hq
  linarith

private lemma rat_choose_succ (a b : ℕ) :
    ((b : ℚ) + 1) * (a.choose (b + 1) : ℚ) = ((a : ℚ) - (b : ℚ)) * (a.choose b : ℚ) := by
  by_cases hba : b < a
  · have hq : ((a.choose (b + 1) * (b + 1) : ℕ) : ℚ) = ((a.choose b * (a - b) : ℕ) : ℚ) :=
      congrArg Nat.cast (Nat.choose_succ_right_eq a b)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hba.le] at hq
    push_cast at hq
    linarith
  · obtain rfl | hlt := (Nat.not_lt.mp hba).eq_or_lt
    · simp
    · simp [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hlt)]

private lemma rat_succ_choose (a b : ℕ) (hba : b ≤ a) :
    ((a : ℚ) + 1 - (b : ℚ)) * ((a + 1).choose b : ℚ) = ((a : ℚ) + 1) * (a.choose b : ℚ) := by
  cases b with
  | zero => simp
  | succ i =>
    have h1 := rat_succ_choose_succ a i
    have h2 := rat_choose_succ a i
    have hi : ((i : ℚ) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hi
    push_cast
    linear_combination ((a : ℚ) - (i : ℚ)) * h1 - ((a : ℚ) + 1) * h2

private lemma rat_centralBinom_succ (a : ℕ) :
    ((a : ℚ) + 1) * ((2 * (a + 1)).choose (a + 1) : ℚ) =
      2 * (2 * (a : ℚ) + 1) * ((2 * a).choose a : ℚ) := by
  have hq : (((a + 1) * (2 * (a + 1)).choose (a + 1) : ℕ) : ℚ) =
      ((2 * (2 * a + 1) * (2 * a).choose a : ℕ) : ℚ) :=
    congrArg Nat.cast (Nat.succ_mul_centralBinom_succ a)
  push_cast at hq
  exact hq

/-- Creative-telescoping step identity for `dombTelescopeCert` over `ℚ`, valid for all
`n, k : ℕ`. -/
theorem dombTelescopeCert_step (n k : ℕ) :
    ((n + 1 : ℚ) ^ 3) * (((n + 1).choose k ^ 2 * (2 * k).choose k *
        (2 * (n + 1 - k)).choose (n + 1 - k) : ℕ) : ℚ) -
      2 * (2 * (n : ℚ) + 1) * (5 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2) *
        ((n.choose k ^ 2 * (2 * k).choose k * (2 * (n - k)).choose (n - k) : ℕ) : ℚ) +
      64 * ((n : ℚ) ^ 3) * (((n - 1).choose k ^ 2 * (2 * k).choose k *
        (2 * (n - 1 - k)).choose (n - 1 - k) : ℕ) : ℚ) =
    dombTelescopeCert n (k + 1) - dombTelescopeCert n k := by
  cases n with
  | zero =>
    rcases k with _ | _ | k
    · simp [dombTelescopeCert_zero, dombTelescopeCert_succ]; norm_num
    · simp [dombTelescopeCert_succ]; norm_num
    · simp [dombTelescopeCert_succ, Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2),
        Nat.choose_eq_zero_of_lt (by omega : 0 < k + 2),
        Nat.choose_eq_zero_of_lt (by omega : 0 < k + 1)]
  | succ m =>
    cases k with
    | zero =>
      simp only [Nat.choose_zero_right, one_pow, mul_one, Nat.sub_zero, Nat.mul_zero,
        Nat.add_sub_cancel, dombTelescopeCert_zero, dombTelescopeCert_succ, Nat.cast_zero]
      have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
      have hm2 : (m : ℚ) + 2 ≠ 0 := by positivity
      have hW1 : ((2 * (m + 1)).choose (m + 1) : ℚ) =
          (2 * (2 * (m : ℚ) + 1) * ((2 * m).choose m : ℚ)) / ((m : ℚ) + 1) := by
        have h := rat_centralBinom_succ m
        rw [eq_div_iff hm1]; linear_combination h
      have hW2 : ((2 * (m + 2)).choose (m + 2) : ℚ) =
          (2 * (2 * (m : ℚ) + 3) * ((2 * (m + 1)).choose (m + 1) : ℚ)) / ((m : ℚ) + 2) := by
        have h := rat_centralBinom_succ (m + 1)
        push_cast at h
        rw [eq_div_iff hm2]; linear_combination h
      push_cast
      rw [show 2 * (m + 1 + 1) = 2 * (m + 2) by omega,
        show m + 1 + 1 = m + 2 by omega, hW2, hW1,
        show 2 * ((m : ℚ) + 1) - 2 * 0 - 1 = 2 * (m : ℚ) + 1 by ring]
      have hden : 2 * (m : ℚ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    | succ j =>
      rcases lt_trichotomy (m + 1) j with hlt | heq | hlt
      · simp [dombTelescopeCert_succ,
          Nat.choose_eq_zero_of_lt (by omega : m + 2 < j + 1),
          Nat.choose_eq_zero_of_lt (by omega : m + 1 < j + 1),
          Nat.choose_eq_zero_of_lt (by omega : m < j + 1),
          Nat.choose_eq_zero_of_lt (by omega : m + 1 < j)]
      · subst heq
        have hz1 : (m + 1).choose (m + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hz2 : m.choose (m + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hm2 : (m : ℚ) + 2 ≠ 0 := by positivity
        have hW : ((2 * (m + 2)).choose (m + 2) : ℚ) =
            (2 * (2 * (m : ℚ) + 3) * ((2 * (m + 1)).choose (m + 1) : ℚ)) / ((m : ℚ) + 2) := by
          have h := rat_centralBinom_succ (m + 1)
          push_cast at h
          rw [eq_div_iff hm2]; linear_combination h
        simp only [dombTelescopeCert_succ, Nat.add_sub_cancel, hz1, hz2,
          show m + 1 + 1 = m + 2 by omega, Nat.choose_self, Nat.sub_self]
        push_cast
        rw [hW, show 2 * ((m : ℚ) + 1) - 2 * ((m : ℚ) + 1) - 1 = -1 by ring]
        field_simp
        ring
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with hjm_eq | hjm
        · subst hjm_eq
          have hz1 : j.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have hc1 : (j + 2).choose (j + 1) = j + 2 := Nat.choose_succ_self_right (j + 1)
          have hc3 : (j + 1).choose j = j + 1 := Nat.choose_succ_self_right j
          have hm1 : (j : ℚ) + 1 ≠ 0 := by positivity
          have hW : ((2 * (j + 1)).choose (j + 1) : ℚ) =
              (2 * (2 * (j : ℚ) + 1) * ((2 * j).choose j : ℚ)) / ((j : ℚ) + 1) := by
            have h := rat_centralBinom_succ j
            rw [eq_div_iff hm1]; linear_combination h
          simp only [dombTelescopeCert_succ, Nat.add_sub_cancel,
            show j + 1 + 1 = j + 2 by omega, hz1, hc1, Nat.choose_self, hc3,
            show j + 2 - (j + 1) = 1 by omega, show j + 1 - (j + 1) = 0 by omega,
            show j + 1 - j = 1 by omega]
          push_cast
          rw [Nat.choose_one_right 2, hW, show 2 * ((j : ℚ) + 1) - 2 * (j : ℚ) - 1 = 1 by ring]
          field_simp
          ring
        · obtain ⟨r, hr⟩ : ∃ r : ℕ, m = j + r + 1 := ⟨m - j - 1, by omega⟩
          subst hr
          have hs0 : j + r + 1 + 1 = j + r + 2 := by omega
          have hs0' : j + r + 2 + 1 = j + r + 3 := by omega
          have hs1 : j + r + 3 - (j + 1) = r + 2 := by omega
          have hs2 : j + r + 2 - (j + 1) = r + 1 := by omega
          have hs3 : j + r + 1 - (j + 1) = r := by omega
          have hs4 : j + r + 2 - j = r + 2 := by omega
          rw [show j + r + 1 + 1 - 1 = j + r + 1 by omega, hs0, hs0', hs1, hs2, hs3]
          simp only [dombTelescopeCert_succ]
          rw [hs2, hs4]
          set U : ℚ := ((j + r + 1).choose j : ℚ)
          set V : ℚ := ((2 * j).choose j : ℚ)
          set W : ℚ := ((2 * r).choose r : ℚ)
          have hj1 : (j : ℚ) + 1 ≠ 0 := by positivity
          have hr1 : (r : ℚ) + 1 ≠ 0 := by positivity
          have hr2 : (r : ℚ) + 2 ≠ 0 := by positivity
          have h2r1 : 2 * (r : ℚ) + 1 ≠ 0 := by positivity
          have h2r3 : 2 * (r : ℚ) + 3 ≠ 0 := by positivity
          have hU1 : ((j + r + 1).choose (j + 1) : ℚ) =
              (((r : ℚ) + 1) * U) / ((j : ℚ) + 1) := by
            have h := rat_choose_succ (j + r + 1) j
            push_cast at h
            rw [eq_div_iff hj1]; linear_combination h
          have hU2 : ((j + r + 2).choose j : ℚ) =
              (((j : ℚ) + (r : ℚ) + 2) * U) / ((r : ℚ) + 2) := by
            have h := rat_succ_choose (j + r + 1) j (by omega)
            push_cast at h
            rw [eq_div_iff hr2]; linear_combination h
          have hU3 : ((j + r + 2).choose (j + 1) : ℚ) =
              (((j : ℚ) + (r : ℚ) + 2) * U) / ((j : ℚ) + 1) := by
            have h := rat_succ_choose_succ (j + r + 1) j
            push_cast at h
            rw [eq_div_iff hj1]; linear_combination h
          have hU4 : ((j + r + 3).choose (j + 1) : ℚ) =
              ((j : ℚ) + (r : ℚ) + 3) * ((j : ℚ) + (r : ℚ) + 2) * U /
                (((j : ℚ) + 1) * ((r : ℚ) + 2)) := by
            have h := rat_succ_choose (j + r + 2) (j + 1) (by omega)
            push_cast at h
            rw [show j + r + 2 + 1 = j + r + 3 by omega, hU3] at h
            rw [eq_div_iff (mul_ne_zero hj1 hr2)]
            field_simp at h ⊢
            linear_combination h
          have hV1 : ((2 * (j + 1)).choose (j + 1) : ℚ) =
              (2 * (2 * (j : ℚ) + 1) * V) / ((j : ℚ) + 1) := by
            have h := rat_centralBinom_succ j
            rw [eq_div_iff hj1, mul_comm]; exact h
          have hW1 : ((2 * (r + 1)).choose (r + 1) : ℚ) =
              (2 * (2 * (r : ℚ) + 1) * W) / ((r : ℚ) + 1) := by
            have h := rat_centralBinom_succ r
            rw [eq_div_iff hr1, mul_comm]; exact h
          have hW2 : ((2 * (r + 2)).choose (r + 2) : ℚ) =
              (4 * (2 * (r : ℚ) + 3) * (2 * (r : ℚ) + 1) * W) /
                (((r : ℚ) + 2) * ((r : ℚ) + 1)) := by
            have h := rat_centralBinom_succ (r + 1)
            push_cast at h
            rw [hW1] at h
            rw [eq_div_iff (mul_ne_zero hr2 hr1)]
            field_simp at h ⊢
            linear_combination h
          push_cast
          rw [hU4, hU3, hU2, hU1, hV1, hW2, hW1,
            show 2 * ((j : ℚ) + (r : ℚ) + 2) - 2 * ((j : ℚ) + 1) - 1 = 2 * (r : ℚ) + 1 by ring,
            show 2 * ((j : ℚ) + (r : ℚ) + 2) - 2 * (j : ℚ) - 1 = 2 * (r : ℚ) + 3 by ring]
          field_simp
          ring

/-- Zero-based three-term recurrence for the Domb numbers over `ℤ`, valid for all `n : ℕ`
(with the $n = 0$ boundary term annihilated by $0^3$). -/
theorem dombNumber_recurrence_zero_base (n : ℕ) :
    ((n + 1 : ℤ) ^ 3) * (dombNumber (n + 1) : ℤ) =
      2 * (2 * (n : ℤ) + 1) * (5 * (n : ℤ) ^ 2 + 5 * (n : ℤ) + 2) * (dombNumber n : ℤ) -
        64 * ((n : ℤ) ^ 3) * (dombNumber (n - 1) : ℤ) := by
  have hsum : ∑ k ∈ Finset.range (n + 2),
      (((n + 1 : ℚ) ^ 3) * (((n + 1).choose k ^ 2 * (2 * k).choose k *
          (2 * (n + 1 - k)).choose (n + 1 - k) : ℕ) : ℚ) -
        2 * (2 * (n : ℚ) + 1) * (5 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2) *
          ((n.choose k ^ 2 * (2 * k).choose k * (2 * (n - k)).choose (n - k) : ℕ) : ℚ) +
        64 * ((n : ℚ) ^ 3) * (((n - 1).choose k ^ 2 * (2 * k).choose k *
          (2 * (n - 1 - k)).choose (n - 1 - k) : ℕ) : ℚ)) = 0 := by
    simp_rw [dombTelescopeCert_step, Finset.sum_range_sub (dombTelescopeCert n) (n + 2),
      dombTelescopeCert_zero, dombTelescopeCert_succ,
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
    simp
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hD1 : ∑ k ∈ Finset.range (n + 2),
      (((n + 1).choose k ^ 2 * (2 * k).choose k *
        (2 * (n + 1 - k)).choose (n + 1 - k) : ℕ) : ℚ) = (dombNumber (n + 1) : ℚ) := by
    rw [dombNumber_def, Nat.cast_sum]
  have hD0 : ∑ k ∈ Finset.range (n + 2),
      ((n.choose k ^ 2 * (2 * k).choose k * (2 * (n - k)).choose (n - k) : ℕ) : ℚ) =
      (dombNumber n : ℚ) := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), dombNumber_def,
      Nat.cast_sum]
    simp
  have hDm1 : 64 * ((n : ℚ) ^ 3) * ∑ k ∈ Finset.range (n + 2),
      (((n - 1).choose k ^ 2 * (2 * k).choose k *
        (2 * (n - 1 - k)).choose (n - 1 - k) : ℕ) : ℚ) =
      64 * ((n : ℚ) ^ 3) * (dombNumber (n - 1) : ℚ) := by
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m),
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self m)),
        dombNumber_def, Nat.cast_sum]
      simp
  rw [hD1, hD0, hDm1] at hsum
  have hq : ((n + 1 : ℚ) ^ 3) * (dombNumber (n + 1) : ℚ) =
      2 * (2 * (n : ℚ) + 1) * (5 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2) * (dombNumber n : ℚ) -
        64 * ((n : ℚ) ^ 3) * (dombNumber (n - 1) : ℚ) := by
    linarith
  exact_mod_cast hq

/-- Three-term recurrence for the Domb numbers over `ℤ` for all `n ≥ 1`. -/
theorem dombNumber_recurrence {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1 : ℤ) ^ 3) * (dombNumber (n + 1) : ℤ) =
      2 * (2 * (n : ℤ) + 1) * (5 * (n : ℤ) ^ 2 + 5 * (n : ℤ) + 2) * (dombNumber n : ℤ) -
        64 * ((n : ℤ) ^ 3) * (dombNumber (n - 1) : ℤ) := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m => exact dombNumber_recurrence_zero_base (m + 1)

/-- Shifted three-term recurrence for the Domb numbers over `ℤ` for all `n : ℕ`. -/
theorem dombNumber_recurrence_shifted (n : ℕ) :
    ((n + 2 : ℤ) ^ 3) * (dombNumber (n + 2) : ℤ) -
        (2 * (n : ℤ) + 3) * (10 * (n : ℤ) ^ 2 + 30 * (n : ℤ) + 24) *
          (dombNumber (n + 1) : ℤ) +
        64 * ((n + 1 : ℤ) ^ 3) * (dombNumber n : ℤ) = 0 := by
  have h := dombNumber_recurrence_zero_base (n + 1)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
  linarith

/-- Consecutive Domb numbers satisfy the ratio bound $D_{n+1} \le 16 D_n$ for all `n : ℕ`. -/
theorem dombNumber_succ_le_sixteen_mul (n : ℕ) : dombNumber (n + 1) ≤ 16 * dombNumber n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hrec := dombNumber_recurrence_zero_base (m + 1)
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hrec
    have hih : (dombNumber (m + 1) : ℤ) ≤ 16 * (dombNumber m : ℤ) := by exact_mod_cast ih
    have hD_nonneg : (0 : ℤ) ≤ (dombNumber (m + 1) : ℤ) := by positivity
    have h64 : 4 * ((m + 1 : ℤ) ^ 3) * (dombNumber (m + 1) : ℤ) ≤
        64 * ((m + 1 : ℤ) ^ 3) * (dombNumber m : ℤ) := by
      have hc : (0 : ℤ) ≤ 4 * ((m + 1 : ℤ) ^ 3) := by positivity
      linarith [mul_le_mul_of_nonneg_left hih hc]
    have hpoly : 2 * (2 * ((m : ℤ) + 1) + 1) * (5 * ((m : ℤ) + 1) ^ 2 + 5 * ((m : ℤ) + 1) + 2) -
        4 * ((m + 1 : ℤ) ^ 3) ≤ 16 * ((m + 1 + 1 : ℤ) ^ 3) := by
      have hdiff : 16 * ((m + 1 + 1 : ℤ) ^ 3) -
          (2 * (2 * ((m : ℤ) + 1) + 1) * (5 * ((m : ℤ) + 1) ^ 2 + 5 * ((m : ℤ) + 1) + 2) -
            4 * ((m + 1 : ℤ) ^ 3)) =
          18 * ((m : ℤ) + 1) ^ 2 + 30 * ((m : ℤ) + 1) + 12 := by ring
      have hp : (0 : ℤ) ≤ 18 * ((m : ℤ) + 1) ^ 2 + 30 * ((m : ℤ) + 1) + 12 := by positivity
      linarith
    have hmul : ((m + 1 + 1 : ℤ) ^ 3) * (dombNumber (m + 2) : ℤ) ≤
        ((m + 1 + 1 : ℤ) ^ 3) * (16 * (dombNumber (m + 1) : ℤ)) := by
      have hstep := mul_le_mul_of_nonneg_right hpoly hD_nonneg
      linarith
    have hle : (dombNumber (m + 2) : ℤ) ≤ ((16 * dombNumber (m + 1) : ℕ) : ℤ) := by
      push_cast
      exact le_of_mul_le_mul_left hmul (by positivity : (0 : ℤ) < ((m : ℤ) + 1 + 1) ^ 3)
    exact Nat.cast_le.mp hle

/-- Exponential upper bound $D_n \le 16^n$ for all `n : ℕ`. -/
theorem dombNumber_le_pow_sixteen (n : ℕ) : dombNumber n ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    calc
      dombNumber (m + 1) ≤ 16 * dombNumber m := dombNumber_succ_le_sixteen_mul m
      _ ≤ 16 * 16 ^ m := Nat.mul_le_mul_left 16 ih
      _ = 16 ^ (m + 1) := by ring

private lemma four_pow_le_succ_mul_centralBinom (k : ℕ) :
    4 ^ k ≤ (2 * k + 1) * (2 * k).choose k := by
  calc
    4 ^ k = 2 ^ (2 * k) := by rw [show 4 = 2 ^ 2 by rfl, ← pow_mul]
    _ = ∑ j ∈ Finset.range (2 * k + 1), (2 * k).choose j := (Nat.sum_range_choose (2 * k)).symm
    _ ≤ ∑ _j ∈ Finset.range (2 * k + 1), (2 * k).choose k :=
      Finset.sum_le_sum fun j _hj ↦ Nat.choose_le_centralBinom j k
    _ = (2 * k + 1) * (2 * k).choose k := by simp

/-- Polynomial-factor exponential lower bound $16^n \le (n + 1)(2n + 1)^2 D_n$ for all
`n : ℕ`. -/
theorem dombNumber_lower_bound (n : ℕ) :
    16 ^ n ≤ (n + 1) * (2 * n + 1) ^ 2 * dombNumber n := by
  have h1 : 4 ^ n * (2 * n).choose n ≤ (2 * n + 1) ^ 2 * dombNumber n := by
    rw [← Nat.sum_range_choose_sq n, Finset.mul_sum, dombNumber_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcb1 : 4 ^ k ≤ (2 * n + 1) * (2 * k).choose k :=
      (four_pow_le_succ_mul_centralBinom k).trans (Nat.mul_le_mul_right _ (by omega))
    have hcb2 : 4 ^ (n - k) ≤ (2 * n + 1) * (2 * (n - k)).choose (n - k) :=
      (four_pow_le_succ_mul_centralBinom (n - k)).trans (Nat.mul_le_mul_right _ (by omega))
    have hprod : 4 ^ n ≤ (2 * n + 1) ^ 2 *
        ((2 * k).choose k * (2 * (n - k)).choose (n - k)) := by
      calc
        4 ^ n = 4 ^ k * 4 ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hk_le]
        _ ≤ ((2 * n + 1) * (2 * k).choose k) *
              ((2 * n + 1) * (2 * (n - k)).choose (n - k)) := Nat.mul_le_mul hcb1 hcb2
        _ = (2 * n + 1) ^ 2 * ((2 * k).choose k * (2 * (n - k)).choose (n - k)) := by ring
    calc
      4 ^ n * n.choose k ^ 2
          ≤ (2 * n + 1) ^ 2 * ((2 * k).choose k * (2 * (n - k)).choose (n - k)) *
              n.choose k ^ 2 := Nat.mul_le_mul_right _ hprod
      _ = (2 * n + 1) ^ 2 *
            (n.choose k ^ 2 * (2 * k).choose k * (2 * (n - k)).choose (n - k)) := by ring
  have h2 : 4 ^ n ≤ (n + 1) * (2 * n).choose n := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (n + 1)) (f := fun k ↦ n.choose k)
    rw [Finset.card_range, Nat.sum_range_choose, Nat.sum_range_choose_sq] at hcs
    calc
      4 ^ n = (2 ^ n) ^ 2 := by rw [show 4 = 2 ^ 2 by rfl, pow_right_comm]
      _ ≤ (n + 1) * (2 * n).choose n := hcs
  calc
    16 ^ n = 4 ^ n * 4 ^ n := by rw [show 16 = 4 * 4 by rfl, mul_pow]
    _ ≤ 4 ^ n * ((n + 1) * (2 * n).choose n) := Nat.mul_le_mul_left _ h2
    _ = (n + 1) * (4 ^ n * (2 * n).choose n) := by ring
    _ ≤ (n + 1) * ((2 * n + 1) ^ 2 * dombNumber n) := Nat.mul_le_mul_left _ h1
    _ = (n + 1) * (2 * n + 1) ^ 2 * dombNumber n := by ring

/-- Cubic-factor exponential lower bound $16^n \le (2n + 1)^3 D_n$ for all `n : ℕ`. -/
theorem dombNumber_lower_bound_cube (n : ℕ) :
    16 ^ n ≤ (2 * n + 1) ^ 3 * dombNumber n := by
  calc
    16 ^ n ≤ (n + 1) * (2 * n + 1) ^ 2 * dombNumber n := dombNumber_lower_bound n
    _ ≤ (2 * n + 1) * (2 * n + 1) ^ 2 * dombNumber n := by gcongr; omega
    _ = (2 * n + 1) ^ 3 * dombNumber n := by ring

/-! ### 3. Companion Sequence -/

/-- The rational companion sequence $B_n \in \mathbb{Q}$ defined by $B_0 = 0$, $B_1 = 1$, and
$(n + 1)^3 B_{n+1} = 2(2n + 1)(5n^2 + 5n + 2) B_n - 64 n^3 B_{n-1}$ for $n \ge 1$. -/
def dombCompanion : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    let k : ℚ := n + 1
    (2 * (2 * k + 1) * (5 * k ^ 2 + 5 * k + 2) * dombCompanion (n + 1) -
      64 * k ^ 3 * dombCompanion n) / (k + 1) ^ 3

/-- Base value $B_0 = 0$. -/
@[simp, grind =]
theorem dombCompanion_zero : dombCompanion 0 = 0 := by rfl

/-- Base value $B_1 = 1$. -/
@[simp, grind =]
theorem dombCompanion_one : dombCompanion 1 = 1 := by rfl

/-- Value $B_2 = 9$. -/
@[simp, grind =]
theorem dombCompanion_two : dombCompanion 2 = 9 := by
  norm_num [dombCompanion]

/-- Value $B_3 = 2368 / 27$. -/
@[simp, grind =]
theorem dombCompanion_three : dombCompanion 3 = 2368 / 27 := by
  norm_num [dombCompanion]

/-- Three-term recurrence for `dombCompanion` for all `n ≥ 1`. -/
theorem dombCompanion_recurrence {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1 : ℚ) ^ 3) * dombCompanion (n + 1) =
      2 * (2 * (n : ℚ) + 1) * (5 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2) * dombCompanion n -
        64 * ((n : ℚ) ^ 3) * dombCompanion (n - 1) := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m =>
    dsimp [dombCompanion]
    have hden : (((m : ℚ) + 1 + 1) ^ 3) ≠ 0 := by positivity
    push_cast
    field_simp

/-- Shifted three-term recurrence for `dombCompanion` for all `n : ℕ`. -/
theorem dombCompanion_recurrence_shifted (n : ℕ) :
    ((n + 2 : ℚ) ^ 3) * dombCompanion (n + 2) -
        (2 * (n : ℚ) + 3) * (10 * (n : ℚ) ^ 2 + 30 * (n : ℚ) + 24) * dombCompanion (n + 1) +
        64 * ((n + 1 : ℚ) ^ 3) * dombCompanion n = 0 := by
  have h := dombCompanion_recurrence (show 1 ≤ n + 1 by omega)
  rw [Nat.add_sub_cancel] at h
  push_cast at h ⊢
  linarith

/-! ### 4. Discrete Wronskian, Growth Bounds, and Finite Telescoping -/

/-- Discrete Wronskian $W_n = D_n B_{n-1} - D_{n-1} B_n$ for $n \ge 1$. -/
def dombWronskian (n : ℕ) : ℚ :=
  (dombNumber n : ℚ) * dombCompanion (n - 1) - (dombNumber (n - 1) : ℚ) * dombCompanion n

/-- Unfolding identity for `dombWronskian`. -/
theorem dombWronskian_def (n : ℕ) :
    dombWronskian n =
      (dombNumber n : ℚ) * dombCompanion (n - 1) -
        (dombNumber (n - 1) : ℚ) * dombCompanion n := by
  rfl

/-- Base value $W_1 = D_1 B_0 - D_0 B_1 = -1$. -/
@[simp, grind =]
theorem dombWronskian_one : dombWronskian 1 = -1 := by
  simp [dombWronskian_def]

/-- Multiplicative step law $W_{n+1} = \frac{64 n^3}{(n+1)^3} W_n$ for all `n ≥ 1`. -/
theorem dombWronskian_succ {n : ℕ} (hn : 1 ≤ n) :
    dombWronskian (n + 1) = (64 * (n : ℚ) ^ 3 / ((n : ℚ) + 1) ^ 3) * dombWronskian n := by
  have hD : ((n + 1 : ℚ) ^ 3) * (dombNumber (n + 1) : ℚ) =
      2 * (2 * (n : ℚ) + 1) * (5 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2) * (dombNumber n : ℚ) -
        64 * ((n : ℚ) ^ 3) * (dombNumber (n - 1) : ℚ) := by
    exact_mod_cast dombNumber_recurrence hn
  have hB := dombCompanion_recurrence hn
  have hden : ((n : ℚ) + 1) ^ 3 ≠ 0 := by positivity
  rw [dombWronskian_def, Nat.add_sub_cancel, dombWronskian_def]
  field_simp
  linear_combination (dombCompanion n) * hD - (dombNumber n : ℚ) * hB

/-- Closed form $W_n = -\frac{64^{n-1}}{n^3}$ for the discrete Wronskian for all `n ≥ 1`. -/
theorem dombWronskian_eq (n : ℕ) (hn : 1 ≤ n) :
    dombWronskian n = -(64 ^ (n - 1) : ℚ) / (n : ℚ) ^ 3 := by
  induction n with
  | zero => exact absurd hn (by decide)
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hk : 1 ≤ k + 1 := Nat.succ_pos k
      rw [dombWronskian_succ hk, ih hk, Nat.add_sub_cancel]
      have h1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have h2 : ((k + 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
      push_cast
      rw [show (k : ℚ) + 1 + 1 = ((k + 1 : ℕ) : ℚ) + 1 by push_cast; ring,
        show (64 : ℚ) ^ (k + 1) = 64 * (64 : ℚ) ^ k by rw [pow_succ']]
      field_simp

/-- Consecutive ratio increment identity
$\frac{B_n}{D_n} - \frac{B_{n-1}}{D_{n-1}} = \frac{64^{n-1}}{n^3 D_n D_{n-1}}$ for all `n ≥ 1`. -/
theorem dombCompanion_div_sub (n : ℕ) (hn : 1 ≤ n) :
    dombCompanion n / (dombNumber n : ℚ) - dombCompanion (n - 1) / (dombNumber (n - 1) : ℚ) =
      (64 : ℚ) ^ (n - 1) /
        ((n : ℚ) ^ 3 * (dombNumber n : ℚ) * (dombNumber (n - 1) : ℚ)) := by
  have hDn : (dombNumber n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (dombNumber_ne_zero n)
  have hDm : (dombNumber (n - 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (dombNumber_ne_zero (n - 1))
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnum : dombCompanion n * (dombNumber (n - 1) : ℚ) -
      (dombNumber n : ℚ) * dombCompanion (n - 1) = -dombWronskian n := by
    rw [dombWronskian_def]; ring
  rw [div_sub_div _ _ hDn hDm, hnum, dombWronskian_eq n hn]
  field_simp

/-- The ratio sequence $B_n / D_n$ is strictly increasing: $B_n / D_n < B_{n+1} / D_{n+1}$
for all `n : ℕ`. -/
theorem dombCompanion_div_lt_succ (n : ℕ) :
    dombCompanion n / (dombNumber n : ℚ) < dombCompanion (n + 1) / (dombNumber (n + 1) : ℚ) := by
  have hinc := dombCompanion_div_sub (n + 1) (Nat.succ_pos n)
  rw [Nat.add_sub_cancel] at hinc
  have hDn : (0 : ℚ) < (dombNumber n : ℚ) := Nat.cast_pos.mpr (dombNumber_pos n)
  have hDn1 : (0 : ℚ) < (dombNumber (n + 1) : ℚ) := Nat.cast_pos.mpr (dombNumber_pos (n + 1))
  have hpos : (0 : ℚ) < (64 : ℚ) ^ n /
      (((n + 1 : ℕ) : ℚ) ^ 3 * (dombNumber (n + 1) : ℚ) * (dombNumber n : ℚ)) := by
    positivity
  linarith

/-- For every `n ≥ 1`, the companion number $B_n$ is strictly positive. -/
theorem dombCompanion_pos {n : ℕ} (hn : 1 ≤ n) : 0 < dombCompanion n := by
  have hratio : 0 < dombCompanion n / (dombNumber n : ℚ) := by
    induction n with
    | zero => exact absurd hn (by decide)
    | succ m ih =>
      cases m with
      | zero => simp
      | succ k => exact (ih (Nat.succ_pos k)).trans (dombCompanion_div_lt_succ (k + 1))
  have hDn : (0 : ℚ) < (dombNumber n : ℚ) := Nat.cast_pos.mpr (dombNumber_pos n)
  exact (div_pos_iff_of_pos_right hDn).mp hratio

/-- Every companion number $B_n$ is nonnegative. -/
theorem dombCompanion_nonneg (n : ℕ) : 0 ≤ dombCompanion n := by
  cases n with
  | zero => simp
  | succ m => exact (dombCompanion_pos (Nat.succ_pos m)).le

/-- Consecutive companion numbers satisfy $B_{n+1} \le 16 B_n$ for all `n ≥ 1`. -/
theorem dombCompanion_succ_le_sixteen_mul {n : ℕ} (hn : 1 ≤ n) :
    dombCompanion (n + 1) ≤ 16 * dombCompanion n := by
  induction n with
  | zero => exact absurd hn (by decide)
  | succ m ih =>
    cases m with
    | zero => norm_num [dombCompanion_one, dombCompanion_two]
    | succ k =>
      have hrec := dombCompanion_recurrence (show 1 ≤ k + 2 by omega)
      have hih := ih (Nat.succ_pos k)
      have hB_nn : 0 ≤ dombCompanion (k + 2) := dombCompanion_nonneg (k + 2)
      have h64 : 4 * ((k + 2 : ℚ) ^ 3) * dombCompanion (k + 2) ≤
          64 * ((k + 2 : ℚ) ^ 3) * dombCompanion (k + 1) := by
        have hc : (0 : ℚ) ≤ 4 * ((k + 2 : ℚ) ^ 3) := by positivity
        linarith [mul_le_mul_of_nonneg_left hih hc]
      have hpoly :
          2 * (2 * ((k : ℚ) + 2) + 1) * (5 * ((k : ℚ) + 2) ^ 2 + 5 * ((k : ℚ) + 2) + 2) -
            4 * ((k + 2 : ℚ) ^ 3) ≤ 16 * ((k + 3 : ℚ) ^ 3) := by
        have hdiff : 16 * (((k : ℚ) + 3) ^ 3) -
            (2 * (2 * ((k : ℚ) + 2) + 1) * (5 * ((k : ℚ) + 2) ^ 2 + 5 * ((k : ℚ) + 2) + 2) -
              4 * (((k : ℚ) + 2) ^ 3)) =
            18 * ((k : ℚ) + 2) ^ 2 + 30 * ((k : ℚ) + 2) + 12 := by ring
        have hp : (0 : ℚ) ≤ 18 * ((k : ℚ) + 2) ^ 2 + 30 * ((k : ℚ) + 2) + 12 := by positivity
        linarith
      have hmul : ((k + 3 : ℚ) ^ 3) * dombCompanion (k + 3) ≤
          ((k + 3 : ℚ) ^ 3) * (16 * dombCompanion (k + 2)) := by
        have hstep := mul_le_mul_of_nonneg_right hpoly hB_nn
        rw [show k + 1 + 1 - 1 = k + 1 by omega] at hrec
        push_cast at hrec
        linarith
      exact le_of_mul_le_mul_left hmul (by positivity : (0 : ℚ) < ((k : ℚ) + 3) ^ 3)

/-- Exponential upper bound $B_n \le 16^n$ in `ℚ` for all `n : ℕ`. -/
theorem dombCompanion_le_pow_sixteen (n : ℕ) : dombCompanion n ≤ (16 : ℚ) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ k =>
      calc
        dombCompanion (k + 2) ≤ 16 * dombCompanion (k + 1) :=
          dombCompanion_succ_le_sixteen_mul (Nat.succ_pos k)
        _ ≤ 16 * (16 : ℚ) ^ (k + 1) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (16 : ℚ) ^ (k + 2) := by ring

/-- Exponential upper bound $B_n \le 16^n$ in `ℝ` for all `n : ℕ`. -/
theorem dombCompanion_le_pow_sixteen_real (n : ℕ) : (dombCompanion n : ℝ) ≤ (16 : ℝ) ^ n := by
  exact_mod_cast dombCompanion_le_pow_sixteen n

/-- Finite telescoping identity over `ℚ`:
$\sum_{n=1}^N \frac{64^n}{n^3 D_n D_{n-1}} = 64 \frac{B_N}{D_N}$ for all `N ≥ 1`. -/
theorem sum_domb_telescoping (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N,
        (64 : ℚ) ^ n / ((n : ℚ) ^ 3 * (dombNumber n : ℚ) * (dombNumber (n - 1) : ℚ)) =
      64 * (dombCompanion N / (dombNumber N : ℚ)) := by
  induction N with
  | zero => exact absurd hN (by decide)
  | succ m ih =>
    cases m with
    | zero => simp [Finset.Icc_self]; ring
    | succ k =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 2), ih (Nat.succ_pos k)]
      have hinc := dombCompanion_div_sub (k + 2) (by omega)
      rw [show k + 1 + 1 - 1 = k + 1 by omega] at hinc
      have hpow : (64 : ℚ) ^ (k + 2) = 64 * (64 : ℚ) ^ (k + 1) := by rw [pow_succ']
      rw [show k + 1 + 1 = k + 2 by omega, show k + 2 - 1 = k + 1 by omega,
        hpow, mul_div_assoc, ← hinc]
      ring

/-- Finite telescoping identity over `ℝ`:
$\sum_{n=1}^N \frac{64^n}{n^3 D_n D_{n-1}} = 64 \frac{B_N}{D_N}$ for all `N ≥ 1`. -/
theorem sum_domb_telescoping_real (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N,
        (64 : ℝ) ^ n / ((n : ℝ) ^ 3 * (dombNumber n : ℝ) * (dombNumber (n - 1) : ℝ)) =
      64 * ((dombCompanion N : ℝ) / (dombNumber N : ℝ)) := by
  have hq := congrArg (Rat.cast : ℚ → ℝ) (sum_domb_telescoping N hN)
  push_cast at hq
  exact hq

private lemma nat_cube_le_four_mul_two_pow (n : ℕ) : n ^ 3 ≤ 4 * 2 ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rcases Nat.lt_or_ge m 4 with hm | hm
    · interval_cases m <;> decide
    · have hstep : (m + 1) ^ 3 ≤ 2 * m ^ 3 := by
        zify
        have hmz : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
        have hdiff : 2 * (m : ℤ) ^ 3 - ((m : ℤ) + 1) ^ 3 =
            ((m : ℤ) - 4) * ((m : ℤ) ^ 2 + (m : ℤ) + 1) + 3 := by ring
        have hpos : (0 : ℤ) ≤ ((m : ℤ) - 4) * ((m : ℤ) ^ 2 + (m : ℤ) + 1) + 3 :=
          add_nonneg (mul_nonneg (by linarith) (by positivity)) (by norm_num)
        linarith
      calc
        (m + 1) ^ 3 ≤ 2 * m ^ 3 := hstep
        _ ≤ 2 * (4 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
        _ = 4 * 2 ^ (m + 1) := by ring

private lemma domb_telescoping_term_bound (n : ℕ) :
    (64 : ℝ) ^ (n + 1) / (((n + 1 : ℝ) ^ 3) * (dombNumber (n + 1) : ℝ) * (dombNumber n : ℝ)) ≤
      13824 * (1 / 2 : ℝ) ^ (n + 1) := by
  have hDn : 16 ^ n ≤ 8 * (n + 1) ^ 3 * dombNumber n := by
    calc
      16 ^ n ≤ (2 * n + 1) ^ 3 * dombNumber n := dombNumber_lower_bound_cube n
      _ ≤ (2 * (n + 1)) ^ 3 * dombNumber n := by gcongr; omega
      _ = 8 * (n + 1) ^ 3 * dombNumber n := by ring
  have hDn1 : 16 ^ (n + 1) ≤ 27 * (n + 1) ^ 3 * dombNumber (n + 1) := by
    calc
      16 ^ (n + 1) ≤ (2 * (n + 1) + 1) ^ 3 * dombNumber (n + 1) :=
        dombNumber_lower_bound_cube (n + 1)
      _ ≤ (3 * (n + 1)) ^ 3 * dombNumber (n + 1) := by gcongr; omega
      _ = 27 * (n + 1) ^ 3 * dombNumber (n + 1) := by ring
  have hprod_real : (256 : ℝ) ^ (n + 1) ≤
      3456 * ((n : ℝ) + 1) ^ 6 * ((dombNumber (n + 1) : ℝ) * (dombNumber n : ℝ)) := by
    have hnat : 16 ^ (n + 1) * 16 ^ n ≤
        216 * (n + 1) ^ 6 * (dombNumber (n + 1) * dombNumber n) := by
      calc
        16 ^ (n + 1) * 16 ^ n
            ≤ (27 * (n + 1) ^ 3 * dombNumber (n + 1)) *
                (8 * (n + 1) ^ 3 * dombNumber n) := Nat.mul_le_mul hDn1 hDn
        _ = 216 * (n + 1) ^ 6 * (dombNumber (n + 1) * dombNumber n) := by ring
    have hr : (16 : ℝ) ^ (n + 1) * (16 : ℝ) ^ n ≤
        216 * ((n : ℝ) + 1) ^ 6 * ((dombNumber (n + 1) : ℝ) * (dombNumber n : ℝ)) := by
      exact_mod_cast hnat
    have hpow : (256 : ℝ) ^ (n + 1) = 16 * ((16 : ℝ) ^ (n + 1) * (16 : ℝ) ^ n) := by
      rw [show (256 : ℝ) = 16 ^ 2 by norm_num, ← pow_mul, ← pow_add,
        show 2 * (n + 1) = (n + 1 + n) + 1 by omega, pow_succ']
    linarith
  have hden_pos :
      (0 : ℝ) < ((n + 1 : ℝ) ^ 3) * (dombNumber (n + 1) : ℝ) * (dombNumber n : ℝ) := by
    have hD1 : (0 : ℝ) < (dombNumber (n + 1) : ℝ) := Nat.cast_pos.mpr (dombNumber_pos (n + 1))
    have hD0 : (0 : ℝ) < (dombNumber n : ℝ) := Nat.cast_pos.mpr (dombNumber_pos n)
    positivity
  have hcub : ((n : ℝ) + 1) ^ 3 ≤ 4 * (2 : ℝ) ^ (n + 1) := by
    exact_mod_cast nat_cube_le_four_mul_two_pow (n + 1)
  have h1 : (64 : ℝ) ^ (n + 1) ≤
      3456 * ((n : ℝ) + 1) ^ 3 * (1 / 4 : ℝ) ^ (n + 1) *
        (((n + 1 : ℝ) ^ 3) * (dombNumber (n + 1) : ℝ) * (dombNumber n : ℝ)) := by
    have hpow256 : (0 : ℝ) < (256 : ℝ) ^ (n + 1) := by positivity
    have hm := mul_le_mul_of_nonneg_left hprod_real (by positivity : (0 : ℝ) ≤ (64 : ℝ) ^ (n + 1))
    have hdiv := div_le_div_of_nonneg_right hm hpow256.le
    calc
      (64 : ℝ) ^ (n + 1) = (64 : ℝ) ^ (n + 1) * (256 : ℝ) ^ (n + 1) / (256 : ℝ) ^ (n + 1) := by
        field_simp
      _ ≤ (64 : ℝ) ^ (n + 1) * (3456 * ((n : ℝ) + 1) ^ 6 *
            ((dombNumber (n + 1) : ℝ) * (dombNumber n : ℝ))) / (256 : ℝ) ^ (n + 1) := hdiv
      _ = 3456 * ((n : ℝ) + 1) ^ 3 * ((64 : ℝ) ^ (n + 1) / (256 : ℝ) ^ (n + 1)) *
            (((n + 1 : ℝ) ^ 3) * (dombNumber (n + 1) : ℝ) * (dombNumber n : ℝ)) := by ring
      _ = 3456 * ((n : ℝ) + 1) ^ 3 * (1 / 4 : ℝ) ^ (n + 1) *
            (((n + 1 : ℝ) ^ 3) * (dombNumber (n + 1) : ℝ) * (dombNumber n : ℝ)) := by
          rw [← div_pow]; norm_num
  have hstep : (64 : ℝ) ^ (n + 1) /
      (((n + 1 : ℝ) ^ 3) * (dombNumber (n + 1) : ℝ) * (dombNumber n : ℝ)) ≤
      3456 * ((n : ℝ) + 1) ^ 3 * (1 / 4 : ℝ) ^ (n + 1) :=
    (div_le_iff₀ hden_pos).mpr h1
  have hgeom : 3456 * ((n : ℝ) + 1) ^ 3 * (1 / 4 : ℝ) ^ (n + 1) ≤
      13824 * (1 / 2 : ℝ) ^ (n + 1) := by
    have hp : (0 : ℝ) ≤ 3456 * (1 / 4 : ℝ) ^ (n + 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcub hp
    have hpow2 : (2 : ℝ) ^ (n + 1) * (1 / 4 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ (n + 1) := by
      rw [← mul_pow]; norm_num
    linarith
  exact hstep.trans hgeom

/-- Unconditional summability of $\sum_{n=0}^\infty \frac{64^{n+1}}{(n+1)^3 D_{n+1} D_n}$ in
`ℝ`. -/
theorem summable_domb_telescoping_term :
    Summable (fun n : ℕ ↦
      (64 : ℝ) ^ (n + 1) /
        (((n + 1 : ℝ) ^ 3) * (dombNumber (n + 1) : ℝ) * (dombNumber n : ℝ))) := by
  have hgeom : Summable (fun n : ℕ ↦ 13824 * (1 / 2 : ℝ) ^ (n + 1)) := by
    have h := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    exact ((h.mul_left (1 / 2 : ℝ)).congr fun n ↦ by rw [pow_succ']).mul_left 13824
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) domb_telescoping_term_bound hgeom
  have hD1 : (0 : ℝ) < (dombNumber (n + 1) : ℝ) := Nat.cast_pos.mpr (dombNumber_pos (n + 1))
  have hD0 : (0 : ℝ) < (dombNumber n : ℝ) := Nat.cast_pos.mpr (dombNumber_pos n)
  positivity

private lemma sum_domb_telescoping_range_real (N : ℕ) :
    ∑ n ∈ Finset.range N,
        (64 : ℝ) ^ (n + 1) /
          (((n + 1 : ℝ) ^ 3) * (dombNumber (n + 1) : ℝ) * (dombNumber n : ℝ)) =
      64 * ((dombCompanion N : ℝ) / (dombNumber N : ℝ)) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hinc := congrArg (Rat.cast : ℚ → ℝ) (dombCompanion_div_sub (m + 1) (Nat.succ_pos m))
    push_cast at hinc
    have hpow : (64 : ℝ) ^ (m + 1) = 64 * (64 : ℝ) ^ m := by rw [pow_succ']
    rw [hpow, mul_div_assoc, ← hinc]
    ring

/-- Uniform upper bound $B_n / D_n \le 216$ on the Apéry-limit ratios for all `n : ℕ`. -/
theorem dombCompanion_div_dombNumber_le (n : ℕ) :
    dombCompanion n / (dombNumber n : ℚ) ≤ 216 := by
  suffices hreal : ((dombCompanion n / (dombNumber n : ℚ) : ℚ) : ℝ) ≤ (216 : ℝ) by
    exact_mod_cast hreal
  push_cast
  have hsum : ∑ k ∈ Finset.range n,
      (64 : ℝ) ^ (k + 1) /
        (((k + 1 : ℝ) ^ 3) * (dombNumber (k + 1) : ℝ) * (dombNumber k : ℝ)) ≤
      ∑ k ∈ Finset.range n, 13824 * (1 / 2 : ℝ) ^ (k + 1) :=
    Finset.sum_le_sum fun k _hk ↦ domb_telescoping_term_bound k
  rw [sum_domb_telescoping_range_real] at hsum
  have hs : ∀ m : ℕ, ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 1) = (1 : ℝ) - (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ, ih, pow_succ']; ring
  have hgeom : ∑ k ∈ Finset.range n, 13824 * (1 / 2 : ℝ) ^ (k + 1) ≤ 13824 := by
    rw [← Finset.mul_sum, hs n]
    have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    linarith
  linarith

/-! ### 5. Continued Fraction, Continuants, and Conditional Main Theorems -/

/-- Partial denominators $a_n$ of the Ramanujan Machine continued fraction Z2:
$a_0 = 2$ and $a_n = (2n + 1)(5n^2 + 5n + 2)$ for $n \ge 1$. -/
def ramanujanZ2PartDen (n : ℕ) : ℚ :=
  if n = 0 then 2 else (2 * (n : ℚ) + 1) * (5 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2)

/-- Unfolding identity for `ramanujanZ2PartDen`. -/
theorem ramanujanZ2PartDen_def (n : ℕ) :
    ramanujanZ2PartDen n =
      if n = 0 then 2 else (2 * (n : ℚ) + 1) * (5 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2) := by
  rfl

/-- Value $a_0 = 2$. -/
@[simp, grind =]
theorem ramanujanZ2PartDen_zero : ramanujanZ2PartDen 0 = 2 := by rfl

/-- Unfolding identity for `ramanujanZ2PartDen` at positive indices $n + 1$. -/
@[simp, grind =]
theorem ramanujanZ2PartDen_succ (n : ℕ) :
    ramanujanZ2PartDen (n + 1) =
      (2 * ((n : ℚ) + 1) + 1) * (5 * ((n : ℚ) + 1) ^ 2 + 5 * ((n : ℚ) + 1) + 2) := by
  simp [ramanujanZ2PartDen_def]

/-- Partial numerators $b_n = -16 n^6$ of the Ramanujan Machine continued fraction Z2. -/
def ramanujanZ2PartNum (n : ℕ) : ℚ :=
  -16 * (n : ℚ) ^ 6

/-- Unfolding identity for `ramanujanZ2PartNum`. -/
theorem ramanujanZ2PartNum_def (n : ℕ) : ramanujanZ2PartNum n = -16 * (n : ℚ) ^ 6 := by rfl

/-- Rational-valued `GenContFract ℚ` model of the Ramanujan Machine continued fraction Z2
$2 + \cfrac{-16 \cdot 1^6}{36 + \cfrac{-16 \cdot 2^6}{160 + \ddots}}$. -/
def ramanujanZ2ContFractRat : GenContFract ℚ :=
  ⟨2, Stream'.Seq.ofStream fun k ↦ ⟨ramanujanZ2PartNum (k + 1), ramanujanZ2PartDen (k + 1)⟩⟩

/-- Unfolding identity for `ramanujanZ2ContFractRat`. -/
theorem ramanujanZ2ContFractRat_def :
    ramanujanZ2ContFractRat =
      ⟨2, Stream'.Seq.ofStream fun k ↦
        ⟨ramanujanZ2PartNum (k + 1), ramanujanZ2PartDen (k + 1)⟩⟩ := by
  rfl

/-- Real-valued `GenContFract ℝ` model of the Ramanujan Machine continued fraction Z2. -/
def ramanujanZ2ContFract : GenContFract ℝ :=
  ⟨2, Stream'.Seq.ofStream fun k ↦
    ⟨(ramanujanZ2PartNum (k + 1) : ℝ), (ramanujanZ2PartDen (k + 1) : ℝ)⟩⟩

/-- Unfolding identity for `ramanujanZ2ContFract`. -/
theorem ramanujanZ2ContFract_def :
    ramanujanZ2ContFract =
      ⟨2, Stream'.Seq.ofStream fun k ↦
        ⟨(ramanujanZ2PartNum (k + 1) : ℝ), (ramanujanZ2PartDen (k + 1) : ℝ)⟩⟩ := by
  rfl

/-- Head term of `ramanujanZ2ContFract` is `2`. -/
@[simp, grind =]
theorem ramanujanZ2ContFract_h : ramanujanZ2ContFract.h = 2 := by rfl

/-- The `k`-th partial fraction pair of `ramanujanZ2ContFract`. -/
@[simp, grind =]
theorem ramanujanZ2ContFract_s_get? (k : ℕ) :
    ramanujanZ2ContFract.s.get? k =
      some ⟨(ramanujanZ2PartNum (k + 1) : ℝ), (ramanujanZ2PartDen (k + 1) : ℝ)⟩ := by
  rfl

private def ramanujanZ2NumAux : ℕ → ℚ
  | 0 => 1
  | 1 => 2
  | n + 2 =>
    ramanujanZ2PartDen (n + 1) * ramanujanZ2NumAux (n + 1) +
      ramanujanZ2PartNum (n + 1) * ramanujanZ2NumAux n

private def ramanujanZ2DenAux : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    ramanujanZ2PartDen (n + 1) * ramanujanZ2DenAux (n + 1) +
      ramanujanZ2PartNum (n + 1) * ramanujanZ2DenAux n

/-- Continuant numerator sequence $P_n$ ($n \ge -1$) defined by $P_{-1} = 1$, $P_0 = 2$, and
$P_n = a_n P_{n-1} + b_n P_{n-2}$ for $n \ge 1$. -/
def ramanujanZ2NumSeq (n : ℤ) : ℚ :=
  if n < -1 then 0 else ramanujanZ2NumAux (n + 1).toNat

/-- Continuant denominator sequence $Q_n$ ($n \ge -1$) defined by $Q_{-1} = 0$, $Q_0 = 1$, and
$Q_n = a_n Q_{n-1} + b_n Q_{n-2}$ for $n \ge 1$. -/
def ramanujanZ2DenSeq (n : ℤ) : ℚ :=
  if n < -1 then 0 else ramanujanZ2DenAux (n + 1).toNat

/-- Initial continuant numerator $P_{-1} = 1$. -/
@[simp, grind =]
theorem ramanujanZ2NumSeq_neg_one : ramanujanZ2NumSeq (-1) = 1 := by
  simp [ramanujanZ2NumSeq, ramanujanZ2NumAux]

/-- Initial continuant numerator $P_0 = 2$. -/
@[simp, grind =]
theorem ramanujanZ2NumSeq_zero : ramanujanZ2NumSeq 0 = 2 := by
  simp [ramanujanZ2NumSeq, ramanujanZ2NumAux]

/-- Initial continuant denominator $Q_{-1} = 0$. -/
@[simp, grind =]
theorem ramanujanZ2DenSeq_neg_one : ramanujanZ2DenSeq (-1) = 0 := by
  simp [ramanujanZ2DenSeq, ramanujanZ2DenAux]

/-- Initial continuant denominator $Q_0 = 1$. -/
@[simp, grind =]
theorem ramanujanZ2DenSeq_zero : ramanujanZ2DenSeq 0 = 1 := by
  simp [ramanujanZ2DenSeq, ramanujanZ2DenAux]

/-- Three-term continuant recurrence $P_n = a_n P_{n-1} + b_n P_{n-2}$ for all `n ≥ 1`. -/
theorem ramanujanZ2NumSeq_succ (n : ℕ) (hn : 1 ≤ n) :
    ramanujanZ2NumSeq (n : ℤ) =
      ramanujanZ2PartDen n * ramanujanZ2NumSeq ((n : ℤ) - 1) +
        ramanujanZ2PartNum n * ramanujanZ2NumSeq ((n : ℤ) - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : ¬ ((m + 1 : ℕ) : ℤ) < -1 := by omega
  have h2 : ¬ (((m + 1 : ℕ) : ℤ) - 1) < -1 := by omega
  have h3 : ¬ (((m + 1 : ℕ) : ℤ) - 2) < -1 := by omega
  have hto1 : (((m + 1 : ℕ) : ℤ) + 1).toNat = m + 2 := by omega
  have hto2 : ((((m + 1 : ℕ) : ℤ) - 1) + 1).toNat = m + 1 := by omega
  have hto3 : ((((m + 1 : ℕ) : ℤ) - 2) + 1).toNat = m := by omega
  simp only [ramanujanZ2NumSeq, h1, h2, h3, ↓reduceIte, hto1, hto2, hto3, ramanujanZ2NumAux]

/-- Three-term continuant recurrence $Q_n = a_n Q_{n-1} + b_n Q_{n-2}$ for all `n ≥ 1`. -/
theorem ramanujanZ2DenSeq_succ (n : ℕ) (hn : 1 ≤ n) :
    ramanujanZ2DenSeq (n : ℤ) =
      ramanujanZ2PartDen n * ramanujanZ2DenSeq ((n : ℤ) - 1) +
        ramanujanZ2PartNum n * ramanujanZ2DenSeq ((n : ℤ) - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : ¬ ((m + 1 : ℕ) : ℤ) < -1 := by omega
  have h2 : ¬ (((m + 1 : ℕ) : ℤ) - 1) < -1 := by omega
  have h3 : ¬ (((m + 1 : ℕ) : ℤ) - 2) < -1 := by omega
  have hto1 : (((m + 1 : ℕ) : ℤ) + 1).toNat = m + 2 := by omega
  have hto2 : ((((m + 1 : ℕ) : ℤ) - 1) + 1).toNat = m + 1 := by omega
  have hto3 : ((((m + 1 : ℕ) : ℤ) - 2) + 1).toNat = m := by omega
  simp only [ramanujanZ2DenSeq, h1, h2, h3, ↓reduceIte, hto1, hto2, hto3, ramanujanZ2DenAux]

private lemma ramanujanZ2_seq_step (m : ℕ) (u1 u2 u3 : ℚ)
    (hrec : ((m + 3 : ℚ) ^ 3) * u3 =
      2 * (2 * ((m : ℚ) + 2) + 1) * (5 * ((m : ℚ) + 2) ^ 2 + 5 * ((m : ℚ) + 2) + 2) * u2 -
        64 * ((m + 2 : ℚ) ^ 3) * u1) :
    ramanujanZ2PartDen (m + 2) * ((((m + 2).factorial : ℚ) ^ 3 / 2 ^ (m + 2)) * u2) +
        ramanujanZ2PartNum (m + 2) * ((((m + 1).factorial : ℚ) ^ 3 / 2 ^ (m + 1)) * u1) =
      (((m + 3).factorial : ℚ) ^ 3 / 2 ^ (m + 3)) * u3 := by
  have hf1 : ((m + 2).factorial : ℚ) = ((m : ℚ) + 2) * ((m + 1).factorial : ℚ) := by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
      congrArg (Nat.cast : ℕ → ℚ) (Nat.factorial_succ (m + 1))
  have hf2 : ((m + 3).factorial : ℚ) = ((m : ℚ) + 3) * ((m + 2).factorial : ℚ) := by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
      congrArg (Nat.cast : ℕ → ℚ) (Nat.factorial_succ (m + 2))
  have hm3_ne : (m : ℚ) + 3 ≠ 0 := by positivity
  have hpow_ne : (2 : ℚ) ^ (m + 1) ≠ 0 := by positivity
  have hu3 : u3 =
      (2 * (2 * ((m : ℚ) + 2) + 1) * (5 * ((m : ℚ) + 2) ^ 2 + 5 * ((m : ℚ) + 2) + 2) * u2 -
        64 * ((m + 2 : ℚ) ^ 3) * u1) / ((m : ℚ) + 3) ^ 3 := by
    rw [eq_div_iff (pow_ne_zero 3 hm3_ne)]; linear_combination hrec
  rw [ramanujanZ2PartDen_succ (m + 1), ramanujanZ2PartNum_def, hf2, hf1, hu3]
  push_cast
  rw [show (2 : ℚ) ^ (m + 3) = 4 * (2 : ℚ) ^ (m + 1) by ring,
    show (2 : ℚ) ^ (m + 2) = 2 * (2 : ℚ) ^ (m + 1) by ring]
  field_simp
  ring

/-- Closed-form identification $P_n = \frac{(n + 1)!^3}{2^{n + 1}} D_{n + 1}$ for all `n : ℕ`. -/
theorem ramanujanZ2NumSeq_eq_dombNumber (n : ℕ) :
    ramanujanZ2NumSeq (n : ℤ) =
      (((n + 1).factorial : ℚ) ^ 3 / 2 ^ (n + 1)) * (dombNumber (n + 1) : ℚ) := by
  induction n using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | m
    · simp [dombNumber_one]; norm_num
    · have hrec := ramanujanZ2NumSeq_succ 1 (le_refl 1)
      norm_num [ramanujanZ2PartDen_def, ramanujanZ2PartNum_def, dombNumber_two] at hrec ⊢
      exact hrec
    · have hrec := ramanujanZ2NumSeq_succ (m + 2) (by omega)
      have hm1 : ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) := by omega
      have hm0 : ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) := by omega
      rw [hm1, hm0, ih (m + 1) (by omega), ih m (by omega)] at hrec
      have hD := congrArg (Int.cast : ℤ → ℚ) (dombNumber_recurrence_shifted (m + 1))
      push_cast at hD
      have hD' : ((m + 3 : ℚ) ^ 3) * (dombNumber (m + 3) : ℚ) =
          2 * (2 * ((m : ℚ) + 2) + 1) * (5 * ((m : ℚ) + 2) ^ 2 + 5 * ((m : ℚ) + 2) + 2) *
            (dombNumber (m + 2) : ℚ) -
          64 * ((m + 2 : ℚ) ^ 3) * (dombNumber (m + 1) : ℚ) := by
        linear_combination hD
      simpa [Nat.add_assoc] using
        hrec.trans (ramanujanZ2_seq_step m (dombNumber (m + 1) : ℚ)
          (dombNumber (m + 2) : ℚ) (dombNumber (m + 3) : ℚ) hD')

/-- Closed-form identification $Q_n = \frac{(n + 1)!^3}{2^n} B_{n + 1}$ for all `n : ℕ`. -/
theorem ramanujanZ2DenSeq_eq_dombCompanion (n : ℕ) :
    ramanujanZ2DenSeq (n : ℤ) =
      (((n + 1).factorial : ℚ) ^ 3 / 2 ^ n) * dombCompanion (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | m
    · simp
    · have hrec := ramanujanZ2DenSeq_succ 1 (le_refl 1)
      norm_num [ramanujanZ2PartDen_def, ramanujanZ2PartNum_def, dombCompanion_two] at hrec ⊢
      exact hrec
    · have hrec := ramanujanZ2DenSeq_succ (m + 2) (by omega)
      have hm1 : ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) := by omega
      have hm0 : ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) := by omega
      rw [hm1, hm0, ih (m + 1) (by omega), ih m (by omega)] at hrec
      have hB := dombCompanion_recurrence_shifted (m + 1)
      push_cast at hB
      have hB' : ((m + 3 : ℚ) ^ 3) * dombCompanion (m + 3) =
          2 * (2 * ((m : ℚ) + 2) + 1) * (5 * ((m : ℚ) + 2) ^ 2 + 5 * ((m : ℚ) + 2) + 2) *
            dombCompanion (m + 2) -
          64 * ((m + 2 : ℚ) ^ 3) * dombCompanion (m + 1) := by
        linear_combination hB
      have hstep := ramanujanZ2_seq_step m (dombCompanion (m + 1))
        (dombCompanion (m + 2)) (dombCompanion (m + 3)) hB'
      have hmul := congrArg (2 * ·) hstep
      rw [show (2 : ℚ) ^ (m + 3) = 4 * (2 : ℚ) ^ (m + 1) by ring,
        show (2 : ℚ) ^ (m + 2) = 2 * (2 : ℚ) ^ (m + 1) by ring,
        show (2 : ℚ) ^ (m + 1) = 2 * (2 : ℚ) ^ m by ring] at hmul
      rw [hrec, show m + 1 + 1 + 1 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega,
        show (2 : ℚ) ^ (m + 2) = 4 * (2 : ℚ) ^ m by ring,
        show (2 : ℚ) ^ (m + 1) = 2 * (2 : ℚ) ^ m by ring]
      have h2m : (2 : ℚ) ^ m ≠ 0 := by positivity
      field_simp at hmul ⊢
      linear_combination hmul

private lemma ramanujanZ2ContFract_contsAux_eq (k : ℕ) :
    ramanujanZ2ContFract.contsAux k =
      ⟨(ramanujanZ2NumSeq ((k : ℤ) - 1) : ℝ), (ramanujanZ2DenSeq ((k : ℤ) - 1) : ℝ)⟩ := by
  induction k using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | j
    · simp [GenContFract.contsAux]
    · simp [GenContFract.contsAux]
    · have hrec : ramanujanZ2ContFract.contsAux (j + 2) =
          ⟨(ramanujanZ2PartDen (j + 1) : ℝ) * (ramanujanZ2ContFract.contsAux (j + 1)).a +
            (ramanujanZ2PartNum (j + 1) : ℝ) * (ramanujanZ2ContFract.contsAux j).a,
          (ramanujanZ2PartDen (j + 1) : ℝ) * (ramanujanZ2ContFract.contsAux (j + 1)).b +
            (ramanujanZ2PartNum (j + 1) : ℝ) * (ramanujanZ2ContFract.contsAux j).b⟩ :=
        GenContFract.contsAux_recurrence (ramanujanZ2ContFract_s_get? j) rfl rfl
      rw [hrec, ih (j + 1) (by omega), ih j (by omega)]
      have hN := congrArg (Rat.cast : ℚ → ℝ) (ramanujanZ2NumSeq_succ (j + 1) (Nat.succ_pos j))
      have hD := congrArg (Rat.cast : ℚ → ℝ) (ramanujanZ2DenSeq_succ (j + 1) (Nat.succ_pos j))
      push_cast at hN hD ⊢
      rw [show (j : ℤ) + 1 - 1 = (j : ℤ) by omega,
        show (j : ℤ) + 1 - 2 = (j : ℤ) - 1 by omega] at hN hD
      rw [show (j : ℤ) + 1 - 1 = (j : ℤ) by omega,
        show (j : ℤ) + 1 + 1 - 1 = (j : ℤ) + 1 by omega, ← hN, ← hD]

/-- The `n`-th convergent numerator of `ramanujanZ2ContFract` is
$\frac{(n + 1)!^3}{2^{n + 1}} D_{n + 1}$. -/
theorem ramanujanZ2ContFract_nums (n : ℕ) :
    ramanujanZ2ContFract.nums n =
      (((n + 1).factorial : ℝ) ^ 3 / 2 ^ (n + 1)) * (dombNumber (n + 1) : ℝ) := by
  change (ramanujanZ2ContFract.contsAux (n + 1)).a = _
  rw [ramanujanZ2ContFract_contsAux_eq (n + 1)]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have h := congrArg (Rat.cast : ℚ → ℝ) (ramanujanZ2NumSeq_eq_dombNumber n)
  push_cast at h
  exact h

/-- The `n`-th convergent denominator of `ramanujanZ2ContFract` is
$\frac{(n + 1)!^3}{2^n} B_{n + 1}$. -/
theorem ramanujanZ2ContFract_dens (n : ℕ) :
    ramanujanZ2ContFract.dens n =
      (((n + 1).factorial : ℝ) ^ 3 / 2 ^ n) * (dombCompanion (n + 1) : ℝ) := by
  change (ramanujanZ2ContFract.contsAux (n + 1)).b = _
  rw [ramanujanZ2ContFract_contsAux_eq (n + 1)]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have h := congrArg (Rat.cast : ℚ → ℝ) (ramanujanZ2DenSeq_eq_dombCompanion n)
  push_cast at h
  exact h

/-- The `n`-th convergent of `ramanujanZ2ContFract` satisfies
$\frac{P_n}{Q_n} = \frac{D_{n+1}}{2 B_{n+1}}$ for all `n : ℕ`. -/
theorem ramanujanZ2ContFract_convs (n : ℕ) :
    ramanujanZ2ContFract.convs n =
      (dombNumber (n + 1) : ℝ) / (2 * (dombCompanion (n + 1) : ℝ)) := by
  rw [GenContFract.conv_eq_num_div_den, ramanujanZ2ContFract_nums, ramanujanZ2ContFract_dens]
  have hfac : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [pow_succ']
  field_simp
  ring

/-- Concrete numerator `P_0 = 2`. -/
@[grind =]
theorem ramanujanZ2ContFract_nums_zero : ramanujanZ2ContFract.nums 0 = 2 := by simp

/-- Concrete denominator `Q_0 = 1`. -/
@[simp, grind =]
theorem ramanujanZ2ContFract_dens_zero : ramanujanZ2ContFract.dens 0 = 1 := by simp

/-- Concrete numerator `P_1 = 56`. -/
@[simp, grind =]
theorem ramanujanZ2ContFract_nums_one : ramanujanZ2ContFract.nums 1 = 56 := by
  simp [ramanujanZ2ContFract_nums]; norm_num

/-- Concrete denominator `Q_1 = 36`. -/
@[simp, grind =]
theorem ramanujanZ2ContFract_dens_one : ramanujanZ2ContFract.dens 1 = 36 := by
  simp [ramanujanZ2ContFract_dens]; norm_num

/-- Zeroth convergent $P_0 / Q_0 = 2$. -/
@[grind =]
theorem ramanujanZ2ContFract_convs_zero : ramanujanZ2ContFract.convs 0 = 2 := by simp

/-- First convergent $P_1 / Q_1 = 14 / 9$. -/
@[simp, grind =]
theorem ramanujanZ2ContFract_convs_one : ramanujanZ2ContFract.convs 1 = 14 / 9 := by
  rw [ramanujanZ2ContFract_convs]; norm_num

private noncomputable def ramanujanZ2TailGCF (k : ℕ) : GenContFract ℝ :=
  ⟨(ramanujanZ2PartDen k : ℝ),
    Stream'.Seq.ofStream fun i ↦
      ⟨(ramanujanZ2PartNum (k + i + 1) : ℝ), (ramanujanZ2PartDen (k + i + 1) : ℝ)⟩⟩

private lemma ramanujanZ2TailGCF_zero_eq :
    ramanujanZ2TailGCF 0 = ramanujanZ2ContFract := by
  ext1
  · rfl
  · ext1 i; simp [ramanujanZ2TailGCF, ramanujanZ2ContFract]

private lemma contsAux_shift (h : ℝ) (f : ℕ → GenContFract.Pair ℝ) (n : ℕ) :
    let g : GenContFract ℝ := ⟨h, Stream'.Seq.ofStream f⟩
    let g' : GenContFract ℝ := ⟨(f 0).b, Stream'.Seq.ofStream (fun i ↦ f (i + 1))⟩
    (g.contsAux (n + 1)).b = (g'.contsAux n).a ∧
      (g.contsAux (n + 1)).a = h * (g'.contsAux n).a + (f 0).a * (g'.contsAux n).b := by
  intro g g'
  induction n using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | j
    · simp [g, GenContFract.contsAux]
    · have hs0 : g.s.get? 0 = some (f 0) := rfl
      rw [GenContFract.contsAux_recurrence hs0 rfl rfl]
      simp [g, g', GenContFract.contsAux]
      ring
    · have hsj : g.s.get? (j + 1) = some (f (j + 1)) := rfl
      have hsj' : g'.s.get? j = some (f (j + 1)) := rfl
      have h1 := GenContFract.contsAux_recurrence hsj rfl rfl
      have h2 := GenContFract.contsAux_recurrence hsj' rfl rfl
      obtain ⟨hb1, ha1⟩ := ih (j + 1) (by omega)
      obtain ⟨hb0, ha0⟩ := ih j (by omega)
      rw [h1, h2]
      dsimp
      constructor
      · linear_combination (f (j + 1)).b * hb1 + (f (j + 1)).a * hb0
      · linear_combination (f (j + 1)).b * ha1 + (f (j + 1)).a * ha0

private lemma contsAux_shift_tail (k n : ℕ) :
    ((ramanujanZ2TailGCF k).contsAux (n + 1)).b =
      ((ramanujanZ2TailGCF (k + 1)).contsAux n).a ∧
    ((ramanujanZ2TailGCF k).contsAux (n + 1)).a =
      (ramanujanZ2PartDen k : ℝ) * ((ramanujanZ2TailGCF (k + 1)).contsAux n).a +
        (ramanujanZ2PartNum (k + 1) : ℝ) * ((ramanujanZ2TailGCF (k + 1)).contsAux n).b := by
  have h := contsAux_shift (ramanujanZ2PartDen k : ℝ)
    (fun i ↦ GenContFract.Pair.mk (ramanujanZ2PartNum (k + i + 1) : ℝ)
      (ramanujanZ2PartDen (k + i + 1) : ℝ)) n
  have h1 : (⟨(ramanujanZ2PartDen k : ℝ), Stream'.Seq.ofStream
      (fun i ↦ GenContFract.Pair.mk (ramanujanZ2PartNum (k + i + 1) : ℝ)
        (ramanujanZ2PartDen (k + i + 1) : ℝ))⟩ : GenContFract ℝ) =
      ramanujanZ2TailGCF k := rfl
  have h2 : (⟨(GenContFract.Pair.mk (ramanujanZ2PartNum (k + 0 + 1) : ℝ)
        (ramanujanZ2PartDen (k + 0 + 1) : ℝ)).b, Stream'.Seq.ofStream
      (fun i ↦ GenContFract.Pair.mk (ramanujanZ2PartNum (k + (i + 1) + 1) : ℝ)
        (ramanujanZ2PartDen (k + (i + 1) + 1) : ℝ))⟩ : GenContFract ℝ) =
      ramanujanZ2TailGCF (k + 1) := by
    ext1
    · simp [ramanujanZ2TailGCF]
    · ext1 i
      change some (GenContFract.Pair.mk (ramanujanZ2PartNum (k + (i + 1) + 1) : ℝ)
          (ramanujanZ2PartDen (k + (i + 1) + 1) : ℝ)) =
        some (GenContFract.Pair.mk (ramanujanZ2PartNum (k + 1 + i + 1) : ℝ)
          (ramanujanZ2PartDen (k + 1 + i + 1) : ℝ))
      have heq : k + (i + 1) + 1 = k + 1 + i + 1 := by omega
      rw [heq]
  simpa only [h1, h2] using h

private lemma ramanujanZ2TailGCF_contsAux_a_bound (k : ℕ) (hk : 1 ≤ k) (m : ℕ) :
    4 * ((k + m + 1 : ℝ) ^ 3) * ((ramanujanZ2TailGCF k).contsAux m).a ≤
      ((ramanujanZ2TailGCF k).contsAux (m + 1)).a ∧
    0 < ((ramanujanZ2TailGCF k).contsAux m).a := by
  induction m with
  | zero =>
    have h0 : ((ramanujanZ2TailGCF k).contsAux 0).a = 1 := rfl
    have h1 : ((ramanujanZ2TailGCF k).contsAux 1).a = (ramanujanZ2PartDen k : ℝ) := rfl
    rw [h0, h1]
    refine ⟨?_, by norm_num⟩
    have hk_ne : k ≠ 0 := by omega
    simp only [ramanujanZ2PartDen_def, hk_ne, ↓reduceIte]
    push_cast
    have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith [sq_nonneg ((k : ℝ) - 1)]
  | succ j ih =>
    obtain ⟨ih_le, ih_pos⟩ := ih
    have hsj : (ramanujanZ2TailGCF k).s.get? j =
        some ⟨(ramanujanZ2PartNum (k + j + 1) : ℝ), (ramanujanZ2PartDen (k + j + 1) : ℝ)⟩ := rfl
    have hnext : ((ramanujanZ2TailGCF k).contsAux (j + 2)).a =
        (ramanujanZ2PartDen (k + j + 1) : ℝ) * ((ramanujanZ2TailGCF k).contsAux (j + 1)).a +
          (ramanujanZ2PartNum (k + j + 1) : ℝ) * ((ramanujanZ2TailGCF k).contsAux j).a := by
      rw [GenContFract.contsAux_recurrence hsj rfl rfl]
    have ha_pos : 0 < ((ramanujanZ2TailGCF k).contsAux (j + 1)).a := by
      have hc : 0 < 4 * ((k + (j : ℝ) + 1) ^ 3) := by positivity
      exact (mul_pos hc ih_pos).trans_le ih_le
    refine ⟨?_, ha_pos⟩
    rw [hnext, ramanujanZ2PartDen_succ (k + j), ramanujanZ2PartNum_def]
    push_cast
    set t : ℝ := (k : ℝ) + (j : ℝ) + 1
    have ht : 1 ≤ t := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have : (0 : ℝ) ≤ (j : ℝ) := by positivity
      linarith
    have h4 : 4 * t ^ 3 * ((ramanujanZ2TailGCF k).contsAux j).a ≤
        ((ramanujanZ2TailGCF k).contsAux (j + 1)).a := by
      simpa [t, add_assoc] using ih_le
    have hb : -16 * t ^ 6 * ((ramanujanZ2TailGCF k).contsAux j).a ≥
        -4 * t ^ 3 * ((ramanujanZ2TailGCF k).contsAux (j + 1)).a := by
      have hmul := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 4 * t ^ 3)
      linarith
    have hpoly : (2 * t + 1) * (5 * t ^ 2 + 5 * t + 2) - 4 * t ^ 3 ≥ 4 * (t + 1) ^ 3 := by
      have hdiff : (2 * t + 1) * (5 * t ^ 2 + 5 * t + 2) - 4 * t ^ 3 - 4 * (t + 1) ^ 3 =
          (t - 1) * (2 * t ^ 2 + 5 * t + 2) := by ring
      have hp : 0 ≤ (t - 1) * (2 * t ^ 2 + 5 * t + 2) :=
        mul_nonneg (by linarith) (by positivity)
      linarith
    have hm := mul_le_mul_of_nonneg_right hpoly ha_pos.le
    rw [show (k : ℝ) + ((j : ℝ) + 1) + 1 = t + 1 by ring]
    linarith

private lemma ramanujanZ2TailGCF_convs_eq_convs' (k n : ℕ) :
    (ramanujanZ2TailGCF k).convs n = (ramanujanZ2TailGCF k).convs' n := by
  induction n generalizing k with
  | zero => simp
  | succ m ih =>
    have hshift := contsAux_shift_tail k (m + 1)
    have hnum_ne : ((ramanujanZ2TailGCF (k + 1)).contsAux (m + 1)).a ≠ 0 := by
      obtain ⟨hle, hpos⟩ := ramanujanZ2TailGCF_contsAux_a_bound (k + 1) (Nat.succ_pos k) m
      have hc : 0 < 4 * (((k + 1 : ℕ) + (m : ℝ) + 1) ^ 3) := by positivity
      exact ((mul_pos hc hpos).trans_le hle).ne'
    have hconv_lhs : (ramanujanZ2TailGCF k).convs (m + 1) =
        (ramanujanZ2PartDen k : ℝ) +
          (ramanujanZ2PartNum (k + 1) : ℝ) / (ramanujanZ2TailGCF (k + 1)).convs m := by
      rw [GenContFract.conv_eq_num_div_den]
      change ((ramanujanZ2TailGCF k).contsAux (m + 2)).a /
          ((ramanujanZ2TailGCF k).contsAux (m + 2)).b = _
      rw [hshift.1, hshift.2]
      have hconv1 : (ramanujanZ2TailGCF (k + 1)).convs m =
          ((ramanujanZ2TailGCF (k + 1)).contsAux (m + 1)).a /
            ((ramanujanZ2TailGCF (k + 1)).contsAux (m + 1)).b := rfl
      rw [hconv1]
      rcases m with _ | m'
      · have hb1 : ((ramanujanZ2TailGCF (k + 1)).contsAux 1).b = 1 := rfl
        rw [hb1]; field_simp
      · have hshift2 := contsAux_shift_tail (k + 1) (m' + 1)
        have hden_ne : ((ramanujanZ2TailGCF (k + 1)).contsAux (m' + 2)).b ≠ 0 := by
          rw [hshift2.1]
          obtain ⟨hle, hpos⟩ := ramanujanZ2TailGCF_contsAux_a_bound (k + 2) (by omega) m'
          have hc : 0 < 4 * (((k + 2 : ℕ) + (m' : ℝ) + 1) ^ 3) := by positivity
          exact ((mul_pos hc hpos).trans_le hle).ne'
        field_simp
    have hconv_rhs : (ramanujanZ2TailGCF k).convs' (m + 1) =
        (ramanujanZ2PartDen k : ℝ) +
          (ramanujanZ2PartNum (k + 1) : ℝ) / (ramanujanZ2TailGCF (k + 1)).convs' m := by
      simp only [GenContFract.convs', ramanujanZ2TailGCF]
      have hhead : (Stream'.Seq.ofStream (fun i ↦
          GenContFract.Pair.mk (ramanujanZ2PartNum (k + i + 1) : ℝ)
            (ramanujanZ2PartDen (k + i + 1) : ℝ))).head =
          some (GenContFract.Pair.mk (ramanujanZ2PartNum (k + 1) : ℝ)
            (ramanujanZ2PartDen (k + 1) : ℝ)) := rfl
      rw [GenContFract.convs'Aux_succ_some hhead m]
      have htail : (Stream'.Seq.ofStream (fun i ↦
          GenContFract.Pair.mk (ramanujanZ2PartNum (k + i + 1) : ℝ)
            (ramanujanZ2PartDen (k + i + 1) : ℝ))).tail =
          Stream'.Seq.ofStream (fun i ↦
            GenContFract.Pair.mk (ramanujanZ2PartNum (k + 1 + i + 1) : ℝ)
              (ramanujanZ2PartDen (k + 1 + i + 1) : ℝ)) := by
        ext1 i
        change some (GenContFract.Pair.mk (ramanujanZ2PartNum (k + (i + 1) + 1) : ℝ)
            (ramanujanZ2PartDen (k + (i + 1) + 1) : ℝ)) =
          some (GenContFract.Pair.mk (ramanujanZ2PartNum (k + 1 + i + 1) : ℝ)
            (ramanujanZ2PartDen (k + 1 + i + 1) : ℝ))
        have heq : k + (i + 1) + 1 = k + 1 + i + 1 := by omega
        rw [heq]
      rw [htail]
    rw [hconv_lhs, hconv_rhs, ih (k + 1)]

/-- Both Mathlib convergent definitions (`convs` via continuant recurrence and `convs'` via direct
nested fraction evaluation) coincide for `ramanujanZ2ContFract` at every depth `n : ℕ`. -/
theorem ramanujanZ2ContFract_convs_eq_convs' (n : ℕ) :
    ramanujanZ2ContFract.convs n = ramanujanZ2ContFract.convs' n := by
  rw [← ramanujanZ2TailGCF_zero_eq]
  exact ramanujanZ2TailGCF_convs_eq_convs' 0 n

/-- Assuming the Domb Apéry-limit $\lim_{n\to\infty} B_n / D_n = \frac{7}{24}\zeta(3)$, the
series $\sum_{n=0}^\infty \frac{64^{n+1}}{(n+1)^3 D_{n+1} D_n}$ has sum
$\frac{56}{3}\zeta(3)$. -/
theorem domb_hasSum_of_apery_limit
    (hlim : Filter.Tendsto (fun n : ℕ ↦ (dombCompanion n : ℝ) / (dombNumber n : ℝ))
      Filter.atTop (nhds (7 / 24 * (riemannZeta 3).re))) :
    HasSum (fun n : ℕ ↦
        (64 : ℝ) ^ (n + 1) /
          (((n + 1 : ℝ) ^ 3) * (dombNumber (n + 1) : ℝ) * (dombNumber n : ℝ)))
      (56 / 3 * (riemannZeta 3).re) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · simp_rw [sum_domb_telescoping_range_real]
    have ht := hlim.const_mul (64 : ℝ)
    have hval : (64 : ℝ) * (7 / 24 * (riemannZeta 3).re) = 56 / 3 * (riemannZeta 3).re := by
      ring
    rwa [hval] at ht
  · intro n
    have hD1 : (0 : ℝ) < (dombNumber (n + 1) : ℝ) := Nat.cast_pos.mpr (dombNumber_pos (n + 1))
    have hD0 : (0 : ℝ) < (dombNumber n : ℝ) := Nat.cast_pos.mpr (dombNumber_pos n)
    positivity

/-- Assuming the Domb Apéry-limit $\lim_{n\to\infty} B_n / D_n = \frac{7}{24}\zeta(3)$, the
`tsum` $\sum_{n=0}^\infty \frac{64^{n+1}}{(n+1)^3 D_{n+1} D_n}$ equals
$\frac{56}{3}\zeta(3)$. -/
theorem domb_sum_of_apery_limit
    (hlim : Filter.Tendsto (fun n : ℕ ↦ (dombCompanion n : ℝ) / (dombNumber n : ℝ))
      Filter.atTop (nhds (7 / 24 * (riemannZeta 3).re))) :
    ∑' n : ℕ,
        (64 : ℝ) ^ (n + 1) /
          (((n + 1 : ℝ) ^ 3) * (dombNumber (n + 1) : ℝ) * (dombNumber n : ℝ)) =
      56 / 3 * (riemannZeta 3).re :=
  (domb_hasSum_of_apery_limit hlim).tsum_eq

/-- Assuming the Domb Apéry-limit $\lim_{n\to\infty} B_n / D_n = \frac{7}{24}\zeta(3)$, the
Ramanujan Machine continued fraction `ramanujanZ2ContFract` converges to
$\frac{12}{7\zeta(3)}$. -/
theorem ramanujan_z2_of_apery_limit
    (hlim : Filter.Tendsto (fun n : ℕ ↦ (dombCompanion n : ℝ) / (dombNumber n : ℝ))
      Filter.atTop (nhds (7 / 24 * (riemannZeta 3).re))) :
    Filter.Tendsto ramanujanZ2ContFract.convs Filter.atTop
      (nhds (12 / (7 * (riemannZeta 3).re))) := by
  have hshift : Filter.Tendsto (fun n : ℕ ↦ (dombCompanion (n + 1) : ℝ) / (dombNumber (n + 1) : ℝ))
      Filter.atTop (nhds (7 / 24 * (riemannZeta 3).re)) :=
    hlim.comp (Filter.tendsto_add_atTop_nat 1)
  have hzeta_pos : 0 < (riemannZeta 3).re := by
    simpa using riemannZeta_re_pos_of_one_lt (by norm_num : (1 : ℝ) < 3)
  have hlim_ne : 7 / 24 * (riemannZeta 3).re ≠ 0 := by positivity
  have hinv := (hshift.inv₀ hlim_ne).const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (7 / 24 * (riemannZeta 3).re)⁻¹ =
      12 / (7 * (riemannZeta 3).re) := by
    field_simp
    norm_num
  rw [hval] at hinv
  refine hinv.congr fun n ↦ ?_
  rw [ramanujanZ2ContFract_convs]
  have hDn : (dombNumber (n + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (dombNumber_ne_zero (n + 1))
  have hBn : (dombCompanion (n + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (dombCompanion_pos (Nat.succ_pos n)).ne'
  field_simp

end Papers.arxiv_2604_06239
