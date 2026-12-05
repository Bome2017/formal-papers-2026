module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Simone Costa and Stefano Della Fiore, "A bandwidth refinement of the Erdős distinct subset
sums bound", arXiv:2609.27941, https://arxiv.org/abs/2609.27941. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_27941.Transfer
public import Papers.arxiv_2609_27941.Catalan

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Comparison with `K_n` and Main Relative `1/n` Asymptotics

This module formalizes Section 4 and Theorem 1.1 (`thm:main`) of *"A bandwidth refinement of the
Erdős distinct subset sums bound"* by Simone Costa and Stefano Della Fiore (`arXiv:2609.27941`):

* `DistinctSubsetSums.harperSum_sub_centralBinomHalf_even`,
  `DistinctSubsetSums.harperSum_sub_centralBinomHalf_odd`,
  `DistinctSubsetSums.centralBinomHalf_lt_harperSum` (`prop:finite-refinement`):
  exact comparisons $H_{2r} - K_{2r} = \Gamma_r$,
  $H_{2r+1} - K_{2r+1} = \frac{K_{2r+1}}{2r+1} + \Gamma_r$, and $H_n > K_n$ for all $n \ge 3$.
* `DistinctSubsetSums.harperSum_div_centralBinomHalf_two_mul_isBigO`,
  `DistinctSubsetSums.harperSum_div_centralBinomHalf_two_mul_add_one_isBigO`,
  `DistinctSubsetSums.harperSum_div_centralBinomHalf_even_isBigO`,
  `DistinctSubsetSums.harperSum_div_centralBinomHalf_odd_isBigO` (`thm:main`,
  `\eqref{eq:relative-K}`): $H_n / K_n = 1 + 2/(3n) + O(n^{-2})$ for even $n$ and
  $1 + 4/(3n) + O(n^{-2})$ for odd $n$.
* `DistinctSubsetSums.erdosF_ge_centralBinomHalf_mul_even`,
  `DistinctSubsetSums.erdosF_ge_centralBinomHalf_mul_odd` (`thm:main`,
  `\eqref{eq:main-relative-f}`): the resulting relative $1/n$ lower bounds for $f(n)$.

## Source correspondence (`arXiv:2609.27941`)

* `\label{prop:finite-refinement}`:
  `DistinctSubsetSums.harperSum_sub_centralBinomHalf_even`,
  `DistinctSubsetSums.harperSum_sub_centralBinomHalf_odd`,
  `DistinctSubsetSums.centralBinomHalf_lt_harperSum`.
* `\label{thm:main}` (`\eqref{eq:main-finite}`, `\eqref{eq:relative-K}`,
  `\eqref{eq:main-relative-f}`):
  `DistinctSubsetSums.erdosF_ge_harperSum`, `DistinctSubsetSums.centralBinomHalf_lt_harperSum`,
  `DistinctSubsetSums.harperSum_div_centralBinomHalf_even_isBigO`,
  `DistinctSubsetSums.harperSum_div_centralBinomHalf_odd_isBigO`,
  `DistinctSubsetSums.erdosF_ge_centralBinomHalf_mul_even`,
  `DistinctSubsetSums.erdosF_ge_centralBinomHalf_mul_odd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace DistinctSubsetSums

open Asymptotics Filter

section FiniteRefinement

private theorem succ_mul_centralBinomHalf_odd (r : ℕ) :
    (r + 1) * centralBinomHalf (2 * r + 1) = (2 * r + 1) * (2 * r).choose r := by
  rw [centralBinomHalf_two_mul_add_one]
  have h1 := Nat.add_one_mul_choose_eq (2 * r) r
  rw [← Nat.choose_symm_of_eq_add (by omega : 2 * r + 1 = r + (r + 1))] at h1
  linarith

private theorem centralBinom_two_mul_eq_catalan_mul {r : ℕ} (hr : 1 ≤ r) :
    centralBinomHalf (2 * r) = 2 * (2 * r - 1) * catalan (r - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [Nat.succ_sub_one, centralBinomHalf_two_mul]
  have h1 : (2 * (j + 1)).choose (j + 1) = 2 * (2 * j + 1).choose j := by
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.choose_succ_succ,
      Nat.choose_symm_of_eq_add (by omega : 2 * j + 1 = j + (j + 1))]
    ring
  have h2 : (j + 1) * (2 * j + 1).choose j = (2 * j + 1) * (2 * j).choose j := by
    have h := Nat.add_one_mul_choose_eq (2 * j) j
    rw [← Nat.choose_symm_of_eq_add (by omega : 2 * j + 1 = j + (j + 1))] at h
    linarith
  have h3 : (j + 1) * catalan j = (2 * j).choose j := by
    rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
  have hmul : (j + 1) * (2 * (2 * j + 1).choose j) =
      (j + 1) * (2 * (2 * (j + 1) - 1) * catalan j) := by
    calc
      (j + 1) * (2 * (2 * j + 1).choose j) = 2 * ((j + 1) * (2 * j + 1).choose j) := by ring
      _ = 2 * ((2 * j + 1) * (2 * j).choose j) := by rw [h2]
      _ = 2 * ((2 * j + 1) * ((j + 1) * catalan j)) := by rw [h3]
      _ = (j + 1) * (2 * (2 * (j + 1) - 1) * catalan j) := by
        rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
        ring
  rw [h1]
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos j) hmul

private theorem centralBinom_odd_eq_catalan_mul {r : ℕ} (hr : 1 ≤ r) :
    (r + 1) * centralBinomHalf (2 * r + 1) =
      (2 * r + 1) * (2 * (2 * r - 1) * catalan (r - 1)) := by
  rw [succ_mul_centralBinomHalf_odd, ← centralBinomHalf_two_mul,
    centralBinom_two_mul_eq_catalan_mul hr]

/-- Exact finite refinement in even dimensions:
$H_{2r} = K_{2r} + \Gamma_r$ for every $r \ge 1$. -/
theorem harperSum_two_mul_eq_add {r : ℕ} (hr : 1 ≤ r) :
    harperSum (2 * r) = centralBinomHalf (2 * r) + catalanTailSum r := by
  rw [centralBinomHalf_two_mul, harperSum_two_mul hr]

/-- Exact finite refinement in even dimensions (`\eqref{eq:even-refinement}`):
$H_{2r} - K_{2r} = \Gamma_r$ for every $r \ge 1$. -/
theorem harperSum_sub_centralBinomHalf_even {r : ℕ} (hr : 1 ≤ r) :
    (harperSum (2 * r) : ℤ) - (centralBinomHalf (2 * r) : ℤ) = (catalanTailSum r : ℤ) := by
  have h := harperSum_two_mul_eq_add hr
  omega

/-- Exact finite refinement in odd dimensions (`\eqref{eq:odd-refinement}`):
$H_{2r+1} - K_{2r+1} = \frac{K_{2r+1}}{2r+1} + \Gamma_r$ for every $r \ge 1$. -/
theorem harperSum_sub_centralBinomHalf_odd {r : ℕ} (hr : 1 ≤ r) :
    (harperSum (2 * r + 1) : ℝ) - (centralBinomHalf (2 * r + 1) : ℝ) =
      (centralBinomHalf (2 * r + 1) : ℝ) / (2 * (r : ℝ) + 1) + (catalanTailSum r : ℝ) := by
  have hodd : (harperSum (2 * r + 1) : ℝ) =
      2 * ((2 * r).choose r : ℝ) + (catalanTailSum r : ℝ) := by
    exact_mod_cast harperSum_two_mul_add_one hr
  have hrel : ((r : ℝ) + 1) * (centralBinomHalf (2 * r + 1) : ℝ) =
      (2 * (r : ℝ) + 1) * ((2 * r).choose r : ℝ) := by
    exact_mod_cast succ_mul_centralBinomHalf_odd r
  have h2r1 : 2 * (r : ℝ) + 1 ≠ 0 := by positivity
  have h2N : 2 * ((2 * r).choose r : ℝ) =
      (centralBinomHalf (2 * r + 1) : ℝ) +
        (centralBinomHalf (2 * r + 1) : ℝ) / (2 * (r : ℝ) + 1) := by
    field_simp [h2r1]
    linarith
  linarith

/-- Strict improvement over the Dubroff--Fox--Xu bound:
$H_n > K_n$ for every $n \ge 3$. -/
theorem centralBinomHalf_lt_harperSum {n : ℕ} (hn : 3 ≤ n) :
    centralBinomHalf n < harperSum n := by
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hn2 : n = 2 * r := by omega
    have hr2 : 2 ≤ r := by omega
    have hcat := catalanTailSum_pos hr2
    rw [hn2, harperSum_two_mul_eq_add (by omega)]
    omega
  · have hn2 : n = 2 * r + 1 := hr
    have hr1 : 1 ≤ r := by omega
    have hk_pos : (0 : ℝ) < centralBinomHalf (2 * r + 1) :=
      Nat.cast_pos.mpr (centralBinomHalf_pos (2 * r + 1))
    have hsub := harperSum_sub_centralBinomHalf_odd hr1
    have hdiff_pos :
        (0 : ℝ) < (harperSum (2 * r + 1) : ℝ) - (centralBinomHalf (2 * r + 1) : ℝ) := by
      rw [hsub]
      positivity
    rw [hn2]
    exact_mod_cast show (centralBinomHalf (2 * r + 1) : ℝ) < (harperSum (2 * r + 1) : ℝ) by
      linarith

end FiniteRefinement

section RelativeAsymptotics

private theorem harperSum_div_centralBinomHalf_two_mul_abs_le {r : ℕ} (hr : 2 ≤ r) :
    |(harperSum (2 * r) : ℝ) / (centralBinomHalf (2 * r) : ℝ) -
        (1 + 2 / (3 * (2 * (r : ℝ))))| ≤
      10 / (2 * (r : ℝ)) ^ 2 := by
  have hr1 : 1 ≤ r := by omega
  have hr_real : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < r := by linarith
  have hk_pos : (0 : ℝ) < centralBinomHalf (2 * r) :=
    Nat.cast_pos.mpr (centralBinomHalf_pos (2 * r))
  have hcat_pos : (0 : ℝ) < catalan (r - 1) := by
    have h := centralBinom_two_mul_eq_catalan_mul hr1
    have hk_nat : 0 < centralBinomHalf (2 * r) := centralBinomHalf_pos (2 * r)
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun hz ↦ by
      rw [hz, mul_zero] at h
      omega)
  have hK_eq : (centralBinomHalf (2 * r) : ℝ) =
      2 * (2 * (r : ℝ) - 1) * (catalan (r - 1) : ℝ) := by
    have h := centralBinom_two_mul_eq_catalan_mul hr1
    have hcast : (centralBinomHalf (2 * r) : ℝ) =
        2 * ((2 * r - 1 : ℕ) : ℝ) * (catalan (r - 1) : ℝ) := by
      exact_mod_cast h
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * r)] at hcast
    exact hcast
  have hH_eq : (harperSum (2 * r) : ℝ) =
      (centralBinomHalf (2 * r) : ℝ) + (catalanTailSum r : ℝ) := by
    exact_mod_cast harperSum_two_mul_eq_add hr1
  have h2r1_pos : 0 < 2 * (r : ℝ) - 1 := by linarith
  have hratio_split :
      (harperSum (2 * r) : ℝ) / (centralBinomHalf (2 * r) : ℝ) - (1 + 2 / (3 * (2 * (r : ℝ)))) =
        ((catalanTailSum r : ℝ) / (catalan (r - 1) : ℝ) - 4 / 3) / (2 * (2 * (r : ℝ) - 1)) +
          (2 / (3 * (2 * (r : ℝ) - 1)) - 2 / (3 * (2 * (r : ℝ)))) := by
    rw [hH_eq, add_div, div_self hk_pos.ne']
    have htail : (catalanTailSum r : ℝ) / (centralBinomHalf (2 * r) : ℝ) =
        ((catalanTailSum r : ℝ) / (catalan (r - 1) : ℝ)) / (2 * (2 * (r : ℝ) - 1)) := by
      rw [hK_eq, div_div, mul_comm (2 * (2 * (r : ℝ) - 1)) _]
    have hid_43 :
        (4 / 3 : ℝ) / (2 * (2 * (r : ℝ) - 1)) = 2 / (3 * (2 * (r : ℝ) - 1)) := by
      rw [div_div, div_eq_div_iff (mul_pos (by norm_num) (mul_pos two_pos h2r1_pos)).ne'
        (mul_pos (by norm_num) h2r1_pos).ne']
      ring
    rw [htail, sub_div, hid_43]
    ring
  have hterm1 :
      |((catalanTailSum r : ℝ) / (catalan (r - 1) : ℝ) - 4 / 3) / (2 * (2 * (r : ℝ) - 1))| ≤
        8 / (2 * (r : ℝ)) ^ 2 := by
    rw [abs_div, abs_of_pos (mul_pos two_pos h2r1_pos)]
    have hcat_bd := catalanTailSum_div_catalan_sub_abs_le hr
    have hden : (2 * (r : ℝ)) ^ 2 ≤ 4 * (r : ℝ) * (2 * (r : ℝ) - 1) := by nlinarith
    calc
      |(catalanTailSum r : ℝ) / (catalan (r - 1) : ℝ) - 4 / 3| / (2 * (2 * (r : ℝ) - 1))
          ≤ (4 / (r : ℝ)) / (2 * (2 * (r : ℝ) - 1)) :=
        div_le_div_of_nonneg_right hcat_bd (mul_pos two_pos h2r1_pos).le
      _ = 8 / (4 * (r : ℝ) * (2 * (r : ℝ) - 1)) := by
        rw [div_div, div_eq_div_iff (mul_pos hr_pos (mul_pos two_pos h2r1_pos)).ne'
          (mul_pos (by positivity) h2r1_pos).ne']
        ring
      _ ≤ 8 / (2 * (r : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
  have hterm2 :
      |2 / (3 * (2 * (r : ℝ) - 1)) - 2 / (3 * (2 * (r : ℝ)))| ≤ 2 / (2 * (r : ℝ)) ^ 2 := by
    have hid :
        2 / (3 * (2 * (r : ℝ) - 1)) - 2 / (3 * (2 * (r : ℝ))) =
          2 / (3 * (2 * (r : ℝ)) * (2 * (r : ℝ) - 1)) := by
      have hden1 : 3 * (2 * (r : ℝ) - 1) ≠ 0 := (mul_pos (by norm_num) h2r1_pos).ne'
      have hden2 : 3 * (2 * (r : ℝ)) ≠ 0 := by positivity
      have hden : 3 * (2 * (r : ℝ)) * (2 * (r : ℝ) - 1) ≠ 0 :=
        (mul_pos (by positivity) h2r1_pos).ne'
      rw [eq_div_iff hden]
      calc
        (2 / (3 * (2 * (r : ℝ) - 1)) - 2 / (3 * (2 * (r : ℝ)))) *
            (3 * (2 * (r : ℝ)) * (2 * (r : ℝ) - 1))
            = (2 / (3 * (2 * (r : ℝ) - 1)) * (3 * (2 * (r : ℝ) - 1))) * (2 * (r : ℝ)) -
                (2 / (3 * (2 * (r : ℝ))) * (3 * (2 * (r : ℝ)))) * (2 * (r : ℝ) - 1) := by ring
        _ = 2 * (2 * (r : ℝ)) - 2 * (2 * (r : ℝ) - 1) := by
            rw [div_mul_cancel₀ _ hden1, div_mul_cancel₀ _ hden2]
        _ = 2 := by ring
    rw [hid, abs_of_pos (div_pos (by norm_num) (mul_pos (by positivity) h2r1_pos))]
    have hden : (2 * (r : ℝ)) ^ 2 ≤ 3 * (2 * (r : ℝ)) * (2 * (r : ℝ) - 1) := by nlinarith
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
  rw [hratio_split]
  calc
    |((catalanTailSum r : ℝ) / (catalan (r - 1) : ℝ) - 4 / 3) / (2 * (2 * (r : ℝ) - 1)) +
        (2 / (3 * (2 * (r : ℝ) - 1)) - 2 / (3 * (2 * (r : ℝ))))|
        ≤ |((catalanTailSum r : ℝ) / (catalan (r - 1) : ℝ) - 4 / 3) / (2 * (2 * (r : ℝ) - 1))| +
            |2 / (3 * (2 * (r : ℝ) - 1)) - 2 / (3 * (2 * (r : ℝ)))| := abs_add_le _ _
    _ ≤ 8 / (2 * (r : ℝ)) ^ 2 + 2 / (2 * (r : ℝ)) ^ 2 := add_le_add hterm1 hterm2
    _ = 10 / (2 * (r : ℝ)) ^ 2 := by ring

private theorem harperSum_div_centralBinomHalf_two_mul_add_one_abs_le {r : ℕ} (hr : 2 ≤ r) :
    |(harperSum (2 * r + 1) : ℝ) / (centralBinomHalf (2 * r + 1) : ℝ) -
        (1 + 4 / (3 * (2 * (r : ℝ) + 1)))| ≤
      24 / (2 * (r : ℝ) + 1) ^ 2 := by
  have hr1 : 1 ≤ r := by omega
  have hr_real : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hk_pos : (0 : ℝ) < centralBinomHalf (2 * r + 1) :=
    Nat.cast_pos.mpr (centralBinomHalf_pos (2 * r + 1))
  have hcat_pos : (0 : ℝ) < catalan (r - 1) := by
    have h := centralBinom_odd_eq_catalan_mul hr1
    have hk_nat : 0 < centralBinomHalf (2 * r + 1) := centralBinomHalf_pos (2 * r + 1)
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun hz ↦
      (Nat.mul_pos (Nat.succ_pos r) hk_nat).ne' (by rw [hz, mul_zero, mul_zero] at h; exact h))
  have hK_eq : ((r : ℝ) + 1) * (centralBinomHalf (2 * r + 1) : ℝ) =
      (2 * (r : ℝ) + 1) * (2 * (2 * (r : ℝ) - 1) * (catalan (r - 1) : ℝ)) := by
    have h := centralBinom_odd_eq_catalan_mul hr1
    have hcast : ((r + 1 : ℕ) : ℝ) * (centralBinomHalf (2 * r + 1) : ℝ) =
        ((2 * r + 1 : ℕ) : ℝ) * (2 * ((2 * r - 1 : ℕ) : ℝ) * (catalan (r - 1) : ℝ)) := by
      exact_mod_cast h
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * r)] at hcast
    exact hcast
  have hH_sub := harperSum_sub_centralBinomHalf_odd hr1
  have h2r1_pos : 0 < 2 * (r : ℝ) - 1 := by linarith
  have h2rp1_pos : 0 < 2 * (r : ℝ) + 1 := by positivity
  have hfac_pos : 0 < 2 * (2 * (r : ℝ) - 1) * (2 * (r : ℝ) + 1) :=
    mul_pos (mul_pos two_pos h2r1_pos) h2rp1_pos
  have htail_ratio :
      (catalanTailSum r : ℝ) / (centralBinomHalf (2 * r + 1) : ℝ) =
        ((catalanTailSum r : ℝ) / (catalan (r - 1) : ℝ)) *
          (((r : ℝ) + 1) / (2 * (2 * (r : ℝ) - 1) * (2 * (r : ℝ) + 1))) := by
    rw [div_mul_div_comm, div_eq_div_iff hk_pos.ne' (mul_pos hcat_pos hfac_pos).ne']
    nlinarith [hK_eq]
  have hsplit :
      (harperSum (2 * r + 1) : ℝ) / (centralBinomHalf (2 * r + 1) : ℝ) -
          (1 + 4 / (3 * (2 * (r : ℝ) + 1))) =
        ((catalanTailSum r : ℝ) / (catalan (r - 1) : ℝ) - 4 / 3) *
            (((r : ℝ) + 1) / (2 * (2 * (r : ℝ) - 1) * (2 * (r : ℝ) + 1))) +
          1 / ((2 * (r : ℝ) - 1) * (2 * (r : ℝ) + 1)) := by
    have hH_div :
        (harperSum (2 * r + 1) : ℝ) / (centralBinomHalf (2 * r + 1) : ℝ) =
          1 + 1 / (2 * (r : ℝ) + 1) +
            (catalanTailSum r : ℝ) / (centralBinomHalf (2 * r + 1) : ℝ) := by
      have hdiv := congrArg (· / (centralBinomHalf (2 * r + 1) : ℝ)) hH_sub
      rw [sub_div, div_self hk_pos.ne', add_div, div_div_cancel_left₀ hk_pos.ne', ← one_div] at hdiv
      linarith
    have hconst :
        1 + 1 / (2 * (r : ℝ) + 1) - (1 + 4 / (3 * (2 * (r : ℝ) + 1))) +
            (4 / 3) * (((r : ℝ) + 1) / (2 * (2 * (r : ℝ) - 1) * (2 * (r : ℝ) + 1))) =
          1 / ((2 * (r : ℝ) - 1) * (2 * (r : ℝ) + 1)) := by
      have hden : (2 * (r : ℝ) - 1) * (2 * (r : ℝ) + 1) ≠ 0 := (mul_pos h2r1_pos h2rp1_pos).ne'
      rw [eq_div_iff hden]
      have hA : (1 / (2 * (r : ℝ) + 1) - 4 / (3 * (2 * (r : ℝ) + 1))) *
          ((2 * (r : ℝ) - 1) * (2 * (r : ℝ) + 1)) = -(1 / 3) * (2 * (r : ℝ) - 1) := by
        rw [sub_mul,
          show 1 / (2 * (r : ℝ) + 1) * ((2 * (r : ℝ) - 1) * (2 * (r : ℝ) + 1)) =
            (1 / (2 * (r : ℝ) + 1) * (2 * (r : ℝ) + 1)) * (2 * (r : ℝ) - 1) by ring,
          div_mul_cancel₀ _ h2rp1_pos.ne',
          show 4 / (3 * (2 * (r : ℝ) + 1)) * ((2 * (r : ℝ) - 1) * (2 * (r : ℝ) + 1)) =
            (4 / (3 * (2 * (r : ℝ) + 1)) * (3 * (2 * (r : ℝ) + 1))) *
              ((2 * (r : ℝ) - 1) / 3) by ring,
          div_mul_cancel₀ _ (mul_ne_zero (by norm_num) h2rp1_pos.ne')]
        ring
      have hB : (4 / 3) * (((r : ℝ) + 1) / (2 * (2 * (r : ℝ) - 1) * (2 * (r : ℝ) + 1))) *
          ((2 * (r : ℝ) - 1) * (2 * (r : ℝ) + 1)) = 2 / 3 * ((r : ℝ) + 1) := by
        rw [mul_assoc,
          show ((r : ℝ) + 1) / (2 * (2 * (r : ℝ) - 1) * (2 * (r : ℝ) + 1)) *
              ((2 * (r : ℝ) - 1) * (2 * (r : ℝ) + 1)) =
            (((r : ℝ) + 1) / (2 * (2 * (r : ℝ) - 1) * (2 * (r : ℝ) + 1)) *
              (2 * (2 * (r : ℝ) - 1) * (2 * (r : ℝ) + 1))) / 2 by ring,
          div_mul_cancel₀ _ hfac_pos.ne']
        ring
      linarith [hA, hB]
    rw [hH_div, htail_ratio]
    linarith [hconst]
  have hterm1 :
      |((catalanTailSum r : ℝ) / (catalan (r - 1) : ℝ) - 4 / 3) *
          (((r : ℝ) + 1) / (2 * (2 * (r : ℝ) - 1) * (2 * (r : ℝ) + 1)))| ≤
        20 / (2 * (r : ℝ) + 1) ^ 2 := by
    rw [abs_mul, abs_of_pos (div_pos (by positivity) hfac_pos)]
    have hcat_bd := catalanTailSum_div_catalan_sub_abs_le hr
    have hmul :
        |(catalanTailSum r : ℝ) / (catalan (r - 1) : ℝ) - 4 / 3| *
            (((r : ℝ) + 1) / (2 * (2 * (r : ℝ) - 1) * (2 * (r : ℝ) + 1))) ≤
          (4 / (r : ℝ)) * (((r : ℝ) + 1) / (2 * (2 * (r : ℝ) - 1) * (2 * (r : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_right hcat_bd (div_pos (by positivity) hfac_pos).le
    have hnum : 4 * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1) ≤
        20 * (r : ℝ) * (2 * (r : ℝ) - 1) := by nlinarith
    have hden_pos : 0 < (r : ℝ) * (2 * (2 * (r : ℝ) - 1) * (2 * (r : ℝ) + 1)) :=
      mul_pos (by positivity) hfac_pos
    calc
      |(catalanTailSum r : ℝ) / (catalan (r - 1) : ℝ) - 4 / 3| *
          (((r : ℝ) + 1) / (2 * (2 * (r : ℝ) - 1) * (2 * (r : ℝ) + 1)))
          ≤ (4 / (r : ℝ)) * (((r : ℝ) + 1) / (2 * (2 * (r : ℝ) - 1) * (2 * (r : ℝ) + 1))) := hmul
      _ ≤ 20 / (2 * (r : ℝ) + 1) ^ 2 := by
        rw [div_mul_div_comm, div_le_div_iff₀ hden_pos (by positivity)]
        nlinarith
  have hterm2 :
      |1 / ((2 * (r : ℝ) - 1) * (2 * (r : ℝ) + 1))| ≤ 4 / (2 * (r : ℝ) + 1) ^ 2 := by
    rw [abs_of_pos (div_pos one_pos (mul_pos h2r1_pos h2rp1_pos)),
      div_le_div_iff₀ (mul_pos h2r1_pos h2rp1_pos) (by positivity)]
    nlinarith
  rw [hsplit]
  calc
    |((catalanTailSum r : ℝ) / (catalan (r - 1) : ℝ) - 4 / 3) *
        (((r : ℝ) + 1) / (2 * (2 * (r : ℝ) - 1) * (2 * (r : ℝ) + 1))) +
        1 / ((2 * (r : ℝ) - 1) * (2 * (r : ℝ) + 1))|
        ≤ |((catalanTailSum r : ℝ) / (catalan (r - 1) : ℝ) - 4 / 3) *
            (((r : ℝ) + 1) / (2 * (2 * (r : ℝ) - 1) * (2 * (r : ℝ) + 1)))| +
            |1 / ((2 * (r : ℝ) - 1) * (2 * (r : ℝ) + 1))| := abs_add_le _ _
    _ ≤ 20 / (2 * (r : ℝ) + 1) ^ 2 + 4 / (2 * (r : ℝ) + 1) ^ 2 := add_le_add hterm1 hterm2
    _ = 24 / (2 * (r : ℝ) + 1) ^ 2 := by ring

/-- Even-dimension asymptotic ratio (`thm:main`, `\eqref{eq:relative-K}`):
$H_{2r} / K_{2r} = 1 + \frac{2}{3(2r)} + O((2r)^{-2})$ as $r \to \infty$. -/
theorem harperSum_div_centralBinomHalf_two_mul_isBigO :
    (fun r : ℕ ↦
      (harperSum (2 * r) : ℝ) / (centralBinomHalf (2 * r) : ℝ) -
        (1 + 2 / (3 * (2 * (r : ℝ))))) =O[atTop]
      (fun r : ℕ ↦ ((2 * (r : ℝ)) ^ 2)⁻¹) := by
  refine IsBigO.of_bound 10 ?_
  filter_upwards [eventually_ge_atTop 2] with r hr
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  conv_rhs => rw [abs_of_nonneg (by positivity)]
  calc
    |(harperSum (2 * r) : ℝ) / (centralBinomHalf (2 * r) : ℝ) - (1 + 2 / (3 * (2 * (r : ℝ))))|
        ≤ 10 / (2 * (r : ℝ)) ^ 2 := harperSum_div_centralBinomHalf_two_mul_abs_le hr
    _ = 10 * ((2 * (r : ℝ)) ^ 2)⁻¹ := by ring

/-- Odd-dimension asymptotic ratio (`thm:main`, `\eqref{eq:relative-K}`):
$H_{2r+1} / K_{2r+1} = 1 + \frac{4}{3(2r+1)} + O((2r+1)^{-2})$ as $r \to \infty$. -/
theorem harperSum_div_centralBinomHalf_two_mul_add_one_isBigO :
    (fun r : ℕ ↦
      (harperSum (2 * r + 1) : ℝ) / (centralBinomHalf (2 * r + 1) : ℝ) -
        (1 + 4 / (3 * (2 * (r : ℝ) + 1)))) =O[atTop]
      (fun r : ℕ ↦ ((2 * (r : ℝ) + 1) ^ 2)⁻¹) := by
  refine IsBigO.of_bound 24 ?_
  filter_upwards [eventually_ge_atTop 2] with r hr
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  conv_rhs => rw [abs_of_nonneg (by positivity)]
  calc
    |(harperSum (2 * r + 1) : ℝ) / (centralBinomHalf (2 * r + 1) : ℝ) -
        (1 + 4 / (3 * (2 * (r : ℝ) + 1)))|
        ≤ 24 / (2 * (r : ℝ) + 1) ^ 2 :=
      harperSum_div_centralBinomHalf_two_mul_add_one_abs_le hr
    _ = 24 * ((2 * (r : ℝ) + 1) ^ 2)⁻¹ := by ring

/-- Even-dimension asymptotic ratio on `ℕ` filtered along `Even`:
$H_n / K_n = 1 + \frac{2}{3n} + O(n^{-2})$ as $n \to \infty$ through even $n$. -/
theorem harperSum_div_centralBinomHalf_even_isBigO :
    (fun n : ℕ ↦
      (harperSum n : ℝ) / (centralBinomHalf n : ℝ) - (1 + 2 / (3 * (n : ℝ)))) =O[
        atTop ⊓ 𝓟 {n : ℕ | Even n}]
      (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
  refine IsBigO.of_bound 10 ?_
  rw [Filter.eventually_inf_principal]
  filter_upwards [eventually_ge_atTop 4] with n hn ⟨r, hr⟩
  have hn_eq : n = 2 * r := by omega
  have hr2 : 2 ≤ r := by omega
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  conv_rhs => rw [abs_of_nonneg (by positivity)]
  rw [hn_eq]
  push_cast
  calc
    |(harperSum (2 * r) : ℝ) / (centralBinomHalf (2 * r) : ℝ) - (1 + 2 / (3 * (2 * (r : ℝ))))|
        ≤ 10 / (2 * (r : ℝ)) ^ 2 := harperSum_div_centralBinomHalf_two_mul_abs_le hr2
    _ = 10 * ((2 * (r : ℝ)) ^ 2)⁻¹ := by ring

/-- Odd-dimension asymptotic ratio on `ℕ` filtered along `Odd`:
$H_n / K_n = 1 + \frac{4}{3n} + O(n^{-2})$ as $n \to \infty$ through odd $n$. -/
theorem harperSum_div_centralBinomHalf_odd_isBigO :
    (fun n : ℕ ↦
      (harperSum n : ℝ) / (centralBinomHalf n : ℝ) - (1 + 4 / (3 * (n : ℝ)))) =O[
        atTop ⊓ 𝓟 {n : ℕ | Odd n}]
      (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
  refine IsBigO.of_bound 24 ?_
  rw [Filter.eventually_inf_principal]
  filter_upwards [eventually_ge_atTop 5] with n hn ⟨r, hr⟩
  have hn_eq : n = 2 * r + 1 := hr
  have hr2 : 2 ≤ r := by omega
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  conv_rhs => rw [abs_of_nonneg (by positivity)]
  rw [hn_eq]
  push_cast
  calc
    |(harperSum (2 * r + 1) : ℝ) / (centralBinomHalf (2 * r + 1) : ℝ) -
        (1 + 4 / (3 * (2 * (r : ℝ) + 1)))|
        ≤ 24 / (2 * (r : ℝ) + 1) ^ 2 :=
      harperSum_div_centralBinomHalf_two_mul_add_one_abs_le hr2
    _ = 24 * ((2 * (r : ℝ) + 1) ^ 2)⁻¹ := by ring

/-- Main asymptotic lower bound on `f(n)` in even dimensions (`\eqref{eq:main-relative-f}`):
there exists $e = O(n^{-2})$ such that $f(n) \ge K_n(1 + \frac{2}{3n} + e(n))$ for all even
$n \ge 2$. -/
theorem erdosF_ge_centralBinomHalf_mul_even :
    ∃ e : ℕ → ℝ, e =O[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) ∧
      ∀ n : ℕ, 1 ≤ n → Even n →
        (centralBinomHalf n : ℝ) * (1 + 2 / (3 * (n : ℝ)) + e n) ≤ (erdosF n : ℝ) := by
  let e : ℕ → ℝ := fun n ↦
    if Even n then (harperSum n : ℝ) / (centralBinomHalf n : ℝ) - (1 + 2 / (3 * (n : ℝ))) else 0
  refine ⟨e, ?_, fun n hn heven ↦ ?_⟩
  · refine IsBigO.of_bound 10 ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    conv_rhs => rw [abs_of_nonneg (by positivity)]
    by_cases he : Even n
    · have he' := he
      obtain ⟨r, hr⟩ := he'
      have hn_eq : n = 2 * r := by omega
      have hr2 : 2 ≤ r := by omega
      simp only [e, he, ↓reduceIte]
      rw [hn_eq]
      push_cast
      calc
        |(harperSum (2 * r) : ℝ) / (centralBinomHalf (2 * r) : ℝ) -
            (1 + 2 / (3 * (2 * (r : ℝ))))|
            ≤ 10 / (2 * (r : ℝ)) ^ 2 := harperSum_div_centralBinomHalf_two_mul_abs_le hr2
        _ = 10 * ((2 * (r : ℝ)) ^ 2)⁻¹ := by ring
    · simp only [e, he, ↓reduceIte, abs_zero]
      positivity
  · have hk_ne : (centralBinomHalf n : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (centralBinomHalf_pos n)).ne'
    have hmul :
        (centralBinomHalf n : ℝ) * (1 + 2 / (3 * (n : ℝ)) + e n) = (harperSum n : ℝ) := by
      simp only [e, heven, ↓reduceIte]
      calc
        (centralBinomHalf n : ℝ) *
            (1 + 2 / (3 * (n : ℝ)) +
              ((harperSum n : ℝ) / (centralBinomHalf n : ℝ) - (1 + 2 / (3 * (n : ℝ)))))
            = (centralBinomHalf n : ℝ) * ((harperSum n : ℝ) / (centralBinomHalf n : ℝ)) := by ring
        _ = (harperSum n : ℝ) := mul_div_cancel₀ _ hk_ne
    rw [hmul]
    exact_mod_cast erdosF_ge_harperSum hn

/-- Main asymptotic lower bound on `f(n)` in odd dimensions (`\eqref{eq:main-relative-f}`):
there exists $e = O(n^{-2})$ such that $f(n) \ge K_n(1 + \frac{4}{3n} + e(n))$ for all odd
$n \ge 1$. -/
theorem erdosF_ge_centralBinomHalf_mul_odd :
    ∃ e : ℕ → ℝ, e =O[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) ∧
      ∀ n : ℕ, 1 ≤ n → Odd n →
        (centralBinomHalf n : ℝ) * (1 + 4 / (3 * (n : ℝ)) + e n) ≤ (erdosF n : ℝ) := by
  let e : ℕ → ℝ := fun n ↦
    if Odd n then (harperSum n : ℝ) / (centralBinomHalf n : ℝ) - (1 + 4 / (3 * (n : ℝ))) else 0
  refine ⟨e, ?_, fun n hn hodd ↦ ?_⟩
  · refine IsBigO.of_bound 24 ?_
    filter_upwards [eventually_ge_atTop 5] with n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    conv_rhs => rw [abs_of_nonneg (by positivity)]
    by_cases ho : Odd n
    · have ho' := ho
      obtain ⟨r, hr⟩ := ho'
      have hn_eq : n = 2 * r + 1 := hr
      have hr2 : 2 ≤ r := by omega
      simp only [e, ho, ↓reduceIte]
      rw [hn_eq]
      push_cast
      calc
        |(harperSum (2 * r + 1) : ℝ) / (centralBinomHalf (2 * r + 1) : ℝ) -
            (1 + 4 / (3 * (2 * (r : ℝ) + 1)))|
            ≤ 24 / (2 * (r : ℝ) + 1) ^ 2 :=
          harperSum_div_centralBinomHalf_two_mul_add_one_abs_le hr2
        _ = 24 * ((2 * (r : ℝ) + 1) ^ 2)⁻¹ := by ring
    · simp only [e, ho, ↓reduceIte, abs_zero]
      positivity
  · have hk_ne : (centralBinomHalf n : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (centralBinomHalf_pos n)).ne'
    have hmul :
        (centralBinomHalf n : ℝ) * (1 + 4 / (3 * (n : ℝ)) + e n) = (harperSum n : ℝ) := by
      simp only [e, hodd, ↓reduceIte]
      calc
        (centralBinomHalf n : ℝ) *
            (1 + 4 / (3 * (n : ℝ)) +
              ((harperSum n : ℝ) / (centralBinomHalf n : ℝ) - (1 + 4 / (3 * (n : ℝ)))))
            = (centralBinomHalf n : ℝ) * ((harperSum n : ℝ) / (centralBinomHalf n : ℝ)) := by ring
        _ = (harperSum n : ℝ) := mul_div_cancel₀ _ hk_ne
    rw [hmul]
    exact_mod_cast erdosF_ge_harperSum hn

end RelativeAsymptotics

end DistinctSubsetSums
