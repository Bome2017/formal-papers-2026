module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun Maniyar, "Enumeration of $n$-plexes",
   arXiv:2601.04258v1, https://arxiv.org/abs/2601.04258. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04258.NPlex
public import PaperLib.Combinatorics.Enumerative.CycleIndex.Symmetric

/-!
# Enumeration Table of Simplicial $n$-Plexes of Order $p \le 9$

This module formalizes Section 3 of Arjun Maniyar, *Enumeration of $n$-plexes*
(`arXiv:2601.04258v1`), under standard Lean axioms:

1. **Computable Palmer cycle-index evaluation bridge**: for every order $p : \mathbb{N}$ and
   dimension $1 \le n$, `nPlexCount_eq_eval_two_palmerCycleIndex` identifies $s_p^n$ with the
   evaluation of `MulAction.palmerCycleIndex p (n + 1)` at $y_i = 2$, while
   `nPlexCount_mul_factorial_eq_palmerUnnormalizedEval`,
   `factorial_dvd_palmerUnnormalizedEval_two`, and `nPlexCount_eq_palmerUnnormalizedEval_div`
   express $s_p^n \cdot p!$ and $s_p^n$ directly via the integer-valued evaluator
   `MulAction.palmerUnnormalizedEval (fun _ ↦ 2) p (n + 1)`.
2. **Exact counts for $1 \le p \le 9$ and $1 \le n \le 3$**: individual kernel-verified theorems
   (`nPlexCount_one_one` through `nPlexCount_nine_three`, re-using `nPlexCount_three_one` from
   `Papers.arxiv_2601_04258.NPlex`) together with the bundled $9 \times 3$ grid identity
   `nPlexCount_table_values`.
3. **Complement-duality coincidences**: structural explanations via `nPlexCount_eq_of_add_eq` and
   `nPlexCountingPoly_eq_of_add_eq` for the equalities $s_5^1 = s_5^2 = 34$,
   $s_6^1 = s_6^3 = 156$, and $s_7^2 = s_7^3 = 7013320$.

## Main declarations

- `Papers.arxiv_2601_04258.nPlexCount_eq_eval_two_palmerCycleIndex`,
  `nPlexCount_mul_factorial_eq_palmerUnnormalizedEval`,
  `factorial_dvd_palmerUnnormalizedEval_two`, `nPlexCount_eq_palmerUnnormalizedEval_div`,
  `nPlexCount_one_zero`, `nPlexCount_one_zero_ne_palmerUnnormalizedEval_div`
- `Papers.arxiv_2601_04258.nPlexCount_one_one`, `nPlexCount_one_two`, `nPlexCount_one_three`,
  `nPlexCount_two_one`, `nPlexCount_two_two`, `nPlexCount_two_three`, `nPlexCount_three_two`,
  `nPlexCount_three_three`, `nPlexCount_four_one`, `nPlexCount_four_two`, `nPlexCount_four_three`,
  `nPlexCount_five_one`, `nPlexCount_five_two`, `nPlexCount_five_three`, `nPlexCount_six_one`,
  `nPlexCount_six_two`, `nPlexCount_six_three`, `nPlexCount_seven_one`, `nPlexCount_seven_two`,
  `nPlexCount_seven_three`, `nPlexCount_eight_one`, `nPlexCount_eight_two`,
  `nPlexCount_eight_three`, `nPlexCount_nine_one`, `nPlexCount_nine_two`, `nPlexCount_nine_three`
- `Papers.arxiv_2601_04258.nPlexCount_table_values`
- `Papers.arxiv_2601_04258.nPlexCount_five_one_eq_five_two`,
  `nPlexCount_six_one_eq_six_three`, `nPlexCount_seven_two_eq_seven_three`,
  `nPlexCountingPoly_five_one_eq_five_two`, `nPlexCountingPoly_six_one_eq_six_three`,
  `nPlexCountingPoly_seven_two_eq_seven_three`

## Source correspondence

Source file: `main.tex` (`arXiv:2601.04258v1`):

- `main.tex:129–134` (evaluating $s_p^n = s_p^n(1)$ by substituting $y_i = 2$ into
  $Z(S_p^{(n+1)})$ via Palmer's partition-level cycle-index formula):
  `nPlexCount_eq_eval_two_palmerCycleIndex`,
  `nPlexCount_mul_factorial_eq_palmerUnnormalizedEval`,
  `factorial_dvd_palmerUnnormalizedEval_two`, `nPlexCount_eq_palmerUnnormalizedEval_div`.
- `main.tex:135–153`, Table 1 (all 27 values of $s_p^n$ for $1 \le p \le 9$ and $1 \le n \le 3$):
  `nPlexCount_one_one` through `nPlexCount_nine_three` (together with `nPlexCount_three_one` from
  `Papers.arxiv_2601_04258.NPlex`), `nPlexCount_table_values`, and the complement-duality
  coincidences `nPlexCount_five_one_eq_five_two`, `nPlexCount_six_one_eq_six_three`,
  `nPlexCount_seven_two_eq_seven_three`.

## Formalization Notes

- All 27 numerical entries in Table 1 (`main.tex:135–153`, $1 \le p \le 9$, $1 \le n \le 3$) hold
  verbatim. As in `Papers.arxiv_2601_04258.NPlex`, substituting $y_i = 2$ into $Z(S_p^{(n+1)})$
  (`main.tex:131–134`) requires $1 \le n$: at $(p, n) = (1, 0)$, $s_1^0 = 1$ whereas evaluating
  $Z(S_1^{(1)})$ at $y_1 = 2$ gives $2$ (`nPlexCount_one_zero`,
  `nPlexCount_one_zero_ne_palmerUnnormalizedEval_div`).
-/

public section

namespace Papers.arxiv_2601_04258

/-! ### 1. Computable Palmer cycle-index evaluation bridge for $s_p^n$ -/

section PalmerEvaluation

/-- For $1 \le n$, the total number $s_p^n$ of isomorphism classes of $n$-plexes of order $p$
equals Palmer's partition-level cycle index `MulAction.palmerCycleIndex p (n + 1)` evaluated at
$y_i = 2$ for every variable $y_i$. -/
theorem nPlexCount_eq_eval_two_palmerCycleIndex (p n : ℕ) (hn : 1 ≤ n) :
    (nPlexCount p n : ℚ) =
      MvPolynomial.eval (fun _ : ℕ+ ↦ (2 : ℚ)) (MulAction.palmerCycleIndex p (n + 1)) := by
  rw [nPlexCount_eq_eval_two_symRGroup p n hn, cycleIndex_symRGroup_eq,
    MulAction.cycleIndex_perm_powersetCard_eq_palmer (Fin p) (Fintype.card_fin p) (n + 1)]

/-- For $1 \le n$, multiplying the $n$-plex count $s_p^n$ by $p!$ yields the unnormalized integer
cycle-index evaluation `MulAction.palmerUnnormalizedEval (fun _ ↦ 2) p (n + 1)`. -/
theorem nPlexCount_mul_factorial_eq_palmerUnnormalizedEval (p n : ℕ) (hn : 1 ≤ n) :
    nPlexCount p n * p.factorial =
      MulAction.palmerUnnormalizedEval (fun _ ↦ 2) p (n + 1) := by
  have heval : (fun _ : ℕ+ ↦ (2 : ℚ)) = fun k : ℕ+ ↦ (((fun _ : ℕ ↦ 2) (k : ℕ) : ℕ) : ℚ) := by
    funext _
    norm_num
  have hq : (nPlexCount p n : ℚ) * (p.factorial : ℚ) =
      (MulAction.palmerUnnormalizedEval (fun _ ↦ 2) p (n + 1) : ℚ) := by
    have h := nPlexCount_eq_eval_two_cycleIndex p n hn
    rw [heval, MulAction.eval_cycleIndex_perm_powersetCard_eq_palmer
      (Fin p) (Fintype.card_fin p) (n + 1) (fun _ ↦ 2)] at h
    have hfac : (p.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
    rw [h, inv_mul_eq_div, div_mul_cancel₀ _ hfac]
  exact_mod_cast hq

/-- For $1 \le n$, $p!$ divides the unnormalized cycle-index evaluation
`MulAction.palmerUnnormalizedEval (fun _ ↦ 2) p (n + 1)`. -/
theorem factorial_dvd_palmerUnnormalizedEval_two (p n : ℕ) (hn : 1 ≤ n) :
    p.factorial ∣ MulAction.palmerUnnormalizedEval (fun _ ↦ 2) p (n + 1) :=
  ⟨nPlexCount p n, by
    rw [mul_comm, nPlexCount_mul_factorial_eq_palmerUnnormalizedEval p n hn]⟩

/-- For $1 \le n$, the total number $s_p^n$ of isomorphism classes of $n$-plexes of order $p$
equals `MulAction.palmerUnnormalizedEval (fun _ ↦ 2) p (n + 1) / p!`. -/
theorem nPlexCount_eq_palmerUnnormalizedEval_div (p n : ℕ) (hn : 1 ≤ n) :
    nPlexCount p n =
      MulAction.palmerUnnormalizedEval (fun _ ↦ 2) p (n + 1) / p.factorial := by
  rw [← nPlexCount_mul_factorial_eq_palmerUnnormalizedEval p n hn,
    Nat.mul_div_cancel _ p.factorial_pos]

/-- At $(p, n) = (1, 0)$, there is a unique $0$-plex on one vertex ($s_1^0 = 1$). -/
theorem nPlexCount_one_zero : nPlexCount 1 0 = 1 := by
  have hq : (nPlexCount 1 0 : ℚ) = 1 := by
    rw [nPlexCount_eq_eval_one_countingPoly, nPlexCountingPoly_one_zero, Polynomial.eval_X]
  exact_mod_cast hq

/-- Sharpness witness for `1 ≤ n` in `nPlexCount_eq_palmerUnnormalizedEval_div`: at $p = 1$ and
$n = 0$, $s_1^0 = 1 \neq 2 = \mathrm{palmerUnnormalizedEval}(2, 1, 1) / 1!$. -/
theorem nPlexCount_one_zero_ne_palmerUnnormalizedEval_div :
    nPlexCount 1 0 ≠
      MulAction.palmerUnnormalizedEval (fun _ ↦ 2) 1 (0 + 1) / (1 : ℕ).factorial := by
  rw [nPlexCount_one_zero]
  decide

private theorem nPlexCount_eq_of_palmer {p n c : ℕ} (hn : 1 ≤ n)
    (h : MulAction.palmerUnnormalizedEval (fun _ ↦ 2) p (n + 1) = c * p.factorial) :
    nPlexCount p n = c := by
  have hmul : nPlexCount p n * p.factorial = c * p.factorial := by
    rw [nPlexCount_mul_factorial_eq_palmerUnnormalizedEval p n hn, h]
  exact Nat.eq_of_mul_eq_mul_right p.factorial_pos hmul

end PalmerEvaluation

/-! ### 2. Exact $n$-plex counts $s_p^n$ for $1 \le p \le 9$ and $1 \le n \le 3$ -/

section TableEntries

/-- The number of $1$-plexes of order $1$ is $s_1^1 = 1$. -/
theorem nPlexCount_one_one : nPlexCount 1 1 = 1 :=
  nPlexCount_eq_of_palmer (by decide) (by decide)

/-- The number of $2$-plexes of order $1$ is $s_1^2 = 1$. -/
theorem nPlexCount_one_two : nPlexCount 1 2 = 1 :=
  nPlexCount_eq_of_palmer (by decide) (by decide)

/-- The number of $3$-plexes of order $1$ is $s_1^3 = 1$. -/
theorem nPlexCount_one_three : nPlexCount 1 3 = 1 :=
  nPlexCount_eq_of_palmer (by decide) (by decide)

/-- The number of $1$-plexes of order $2$ is $s_2^1 = 2$. -/
theorem nPlexCount_two_one : nPlexCount 2 1 = 2 :=
  nPlexCount_eq_of_palmer (by decide) (by decide)

/-- The number of $2$-plexes of order $2$ is $s_2^2 = 1$. -/
theorem nPlexCount_two_two : nPlexCount 2 2 = 1 :=
  nPlexCount_eq_of_palmer (by decide) (by decide)

/-- The number of $3$-plexes of order $2$ is $s_2^3 = 1$. -/
theorem nPlexCount_two_three : nPlexCount 2 3 = 1 :=
  nPlexCount_eq_of_palmer (by decide) (by decide)

-- Note: `nPlexCount_three_one : nPlexCount 3 1 = 4` is proved in `NPlex.lean`.

/-- The number of $2$-plexes of order $3$ is $s_3^2 = 2$. -/
theorem nPlexCount_three_two : nPlexCount 3 2 = 2 :=
  nPlexCount_eq_of_palmer (by decide) (by decide)

/-- The number of $3$-plexes of order $3$ is $s_3^3 = 1$. -/
theorem nPlexCount_three_three : nPlexCount 3 3 = 1 :=
  nPlexCount_eq_of_palmer (by decide) (by decide)

/-- The number of $1$-plexes of order $4$ is $s_4^1 = 11$. -/
theorem nPlexCount_four_one : nPlexCount 4 1 = 11 :=
  nPlexCount_eq_of_palmer (by decide) (by decide)

/-- The number of $2$-plexes of order $4$ is $s_4^2 = 5$. -/
theorem nPlexCount_four_two : nPlexCount 4 2 = 5 :=
  nPlexCount_eq_of_palmer (by decide) (by decide)

/-- The number of $3$-plexes of order $4$ is $s_4^3 = 2$. -/
theorem nPlexCount_four_three : nPlexCount 4 3 = 2 :=
  nPlexCount_eq_of_palmer (by decide) (by decide)

/-- The number of $1$-plexes of order $5$ is $s_5^1 = 34$. -/
theorem nPlexCount_five_one : nPlexCount 5 1 = 34 :=
  nPlexCount_eq_of_palmer (by decide) (by decide)

/-- The number of $2$-plexes of order $5$ is $s_5^2 = 34$. -/
theorem nPlexCount_five_two : nPlexCount 5 2 = 34 :=
  nPlexCount_eq_of_palmer (by decide) (by decide)

/-- The number of $3$-plexes of order $5$ is $s_5^3 = 6$. -/
theorem nPlexCount_five_three : nPlexCount 5 3 = 6 :=
  nPlexCount_eq_of_palmer (by decide) (by decide)

/-- The number of $1$-plexes of order $6$ is $s_6^1 = 156$. -/
theorem nPlexCount_six_one : nPlexCount 6 1 = 156 :=
  nPlexCount_eq_of_palmer (by decide) (by decide)

/-- The number of $2$-plexes of order $6$ is $s_6^2 = 2136$. -/
theorem nPlexCount_six_two : nPlexCount 6 2 = 2136 :=
  nPlexCount_eq_of_palmer (by decide) (by decide)

/-- The number of $3$-plexes of order $6$ is $s_6^3 = 156$. -/
theorem nPlexCount_six_three : nPlexCount 6 3 = 156 :=
  nPlexCount_eq_of_palmer (by decide) (by decide)

/-- The number of $1$-plexes of order $7$ is $s_7^1 = 1044$. -/
theorem nPlexCount_seven_one : nPlexCount 7 1 = 1044 :=
  nPlexCount_eq_of_palmer (by decide) (by decide)

/-- The number of $2$-plexes of order $7$ is $s_7^2 = 7013320$. -/
theorem nPlexCount_seven_two : nPlexCount 7 2 = 7013320 :=
  nPlexCount_eq_of_palmer (by decide) (by decide)

/-- The number of $3$-plexes of order $7$ is $s_7^3 = 7013320$. -/
theorem nPlexCount_seven_three : nPlexCount 7 3 = 7013320 :=
  nPlexCount_eq_of_palmer (by decide) (by decide)

/-- The number of $1$-plexes of order $8$ is $s_8^1 = 12346$. -/
theorem nPlexCount_eight_one : nPlexCount 8 1 = 12346 :=
  nPlexCount_eq_of_palmer (by decide) (by decide)

/-- The number of $2$-plexes of order $8$ is $s_8^2 = 1788782616656$. -/
theorem nPlexCount_eight_two : nPlexCount 8 2 = 1788782616656 :=
  nPlexCount_eq_of_palmer (by decide) (by decide)

/-- The number of $3$-plexes of order $8$ is $s_8^3 = 29281354514767168$. -/
theorem nPlexCount_eight_three : nPlexCount 8 3 = 29281354514767168 :=
  nPlexCount_eq_of_palmer (by decide) (by decide)

/-- The number of $1$-plexes of order $9$ is $s_9^1 = 274668$. -/
theorem nPlexCount_nine_one : nPlexCount 9 1 = 274668 :=
  nPlexCount_eq_of_palmer (by decide) (by decide)

/-- The number of $2$-plexes of order $9$ is $s_9^2 = 53304527811667897248$. -/
theorem nPlexCount_nine_two : nPlexCount 9 2 = 53304527811667897248 :=
  nPlexCount_eq_of_palmer (by decide) (by decide)

/-- The number of $3$-plexes of order $9$ is $s_9^3 = 234431745534048922731115555415680$. -/
theorem nPlexCount_nine_three : nPlexCount 9 3 = 234431745534048922731115555415680 :=
  nPlexCount_eq_of_palmer (by decide) (by decide)

/-- Complete $9 \times 3$ grid of isomorphism-class counts $s_p^n$ of $n$-plexes for orders
$1 \le p \le 9$ (rows `i.1 + 1` for `i : Fin 9`) and dimensions $1 \le n \le 3$
(columns `j.1 + 1` for `j : Fin 3`). -/
theorem nPlexCount_table_values :
    (List.finRange 9).map (fun i ↦
      (List.finRange 3).map (fun j ↦ nPlexCount (i.1 + 1) (j.1 + 1))) =
      [[1, 1, 1],
       [2, 1, 1],
       [4, 2, 1],
       [11, 5, 2],
       [34, 34, 6],
       [156, 2136, 156],
       [1044, 7013320, 7013320],
       [12346, 1788782616656, 29281354514767168],
       [274668, 53304527811667897248, 234431745534048922731115555415680]] := by
  simp only [List.finRange_succ, Nat.reduceAdd, Fin.isValue, List.finRange_zero, List.map_nil,
    List.map_cons, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
    zero_add, Nat.one_mod, Nat.mod_succ, Fin.reduceSucc, Nat.reduceMod,
    nPlexCount_one_one, nPlexCount_one_two, nPlexCount_one_three,
    nPlexCount_two_one, nPlexCount_two_two, nPlexCount_two_three,
    nPlexCount_three_one, nPlexCount_three_two, nPlexCount_three_three,
    nPlexCount_four_one, nPlexCount_four_two, nPlexCount_four_three,
    nPlexCount_five_one, nPlexCount_five_two, nPlexCount_five_three,
    nPlexCount_six_one, nPlexCount_six_two, nPlexCount_six_three,
    nPlexCount_seven_one, nPlexCount_seven_two, nPlexCount_seven_three,
    nPlexCount_eight_one, nPlexCount_eight_two, nPlexCount_eight_three,
    nPlexCount_nine_one, nPlexCount_nine_two, nPlexCount_nine_three]

end TableEntries

/-! ### 3. Complement-duality coincidences for $p \le 9$ and $n \le 3$ -/

section ComplementCoincidences

/-- Complement-duality coincidence at $p = 5$: $s_5^1 = s_5^2$ because $(1 + 1) + (2 + 1) = 5$. -/
theorem nPlexCount_five_one_eq_five_two : nPlexCount 5 1 = nPlexCount 5 2 :=
  nPlexCount_eq_of_add_eq (by decide) (by decide) rfl

/-- Complement-duality coincidence at $p = 6$: $s_6^1 = s_6^3$ because $(1 + 1) + (3 + 1) = 6$. -/
theorem nPlexCount_six_one_eq_six_three : nPlexCount 6 1 = nPlexCount 6 3 :=
  nPlexCount_eq_of_add_eq (by decide) (by decide) rfl

/-- Complement-duality coincidence at $p = 7$: $s_7^2 = s_7^3$ because $(2 + 1) + (3 + 1) = 7$. -/
theorem nPlexCount_seven_two_eq_seven_three : nPlexCount 7 2 = nPlexCount 7 3 :=
  nPlexCount_eq_of_add_eq (by decide) (by decide) rfl

/-- Counting-polynomial complement duality at $p = 5$: $s_5^1(x) = s_5^2(x)$ since
$(1 + 1) + (2 + 1) = 5$. -/
theorem nPlexCountingPoly_five_one_eq_five_two :
    nPlexCountingPoly 5 1 = nPlexCountingPoly 5 2 :=
  nPlexCountingPoly_eq_of_add_eq (by decide) (by decide) rfl

/-- Counting-polynomial complement duality at $p = 6$: $s_6^1(x) = s_6^3(x)$ since
$(1 + 1) + (3 + 1) = 6$. -/
theorem nPlexCountingPoly_six_one_eq_six_three :
    nPlexCountingPoly 6 1 = nPlexCountingPoly 6 3 :=
  nPlexCountingPoly_eq_of_add_eq (by decide) (by decide) rfl

/-- Counting-polynomial complement duality at $p = 7$: $s_7^2(x) = s_7^3(x)$ since
$(2 + 1) + (3 + 1) = 7$. -/
theorem nPlexCountingPoly_seven_two_eq_seven_three :
    nPlexCountingPoly 7 2 = nPlexCountingPoly 7 3 :=
  nPlexCountingPoly_eq_of_add_eq (by decide) (by decide) rfl

end ComplementCoincidences

end Papers.arxiv_2601_04258
