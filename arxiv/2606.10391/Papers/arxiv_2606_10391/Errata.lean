module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhu, "On a Conjecture of D. B.
   Shapiro", arXiv:2606.10391, https://arxiv.org/abs/2606.10391. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_10391/README.md.
-/

public import Papers.arxiv_2606_10391.Main

/-!
# Source Discrepancies and Repaired Statements

This module provides compiling counterexamples and corrected evaluations for the two minor
typographical discrepancies in `On_a_Conjecture_of_Shapiro.tex`
(`arXiv:2606.10391`), documented in `README.md#formalization-notes`:

1. **Section 2, line 124 (`8a + 2b` vs `8a + 2^b`)**: the text defines the Hurwitz–Radon function
   at `n = 2^{4a+b} n₀` (`n₀` odd, `0 ≤ b ≤ 3`) as `8a + 2b`, missing the exponent on `2^b`.
   At `n = 1` (`a = 0, b = 0, n₀ = 1`) this gives `0` despite the existence of the `[1, 1, 1]_ℝ`
   formula, and at `n = 8` (`a = 0, b = 3, n₀ = 1`) it gives `6` despite the existence of the
   octonion `[8, 8, 8]_ℝ` (`[8, 8, 8]_ℤ`) formula.
2. **Section 4, lines 313–320 (intermediate signs in the third proof table)**: applying Lemma 2(2)
   to `z₄` with `-c x₁₀ y₁₁` produces `-c x₃ y₁₁` in `z₉`, `+c x₄ y₁₁` in `z₁₀`, `+c x₁ y₁₁` in
   `z₁₁`, `-c x₂ y₁₁` in `z₁₂`, `+c x₇ y₁₁` in `z₁₃`, `+c x₈ y₁₁` in `z₁₄`, `-c x₅ y₁₁` in `z₁₅`,
   and `-c x₆ y₁₁` in `z₁₆` (exact opposite signs on all eight forms to lines 313–320, as if the
   table had been computed from `+c x₁₀ y₁₁` rather than `-c x₁₀ y₁₁`). Comparing `z₁₄` between the
   first table (`-c x₈ y₁₁`, line 287) and the corrected third table (`+c x₈ y₁₁`) — or similarly
   `z₁₃`, `z₁₅`, or `z₁₆` — yields `c = 0` and leaves Theorem 1 intact.

## Main declarations

- `Papers.arxiv_2606_10391.radonHurwitz_literal_typo_ne_at_one`,
  `Papers.arxiv_2606_10391.existsRealComposition_one_exceeds_literal_typo`: counterexample at
  `n = 1` (`a = 0, b = 0, n₀ = 1`) refuting `r ≤ 8a + 2b`.
- `Papers.arxiv_2606_10391.radonHurwitz_literal_typo_ne_at_eight`,
  `Papers.arxiv_2606_10391.existsRealComposition_eight_exceeds_literal_typo`: counterexample at
  `n = 8` (`a = 0, b = 3, n₀ = 1`) using the explicit `[8, 8, 8]_ℤ` Cayley–Dickson octonion
  composition formula.
- `Papers.arxiv_2606_10391.third_table_corrected_signs_from_z4`: exact sign table `(z₉, …, z₁₆)`
  forced by Lemma 2(2) from `-c x₁₀ y₁₁` in `z₄`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2606_10391

/-! ### Item 1: `8a + 2b` vs `8a + 2^b` in Section 2, line 124 -/

section RadonHurwitzTypo

/-- At `(a, b, n₀) = (0, 0, 1)` (`n = 1`), `TauCeti.radonHurwitz 1 = 1 = 8 * 0 + 2 ^ 0`, whereas
the unexponentiated expression `8 * 0 + 2 * 0` evaluates to `0`. -/
theorem radonHurwitz_literal_typo_ne_at_one :
    2 ^ (4 * 0 + 0) * 1 = 1 ∧ Odd 1 ∧ (0 : ℕ) ≤ 3 ∧
      TauCeti.radonHurwitz 1 = 1 ∧ 8 * 0 + 2 * 0 = 0 ∧
      TauCeti.radonHurwitz 1 ≠ 8 * 0 + 2 * 0 := by
  refine ⟨by norm_num, odd_one, by decide, TauCeti.radonHurwitz_one, by norm_num, ?_⟩
  rw [TauCeti.radonHurwitz_one]
  decide

/-- Counterexample at `n = 1` (`a = 0, b = 0, n₀ = 1`) refuting the literal bound `r ≤ 8a + 2b`
in `[r, n, n]_ℝ` existence: `[1, 1, 1]_ℝ` exists (`r = 1`), yet `¬ (1 ≤ 8 * 0 + 2 * 0)`. -/
theorem existsRealComposition_one_exceeds_literal_typo :
    ExistsRealComposition 1 1 1 ∧ ¬ (1 ≤ 8 * 0 + 2 * 0) := by
  refine ⟨?_, by decide⟩
  simpa using existsRealComposition_mul 1 1

/-- At `(a, b, n₀) = (0, 3, 1)` (`n = 8`), `TauCeti.radonHurwitz 8 = 8 = 8 * 0 + 2 ^ 3`, whereas
the unexponentiated expression `8 * 0 + 2 * 3` evaluates to `6`. -/
theorem radonHurwitz_literal_typo_ne_at_eight :
    2 ^ (4 * 0 + 3) * 1 = 8 ∧ Odd 1 ∧ (3 : ℕ) ≤ 3 ∧
      TauCeti.radonHurwitz 8 = 8 ∧ 8 * 0 + 2 * 3 = 6 ∧
      TauCeti.radonHurwitz 8 ≠ 8 * 0 + 2 * 3 := by
  refine ⟨by norm_num, odd_one, by decide, TauCeti.radonHurwitz_eight, by norm_num, ?_⟩
  rw [TauCeti.radonHurwitz_eight]
  decide

/-- Counterexample at `n = 8` (`a = 0, b = 3, n₀ = 1`) refuting the literal bound `r ≤ 8a + 2b`
in `[r, n, n]_ℝ` existence: restricting Yiu's `[10, 10, 16]_ℤ` matrix to its upper-left `8 × 8`
octonion block yields an `[8, 8, 8]_ℤ` (hence `[8, 8, 8]_ℝ`) composition formula with `r = 8`,
yet `¬ (8 ≤ 8 * 0 + 2 * 3)`. -/
theorem existsRealComposition_eight_exceeds_literal_typo :
    ExistsIntComposition 8 8 8 ∧ ExistsRealComposition 8 8 8 ∧ ¬ (8 ≤ 8 * 0 + 2 * 3) := by
  let M₈ : Matrix (Fin 8) (Fin 8) (Fin 8) :=
    Matrix.of fun i j ↦ ⟨i.val ^^^ j.val, Nat.xor_lt_two_pow (n := 3) i.isLt j.isLt⟩
  let ε₈ : Fin 8 → Fin 8 → ℤ :=
    fun i j ↦ Matrix.yiuIntercalateSign (Fin.castLE (by decide) i) (Fin.castLE (by decide) j)
  let c8_16 : Fin 8 → Fin 16 := Fin.castLE (by decide : 8 ≤ 16)
  let c8_10 : Fin 8 → Fin 10 := Fin.castLE (by decide : 8 ≤ 10)
  have hM_map : M₈.map c8_16 = Matrix.yiuIntercalateMatrix.submatrix c8_10 c8_10 := by
    refine Matrix.ext fun i j ↦ ?_
    ext
    rfl
  have hcast_inj : Function.Injective c8_16 := Fin.castLE_injective _
  have hcast10_inj : Function.Injective c8_10 := Fin.castLE_injective _
  have hI₈ : M₈.IsIntercalate := by
    rw [← Matrix.isIntercalate_map_iff hcast_inj, hM_map]
    exact Matrix.isIntercalate_yiuIntercalateMatrix.submatrix hcast10_inj hcast10_inj
  have hε₈ : M₈.IsConsistentlySigned ε₈ := by
    have hsub := Matrix.isConsistentlySigned_yiuIntercalateMatrix.submatrix hcast10_inj hcast10_inj
    rw [← hM_map] at hsub
    refine ⟨hsub.pm_one, fun i j i' j' hi hj hm ↦ hsub.rect_neg_one hi hj ?_⟩
    simpa [Matrix.map_apply] using congrArg c8_16 hm
  have hint : ExistsIntComposition 8 8 8 :=
    ⟨intBilinOfFinMatrix M₈ ε₈, isIntComposition_intBilinOfFinMatrix M₈ ε₈ hI₈ hε₈⟩
  exact ⟨hint, hint.existsRealComposition, by decide⟩

end RadonHurwitzTypo

/-! ### Item 2: Exact `z₉, …, z₁₆` sign table from `-c x₁₀ y₁₁` in `z₄` (lines 313–320) -/

section ThirdTableSigns

/-- Exact verification of the eight `-(c_{i₀,j₀} c_{9,j₀}) * (-1)` sign factors produced when
applying Lemma 2(2) to `-c x₁₀ y₁₁` (`i₁ = 9`) against the eight prefix terms of `z₄` (`k₀ = 3`):
- `z₉` (`k = 8`, `x₃ y₁₁` / `i₀ = 2`, via `j₀ = 1`): `-1` (printed `+c` on line 313),
- `z₁₀` (`k = 9`, `x₄ y₁₁` / `i₀ = 3`, via `j₀ = 0`): `+1` (printed `-c` on line 314),
- `z₁₁` (`k = 10`, `x₁ y₁₁` / `i₀ = 0`, via `j₀ = 3`): `+1` (printed `-c` on line 315),
- `z₁₂` (`k = 11`, `x₂ y₁₁` / `i₀ = 1`, via `j₀ = 2`): `-1` (printed `+c` on line 316),
- `z₁₃` (`k = 12`, `x₇ y₁₁` / `i₀ = 6`, via `j₀ = 5`): `+1` (printed `-c` on line 317; opposite
  to `-c x₇ y₁₁` from `z₃` on line 286),
- `z₁₄` (`k = 13`, `x₈ y₁₁` / `i₀ = 7`, via `j₀ = 4`): `+1` (printed `-c` on line 318; opposite
  to `-c x₈ y₁₁` from `z₃` on line 287, forcing `c = 0`),
- `z₁₅` (`k = 14`, `x₅ y₁₁` / `i₀ = 4`, via `j₀ = 7`): `-1` (printed `+c` on line 319; opposite
  to `+c x₅ y₁₁` from `z₃` on line 288),
- `z₁₆` (`k = 15`, `x₆ y₁₁` / `i₀ = 5`, via `j₀ = 6`): `-1` (printed `+c` on line 320; opposite
  to `+c x₆ y₁₁` from `z₃` on line 289). -/
theorem third_table_corrected_signs_from_z4 :
    (-(Matrix.yiuIntercalateSign 2 1 * Matrix.yiuIntercalateSign 9 1) * (-1) = -1) ∧
    (-(Matrix.yiuIntercalateSign 3 0 * Matrix.yiuIntercalateSign 9 0) * (-1) = 1) ∧
    (-(Matrix.yiuIntercalateSign 0 3 * Matrix.yiuIntercalateSign 9 3) * (-1) = 1) ∧
    (-(Matrix.yiuIntercalateSign 1 2 * Matrix.yiuIntercalateSign 9 2) * (-1) = -1) ∧
    (-(Matrix.yiuIntercalateSign 6 5 * Matrix.yiuIntercalateSign 9 5) * (-1) = 1) ∧
    (-(Matrix.yiuIntercalateSign 7 4 * Matrix.yiuIntercalateSign 9 4) * (-1) = 1) ∧
    (-(Matrix.yiuIntercalateSign 4 7 * Matrix.yiuIntercalateSign 9 7) * (-1) = -1) ∧
    (-(Matrix.yiuIntercalateSign 5 6 * Matrix.yiuIntercalateSign 9 6) * (-1) = -1) ∧
    (-(Matrix.yiuIntercalateSign 7 5 * Matrix.yiuIntercalateSign 8 5) * 1 = -1) := by
  decide

end ThirdTableSigns

end Papers.arxiv_2606_10391

end
