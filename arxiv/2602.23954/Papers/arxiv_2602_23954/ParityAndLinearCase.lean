module

/- Source paper attribution (adapted work):
Authors: Rajat Adak, Yash Bakshi, L. Sunil Chandran, Saraswati Girish Nanoti
Title: Off-diagonal Rado number for $x+y+c=z$ and $x+qy=z$
Source: arXiv:2602.23954 (2026-02-27), https://arxiv.org/abs/2602.23954
Copyright © 2026 Rajat Adak, Yash Bakshi, L. Sunil Chandran, Saraswati Girish Nanoti.
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranties (see Section 5 of CC BY 4.0).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: Neither the original authors nor licensors endorse this work. -/
public import Papers.arxiv_2602_23954.Defs

/-!
# Parity Coloring and the Linear Case $q = 1$ for `R_2(c, q)` (`arXiv:2602.23954v1`)

This module formalizes Cases 1 and 2 of the main theorem of Rajat Adak, Yash Bakshi,
L. Sunil Chandran, and Saraswati Girish Nanoti, *Off-diagonal Rado number for $x+y+c=z$ and
$x+qy=z$*:

1. **Case 1 (`c` and `q` both odd)**: `Papers.arxiv_2602_23954.parityColoring` colors odd
   integers blue (`1`) and even integers red (`0`), avoiding red solutions to `x + y + c = z` and
   blue solutions to `x + q * y = z` on every `[1, N]`, proving `offDiagRado (c : ℤ) (q : ℤ) = ⊤`.
2. **Case 2 lower bound (`q = 1`, `c : ℕ`)**: `Papers.arxiv_2602_23954.linearCaseLowerColoring`
   colors `[1, c + 1]` red and `[c + 2, 2 * c + 3]` blue, avoiding monochromatic solutions on
   `[1, 2 * c + 3]` and yielding `2 * c + 4 ≤ offDiagRado (c : ℤ) 1`.
3. **Case 2 upper bound and exact formula (`q = 1`, `1 ≤ c` even)**: forcing chains starting from
   the color of `1` rule out avoiding `2`-colorings of `[1, 2 * c + 4]`, giving
   `offDiagRado (c : ℤ) 1 = 2 * c + 4`, together with the `c = 0` boundary remark
   `offDiagRado 0 1 = 5 ≠ 4`.

## Main declarations

- `Papers.arxiv_2602_23954.parityColoring`,
  `Papers.arxiv_2602_23954.avoidsRadoSystem_parityColoring`,
  `Papers.arxiv_2602_23954.offDiagRado_eq_top_of_odd`:
  the parity `2`-coloring and infinitude of `R_2(c, q)` when `c` and `q` are both odd.
- `Papers.arxiv_2602_23954.linearCaseLowerColoring`,
  `Papers.arxiv_2602_23954.avoidsRadoSystem_linearCaseLowerColoring`,
  `Papers.arxiv_2602_23954.two_mul_add_four_le_offDiagRado_one`:
  the threshold lower-bound coloring and `2 * c + 4 ≤ R_2(c, 1)` for all `c : ℕ`.
- `Papers.arxiv_2602_23954.offDiagRado_one_le_two_mul_add_four`,
  `Papers.arxiv_2602_23954.offDiagRado_one_eq_of_even`,
  `Papers.arxiv_2602_23954.offDiagRado_zero_one_ne_four`:
  the forcing upper bound `R_2(c, 1) ≤ 2 * c + 4`, exact formula `R_2(c, 1) = 2 * c + 4` for
  positive even `c`, and the `c = 0` remark `R_2(0, 1) = 5 ≠ 4`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3, Case 1 (`main.tex:170–199`):
  `Papers.arxiv_2602_23954.parityColoring`,
  `Papers.arxiv_2602_23954.avoidsRadoSystem_parityColoring`,
  `Papers.arxiv_2602_23954.offDiagRado_eq_top_of_odd`.
- Section 3, Case 2, Claim 3.1 (`main.tex:211–234`):
  `Papers.arxiv_2602_23954.linearCaseLowerColoring`,
  `Papers.arxiv_2602_23954.avoidsRadoSystem_linearCaseLowerColoring`,
  `Papers.arxiv_2602_23954.two_mul_add_four_le_offDiagRado_one`.
- Section 3, Case 2, Claim 3.2 (`main.tex:236–287`):
  private forcing lemmas `linearCase_upper_red_one` and `linearCase_upper_blue_one`, and
  `Papers.arxiv_2602_23954.offDiagRado_one_le_two_mul_add_four`.
- Section 3, Case 2 conclusion and Remark (`main.tex:288–292`):
  `Papers.arxiv_2602_23954.offDiagRado_one_eq_of_even`,
  `Papers.arxiv_2602_23954.offDiagRado_zero_one_ne_four`.
-/

public section

namespace Papers.arxiv_2602_23954

open Combinatorics

/-! ### 1. Case 1: Both Parameters Odd -/

section ParityCase

/-- The parity `2`-coloring of `ℕ` assigning blue (`1`) to odd integers and red (`0`) to even
integers. -/
def parityColoring : ℕ → Fin 2 :=
  fun n ↦ if Odd n then 1 else 0

/-- Definitional equality for `parityColoring`. -/
lemma parityColoring_def (n : ℕ) :
    parityColoring n = if Odd n then 1 else 0 := by rfl

/-- Odd natural numbers are colored blue (`1`) by `parityColoring`. -/
@[simp]
lemma parityColoring_of_odd {n : ℕ} (hn : Odd n) : parityColoring n = 1 := by
  simp [parityColoring_def, hn]

/-- Even natural numbers are colored red (`0`) by `parityColoring`. -/
@[simp]
lemma parityColoring_of_even {n : ℕ} (hn : Even n) : parityColoring n = 0 := by
  simp [parityColoring_def, Nat.not_odd_iff_even.mpr hn]

/-- Characterization of `parityColoring n = 1` via oddness of `n`. -/
@[simp, grind =]
lemma parityColoring_eq_one_iff {n : ℕ} : parityColoring n = 1 ↔ Odd n := by
  by_cases hn : Odd n
  · simp [hn]
  · simp [Nat.not_odd_iff_even.mp hn]

/-- Characterization of `parityColoring n = 0` via evenness of `n`. -/
@[simp, grind =]
lemma parityColoring_eq_zero_iff {n : ℕ} : parityColoring n = 0 ↔ Even n := by
  by_cases hn : Odd n
  · simp [hn, Nat.not_even_iff_odd.mpr hn]
  · simp [Nat.not_odd_iff_even.mp hn]

/-- When `c` and `q` are both odd, `parityColoring` avoids both a red solution to
`x + y + c = z` and a blue solution to `x + q * y = z` on `[1, N]`. -/
theorem avoidsRadoSystem_parityColoring {c q N : ℕ} (hc : Odd c) (hq : Odd q) :
    AvoidsRadoSystem c q N parityColoring := by
  rw [avoidsRadoSystem_iff_forall]
  refine ⟨?_, ?_⟩
  · intro x y z _ _ _ heq hcx hcy hcz
    have hx : Even x := parityColoring_eq_zero_iff.mp hcx
    have hy : Even y := parityColoring_eq_zero_iff.mp hcy
    have hodd : Odd z := heq ▸ (hx.add hy).add_odd hc
    exact Nat.not_even_iff_odd.mpr hodd (parityColoring_eq_zero_iff.mp hcz)
  · intro x y z _ _ _ _ heq hcx hcy hcz
    have hx : Odd x := parityColoring_eq_one_iff.mp hcx
    have hy : Odd y := parityColoring_eq_one_iff.mp hcy
    have heven : Even z := heq ▸ hx.add_odd (hq.mul hy)
    exact Nat.not_odd_iff_even.mpr heven (parityColoring_eq_one_iff.mp hcz)

/-- When `c` and `q` are both odd, `offDiagRado (c : ℤ) (q : ℤ) = ⊤`. -/
theorem offDiagRado_eq_top_of_odd {c q : ℕ} (hc : Odd c) (hq : Odd q) :
    offDiagRado (c : ℤ) (q : ℤ) = ⊤ :=
  offDiagRado_eq_top_of_avoids fun _ _ ↦ ⟨parityColoring, avoidsRadoSystem_parityColoring hc hq⟩

end ParityCase

/-! ### 2. Case 2: The Linear Case `q = 1` -/

section LinearCase

/-- Lower-bound `2`-coloring for the `q = 1` case, assigning red (`0`) to `n ≤ c + 1` and blue
(`1`) to `c + 1 < n`. -/
def linearCaseLowerColoring (c : ℕ) : ℕ → Fin 2 :=
  fun n ↦ if n ≤ c + 1 then 0 else 1

/-- Definitional equality for `linearCaseLowerColoring`. -/
lemma linearCaseLowerColoring_def (c n : ℕ) :
    linearCaseLowerColoring c n = if n ≤ c + 1 then 0 else 1 := by rfl

/-- Integers at most `c + 1` are colored red (`0`) by `linearCaseLowerColoring c`. -/
@[simp]
lemma linearCaseLowerColoring_of_le {c n : ℕ} (hn : n ≤ c + 1) :
    linearCaseLowerColoring c n = 0 := by
  simp [linearCaseLowerColoring_def, hn]

/-- Integers exceeding `c + 1` are colored blue (`1`) by `linearCaseLowerColoring c`. -/
@[simp]
lemma linearCaseLowerColoring_of_gt {c n : ℕ} (hn : c + 1 < n) :
    linearCaseLowerColoring c n = 1 := by
  simp [linearCaseLowerColoring_def, not_le_of_gt hn]

/-- Characterization of `linearCaseLowerColoring c n = 0`. -/
@[simp, grind =]
lemma linearCaseLowerColoring_eq_zero_iff {c n : ℕ} :
    linearCaseLowerColoring c n = 0 ↔ n ≤ c + 1 := by
  by_cases hn : n ≤ c + 1
  · simp [hn]
  · simp [hn, lt_of_not_ge hn]

/-- Characterization of `linearCaseLowerColoring c n = 1`. -/
@[simp, grind =]
lemma linearCaseLowerColoring_eq_one_iff {c n : ℕ} :
    linearCaseLowerColoring c n = 1 ↔ c + 1 < n := by
  by_cases hn : n ≤ c + 1
  · simp [hn, not_lt_of_ge hn]
  · simp [lt_of_not_ge hn]

/-- For every `c : ℕ`, `linearCaseLowerColoring c` avoids both a red solution to
`x + y + c = z` and a blue solution to `x + y = z` within `[1, 2 * c + 3]`. -/
theorem avoidsRadoSystem_linearCaseLowerColoring (c : ℕ) :
    AvoidsRadoSystem c 1 (2 * c + 3) (linearCaseLowerColoring c) := by
  rw [avoidsRadoSystem_iff_forall]
  refine ⟨?_, ?_⟩
  · intro x y z hx hy _ heq _ _ hcz
    have hz : z ≤ c + 1 := linearCaseLowerColoring_eq_zero_iff.mp hcz
    omega
  · intro x y z _ _ _ hz heq hcx hcy _
    have hx : c + 1 < x := linearCaseLowerColoring_eq_one_iff.mp hcx
    have hy : c + 1 < y := linearCaseLowerColoring_eq_one_iff.mp hcy
    omega

/-- Lower bound for `q = 1`: `2 * c + 4 ≤ offDiagRado (c : ℤ) 1` for every `c : ℕ`. -/
theorem two_mul_add_four_le_offDiagRado_one (c : ℕ) :
    ((2 * c + 4 : ℕ) : ℕ∞) ≤ offDiagRado (c : ℤ) 1 := by
  simpa only [Nat.cast_one] using
    coe_add_one_le_offDiagRado_of_avoids (avoidsRadoSystem_linearCaseLowerColoring c)

/-- Forcing contradiction in `[1, 2 * c + 4]` when `1 ≤ c` is even and `χ 1 = 0` (red). -/
private lemma linearCase_upper_red_one {c : ℕ} {χ : ℕ → Fin 2} (hc_pos : 1 ≤ c)
    (hc_even : Even c) (hχ : AvoidsRadoSystem c 1 (2 * c + 4) χ) (h1 : χ 1 = 0) : False := by
  obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp hc_even
  have hk : 1 ≤ k := by omega
  have h2k2 : χ (2 * k + 2) = 1 :=
    hχ.force_blue_of_shift_z (by omega) (by omega) (by omega) (by omega) h1 h1
  have h4k4 : χ (4 * k + 4) = 0 :=
    hχ.force_red_of_dilate_z (by omega) (by omega) (by omega) (by omega) (by omega) h2k2 h2k2
  have hk2 : χ (k + 2) = 1 :=
    hχ.force_blue_of_shift_diag (by omega) (by omega) (by omega) h4k4
  have h3k4 : χ (3 * k + 4) = 0 :=
    hχ.force_red_of_dilate_z (by omega) (by omega) (by omega) (by omega) (by omega) h2k2 hk2
  have hk3 : χ (k + 3) = 1 :=
    hχ.force_blue_of_shift_y (by omega) (by omega) (by omega) (by omega) h1 h3k4
  have h2k5 : χ (2 * k + 5) = 0 :=
    hχ.force_red_of_dilate_z (by omega) (by omega) (by omega) (by omega) (by omega) hk2 hk3
  have h4 : χ 4 = 1 :=
    hχ.force_blue_of_shift_y (by omega) (by omega) (by omega) (by omega) h1 h2k5
  have h2 : χ 2 = 0 :=
    hχ.force_red_of_dilate_diag (by omega) (by omega) (by omega) h4
  have h2k4 : χ (2 * k + 4) = 0 :=
    hχ.force_red_of_dilate_z (by omega) (by omega) (by omega) (by omega) (by omega) hk2 hk2
  exact hχ.no_red_triple (by omega) (by omega) (by omega) (by omega) h2 h2 h2k4

/-- Forcing contradiction in `[1, 2 * c + 4]` when `1 ≤ c` is even and `χ 1 = 1` (blue). -/
private lemma linearCase_upper_blue_one {c : ℕ} {χ : ℕ → Fin 2} (hc_pos : 1 ≤ c)
    (hc_even : Even c) (hχ : AvoidsRadoSystem c 1 (2 * c + 4) χ) (h1 : χ 1 = 1) : False := by
  obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp hc_even
  have hk : 1 ≤ k := by omega
  have h2 : χ 2 = 0 :=
    hχ.force_red_of_dilate_z (by omega) (by omega) (by omega) (by omega) (by omega) h1 h1
  have h2k4 : χ (2 * k + 4) = 1 :=
    hχ.force_blue_of_shift_z (by omega) (by omega) (by omega) (by omega) h2 h2
  have hk2 : χ (k + 2) = 0 :=
    hχ.force_red_of_dilate_diag (by omega) (by omega) (by omega) h2k4
  have h3k4 : χ (3 * k + 4) = 1 :=
    hχ.force_blue_of_shift_z (by omega) (by omega) (by omega) (by omega) h2 hk2
  have hk0 : χ k = 0 :=
    hχ.force_red_of_dilate_x (by omega) (by omega) (by omega) (by omega) (by omega) h2k4 h3k4
  have h4k : χ (4 * k) = 1 :=
    hχ.force_blue_of_shift_z (by omega) (by omega) (by omega) (by omega) hk0 hk0
  have h2k : χ (2 * k) = 0 :=
    hχ.force_red_of_dilate_diag (by omega) (by omega) (by omega) h4k
  have h4k2 : χ (4 * k + 2) = 1 :=
    hχ.force_blue_of_shift_z (by omega) (by omega) (by omega) (by omega) h2 h2k
  have h2k1 : χ (2 * k + 1) = 0 :=
    hχ.force_red_of_dilate_diag (by omega) (by omega) (by omega) h4k2
  have h4k3 : χ (4 * k + 3) = 1 :=
    hχ.force_blue_of_shift_z (by omega) (by omega) (by omega) (by omega) h2 h2k1
  have h4k4 : χ (4 * k + 4) = 1 :=
    hχ.force_blue_of_shift_z (by omega) (by omega) (by omega) (by omega) hk2 hk2
  exact hχ.no_blue_triple (by omega) (by omega) (by omega) (by omega) (by omega) h1 h4k3 h4k4

/-- Upper bound for `q = 1` and positive even `c`: `offDiagRado (c : ℤ) 1 ≤ 2 * c + 4`. -/
theorem offDiagRado_one_le_two_mul_add_four {c : ℕ} (hc_pos : 1 ≤ c) (hc_even : Even c) :
    offDiagRado (c : ℤ) 1 ≤ ((2 * c + 4 : ℕ) : ℕ∞) := by
  simpa only [Nat.cast_one] using offDiagRado_le_coe_of_contradiction (c := c) (q := 1)
    (N := 2 * c + 4) (by omega) fun χ hχ ↦ by
      have h1 : χ 1 = 0 ∨ χ 1 = 1 := by omega
      rcases h1 with h0 | h1
      · exact linearCase_upper_red_one hc_pos hc_even hχ h0
      · exact linearCase_upper_blue_one hc_pos hc_even hχ h1

/-- Exact formula at `q = 1` for positive even `c`: `offDiagRado (c : ℤ) 1 = 2 * c + 4`. -/
theorem offDiagRado_one_eq_of_even {c : ℕ} (hc_pos : 1 ≤ c) (hc_even : Even c) :
    offDiagRado (c : ℤ) 1 = ((2 * c + 4 : ℕ) : ℕ∞) :=
  le_antisymm (offDiagRado_one_le_two_mul_add_four hc_pos hc_even)
    (two_mul_add_four_le_offDiagRado_one c)

/-- Boundary separation at `c = 0` and `q = 1`: `offDiagRado 0 1 = 5 ≠ 2 * 0 + 4`. -/
theorem offDiagRado_zero_one_ne_four :
    offDiagRado 0 1 = 5 ∧ offDiagRado 0 1 ≠ ((2 * 0 + 4 : ℕ) : ℕ∞) := by
  refine ⟨offDiagRado_zero_one_eq_five, ?_⟩
  rw [offDiagRado_zero_one_eq_five]
  decide

end LinearCase

end Papers.arxiv_2602_23954
