module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urban Larsson, Hikaru Manabe, Ryohei
   Miyadera, "A Subtraction Nim with a Pass", arXiv:2605.14321,
   https://arxiv.org/abs/2605.14321. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14321.Defs

/-!
# Subtraction Nim without Pass: Periodicity, Block Structure, and Reverse-Mex

This module formalizes Section 2 of *A Subtraction Nim with a Pass* (`arXiv:2605.14321`) inside
`namespace Papers.arxiv_2605_14321`, establishing the exact `8 * n`-periodic closed form of
`grundyNoPass`, the Figure 1 block decomposition, and the global reverse-mex property
`hasReverseMex` for every parameter `1 ≤ n`.

## Main declarations

- `grundyNoPass_eq_mod`, `grundyNoPass_eq_mod_div`, `grundyNoPass_lt_four`,
  `grundyNoPass_periodic`, `grundyNoPass_mod_eight_n`, `grundyNoPass_four_n_mul_add`
- `grundyNoPass_period_block0`, `grundyNoPass_period_block1`,
  `grundyNoPass_period_block2`, `grundyNoPass_period_block3`
- `grundyNoPass_map_range_first_four_n`, `grundyNoPass_map_range_second_four_n`,
  `grundyNoPass_map_range_eight_n`, `grundyNoPass_map_range_period_block`
- `grundyNoPass_reverseMex`, `hasReverseMex_subtractionNim`

## Source correspondence

- `subtraction.tex` (Section 2, L180–472):
  - Figure 1 (L218–226, `substractionkey1.eps.png`):
    `grundyNoPass_map_range_first_four_n`, `grundyNoPass_map_range_second_four_n`,
    `grundyNoPass_map_range_eight_n`, `grundyNoPass_map_range_period_block`.
  - Theorem 2 and Equations (1)–(4) (L230–251):
    `grundyNoPass_period_block0`, `grundyNoPass_period_block1`,
    `grundyNoPass_period_block2`, `grundyNoPass_period_block3`, `grundyNoPass_eq_mod`.
  - Theorem 3 (L406–411):
    `grundyNoPass_reverseMex`, `hasReverseMex_subtractionNim`.

## Formalization notes

- Both Theorem 2 and Theorem 3 hold for all `1 ≤ n` (generalizing the `3 ≤ n` standing assumption
  of Definitions 1 and 5). Minor typographical slips in the source proofs (`pt+t` for `ph+t` at
  L290, `p ∈ ℤ_{\ge 0}` for `k ∈ ℤ_{\ge 0}` at L413, and `x+n+2` for `x+4n+2` at L431, L435)
  do not affect the mathematical claims.
-/

public section

namespace Papers.arxiv_2605_14321

/-! ### 1. Modular arithmetic helpers and closed form for `grundyNoPass` -/

private lemma mod_four_add_four_n (x n : ℕ) : (x + 4 * n) % 4 = x % 4 := by
  simp [Nat.mul_comm]

private lemma mod_four_sub_four_n {x n : ℕ} (hx : 4 * n ≤ x) : (x - 4 * n) % 4 = x % 4 := by
  have h : x = (x - 4 * n) + 4 * n := by omega
  conv_rhs => rw [h]
  exact (mod_four_add_four_n (x - 4 * n) n).symm

private lemma sub_mod_of_le_mod {m x d : ℕ} (h : d ≤ x % m) : (x - d) % m = x % m - d := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hdiv : x = x % m + m * (x / m) := by
      have := Nat.div_add_mod x m
      omega
    have hxsub : x - d = (x % m - d) + m * (x / m) := by omega
    rw [hxsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    have := Nat.mod_lt x hmpos
    omega

private lemma sub_mod_of_mod_lt {m x d : ℕ} (hdx : d ≤ x) (hdm : d ≤ m) (hlt : x % m < d) :
    (x - d) % m = m + x % m - d := by
  have hmpos : 0 < m := by omega
  have hdiv : x = x % m + m * (x / m) := by
    have := Nat.div_add_mod x m
    omega
  have hq : 1 ≤ x / m := by
    rcases Nat.eq_zero_or_pos (x / m) with hq0 | hqpos
    · rw [hq0, Nat.mul_zero, Nat.add_zero] at hdiv
      omega
    · exact hqpos
  have hxsub : x - d = (m + x % m - d) + m * (x / m - 1) := by
    have hmul : m * (x / m) = m + m * (x / m - 1) := by
      calc
        m * (x / m) = m * (1 + (x / m - 1)) := by congr 1; omega
        _ = m + m * (x / m - 1) := by ring
    omega
  rw [hxsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  omega

private lemma add_mod_of_add_lt {m x d : ℕ} (h : x % m + d < m) : (x + d) % m = x % m + d := by
  have hdiv : x = x % m + m * (x / m) := by
    have := Nat.div_add_mod x m
    omega
  have hxadd : x + d = (x % m + d) + m * (x / m) := by omega
  rw [hxadd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

private lemma add_mod_of_le_add {m x d : ℕ} (hd : d ≤ m) (h : m ≤ x % m + d) :
    (x + d) % m = x % m + d - m := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hdiv : x = x % m + m * (x / m) := by
      have := Nat.div_add_mod x m
      omega
    have hxadd : x + d = (x % m + d - m) + m * (x / m + 1) := by
      calc
        x + d = x % m + d + m * (x / m) := by omega
        _ = (x % m + d - m) + (m + m * (x / m)) := by omega
        _ = (x % m + d - m) + m * (x / m + 1) := by ring
    rw [hxadd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    have := Nat.mod_lt x hmpos
    omega

/-- Closed-form modular formula for `grundyNoPass n x` when `1 ≤ n`. -/
theorem grundyNoPass_eq_mod {n : ℕ} (hn : 1 ≤ n) (x : ℕ) :
    grundyNoPass n x =
      if x % (8 * n) < 4 * n then (if x % 4 < 2 then 0 else 1)
      else (if x % 4 < 2 then 2 else 3) := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    have h8n : 0 < 8 * n := by omega
    have hrmod : x % (8 * n) < 8 * n := Nat.mod_lt x h8n
    have hx4_div : (x % (8 * n)) % 4 = x % 4 := by
      have hdiv : x = x % (8 * n) + 4 * (2 * n * (x / (8 * n))) := by
        have := Nat.div_add_mod x (8 * n)
        linarith
      conv_rhs => rw [hdiv]
      exact (Nat.add_mul_mod_self_left (x % (8 * n)) 4 (2 * n * (x / (8 * n)))).symm
    rcases lt_or_ge x 2 with hx2 | hx2
    · rw [grundyNoPass_lt_two hn hx2]
      have hm1 : x % (8 * n) = x := Nat.mod_eq_of_lt (by omega)
      have hm2 : x % 4 = x := Nat.mod_eq_of_lt (by omega)
      simp only [hm1, hm2]
      split_ifs <;> omega
    · rcases lt_or_ge x (4 * n) with hx4n | hx4n
      · rw [grundyNoPass_two_le_lt hx2 hx4n]
        have ih2 := ih (x - 2) (by omega)
        have hmx : x % (8 * n) = x := Nat.mod_eq_of_lt (by omega)
        have hmx2 : (x - 2) % (8 * n) = x - 2 := Nat.mod_eq_of_lt (by omega)
        rw [hmx2] at ih2
        have hlt2 : x - 2 < 4 * n := by omega
        simp only [hlt2, ↓reduceIte] at ih2
        rw [ih2, hmx]
        simp only [hx4n, ↓reduceIte]
        by_cases hmod4 : x % 4 < 2
        · have hsub4 : ¬ (x - 2) % 4 < 2 := by omega
          simp only [hmod4, hsub4, ↓reduceIte]
          decide
        · have hsub4 : (x - 2) % 4 < 2 := by omega
          simp only [hmod4, hsub4, ↓reduceIte]
          decide
      · rcases lt_or_ge x (4 * n + 2) with hx4n2 | hx4n2
        · rw [grundyNoPass_four_n_le_lt hn hx4n hx4n2]
          have ih2 := ih (x - 2) (by omega)
          have ih4n := ih (x - 4 * n) (by omega)
          have hmx : x % (8 * n) = x := Nat.mod_eq_of_lt (by omega)
          have hmx2 : (x - 2) % (8 * n) = x - 2 := Nat.mod_eq_of_lt (by omega)
          have hmx4n : (x - 4 * n) % (8 * n) = x - 4 * n := Nat.mod_eq_of_lt (by omega)
          rw [hmx2] at ih2
          rw [hmx4n] at ih4n
          have hlt2 : x - 2 < 4 * n := by omega
          have hlt4n : x - 4 * n < 4 * n := by omega
          have hsub4n4 : (x - 4 * n) % 4 < 2 := by omega
          have hx4 : x % 4 < 2 := by
            rw [← mod_four_sub_four_n hx4n]
            exact hsub4n4
          have hsub24 : ¬ (x - 2) % 4 < 2 := by omega
          simp only [hlt2, hsub24, ↓reduceIte] at ih2
          simp only [hlt4n, hsub4n4, ↓reduceIte] at ih4n
          rw [ih2, ih4n, hmx]
          have hge : ¬ x < 4 * n := by omega
          simp only [hge, hx4, ↓reduceIte]
          decide
        · rw [grundyNoPass_four_n_add_two_le hn hx4n2]
          have ih2 := ih (x - 2) (by omega)
          have ih4n := ih (x - 4 * n) (by omega)
          have ih4n2 := ih (x - (4 * n + 2)) (by omega)
          have h4nx : 4 * n ≤ x := by omega
          have hsub4n_mod4 : (x - 4 * n) % 4 = x % 4 := mod_four_sub_four_n h4nx
          have hsub4n2_mod4 : (x - (4 * n + 2)) % 4 = ((x - 4 * n) - 2) % 4 := by
            rw [Nat.sub_add_eq]
          by_cases hr_half : x % (8 * n) < 4 * n
          · have hr4n : (x - 4 * n) % (8 * n) = 8 * n + x % (8 * n) - 4 * n :=
              sub_mod_of_mod_lt h4nx (by omega) hr_half
            have hge4n : ¬ (x - 4 * n) % (8 * n) < 4 * n := by omega
            by_cases hmod4 : x % 4 < 2
            · have hsub2_4 : ¬ (x - 2) % 4 < 2 := by omega
              have hsub4n_4 : (x - 4 * n) % 4 < 2 := by rw [hsub4n_mod4]; exact hmod4
              have hsub4n2_4 : ¬ (x - (4 * n + 2)) % 4 < 2 := by
                rw [hsub4n2_mod4]; omega
              by_cases hr2 : x % (8 * n) < 2
              · have hsub2_mod : (x - 2) % (8 * n) = 8 * n + x % (8 * n) - 2 :=
                  sub_mod_of_mod_lt (by omega) (by omega) hr2
                have hsub4n2_mod : (x - (4 * n + 2)) % (8 * n) =
                    8 * n + x % (8 * n) - (4 * n + 2) :=
                  sub_mod_of_mod_lt hx4n2 (by omega) (by omega)
                have h2ge : ¬ (x - 2) % (8 * n) < 4 * n := by omega
                have h4n2lt : (x - (4 * n + 2)) % (8 * n) < 4 * n := by omega
                simp only [h2ge, hsub2_4, ↓reduceIte] at ih2
                simp only [hge4n, hsub4n_4, ↓reduceIte] at ih4n
                simp only [h4n2lt, hsub4n2_4, ↓reduceIte] at ih4n2
                rw [ih2, ih4n, ih4n2]
                simp only [hr_half, hmod4, ↓reduceIte]
                decide
              · have hsub2_mod : (x - 2) % (8 * n) = x % (8 * n) - 2 :=
                  sub_mod_of_le_mod (by omega)
                have hsub4n2_mod : (x - (4 * n + 2)) % (8 * n) =
                    8 * n + x % (8 * n) - (4 * n + 2) :=
                  sub_mod_of_mod_lt hx4n2 (by omega) (by omega)
                have h2lt : (x - 2) % (8 * n) < 4 * n := by omega
                have h4n2ge : ¬ (x - (4 * n + 2)) % (8 * n) < 4 * n := by omega
                simp only [h2lt, hsub2_4, ↓reduceIte] at ih2
                simp only [hge4n, hsub4n_4, ↓reduceIte] at ih4n
                simp only [h4n2ge, hsub4n2_4, ↓reduceIte] at ih4n2
                rw [ih2, ih4n, ih4n2]
                simp only [hr_half, hmod4, ↓reduceIte]
                decide
            · have hr2 : 2 ≤ x % (8 * n) := by omega
              have hsub2_mod : (x - 2) % (8 * n) = x % (8 * n) - 2 := sub_mod_of_le_mod hr2
              have hsub4n2_mod : (x - (4 * n + 2)) % (8 * n) =
                  8 * n + x % (8 * n) - (4 * n + 2) :=
                sub_mod_of_mod_lt hx4n2 (by omega) (by omega)
              have h2lt : (x - 2) % (8 * n) < 4 * n := by omega
              have h4n2ge : ¬ (x - (4 * n + 2)) % (8 * n) < 4 * n := by omega
              have hsub2_4 : (x - 2) % 4 < 2 := by omega
              have hsub4n_4 : ¬ (x - 4 * n) % 4 < 2 := by rw [hsub4n_mod4]; exact hmod4
              have hsub4n2_4 : (x - (4 * n + 2)) % 4 < 2 := by
                rw [hsub4n2_mod4]; omega
              simp only [h2lt, hsub2_4, ↓reduceIte] at ih2
              simp only [hge4n, hsub4n_4, ↓reduceIte] at ih4n
              simp only [h4n2ge, hsub4n2_4, ↓reduceIte] at ih4n2
              rw [ih2, ih4n, ih4n2]
              simp only [hr_half, hmod4, ↓reduceIte]
              decide
          · have hsub4n_mod : (x - 4 * n) % (8 * n) = x % (8 * n) - 4 * n :=
              sub_mod_of_le_mod (by omega)
            have hsub2_mod : (x - 2) % (8 * n) = x % (8 * n) - 2 :=
              sub_mod_of_le_mod (by omega)
            have h4nlt : (x - 4 * n) % (8 * n) < 4 * n := by omega
            by_cases hmod4 : x % 4 < 2
            · have hsub2_4 : ¬ (x - 2) % 4 < 2 := by omega
              have hsub4n_4 : (x - 4 * n) % 4 < 2 := by rw [hsub4n_mod4]; exact hmod4
              have hsub4n2_4 : ¬ (x - (4 * n + 2)) % 4 < 2 := by
                rw [hsub4n2_mod4]; omega
              by_cases hr4n2 : x % (8 * n) < 4 * n + 2
              · have hsub4n2_mod : (x - (4 * n + 2)) % (8 * n) =
                    8 * n + x % (8 * n) - (4 * n + 2) :=
                  sub_mod_of_mod_lt hx4n2 (by omega) hr4n2
                have h2lt : (x - 2) % (8 * n) < 4 * n := by omega
                have h4n2ge : ¬ (x - (4 * n + 2)) % (8 * n) < 4 * n := by omega
                simp only [h2lt, hsub2_4, ↓reduceIte] at ih2
                simp only [h4nlt, hsub4n_4, ↓reduceIte] at ih4n
                simp only [h4n2ge, hsub4n2_4, ↓reduceIte] at ih4n2
                rw [ih2, ih4n, ih4n2]
                simp only [hr_half, hmod4, ↓reduceIte]
                decide
              · have hsub4n2_mod : (x - (4 * n + 2)) % (8 * n) = x % (8 * n) - (4 * n + 2) :=
                  sub_mod_of_le_mod (by omega)
                have h2ge : ¬ (x - 2) % (8 * n) < 4 * n := by omega
                have h4n2lt : (x - (4 * n + 2)) % (8 * n) < 4 * n := by omega
                simp only [h2ge, hsub2_4, ↓reduceIte] at ih2
                simp only [h4nlt, hsub4n_4, ↓reduceIte] at ih4n
                simp only [h4n2lt, hsub4n2_4, ↓reduceIte] at ih4n2
                rw [ih2, ih4n, ih4n2]
                simp only [hr_half, hmod4, ↓reduceIte]
                decide
            · have hr4n2 : 4 * n + 2 ≤ x % (8 * n) := by omega
              have hsub4n2_mod : (x - (4 * n + 2)) % (8 * n) = x % (8 * n) - (4 * n + 2) :=
                sub_mod_of_le_mod hr4n2
              have h2ge : ¬ (x - 2) % (8 * n) < 4 * n := by omega
              have h4n2lt : (x - (4 * n + 2)) % (8 * n) < 4 * n := by omega
              have hsub2_4 : (x - 2) % 4 < 2 := by omega
              have hsub4n_4 : ¬ (x - 4 * n) % 4 < 2 := by rw [hsub4n_mod4]; exact hmod4
              have hsub4n2_4 : (x - (4 * n + 2)) % 4 < 2 := by
                rw [hsub4n2_mod4]; omega
              simp only [h2ge, hsub2_4, ↓reduceIte] at ih2
              simp only [h4nlt, hsub4n_4, ↓reduceIte] at ih4n
              simp only [h4n2lt, hsub4n2_4, ↓reduceIte] at ih4n2
              rw [ih2, ih4n, ih4n2]
              simp only [hr_half, hmod4, ↓reduceIte]
              decide

/-- Arithmetic variant of `grundyNoPass_eq_mod` using `(x % 4) / 2`. -/
theorem grundyNoPass_eq_mod_div {n : ℕ} (hn : 1 ≤ n) (x : ℕ) :
    grundyNoPass n x = (if x % (8 * n) < 4 * n then 0 else 2) + (x % 4) / 2 := by
  rw [grundyNoPass_eq_mod hn x]
  split_ifs <;> omega

/-- Every value of `grundyNoPass n x` is strictly below `4` when `1 ≤ n`. -/
theorem grundyNoPass_lt_four {n : ℕ} (hn : 1 ≤ n) (x : ℕ) : grundyNoPass n x < 4 := by
  rw [grundyNoPass_eq_mod hn x]
  split_ifs <;> omega

/-- Characterization of `grundyNoPass n x = 0` via modular residues. -/
theorem grundyNoPass_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) (x : ℕ) :
    grundyNoPass n x = 0 ↔ x % (8 * n) < 4 * n ∧ x % 4 < 2 := by
  rw [grundyNoPass_eq_mod hn x]
  by_cases h1 : x % (8 * n) < 4 * n <;> by_cases h2 : x % 4 < 2 <;> simp [h1, h2]

/-- P-position characterization of `subtractionNim n` via modular residues. -/
theorem isPPosition_subtractionNim_iff {n : ℕ} (hn : 1 ≤ n) (x : ℕ) :
    (subtractionNim n).IsPPosition (subtractionNim_wellFounded_flip n) x ↔
      x % (8 * n) < 4 * n ∧ x % 4 < 2 := by
  rw [← grundyNoPass_eq_zero_iff_isPPosition, grundyNoPass_eq_zero_iff hn]

/-- `grundyNoPass n x ≠ 0` if and only if `x` is an N-position of `subtractionNim n`. -/
theorem grundyNoPass_ne_zero_iff_isNPosition (n x : ℕ) :
    grundyNoPass n x ≠ 0 ↔
      (subtractionNim n).IsNPosition (subtractionNim_wellFounded_flip n) x := by
  rw [ne_eq, grundyNoPass_eq_zero_iff_isPPosition, Digraph.isNPosition_iff_not_isPPosition]

/-- N-position characterization of `subtractionNim n` via modular residues. -/
theorem isNPosition_subtractionNim_iff {n : ℕ} (hn : 1 ≤ n) (x : ℕ) :
    (subtractionNim n).IsNPosition (subtractionNim_wellFounded_flip n) x ↔
      4 * n ≤ x % (8 * n) ∨ 2 ≤ x % 4 := by
  rw [Digraph.isNPosition_iff_not_isPPosition, isPPosition_subtractionNim_iff hn]
  omega

/-- Congruence of `grundyNoPass n` modulo `8 * n`. -/
theorem grundyNoPass_eq_of_mod_eq {n : ℕ} (hn : 1 ≤ n) {x y : ℕ}
    (h : x % (8 * n) = y % (8 * n)) : grundyNoPass n x = grundyNoPass n y := by
  have hx4 : x % 4 = (x % (8 * n)) % 4 := by
    have hdiv : x = x % (8 * n) + 4 * (2 * n * (x / (8 * n))) := by
      have := Nat.div_add_mod x (8 * n)
      linarith
    conv_lhs => rw [hdiv]
    exact Nat.add_mul_mod_self_left (x % (8 * n)) 4 (2 * n * (x / (8 * n)))
  have hy4 : y % 4 = (y % (8 * n)) % 4 := by
    have hdiv : y = y % (8 * n) + 4 * (2 * n * (y / (8 * n))) := by
      have := Nat.div_add_mod y (8 * n)
      linarith
    conv_lhs => rw [hdiv]
    exact Nat.add_mul_mod_self_left (y % (8 * n)) 4 (2 * n * (y / (8 * n)))
  rw [grundyNoPass_eq_mod hn x, grundyNoPass_eq_mod hn y, h, hx4, hy4, h]

/-- Reducing the heap size modulo `8 * n` preserves `grundyNoPass n`. -/
theorem grundyNoPass_mod_eight_n {n : ℕ} (hn : 1 ≤ n) (x : ℕ) :
    grundyNoPass n (x % (8 * n)) = grundyNoPass n x :=
  grundyNoPass_eq_of_mod_eq hn (Nat.mod_mod x (8 * n))

/-- Pure `8 * n`-periodicity of `grundyNoPass n`. -/
theorem grundyNoPass_periodic {n : ℕ} (hn : 1 ≤ n) (x : ℕ) :
    grundyNoPass n (x + 8 * n) = grundyNoPass n x :=
  grundyNoPass_eq_of_mod_eq hn (Nat.add_mod_right x (8 * n))

/-- Right-shift periodicity of `grundyNoPass n` by any multiple `8 * n * k`. -/
theorem grundyNoPass_add_eight_n_mul {n : ℕ} (hn : 1 ≤ n) (x k : ℕ) :
    grundyNoPass n (x + 8 * n * k) = grundyNoPass n x :=
  grundyNoPass_eq_of_mod_eq hn (Nat.add_mul_mod_self_left x (8 * n) k)

/-- Left-shift periodicity of `grundyNoPass n` by any multiple `8 * n * k`. -/
theorem grundyNoPass_eight_n_mul_add {n : ℕ} (hn : 1 ≤ n) (k x : ℕ) :
    grundyNoPass n (8 * n * k + x) = grundyNoPass n x := by
  rw [Nat.add_comm]
  exact grundyNoPass_add_eight_n_mul hn x k

/-- Evaluation of `grundyNoPass n x` in the first half-period `x < 4 * n`. -/
theorem grundyNoPass_of_lt_four_n {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx : x < 4 * n) :
    grundyNoPass n x = if x % 4 < 2 then 0 else 1 := by
  rw [grundyNoPass_eq_mod hn x, Nat.mod_eq_of_lt (by omega)]
  simp only [hx, ↓reduceIte]

/-- Evaluation of `grundyNoPass n x` in the second half-period `4 * n ≤ x < 8 * n`. -/
theorem grundyNoPass_of_four_n_le_lt_eight_n {n : ℕ} (hn : 1 ≤ n) {x : ℕ}
    (h1 : 4 * n ≤ x) (h2 : x < 8 * n) :
    grundyNoPass n x = if x % 4 < 2 then 2 else 3 := by
  rw [grundyNoPass_eq_mod hn x, Nat.mod_eq_of_lt h2]
  have hnot : ¬ x < 4 * n := by omega
  simp only [hnot, ↓reduceIte]

/-- Unified evaluation at `4 * n * a + r` with `r < 4 * n`. -/
theorem grundyNoPass_four_n_mul_add {n : ℕ} (hn : 1 ≤ n) (a : ℕ) {r : ℕ} (hr : r < 4 * n) :
    grundyNoPass n (4 * n * a + r) =
      if a % 2 = 0 then (if r % 4 < 2 then 0 else 1)
      else (if r % 4 < 2 then 2 else 3) := by
  rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hmod : (k + k) % 2 = 0 := by omega
    have hmul : 4 * n * (k + k) + r = 8 * n * k + r := by ring
    rw [hmul, grundyNoPass_eight_n_mul_add hn k r, grundyNoPass_of_lt_four_n hn hr]
    simp only [hmod, ↓reduceIte]
  · have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    have hmul : 4 * n * (2 * k + 1) + r = 8 * n * k + (4 * n + r) := by ring
    have hmod4 : (4 * n + r) % 4 = r % 4 := by
      rw [Nat.add_comm]
      exact mod_four_add_four_n r n
    rw [hmul, grundyNoPass_eight_n_mul_add hn k (4 * n + r),
      grundyNoPass_of_four_n_le_lt_eight_n hn (by omega) (by omega), hmod4]
    simp only [hmod, ↓reduceIte]

/-- Evaluation at `4 * n + r` for `r < 4 * n`. -/
theorem grundyNoPass_four_n_add {n : ℕ} (hn : 1 ≤ n) {r : ℕ} (hr : r < 4 * n) :
    grundyNoPass n (4 * n + r) = if r % 4 < 2 then 2 else 3 := by
  have h := grundyNoPass_four_n_mul_add hn 1 hr
  simpa using h

/-- Evaluation at `8 * n + r` for `r < 4 * n`. -/
theorem grundyNoPass_eight_n_add {n : ℕ} (hn : 1 ≤ n) {r : ℕ} (hr : r < 4 * n) :
    grundyNoPass n (8 * n + r) = if r % 4 < 2 then 0 else 1 := by
  have h := grundyNoPass_four_n_mul_add hn 2 hr
  have heq : 8 * n + r = 4 * n * 2 + r := by omega
  simpa [heq] using h

/-- Evaluation at `12 * n + r` for `r < 4 * n`. -/
theorem grundyNoPass_twelve_n_add {n : ℕ} (hn : 1 ≤ n) {r : ℕ} (hr : r < 4 * n) :
    grundyNoPass n (12 * n + r) = if r % 4 < 2 then 2 else 3 := by
  have h := grundyNoPass_four_n_mul_add hn 3 hr
  have heq : 12 * n + r = 4 * n * 3 + r := by omega
  simpa [heq] using h

/-- Evaluation at `16 * n + r` for `r < 4 * n`. -/
theorem grundyNoPass_sixteen_n_add {n : ℕ} (hn : 1 ≤ n) {r : ℕ} (hr : r < 4 * n) :
    grundyNoPass n (16 * n + r) = if r % 4 < 2 then 0 else 1 := by
  have h := grundyNoPass_four_n_mul_add hn 4 hr
  have heq : 16 * n + r = 4 * n * 4 + r := by omega
  simpa [heq] using h

/-- Evaluation at `20 * n + r` for `r < 4 * n`. -/
theorem grundyNoPass_twenty_n_add {n : ℕ} (hn : 1 ≤ n) {r : ℕ} (hr : r < 4 * n) :
    grundyNoPass n (20 * n + r) = if r % 4 < 2 then 2 else 3 := by
  have h := grundyNoPass_four_n_mul_add hn 5 hr
  have heq : 20 * n + r = 4 * n * 5 + r := by omega
  simpa [heq] using h

/-! ### 2. Periodic four-block formulas and concrete evaluations -/

/-- Periodic first quarter-block (`t = 0, 1`): `grundyNoPass n (8 * n * k + 4 * m + t) = 0`. -/
theorem grundyNoPass_period_block0 {n : ℕ} (hn : 1 ≤ n) (k m t : ℕ)
    (hm : m ≤ n - 1) (ht : t < 2) :
    grundyNoPass n (8 * n * k + 4 * m + t) = 0 := by
  have hassoc : 8 * n * k + 4 * m + t = 8 * n * k + (4 * m + t) := by omega
  have hlt : 4 * m + t < 4 * n := by omega
  have hmod4 : (4 * m + t) % 4 < 2 := by omega
  rw [hassoc, grundyNoPass_eight_n_mul_add hn k (4 * m + t), grundyNoPass_of_lt_four_n hn hlt]
  simp only [hmod4, ↓reduceIte]

/-- Periodic second quarter-block (`t = 2, 3`): `grundyNoPass n (8 * n * k + 4 * m + t) = 1`. -/
theorem grundyNoPass_period_block1 {n : ℕ} (hn : 1 ≤ n) (k m t : ℕ)
    (hm : m ≤ n - 1) (ht2 : 2 ≤ t) (ht4 : t < 4) :
    grundyNoPass n (8 * n * k + 4 * m + t) = 1 := by
  have hassoc : 8 * n * k + 4 * m + t = 8 * n * k + (4 * m + t) := by omega
  have hlt : 4 * m + t < 4 * n := by omega
  have hmod4 : ¬ (4 * m + t) % 4 < 2 := by omega
  rw [hassoc, grundyNoPass_eight_n_mul_add hn k (4 * m + t), grundyNoPass_of_lt_four_n hn hlt]
  simp only [hmod4, ↓reduceIte]

/-- Periodic third quarter-block (`t = 0, 1`):
`grundyNoPass n (8 * n * k + 4 * n + 4 * m + t) = 2`. -/
theorem grundyNoPass_period_block2 {n : ℕ} (hn : 1 ≤ n) (k m t : ℕ)
    (hm : m ≤ n - 1) (ht : t < 2) :
    grundyNoPass n (8 * n * k + 4 * n + 4 * m + t) = 2 := by
  have hassoc : 8 * n * k + 4 * n + 4 * m + t = 8 * n * k + (4 * n + 4 * m + t) := by omega
  have hge : 4 * n ≤ 4 * n + 4 * m + t := by omega
  have hlt : 4 * n + 4 * m + t < 8 * n := by omega
  have hmod4 : (4 * n + 4 * m + t) % 4 < 2 := by
    have heq : 4 * n + 4 * m + t = (4 * m + t) + 4 * n := by omega
    rw [heq, mod_four_add_four_n]
    omega
  rw [hassoc, grundyNoPass_eight_n_mul_add hn k (4 * n + 4 * m + t),
    grundyNoPass_of_four_n_le_lt_eight_n hn hge hlt]
  simp only [hmod4, ↓reduceIte]

/-- Periodic fourth quarter-block (`t = 2, 3`):
`grundyNoPass n (8 * n * k + 4 * n + 4 * m + t) = 3`. -/
theorem grundyNoPass_period_block3 {n : ℕ} (hn : 1 ≤ n) (k m t : ℕ)
    (hm : m ≤ n - 1) (ht2 : 2 ≤ t) (ht4 : t < 4) :
    grundyNoPass n (8 * n * k + 4 * n + 4 * m + t) = 3 := by
  have hassoc : 8 * n * k + 4 * n + 4 * m + t = 8 * n * k + (4 * n + 4 * m + t) := by omega
  have hge : 4 * n ≤ 4 * n + 4 * m + t := by omega
  have hlt : 4 * n + 4 * m + t < 8 * n := by omega
  have hmod4 : ¬ (4 * n + 4 * m + t) % 4 < 2 := by
    have heq : 4 * n + 4 * m + t = (4 * m + t) + 4 * n := by omega
    rw [heq, mod_four_add_four_n]
    omega
  rw [hassoc, grundyNoPass_eight_n_mul_add hn k (4 * n + 4 * m + t),
    grundyNoPass_of_four_n_le_lt_eight_n hn hge hlt]
  simp only [hmod4, ↓reduceIte]

/-- Concrete value `grundyNoPass n 1 = 0` for `1 ≤ n`. -/
theorem grundyNoPass_one {n : ℕ} (hn : 1 ≤ n) : grundyNoPass n 1 = 0 :=
  grundyNoPass_lt_two hn (by omega)

/-- Concrete value `grundyNoPass n 2 = 1` for `1 ≤ n`. -/
theorem grundyNoPass_two {n : ℕ} (hn : 1 ≤ n) : grundyNoPass n 2 = 1 := by
  simpa using grundyNoPass_period_block1 hn 0 0 2 (by omega) (by omega) (by omega)

/-- Concrete value `grundyNoPass n 3 = 1` for `1 ≤ n`. -/
theorem grundyNoPass_three {n : ℕ} (hn : 1 ≤ n) : grundyNoPass n 3 = 1 := by
  simpa using grundyNoPass_period_block1 hn 0 0 3 (by omega) (by omega) (by omega)

/-- Initial first half-period evaluation (`t = 0, 1`): `grundyNoPass n (4 * m + t) = 0`. -/
theorem grundyNoPass_four_mul_add_lt_two {n : ℕ} (hn : 1 ≤ n) (m t : ℕ)
    (hm : m ≤ n - 1) (ht : t < 2) : grundyNoPass n (4 * m + t) = 0 := by
  simpa using grundyNoPass_period_block0 hn 0 m t hm ht

/-- Initial first half-period evaluation (`t = 2, 3`): `grundyNoPass n (4 * m + t) = 1`. -/
theorem grundyNoPass_four_mul_add_two_le {n : ℕ} (hn : 1 ≤ n) (m t : ℕ)
    (hm : m ≤ n - 1) (ht2 : 2 ≤ t) (ht4 : t < 4) : grundyNoPass n (4 * m + t) = 1 := by
  simpa using grundyNoPass_period_block1 hn 0 m t hm ht2 ht4

/-- Initial first half-period block formula for `m ≤ n - 1` and `t < 4`. -/
theorem grundyNoPass_four_mul_add {n : ℕ} (hn : 1 ≤ n) (m t : ℕ)
    (hm : m ≤ n - 1) (ht : t < 4) :
    grundyNoPass n (4 * m + t) = if t < 2 then 0 else 1 := by
  split_ifs with h
  · exact grundyNoPass_four_mul_add_lt_two hn m t hm h
  · exact grundyNoPass_four_mul_add_two_le hn m t hm (by omega) ht

/-- Concrete value `grundyNoPass n (4 * n) = 2` for `1 ≤ n`. -/
theorem grundyNoPass_four_n {n : ℕ} (hn : 1 ≤ n) : grundyNoPass n (4 * n) = 2 := by
  simpa using grundyNoPass_period_block2 hn 0 0 0 (by omega) (by omega)

/-- Concrete value `grundyNoPass n (4 * n + 1) = 2` for `1 ≤ n`. -/
theorem grundyNoPass_four_n_add_one {n : ℕ} (hn : 1 ≤ n) : grundyNoPass n (4 * n + 1) = 2 := by
  simpa using grundyNoPass_period_block2 hn 0 0 1 (by omega) (by omega)

/-- Concrete value `grundyNoPass n (4 * n + 2) = 3` for `1 ≤ n`. -/
theorem grundyNoPass_four_n_add_two {n : ℕ} (hn : 1 ≤ n) : grundyNoPass n (4 * n + 2) = 3 := by
  simpa using grundyNoPass_period_block3 hn 0 0 2 (by omega) (by omega) (by omega)

/-- Concrete value `grundyNoPass n (4 * n + 3) = 3` for `1 ≤ n`. -/
theorem grundyNoPass_four_n_add_three {n : ℕ} (hn : 1 ≤ n) : grundyNoPass n (4 * n + 3) = 3 := by
  simpa using grundyNoPass_period_block3 hn 0 0 3 (by omega) (by omega) (by omega)

/-- Initial second half-period evaluation (`t = 0, 1`):
`grundyNoPass n (4 * n + 4 * m + t) = 2`. -/
theorem grundyNoPass_four_n_add_four_mul_lt_two {n : ℕ} (hn : 1 ≤ n) (m t : ℕ)
    (hm : m ≤ n - 1) (ht : t < 2) : grundyNoPass n (4 * n + 4 * m + t) = 2 := by
  simpa using grundyNoPass_period_block2 hn 0 m t hm ht

/-- Initial second half-period evaluation (`t = 2, 3`):
`grundyNoPass n (4 * n + 4 * m + t) = 3`. -/
theorem grundyNoPass_four_n_add_four_mul_two_le {n : ℕ} (hn : 1 ≤ n) (m t : ℕ)
    (hm : m ≤ n - 1) (ht2 : 2 ≤ t) (ht4 : t < 4) : grundyNoPass n (4 * n + 4 * m + t) = 3 := by
  simpa using grundyNoPass_period_block3 hn 0 m t hm ht2 ht4

/-- Initial second half-period block formula for `m ≤ n - 1` and `t < 4`. -/
theorem grundyNoPass_four_n_add_four_mul_add {n : ℕ} (hn : 1 ≤ n) (m t : ℕ)
    (hm : m ≤ n - 1) (ht : t < 4) :
    grundyNoPass n (4 * n + 4 * m + t) = if t < 2 then 2 else 3 := by
  split_ifs with h
  · exact grundyNoPass_four_n_add_four_mul_lt_two hn m t hm h
  · exact grundyNoPass_four_n_add_four_mul_two_le hn m t hm (by omega) ht

/-! ### 3. Block consistency with the Grundy-sequence diagram -/

/-- The first `4 * n` values of `grundyNoPass n` equal `[0, 0, 1, 1]^n`. -/
theorem grundyNoPass_map_range_first_four_n {n : ℕ} (hn : 1 ≤ n) :
    (List.range (4 * n)).map (grundyNoPass n) = wordPow n [0, 0, 1, 1] := by
  refine map_range_wordPow_four rfl fun m hm t ht ↦ ?_
  rw [grundyNoPass_four_mul_add hn m t (by omega) ht]
  interval_cases t <;> rfl

/-- Positions `4 * n` through `8 * n - 1` of `grundyNoPass n` equal `[2, 2, 3, 3]^n`. -/
theorem grundyNoPass_map_range_second_four_n {n : ℕ} (hn : 1 ≤ n) :
    (List.range (4 * n)).map (fun i ↦ grundyNoPass n (4 * n + i)) = wordPow n [2, 2, 3, 3] := by
  refine map_range_wordPow_four rfl fun m hm t ht ↦ ?_
  rw [← Nat.add_assoc, grundyNoPass_four_n_add_four_mul_add hn m t (by omega) ht]
  interval_cases t <;> rfl

/-- The full fundamental period `0 .. 8 * n - 1` of `grundyNoPass n` equals
`[0, 0, 1, 1]^n ++ [2, 2, 3, 3]^n`. -/
theorem grundyNoPass_map_range_eight_n {n : ℕ} (hn : 1 ≤ n) :
    (List.range (8 * n)).map (grundyNoPass n) =
      wordPow n [0, 0, 1, 1] ++ wordPow n [2, 2, 3, 3] := by
  have h8n : 8 * n = 4 * n + 4 * n := by omega
  rw [h8n, map_range_add, grundyNoPass_map_range_first_four_n hn,
    grundyNoPass_map_range_second_four_n hn]

/-- Every `k`-th period block of length `8 * n` in `grundyNoPass n` repeats
`[0, 0, 1, 1]^n ++ [2, 2, 3, 3]^n`. -/
theorem grundyNoPass_map_range_period_block {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (List.range (8 * n)).map (fun i ↦ grundyNoPass n (8 * n * k + i)) =
      wordPow n [0, 0, 1, 1] ++ wordPow n [2, 2, 3, 3] := by
  have hfun : (fun i ↦ grundyNoPass n (8 * n * k + i)) = grundyNoPass n := by
    ext i
    exact grundyNoPass_eight_n_mul_add hn k i
  rw [hfun, grundyNoPass_map_range_eight_n hn]

/-! ### 4. Reverse-mex property for subtraction Nim without pass -/

/-- Pointwise reverse-mex equation for `grundyNoPass n`: for every `1 ≤ n` and `x : ℕ`,
`grundyNoPass n x = mex {grundyNoPass n (x + 2), grundyNoPass n (x + 4 * n),
grundyNoPass n (x + 4 * n + 2)}`. -/
theorem grundyNoPass_reverseMex {n : ℕ} (hn : 1 ≤ n) (x : ℕ) :
    grundyNoPass n x =
      ({grundyNoPass n (x + 2), grundyNoPass n (x + 4 * n),
        grundyNoPass n (x + 4 * n + 2)} : Finset ℕ).mex := by
  have h8n : 0 < 8 * n := by omega
  have hrmod : x % (8 * n) < 8 * n := Nat.mod_lt x h8n
  have hx4_div : (x % (8 * n)) % 4 = x % 4 := by
    have hdiv : x = x % (8 * n) + 4 * (2 * n * (x / (8 * n))) := by
      have := Nat.div_add_mod x (8 * n)
      linarith
    conv_rhs => rw [hdiv]
    exact (Nat.add_mul_mod_self_left (x % (8 * n)) 4 (2 * n * (x / (8 * n)))).symm
  have h4n_mod4 : (x + 4 * n) % 4 = x % 4 := mod_four_add_four_n x n
  have h4n2_mod4 : (x + 4 * n + 2) % 4 = (x + 2) % 4 := by
    have heq : x + 4 * n + 2 = (x + 2) + 4 * n := by omega
    rw [heq, mod_four_add_four_n]
  rw [grundyNoPass_eq_mod hn x, grundyNoPass_eq_mod hn (x + 2),
    grundyNoPass_eq_mod hn (x + 4 * n), grundyNoPass_eq_mod hn (x + 4 * n + 2)]
  by_cases hr_half : x % (8 * n) < 4 * n
  · have h4n_mod : (x + 4 * n) % (8 * n) = x % (8 * n) + 4 * n :=
      add_mod_of_add_lt (by omega)
    have h4n_ge : ¬ (x + 4 * n) % (8 * n) < 4 * n := by omega
    by_cases hmod4 : x % 4 < 2
    · have h2lt_bound : x % (8 * n) + 2 < 4 * n := by omega
      have h2_mod : (x + 2) % (8 * n) = x % (8 * n) + 2 := add_mod_of_add_lt (by omega)
      have h4n2_mod : (x + 4 * n + 2) % (8 * n) = x % (8 * n) + (4 * n + 2) := by
        rw [Nat.add_assoc]
        exact add_mod_of_add_lt (by omega)
      have h2lt : (x + 2) % (8 * n) < 4 * n := by omega
      have h4n2ge : ¬ (x + 4 * n + 2) % (8 * n) < 4 * n := by omega
      have h2_4 : ¬ (x + 2) % 4 < 2 := by omega
      have h4n_4 : (x + 4 * n) % 4 < 2 := by rw [h4n_mod4]; exact hmod4
      have h4n2_4 : ¬ (x + 4 * n + 2) % 4 < 2 := by rw [h4n2_mod4]; exact h2_4
      simp only [hr_half, hmod4, h2lt, h2_4, h4n_ge, h4n_4, h4n2ge, h4n2_4, ↓reduceIte]
      decide
    · have h2_4 : (x + 2) % 4 < 2 := by omega
      have h4n_4 : ¬ (x + 4 * n) % 4 < 2 := by rw [h4n_mod4]; exact hmod4
      have h4n2_4 : (x + 4 * n + 2) % 4 < 2 := by rw [h4n2_mod4]; exact h2_4
      have h2_mod : (x + 2) % (8 * n) = x % (8 * n) + 2 := add_mod_of_add_lt (by omega)
      by_cases h2b : x % (8 * n) + 2 < 4 * n
      · have h4n2_mod : (x + 4 * n + 2) % (8 * n) = x % (8 * n) + (4 * n + 2) := by
          rw [Nat.add_assoc]
          exact add_mod_of_add_lt (by omega)
        have h2lt : (x + 2) % (8 * n) < 4 * n := by omega
        have h4n2ge : ¬ (x + 4 * n + 2) % (8 * n) < 4 * n := by omega
        simp only [hr_half, hmod4, h2lt, h2_4, h4n_ge, h4n_4, h4n2ge, h4n2_4, ↓reduceIte]
        decide
      · have h4n2_mod : (x + 4 * n + 2) % (8 * n) = x % (8 * n) + (4 * n + 2) - 8 * n := by
          rw [Nat.add_assoc]
          exact add_mod_of_le_add (by omega) (by omega)
        have h2ge : ¬ (x + 2) % (8 * n) < 4 * n := by omega
        have h4n2lt : (x + 4 * n + 2) % (8 * n) < 4 * n := by omega
        simp only [hr_half, hmod4, h2ge, h2_4, h4n_ge, h4n_4, h4n2lt, h4n2_4, ↓reduceIte]
        decide
  · have h4n_mod : (x + 4 * n) % (8 * n) = x % (8 * n) + 4 * n - 8 * n :=
      add_mod_of_le_add (by omega) (by omega)
    have h4n_lt : (x + 4 * n) % (8 * n) < 4 * n := by omega
    by_cases hmod4 : x % 4 < 2
    · have h2_mod : (x + 2) % (8 * n) = x % (8 * n) + 2 := add_mod_of_add_lt (by omega)
      have h4n2_mod : (x + 4 * n + 2) % (8 * n) = x % (8 * n) + (4 * n + 2) - 8 * n := by
        rw [Nat.add_assoc]
        exact add_mod_of_le_add (by omega) (by omega)
      have h2ge : ¬ (x + 2) % (8 * n) < 4 * n := by omega
      have h4n2lt : (x + 4 * n + 2) % (8 * n) < 4 * n := by omega
      have h2_4 : ¬ (x + 2) % 4 < 2 := by omega
      have h4n_4 : (x + 4 * n) % 4 < 2 := by rw [h4n_mod4]; exact hmod4
      have h4n2_4 : ¬ (x + 4 * n + 2) % 4 < 2 := by rw [h4n2_mod4]; exact h2_4
      simp only [hr_half, hmod4, h2ge, h2_4, h4n_lt, h4n_4, h4n2lt, h4n2_4, ↓reduceIte]
      decide
    · have h2_4 : (x + 2) % 4 < 2 := by omega
      have h4n_4 : ¬ (x + 4 * n) % 4 < 2 := by rw [h4n_mod4]; exact hmod4
      have h4n2_4 : (x + 4 * n + 2) % 4 < 2 := by rw [h4n2_mod4]; exact h2_4
      have h4n2_mod : (x + 4 * n + 2) % (8 * n) = x % (8 * n) + (4 * n + 2) - 8 * n := by
        rw [Nat.add_assoc]
        exact add_mod_of_le_add (by omega) (by omega)
      by_cases h2b : x % (8 * n) + 2 < 8 * n
      · have h2_mod : (x + 2) % (8 * n) = x % (8 * n) + 2 := add_mod_of_add_lt h2b
        have h2ge : ¬ (x + 2) % (8 * n) < 4 * n := by omega
        have h4n2lt : (x + 4 * n + 2) % (8 * n) < 4 * n := by omega
        simp only [hr_half, hmod4, h2ge, h2_4, h4n_lt, h4n_4, h4n2lt, h4n2_4, ↓reduceIte]
        decide
      · have h2_mod : (x + 2) % (8 * n) = x % (8 * n) + 2 - 8 * n :=
          add_mod_of_le_add (by omega) (by omega)
        have h2lt : (x + 2) % (8 * n) < 4 * n := by omega
        have h4n2ge : ¬ (x + 4 * n + 2) % (8 * n) < 4 * n := by omega
        simp only [hr_half, hmod4, h2lt, h2_4, h4n_lt, h4n_4, h4n2ge, h4n2_4, ↓reduceIte]
        decide

/-- Global reverse-mex property for `subtractionNim n` when `1 ≤ n`. -/
theorem hasReverseMex_subtractionNim {n : ℕ} (hn : 1 ≤ n) : hasReverseMex n :=
  (hasReverseMex_iff hn).mpr (grundyNoPass_reverseMex hn)

end Papers.arxiv_2605_14321
