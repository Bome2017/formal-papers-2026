module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammet Karagöz, Nihal Özgür, "A
   Matrix-Based Polyalphabetic Algorithm for Information Encoding and Decoding Using Number
   Sequences", arXiv:2606.24936 (v1), https://arxiv.org/abs/2606.24936v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24936.Cipher
public import Papers.arxiv_2606_24936.SequenceIntersections

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Alphabet Pairwise Disjointness and Worked Example 2.1 of FLLJ-POLY

This module connects Corollary 2.1 (`sequences_pairwise_distinct`) to the injectivity of the
four-sequence character and separator tables before modular reduction, and formally verifies every
step of Worked Example 2.1 (`\label{ex:main}`, Tables 1--3) of Karagöz and Özgür
(`arXiv:2606.24936v1`) for the $6 \times 6$ plaintext `"A LEONARDO NUMBER IS AN ODD NUMBER."` with
collision-free modulus $P = 10159$ and secret parameters $(s, p) = (7, 47)$.

## Main declarations

- `Papers.arxiv_2606_24936.exampleFibTable`,
  `Papers.arxiv_2606_24936.exampleLeonardoTable`,
  `Papers.arxiv_2606_24936.exampleJacobsthalTable`: the 30-symbol Fibonacci ($F_{5+c}$),
  Leonardo ($\mathcal{L}_{5+c}$), and Jacobsthal ($J_{7+c}$) character tables (Tables 1--2b).
- `Papers.arxiv_2606_24936.exampleTables_pairwise_disjoint`: proof from Corollary 2.1 that all
  four sequence tables (including Lucas separators $L_{a_0 + t}$ for $a_0 \ge 5$, $t \ge 1$) are
  pairwise disjoint and injective before reduction modulo $P$.
- `Papers.arxiv_2606_24936.exampleModulus_collisionFree`: verification that $P = 10159$ is prime
  and collision-free for the example alphabet ($T_{\max} = 7$, $a_0 = 24$).
- `Papers.arxiv_2606_24936.exampleKeySchedule_eq`: verification that $(s, p, k) = (7, 47, 4)$
  produces $(a_0, a_1, a_2, a_3) = (24, 9, 28, 7)$.
- `Papers.arxiv_2606_24936.exampleSequenceMatrix_eq_symbolValue`,
  `Papers.arxiv_2606_24936.exampleMHat_eq`,
  `Papers.arxiv_2606_24936.exampleCiphertextBlocks_eq`,
  `Papers.arxiv_2606_24936.exampleRoundTrip`: exact verification of the symbol substitution,
  modular matrix $\widehat{M}$, ciphertext blocks $K_1, \ldots, K_4$, block determinants
  $(7735, 4898, 557, 10058) \bmod 10159$, hidden-entry recovery, and full round-trip decoding.

## Source correspondence

`Karagoz-Ozgur.tex`:
- `\label{tab:1}`, `\label{tab:2b}`: `exampleFibTable`,
  `exampleLeonardoTable`, `exampleJacobsthalTable`, `exampleTables_values_check`
- `\label{tab:3}`: `exampleTables_values_check`
- `\label{ex:main}`:
  `exampleKeySchedule_eq`, `exampleSequenceMatrix_eq_symbolValue`, `exampleMHat_eq`,
  `exampleCiphertextBlocks_eq`, `exampleModulus_collisionFree`, `exampleRoundTrip`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_24936

/-! ### 1. Character tables and injectivity from Corollary 2.1 -/

/-- The 30-character Fibonacci substitution table starting at $F_5$ (Table 1; padded with
$F_{35}, F_{36}$ on indices $30, 31$). -/
@[expose] def exampleFibTable (c : Fin 32) : ℕ := Nat.fib (5 + c.val)

/-- The 30-character Leonardo substitution table starting at $\mathcal{L}_5$ (Table 2; padded
with $\mathcal{L}_{35}, \mathcal{L}_{36}$ on indices $30, 31$). -/
@[expose] def exampleLeonardoTable (c : Fin 32) : ℕ := leonardo (5 + c.val)

/-- The 30-character Jacobsthal substitution table starting at $J_7$ (Table 2b; padded with
$J_{37}, J_{38}$ on indices $30, 31$). -/
@[expose] def exampleJacobsthalTable (c : Fin 32) : ℕ := jacobsthal (7 + c.val)

/-- By Corollary 2.1 and strict monotonicity of each sequence on its prescribed index range,
the Fibonacci, Leonardo, Jacobsthal, and shifted Lucas tables ($a_0 \ge 5$, $t \ge 1$) are
injective and pairwise disjoint in $\mathbb{N}$ before reduction modulo $P$. -/
theorem exampleTables_pairwise_disjoint {a₀ : ℕ} (ha₀ : 5 ≤ a₀) :
    Function.Injective exampleFibTable ∧
      Function.Injective exampleLeonardoTable ∧
      Function.Injective exampleJacobsthalTable ∧
      (∀ t₁ t₂ : ℕ, 1 ≤ t₁ → 1 ≤ t₂ → Nat.lucas (a₀ + t₁) = Nat.lucas (a₀ + t₂) → t₁ = t₂) ∧
      (∀ c₁ c₂ : Fin 32, exampleLeonardoTable c₁ ≠ exampleFibTable c₂) ∧
      (∀ c₁ c₂ : Fin 32, exampleLeonardoTable c₁ ≠ exampleJacobsthalTable c₂) ∧
      (∀ c₁ c₂ : Fin 32, exampleFibTable c₁ ≠ exampleJacobsthalTable c₂) ∧
      (∀ c : Fin 32, ∀ t : ℕ, 1 ≤ t → exampleLeonardoTable c ≠ Nat.lucas (a₀ + t)) ∧
      (∀ c : Fin 32, ∀ t : ℕ, 1 ≤ t → exampleFibTable c ≠ Nat.lucas (a₀ + t)) ∧
      (∀ c : Fin 32, ∀ t : ℕ, 1 ≤ t → exampleJacobsthalTable c ≠ Nat.lucas (a₀ + t)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c₁ c₂ h
    ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with h12 | h21
    · exact ((Nat.fib_lt_fib (by omega : 2 ≤ 5 + c₁.val)).mpr (by omega)).ne h
    · exact ((Nat.fib_lt_fib (by omega : 2 ≤ 5 + c₂.val)).mpr (by omega)).ne h.symm
  · intro c₁ c₂ h
    ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with h12 | h21
    · exact ((leonardo_lt_leonardo_iff (by omega) (by omega)).mpr (by omega)).ne h
    · exact ((leonardo_lt_leonardo_iff (by omega) (by omega)).mpr (by omega)).ne h.symm
  · intro c₁ c₂ h
    ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with h12 | h21
    · exact ((jacobsthal_lt_jacobsthal_iff (by omega) (by omega)).mpr (by omega)).ne h
    · exact ((jacobsthal_lt_jacobsthal_iff (by omega) (by omega)).mpr (by omega)).ne h.symm
  · intro t₁ t₂ ht₁ ht₂ h
    have heq := (PaperLib.Nat.lucas_eq_lucas_iff
      (by omega : 1 ≤ a₀ + t₁) (by omega : 1 ≤ a₀ + t₂)).mp h
    omega
  · intro c₁ c₂
    exact (sequences_pairwise_distinct (by omega : 5 ≤ 5 + c₁.val) (by omega : 6 ≤ 6)
      (by omega : 5 ≤ 5 + c₂.val) (by omega : 7 ≤ 7)).2.2.1
  · intro c₁ c₂
    exact (sequences_pairwise_distinct (by omega : 5 ≤ 5 + c₁.val) (by omega : 6 ≤ 6)
      (by omega : 5 ≤ 5) (by omega : 7 ≤ 7 + c₂.val)).2.2.2.1
  · intro c₁ c₂
    exact (sequences_pairwise_distinct (by omega : 5 ≤ 5) (by omega : 6 ≤ 6)
      (by omega : 5 ≤ 5 + c₁.val) (by omega : 7 ≤ 7 + c₂.val)).2.2.2.2.2
  · intro c t ht
    have h := sequences_pairwise_distinct (by omega : 5 ≤ 5 + c.val) (by omega : 6 ≤ a₀ + t)
      (by omega : 5 ≤ 5) (by omega : 7 ≤ 7)
    exact h.1
  · intro c t ht
    have h := sequences_pairwise_distinct (by omega : 5 ≤ 5) (by omega : 6 ≤ a₀ + t)
      (by omega : 5 ≤ 5 + c.val) (by omega : 7 ≤ 7)
    exact h.2.1.symm
  · intro c t ht
    have h := sequences_pairwise_distinct (by omega : 5 ≤ 5) (by omega : 6 ≤ a₀ + t)
      (by omega : 5 ≤ 5) (by omega : 7 ≤ 7 + c.val)
    exact h.2.2.2.2.1.symm

/-! ### 2. Fast recurrence evaluations for Tables 1--3 -/

private lemma fib_16_17_eq : Nat.fib 16 = 987 ∧ Nat.fib 17 = 1597 := by
  have h10 : Nat.fib 10 = 55 := by decide
  have h11 : Nat.fib 11 = 89 := by decide
  have h12 : Nat.fib 12 = 144 := by rw [Nat.fib_add_two (n := 10), h10, h11]
  have h13 : Nat.fib 13 = 233 := by rw [Nat.fib_add_two (n := 11), h11, h12]
  have h14 : Nat.fib 14 = 377 := by rw [Nat.fib_add_two (n := 12), h12, h13]
  have h15 : Nat.fib 15 = 610 := by rw [Nat.fib_add_two (n := 13), h13, h14]
  have h16 : Nat.fib 16 = 987 := by rw [Nat.fib_add_two (n := 14), h14, h15]
  have h17 : Nat.fib 17 = 1597 := by rw [Nat.fib_add_two (n := 15), h15, h16]
  exact ⟨h16, h17⟩

private lemma fib_24_to_34_eq :
    Nat.fib 24 = 46368 ∧ Nat.fib 25 = 75025 ∧ Nat.fib 26 = 121393 ∧
      Nat.fib 27 = 196418 ∧ Nat.fib 28 = 317811 ∧ Nat.fib 29 = 514229 ∧
      Nat.fib 30 = 832040 ∧ Nat.fib 31 = 1346269 ∧ Nat.fib 32 = 2178309 ∧
      Nat.fib 33 = 3524578 ∧ Nat.fib 34 = 5702887 := by
  have h16 := fib_16_17_eq.1
  have h17 := fib_16_17_eq.2
  have h18 : Nat.fib 18 = 2584 := by rw [Nat.fib_add_two (n := 16), h16, h17]
  have h19 : Nat.fib 19 = 4181 := by rw [Nat.fib_add_two (n := 17), h17, h18]
  have h20 : Nat.fib 20 = 6765 := by rw [Nat.fib_add_two (n := 18), h18, h19]
  have h21 : Nat.fib 21 = 10946 := by rw [Nat.fib_add_two (n := 19), h19, h20]
  have h22 : Nat.fib 22 = 17711 := by rw [Nat.fib_add_two (n := 20), h20, h21]
  have h23 : Nat.fib 23 = 28657 := by rw [Nat.fib_add_two (n := 21), h21, h22]
  have h24 : Nat.fib 24 = 46368 := by rw [Nat.fib_add_two (n := 22), h22, h23]
  have h25 : Nat.fib 25 = 75025 := by rw [Nat.fib_add_two (n := 23), h23, h24]
  have h26 : Nat.fib 26 = 121393 := by rw [Nat.fib_add_two (n := 24), h24, h25]
  have h27 : Nat.fib 27 = 196418 := by rw [Nat.fib_add_two (n := 25), h25, h26]
  have h28 : Nat.fib 28 = 317811 := by rw [Nat.fib_add_two (n := 26), h26, h27]
  have h29 : Nat.fib 29 = 514229 := by rw [Nat.fib_add_two (n := 27), h27, h28]
  have h30 : Nat.fib 30 = 832040 := by rw [Nat.fib_add_two (n := 28), h28, h29]
  have h31 : Nat.fib 31 = 1346269 := by rw [Nat.fib_add_two (n := 29), h29, h30]
  have h32 : Nat.fib 32 = 2178309 := by rw [Nat.fib_add_two (n := 30), h30, h31]
  have h33 : Nat.fib 33 = 3524578 := by rw [Nat.fib_add_two (n := 31), h31, h32]
  have h34 : Nat.fib 34 = 5702887 := by rw [Nat.fib_add_two (n := 32), h32, h33]
  exact ⟨h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34⟩

private lemma fib_33_34_eq : Nat.fib 33 = 3524578 ∧ Nat.fib 34 = 5702887 :=
  ⟨fib_24_to_34_eq.2.2.2.2.2.2.2.2.2.1, fib_24_to_34_eq.2.2.2.2.2.2.2.2.2.2⟩

private lemma fib_35_eq : Nat.fib 35 = 9227465 := by
  rw [Nat.fib_add_two (n := 33), fib_33_34_eq.1, fib_33_34_eq.2]

private lemma lucas_25_to_28_eq :
    Nat.lucas 25 = 167761 ∧ Nat.lucas 26 = 271443 ∧ Nat.lucas 27 = 439204 ∧
      Nat.lucas 28 = 710647 := by
  obtain ⟨h24, h25, h26, h27, h28, h29, _, _, _, _, _⟩ := fib_24_to_34_eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [PaperLib.Nat.lucas_succ_eq_fib_add_fib 24, h24, h26]
  · rw [PaperLib.Nat.lucas_succ_eq_fib_add_fib 25, h25, h27]
  · rw [PaperLib.Nat.lucas_succ_eq_fib_add_fib 26, h26, h28]
  · rw [PaperLib.Nat.lucas_succ_eq_fib_add_fib 27, h27, h29]

private lemma lucas_29_to_31_eq :
    Nat.lucas 29 = 1149851 ∧ Nat.lucas 30 = 1860498 ∧ Nat.lucas 31 = 3010349 := by
  obtain ⟨_, _, _, _, h28, h29, h30, h31, h32, _, _⟩ := fib_24_to_34_eq
  refine ⟨?_, ?_, ?_⟩
  · rw [PaperLib.Nat.lucas_succ_eq_fib_add_fib 28, h28, h30]
  · rw [PaperLib.Nat.lucas_succ_eq_fib_add_fib 29, h29, h31]
  · rw [PaperLib.Nat.lucas_succ_eq_fib_add_fib 30, h30, h32]

/-! ### 3. Worked Example 2.1 (`P = 10159`, `(s, p) = (7, 47)`, `6 × 6` message) -/

/-- The public collision-free modulus $P = 10159$ used in Example 2.1. -/
@[expose] def exampleModulus : ℕ := 10159

/-- Primality of $P = 10159$. -/
instance instFactPrimeExampleModulus : Fact exampleModulus.Prime :=
  ⟨by norm_num [exampleModulus]⟩

/-- Spot-check of Tables 1, 2, 2b, and 3 from Example 2.1 (`A`, `E`, `O`, `.`, `,`, and the seven
Lucas separators $L_{25}, \ldots, L_{31}$ modulo $10159$). -/
theorem exampleTables_values_check :
    exampleFibTable 0 = 5 ∧
      exampleFibTable 4 = 34 ∧
      exampleFibTable 14 = 4181 ∧
      exampleFibTable 28 = 3524578 ∧
      exampleFibTable 29 = 5702887 ∧
      exampleLeonardoTable 0 = 15 ∧
      exampleLeonardoTable 4 = 109 ∧
      exampleLeonardoTable 14 = 13529 ∧
      exampleLeonardoTable 28 = 11405773 ∧
      exampleLeonardoTable 29 = 18454929 ∧
      exampleJacobsthalTable 0 = 43 ∧
      exampleJacobsthalTable 4 = 683 ∧
      exampleJacobsthalTable 14 = 699051 ∧
      exampleJacobsthalTable 28 = 11453246123 ∧
      exampleJacobsthalTable 29 = 22906492245 ∧
      (Nat.lucas 25 % 10159 = 5217 ∧
        Nat.lucas 26 % 10159 = 7309 ∧
        Nat.lucas 27 % 10159 = 2367 ∧
        Nat.lucas 28 % 10159 = 9676 ∧
        Nat.lucas 29 % 10159 = 1884 ∧
        Nat.lucas 30 % 10159 = 1401 ∧
        Nat.lucas 31 % 10159 = 3285) := by
  have hF33 := fib_33_34_eq.1
  have hF34 := fib_33_34_eq.2
  have hF35 := fib_35_eq
  have hL28 : leonardo 33 = 11405773 := by
    rw [leonardo_eq_two_mul_fib_succ_sub_one, hF34]
  have hL29 : leonardo 34 = 18454929 := by
    rw [leonardo_eq_two_mul_fib_succ_sub_one, hF35]
  have hJ35 : jacobsthal 35 = 11453246123 := by
    have h : (3 : ℤ) * jacobsthal 35 = 34359738369 := by
      simp
    exact_mod_cast (show (jacobsthal 35 : ℤ) = 11453246123 by linarith)
  have hJ36 : jacobsthal 36 = 22906492245 := by
    have h : (3 : ℤ) * jacobsthal 36 = 68719476735 := by
      simp
    exact_mod_cast (show (jacobsthal 36 : ℤ) = 22906492245 by linarith)
  obtain ⟨hL25, hL26, hL27, hL28'⟩ := lucas_25_to_28_eq
  obtain ⟨hL29', hL30, hL31⟩ := lucas_29_to_31_eq
  simp only [exampleFibTable, exampleLeonardoTable, exampleJacobsthalTable]
  refine ⟨by decide, by decide, by decide, hF33, hF34,
    by decide, by decide, by decide, hL28, hL29,
    by decide, by decide, by decide, hJ35, hJ36, ?_⟩
  omega

/-- Verification of the key schedule $(a_0, a_1, a_2, a_3) = (24, 9, 28, 7)$ for
$(s, p, k) = (7, 47, 4)$ in Example 2.1. -/
theorem exampleKeySchedule_eq :
    leonardo 7 = 41 ∧
      keySchedule 7 47 4 0 = 24 ∧
      keySchedule 7 47 4 1 = 9 ∧
      keySchedule 7 47 4 2 = 28 ∧
      keySchedule 7 47 4 3 = 7 := by
  decide

/-- The $6 \times 6$ plaintext matrix $M$ for `"A LEONARDO NUMBER IS AN ODD NUMBER."`
(Example 2.1, Step 2; letters encoded by `0..29` in `Fin 32` and `*` by `none`). -/
@[expose] def examplePlaintextMatrix : Matrix (Fin 6) (Fin 6) (Option (Fin 32)) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => some 0   -- A
    | 0, 1 => none     -- *
    | 0, 2 => some 11  -- L
    | 0, 3 => some 4   -- E
    | 0, 4 => some 14  -- O
    | 0, 5 => some 13  -- N
    | 1, 0 => some 0   -- A
    | 1, 1 => some 17  -- R
    | 1, 2 => some 3   -- D
    | 1, 3 => some 14  -- O
    | 1, 4 => none     -- *
    | 1, 5 => some 13  -- N
    | 2, 0 => some 20  -- U
    | 2, 1 => some 12  -- M
    | 2, 2 => some 1   -- B
    | 2, 3 => some 4   -- E
    | 2, 4 => some 17  -- R
    | 2, 5 => none     -- *
    | 3, 0 => some 8   -- I
    | 3, 1 => some 18  -- S
    | 3, 2 => none     -- *
    | 3, 3 => some 0   -- A
    | 3, 4 => some 13  -- N
    | 3, 5 => none     -- *
    | 4, 0 => some 14  -- O
    | 4, 1 => some 3   -- D
    | 4, 2 => some 3   -- D
    | 4, 3 => none     -- *
    | 4, 4 => some 13  -- N
    | 4, 5 => some 20  -- U
    | 5, 0 => some 12  -- M
    | 5, 1 => some 1   -- B
    | 5, 2 => some 4   -- E
    | 5, 3 => some 17  -- R
    | 5, 4 => some 28  -- .
    | 5, 5 => none     -- *

/-- The unreduced $6 \times 6$ integer sequence matrix $M_{\mathrm{seq}}$ produced by Step 5 of
Example 2.1. -/
@[expose] def exampleSequenceMatrix : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 5       | 0, 1 => 167761  | 0, 2 => 3193
    | 0, 3 => 34      | 0, 4 => 699051  | 0, 5 => 8361
    | 1, 0 => 43      | 1, 1 => 57313   | 1, 2 => 21
    | 1, 3 => 699051  | 1, 4 => 271443  | 1, 5 => 2584
    | 2, 0 => 242785  | 2, 1 => 1597    | 2, 2 => 85
    | 2, 3 => 109     | 2, 4 => 17711   | 2, 5 => 439204
    | 3, 0 => 233     | 3, 1 => 11184811 | 3, 2 => 710647
    | 3, 3 => 15      | 3, 4 => 2584    | 3, 5 => 1149851
    | 4, 0 => 4181    | 4, 1 => 67      | 4, 2 => 67
    | 4, 3 => 1860498 | 4, 4 => 8361    | 4, 5 => 75025
    | 5, 0 => 5167    | 5, 1 => 8       | 5, 2 => 34
    | 5, 3 => 5592405 | 5, 4 => 3524578 | 5, 5 => 3010349

/-- Verification that every entry of `exampleSequenceMatrix` matches the polyalphabetic selector
and sequence tables applied to `examplePlaintextMatrix` (Step 5 of Example 2.1). -/
theorem exampleSequenceMatrix_eq_symbolValue :
    ∀ i j : Fin 6,
      let v : ℕ := match i, j with
        | 0, 0 => 1 | 0, 2 => 1 | 0, 3 => 1 | 0, 4 => 1 | 0, 5 => 1
        | 1, 0 => 2 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 2 | 1, 5 => 2
        | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 1 | 2, 3 => 2 | 2, 4 => 2
        | 3, 0 => 1 | 3, 1 => 1 | 3, 3 => 3 | 3, 4 => 3
        | 4, 0 => 3 | 4, 1 => 2 | 4, 2 => 3 | 4, 4 => 4 | 4, 5 => 2
        | 5, 0 => 2 | 5, 1 => 2 | 5, 2 => 3 | 5, 3 => 3 | 5, 4 => 1
        | _, _ => 0
      let t : ℕ := match i, j with
        | 0, 1 => 1 | 1, 4 => 2 | 2, 5 => 3 | 3, 2 => 4
        | 3, 5 => 5 | 4, 3 => 6 | 5, 5 => 7
        | _, _ => 0
      exampleSequenceMatrix i j =
        (symbolValue exampleFibTable exampleLeonardoTable exampleJacobsthalTable
          24 (examplePlaintextMatrix i j) v i.val j.val t : ℤ) := by
  have hF33 := fib_33_34_eq.1
  obtain ⟨hL25, hL26, hL27, hL28⟩ := lucas_25_to_28_eq
  obtain ⟨hL29, hL30, hL31⟩ := lucas_29_to_31_eq
  intro i j
  fin_cases i <;> fin_cases j <;>
    dsimp only [exampleSequenceMatrix, examplePlaintextMatrix, Matrix.of_apply] <;>
    simp only [symbolValue_some, symbolValue_none, selector_def] <;>
    (try dsimp only [exampleFibTable, exampleLeonardoTable, exampleJacobsthalTable]) <;>
    norm_num [hF33, hL25, hL26, hL27, hL28, hL29, hL30, hL31,
      Nat.fib, leonardo_def, jacobsthal_def]

/-- Verification of all $36$ entries of $\widehat{M} \equiv M_{\mathrm{seq}} \pmod{10159}$ in
Example 2.1 (Step 5, lines 1001--1008). -/
theorem exampleMHat_eq :
    exampleSequenceMatrix.map (Int.cast : ℤ → ZMod exampleModulus) =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 5    | 0, 1 => 5217 | 0, 2 => 3193
        | 0, 3 => 34   | 0, 4 => 8239 | 0, 5 => 8361
        | 1, 0 => 43   | 1, 1 => 6518 | 1, 2 => 21
        | 1, 3 => 8239 | 1, 4 => 7309 | 1, 5 => 2584
        | 2, 0 => 9128 | 2, 1 => 1597 | 2, 2 => 85
        | 2, 3 => 109  | 2, 4 => 7552 | 2, 5 => 2367
        | 3, 0 => 233  | 3, 1 => 9911 | 3, 2 => 9676
        | 3, 3 => 15   | 3, 4 => 2584 | 3, 5 => 1884
        | 4, 0 => 4181 | 4, 1 => 67   | 4, 2 => 67
        | 4, 3 => 1401 | 4, 4 => 8361 | 4, 5 => 3912
        | 5, 0 => 5167 | 5, 1 => 8    | 5, 2 => 34
        | 5, 3 => 4955 | 5, 4 => 9564 | 5, 5 => 3285 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Verification of the four encrypted $3 \times 3$ ciphertext blocks $K_1, K_2, K_3, K_4$,
their determinants $(7735, 4898, 557, 10058) \bmod 10159$, and the hidden-entry selection
at position $(1, 0)$ (1-indexed $(2, 1)$) with recovered entries $(1512, 7513, 2045, 2836)$
(Example 2.1, Steps 7--10 and Decoding Step 2). -/
theorem exampleCiphertextBlocks_eq :
    let Mhat : Matrix (Fin (3 * 2)) (Fin (3 * 2)) (ZMod exampleModulus) :=
      exampleSequenceMatrix.map (Int.cast : ℤ → ZMod exampleModulus)
    let K1 := encryptBlock exampleModulus (blockOf Mhat 0) 24
    let K2 := encryptBlock exampleModulus (blockOf Mhat 1) 9
    let K3 := encryptBlock exampleModulus (blockOf Mhat 2) 28
    let K4 := encryptBlock exampleModulus (blockOf Mhat 3) 7
    (K1 = !![4236, 4477, 8164; 1512, 7415, 593; 8721, 7392, 4042] ∧
        K2 = !![2632, 900, 8139; 7513, 9052, 115; 9023, 8441, 233] ∧
        K3 = !![8733, 9140, 8788; 2045, 4576, 3581; 8905, 6255, 7684] ∧
        K4 = !![8866, 2920, 240; 2836, 9887, 3821; 8521, 3365, 2891]) ∧
      (K1.det = 7735 ∧ K2.det = 4898 ∧ K3.det = 557 ∧ K4.det = 10058) ∧
      (selectHiddenPos K1 = some (1, 0) ∧
        selectHiddenPos K2 = some (1, 0) ∧
        selectHiddenPos K3 = some (1, 0) ∧
        selectHiddenPos K4 = some (1, 0)) ∧
      (K1 1 0 = 1512 ∧ K2 1 0 = 7513 ∧ K3 1 0 = 2045 ∧ K4 1 0 = 2836) := by
  intro Mhat K1 K2 K3 K4
  have hMhat : Mhat =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 5    | 0, 1 => 5217 | 0, 2 => 3193
        | 0, 3 => 34   | 0, 4 => 8239 | 0, 5 => 8361
        | 1, 0 => 43   | 1, 1 => 6518 | 1, 2 => 21
        | 1, 3 => 8239 | 1, 4 => 7309 | 1, 5 => 2584
        | 2, 0 => 9128 | 2, 1 => 1597 | 2, 2 => 85
        | 2, 3 => 109  | 2, 4 => 7552 | 2, 5 => 2367
        | 3, 0 => 233  | 3, 1 => 9911 | 3, 2 => 9676
        | 3, 3 => 15   | 3, 4 => 2584 | 3, 5 => 1884
        | 4, 0 => 4181 | 4, 1 => 67   | 4, 2 => 67
        | 4, 3 => 1401 | 4, 4 => 8361 | 4, 5 => 3912
        | 5, 0 => 5167 | 5, 1 => 8    | 5, 2 => 34
        | 5, 3 => 4955 | 5, 4 => 9564 | 5, 5 => 3285 :=
    exampleMHat_eq
  have hQ9 : leonardoQMod exampleModulus ^ 9 =
      !![143, 88, 54; 10105, 10126, 10139; 10071, 10105, 10126] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hQ7 : leonardoQMod exampleModulus ^ 7 =
      !![54, 33, 20; 10139, 10147, 10152; 10126, 10139, 10147] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hQ24 : leonardoQMod exampleModulus ^ 24 =
      !![3396, 9643, 3911; 6248, 4428, 1821; 516, 6248, 4428] := by
    rw [show (24 : ℕ) = 9 + 9 + 6 by omega, pow_add, pow_add, hQ9]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hQ28 : leonardoQMod exampleModulus ^ 28 =
      !![5280, 9160, 6278; 3881, 7278, 6763; 999, 3881, 7278] := by
    rw [show (28 : ℕ) = 9 + 9 + 9 + 1 by omega, pow_add, pow_add, pow_add, pow_one, hQ9]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hK1 : K1 = !![4236, 4477, 8164; 1512, 7415, 593; 8721, 7392, 4042] := by
    change blockOf Mhat 0 * (leonardoQMod exampleModulus ^ 24) = _
    rw [hMhat, hQ24]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hK2 : K2 = !![2632, 900, 8139; 7513, 9052, 115; 9023, 8441, 233] := by
    change blockOf Mhat 1 * (leonardoQMod exampleModulus ^ 9) = _
    rw [hMhat, hQ9]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hK3 : K3 = !![8733, 9140, 8788; 2045, 4576, 3581; 8905, 6255, 7684] := by
    change blockOf Mhat 2 * (leonardoQMod exampleModulus ^ 28) = _
    rw [hMhat, hQ28]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hK4 : K4 = !![8866, 2920, 240; 2836, 9887, 3821; 8521, 3365, 2891] := by
    change blockOf Mhat 3 * (leonardoQMod exampleModulus ^ 7) = _
    rw [hMhat, hQ7]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  refine ⟨⟨hK1, hK2, hK3, hK4⟩, ?_, ?_, ?_⟩
  · rw [hK1, hK2, hK3, hK4]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  · rw [hK1, hK2, hK3, hK4]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  · rw [hK1, hK2, hK3, hK4]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- The finite set of distinct integer sequence values occurring in `exampleSequenceMatrix`. -/
@[expose] def exampleUsedAlphabet : Finset ℤ :=
  Finset.univ.image fun ij : Fin 6 × Fin 6 ↦ exampleSequenceMatrix ij.1 ij.2

private def exampleAlphabetValues : List ℤ :=
  [5, 167761, 3193, 34, 699051, 8361, 43, 57313, 21, 271443, 2584,
    242785, 1597, 85, 109, 17711, 439204, 233, 11184811, 710647, 15,
    1149851, 4181, 67, 1860498, 75025, 5167, 8, 5592405, 3524578, 3010349]

private lemma exampleUsedAlphabet_mem_list {x : ℤ} (hx : x ∈ exampleUsedAlphabet) :
    x ∈ exampleAlphabetValues := by
  rcases Finset.mem_image.mp hx with ⟨⟨i, j⟩, _, rfl⟩
  fin_cases i <;> fin_cases j <;>
    (dsimp only [exampleSequenceMatrix, Matrix.of_apply, exampleAlphabetValues];
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private lemma exampleAlphabetValues_pairwise :
    ∀ x ∈ exampleAlphabetValues, ∀ y ∈ exampleAlphabetValues,
      x ≠ y → ¬ ((10159 : ℤ) ∣ x - y) := by
  decide

/-- Verification that $P = 10159$ is collision-free for `exampleUsedAlphabet`. -/
theorem exampleModulus_collisionFree :
    IsCollisionFreePrime exampleModulus exampleUsedAlphabet :=
  ⟨instFactPrimeExampleModulus.out, fun _ hx _ hy hxy ↦
    exampleAlphabetValues_pairwise _ (exampleUsedAlphabet_mem_list hx)
      _ (exampleUsedAlphabet_mem_list hy) hxy⟩

/-- End-to-end round-trip verification of Example 2.1: encoding `exampleSequenceMatrix` with
$(s, p) = (7, 47)$ modulo $P = 10159$ and decoding recovers `exampleSequenceMatrix` identically. -/
theorem exampleRoundTrip :
    @flljPolyDecode exampleModulus 2 exampleUsedAlphabet
      exampleModulus_collisionFree 7 47
      (@flljPolyEncode exampleModulus 2 7 47 exampleSequenceMatrix) =
      exampleSequenceMatrix :=
  @flljPolyDecode_encode exampleModulus 2 instFactPrimeExampleModulus exampleUsedAlphabet
    exampleModulus_collisionFree 7 47 exampleSequenceMatrix
    fun i j ↦ Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩

end Papers.arxiv_2606_24936
