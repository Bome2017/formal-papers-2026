module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ömer Eğecioğlu, Collier Gaiser, Mei Yin,
   "Pattern avoidance in permutations and their rotations", arXiv:2607.20750 (v1),
   https://arxiv.org/abs/2607.20750v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20750.Defs
public import Papers.arxiv_2607_20750.ClassicalAvoidance
public import Papers.arxiv_2607_20750.TwoChainMatch
public import Papers.arxiv_2607_20750.TwoChainDistinct
public import Papers.arxiv_2607_20750.TwoChainCubic

/-!
# Complete Synthesis and Classification of Length-3 Rotational 2-Chains

Synthesis of the 10 dihedral symmetry orbits and exhaustive 30-pair classification of
`posRot2ChainFinset n q₁ q₂` (`S_n^{(2)}(q₁ : q₂)`) across all ordered pairs `(q₁, q₂)` of
distinct patterns of size `3`, together with the non-matching trichotomy from Sections 1 and 5 of
Ömer Eğecioğlu, Collier Gaiser, and Mei Yin, *Pattern avoidance in permutations and their
rotations* (`arXiv:2607.20750v1`), formalized under standard Lean axioms inside
`namespace Papers.arxiv_2607_20750`:

1. **All 10 dihedral symmetry orbit equalities**: `card_posRot2ChainFinset_ten_orbits` packages
   every displayed equality in the ten-bullet orbit list at the start of Section 5 (`2 ≤ n`).
2. **Exhaustive 30-pair classification (`posRot2Chain_classification_of_size_three`)**: for any
   `2 ≤ n` and any `q₁, q₂` of size `3` with `q₁ ≠ q₂`, `(posRot2ChainFinset n q₁ q₂).card` falls
   into one of the six exact regimes:
   - monotone pairs `(123 : 321)` and `(321 : 123)` (`= 0` for `6 ≤ n`);
   - matching exponential Simion–Schmidt pairs
     (`|S_n^{(2)}(q₁ : q₂)| = |S_n(q₁, q₂)| = 2 ^ (n - 1)`);
   - matching quadratic Simion–Schmidt pairs
     (`|S_n^{(2)}(q₁ : q₂)| = |S_n(q₁, q₂)| = Nat.choose n 2 + 1`);
   - non-matching linear pairs (`2 * n - 2`);
   - non-matching self-shifted exponential pairs (`(n + 2) * 2 ^ (n - 3)` for `3 ≤ n`, with cleared
     denominator `2 * |S_n^{(2)}(q₁ : q₂)| = (n + 2) * 2 ^ (n - 2)` and exact `ℚ` formula
     `(n + 2) * 2 ^ ((n : ℤ) - 3)` for all `2 ≤ n`, OEIS A045623);
   - non-matching cubic pairs (`n + 2 * Nat.choose n 3`, OEIS A116731).
3. **Non-matching trichotomy (`posRot2Chain_nonmatching_trichotomy`)**: whenever `q₁ ≠ q₂` have
   size `3`, are not both monotone, and `∃ n ≥ 2, |S_n^{(2)}(q₁ : q₂)| ≠ |S_n(q₁, q₂)|`, the
   sequence `|S_n^{(2)}(q₁ : q₂)|` is given by one of the three formulas `2 * n - 2`,
   `(n + 2) * 2 ^ (n - 3)` (cleared-denominator / `ℚ` form for `n ≥ 2`, `ℕ` form for `n ≥ 3`), or
   `n + 2 * Nat.choose n 3`.

## Main declarations

- `Papers.arxiv_2607_20750.card_posRot2ChainFinset_ten_orbits`: the 10-bullet symmetry table of
  Section 5 (`2 ≤ n`).
- `Papers.arxiv_2607_20750.posRot2Chain_classification_of_size_three`: exhaustive 30-pair
  classification across all distinct `q₁, q₂` of size `3` (`2 ≤ n`).
- `Papers.arxiv_2607_20750.posRot2Chain_nonmatching_trichotomy` and
  `Papers.arxiv_2607_20750.posRot2Chain_nonmatching_trichotomy_rat`: exact trichotomy for
  distinct non-monotone-pair 2-chains whose count differs from `|S_n(q₁, q₂)|`.
- `Papers.arxiv_2607_20750.benchmark_posRot2Chain_six_regimes`: concrete `Fin 6` non-vacuity and
  pairwise separation check across all six regimes (`0, 32, 16, 10, 64, 46`).

## Source correspondence

- Section 1 (`arXiv:2607.20750v1`, lines 156–166): `posRot2Chain_nonmatching_trichotomy`,
  `posRot2Chain_nonmatching_trichotomy_rat`.
- Section 5 (`arXiv:2607.20750v1`, lines 503–520 and 536–696):
  `card_posRot2ChainFinset_ten_orbits`, `posRot2Chain_classification_of_size_three`,
  `benchmark_posRot2Chain_six_regimes`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_20750

/-! ### 1. Ten dihedral symmetry orbits of Section 5 -/

section TenOrbits

/-- The complete ten-bullet dihedral symmetry table of Section 5 (`2 ≤ n`), recording equality of
`|S_n^{(2)}(q₁ : q₂)|` within each complement/reverse orbit (plus the tenth bullet's equality
`|S_n^{(2)}(213 : 312)| = |S_n^{(2)}(231 : 321)|`, and also its complement partner `(231 : 132)`).
-/
theorem card_posRot2ChainFinset_ten_orbits {n : ℕ} (hn : 2 ≤ n) :
    -- Bullet 1: 123:132, 321:312, 231:321, 213:123
    ((posRot2ChainFinset n PatternPerm.perm123 PatternPerm.perm132).card =
        (posRot2ChainFinset n PatternPerm.perm321 PatternPerm.perm312).card ∧
      (posRot2ChainFinset n PatternPerm.perm321 PatternPerm.perm312).card =
        (posRot2ChainFinset n PatternPerm.perm231 PatternPerm.perm321).card ∧
      (posRot2ChainFinset n PatternPerm.perm231 PatternPerm.perm321).card =
        (posRot2ChainFinset n PatternPerm.perm213 PatternPerm.perm123).card) ∧
    -- Bullet 2: 123:213, 321:231, 312:321, 132:123
    ((posRot2ChainFinset n PatternPerm.perm123 PatternPerm.perm213).card =
        (posRot2ChainFinset n PatternPerm.perm321 PatternPerm.perm231).card ∧
      (posRot2ChainFinset n PatternPerm.perm321 PatternPerm.perm231).card =
        (posRot2ChainFinset n PatternPerm.perm312 PatternPerm.perm321).card ∧
      (posRot2ChainFinset n PatternPerm.perm312 PatternPerm.perm321).card =
        (posRot2ChainFinset n PatternPerm.perm132 PatternPerm.perm123).card) ∧
    -- Bullet 3: 123:231, 321:213, 132:321, 312:123
    ((posRot2ChainFinset n PatternPerm.perm123 PatternPerm.perm231).card =
        (posRot2ChainFinset n PatternPerm.perm321 PatternPerm.perm213).card ∧
      (posRot2ChainFinset n PatternPerm.perm321 PatternPerm.perm213).card =
        (posRot2ChainFinset n PatternPerm.perm132 PatternPerm.perm321).card ∧
      (posRot2ChainFinset n PatternPerm.perm132 PatternPerm.perm321).card =
        (posRot2ChainFinset n PatternPerm.perm312 PatternPerm.perm123).card) ∧
    -- Bullet 4: 123:312, 321:132, 213:321, 231:123
    ((posRot2ChainFinset n PatternPerm.perm123 PatternPerm.perm312).card =
        (posRot2ChainFinset n PatternPerm.perm321 PatternPerm.perm132).card ∧
      (posRot2ChainFinset n PatternPerm.perm321 PatternPerm.perm132).card =
        (posRot2ChainFinset n PatternPerm.perm213 PatternPerm.perm321).card ∧
      (posRot2ChainFinset n PatternPerm.perm213 PatternPerm.perm321).card =
        (posRot2ChainFinset n PatternPerm.perm231 PatternPerm.perm123).card) ∧
    -- Bullet 5: 123:321, 321:123
    ((posRot2ChainFinset n PatternPerm.perm123 PatternPerm.perm321).card =
        (posRot2ChainFinset n PatternPerm.perm321 PatternPerm.perm123).card) ∧
    -- Bullet 6: 132:213, 312:231
    ((posRot2ChainFinset n PatternPerm.perm132 PatternPerm.perm213).card =
        (posRot2ChainFinset n PatternPerm.perm312 PatternPerm.perm231).card) ∧
    -- Bullet 7: 132:231, 312:213
    ((posRot2ChainFinset n PatternPerm.perm132 PatternPerm.perm231).card =
        (posRot2ChainFinset n PatternPerm.perm312 PatternPerm.perm213).card) ∧
    -- Bullet 8: 132:312, 312:132, 213:231, 231:213
    ((posRot2ChainFinset n PatternPerm.perm132 PatternPerm.perm312).card =
        (posRot2ChainFinset n PatternPerm.perm312 PatternPerm.perm132).card ∧
      (posRot2ChainFinset n PatternPerm.perm312 PatternPerm.perm132).card =
        (posRot2ChainFinset n PatternPerm.perm213 PatternPerm.perm231).card ∧
      (posRot2ChainFinset n PatternPerm.perm213 PatternPerm.perm231).card =
        (posRot2ChainFinset n PatternPerm.perm231 PatternPerm.perm213).card) ∧
    -- Bullet 9: 213:132, 231:312
    ((posRot2ChainFinset n PatternPerm.perm213 PatternPerm.perm132).card =
        (posRot2ChainFinset n PatternPerm.perm231 PatternPerm.perm312).card) ∧
    -- Bullet 10: 213:312, 231:321 (and complement partner 231:132)
    ((posRot2ChainFinset n PatternPerm.perm213 PatternPerm.perm312).card =
        (posRot2ChainFinset n PatternPerm.perm231 PatternPerm.perm321).card ∧
      (posRot2ChainFinset n PatternPerm.perm213 PatternPerm.perm312).card =
        (posRot2ChainFinset n PatternPerm.perm231 PatternPerm.perm132).card) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_,
    ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · rw [card_posRot2ChainFinset_perm123_perm132 hn, card_posRot2ChainFinset_perm321_perm312 hn]
  · rw [card_posRot2ChainFinset_perm321_perm312 hn, card_posRot2ChainFinset_perm231_perm321 hn]
  · rw [card_posRot2ChainFinset_perm231_perm321 hn, card_posRot2ChainFinset_perm213_perm123 hn]
  · rw [card_posRot2ChainFinset_perm123_perm213 hn, card_posRot2ChainFinset_perm321_perm231 hn]
  · rw [card_posRot2ChainFinset_perm321_perm231 hn, card_posRot2ChainFinset_perm312_perm321 hn]
  · rw [card_posRot2ChainFinset_perm312_perm321 hn, card_posRot2ChainFinset_perm132_perm123 hn]
  · rw [card_posRot2ChainFinset_perm123_perm231 hn, card_posRot2ChainFinset_perm321_perm213 hn]
  · rw [card_posRot2ChainFinset_perm321_perm213 hn, card_posRot2ChainFinset_perm132_perm321 hn]
  · rw [card_posRot2ChainFinset_perm132_perm321 hn, card_posRot2ChainFinset_perm312_perm123 hn]
  · rw [card_posRot2ChainFinset_perm123_perm312 hn, card_posRot2ChainFinset_perm321_perm132 hn]
  · rw [card_posRot2ChainFinset_perm321_perm132 hn, card_posRot2ChainFinset_perm213_perm321 hn]
  · rw [card_posRot2ChainFinset_perm213_perm321 hn, card_posRot2ChainFinset_perm231_perm123 hn]
  · exact card_posRot2ChainFinset_perm123_perm321_eq_perm321_perm123 n
  · rw [card_posRot2ChainFinset_perm132_perm213 hn, card_posRot2ChainFinset_perm312_perm231 hn]
  · rw [card_posRot2ChainFinset_perm132_perm231 hn, card_posRot2ChainFinset_perm312_perm213 hn]
  · rw [card_posRot2ChainFinset_perm132_perm312 hn, card_posRot2ChainFinset_perm312_perm132 hn]
  · rw [card_posRot2ChainFinset_perm312_perm132 hn, card_posRot2ChainFinset_perm213_perm231 hn]
  · rw [card_posRot2ChainFinset_perm213_perm231 hn, card_posRot2ChainFinset_perm231_perm213 hn]
  · rw [← PatternPerm.complement_perm213, ← PatternPerm.complement_perm132]
    exact (card_posRot2ChainFinset_complement n PatternPerm.perm213 PatternPerm.perm132).symm
  · exact card_posRot2ChainFinset_perm213_perm312_eq_perm231_perm321 hn
  · rw [card_posRot2ChainFinset_perm213_perm312 hn, card_posRot2ChainFinset_perm231_perm132 hn]

end TenOrbits

/-! ### 2. Exhaustive 30-pair classification and non-matching trichotomy -/

section ClassificationAndTrichotomy

private lemma card_avoidsPair_eq_two_pow_of_exp {n : ℕ} (hn : 1 ≤ n) {q₁ q₂ : PatternPerm}
    (h : (q₁ = PatternPerm.perm123 ∧ q₂ = PatternPerm.perm132) ∨
         (q₁ = PatternPerm.perm321 ∧ q₂ = PatternPerm.perm312) ∨
         (q₁ = PatternPerm.perm231 ∧ q₂ = PatternPerm.perm321) ∨
         (q₁ = PatternPerm.perm213 ∧ q₂ = PatternPerm.perm123) ∨
         (q₁ = PatternPerm.perm132 ∧ q₂ = PatternPerm.perm312) ∨
         (q₁ = PatternPerm.perm312 ∧ q₂ = PatternPerm.perm132) ∨
         (q₁ = PatternPerm.perm213 ∧ q₂ = PatternPerm.perm231) ∨
         (q₁ = PatternPerm.perm231 ∧ q₂ = PatternPerm.perm213) ∨
         (q₁ = PatternPerm.perm132 ∧ q₂ = PatternPerm.perm231) ∨
         (q₁ = PatternPerm.perm312 ∧ q₂ = PatternPerm.perm213) ∨
         (q₁ = PatternPerm.perm213 ∧ q₂ = PatternPerm.perm312) ∨
         (q₁ = PatternPerm.perm231 ∧ q₂ = PatternPerm.perm132)) :
    (avoidsPairFinset n q₁ q₂).card = 2 ^ (n - 1) := by
  have ht := theorem_pairs3 hn
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ht.1
  · exact ht.2.1
  · rw [card_avoidsPairFinset_comm]; exact ht.2.2.2.1
  · rw [card_avoidsPairFinset_comm]; exact ht.2.2.1
  · exact ht.2.2.2.2.2.2.2.2.1
  · rw [card_avoidsPairFinset_comm]; exact ht.2.2.2.2.2.2.2.2.1
  · exact ht.2.2.2.2.2.2.2.2.2.1
  · rw [card_avoidsPairFinset_comm]; exact ht.2.2.2.2.2.2.2.2.2.1
  · exact ht.2.2.2.2.2.2.1
  · exact ht.2.2.2.2.2.2.2.1
  · rw [card_avoidsPairFinset_comm]; exact ht.2.2.2.2.2.2.2.1
  · rw [card_avoidsPairFinset_comm]; exact ht.2.2.2.2.2.2.1

private lemma card_avoidsPair_eq_quad_of_quad {n : ℕ} (hn : 1 ≤ n) {q₁ q₂ : PatternPerm}
    (h : (q₁ = PatternPerm.perm123 ∧ q₂ = PatternPerm.perm312) ∨
         (q₁ = PatternPerm.perm321 ∧ q₂ = PatternPerm.perm132) ∨
         (q₁ = PatternPerm.perm213 ∧ q₂ = PatternPerm.perm321) ∨
         (q₁ = PatternPerm.perm231 ∧ q₂ = PatternPerm.perm123)) :
    (avoidsPairFinset n q₁ q₂).card = Nat.choose n 2 + 1 := by
  have ht := theorem_pairs3 hn
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ht.2.2.2.2.2.2.2.2.2.2.1
  · exact ht.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [card_avoidsPairFinset_comm]; exact ht.2.2.2.2.2.2.2.2.2.2.2.2.2
  · rw [card_avoidsPairFinset_comm]; exact ht.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Exhaustive classification of all `30` ordered pairs `(q₁, q₂)` of distinct patterns of size `3`:
every pair belongs to one of six explicit disjoint regimes with its exact enumeration formula for
`posRot2ChainFinset n q₁ q₂`. -/
theorem posRot2Chain_classification_of_size_three {q₁ q₂ : PatternPerm}
    (hq₁ : q₁.size = 3) (hq₂ : q₂.size = 3) (hne : q₁ ≠ q₂) :
    -- (1) Both monotone (2 pairs): empty for n ≥ 6
    (((q₁ = PatternPerm.perm123 ∧ q₂ = PatternPerm.perm321) ∨
      (q₁ = PatternPerm.perm321 ∧ q₂ = PatternPerm.perm123)) ∧
      ∀ n, 6 ≤ n → (posRot2ChainFinset n q₁ q₂).card = 0) ∨
    -- (2) Matching exponential Simion–Schmidt pairs (12 pairs): 2 ^ (n - 1)
    (((q₁ = PatternPerm.perm123 ∧ q₂ = PatternPerm.perm132) ∨
      (q₁ = PatternPerm.perm321 ∧ q₂ = PatternPerm.perm312) ∨
      (q₁ = PatternPerm.perm231 ∧ q₂ = PatternPerm.perm321) ∨
      (q₁ = PatternPerm.perm213 ∧ q₂ = PatternPerm.perm123) ∨
      (q₁ = PatternPerm.perm132 ∧ q₂ = PatternPerm.perm312) ∨
      (q₁ = PatternPerm.perm312 ∧ q₂ = PatternPerm.perm132) ∨
      (q₁ = PatternPerm.perm213 ∧ q₂ = PatternPerm.perm231) ∨
      (q₁ = PatternPerm.perm231 ∧ q₂ = PatternPerm.perm213) ∨
      (q₁ = PatternPerm.perm132 ∧ q₂ = PatternPerm.perm231) ∨
      (q₁ = PatternPerm.perm312 ∧ q₂ = PatternPerm.perm213) ∨
      (q₁ = PatternPerm.perm213 ∧ q₂ = PatternPerm.perm312) ∨
      (q₁ = PatternPerm.perm231 ∧ q₂ = PatternPerm.perm132)) ∧
      ∀ n, 2 ≤ n →
        (posRot2ChainFinset n q₁ q₂).card = (avoidsPairFinset n q₁ q₂).card ∧
          (posRot2ChainFinset n q₁ q₂).card = 2 ^ (n - 1)) ∨
    -- (3) Matching quadratic Simion–Schmidt pairs (4 pairs): C(n, 2) + 1
    (((q₁ = PatternPerm.perm123 ∧ q₂ = PatternPerm.perm312) ∨
      (q₁ = PatternPerm.perm321 ∧ q₂ = PatternPerm.perm132) ∨
      (q₁ = PatternPerm.perm213 ∧ q₂ = PatternPerm.perm321) ∨
      (q₁ = PatternPerm.perm231 ∧ q₂ = PatternPerm.perm123)) ∧
      ∀ n, 2 ≤ n →
        (posRot2ChainFinset n q₁ q₂).card = (avoidsPairFinset n q₁ q₂).card ∧
          (posRot2ChainFinset n q₁ q₂).card = Nat.choose n 2 + 1) ∨
    -- (4) Non-matching linear pairs (6 pairs): 2 * n - 2
    (((q₁ = PatternPerm.perm123 ∧ q₂ = PatternPerm.perm213) ∨
      (q₁ = PatternPerm.perm321 ∧ q₂ = PatternPerm.perm231) ∨
      (q₁ = PatternPerm.perm312 ∧ q₂ = PatternPerm.perm321) ∨
      (q₁ = PatternPerm.perm132 ∧ q₂ = PatternPerm.perm123) ∨
      (q₁ = PatternPerm.perm132 ∧ q₂ = PatternPerm.perm213) ∨
      (q₁ = PatternPerm.perm312 ∧ q₂ = PatternPerm.perm231)) ∧
      ∀ n, 2 ≤ n → (posRot2ChainFinset n q₁ q₂).card = 2 * n - 2) ∨
    -- (5) Non-matching self-shifted exponential pairs (2 pairs, A045623): (n + 2) * 2 ^ (n - 3)
    (((q₁ = PatternPerm.perm213 ∧ q₂ = PatternPerm.perm132) ∨
      (q₁ = PatternPerm.perm231 ∧ q₂ = PatternPerm.perm312)) ∧
      (∀ n, 2 ≤ n →
        2 * (posRot2ChainFinset n q₁ q₂).card = (n + 2) * 2 ^ (n - 2) ∧
          ((posRot2ChainFinset n q₁ q₂).card : ℚ) = (n + 2 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 3)) ∧
        ∀ n, 3 ≤ n → (posRot2ChainFinset n q₁ q₂).card = (n + 2) * 2 ^ (n - 3)) ∨
    -- (6) Non-matching cubic pairs (4 pairs, OEIS A116731): n + 2 * C(n, 3)
    (((q₁ = PatternPerm.perm123 ∧ q₂ = PatternPerm.perm231) ∨
      (q₁ = PatternPerm.perm321 ∧ q₂ = PatternPerm.perm213) ∨
      (q₁ = PatternPerm.perm132 ∧ q₂ = PatternPerm.perm321) ∨
      (q₁ = PatternPerm.perm312 ∧ q₂ = PatternPerm.perm123)) ∧
      ∀ n, 2 ≤ n → (posRot2ChainFinset n q₁ q₂).card = n + 2 * Nat.choose n 3) := by
  rcases PatternPerm.eq_of_size_eq_three hq₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases PatternPerm.eq_of_size_eq_three hq₂ with rfl | rfl | rfl | rfl | rfl | rfl
  -- Diagonal cases (6)
  · exact absurd rfl hne
  -- (123, 132) -> (2)
  · refine Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, fun n hn ↦ ?_⟩)
    rw [card_posRot2ChainFinset_perm123_perm132 hn,
      card_avoidsPair_eq_two_pow_of_exp (by omega) (Or.inl ⟨rfl, rfl⟩)]
    exact ⟨rfl, rfl⟩
  -- (123, 213) -> (4)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩,
      fun _ hn ↦ card_posRot2ChainFinset_perm123_perm213 hn⟩)))
  -- (123, 231) -> (6)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩,
      fun _ hn ↦ card_posRot2ChainFinset_perm123_perm231 hn⟩))))
  -- (123, 312) -> (3)
  · refine Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, fun n hn ↦ ?_⟩))
    rw [card_posRot2ChainFinset_perm123_perm312 hn,
      card_avoidsPair_eq_quad_of_quad (by omega) (Or.inl ⟨rfl, rfl⟩)]
    exact ⟨rfl, rfl⟩
  -- (123, 321) -> (1)
  · exact Or.inl ⟨Or.inl ⟨rfl, rfl⟩, fun _ hn ↦ card_posRot2ChainFinset_perm123_perm321 hn⟩
  -- (132, 123) -> (4)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
      fun _ hn ↦ card_posRot2ChainFinset_perm132_perm123 hn⟩)))
  -- (132, 132)
  · exact absurd rfl hne
  -- (132, 213) -> (4)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
      fun _ hn ↦ card_posRot2ChainFinset_perm132_perm213 hn⟩)))
  -- (132, 231) -> (2)
  · refine Or.inr (Or.inl
      ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))),
       fun n hn ↦ ?_⟩)
    rw [card_posRot2ChainFinset_perm132_perm231 hn, card_avoidsPair_eq_two_pow_of_exp (by omega)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))) ]
    exact ⟨rfl, rfl⟩
  -- (132, 312) -> (2)
  · refine Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))), fun n hn ↦ ?_⟩)
    rw [card_posRot2ChainFinset_perm132_perm312 hn,
      card_avoidsPair_eq_two_pow_of_exp (by omega)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))]
    exact ⟨rfl, rfl⟩
  -- (132, 321) -> (6)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      fun _ hn ↦ card_posRot2ChainFinset_perm132_perm321 hn⟩))))
  -- (213, 123) -> (2)
  · refine Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), fun n hn ↦ ?_⟩)
    rw [card_posRot2ChainFinset_perm213_perm123 hn,
      card_avoidsPair_eq_two_pow_of_exp (by omega)
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))]
    exact ⟨rfl, rfl⟩
  -- (213, 132) -> (5)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩,
      ⟨fun _ hn ↦ ⟨two_mul_card_posRot2ChainFinset_perm213_perm132 hn,
        card_posRot2ChainFinset_perm213_perm132_rat hn⟩,
       fun _ hn ↦ card_posRot2ChainFinset_perm213_perm132 hn⟩⟩))))
  -- (213, 213)
  · exact absurd rfl hne
  -- (213, 231) -> (2)
  · refine Or.inr (Or.inl
      ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))), fun n hn ↦ ?_⟩)
    rw [card_posRot2ChainFinset_perm213_perm231 hn, card_avoidsPair_eq_two_pow_of_exp (by omega)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))]
    exact ⟨rfl, rfl⟩
  -- (213, 312) -> (2)
  · refine Or.inr (Or.inl
      ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))), fun n hn ↦ ?_⟩)
    rw [card_posRot2ChainFinset_perm213_perm312 hn, card_avoidsPair_eq_two_pow_of_exp (by omega)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))))]
    exact ⟨rfl, rfl⟩
  -- (213, 321) -> (3)
  · refine Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun n hn ↦ ?_⟩))
    rw [card_posRot2ChainFinset_perm213_perm321 hn,
      card_avoidsPair_eq_quad_of_quad (by omega) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))]
    exact ⟨rfl, rfl⟩
  -- (231, 123) -> (3)
  · refine Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), fun n hn ↦ ?_⟩))
    rw [card_posRot2ChainFinset_perm231_perm123 hn,
      card_avoidsPair_eq_quad_of_quad (by omega) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))]
    exact ⟨rfl, rfl⟩
  -- (231, 132) -> (2)
  · refine Or.inr (Or.inl
      ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))))), fun n hn ↦ ?_⟩)
    rw [card_posRot2ChainFinset_perm231_perm132 hn, card_avoidsPair_eq_two_pow_of_exp (by omega)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))))))]
    exact ⟨rfl, rfl⟩
  -- (231, 213) -> (2)
  · refine Or.inr (Or.inl
      ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))),
       fun n hn ↦ ?_⟩)
    rw [card_posRot2ChainFinset_perm231_perm213 hn, card_avoidsPair_eq_two_pow_of_exp (by omega)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))]
    exact ⟨rfl, rfl⟩
  -- (231, 231)
  · exact absurd rfl hne
  -- (231, 312) -> (5)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨rfl, rfl⟩,
      ⟨fun _ hn ↦ ⟨two_mul_card_posRot2ChainFinset_perm231_perm312 hn,
        card_posRot2ChainFinset_perm231_perm312_rat hn⟩,
       fun _ hn ↦ card_posRot2ChainFinset_perm231_perm312 hn⟩⟩))))
  -- (231, 321) -> (2)
  · refine Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun n hn ↦ ?_⟩)
    rw [card_posRot2ChainFinset_perm231_perm321 hn,
      card_avoidsPair_eq_two_pow_of_exp (by omega) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))]
    exact ⟨rfl, rfl⟩
  -- (312, 123) -> (6)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)),
      fun _ hn ↦ card_posRot2ChainFinset_perm312_perm123 hn⟩))))
  -- (312, 132) -> (2)
  · refine Or.inr (Or.inl
      ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))), fun n hn ↦ ?_⟩)
    rw [card_posRot2ChainFinset_perm312_perm132 hn, card_avoidsPair_eq_two_pow_of_exp (by omega)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))]
    exact ⟨rfl, rfl⟩
  -- (312, 213) -> (2)
  · refine Or.inr (Or.inl
      ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))),
       fun n hn ↦ ?_⟩)
    rw [card_posRot2ChainFinset_perm312_perm213 hn, card_avoidsPair_eq_two_pow_of_exp (by omega)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))]
    exact ⟨rfl, rfl⟩
  -- (312, 231) -> (4)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))),
      fun _ hn ↦ card_posRot2ChainFinset_perm312_perm231 hn⟩)))
  -- (312, 312)
  · exact absurd rfl hne
  -- (312, 321) -> (4)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      fun _ hn ↦ card_posRot2ChainFinset_perm312_perm321 hn⟩)))
  -- (321, 123) -> (1)
  · exact Or.inl ⟨Or.inr ⟨rfl, rfl⟩, fun _ hn ↦ card_posRot2ChainFinset_perm321_perm123 hn⟩
  -- (321, 132) -> (3)
  · refine Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), fun n hn ↦ ?_⟩))
    rw [card_posRot2ChainFinset_perm321_perm132 hn,
      card_avoidsPair_eq_quad_of_quad (by omega) (Or.inr (Or.inl ⟨rfl, rfl⟩))]
    exact ⟨rfl, rfl⟩
  -- (321, 213) -> (6)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inl ⟨rfl, rfl⟩),
      fun _ hn ↦ card_posRot2ChainFinset_perm321_perm213 hn⟩))))
  -- (321, 231) -> (4)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inl ⟨rfl, rfl⟩),
      fun _ hn ↦ card_posRot2ChainFinset_perm321_perm231 hn⟩)))
  -- (321, 312) -> (2)
  · refine Or.inr (Or.inl ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), fun n hn ↦ ?_⟩)
    rw [card_posRot2ChainFinset_perm321_perm312 hn,
      card_avoidsPair_eq_two_pow_of_exp (by omega) (Or.inr (Or.inl ⟨rfl, rfl⟩))]
    exact ⟨rfl, rfl⟩
  -- (321, 321)
  · exact absurd rfl hne

/-- Section 1 non-matching trichotomy in `ℕ`: if `q₁ ≠ q₂` have size `3`, are not both monotone,
and `|S_{n₀}^{(2)}(q₁ : q₂)| ≠ |S_{n₀}(q₁, q₂)|` for some `n₀ ≥ 2`, then `|S_n^{(2)}(q₁ : q₂)|` is
given by one of the three formulas `2 * n - 2` (`n ≥ 2`), `(n + 2) * 2 ^ (n - 3)` (`n ≥ 3`, with
`2 * |S_n^{(2)}(q₁ : q₂)| = (n + 2) * 2 ^ (n - 2)` for `n ≥ 2`), or `n + 2 * Nat.choose n 3`
(`n ≥ 2`). -/
theorem posRot2Chain_nonmatching_trichotomy {q₁ q₂ : PatternPerm}
    (hq₁ : q₁.size = 3) (hq₂ : q₂.size = 3) (hne : q₁ ≠ q₂)
    (hnot_mono : ¬ ((q₁ = PatternPerm.perm123 ∨ q₁ = PatternPerm.perm321) ∧
                    (q₂ = PatternPerm.perm123 ∨ q₂ = PatternPerm.perm321)))
    (hdiff : ∃ n, 2 ≤ n ∧
      (posRot2ChainFinset n q₁ q₂).card ≠ (avoidsPairFinset n q₁ q₂).card) :
    (∀ n, 2 ≤ n → (posRot2ChainFinset n q₁ q₂).card = 2 * n - 2) ∨
    ((∀ n, 2 ≤ n → 2 * (posRot2ChainFinset n q₁ q₂).card = (n + 2) * 2 ^ (n - 2)) ∧
      (∀ n, 3 ≤ n → (posRot2ChainFinset n q₁ q₂).card = (n + 2) * 2 ^ (n - 3))) ∨
    (∀ n, 2 ≤ n → (posRot2ChainFinset n q₁ q₂).card = n + 2 * Nat.choose n 3) := by
  obtain ⟨n₀, hn₀, hne_card⟩ := hdiff
  rcases posRot2Chain_classification_of_size_three hq₁ hq₂ hne with
    ⟨hmono, _⟩ | ⟨_, hmatch⟩ | ⟨_, hmatch⟩ | ⟨_, hlin⟩ | ⟨_, ⟨h2, h3⟩⟩ | ⟨_, hcub⟩
  · exfalso
    rcases hmono with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot_mono ⟨Or.inl rfl, Or.inr rfl⟩
    · exact hnot_mono ⟨Or.inr rfl, Or.inl rfl⟩
  · exact absurd (hmatch n₀ hn₀).1 hne_card
  · exact absurd (hmatch n₀ hn₀).1 hne_card
  · exact Or.inl hlin
  · exact Or.inr (Or.inl ⟨fun n hn ↦ (h2 n hn).1, h3⟩)
  · exact Or.inr (Or.inr hcub)

/-- Exact `ℚ` form of the Section 1 non-matching trichotomy across all `n ≥ 2` (avoiding `ℕ`
subtraction truncation in `2 ^ (n - 3)` at `n = 2`). -/
theorem posRot2Chain_nonmatching_trichotomy_rat {q₁ q₂ : PatternPerm}
    (hq₁ : q₁.size = 3) (hq₂ : q₂.size = 3) (hne : q₁ ≠ q₂)
    (hnot_mono : ¬ ((q₁ = PatternPerm.perm123 ∨ q₁ = PatternPerm.perm321) ∧
                    (q₂ = PatternPerm.perm123 ∨ q₂ = PatternPerm.perm321)))
    (hdiff : ∃ n, 2 ≤ n ∧
      (posRot2ChainFinset n q₁ q₂).card ≠ (avoidsPairFinset n q₁ q₂).card) :
    (∀ n, 2 ≤ n → ((posRot2ChainFinset n q₁ q₂).card : ℚ) = 2 * (n : ℚ) - 2) ∨
    (∀ n, 2 ≤ n →
      ((posRot2ChainFinset n q₁ q₂).card : ℚ) = (n + 2 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 3)) ∨
    (∀ n, 2 ≤ n →
      ((posRot2ChainFinset n q₁ q₂).card : ℚ) = (n : ℚ) + 2 * (Nat.choose n 3 : ℚ)) := by
  obtain ⟨n₀, hn₀, hne_card⟩ := hdiff
  rcases posRot2Chain_classification_of_size_three hq₁ hq₂ hne with
    ⟨hmono, _⟩ | ⟨_, hmatch⟩ | ⟨_, hmatch⟩ | ⟨_, hlin⟩ | ⟨_, ⟨h2, _⟩⟩ | ⟨_, hcub⟩
  · exfalso
    rcases hmono with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot_mono ⟨Or.inl rfl, Or.inr rfl⟩
    · exact hnot_mono ⟨Or.inr rfl, Or.inl rfl⟩
  · exact absurd (hmatch n₀ hn₀).1 hne_card
  · exact absurd (hmatch n₀ hn₀).1 hne_card
  · refine Or.inl fun n hn ↦ ?_
    rw [hlin n hn, Nat.cast_sub (by omega : 2 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat]
  · exact Or.inr (Or.inl fun n hn ↦ (h2 n hn).2)
  · refine Or.inr (Or.inr fun n hn ↦ ?_)
    rw [hcub n hn, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

/-- Concrete `n = 6` non-vacuity and separation check witnessing all six 2-chain regimes on
`Equiv.Perm (Fin 6)` (`0, 32, 16, 10, 64, 46`). -/
theorem benchmark_posRot2Chain_six_regimes :
    (posRot2ChainFinset 6 PatternPerm.perm123 PatternPerm.perm321).card = 0 ∧
    (posRot2ChainFinset 6 PatternPerm.perm123 PatternPerm.perm132).card = 32 ∧
    (posRot2ChainFinset 6 PatternPerm.perm123 PatternPerm.perm312).card = 16 ∧
    (posRot2ChainFinset 6 PatternPerm.perm123 PatternPerm.perm213).card = 10 ∧
    (posRot2ChainFinset 6 PatternPerm.perm213 PatternPerm.perm132).card = 64 ∧
    (posRot2ChainFinset 6 PatternPerm.perm123 PatternPerm.perm231).card = 46 := by
  refine ⟨card_posRot2ChainFinset_perm123_perm321 le_rfl,
    card_posRot2ChainFinset_perm123_perm132 (by decide), ?_,
    card_posRot2ChainFinset_perm123_perm213 (by decide),
    card_posRot2ChainFinset_perm213_perm132 (by decide), ?_⟩
  · rw [card_posRot2ChainFinset_perm123_perm312 (by decide)]; decide
  · rw [card_posRot2ChainFinset_perm123_perm231 (by decide)]; decide

end ClassificationAndTrichotomy

end Papers.arxiv_2607_20750

end
