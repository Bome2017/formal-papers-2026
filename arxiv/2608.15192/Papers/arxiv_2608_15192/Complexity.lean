module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inayat R. Bhat, "A Note on Frobenius
   Character Formula", arXiv:2608.15192, https://arxiv.org/abs/2608.15192. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Sym.Card
public import Papers.arxiv_2608_15192.Preliminaries

/-!
# Combinatorial Loop Counts and Operation Bounds for the Wedge Formula

Formalizes Section 3 (*Computational Complexity*, lines 247–250) of Inayat R. Bhat,
*"A Note on Frobenius Character Formula"* (`arXiv:2608.15192`):

1. **Weak composition count (`N_r = \binom{\nu_r + n - 1}{n - 1}`)**: the number of weak
   compositions `(k_{r, 1}, …, k_{r, n}) ∈ ℕ^n` summing to `ν_r` equals
   `Nat.choose (ν_r + n - 1) (n - 1)` for `1 ≤ n`.
2. **Product over active cycle lengths**: the family of row-wise compositions across `r ∈ K` has
   cardinality `∏_{r ∈ K} \binom{\nu_r + n - 1}{n - 1}`.
3. **Determinant evaluation operation counts**: multiplying the composition-family loop count by
   the `O(n^3)` general determinant cost (and `O(n^2)` Vandermonde determinant cost).

## Main declarations

- `Papers.arxiv_2608_15192.compFamily`: finset of row-wise weak-composition families over `K`.
- `Papers.arxiv_2608_15192.card_piAntidiag_univ_eq_choose`: single-row weak composition count
  `Nat.choose (m + n - 1) (n - 1)`.
- `Papers.arxiv_2608_15192.card_compFamily_eq_prod_choose`: product loop count
  `∏ r ∈ K, Nat.choose (ν r + n - 1) (n - 1)`.
- `Papers.arxiv_2608_15192.generalDetStepCount_eq`,
  `Papers.arxiv_2608_15192.vandermondeDetStepCount_eq`: closed forms for the `n^3` and `n^2`
  determinant operation counts.

## Source correspondence

`file.tex`:
- Section 3 (`Computational Complexity`, lines 247–250): `compFamily`,
  `card_piAntidiag_univ_eq_choose`, `card_compFamily_eq_prod_choose`,
  `generalDetStepCount_eq`, `vandermondeDetStepCount_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2608_15192

open Finset

/-- The finset of row-wise weak-composition families `k : K → Fin n → ℕ` satisfying
`∑ j : Fin n, k i j = ν i.1` for every active cycle index `i : K`. -/
def compFamily (n : ℕ) (ν : Fin n → ℕ) (K : Finset (Fin n)) : Finset (K → Fin n → ℕ) :=
  Fintype.piFinset fun i : K => (Finset.univ : Finset (Fin n)).piAntidiag (ν i.1)

@[simp]
theorem mem_compFamily {n : ℕ} {ν : Fin n → ℕ} {K : Finset (Fin n)} {k : K → Fin n → ℕ} :
    k ∈ compFamily n ν K ↔ ∀ i : K, ∑ j : Fin n, k i j = ν i.1 := by
  simp [compFamily, Fintype.mem_piFinset, Finset.mem_piAntidiag]

/-- The number of weak compositions `k : Fin n → ℕ` summing to `m` equals `Nat.multichoose n m`. -/
theorem card_piAntidiag_univ (n m : ℕ) :
    ((Finset.univ : Finset (Fin n)).piAntidiag m).card = Nat.multichoose n m := by
  rw [← Finset.map_sym_eq_piAntidiag, Finset.card_map, Finset.sym_univ, Finset.card_univ,
    Sym.card_sym_eq_multichoose, Fintype.card_fin]

/-- **Single-loop iteration count (Section 3, line 248)**: for `1 ≤ n`, the number of weak
compositions `k : Fin n → ℕ` with `∑ j, k j = m` is `Nat.choose (m + n - 1) (n - 1)`. -/
theorem card_piAntidiag_univ_eq_choose {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ((Finset.univ : Finset (Fin n)).piAntidiag m).card = Nat.choose (m + n - 1) (n - 1) := by
  rw [card_piAntidiag_univ, Nat.multichoose_eq]
  have hle : m ≤ n + m - 1 := by omega
  rw [← Nat.choose_symm hle]
  congr 1 <;> omega

/-- **Nested-loop iteration count (Section 3, line 249)**: for `1 ≤ n`, the total number of
weak-composition families across `r ∈ K` is `∏ r ∈ K, Nat.choose (ν r + n - 1) (n - 1)`. -/
theorem card_compFamily_eq_prod_choose {n : ℕ} (hn : 1 ≤ n) (ν : Fin n → ℕ)
    (K : Finset (Fin n)) :
    (compFamily n ν K).card = ∏ i ∈ K, Nat.choose (ν i + n - 1) (n - 1) := by
  rw [compFamily, Fintype.card_piFinset]
  simp_rw [card_piAntidiag_univ_eq_choose hn]
  exact Finset.prod_coe_sort K fun i => Nat.choose (ν i + n - 1) (n - 1)

/-- **Total arithmetic operation count with `n^3` determinant evaluation (Section 3, line 249)**:
`n^3 * #(compFamily n ν K) = n^3 * ∏ r ∈ K, Nat.choose (ν r + n - 1) (n - 1)`. -/
theorem generalDetStepCount_eq {n : ℕ} (hn : 1 ≤ n) (ν : Fin n → ℕ) (K : Finset (Fin n)) :
    n ^ 3 * (compFamily n ν K).card = n ^ 3 * ∏ i ∈ K, Nat.choose (ν i + n - 1) (n - 1) := by
  rw [card_compFamily_eq_prod_choose hn]

/-- **Total arithmetic operation count with `n^2` Vandermonde determinant evaluation
(Section 3, line 249)**:
`n^2 * #(compFamily n ν K) = n^2 * ∏ r ∈ K, Nat.choose (ν r + n - 1) (n - 1)`. -/
theorem vandermondeDetStepCount_eq {n : ℕ} (hn : 1 ≤ n) (ν : Fin n → ℕ) (K : Finset (Fin n)) :
    n ^ 2 * (compFamily n ν K).card = n ^ 2 * ∏ i ∈ K, Nat.choose (ν i + n - 1) (n - 1) := by
  rw [card_compFamily_eq_prod_choose hn]

end Papers.arxiv_2608_15192
