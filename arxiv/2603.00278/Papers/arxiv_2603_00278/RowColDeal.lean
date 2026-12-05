module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Baker, "Zolotarev's Magical Proof
   of Quadratic Reciprocity", arXiv:2603.00278, https://arxiv.org/abs/2603.00278v1, DOI:
   https://doi.org/10.1090/noti3303. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.Data.Finset.Inversions

import TauCeti.GroupTheory.Perm.Inversion

/-!
# Row and Column Card Deals and Their Permutation Sign (`arXiv:2603.00278v1`, Section 1)

This module formalizes Section 1 ("The Pledge") and Exercise item 2 of Section 2 of Matthew Baker's
*Zolotarev's Magical Proof of Quadratic Reciprocity* (`arXiv:2603.00278v1`,
`Zolotarev_Short_Story_Director_s_Cut.tex`).

Given natural numbers `m` and `n`, a deck of `m * n` cards indexed by `Fin (m * n)` can be dealt
onto an `m × n` grid `Fin m × Fin n` either row-by-row (`Papers.arxiv_2603_00278.rowDeal`) or
column-by-column (`Papers.arxiv_2603_00278.colDeal`). Passing from the row deal `(R)` to the
column deal `(C)` at each grid position defines the row-to-column permutation
`Papers.arxiv_2603_00278.rowToColPerm : Equiv.Perm (Fin (m * n))`. We characterize its inversions
as the pairs of positions where the second lies strictly below and strictly to the left of the
first, count those inversions as `m.choose 2 * n.choose 2`, and deduce the general and
odd-parameter formulas for `Equiv.Perm.sign (rowToColPerm m n)` together with its modulo-`4`
specializations and concrete benchmark evaluations.

## Main declarations

- `Papers.arxiv_2603_00278.rowDeal`, `Papers.arxiv_2603_00278.rowDeal_def`,
  `Papers.arxiv_2603_00278.val_rowDeal`, `Papers.arxiv_2603_00278.val_fst_rowDeal_symm`,
  `Papers.arxiv_2603_00278.val_snd_rowDeal_symm`,
  `Papers.arxiv_2603_00278.rowDeal_lt_rowDeal_iff`: the row deal `(R)` placing card `n * i + j`
  at `(i, j)`, its quotient-remainder inverse, and its lexicographic order characterization.
- `Papers.arxiv_2603_00278.colDeal`, `Papers.arxiv_2603_00278.colDeal_def`,
  `Papers.arxiv_2603_00278.val_colDeal`, `Papers.arxiv_2603_00278.val_fst_colDeal_symm`,
  `Papers.arxiv_2603_00278.val_snd_colDeal_symm`,
  `Papers.arxiv_2603_00278.colDeal_apply_eq_finCongr_rowDeal_swap`,
  `Papers.arxiv_2603_00278.colDeal_lt_colDeal_iff`: the column deal `(C)` placing card
  `m * j + i` at `(i, j)`, its remainder-quotient inverse, and its colexicographic order
  characterization.
- `Papers.arxiv_2603_00278.rowToColPerm`, `Papers.arxiv_2603_00278.rowToColPerm_def`,
  `Papers.arxiv_2603_00278.rowToColPerm_rowDeal`,
  `Papers.arxiv_2603_00278.rowToColPerm_symm_colDeal`,
  `Papers.arxiv_2603_00278.rowToColPerm_symm_eq_permCongr`: the row-to-column permutation
  `γ : (R) → (C)` and its transpose symmetry under swapping `m` and `n`.
- `Papers.arxiv_2603_00278.mem_inversions_rowToColPerm_iff`,
  `Papers.arxiv_2603_00278.mem_inversions_rowToColPerm_symm_iff`: characterization of inversions
  of `rowToColPerm m n` by strictly increasing row index and strictly decreasing column index.
- `Papers.arxiv_2603_00278.card_inversions_rowToColPerm`: exact inversion count
  `m.choose 2 * n.choose 2`.
- `Papers.arxiv_2603_00278.sign_rowToColPerm`,
  `Papers.arxiv_2603_00278.sign_rowToColPerm_of_odd`,
  `Papers.arxiv_2603_00278.sign_rowToColPerm_eq_one_of_mod_four`,
  `Papers.arxiv_2603_00278.sign_rowToColPerm_eq_neg_one_of_mod_four`: general sign formula
  `(-1) ^ (m.choose 2 * n.choose 2)`, odd simplification `(-1) ^ ((m - 1) * (n - 1) / 4)`, and
  modulo-`4` sign evaluations.
- `Papers.arxiv_2603_00278.rowToColPerm_three_five_examples`,
  `Papers.arxiv_2603_00278.sign_rowToColPerm_three_seven`: concrete benchmark evaluations at
  `(m, n) = (3, 5)` and `(m, n) = (3, 7)`.

## Source correspondence

Corresponds to `arXiv:2603.00278v1`
(`Zolotarev_Short_Story_Director_s_Cut.tex`), Section 1 ("The
Pledge", lines 105--181) and Section 2 unnumbered Exercise item 2 (line 224):
- Lines 107--141 (row deal `(R)`, column deal `(C)`, permutation `γ`, and `(m, n) = (3, 5)`
  example on line 141): `Papers.arxiv_2603_00278.rowDeal`, `Papers.arxiv_2603_00278.colDeal`,
  `Papers.arxiv_2603_00278.rowToColPerm`,
  `Papers.arxiv_2603_00278.rowToColPerm_three_five_examples`,
  `Papers.arxiv_2603_00278.sign_rowToColPerm_three_seven`.
- Section 2 unnumbered Exercise item 2 (line 224, card `n * i + j` at `(i, j)` of `(R)`):
  `Papers.arxiv_2603_00278.val_rowDeal`.
- `\eqref{eq:generalgammaformula}` (lines 149--151): `Papers.arxiv_2603_00278.sign_rowToColPerm`.
- Section 1 unnumbered Exercise (lines 157--161):
  `Papers.arxiv_2603_00278.mem_inversions_rowToColPerm_iff`,
  `Papers.arxiv_2603_00278.mem_inversions_rowToColPerm_symm_iff`.
- Lines 163--165 (inversion count `\binom{m}{2} \cdot \binom{n}{2}`):
  `Papers.arxiv_2603_00278.card_inversions_rowToColPerm`.
- `\eqref{eq:gammaformula}` (lines 169--172): `Papers.arxiv_2603_00278.sign_rowToColPerm_of_odd`.
- Lines 174--175 (modulo-`4` cases):
  `Papers.arxiv_2603_00278.sign_rowToColPerm_eq_one_of_mod_four`,
  `Papers.arxiv_2603_00278.sign_rowToColPerm_eq_neg_one_of_mod_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_00278

open Equiv.Perm

/-! ### Row deal `(R)` -/

/-- The row deal `(R)` of a deck of `m * n` cards onto an `m × n` grid `Fin m × Fin n`, placing
card `n * i + j` at grid position `(i, j)`. -/
def rowDeal (m n : ℕ) : Fin m × Fin n ≃ Fin (m * n) :=
  finProdFinEquiv

/-- Definitional unfolding of `Papers.arxiv_2603_00278.rowDeal` as `finProdFinEquiv`. -/
theorem rowDeal_def (m n : ℕ) : rowDeal m n = finProdFinEquiv := by
  rfl

/-- In the row deal on an `m × n` grid, the card at position `p = (i, j)` has value
`n * i + j`. -/
@[simp, grind =]
theorem val_rowDeal (m n : ℕ) (p : Fin m × Fin n) :
    (rowDeal m n p).val = n * p.1.val + p.2.val := by
  simp only [rowDeal, finProdFinEquiv_apply_val, Nat.add_comm]

/-- The row index of card `x` under the inverse row deal on an `m × n` grid is `x / n`. -/
@[simp, grind =]
theorem val_fst_rowDeal_symm (m n : ℕ) (x : Fin (m * n)) :
    ((rowDeal m n).symm x).1.val = x.val / n := by
  rfl

/-- The column index of card `x` under the inverse row deal on an `m × n` grid is `x % n`. -/
@[simp, grind =]
theorem val_snd_rowDeal_symm (m n : ℕ) (x : Fin (m * n)) :
    ((rowDeal m n).symm x).2.val = x.val % n := by
  rfl

/-- The row deal orders grid positions lexicographically: `rowDeal m n p < rowDeal m n q` holds if
and only if `p` lies in an earlier row than `q`, or in the same row and an earlier column. -/
theorem rowDeal_lt_rowDeal_iff (m n : ℕ) (p q : Fin m × Fin n) :
    rowDeal m n p < rowDeal m n q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  rw [Fin.lt_def, val_rowDeal, val_rowDeal]
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · have hm : n * (p.1.val + 1) ≤ n * q.1.val := Nat.mul_le_mul_left n h
    rw [Nat.mul_add, Nat.mul_one] at hm
    have hp : p.2.val < n := p.2.isLt
    exact iff_of_true (by omega) (Or.inl h)
  · simp only [h, lt_irrefl, true_and, false_or, Fin.lt_def]
    omega
  · have hm : n * (q.1.val + 1) ≤ n * p.1.val := Nat.mul_le_mul_left n h
    rw [Nat.mul_add, Nat.mul_one] at hm
    have hq : q.2.val < n := q.2.isLt
    exact iff_of_false (by omega) (fun h' ↦ h'.elim (lt_asymm h) fun ⟨heq, _⟩ ↦ h.ne' heq)

/-! ### Column deal `(C)` -/

/-- The column deal `(C)` of a deck of `m * n` cards onto an `m × n` grid `Fin m × Fin n`, placing
card `m * j + i` at grid position `(i, j)`. -/
def colDeal (m n : ℕ) : Fin m × Fin n ≃ Fin (m * n) :=
  (Equiv.prodComm (Fin m) (Fin n)).trans ((rowDeal n m).trans (finCongr (Nat.mul_comm n m)))

/-- Definitional unfolding of `Papers.arxiv_2603_00278.colDeal` in terms of `Equiv.prodComm`,
`Papers.arxiv_2603_00278.rowDeal`, and `finCongr`. -/
theorem colDeal_def (m n : ℕ) :
    colDeal m n =
      (Equiv.prodComm (Fin m) (Fin n)).trans
        ((rowDeal n m).trans (finCongr (Nat.mul_comm n m))) := by
  rfl

/-- Applying `colDeal m n` to `p` agrees with swapping the coordinates of `p`, applying
`rowDeal n m`, and casting along `Nat.mul_comm n m`. -/
theorem colDeal_apply_eq_finCongr_rowDeal_swap (m n : ℕ) (p : Fin m × Fin n) :
    colDeal m n p = finCongr (Nat.mul_comm n m) (rowDeal n m p.swap) := by
  rfl

/-- In the column deal on an `m × n` grid, the card at position `p = (i, j)` has value
`m * j + i`. -/
@[simp, grind =]
theorem val_colDeal (m n : ℕ) (p : Fin m × Fin n) :
    (colDeal m n p).val = m * p.2.val + p.1.val := by
  simp only [colDeal_apply_eq_finCongr_rowDeal_swap, finCongr_apply, Fin.val_cast, val_rowDeal,
    Prod.fst_swap, Prod.snd_swap]

/-- The row index of card `x` under the inverse column deal on an `m × n` grid is `x % m`. -/
@[simp, grind =]
theorem val_fst_colDeal_symm (m n : ℕ) (x : Fin (m * n)) :
    ((colDeal m n).symm x).1.val = x.val % m := by
  rfl

/-- The column index of card `x` under the inverse column deal on an `m × n` grid is `x / m`. -/
@[simp, grind =]
theorem val_snd_colDeal_symm (m n : ℕ) (x : Fin (m * n)) :
    ((colDeal m n).symm x).2.val = x.val / m := by
  rfl

/-- The column deal orders grid positions colexicographically: `colDeal m n p < colDeal m n q`
holds if and only if `p` lies in an earlier column than `q`, or in the same column and an earlier
row. -/
theorem colDeal_lt_colDeal_iff (m n : ℕ) (p q : Fin m × Fin n) :
    colDeal m n p < colDeal m n q ↔ p.2 < q.2 ∨ (p.2 = q.2 ∧ p.1 < q.1) := by
  simp only [colDeal_apply_eq_finCongr_rowDeal_swap, finCongr_apply, Fin.cast_lt_cast,
    rowDeal_lt_rowDeal_iff, Prod.fst_swap, Prod.snd_swap]

/-! ### Row-to-column permutation `γ : (R) → (C)` -/

/-- The row-to-column permutation of `Fin (m * n)`, sending the card placed at each grid position
`(i, j)` by the row deal `rowDeal m n` to the card placed at `(i, j)` by the column deal
`colDeal m n`. -/
def rowToColPerm (m n : ℕ) : Equiv.Perm (Fin (m * n)) :=
  (rowDeal m n).symm.trans (colDeal m n)

/-- Definitional unfolding of `Papers.arxiv_2603_00278.rowToColPerm` as
`(rowDeal m n).symm.trans (colDeal m n)`. -/
theorem rowToColPerm_def (m n : ℕ) :
    rowToColPerm m n = (rowDeal m n).symm.trans (colDeal m n) := by
  rfl

/-- `rowToColPerm m n` maps the row-deal card at position `p` to the column-deal card at `p`. -/
@[simp, grind =]
theorem rowToColPerm_rowDeal (m n : ℕ) (p : Fin m × Fin n) :
    rowToColPerm m n (rowDeal m n p) = colDeal m n p := by
  simp only [rowToColPerm_def, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- The inverse of `rowToColPerm m n` maps the column-deal card at position `p` back to the
row-deal card at `p`. -/
@[simp, grind =]
theorem rowToColPerm_symm_colDeal (m n : ℕ) (p : Fin m × Fin n) :
    (rowToColPerm m n).symm (colDeal m n p) = rowDeal m n p := by
  simp only [rowToColPerm_def, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]

/-- Inverting `rowToColPerm m n` coincides with conjugating `rowToColPerm n m` along
`finCongr (Nat.mul_comm n m)`. -/
theorem rowToColPerm_symm_eq_permCongr (m n : ℕ) :
    (rowToColPerm m n).symm = (finCongr (Nat.mul_comm n m)).permCongr (rowToColPerm n m) := by
  ext x
  obtain ⟨p, rfl⟩ := (colDeal m n).surjective x
  rw [rowToColPerm_symm_colDeal, colDeal_apply_eq_finCongr_rowDeal_swap, Equiv.permCongr_apply,
    Equiv.symm_apply_apply, rowToColPerm_rowDeal]
  simp only [finCongr_apply, Fin.val_cast, val_rowDeal, val_colDeal, Prod.fst_swap, Prod.snd_swap]

/-! ### Inversions and sign of `rowToColPerm` -/

/-- Two cards placed at positions `p` and `q` in the row deal form an inversion of
`rowToColPerm m n` if and only if `q` lies in a strictly later row (`p.1 < q.1`) and a strictly
earlier column (`q.2 < p.2`) than `p`. -/
theorem mem_inversions_rowToColPerm_iff (m n : ℕ) (p q : Fin m × Fin n) :
    (rowDeal m n p, rowDeal m n q) ∈ Finset.univ.inversions (rowToColPerm m n) ↔
      p.1 < q.1 ∧ q.2 < p.2 := by
  rw [Finset.mem_inversions]
  simp only [Finset.mem_univ, true_and, rowToColPerm_rowDeal, rowDeal_lt_rowDeal_iff,
    colDeal_lt_colDeal_iff]
  constructor
  · rintro ⟨hpq | ⟨hp1, hp2⟩, hqp | ⟨hq2, hq1⟩⟩
    · exact ⟨hpq, hqp⟩
    · exact absurd hpq (lt_asymm hq1)
    · exact absurd hp2 (lt_asymm hqp)
    · exact absurd hq2.symm hp2.ne
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inl h1, Or.inl h2⟩

/-- An ordered pair of cards `(x, y)` in `Fin (m * n)` forms an inversion of `rowToColPerm m n` if
and only if, in the row deal, `y` lies in a strictly later row and a strictly earlier column than
`x`. -/
theorem mem_inversions_rowToColPerm_symm_iff (m n : ℕ) (x y : Fin (m * n)) :
    (x, y) ∈ Finset.univ.inversions (rowToColPerm m n) ↔
      ((rowDeal m n).symm x).1 < ((rowDeal m n).symm y).1 ∧
        ((rowDeal m n).symm y).2 < ((rowDeal m n).symm x).2 := by
  conv_lhs => rw [← (rowDeal m n).apply_symm_apply x, ← (rowDeal m n).apply_symm_apply y]
  exact mem_inversions_rowToColPerm_iff m n ((rowDeal m n).symm x) ((rowDeal m n).symm y)

/-- The number of inversions of `rowToColPerm m n` is `m.choose 2 * n.choose 2`. -/
theorem card_inversions_rowToColPerm (m n : ℕ) :
    (Finset.univ.inversions (rowToColPerm m n)).card = m.choose 2 * n.choose 2 := by
  let sw : (Fin m × Fin m) × (Fin n × Fin n) ≃ (Fin m × Fin n) × (Fin m × Fin n) :=
    { toFun := fun x ↦ ((x.1.1, x.2.2), (x.1.2, x.2.1))
      invFun := fun y ↦ ((y.1.1, y.2.1), (y.2.2, y.1.2))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e : (Fin m × Fin m) × (Fin n × Fin n) ≃ Fin (m * n) × Fin (m * n) :=
    sw.trans ((rowDeal m n).prodCongr (rowDeal m n))
  have hmap :
      Finset.univ.inversions (rowToColPerm m n) =
        ((Finset.univ.filter fun ii' : Fin m × Fin m ↦ ii'.1 < ii'.2) ×ˢ
          (Finset.univ.filter fun jj' : Fin n × Fin n ↦ jj'.1 < jj'.2)).map e.toEmbedding := by
    ext ⟨x, y⟩
    rw [Finset.mem_map_equiv, Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, e, sw, Equiv.symm_trans_apply,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_fn_symm_mk,
      mem_inversions_rowToColPerm_symm_iff]
  rw [hmap, Finset.card_map, Finset.card_product, Fintype.card_product_filter_lt,
    Fintype.card_product_filter_lt, Fintype.card_fin, Fintype.card_fin]

/-- For all natural numbers `m` and `n`, the sign of `rowToColPerm m n` equals
`(-1) ^ (m.choose 2 * n.choose 2)`. -/
theorem sign_rowToColPerm (m n : ℕ) :
    Equiv.Perm.sign (rowToColPerm m n) = (-1 : ℤˣ) ^ (m.choose 2 * n.choose 2) := by
  rw [TauCeti.sign_eq_neg_one_pow_card_inversion, card_inversions_rowToColPerm]

private lemma choose_two_two_mul_add_one (a : ℕ) :
    (2 * a + 1).choose 2 = (2 * a + 1) * a := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel,
    show (2 * a + 1) * (2 * a) = 2 * ((2 * a + 1) * a) by ring,
    Nat.mul_div_right _ (by omega)]

/-- For odd natural numbers `m` and `n`, the sign of `rowToColPerm m n` equals
`(-1) ^ ((m - 1) * (n - 1) / 4)`. -/
theorem sign_rowToColPerm_of_odd {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    Equiv.Perm.sign (rowToColPerm m n) = (-1 : ℤˣ) ^ ((m - 1) * (n - 1) / 4) := by
  obtain ⟨a, rfl⟩ := hm
  obtain ⟨b, rfl⟩ := hn
  have hdiv : (2 * a + 1 - 1) * (2 * b + 1 - 1) / 4 = a * b := by
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel,
      show 2 * a * (2 * b) = 4 * (a * b) by ring,
      Nat.mul_div_right _ (by omega)]
  rw [sign_rowToColPerm, choose_two_two_mul_add_one, choose_two_two_mul_add_one, hdiv,
    show (2 * a + 1) * a * ((2 * b + 1) * b) = a * b + 2 * (a * b * (a + b + 2 * a * b)) by ring,
    pow_add, pow_mul (-1 : ℤˣ) 2, neg_one_sq, one_pow, mul_one]

private lemma even_choose_two_of_mod_four_eq_one {k : ℕ} (hk : k % 4 = 1) :
    Even (k.choose 2) := by
  set q := k / 4
  have hkq : k = 2 * (2 * q) + 1 := by omega
  rw [hkq, choose_two_two_mul_add_one]
  exact ⟨q * (2 * (2 * q) + 1), by ring⟩

/-- Whenever `m % 4 = 1` or `n % 4 = 1`, the permutation `rowToColPerm m n` is even, so its sign is
`1`. -/
theorem sign_rowToColPerm_eq_one_of_mod_four {m n : ℕ} (h : m % 4 = 1 ∨ n % 4 = 1) :
    Equiv.Perm.sign (rowToColPerm m n) = 1 := by
  rw [sign_rowToColPerm]
  rcases h with hm | hn
  · exact ((even_choose_two_of_mod_four_eq_one hm).mul_right _).neg_one_pow
  · exact ((even_choose_two_of_mod_four_eq_one hn).mul_left _).neg_one_pow

/-- Whenever `m % 4 = 3` and `n % 4 = 3`, the permutation `rowToColPerm m n` is odd, so its sign is
`-1`. -/
theorem sign_rowToColPerm_eq_neg_one_of_mod_four {m n : ℕ} (hm : m % 4 = 3) (hn : n % 4 = 3) :
    Equiv.Perm.sign (rowToColPerm m n) = -1 := by
  have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
  have hn_odd : Odd n := Nat.odd_iff.mpr (by omega)
  rw [sign_rowToColPerm_of_odd hm_odd hn_odd]
  set a := m / 4
  set b := n / 4
  have hma : m - 1 = 2 * (2 * a + 1) := by omega
  have hnb : n - 1 = 2 * (2 * b + 1) := by omega
  have hdiv : (m - 1) * (n - 1) / 4 = (2 * a + 1) * (2 * b + 1) := by
    rw [hma, hnb,
      show 2 * (2 * a + 1) * (2 * (2 * b + 1)) = 4 * ((2 * a + 1) * (2 * b + 1)) by ring,
      Nat.mul_div_right _ (by omega)]
  rw [hdiv]
  exact (Odd.mul ⟨a, rfl⟩ ⟨b, rfl⟩).neg_one_pow

/-! ### Concrete benchmark evaluations -/

/-- On a `3 × 5` grid of `15` cards, `rowToColPerm 3 5` maps `0 ↦ 0`, `1 ↦ 3`, `8 ↦ 10`, and
`13 ↦ 11`, and has sign `1`. -/
theorem rowToColPerm_three_five_examples :
    rowToColPerm 3 5 0 = 0 ∧
      rowToColPerm 3 5 1 = 3 ∧
      rowToColPerm 3 5 8 = 10 ∧
      rowToColPerm 3 5 13 = 11 ∧
      Equiv.Perm.sign (rowToColPerm 3 5) = 1 :=
  ⟨by decide, by decide, by decide, by decide,
    sign_rowToColPerm_eq_one_of_mod_four (Or.inr rfl)⟩

/-- On a `3 × 7` grid of `21` cards, `rowToColPerm 3 7` is an odd permutation (`sign = -1`). -/
theorem sign_rowToColPerm_three_seven :
    Equiv.Perm.sign (rowToColPerm 3 7) = -1 :=
  sign_rowToColPerm_eq_neg_one_of_mod_four rfl rfl

end Papers.arxiv_2603_00278
