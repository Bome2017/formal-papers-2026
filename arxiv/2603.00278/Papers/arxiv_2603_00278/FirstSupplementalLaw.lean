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

public import PaperLib.NumberTheory.LegendreSymbol.Zolotarev
public import Papers.arxiv_2603_00278.RowColDeal

/-!
# First Supplemental Law of Quadratic Reciprocity via Zigzag Deals (`arXiv:2603.00278v1`)

This module formalizes the first half of the "Director's Cut Bonus Footage" section (lines 366--434
of `Zolotarev_Short_Story_Director_s_Cut.tex`) in Matthew Baker's *Zolotarev's Magical Proof of
Quadratic Reciprocity* (`arXiv:2603.00278v1`), deriving the first supplemental law of quadratic
reciprocity for Zolotarev's permutation-sign homomorphism, the Jacobi symbol `[2 / n]`, and the
Legendre symbol `(2 / p)` purely from `2 × m` card deals:

1. **Zigzag deal `(Z)` and permutations `α : (R) → (Z)`, `β : (Z) → (C)`**:
   `Papers.arxiv_2603_00278.zigzagDeal m` deals card `0` into the lower-left corner `(1, 0)` and
   alternates between moving up and moving down and to the right, placing `2 * j + 1` at `(0, j)`
   and `2 * j` at `(1, j)`. The permutations `Papers.arxiv_2603_00278.zigzagAlphaPerm : (R) → (Z)`
   and `Papers.arxiv_2603_00278.zigzagBetaPerm : (Z) → (C)` factor the row-to-column permutation
   as `zigzagBetaPerm m * zigzagAlphaPerm m = rowToColPerm 2 m`
   (`Papers.arxiv_2603_00278.zigzagBetaPerm_mul_zigzagAlphaPerm`). Since
   `sign (rowToColPerm 2 m) = (-1) ^ m.choose 2`
   (`Papers.arxiv_2603_00278.sign_rowToColPerm_two`) and
   `sign (zigzagBetaPerm m) = (-1) ^ m` (`Papers.arxiv_2603_00278.sign_zigzagBetaPerm`), we
   obtain `sign (zigzagAlphaPerm m) = (-1) ^ (m * (m + 1) / 2)`
   (`Papers.arxiv_2603_00278.sign_zigzagAlphaPerm`).
2. **Deck equivalence `{1, ..., n - 1}` for odd `n`**:
   for any odd natural number `n` with `m = (n - 1) / 2`, the `2 * m`-card deck
   `Fin (2 * ((n - 1) / 2))` identifies via `x ↦ x.val + 1` with the nonzero residue classes
   `{x : ZMod n // x ≠ 0}` (`Papers.arxiv_2603_00278.finTwoMulHalfEquivNeZero`).
3. **First supplemental law (`[2 / n]` and `(2 / p)`)**:
   conjugating `zigzagAlphaPerm ((n - 1) / 2)` along `finTwoMulHalfEquivNeZero hn` produces left
   multiplication by `2` on `{x : ZMod n // x ≠ 0}`
   (`Papers.arxiv_2603_00278.permCongr_zigzagAlphaPerm_eq_mulLeftNeZeroPerm`), yielding
   `zolotarevHom n 2 = (-1) ^ ((n ^ 2 - 1) / 8)`
   (`Papers.arxiv_2603_00278.zolotarevHom_two_eq_neg_one_pow`),
   `jacobiSym 2 n = (-1) ^ ((n ^ 2 - 1) / 8)`
   (`Papers.arxiv_2603_00278.jacobiSym_two_via_zolotarev`), and
   `legendreSym p 2 = (-1) ^ ((p ^ 2 - 1) / 8)`
   (`Papers.arxiv_2603_00278.legendreSym_two_via_zolotarev`) without appealing to
   `jacobiSym.at_two` or `legendreSym.at_two`.

## Main declarations

- `Papers.arxiv_2603_00278.zigzagDeal`, `Papers.arxiv_2603_00278.zigzagDeal_def`,
  `Papers.arxiv_2603_00278.val_zigzagDeal_zero`, `Papers.arxiv_2603_00278.val_zigzagDeal_one`,
  `Papers.arxiv_2603_00278.zigzagDeal_lower_left`,
  `Papers.arxiv_2603_00278.val_zigzagDeal_move_up`,
  `Papers.arxiv_2603_00278.val_zigzagDeal_move_down_right`: the zigzag card deal `(Z)` on
  `Fin 2 × Fin m`, its row entries, and its geometric start and step laws.
- `Papers.arxiv_2603_00278.zigzagAlphaPerm`, `Papers.arxiv_2603_00278.zigzagAlphaPerm_def`,
  `Papers.arxiv_2603_00278.zigzagAlphaPerm_rowDeal`,
  `Papers.arxiv_2603_00278.zigzagAlphaPerm_symm_zigzagDeal`: the row-to-zigzag permutation
  `α : (R) → (Z)` and its evaluation lemmas.
- `Papers.arxiv_2603_00278.zigzagBetaPerm`, `Papers.arxiv_2603_00278.zigzagBetaPerm_def`,
  `Papers.arxiv_2603_00278.zigzagBetaPerm_zigzagDeal`,
  `Papers.arxiv_2603_00278.zigzagBetaPerm_symm_colDeal`: the zigzag-to-column permutation
  `β : (Z) → (C)` and its evaluation lemmas.
- `Papers.arxiv_2603_00278.zigzagBetaPerm_mul_zigzagAlphaPerm`,
  `Papers.arxiv_2603_00278.sign_rowToColPerm_two`,
  `Papers.arxiv_2603_00278.sign_zigzagBetaPerm`,
  `Papers.arxiv_2603_00278.sign_zigzagAlphaPerm_eq_neg_one_pow_add_choose`,
  `Papers.arxiv_2603_00278.sign_zigzagAlphaPerm`: the factorization `γ = β ∘ α` and the
  permutation signs of `γ`, `β`, and `α`.
- `Papers.arxiv_2603_00278.finTwoMulHalfEquivNeZero`,
  `Papers.arxiv_2603_00278.finTwoMulHalfEquivNeZero_def`,
  `Papers.arxiv_2603_00278.coe_finTwoMulHalfEquivNeZero_apply`,
  `Papers.arxiv_2603_00278.val_finTwoMulHalfEquivNeZero_symm_apply`: bijection
  `Fin (2 * ((n - 1) / 2)) ≃ {x : ZMod n // x ≠ 0}` sending `x` to `x.val + 1`.
- `Papers.arxiv_2603_00278.permCongr_zigzagAlphaPerm_eq_mulLeftNeZeroPerm`,
  `Papers.arxiv_2603_00278.zolotarevHom_two_eq_neg_one_pow`,
  `Papers.arxiv_2603_00278.jacobiSym_two_via_zolotarev`,
  `Papers.arxiv_2603_00278.legendreSym_two_via_zolotarev`: identification of `zigzagAlphaPerm`
  with multiplication by `2` modulo `n` and non-circular derivation of the first supplemental law.

## Source correspondence

Corresponds to `arXiv:2603.00278v1` (`Zolotarev_Short_Story_Director_s_Cut.tex`), "Director's Cut
Bonus Footage" (lines 366--434):
- Lines 370--371 (deck `{1, 2, ..., n - 1}` of `2m` cards for odd `n` with `m = (n - 1) / 2`):
  `Papers.arxiv_2603_00278.finTwoMulHalfEquivNeZero`,
  `Papers.arxiv_2603_00278.coe_finTwoMulHalfEquivNeZero_apply`.
- Lines 385--386 (zigzag deal `(Z)` and column-entry swap from `(C)`):
  `Papers.arxiv_2603_00278.zigzagDeal`, `Papers.arxiv_2603_00278.zigzagDeal_lower_left`,
  `Papers.arxiv_2603_00278.val_zigzagDeal_move_up`,
  `Papers.arxiv_2603_00278.val_zigzagDeal_move_down_right`.
- Lines 390--404 (`α : (R) → (Z)`, `β : (Z) → (C)`, `γ = β ∘ α`, and `\mathrm{sign}(γ)`):
  `Papers.arxiv_2603_00278.zigzagAlphaPerm`, `Papers.arxiv_2603_00278.zigzagBetaPerm`,
  `Papers.arxiv_2603_00278.zigzagBetaPerm_mul_zigzagAlphaPerm`,
  `Papers.arxiv_2603_00278.sign_rowToColPerm_two`.
- Lines 406--410 (`\mathrm{sign}(β) = (-1) ^ m`):
  `Papers.arxiv_2603_00278.sign_zigzagBetaPerm`.
- Lines 412--426 (`α` as multiplication by `2` modulo `n` and `[2 / n] = (-1) ^ ((n ^ 2 - 1) / 8)`):
  `Papers.arxiv_2603_00278.sign_zigzagAlphaPerm_eq_neg_one_pow_add_choose`,
  `Papers.arxiv_2603_00278.sign_zigzagAlphaPerm`,
  `Papers.arxiv_2603_00278.permCongr_zigzagAlphaPerm_eq_mulLeftNeZeroPerm`,
  `Papers.arxiv_2603_00278.zolotarevHom_two_eq_neg_one_pow`,
  `Papers.arxiv_2603_00278.jacobiSym_two_via_zolotarev`.
- Lines 428--433 (`(2 / p) = (-1) ^ ((p ^ 2 - 1) / 8)` for odd prime `p`):
  `Papers.arxiv_2603_00278.legendreSym_two_via_zolotarev`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_00278

open Equiv.Perm ZMod

/-! ### Zigzag deal `(Z)` and permutations `α : (R) → (Z)`, `β : (Z) → (C)` -/

/-- The zigzag deal `(Z)` of a deck of `2 * m` cards onto a `2 × m` grid `Fin 2 × Fin m`, obtained
from the column deal `colDeal 2 m` by swapping the two entries in each column: position `(0, j)`
receives card `2 * j + 1` and position `(1, j)` receives card `2 * j`. -/
def zigzagDeal (m : ℕ) : Fin 2 × Fin m ≃ Fin (2 * m) :=
  ((Equiv.swap (0 : Fin 2) 1).prodCongr (Equiv.refl (Fin m))).trans (colDeal 2 m)

/-- Definitional unfolding of `Papers.arxiv_2603_00278.zigzagDeal` via column-entry swaps on
`colDeal 2 m`. -/
theorem zigzagDeal_def (m : ℕ) :
    zigzagDeal m =
      ((Equiv.swap (0 : Fin 2) 1).prodCongr (Equiv.refl (Fin m))).trans (colDeal 2 m) := by
  rfl

/-- In the zigzag deal on a `2 × m` grid, the top-row card at `(0, j)` has value `2 * j + 1`. -/
@[simp, grind =]
theorem val_zigzagDeal_zero (m : ℕ) (j : Fin m) :
    (zigzagDeal m (0, j)).val = 2 * j.val + 1 := by
  rw [zigzagDeal_def, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.swap_apply_left, Equiv.refl_apply, val_colDeal]
  rfl

/-- In the zigzag deal on a `2 × m` grid, the bottom-row card at `(1, j)` has value `2 * j`. -/
@[simp, grind =]
theorem val_zigzagDeal_one (m : ℕ) (j : Fin m) :
    (zigzagDeal m (1, j)).val = 2 * j.val := by
  rw [zigzagDeal_def, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.swap_apply_right, Equiv.refl_apply, val_colDeal, Fin.val_zero, Nat.add_zero]

/-- Geometric start of the zigzag deal `(Z)`: when `0 < m`, the first card `0` is dealt into the
lower-left corner `(1, 0)`. -/
theorem zigzagDeal_lower_left {m : ℕ} (hm : 0 < m) :
    zigzagDeal m (1, ⟨0, hm⟩) = ⟨0, by omega⟩ := by
  ext
  rw [val_zigzagDeal_one]
  rfl

/-- Geometric upward step of the zigzag deal `(Z)`: in column `j`, the top-row card at `(0, j)`
immediately follows the bottom-row card at `(1, j)`. -/
theorem val_zigzagDeal_move_up (m : ℕ) (j : Fin m) :
    (zigzagDeal m (0, j)).val = (zigzagDeal m (1, j)).val + 1 := by
  rw [val_zigzagDeal_zero, val_zigzagDeal_one]

/-- Geometric down-and-right step of the zigzag deal `(Z)`: for `j + 1 < m`, the bottom-row card at
`(1, j + 1)` immediately follows the top-row card at `(0, j)`. -/
theorem val_zigzagDeal_move_down_right {m j : ℕ} (hj : j + 1 < m) :
    (zigzagDeal m (1, ⟨j + 1, hj⟩)).val = (zigzagDeal m (0, ⟨j, by omega⟩)).val + 1 := by
  rw [val_zigzagDeal_one, val_zigzagDeal_zero]
  dsimp only
  omega

/-- The row-to-zigzag permutation `α : (R) → (Z)` of `Fin (2 * m)`, sending the card placed at each
grid position `p` by `rowDeal 2 m` to the card placed at `p` by `zigzagDeal m`. -/
def zigzagAlphaPerm (m : ℕ) : Equiv.Perm (Fin (2 * m)) :=
  (rowDeal 2 m).symm.trans (zigzagDeal m)

/-- Definitional unfolding of `Papers.arxiv_2603_00278.zigzagAlphaPerm`. -/
theorem zigzagAlphaPerm_def (m : ℕ) :
    zigzagAlphaPerm m = (rowDeal 2 m).symm.trans (zigzagDeal m) := by
  rfl

/-- `zigzagAlphaPerm m` maps the row-deal card at position `p` to the zigzag-deal card at `p`. -/
@[simp, grind =]
theorem zigzagAlphaPerm_rowDeal (m : ℕ) (p : Fin 2 × Fin m) :
    zigzagAlphaPerm m (rowDeal 2 m p) = zigzagDeal m p := by
  rw [zigzagAlphaPerm_def, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- The inverse of `zigzagAlphaPerm m` maps the zigzag-deal card at position `p` back to the
row-deal card at `p`. -/
@[simp, grind =]
theorem zigzagAlphaPerm_symm_zigzagDeal (m : ℕ) (p : Fin 2 × Fin m) :
    (zigzagAlphaPerm m).symm (zigzagDeal m p) = rowDeal 2 m p := by
  rw [zigzagAlphaPerm_def, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]

/-- The zigzag-to-column permutation `β : (Z) → (C)` of `Fin (2 * m)`, sending the card placed at
each grid position `p` by `zigzagDeal m` to the card placed at `p` by `colDeal 2 m`. -/
def zigzagBetaPerm (m : ℕ) : Equiv.Perm (Fin (2 * m)) :=
  (zigzagDeal m).symm.trans (colDeal 2 m)

/-- Definitional unfolding of `Papers.arxiv_2603_00278.zigzagBetaPerm`. -/
theorem zigzagBetaPerm_def (m : ℕ) :
    zigzagBetaPerm m = (zigzagDeal m).symm.trans (colDeal 2 m) := by
  rfl

/-- `zigzagBetaPerm m` maps the zigzag-deal card at position `p` to the column-deal card at `p`. -/
@[simp, grind =]
theorem zigzagBetaPerm_zigzagDeal (m : ℕ) (p : Fin 2 × Fin m) :
    zigzagBetaPerm m (zigzagDeal m p) = colDeal 2 m p := by
  rw [zigzagBetaPerm_def, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- The inverse of `zigzagBetaPerm m` maps the column-deal card at position `p` back to the
zigzag-deal card at `p`. -/
@[simp, grind =]
theorem zigzagBetaPerm_symm_colDeal (m : ℕ) (p : Fin 2 × Fin m) :
    (zigzagBetaPerm m).symm (colDeal 2 m p) = zigzagDeal m p := by
  rw [zigzagBetaPerm_def, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]

/-- Composing `zigzagAlphaPerm m : (R) → (Z)` followed by `zigzagBetaPerm m : (Z) → (C)` gives the
row-to-column permutation `rowToColPerm 2 m : (R) → (C)`. -/
theorem zigzagBetaPerm_mul_zigzagAlphaPerm (m : ℕ) :
    zigzagBetaPerm m * zigzagAlphaPerm m = rowToColPerm 2 m := by
  ext x
  obtain ⟨p, rfl⟩ := (rowDeal 2 m).surjective x
  rw [Equiv.Perm.mul_apply, zigzagAlphaPerm_rowDeal, zigzagBetaPerm_zigzagDeal,
    rowToColPerm_rowDeal]

/-- On a `2 × m` grid, the row-to-column permutation `rowToColPerm 2 m` has sign
`(-1) ^ m.choose 2`. -/
theorem sign_rowToColPerm_two (m : ℕ) :
    Equiv.Perm.sign (rowToColPerm 2 m) = (-1 : ℤˣ) ^ m.choose 2 := by
  rw [sign_rowToColPerm, Nat.choose_self, one_mul]

/-- Because `(Z)` is obtained from `(C)` by swapping the two entries in each of the `m` columns,
`zigzagBetaPerm m` has permutation sign `(-1) ^ m`. -/
theorem sign_zigzagBetaPerm (m : ℕ) :
    Equiv.Perm.sign (zigzagBetaPerm m) = (-1 : ℤˣ) ^ m := by
  let e : Fin m × Fin 2 ≃ Fin (2 * m) := (Equiv.prodComm (Fin m) (Fin 2)).trans (colDeal 2 m)
  let τ : Equiv.Perm (Fin m × Fin 2) :=
    Equiv.prodCongrRight fun _ : Fin m ↦ Equiv.swap (0 : Fin 2) 1
  have hconj : Equiv.Perm.sign τ = Equiv.Perm.sign (zigzagBetaPerm m) := by
    refine Equiv.Perm.sign_eq_sign_of_equiv τ (zigzagBetaPerm m) e ?_
    rintro ⟨j, i⟩
    have hz : zigzagDeal m (Equiv.swap (0 : Fin 2) 1 i, j) = colDeal 2 m (i, j) := by
      rw [zigzagDeal_def, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
        Equiv.swap_apply_self, Equiv.refl_apply]
    change colDeal 2 m (Equiv.swap (0 : Fin 2) 1 i, j) = zigzagBetaPerm m (colDeal 2 m (i, j))
    rw [← hz, zigzagBetaPerm_zigzagDeal]
  rw [← hconj, Equiv.Perm.sign_prodCongrRight, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Equiv.Perm.sign_swap (by decide)]

private lemma add_choose_two_eq_mul_succ_div_two (m : ℕ) :
    m + m.choose 2 = m * (m + 1) / 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hstep : (m + 1) * (m + 1 + 1) = m * (m + 1) + (m + 1) * 2 := by ring
    rw [Nat.choose_succ_succ, Nat.choose_one_right, show m + 1 + (m + m.choose 2) =
      (m + m.choose 2) + (m + 1) by omega, ih, hstep, Nat.add_mul_div_right _ _ (by omega)]

/-- Intermediate sign formula for `zigzagAlphaPerm m`: combining `rowToColPerm 2 m =
zigzagBetaPerm m * zigzagAlphaPerm m` with `sign (zigzagBetaPerm m) = (-1) ^ m` and
`sign (rowToColPerm 2 m) = (-1) ^ m.choose 2` gives `(-1) ^ (m + m.choose 2)`. -/
theorem sign_zigzagAlphaPerm_eq_neg_one_pow_add_choose (m : ℕ) :
    Equiv.Perm.sign (zigzagAlphaPerm m) = (-1 : ℤˣ) ^ (m + m.choose 2) := by
  have hmul := congrArg Equiv.Perm.sign (zigzagBetaPerm_mul_zigzagAlphaPerm m)
  rw [Equiv.Perm.sign_mul, sign_zigzagBetaPerm, sign_rowToColPerm_two] at hmul
  calc
    Equiv.Perm.sign (zigzagAlphaPerm m)
      = (-1 : ℤˣ) ^ m * ((-1 : ℤˣ) ^ m * Equiv.Perm.sign (zigzagAlphaPerm m)) := by
          rw [← mul_assoc, Int.units_mul_self, one_mul]
    _ = (-1 : ℤˣ) ^ m * (-1 : ℤˣ) ^ m.choose 2 := by rw [hmul]
    _ = (-1 : ℤˣ) ^ (m + m.choose 2) := (pow_add (-1 : ℤˣ) m (m.choose 2)).symm

/-- For every `m : ℕ`, the row-to-zigzag permutation `zigzagAlphaPerm m` has sign
`(-1) ^ (m * (m + 1) / 2)`. -/
theorem sign_zigzagAlphaPerm (m : ℕ) :
    Equiv.Perm.sign (zigzagAlphaPerm m) = (-1 : ℤˣ) ^ (m * (m + 1) / 2) := by
  rw [sign_zigzagAlphaPerm_eq_neg_one_pow_add_choose, add_choose_two_eq_mul_succ_div_two]

/-! ### Deck equivalence `{1, ..., n - 1}` for odd `n` -/

/-- For any odd natural number `n`, the `2 * ((n - 1) / 2)`-card deck `Fin (2 * ((n - 1) / 2))`
bijects with the nonzero residue classes `{x : ZMod n // x ≠ 0}` via `x ↦ x.val + 1`, representing
the card labels `{1, 2, ..., n - 1}` modulo `n`. -/
def finTwoMulHalfEquivNeZero {n : ℕ} (hn : Odd n) :
    Fin (2 * ((n - 1) / 2)) ≃ {x : ZMod n // x ≠ 0} where
  toFun x :=
    ⟨((x.val + 1 : ℕ) : ZMod n), by
      have h2m : 2 * ((n - 1) / 2) + 1 = n := by obtain ⟨k, rfl⟩ := hn; omega
      have : NeZero n := ⟨by omega⟩
      intro h0
      have hval := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
      omega⟩
  invFun y :=
    ⟨y.1.val - 1, by
      have h2m : 2 * ((n - 1) / 2) + 1 = n := by obtain ⟨k, rfl⟩ := hn; omega
      have : NeZero n := ⟨by omega⟩
      have hlt : y.1.val < n := y.1.val_lt
      have hpos : 0 < y.1.val := Nat.pos_of_ne_zero fun hz ↦
        y.2 (by rw [← ZMod.natCast_zmod_val y.1, hz, Nat.cast_zero])
      omega⟩
  left_inv x := by
    have h2m : 2 * ((n - 1) / 2) + 1 = n := by obtain ⟨k, rfl⟩ := hn; omega
    have : NeZero n := ⟨by omega⟩
    ext
    dsimp only
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega
  right_inv y := by
    have h2m : 2 * ((n - 1) / 2) + 1 = n := by obtain ⟨k, rfl⟩ := hn; omega
    have : NeZero n := ⟨by omega⟩
    have hpos : 0 < y.1.val := Nat.pos_of_ne_zero fun hz ↦
      y.2 (by rw [← ZMod.natCast_zmod_val y.1, hz, Nat.cast_zero])
    ext
    dsimp only
    rw [Nat.sub_add_cancel hpos, ZMod.natCast_zmod_val]

/-- Coercion to `ZMod n` of `finTwoMulHalfEquivNeZero hn x` sends card `x` to
`(x.val + 1 : ZMod n)`. -/
@[simp, grind =]
theorem coe_finTwoMulHalfEquivNeZero_apply {n : ℕ} (hn : Odd n) (x : Fin (2 * ((n - 1) / 2))) :
    (finTwoMulHalfEquivNeZero hn x : ZMod n) = ((x.val + 1 : ℕ) : ZMod n) := by
  rfl

/-- Definitional unfolding of `Papers.arxiv_2603_00278.finTwoMulHalfEquivNeZero` on forward
evaluation. -/
theorem finTwoMulHalfEquivNeZero_def {n : ℕ} (hn : Odd n) (x : Fin (2 * ((n - 1) / 2))) :
    finTwoMulHalfEquivNeZero hn x =
      ⟨((x.val + 1 : ℕ) : ZMod n),
        ne_of_eq_of_ne (coe_finTwoMulHalfEquivNeZero_apply hn x).symm
          (finTwoMulHalfEquivNeZero hn x).2⟩ := by
  rfl

/-- Inverse evaluation of `finTwoMulHalfEquivNeZero hn` sends a nonzero residue `y` to
`y.val - 1`. -/
@[simp, grind =]
theorem val_finTwoMulHalfEquivNeZero_symm_apply {n : ℕ} (hn : Odd n)
    (y : {x : ZMod n // x ≠ 0}) :
    ((finTwoMulHalfEquivNeZero hn).symm y).val = y.1.val - 1 := by
  rfl

/-! ### First supplemental law: `[2 / n]`, `jacobiSym 2 n`, and `legendreSym p 2` -/

private lemma fin_two_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-- Under `finTwoMulHalfEquivNeZero hn`, the row-to-zigzag permutation
`zigzagAlphaPerm ((n - 1) / 2)` corresponds to left multiplication by `2` on
`{x : ZMod n // x ≠ 0}`. -/
theorem permCongr_zigzagAlphaPerm_eq_mulLeftNeZeroPerm {n : ℕ} (hn : Odd n) :
    (finTwoMulHalfEquivNeZero hn).permCongr (zigzagAlphaPerm ((n - 1) / 2)) =
      mulLeftNeZeroPerm n (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hn)) := by
  have h2m : 2 * ((n - 1) / 2) + 1 = n := by obtain ⟨k, rfl⟩ := hn; omega
  ext y
  obtain ⟨x, rfl⟩ := (finTwoMulHalfEquivNeZero hn).surjective y
  obtain ⟨⟨i, j⟩, rfl⟩ := (rowDeal 2 ((n - 1) / 2)).surjective x
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, zigzagAlphaPerm_rowDeal,
    coe_finTwoMulHalfEquivNeZero_apply, coe_mulLeftNeZeroPerm_apply, ZMod.coe_unitOfCoprime,
    coe_finTwoMulHalfEquivNeZero_apply]
  rcases fin_two_eq_zero_or_one i with rfl | rfl
  · rw [val_zigzagDeal_zero, val_rowDeal, Fin.val_zero, mul_zero, zero_add,
      ← Nat.cast_mul, show 2 * j.val + 1 + 1 = 2 * (j.val + 1) by ring]
  · have hmod : 2 * ((n - 1) / 2 + j.val + 1) = n + (2 * j.val + 1) := by omega
    rw [val_zigzagDeal_one, val_rowDeal, Fin.val_one, mul_one, ← Nat.cast_mul, hmod,
      Nat.cast_add n, ZMod.natCast_self, zero_add]

private lemma half_mul_succ_div_two_eq_sq_sub_one_div_eight {n : ℕ} (hn : Odd n) :
    ((n - 1) / 2) * ((n - 1) / 2 + 1) / 2 = (n ^ 2 - 1) / 8 := by
  obtain ⟨m, rfl⟩ := hn
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  have hsq : (2 * m + 1) ^ 2 - 1 = 4 * (m * (m + 1)) := by
    have hexp : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
    omega
  rw [hm, hsq, show (8 : ℕ) = 4 * 2 from rfl, Nat.mul_div_mul_left _ _ (by omega)]

/-- **First supplemental law for Zolotarev's homomorphism**: for every odd `n`, left multiplication
by `2` modulo `n` has permutation sign `(-1) ^ ((n ^ 2 - 1) / 8)`. -/
theorem zolotarevHom_two_eq_neg_one_pow {n : ℕ} [NeZero n] (hn : Odd n) :
    zolotarevHom n (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hn)) =
      (-1 : ℤˣ) ^ ((n ^ 2 - 1) / 8) := by
  rw [← sign_mulLeftNeZeroPerm, ← permCongr_zigzagAlphaPerm_eq_mulLeftNeZeroPerm hn,
    Equiv.Perm.sign_permCongr, sign_zigzagAlphaPerm,
    half_mul_succ_div_two_eq_sq_sub_one_div_eight hn]

/-- **First supplemental law for the Jacobi symbol (via Zolotarev)**: for every odd natural number
`n`, `jacobiSym 2 n = (-1) ^ ((n ^ 2 - 1) / 8)`, proved directly from the zigzag card deal and the
Frobenius–Zolotarev theorem without appealing to `jacobiSym.at_two`. -/
theorem jacobiSym_two_via_zolotarev {n : ℕ} (hn : Odd n) :
    jacobiSym 2 n = (-1 : ℤ) ^ ((n ^ 2 - 1) / 8) := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have h := coe_zolotarevHom_unitOfCoprime_eq_jacobiSym hn (Nat.coprime_two_left.mpr hn)
  rw [zolotarevHom_two_eq_neg_one_pow hn, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one] at h
  exact h.symm

/-- **First supplemental law for the Legendre symbol (via Zolotarev)**: for every odd prime `p`,
`legendreSym p 2 = (-1) ^ ((p ^ 2 - 1) / 8)`, proved directly from the zigzag card deal and
Zolotarev's lemma without appealing to `legendreSym.at_two`. -/
theorem legendreSym_two_via_zolotarev {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p 2 = (-1 : ℤ) ^ ((p ^ 2 - 1) / 8) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  have h := coe_zolotarevHom_unitOfCoprime_prime hp (Nat.coprime_two_left.mpr hp_odd)
  rw [zolotarevHom_two_eq_neg_one_pow hp_odd, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one] at h
  exact h.symm

end Papers.arxiv_2603_00278
