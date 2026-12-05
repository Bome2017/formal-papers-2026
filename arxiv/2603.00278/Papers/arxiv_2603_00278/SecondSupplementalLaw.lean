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

public import Papers.arxiv_2603_00278.FirstSupplementalLaw

/-!
# Second Supplemental Law of Quadratic Reciprocity & Erratum 3 (`arXiv:2603.00278v1`)

This module formalizes the second half of the "Director's Cut Bonus Footage" section—the
unnumbered Bonus Exercise on lines 437--477 of `Zolotarev_Short_Story_Director_s_Cut.tex` in
Matthew Baker's *Zolotarev's Magical Proof of Quadratic Reciprocity* (`arXiv:2603.00278v1`),
together with the Erratum 3 disproofs and repair (`README.md#formalization-notes`):

1. **Literal modified zigzag deal `(M)` and Erratum 3 counterexamples at `n = 5` (`m = 2`)**:
   `Papers.arxiv_2603_00278.literalModifiedZigzagDeal m` formalizes the literal deal of line 442,
   placing card `0` in the lower-right corner `(1, m - 1)` and alternating between moving up and
   moving down and to the left. At `n = 5` (`m = 2`), its induced permutation
   `Papers.arxiv_2603_00278.literalDeltaPerm 2` is the transposition swapping `0` and `3`, which
   has permutation sign `-1 ≠ 1 = zolotarevHom 5 (-1)`
   (`Papers.arxiv_2603_00278.sign_literalDeltaPerm_two_ne_zolotarevHom_five`), does not conjugate
   to multiplication by `-1` modulo `5`
   (`Papers.arxiv_2603_00278.permCongr_literalDeltaPerm_five_ne_mulLeftNeZeroPerm`), and differs
   from reversing the columns of `(R)` then swapping column entries
   (`Papers.arxiv_2603_00278.literalModifiedZigzagDeal_two_ne_colRevRowSwapDeal`).
2. **Repaired deal `(M')` and sign formula `sign (deltaPerm m) = (-1) ^ m`**:
   `Papers.arxiv_2603_00278.colRevRowSwapDeal m` reverses the `m` columns of `(R)` and swaps the
   two entries in each column. Factoring its grid permutation shows column reversal is even
   (`sign = 1`) and column-entry swapping has sign `(-1) ^ m`, yielding
   `sign (deltaPerm m) = (-1) ^ m` (`Papers.arxiv_2603_00278.sign_deltaPerm`).
3. **Second supplemental law (`[-1 / n]` and `(-1 / p)`) and concrete benchmarks**:
   conjugating `deltaPerm ((n - 1) / 2)` along `finTwoMulHalfEquivNeZero hn` gives left
   multiplication by `-1` on `{x : ZMod n // x ≠ 0}`
   (`Papers.arxiv_2603_00278.permCongr_deltaPerm_eq_mulLeftNeZeroPerm_neg_one`), proving
   `zolotarevHom n (-1) = (-1) ^ ((n - 1) / 2)` (`Papers.arxiv_2603_00278.zolotarevHom_neg_one`),
   `jacobiSym (-1) n = (-1) ^ ((n - 1) / 2)`
   (`Papers.arxiv_2603_00278.jacobiSym_neg_one_via_zolotarev`), and
   `legendreSym p (-1) = (-1) ^ ((p - 1) / 2)`
   (`Papers.arxiv_2603_00278.legendreSym_neg_one_via_zolotarev`) without appealing to
   `jacobiSym.at_neg_one` or `legendreSym.at_neg_one`, followed by concrete evaluations at `p = 5`,
   `p = 7`, and composite odd `n = 15`.

## Main declarations

- `Papers.arxiv_2603_00278.literalModifiedZigzagDeal`,
  `Papers.arxiv_2603_00278.literalModifiedZigzagDeal_def`,
  `Papers.arxiv_2603_00278.val_literalModifiedZigzagDeal_zero`,
  `Papers.arxiv_2603_00278.val_literalModifiedZigzagDeal_one`,
  `Papers.arxiv_2603_00278.literalModifiedZigzagDeal_lower_right`,
  `Papers.arxiv_2603_00278.val_literalModifiedZigzagDeal_move_up`,
  `Papers.arxiv_2603_00278.val_literalModifiedZigzagDeal_move_down_left`: literal modified zigzag
  deal `(M)` and its geometric start and step laws.
- `Papers.arxiv_2603_00278.literalDeltaPerm`, `Papers.arxiv_2603_00278.literalDeltaPerm_def`,
  `Papers.arxiv_2603_00278.literalDeltaPerm_rowDeal`,
  `Papers.arxiv_2603_00278.literalDeltaPerm_symm_literalModifiedZigzagDeal`,
  `Papers.arxiv_2603_00278.sign_literalDeltaPerm_two`: row-to-literal-modified-zigzag permutation
  `δ_lit : (R) → (M)` and its transposition sign `-1` at `m = 2`.
- `Papers.arxiv_2603_00278.colRevRowSwapDeal`,
  `Papers.arxiv_2603_00278.colRevRowSwapDeal_def`,
  `Papers.arxiv_2603_00278.val_colRevRowSwapDeal_zero`,
  `Papers.arxiv_2603_00278.val_colRevRowSwapDeal_one`,
  `Papers.arxiv_2603_00278.literalModifiedZigzagDeal_two_ne_colRevRowSwapDeal`: repaired deal
  `(M')` via column reversal plus column-entry swap and grid distinction at `m = 2`.
- `Papers.arxiv_2603_00278.deltaPerm`, `Papers.arxiv_2603_00278.deltaPerm_def`,
  `Papers.arxiv_2603_00278.deltaPerm_rowDeal`,
  `Papers.arxiv_2603_00278.deltaPerm_symm_colRevRowSwapDeal`,
  `Papers.arxiv_2603_00278.prodCongr_swap_revPerm_eq_mul`,
  `Papers.arxiv_2603_00278.sign_prodCongr_refl_revPerm`,
  `Papers.arxiv_2603_00278.sign_prodCongr_swap_refl`,
  `Papers.arxiv_2603_00278.deltaPerm_eq_permCongr`,
  `Papers.arxiv_2603_00278.sign_deltaPerm`: permutation `δ : (R) → (M')`, factorization into
  column reversal and column swaps, and sign formula `(-1) ^ m`.
- `Papers.arxiv_2603_00278.permCongr_literalDeltaPerm_five_ne_mulLeftNeZeroPerm`,
  `Papers.arxiv_2603_00278.permCongr_deltaPerm_eq_mulLeftNeZeroPerm_neg_one`,
  `Papers.arxiv_2603_00278.zolotarevHom_neg_one`,
  `Papers.arxiv_2603_00278.sign_literalDeltaPerm_two_ne_zolotarevHom_five`,
  `Papers.arxiv_2603_00278.jacobiSym_neg_one_via_zolotarev`,
  `Papers.arxiv_2603_00278.legendreSym_neg_one_via_zolotarev`: Erratum 3 modular counterexamples
  at `n = 5` and non-circular derivation of the second supplemental law.
- `Papers.arxiv_2603_00278.supplemental_laws_prime_five`,
  `Papers.arxiv_2603_00278.supplemental_laws_prime_seven`,
  `Papers.arxiv_2603_00278.supplemental_laws_composite_fifteen`: concrete evaluations at `p = 5`,
  `p = 7`, and composite odd `n = 15`.

## Source correspondence

Corresponds to `arXiv:2603.00278v1` (`Zolotarev_Short_Story_Director_s_Cut.tex`), unnumbered Bonus
Exercise (lines 437--477):
- Line 442 (literal modified zigzag deal `(M)`):
  `Papers.arxiv_2603_00278.literalModifiedZigzagDeal`,
  `Papers.arxiv_2603_00278.literalDeltaPerm`,
  `Papers.arxiv_2603_00278.literalModifiedZigzagDeal_lower_right`,
  `Papers.arxiv_2603_00278.val_literalModifiedZigzagDeal_move_up`,
  `Papers.arxiv_2603_00278.val_literalModifiedZigzagDeal_move_down_left`.
- Item 1 (lines 445--446, 453--455):
  `Papers.arxiv_2603_00278.permCongr_deltaPerm_eq_mulLeftNeZeroPerm_neg_one`,
  `Papers.arxiv_2603_00278.zolotarevHom_neg_one` (with Erratum 3 disproofs
  `Papers.arxiv_2603_00278.permCongr_literalDeltaPerm_five_ne_mulLeftNeZeroPerm` and
  `Papers.arxiv_2603_00278.sign_literalDeltaPerm_two_ne_zolotarevHom_five`).
- Item 2 (lines 447, 459--466): `Papers.arxiv_2603_00278.colRevRowSwapDeal`,
  `Papers.arxiv_2603_00278.deltaPerm`,
  `Papers.arxiv_2603_00278.prodCongr_swap_revPerm_eq_mul`,
  `Papers.arxiv_2603_00278.sign_prodCongr_refl_revPerm`,
  `Papers.arxiv_2603_00278.sign_prodCongr_swap_refl`,
  `Papers.arxiv_2603_00278.deltaPerm_eq_permCongr`,
  `Papers.arxiv_2603_00278.sign_deltaPerm` (with Erratum 3 disproof
  `Papers.arxiv_2603_00278.literalModifiedZigzagDeal_two_ne_colRevRowSwapDeal`).
- Item 3 (lines 448, 470--476): `Papers.arxiv_2603_00278.jacobiSym_neg_one_via_zolotarev`,
  `Papers.arxiv_2603_00278.legendreSym_neg_one_via_zolotarev`.

## Formalization Notes

- **Erratum 3 (Bonus Exercise line 442 vs items 1--2 on lines 445--447; see
  `README.md#formalization-notes`)**: Line 442 defines the modified zigzag deal `(M)` by dealing
  the first card into the lower-right corner and alternating between moving up and moving down and
  to the left (`Papers.arxiv_2603_00278.literalModifiedZigzagDeal`), which reverses the columns
  of `(Z)` (i.e., reverses the columns of `(C)` and swaps column entries) rather than reversing the
  columns of `(R)` and swapping column entries. For `n = 5` (`m = 2`), dealing `{1, 2, 3, 4}`
  (0-indexed `{0, 1, 2, 3}`) by literal `(M)` gives top row `[4, 2]` / bottom row `[3, 1]`, so
  `literalDeltaPerm 2` fixes cards `2` and `3` and has permutation sign
  `-1 ≠ 1 = zolotarevHom 5 (-1)`
  (`Papers.arxiv_2603_00278.permCongr_literalDeltaPerm_five_ne_mulLeftNeZeroPerm`,
  `Papers.arxiv_2603_00278.sign_literalDeltaPerm_two_ne_zolotarevHom_five`), and differs from
  reversing the columns of `(R)` then swapping column entries, which gives top row `[4, 3]` /
  bottom row `[2, 1]`
  (`Papers.arxiv_2603_00278.literalModifiedZigzagDeal_two_ne_colRevRowSwapDeal`). Defining the
  repaired deal via item 2's column-reversal + column-swap operation on `(R)`
  (`Papers.arxiv_2603_00278.colRevRowSwapDeal` and `Papers.arxiv_2603_00278.deltaPerm`) makes
  items 1, 2, and 3 hold sharply for all odd `n`.
-/

public section

namespace Papers.arxiv_2603_00278

open Equiv.Perm ZMod

/-! ### Literal modified zigzag deal `(M)` and grid counterexample -/

/-- The literal modified zigzag deal `(M)` on `Fin 2 × Fin m`, dealing the first card into the
lower-right corner and alternating between moving up and moving down and to the left: position
`(0, j)` receives `2 * (m - 1 - j) + 1` and position `(1, j)` receives `2 * (m - 1 - j)`. -/
def literalModifiedZigzagDeal (m : ℕ) : Fin 2 × Fin m ≃ Fin (2 * m) :=
  ((Equiv.refl (Fin 2)).prodCongr Fin.revPerm).trans (zigzagDeal m)

/-- Definitional unfolding of `Papers.arxiv_2603_00278.literalModifiedZigzagDeal`. -/
theorem literalModifiedZigzagDeal_def (m : ℕ) :
    literalModifiedZigzagDeal m =
      ((Equiv.refl (Fin 2)).prodCongr Fin.revPerm).trans (zigzagDeal m) := by
  rfl

/-- In `literalModifiedZigzagDeal m`, the top-row card at `(0, j)` has value
`2 * (m - 1 - j) + 1`. -/
@[simp, grind =]
theorem val_literalModifiedZigzagDeal_zero (m : ℕ) (j : Fin m) :
    (literalModifiedZigzagDeal m (0, j)).val = 2 * (m - 1 - j.val) + 1 := by
  rw [literalModifiedZigzagDeal_def, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, Fin.revPerm_apply, val_zigzagDeal_zero, Fin.val_rev]
  omega

/-- In `literalModifiedZigzagDeal m`, the bottom-row card at `(1, j)` has value
`2 * (m - 1 - j)`. -/
@[simp, grind =]
theorem val_literalModifiedZigzagDeal_one (m : ℕ) (j : Fin m) :
    (literalModifiedZigzagDeal m (1, j)).val = 2 * (m - 1 - j.val) := by
  rw [literalModifiedZigzagDeal_def, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, Fin.revPerm_apply, val_zigzagDeal_one, Fin.val_rev]
  omega

/-- Geometric start of `literalModifiedZigzagDeal m`: when `0 < m`, the first card `0` is placed in
the lower-right corner `(1, m - 1)`. -/
theorem literalModifiedZigzagDeal_lower_right {m : ℕ} (hm : 0 < m) :
    literalModifiedZigzagDeal m (1, ⟨m - 1, by omega⟩) = ⟨0, by omega⟩ := by
  ext
  rw [val_literalModifiedZigzagDeal_one]
  dsimp only
  omega

/-- Geometric upward step of `literalModifiedZigzagDeal m`: in column `j`, the top-row card at
`(0, j)` immediately follows the bottom-row card at `(1, j)`. -/
theorem val_literalModifiedZigzagDeal_move_up (m : ℕ) (j : Fin m) :
    (literalModifiedZigzagDeal m (0, j)).val = (literalModifiedZigzagDeal m (1, j)).val + 1 := by
  rw [val_literalModifiedZigzagDeal_zero, val_literalModifiedZigzagDeal_one]

/-- Geometric down-and-left step of `literalModifiedZigzagDeal m`: for `j + 1 < m`, the bottom-row
card at `(1, j)` immediately follows the top-row card at `(0, j + 1)`. -/
theorem val_literalModifiedZigzagDeal_move_down_left {m j : ℕ} (hj : j + 1 < m) :
    (literalModifiedZigzagDeal m (1, ⟨j, by omega⟩)).val =
      (literalModifiedZigzagDeal m (0, ⟨j + 1, hj⟩)).val + 1 := by
  rw [val_literalModifiedZigzagDeal_one, val_literalModifiedZigzagDeal_zero]
  dsimp only
  omega

/-- The row-to-literal-modified-zigzag permutation `δ_lit : (R) → (M)` of `Fin (2 * m)`, sending
the card placed at each grid position `p` by `rowDeal 2 m` to the card placed at `p` by
`literalModifiedZigzagDeal m`. -/
def literalDeltaPerm (m : ℕ) : Equiv.Perm (Fin (2 * m)) :=
  (rowDeal 2 m).symm.trans (literalModifiedZigzagDeal m)

/-- Definitional unfolding of `Papers.arxiv_2603_00278.literalDeltaPerm`. -/
theorem literalDeltaPerm_def (m : ℕ) :
    literalDeltaPerm m = (rowDeal 2 m).symm.trans (literalModifiedZigzagDeal m) := by
  rfl

/-- `literalDeltaPerm m` maps the row-deal card at position `p` to the literal modified zigzag card
at `p`. -/
@[simp, grind =]
theorem literalDeltaPerm_rowDeal (m : ℕ) (p : Fin 2 × Fin m) :
    literalDeltaPerm m (rowDeal 2 m p) = literalModifiedZigzagDeal m p := by
  rw [literalDeltaPerm_def, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- The inverse of `literalDeltaPerm m` maps the literal modified zigzag card at position `p` back
to the row-deal card at `p`. -/
@[simp, grind =]
theorem literalDeltaPerm_symm_literalModifiedZigzagDeal (m : ℕ) (p : Fin 2 × Fin m) :
    (literalDeltaPerm m).symm (literalModifiedZigzagDeal m p) = rowDeal 2 m p := by
  rw [literalDeltaPerm_def, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]

private lemma fin_two_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-- For `m = 2` (`n = 5`), `literalDeltaPerm 2` is the single transposition swapping cards `0` and
`3` while fixing `1` and `2`, so its permutation sign is `-1` rather than `(-1) ^ 2 = 1`. -/
theorem sign_literalDeltaPerm_two :
    Equiv.Perm.sign (literalDeltaPerm 2) = -1 := by
  have hswap : literalDeltaPerm 2 = Equiv.swap (0 : Fin 4) 3 := by
    ext x
    obtain ⟨⟨i, j⟩, rfl⟩ := (rowDeal 2 2).surjective x
    rw [literalDeltaPerm_rowDeal]
    rcases fin_two_eq_zero_or_one i with rfl | rfl <;>
      rcases fin_two_eq_zero_or_one j with rfl | rfl
    · rw [val_literalModifiedZigzagDeal_zero]
      have h0 : rowDeal 2 2 (0, 0) = 0 := Fin.ext (val_rowDeal 2 2 (0, 0))
      rw [h0, Equiv.swap_apply_left]
      rfl
    · rw [val_literalModifiedZigzagDeal_zero]
      have h1 : rowDeal 2 2 (0, 1) = 1 := Fin.ext (val_rowDeal 2 2 (0, 1))
      rw [h1, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      rfl
    · rw [val_literalModifiedZigzagDeal_one]
      have h2 : rowDeal 2 2 (1, 0) = 2 := Fin.ext (val_rowDeal 2 2 (1, 0))
      rw [h2, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      rfl
    · rw [val_literalModifiedZigzagDeal_one]
      have h3 : rowDeal 2 2 (1, 1) = 3 := Fin.ext (val_rowDeal 2 2 (1, 1))
      rw [h3, Equiv.swap_apply_right]
      rfl
  rw [hswap, Equiv.Perm.sign_swap (by decide)]

/-! ### Repaired deal `(M')` (`colRevRowSwapDeal`) and permutation `δ : (R) → (M')` -/

/-- The deal `(M')` on `Fin 2 × Fin m` obtained from the row deal `rowDeal 2 m` by reversing the
order of the `m` columns via `Fin.revPerm` and swapping the two entries in each column via
`Equiv.swap 0 1`, placing `2 * m - 1 - j` at `(0, j)` and `m - 1 - j` at `(1, j)`. -/
def colRevRowSwapDeal (m : ℕ) : Fin 2 × Fin m ≃ Fin (2 * m) :=
  ((Equiv.swap (0 : Fin 2) 1).prodCongr Fin.revPerm).trans (rowDeal 2 m)

/-- Definitional unfolding of `Papers.arxiv_2603_00278.colRevRowSwapDeal`. -/
theorem colRevRowSwapDeal_def (m : ℕ) :
    colRevRowSwapDeal m =
      ((Equiv.swap (0 : Fin 2) 1).prodCongr Fin.revPerm).trans (rowDeal 2 m) := by
  rfl

/-- In `colRevRowSwapDeal m`, the top-row card at `(0, j)` has value `2 * m - 1 - j`. -/
@[simp, grind =]
theorem val_colRevRowSwapDeal_zero (m : ℕ) (j : Fin m) :
    (colRevRowSwapDeal m (0, j)).val = 2 * m - 1 - j.val := by
  rw [colRevRowSwapDeal_def, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.swap_apply_left, Fin.revPerm_apply, val_rowDeal, Fin.val_one, Fin.val_rev]
  omega

/-- In `colRevRowSwapDeal m`, the bottom-row card at `(1, j)` has value `m - 1 - j`. -/
@[simp, grind =]
theorem val_colRevRowSwapDeal_one (m : ℕ) (j : Fin m) :
    (colRevRowSwapDeal m (1, j)).val = m - 1 - j.val := by
  rw [colRevRowSwapDeal_def, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.swap_apply_right, Fin.revPerm_apply, val_rowDeal, Fin.val_zero, Fin.val_rev]
  omega

/-- On a `2 × 2` grid (`m = 2`), `literalModifiedZigzagDeal 2` (top row `[3, 1]`, bottom row
`[2, 0]`) differs from `colRevRowSwapDeal 2` (top row `[3, 2]`, bottom row `[1, 0]`). -/
theorem literalModifiedZigzagDeal_two_ne_colRevRowSwapDeal :
    literalModifiedZigzagDeal 2 ≠ colRevRowSwapDeal 2 := by
  intro h
  have hval := congrArg (fun e : Fin 2 × Fin 2 ≃ Fin (2 * 2) ↦ (e (0, 1)).val) h
  rw [val_literalModifiedZigzagDeal_zero, val_colRevRowSwapDeal_zero] at hval
  exact absurd hval (by decide)

/-- The row-to-column-reversed-swapped permutation `δ : (R) → (M')` of `Fin (2 * m)`, sending the
card placed at each grid position `p` by `rowDeal 2 m` to the card placed at `p` by
`colRevRowSwapDeal m`. -/
def deltaPerm (m : ℕ) : Equiv.Perm (Fin (2 * m)) :=
  (rowDeal 2 m).symm.trans (colRevRowSwapDeal m)

/-- Definitional unfolding of `Papers.arxiv_2603_00278.deltaPerm`. -/
theorem deltaPerm_def (m : ℕ) :
    deltaPerm m = (rowDeal 2 m).symm.trans (colRevRowSwapDeal m) := by
  rfl

/-- `deltaPerm m` maps the row-deal card at position `p` to the `colRevRowSwapDeal` card at `p`. -/
@[simp, grind =]
theorem deltaPerm_rowDeal (m : ℕ) (p : Fin 2 × Fin m) :
    deltaPerm m (rowDeal 2 m p) = colRevRowSwapDeal m p := by
  rw [deltaPerm_def, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- The inverse of `deltaPerm m` maps the `colRevRowSwapDeal` card at position `p` back to the
row-deal card at `p`. -/
@[simp, grind =]
theorem deltaPerm_symm_colRevRowSwapDeal (m : ℕ) (p : Fin 2 × Fin m) :
    (deltaPerm m).symm (colRevRowSwapDeal m p) = rowDeal 2 m p := by
  rw [deltaPerm_def, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]

/-- Factorization of the grid permutation `(Equiv.swap 0 1).prodCongr Fin.revPerm` as column
reversal `(Equiv.refl (Fin 2)).prodCongr Fin.revPerm` followed by swapping the two entries in each
column `(Equiv.swap 0 1).prodCongr (Equiv.refl (Fin m))`. -/
theorem prodCongr_swap_revPerm_eq_mul (m : ℕ) :
    ((Equiv.swap (0 : Fin 2) 1).prodCongr (Equiv.refl (Fin m))) *
        ((Equiv.refl (Fin 2)).prodCongr (Fin.revPerm : Equiv.Perm (Fin m))) =
      (Equiv.swap (0 : Fin 2) 1).prodCongr Fin.revPerm := by
  ext ⟨i, j⟩ <;> rfl

/-- Reversing the order of the `m` columns of a `2 × m` grid applies `Fin.revPerm` simultaneously
to both rows and is therefore an even permutation (`sign = 1`). -/
theorem sign_prodCongr_refl_revPerm (m : ℕ) :
    Equiv.Perm.sign ((Equiv.refl (Fin 2)).prodCongr (Fin.revPerm : Equiv.Perm (Fin m))) = 1 := by
  have heq :
      (Equiv.refl (Fin 2)).prodCongr (Fin.revPerm : Equiv.Perm (Fin m)) =
        Equiv.prodCongrRight (fun _ : Fin 2 ↦ (Fin.revPerm : Equiv.Perm (Fin m))) := by
    ext ⟨i, j⟩ <;> rfl
  rw [heq, Equiv.Perm.sign_prodCongrRight, Fin.prod_univ_two, Int.units_mul_self]

/-- Swapping the two entries inside each of the `m` columns of a `2 × m` grid is a product of `m`
disjoint transpositions and therefore has permutation sign `(-1) ^ m`. -/
theorem sign_prodCongr_swap_refl (m : ℕ) :
    Equiv.Perm.sign ((Equiv.swap (0 : Fin 2) 1).prodCongr (Equiv.refl (Fin m))) =
      (-1 : ℤˣ) ^ m := by
  have heq :
      (Equiv.swap (0 : Fin 2) 1).prodCongr (Equiv.refl (Fin m)) =
        Equiv.prodCongrLeft (fun _ : Fin m ↦ Equiv.swap (0 : Fin 2) 1) := by
    ext ⟨i, j⟩ <;> rfl
  rw [heq, Equiv.Perm.sign_prodCongrLeft, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Equiv.Perm.sign_swap (by decide)]

/-- `deltaPerm m` is obtained by conjugating `(Equiv.swap 0 1).prodCongr Fin.revPerm` along the row
deal `rowDeal 2 m`. -/
theorem deltaPerm_eq_permCongr (m : ℕ) :
    deltaPerm m =
      (rowDeal 2 m).permCongr ((Equiv.swap (0 : Fin 2) 1).prodCongr Fin.revPerm) := by
  ext x
  obtain ⟨p, rfl⟩ := (rowDeal 2 m).surjective x
  rw [deltaPerm_rowDeal, colRevRowSwapDeal_def, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Equiv.trans_apply]

/-- For every `m : ℕ`, `deltaPerm m` has permutation sign `(-1) ^ m`. -/
theorem sign_deltaPerm (m : ℕ) :
    Equiv.Perm.sign (deltaPerm m) = (-1 : ℤˣ) ^ m := by
  rw [deltaPerm_eq_permCongr, Equiv.Perm.sign_permCongr, ← prodCongr_swap_revPerm_eq_mul,
    Equiv.Perm.sign_mul, sign_prodCongr_swap_refl, sign_prodCongr_refl_revPerm, mul_one]

/-! ### Modular counterexamples and second supplemental law (`[-1 / n]`, `(-1 / p)`) -/

/-- At `n = 5` (`m = 2`), conjugating `literalDeltaPerm 2` along `finTwoMulHalfEquivNeZero` does
not equal left multiplication by `-1` on `{x : ZMod 5 // x ≠ 0}`, because residue `2` is fixed
rather than mapped to `3`. -/
theorem permCongr_literalDeltaPerm_five_ne_mulLeftNeZeroPerm :
    (finTwoMulHalfEquivNeZero (Nat.odd_iff.mpr rfl : Odd 5)).permCongr (literalDeltaPerm 2) ≠
      mulLeftNeZeroPerm 5 (-1) := by
  intro h
  have h2 := congrArg (fun σ : Equiv.Perm {x : ZMod 5 // x ≠ 0} ↦ (σ ⟨2, by decide⟩ : ZMod 5)) h
  have hsymm :
      (finTwoMulHalfEquivNeZero (Nat.odd_iff.mpr rfl : Odd 5)).symm ⟨2, by decide⟩ =
        rowDeal 2 2 (0, 1) := by
    ext
    rw [val_finTwoMulHalfEquivNeZero_symm_apply, val_rowDeal]
    decide
  rw [Equiv.permCongr_apply, hsymm, literalDeltaPerm_rowDeal, coe_finTwoMulHalfEquivNeZero_apply,
    val_literalModifiedZigzagDeal_zero, coe_mulLeftNeZeroPerm_apply] at h2
  exact absurd h2 (by decide)

/-- Under `finTwoMulHalfEquivNeZero hn`, the permutation `deltaPerm ((n - 1) / 2)` corresponds to
left multiplication by `-1` on `{x : ZMod n // x ≠ 0}`. -/
theorem permCongr_deltaPerm_eq_mulLeftNeZeroPerm_neg_one {n : ℕ} (hn : Odd n) :
    (finTwoMulHalfEquivNeZero hn).permCongr (deltaPerm ((n - 1) / 2)) =
      mulLeftNeZeroPerm n (-1) := by
  have h2m : 2 * ((n - 1) / 2) + 1 = n := by obtain ⟨k, rfl⟩ := hn; omega
  ext y
  obtain ⟨x, rfl⟩ := (finTwoMulHalfEquivNeZero hn).surjective y
  obtain ⟨⟨i, j⟩, rfl⟩ := (rowDeal 2 ((n - 1) / 2)).surjective x
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, deltaPerm_rowDeal,
    coe_finTwoMulHalfEquivNeZero_apply, coe_mulLeftNeZeroPerm_apply, Units.val_neg, Units.val_one,
    neg_one_mul, coe_finTwoMulHalfEquivNeZero_apply]
  apply eq_neg_of_add_eq_zero_left
  rw [← Nat.cast_add]
  rcases fin_two_eq_zero_or_one i with rfl | rfl
  · have hsum : (2 * ((n - 1) / 2) - 1 - j.val + 1) + (j.val + 1) = n := by omega
    rw [val_colRevRowSwapDeal_zero, val_rowDeal, Fin.val_zero, mul_zero, zero_add, hsum,
      ZMod.natCast_self]
  · have hsum : ((n - 1) / 2 - 1 - j.val + 1) + ((n - 1) / 2 + j.val + 1) = n := by omega
    rw [val_colRevRowSwapDeal_one, val_rowDeal, Fin.val_one, mul_one, hsum, ZMod.natCast_self]

/-- **Second supplemental law for Zolotarev's homomorphism**: for every odd `n`, left multiplication
by `-1` modulo `n` has permutation sign `(-1) ^ ((n - 1) / 2)`. -/
theorem zolotarevHom_neg_one {n : ℕ} [NeZero n] (hn : Odd n) :
    zolotarevHom n (-1) = (-1 : ℤˣ) ^ ((n - 1) / 2) := by
  rw [← sign_mulLeftNeZeroPerm, ← permCongr_deltaPerm_eq_mulLeftNeZeroPerm_neg_one hn,
    Equiv.Perm.sign_permCongr, sign_deltaPerm]

/-- At `n = 5` (`m = 2`), `literalDeltaPerm 2` has permutation sign `-1`, whereas
`zolotarevHom 5 (-1) = 1`. -/
theorem sign_literalDeltaPerm_two_ne_zolotarevHom_five :
    Equiv.Perm.sign (literalDeltaPerm 2) ≠ zolotarevHom 5 (-1) := by
  rw [sign_literalDeltaPerm_two, zolotarevHom_neg_one (by decide : Odd 5)]
  decide

/-- **Second supplemental law for the Jacobi symbol (via Zolotarev)**: for every odd natural number
`n`, `jacobiSym (-1) n = (-1) ^ ((n - 1) / 2)`, proved directly from `colRevRowSwapDeal` and the
Frobenius–Zolotarev theorem without appealing to `jacobiSym.at_neg_one`. -/
theorem jacobiSym_neg_one_via_zolotarev {n : ℕ} (hn : Odd n) :
    jacobiSym (-1) n = (-1 : ℤ) ^ ((n - 1) / 2) := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hunit : (-1 : (ZMod n)ˣ) =
      ZMod.unitOfIsCoprime (-1) (IsCoprime.neg_left isCoprime_one_left) := by
    ext
    simp
  have h := coe_zolotarevHom_unitOfIsCoprime_eq_jacobiSym hn
    (IsCoprime.neg_left isCoprime_one_left)
  rw [← hunit, zolotarevHom_neg_one hn, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one] at h
  exact h.symm

/-- **Second supplemental law for the Legendre symbol (via Zolotarev)**: for every odd prime `p`,
`legendreSym p (-1) = (-1) ^ ((p - 1) / 2)`, proved directly from `colRevRowSwapDeal` and
Zolotarev's lemma without appealing to `legendreSym.at_neg_one`. -/
theorem legendreSym_neg_one_via_zolotarev {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p (-1) = (-1 : ℤ) ^ ((p - 1) / 2) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  have hunit : (-1 : (ZMod p)ˣ) =
      ZMod.unitOfIsCoprime (-1) (IsCoprime.neg_left isCoprime_one_left) := by
    ext
    simp
  have h := coe_zolotarevHom_unitOfIsCoprime_prime hp
    (IsCoprime.neg_left isCoprime_one_left)
  rw [← hunit, zolotarevHom_neg_one hp_odd, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one] at h
  exact h.symm

/-! ### Concrete intended-domain benchmarks -/

/-- Concrete benchmark at the odd prime `p = 5` (`m = 2`): `zigzagAlphaPerm 2` is odd (`sign = -1`)
while `deltaPerm 2` is even (`sign = 1`), matching `legendreSym 5 2 = -1` and
`legendreSym 5 (-1) = 1`. -/
theorem supplemental_laws_prime_five :
    Nat.Prime 5 ∧
      Equiv.Perm.sign (zigzagAlphaPerm 2) = -1 ∧
      Equiv.Perm.sign (deltaPerm 2) = 1 ∧
      @legendreSym 5 ⟨by decide⟩ 2 = -1 ∧
      @legendreSym 5 ⟨by decide⟩ (-1) = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · rw [sign_zigzagAlphaPerm]
    decide
  · rw [sign_deltaPerm]
    decide
  · rw [legendreSym_two_via_zolotarev (p := 5) (by decide)]
    norm_num
  · rw [legendreSym_neg_one_via_zolotarev (p := 5) (by decide)]
    norm_num

/-- Concrete benchmark at the odd prime `p = 7` (`m = 3`): `zigzagAlphaPerm 3` is even (`sign = 1`)
while `deltaPerm 3` is odd (`sign = -1`), matching `legendreSym 7 2 = 1` and
`legendreSym 7 (-1) = -1`. -/
theorem supplemental_laws_prime_seven :
    Nat.Prime 7 ∧
      Equiv.Perm.sign (zigzagAlphaPerm 3) = 1 ∧
      Equiv.Perm.sign (deltaPerm 3) = -1 ∧
      @legendreSym 7 ⟨by decide⟩ 2 = 1 ∧
      @legendreSym 7 ⟨by decide⟩ (-1) = -1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · rw [sign_zigzagAlphaPerm]
    decide
  · rw [sign_deltaPerm]
    decide
  · rw [legendreSym_two_via_zolotarev (p := 7) (by decide)]
    norm_num
  · rw [legendreSym_neg_one_via_zolotarev (p := 7) (by decide)]
    norm_num

/-- Concrete benchmark at the composite odd modulus `n = 15` (`¬ Nat.Prime 15`, `m = 7`):
`zigzagAlphaPerm 7` is even (`sign = 1`) and `deltaPerm 7` is odd (`sign = -1`), matching
`zolotarevHom 15 (-1) = -1`, `jacobiSym 2 15 = 1`, and `jacobiSym (-1) 15 = -1`. -/
theorem supplemental_laws_composite_fifteen :
    ¬ Nat.Prime 15 ∧
      Equiv.Perm.sign (zigzagAlphaPerm 7) = 1 ∧
      Equiv.Perm.sign (deltaPerm 7) = -1 ∧
      zolotarevHom 15 (-1) = -1 ∧
      jacobiSym 2 15 = 1 ∧
      jacobiSym (-1) 15 = -1 := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sign_zigzagAlphaPerm]
    decide
  · rw [sign_deltaPerm]
    decide
  · rw [zolotarevHom_neg_one (by decide : Odd 15)]
    decide
  · rw [jacobiSym_two_via_zolotarev (by decide : Odd 15)]
    norm_num
  · rw [jacobiSym_neg_one_via_zolotarev (by decide : Odd 15)]
    norm_num

end Papers.arxiv_2603_00278
