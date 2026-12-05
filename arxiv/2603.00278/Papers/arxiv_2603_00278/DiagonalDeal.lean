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
# Diagonal Card Deals and Quadratic Reciprocity (`arXiv:2603.00278v1`, Sections 2–3)

This module formalizes Section 2 ("The Turn"), Section 3 ("The Prestige"), and Items 2–3 of the
Director's Commentary of Matthew Baker's *Zolotarev's Magical Proof of Quadratic Reciprocity*
(`arXiv:2603.00278v1`,
`Zolotarev_Short_Story_Director_s_Cut.tex`).

When the grid dimensions `m` and `n` are coprime, dealing a deck of `m * n` cards diagonally with
toroidal wrap-around defines a bijection `Papers.arxiv_2603_00278.diagDeal` between
`Fin m × Fin n` and `Fin (m * n)` whose inverse places card `t` at `(t % m, t % n)`. Passing from
the row deal `(R)` to the diagonal deal `(D)` yields `Papers.arxiv_2603_00278.alphaPerm`, and
passing from `(D)` to the column deal `(C)` yields `Papers.arxiv_2603_00278.betaPerm`, factoring
the row-to-column permutation as `betaPerm hmn * alphaPerm hmn = rowToColPerm m n`. Conjugating
`(alphaPerm hmn).symm` into `n` column-wise affine permutations `x ↦ n * x + j` on `ZMod m`
identifies the permutation sign `Equiv.Perm.sign (alphaPerm hmn)` with Zolotarev's
multiplication-sign homomorphism `ZMod.zolotarevHom m` for odd coprime `m` and `n`; transpose
symmetry gives the analogous formula for `betaPerm hmn`, yielding Zolotarev reciprocity, Zolotarev's
lemma, Gauss's Law of Quadratic Reciprocity for distinct odd primes, Frobenius–Zolotarev, and
quadratic reciprocity for the Jacobi symbol without appealing to Mathlib's
`legendreSym.quadratic_reciprocity` or `jacobiSym.quadratic_reciprocity`.

## Main declarations

- `Papers.arxiv_2603_00278.diagPos`, `Papers.arxiv_2603_00278.diagPos_def`,
  `Papers.arxiv_2603_00278.val_fst_diagPos`, `Papers.arxiv_2603_00278.val_snd_diagPos`,
  `Papers.arxiv_2603_00278.diagPos_zero`, `Papers.arxiv_2603_00278.diagPos_step`,
  `Papers.arxiv_2603_00278.diagPos_bijective`: toroidal diagonal coordinate map
  `t ↦ (t % m, t % n)`, its origin and wrap-around step properties, and its bijectivity for coprime
  `m` and `n`.
- `Papers.arxiv_2603_00278.diagDeal`, `Papers.arxiv_2603_00278.diagDeal_def`,
  `Papers.arxiv_2603_00278.diagDeal_symm_apply`, `Papers.arxiv_2603_00278.diagPos_diagDeal`,
  `Papers.arxiv_2603_00278.val_diagDeal_mod_left`,
  `Papers.arxiv_2603_00278.val_diagDeal_mod_right`,
  `Papers.arxiv_2603_00278.eq_diagDeal_iff_mod_eq`,
  `Papers.arxiv_2603_00278.existsUnique_diagDeal_mod`,
  `Papers.arxiv_2603_00278.finCongr_diagDeal_swap`: the diagonal deal `(D)` and its simultaneous
  congruence characterization modulo `m` and `n`.
- `Papers.arxiv_2603_00278.alphaPerm`, `Papers.arxiv_2603_00278.betaPerm`,
  `Papers.arxiv_2603_00278.betaPerm_mul_alphaPerm`,
  `Papers.arxiv_2603_00278.sign_betaPerm_mul_sign_alphaPerm`: the row-to-diagonal permutation
  `α : (R) → (D)`, diagonal-to-column permutation `β : (D) → (C)`, and factorization `β ∘ α = γ`.
- `Papers.arxiv_2603_00278.val_alphaPerm_mod_right`,
  `Papers.arxiv_2603_00278.snd_rowDeal_symm_alphaPerm`,
  `Papers.arxiv_2603_00278.val_alphaPerm_symm`,
  `Papers.arxiv_2603_00278.alphaPerm_symm_diagDeal_mod_and_col`,
  `Papers.arxiv_2603_00278.eq_alphaPerm_symm_diagDeal_iff_col_and_modEq`,
  `Papers.arxiv_2603_00278.existsUnique_col_modEq_alphaPerm_symm`: column preservation of
  `alphaPerm`, explicit formula for `(alphaPerm hmn).symm`, and repaired column-restricted
  characterization.
- `Papers.arxiv_2603_00278.not_forall_alphaPerm_symm_rowDeal_modEq`,
  `Papers.arxiv_2603_00278.not_existsUnique_card_modEq_three_five`: compiling Erratum 1
  counterexamples at `(m, n) = (3, 5)`.
- `Papers.arxiv_2603_00278.sign_alphaPerm`,
  `Papers.arxiv_2603_00278.betaPerm_symm_eq_permCongr`,
  `Papers.arxiv_2603_00278.sign_betaPerm`,
  `Papers.arxiv_2603_00278.zolotarevHom_mul_zolotarevHom_eq_neg_one_pow`: Zolotarev sign
  evaluations of `alphaPerm` and `betaPerm` and the reciprocity law
  `[m / n] * [n / m] = (-1) ^ ((m - 1) * (n - 1) / 4)`.
- `Papers.arxiv_2603_00278.zolotarev_lemma`,
  `Papers.arxiv_2603_00278.zolotarev_lemma_of_pos_of_not_dvd`,
  `Papers.arxiv_2603_00278.legendreSym_mul_legendreSym_via_zolotarev`,
  `Papers.arxiv_2603_00278.frobenius_zolotarev`,
  `Papers.arxiv_2603_00278.jacobiSym_mul_jacobiSym_via_zolotarev`: 1-to-1 recalls of Zolotarev's
  lemma and the Frobenius–Zolotarev theorem, and non-circular proofs of Quadratic Reciprocity for
  the Legendre and Jacobi symbols via card dealing.
- `Papers.arxiv_2603_00278.chineseRemainder_natCast_eq_diagDeal_symm`,
  `Papers.arxiv_2603_00278.chineseRemainder_natCast_diagDeal`,
  `Papers.arxiv_2603_00278.not_isUnit_val_rowToColPerm_three_five_one`,
  `Papers.arxiv_2603_00278.chineseRemainder_ne_rowToColPerm_three_five`: repaired Chinese
  Remainder Theorem bridge for `(diagDeal hmn).symm` and compiling Erratum 2 counterexamples for
  literal `γ = rowToColPerm 3 5`.
- `Papers.arxiv_2603_00278.diagDeal_three_five_examples`,
  `Papers.arxiv_2603_00278.legendreSym_three_seven_mul_via_zolotarev`,
  `Papers.arxiv_2603_00278.jacobiSym_twentySeven_thirtyFive_benchmark`: concrete benchmark
  evaluations on `(3, 5)`, distinct odd primes `(3, 7)`, and composite coprime odd integers
  `(27, 35)`.

## Source correspondence

Corresponds to `arXiv:2603.00278v1`
(`Zolotarev_Short_Story_Director_s_Cut.tex`), Section 2 ("The
Turn", lines 182--262), Section 3 ("The Prestige", lines 263--310), and Director's Commentary
items 2--3 (lines 322--363):
- Lines 191--200 and `\label{fig:Delta}` (diagonal deal `(D)` and `3 × 5` grid):
  `Papers.arxiv_2603_00278.diagPos`, `Papers.arxiv_2603_00278.diagPos_zero`,
  `Papers.arxiv_2603_00278.diagPos_step`, `Papers.arxiv_2603_00278.diagPos_bijective`,
  `Papers.arxiv_2603_00278.diagDeal`, `Papers.arxiv_2603_00278.diagDeal_three_five_examples`.
- Section 2 unnumbered Exercise item 1 (line 223):
  `Papers.arxiv_2603_00278.eq_diagDeal_iff_mod_eq`,
  `Papers.arxiv_2603_00278.existsUnique_diagDeal_mod`.
- Lines 201--203 and 238--246 (`α`, `β`, `β ∘ α = γ`, and `\eqref{eq:signcomposition}`):
  `Papers.arxiv_2603_00278.alphaPerm`, `Papers.arxiv_2603_00278.betaPerm`,
  `Papers.arxiv_2603_00278.betaPerm_mul_alphaPerm`,
  `Papers.arxiv_2603_00278.sign_betaPerm_mul_sign_alphaPerm`.
- Section 2 unnumbered Exercise item 3 (lines 225--229) and commented derivation (lines 334--339):
  `Papers.arxiv_2603_00278.val_alphaPerm_mod_right`,
  `Papers.arxiv_2603_00278.snd_rowDeal_symm_alphaPerm`,
  `Papers.arxiv_2603_00278.val_alphaPerm_symm`,
  `Papers.arxiv_2603_00278.alphaPerm_symm_diagDeal_mod_and_col`,
  `Papers.arxiv_2603_00278.eq_alphaPerm_symm_diagDeal_iff_col_and_modEq`,
  `Papers.arxiv_2603_00278.existsUnique_col_modEq_alphaPerm_symm`, together with Erratum 1
  disproofs `Papers.arxiv_2603_00278.not_forall_alphaPerm_symm_rowDeal_modEq` and
  `Papers.arxiv_2603_00278.not_existsUnique_card_modEq_three_five`.
- `\eqref{eq:alphaformula}` (lines 211--216, 232--235, 340--361):
  `Papers.arxiv_2603_00278.sign_alphaPerm`.
- Lines 238--242 (transpose symmetry for `β`):
  `Papers.arxiv_2603_00278.betaPerm_symm_eq_permCongr`, `Papers.arxiv_2603_00278.sign_betaPerm`.
- `\eqref{eq:signcomposition2}` (lines 249--251):
  `Papers.arxiv_2603_00278.zolotarevHom_mul_zolotarevHom_eq_neg_one_pow`.
- Section 3 Zolotarev's Lemma (`zl*`, lines 279--294): recalled 1-to-1 as
  `Papers.arxiv_2603_00278.zolotarev_lemma` and
  `Papers.arxiv_2603_00278.zolotarev_lemma_of_pos_of_not_dvd` from
  `PaperLib.NumberTheory.LegendreSymbol.Zolotarev`
  (`ZMod.isCycle_mulLeftPerm_of_orderOf_eq`, `ZMod.zolotarevHom_surjective`,
  `ZMod.mem_ker_zolotarevHom_iff_isSquare`, `ZMod.index_ker_zolotarevHom`, and
  `ZMod.coe_zolotarevHom_unitOfCoprime_prime`).
- Section 3 Law of Quadratic Reciprocity (`qr*`, lines 299--309):
  `Papers.arxiv_2603_00278.legendreSym_mul_legendreSym_via_zolotarev`,
  `Papers.arxiv_2603_00278.legendreSym_three_seven_mul_via_zolotarev`.
- Director's Commentary Item 2 (line 329, CRT isomorphism):
  `Papers.arxiv_2603_00278.chineseRemainder_natCast_eq_diagDeal_symm`,
  `Papers.arxiv_2603_00278.chineseRemainder_natCast_diagDeal`, together with Erratum 2 disproofs
  `Papers.arxiv_2603_00278.not_isUnit_val_rowToColPerm_three_five_one` and
  `Papers.arxiv_2603_00278.chineseRemainder_ne_rowToColPerm_three_five`.
- Director's Commentary Item 3 (line 330, Frobenius--Zolotarev and Jacobi reciprocity): recalled
  1-to-1 as `Papers.arxiv_2603_00278.frobenius_zolotarev` from
  `ZMod.coe_zolotarevHom_unitOfCoprime_eq_jacobiSym` (in
  `PaperLib.NumberTheory.LegendreSymbol.Zolotarev`), followed by
  `Papers.arxiv_2603_00278.jacobiSym_mul_jacobiSym_via_zolotarev` and
  `Papers.arxiv_2603_00278.jacobiSym_twentySeven_thirtyFive_benchmark`.

## Formalization Notes

See `README.md#formalization-notes` for full details on Errata 1 and 2 (`arXiv:2603.00278v1`):
1. **Erratum 1 (Section 2, Exercise item 3, line 225)**: The published text writes that "`α⁻¹`
   restricted to column `j` sends the card in row `i` to the unique card congruent to `n i + j`
   modulo `m`." Literally reading "the card in row `i`" as row `i` of `(R)` fails at `(m, n) =
   (3, 5)`, `(i, j) = (0, 1)` (`rowDeal 3 5 (0, 1) = 1` maps under `α⁻¹` to `6 ≡ 0 ≢ 1 (mod 3)`,
   disproved in `Papers.arxiv_2603_00278.not_forall_alphaPerm_symm_rowDeal_modEq`), and uniqueness
   modulo `m` fails on the full deck without restricting to column `j` (`1` and `4` are both
   `≡ 1 (mod 3)`, disproved in `Papers.arxiv_2603_00278.not_existsUnique_card_modEq_three_five`).
   As shown by the paper's commented-out draft on lines 226--227, "row `i`" refers to row `i` of
   `(D)` (`diagDeal hmn (i, j)`), and uniqueness holds within column `j`
   (`Papers.arxiv_2603_00278.eq_alphaPerm_symm_diagDeal_iff_col_and_modEq`,
   `Papers.arxiv_2603_00278.existsUnique_col_modEq_alphaPerm_symm`).
2. **Erratum 2 (Director's Commentary Item 2, line 329)**: The text states that under the
   identification of `{0, ..., m n - 1}` with `ℤ / m n ℤ`, "the map `γ` is just the canonical ring
   isomorphism from `ℤ / m n ℤ` to `ℤ / m ℤ × ℤ / n ℤ` afforded by the Chinese Remainder Theorem."
   In fact it is `(diagDeal hmn).symm` (`t ↦ (t mod m, t mod n)`), not `γ = rowToColPerm m n`, that
   agrees with `ZMod.chineseRemainder`
   (`Papers.arxiv_2603_00278.chineseRemainder_natCast_eq_diagDeal_symm`). At `(m, n) = (3, 5)`,
   `rowToColPerm 3 5` sends `1` to `3`, mapping a unit of `ZMod 15` to a non-unit
   (`Papers.arxiv_2603_00278.not_isUnit_val_rowToColPerm_three_five_one`) and disagreeing with
   `ZMod.chineseRemainder` at `1` under both `(R)` and `(C)` grid coordinates
   (`Papers.arxiv_2603_00278.chineseRemainder_ne_rowToColPerm_three_five`).
-/

public section

namespace Papers.arxiv_2603_00278

open Equiv.Perm ZMod

/-! ### Diagonal deal `(D)` and simultaneous congruence characterization -/

/-- The grid position `(t % m, t % n)` occupied by card `t : Fin (m * n)` in the toroidal diagonal
deal onto an `m × n` grid `Fin m × Fin n`. -/
def diagPos (m n : ℕ) (t : Fin (m * n)) : Fin m × Fin n :=
  (⟨t.val % m, Nat.mod_lt t.val (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt t.isLt))⟩,
   ⟨t.val % n, Nat.mod_lt t.val (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt t.isLt))⟩)

/-- Definitional unfolding of `Papers.arxiv_2603_00278.diagPos`. -/
theorem diagPos_def (m n : ℕ) (t : Fin (m * n)) :
    diagPos m n t =
      (⟨t.val % m, Nat.mod_lt t.val (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt t.isLt))⟩,
       ⟨t.val % n, Nat.mod_lt t.val (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt t.isLt))⟩) := by
  rfl

/-- The row index of card `t` in `diagPos m n` is `t % m`. -/
@[simp, grind =]
theorem val_fst_diagPos (m n : ℕ) (t : Fin (m * n)) :
    (diagPos m n t).1.val = t.val % m := by
  rfl

/-- The column index of card `t` in `diagPos m n` is `t % n`. -/
@[simp, grind =]
theorem val_snd_diagPos (m n : ℕ) (t : Fin (m * n)) :
    (diagPos m n t).2.val = t.val % n := by
  rfl

/-- When `0 < m` and `0 < n`, `diagPos m n` places card `0` at the top-left corner `(0, 0)`. -/
theorem diagPos_zero {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    diagPos m n ⟨0, Nat.mul_pos hm hn⟩ = (⟨0, hm⟩, ⟨0, hn⟩) := by
  ext <;> simp

/-- Advancing from card `t` to card `t + 1` in `diagPos m n` increments the row index modulo `m` and
the column index modulo `n`, wrapping toroidally from bottom to top and right to left. -/
theorem diagPos_step {m n t : ℕ} (ht : t + 1 < m * n) :
    diagPos m n ⟨t + 1, ht⟩ =
      (⟨((diagPos m n ⟨t, Nat.lt_of_succ_lt ht⟩).1.val + 1) % m,
        Nat.mod_lt _ (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt ht))⟩,
       ⟨((diagPos m n ⟨t, Nat.lt_of_succ_lt ht⟩).2.val + 1) % n,
        Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt ht))⟩) := by
  ext <;> simp [Nat.add_mod]

/-- When `m` and `n` are coprime, the diagonal coordinate map `diagPos m n : Fin (m * n) → Fin m ×
Fin n` is bijective. -/
theorem diagPos_bijective {m n : ℕ} (hmn : Nat.Coprime m n) :
    Function.Bijective (diagPos m n) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun t₁ t₂ h ↦ ?_, by simp⟩
  have hm_eq : t₁.val ≡ t₂.val [MOD m] := by
    simpa [Nat.ModEq] using congrArg (fun p : Fin m × Fin n ↦ p.1.val) h
  have hn_eq : t₁.val ≡ t₂.val [MOD n] := by
    simpa [Nat.ModEq] using congrArg (fun p : Fin m × Fin n ↦ p.2.val) h
  have hmul : t₁.val ≡ t₂.val [MOD m * n] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hmn).mp ⟨hm_eq, hn_eq⟩
  apply Fin.ext
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt t₁.isLt, Nat.mod_eq_of_lt t₂.isLt] using hmul

/-- The diagonal deal `(D)` of a deck of `m * n` cards onto an `m × n` grid `Fin m × Fin n` for
coprime `m` and `n`, defined as the inverse equivalence of `diagPos m n`. -/
noncomputable def diagDeal {m n : ℕ} (hmn : Nat.Coprime m n) : Fin m × Fin n ≃ Fin (m * n) :=
  (Equiv.ofBijective (diagPos m n) (diagPos_bijective hmn)).symm

/-- Definitional unfolding of `Papers.arxiv_2603_00278.diagDeal` via `Equiv.ofBijective`. -/
theorem diagDeal_def {m n : ℕ} (hmn : Nat.Coprime m n) :
    diagDeal hmn = (Equiv.ofBijective (diagPos m n) (diagPos_bijective hmn)).symm := by
  rfl

/-- Applying `(diagDeal hmn).symm` to card `t` yields its diagonal position `diagPos m n t`. -/
@[simp, grind =]
theorem diagDeal_symm_apply {m n : ℕ} (hmn : Nat.Coprime m n) (t : Fin (m * n)) :
    (diagDeal hmn).symm t = diagPos m n t := by
  rfl

/-- Evaluating `diagPos m n` on `diagDeal hmn p` recovers the grid position `p`. -/
@[simp, grind =]
theorem diagPos_diagDeal {m n : ℕ} (hmn : Nat.Coprime m n) (p : Fin m × Fin n) :
    diagPos m n (diagDeal hmn p) = p := by
  rw [← diagDeal_symm_apply hmn, Equiv.symm_apply_apply]

/-- The card placed at position `p = (i, j)` by `diagDeal hmn` has residue `i` modulo `m`. -/
@[simp, grind =]
theorem val_diagDeal_mod_left {m n : ℕ} (hmn : Nat.Coprime m n) (p : Fin m × Fin n) :
    (diagDeal hmn p).val % m = p.1.val := by
  rw [← val_fst_diagPos m n, diagPos_diagDeal]

/-- The card placed at position `p = (i, j)` by `diagDeal hmn` has residue `j` modulo `n`. -/
@[simp, grind =]
theorem val_diagDeal_mod_right {m n : ℕ} (hmn : Nat.Coprime m n) (p : Fin m × Fin n) :
    (diagDeal hmn p).val % n = p.2.val := by
  rw [← val_snd_diagPos m n, diagPos_diagDeal]

/-- A card `t : Fin (m * n)` equals the card placed at `p = (i, j)` by `diagDeal hmn` if and only if
`t % m = i` and `t % n = j`. -/
theorem eq_diagDeal_iff_mod_eq {m n : ℕ} (hmn : Nat.Coprime m n)
    (t : Fin (m * n)) (p : Fin m × Fin n) :
    t = diagDeal hmn p ↔ t.val % m = p.1.val ∧ t.val % n = p.2.val := by
  rw [← (diagDeal hmn).symm_apply_eq, diagDeal_symm_apply, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff,
    val_fst_diagPos, val_snd_diagPos]

/-- For coprime `m` and `n` and any grid position `p = (i, j)`, there is a unique card `t : Fin (m *
n)` satisfying `t % m = i` and `t % n = j`, namely `diagDeal hmn p`. -/
theorem existsUnique_diagDeal_mod {m n : ℕ} (hmn : Nat.Coprime m n) (p : Fin m × Fin n) :
    ∃! t : Fin (m * n), t.val % m = p.1.val ∧ t.val % n = p.2.val :=
  ⟨diagDeal hmn p, ⟨val_diagDeal_mod_left hmn p, val_diagDeal_mod_right hmn p⟩,
    fun t ht ↦ (eq_diagDeal_iff_mod_eq hmn t p).mpr ht⟩

/-- Swapping the grid coordinates of `p` and applying `diagDeal hmn.symm` produces the same card
value as `diagDeal hmn p`. -/
theorem finCongr_diagDeal_swap {m n : ℕ} (hmn : Nat.Coprime m n) (p : Fin m × Fin n) :
    finCongr (Nat.mul_comm n m) (diagDeal hmn.symm p.swap) = diagDeal hmn p := by
  rw [eq_diagDeal_iff_mod_eq]
  simp only [finCongr_apply, Fin.val_cast, val_diagDeal_mod_right, val_diagDeal_mod_left,
    Prod.snd_swap, Prod.fst_swap, and_self]

/-! ### Permutations `alphaPerm` and `betaPerm`, column structure, and Erratum 1 -/

/-- The row-to-diagonal permutation `α : (R) → (D)` on `Fin (m * n)` for coprime `m` and `n`,
sending the card placed at `(i, j)` by `rowDeal m n` to the card placed at `(i, j)` by
`diagDeal hmn`. -/
noncomputable def alphaPerm {m n : ℕ} (hmn : Nat.Coprime m n) : Equiv.Perm (Fin (m * n)) :=
  (rowDeal m n).symm.trans (diagDeal hmn)

/-- Definitional unfolding of `Papers.arxiv_2603_00278.alphaPerm` as
`(rowDeal m n).symm.trans (diagDeal hmn)`. -/
theorem alphaPerm_def {m n : ℕ} (hmn : Nat.Coprime m n) :
    alphaPerm hmn = (rowDeal m n).symm.trans (diagDeal hmn) := by
  rfl

/-- `alphaPerm hmn` maps the row-deal card at `p` to the diagonal-deal card at `p`. -/
@[simp, grind =]
theorem alphaPerm_rowDeal {m n : ℕ} (hmn : Nat.Coprime m n) (p : Fin m × Fin n) :
    alphaPerm hmn (rowDeal m n p) = diagDeal hmn p := by
  simp only [alphaPerm_def, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- `(alphaPerm hmn).symm` maps the diagonal-deal card at `p` to the row-deal card at `p`. -/
@[simp, grind =]
theorem alphaPerm_symm_diagDeal {m n : ℕ} (hmn : Nat.Coprime m n) (p : Fin m × Fin n) :
    (alphaPerm hmn).symm (diagDeal hmn p) = rowDeal m n p := by
  simp only [alphaPerm_def, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]

/-- The diagonal-to-column permutation `β : (D) → (C)` on `Fin (m * n)` for coprime `m` and `n`,
sending the card placed at `(i, j)` by `diagDeal hmn` to the card placed at `(i, j)` by
`colDeal m n`. -/
noncomputable def betaPerm {m n : ℕ} (hmn : Nat.Coprime m n) : Equiv.Perm (Fin (m * n)) :=
  (diagDeal hmn).symm.trans (colDeal m n)

/-- Definitional unfolding of `Papers.arxiv_2603_00278.betaPerm` as
`(diagDeal hmn).symm.trans (colDeal m n)`. -/
theorem betaPerm_def {m n : ℕ} (hmn : Nat.Coprime m n) :
    betaPerm hmn = (diagDeal hmn).symm.trans (colDeal m n) := by
  rfl

/-- `betaPerm hmn` maps the diagonal-deal card at `p` to the column-deal card at `p`. -/
@[simp, grind =]
theorem betaPerm_diagDeal {m n : ℕ} (hmn : Nat.Coprime m n) (p : Fin m × Fin n) :
    betaPerm hmn (diagDeal hmn p) = colDeal m n p := by
  simp only [betaPerm_def, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- `(betaPerm hmn).symm` maps the column-deal card at `p` to the diagonal-deal card at `p`. -/
@[simp, grind =]
theorem betaPerm_symm_colDeal {m n : ℕ} (hmn : Nat.Coprime m n) (p : Fin m × Fin n) :
    (betaPerm hmn).symm (colDeal m n p) = diagDeal hmn p := by
  simp only [betaPerm_def, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]

/-- Composing `alphaPerm hmn` followed by `betaPerm hmn` yields `rowToColPerm m n` (`β ∘ α = γ`). -/
theorem betaPerm_mul_alphaPerm {m n : ℕ} (hmn : Nat.Coprime m n) :
    betaPerm hmn * alphaPerm hmn = rowToColPerm m n := by
  ext x
  obtain ⟨p, rfl⟩ := (rowDeal m n).surjective x
  rw [Equiv.Perm.mul_apply, alphaPerm_rowDeal, betaPerm_diagDeal, rowToColPerm_rowDeal]

/-- Multiplicativity of permutation signs across `betaPerm hmn * alphaPerm hmn = rowToColPerm m n`.
-/
theorem sign_betaPerm_mul_sign_alphaPerm {m n : ℕ} (hmn : Nat.Coprime m n) :
    Equiv.Perm.sign (betaPerm hmn) * Equiv.Perm.sign (alphaPerm hmn) =
      Equiv.Perm.sign (rowToColPerm m n) := by
  rw [← Equiv.Perm.sign_mul, betaPerm_mul_alphaPerm]

/-- `alphaPerm hmn` preserves the residue of every card modulo `n`. -/
@[simp, grind =]
theorem val_alphaPerm_mod_right {m n : ℕ} (hmn : Nat.Coprime m n) (x : Fin (m * n)) :
    (alphaPerm hmn x).val % n = x.val % n := by
  rw [alphaPerm_def, Equiv.trans_apply, val_diagDeal_mod_right, val_snd_rowDeal_symm]

/-- `alphaPerm hmn` preserves each individual column of the row deal `rowDeal m n`. -/
@[simp, grind =]
theorem snd_rowDeal_symm_alphaPerm {m n : ℕ} (hmn : Nat.Coprime m n) (x : Fin (m * n)) :
    ((rowDeal m n).symm (alphaPerm hmn x)).2 = ((rowDeal m n).symm x).2 := by
  ext
  rw [val_snd_rowDeal_symm, val_snd_rowDeal_symm, val_alphaPerm_mod_right]

/-- Explicit value formula for `(alphaPerm hmn).symm`: card `t` maps to `n * (t % m) + t % n`. -/
@[simp, grind =]
theorem val_alphaPerm_symm {m n : ℕ} (hmn : Nat.Coprime m n) (t : Fin (m * n)) :
    ((alphaPerm hmn).symm t).val = n * (t.val % m) + t.val % n := by
  rw [alphaPerm_def, Equiv.symm_trans_apply, Equiv.symm_symm, diagDeal_symm_apply, val_rowDeal,
    val_fst_diagPos, val_snd_diagPos]

/-- For every `(i, j) : Fin m × Fin n`, `(alphaPerm hmn).symm` maps the diagonal-deal card
`diagDeal hmn (i, j)` into column `j` of the row deal with value congruent to `n * i + j` modulo
`m`. -/
theorem alphaPerm_symm_diagDeal_mod_and_col {m n : ℕ} (hmn : Nat.Coprime m n)
    (i : Fin m) (j : Fin n) :
    ((rowDeal m n).symm ((alphaPerm hmn).symm (diagDeal hmn (i, j)))).2 = j ∧
      ((alphaPerm hmn).symm (diagDeal hmn (i, j))).val ≡ n * i.val + j.val [MOD m] := by
  rw [alphaPerm_symm_diagDeal, Equiv.symm_apply_apply, val_rowDeal]
  exact ⟨rfl, Nat.ModEq.refl _⟩

/-- Repaired column-restricted characterization of `(alphaPerm hmn).symm`: a card `t : Fin (m * n)`
equals `(alphaPerm hmn).symm (diagDeal hmn (i, j))` if and only if `t` lies in column `j` of `(R)`
and `t ≡ n * i + j [MOD m]`. -/
theorem eq_alphaPerm_symm_diagDeal_iff_col_and_modEq {m n : ℕ} (hmn : Nat.Coprime m n)
    (i : Fin m) (j : Fin n) (t : Fin (m * n)) :
    t = (alphaPerm hmn).symm (diagDeal hmn (i, j)) ↔
      ((rowDeal m n).symm t).2 = j ∧ t.val ≡ n * i.val + j.val [MOD m] := by
  refine ⟨fun ht ↦ ht ▸ alphaPerm_symm_diagDeal_mod_and_col hmn i j, fun ⟨hcol, hmod⟩ ↦ ?_⟩
  rw [alphaPerm_symm_diagDeal]
  have hm_eq : t.val ≡ (rowDeal m n (i, j)).val [MOD m] := by
    rwa [val_rowDeal]
  have hn_eq : t.val ≡ (rowDeal m n (i, j)).val [MOD n] := by
    have htn : t.val % n = j.val := by
      rw [← val_snd_rowDeal_symm m n t, hcol]
    simp only [Nat.ModEq, htn, val_rowDeal, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have hmul : t.val ≡ (rowDeal m n (i, j)).val [MOD m * n] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hmn).mp ⟨hm_eq, hn_eq⟩
  apply Fin.ext
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt t.isLt,
    Nat.mod_eq_of_lt (rowDeal m n (i, j)).isLt] using hmul

/-- Within column `j` of the row deal, there is a unique card congruent to `n * i + j` modulo `m`,
namely `(alphaPerm hmn).symm (diagDeal hmn (i, j))`. -/
theorem existsUnique_col_modEq_alphaPerm_symm {m n : ℕ} (hmn : Nat.Coprime m n)
    (i : Fin m) (j : Fin n) :
    ∃! t : Fin (m * n),
      ((rowDeal m n).symm t).2 = j ∧ t.val ≡ n * i.val + j.val [MOD m] :=
  ⟨(alphaPerm hmn).symm (diagDeal hmn (i, j)),
    alphaPerm_symm_diagDeal_mod_and_col hmn i j,
    fun t ht ↦ (eq_alphaPerm_symm_diagDeal_iff_col_and_modEq hmn i j t).mpr ht⟩

/-- **Erratum 1(a) counterexample**: on a `3 × 5` grid, `(alphaPerm _).symm` does not send the card
`rowDeal 3 5 (i, j)` in row `i` of `(R)` to a card congruent to `5 * i + j` modulo `3`; at `(i, j) =
(0, 1)`, `rowDeal 3 5 (0, 1) = 1` maps to `6 ≡ 0 ≢ 1 [MOD 3]`. -/
theorem not_forall_alphaPerm_symm_rowDeal_modEq :
    ¬ ∀ (i : Fin 3) (j : Fin 5),
      ((alphaPerm (by decide : Nat.Coprime 3 5)).symm (rowDeal 3 5 (i, j))).val ≡
        5 * i.val + j.val [MOD 3] := by
  intro h
  have h01 := h 0 1
  have hr : rowDeal 3 5 (0, 1) = 1 := by
    ext
    rw [val_rowDeal]
    decide
  have ha : (alphaPerm (by decide : Nat.Coprime 3 5)).symm 1 = 6 := by
    ext
    rw [val_alphaPerm_symm]
    decide
  rw [hr, ha] at h01
  exact absurd h01 (by decide)

/-- **Erratum 1(b) counterexample**: on a `3 × 5` deck without restricting to column `j`, a card
congruent to `5 * 0 + 1` modulo `3` is not unique (`1` and `4` are distinct witnesses). -/
theorem not_existsUnique_card_modEq_three_five :
    ¬ ∃! t : Fin (3 * 5), t.val ≡ 5 * 0 + 1 [MOD 3] := by
  rintro ⟨t, _, ht⟩
  have h1 : (1 : Fin (3 * 5)) = t := ht 1 (by decide)
  have h4 : (4 : Fin (3 * 5)) = t := ht 4 (by decide)
  exact absurd (h1.trans h4.symm) (by decide)

/-! ### Zolotarev sign formulas for `alphaPerm` and `betaPerm` -/

/-- For coprime odd natural numbers `m` and `n` (`m ≠ 0`), the permutation sign of `alphaPerm hmn`
equals Zolotarev's multiplication-sign homomorphism `ZMod.zolotarevHom m` evaluated at `n`. -/
theorem sign_alphaPerm {m n : ℕ} [NeZero m] (hm : Odd m) (hn : Odd n) (hmn : Nat.Coprime m n) :
    Equiv.Perm.sign (alphaPerm hmn) = ZMod.zolotarevHom m (ZMod.unitOfCoprime n hmn.symm) := by
  let finZModEquiv : ZMod m ≃ Fin m :=
    { toFun := fun x ↦ ⟨x.val, x.val_lt⟩
      invFun := fun i ↦ (i.val : ZMod m)
      left_inv := fun x ↦ ZMod.natCast_zmod_val x
      right_inv := fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt) }
  let e : ZMod m × Fin n ≃ Fin (m * n) :=
    (finZModEquiv.prodCongr (Equiv.refl (Fin n))).trans (rowDeal m n)
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime n hmn.symm
  let τ : Equiv.Perm (ZMod m × Fin n) :=
    Equiv.prodCongrLeft fun j : Fin n ↦ Equiv.addRight (j.val : ZMod m) * ZMod.mulLeftPerm m u
  have hconj : Equiv.Perm.sign τ = Equiv.Perm.sign (alphaPerm hmn).symm := by
    refine Equiv.Perm.sign_eq_sign_of_equiv τ (alphaPerm hmn).symm e ?_
    rintro ⟨x, j⟩
    apply Fin.ext
    have hx : ZMod.mulLeftPerm m u x + (j.val : ZMod m) = ((n * x.val + j.val : ℕ) : ZMod m) := by
      rw [ZMod.mulLeftPerm_apply, ZMod.coe_unitOfCoprime, Nat.cast_add, Nat.cast_mul,
        ZMod.natCast_zmod_val]
    change (rowDeal m n (finZModEquiv (ZMod.mulLeftPerm m u x + (j.val : ZMod m)), j)).val =
      ((alphaPerm hmn).symm (rowDeal m n (finZModEquiv x, j))).val
    rw [hx, val_rowDeal, val_alphaPerm_symm, val_rowDeal]
    simp only [finZModEquiv, Equiv.coe_fn_mk, ZMod.val_natCast, Nat.mul_add_mod,
      Nat.mod_eq_of_lt j.isLt]
  have hτ : Equiv.Perm.sign τ = ZMod.zolotarevHom m u := by
    rw [Equiv.Perm.sign_prodCongrLeft]
    have hcol : ∀ j : Fin n,
        Equiv.Perm.sign (Equiv.addRight (j.val : ZMod m) * ZMod.mulLeftPerm m u) =
          ZMod.zolotarevHom m u := fun j ↦ by
      rw [Equiv.Perm.sign_mul, ZMod.sign_addRight_of_odd hm, one_mul, ZMod.sign_mulLeftPerm]
    simp_rw [hcol]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rcases Int.units_eq_one_or (ZMod.zolotarevHom m u) with h1 | hneg1
    · rw [h1, one_pow]
    · rw [hneg1, hn.neg_one_pow]
  rw [← Equiv.Perm.sign_inv]
  change Equiv.Perm.sign (alphaPerm hmn).symm = ZMod.zolotarevHom m u
  rw [← hconj, hτ]

/-- Inverting `betaPerm hmn` coincides with conjugating `alphaPerm hmn.symm` along
`finCongr (Nat.mul_comm n m)`. -/
theorem betaPerm_symm_eq_permCongr {m n : ℕ} (hmn : Nat.Coprime m n) :
    (betaPerm hmn).symm = (finCongr (Nat.mul_comm n m)).permCongr (alphaPerm hmn.symm) := by
  ext x
  obtain ⟨p, rfl⟩ := (colDeal m n).surjective x
  rw [betaPerm_symm_colDeal, colDeal_apply_eq_finCongr_rowDeal_swap, Equiv.permCongr_apply,
    Equiv.symm_apply_apply, alphaPerm_rowDeal, finCongr_diagDeal_swap]

/-- For coprime odd natural numbers `m` and `n` (`n ≠ 0`), the permutation sign of `betaPerm hmn`
equals Zolotarev's multiplication-sign homomorphism `ZMod.zolotarevHom n` evaluated at `m`. -/
theorem sign_betaPerm {m n : ℕ} [NeZero n] (hm : Odd m) (hn : Odd n) (hmn : Nat.Coprime m n) :
    Equiv.Perm.sign (betaPerm hmn) = ZMod.zolotarevHom n (ZMod.unitOfCoprime m hmn) := by
  rw [← Equiv.Perm.sign_inv]
  change Equiv.Perm.sign (betaPerm hmn).symm = ZMod.zolotarevHom n (ZMod.unitOfCoprime m hmn)
  rw [betaPerm_symm_eq_permCongr, Equiv.Perm.sign_permCongr, sign_alphaPerm hn hm hmn.symm]

/-- Concrete benchmark on a `3 × 5` grid: `diagDeal` places cards `(0, 1) ↦ 6`, `(1, 0) ↦ 10`,
`(1, 1) ↦ 1`, `(2, 0) ↦ 5`, and `(2, 4) ↦ 14`, and both `alphaPerm` and `betaPerm` have sign `-1`.
-/
theorem diagDeal_three_five_examples :
    diagDeal (by decide : Nat.Coprime 3 5) (0, 1) = 6 ∧
      diagDeal (by decide : Nat.Coprime 3 5) (1, 0) = 10 ∧
      diagDeal (by decide : Nat.Coprime 3 5) (1, 1) = 1 ∧
      diagDeal (by decide : Nat.Coprime 3 5) (2, 0) = 5 ∧
      diagDeal (by decide : Nat.Coprime 3 5) (2, 4) = 14 ∧
      Equiv.Perm.sign (alphaPerm (by decide : Nat.Coprime 3 5)) = -1 ∧
      Equiv.Perm.sign (betaPerm (by decide : Nat.Coprime 3 5)) = -1 := by
  have h35 : Nat.Coprime 3 5 := by decide
  have hd01 : diagDeal h35 (0, 1) = 6 :=
    ((eq_diagDeal_iff_mod_eq h35 6 (0, 1)).mpr (by decide)).symm
  have hd10 : diagDeal h35 (1, 0) = 10 :=
    ((eq_diagDeal_iff_mod_eq h35 10 (1, 0)).mpr (by decide)).symm
  have hd11 : diagDeal h35 (1, 1) = 1 :=
    ((eq_diagDeal_iff_mod_eq h35 1 (1, 1)).mpr (by decide)).symm
  have hd20 : diagDeal h35 (2, 0) = 5 :=
    ((eq_diagDeal_iff_mod_eq h35 5 (2, 0)).mpr (by decide)).symm
  have hd24 : diagDeal h35 (2, 4) = 14 :=
    ((eq_diagDeal_iff_mod_eq h35 14 (2, 4)).mpr (by decide)).symm
  have hsa : Equiv.Perm.sign (alphaPerm h35) = -1 := by
    rw [sign_alphaPerm (by decide) (by decide) h35]
    have hswap :
        ZMod.mulLeftPerm 3 (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 3)) =
          Equiv.swap (1 : ZMod 3) 2 := by
      ext x
      rw [ZMod.mulLeftPerm_apply]
      revert x
      decide
    rw [ZMod.zolotarevHom_apply, hswap, Equiv.Perm.sign_swap (by decide)]
  have hsb : Equiv.Perm.sign (betaPerm h35) = -1 := by
    have hprod := sign_betaPerm_mul_sign_alphaPerm h35
    rw [hsa, rowToColPerm_three_five_examples.2.2.2.2] at hprod
    calc
      Equiv.Perm.sign (betaPerm h35)
        = Equiv.Perm.sign (betaPerm h35) * (-1) * (-1) := by
          rw [mul_assoc, neg_mul_neg, one_mul, mul_one]
      _ = 1 * (-1) := by rw [hprod]
      _ = -1 := one_mul (-1)
  exact ⟨hd01, hd10, hd11, hd20, hd24, hsa, hsb⟩

/-! ### Zolotarev reciprocity, Quadratic Reciprocity, CRT bridge, and Jacobi reciprocity -/

/-- **Zolotarev symbol reciprocity**: for coprime odd nonzero natural numbers `m` and `n`,
`ZMod.zolotarevHom n (m) * ZMod.zolotarevHom m (n) = (-1) ^ ((m - 1) * (n - 1) / 4)`. -/
theorem zolotarevHom_mul_zolotarevHom_eq_neg_one_pow {m n : ℕ} [NeZero m] [NeZero n]
    (hm : Odd m) (hn : Odd n) (hmn : Nat.Coprime m n) :
    ZMod.zolotarevHom n (ZMod.unitOfCoprime m hmn) *
        ZMod.zolotarevHom m (ZMod.unitOfCoprime n hmn.symm) =
      (-1 : ℤˣ) ^ ((m - 1) * (n - 1) / 4) := by
  rw [← sign_betaPerm hm hn hmn, ← sign_alphaPerm hm hn hmn,
    sign_betaPerm_mul_sign_alphaPerm hmn, sign_rowToColPerm_of_odd hm hn]

/-- **Zolotarev's Lemma**: for an odd prime `p` and a natural number `a` coprime to `p`, the
integer value of Zolotarev's multiplication-sign homomorphism `ZMod.zolotarevHom p` at `a` equals
the Legendre symbol `legendreSym p a`. -/
theorem zolotarev_lemma {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a : ℕ} (ha : a.Coprime p) :
    (ZMod.zolotarevHom p (ZMod.unitOfCoprime a ha) : ℤ) = legendreSym p a :=
  ZMod.coe_zolotarevHom_unitOfCoprime_prime hp ha

/-- **Zolotarev's Lemma** (positive integer formulation): for an odd prime `p` and a positive
integer `a` not divisible by `p`, the integer value of Zolotarev's multiplication-sign
homomorphism `ZMod.zolotarevHom p` at `a` equals `legendreSym p a`. -/
theorem zolotarev_lemma_of_pos_of_not_dvd {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a : ℕ} (ha : 0 < a) (hpa : ¬ p ∣ a) :
    (ZMod.zolotarevHom p
        (ZMod.unitOfCoprime a ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpa).symm) : ℤ) =
      legendreSym p a := by
  rcases Nat.exists_eq_succ_of_ne_zero ha.ne' with ⟨k, rfl⟩
  exact ZMod.coe_zolotarevHom_unitOfCoprime_prime hp _

/-- **Law of Quadratic Reciprocity (via Zolotarev's lemma and card dealing)**: for distinct odd
primes `p` and `q`, `legendreSym q p * legendreSym p q = (-1) ^ ((p - 1) * (q - 1) / 4)`. -/
theorem legendreSym_mul_legendreSym_via_zolotarev {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1 : ℤ) ^ ((p - 1) * (q - 1) / 4) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  have hq_odd : Odd q := (Fact.out : q.Prime).odd_of_ne_two hq
  have hpq_cop : Nat.Coprime p q := (Nat.coprime_primes Fact.out Fact.out).mpr hpq
  have h := congrArg ((↑) : ℤˣ → ℤ)
    (zolotarevHom_mul_zolotarevHom_eq_neg_one_pow hp_odd hq_odd hpq_cop)
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    zolotarev_lemma hq hpq_cop, zolotarev_lemma hp hpq_cop.symm] at h
  exact h

/-- **Chinese Remainder Theorem bridge for the diagonal deal**: for coprime `m` and `n` and any card
`t : Fin (m * n)`, `ZMod.chineseRemainder hmn` sends `(t : ZMod (m * n))` to the modular coordinates
of `(diagDeal hmn).symm t`. -/
theorem chineseRemainder_natCast_eq_diagDeal_symm {m n : ℕ} (hmn : Nat.Coprime m n)
    (t : Fin (m * n)) :
    ZMod.chineseRemainder hmn (t.val : ZMod (m * n)) =
      ((((diagDeal hmn).symm t).1.val : ZMod m),
       (((diagDeal hmn).symm t).2.val : ZMod n)) := by
  rw [map_natCast, diagDeal_symm_apply, val_fst_diagPos, val_snd_diagPos, ZMod.natCast_mod,
    ZMod.natCast_mod]
  rfl

/-- Evaluating `ZMod.chineseRemainder hmn` on the diagonal-deal card at grid position `p` recovers
`((p.1 : ZMod m), (p.2 : ZMod n))`. -/
theorem chineseRemainder_natCast_diagDeal {m n : ℕ} (hmn : Nat.Coprime m n) (p : Fin m × Fin n) :
    ZMod.chineseRemainder hmn ((diagDeal hmn p).val : ZMod (m * n)) =
      ((p.1.val : ZMod m), (p.2.val : ZMod n)) := by
  rw [chineseRemainder_natCast_eq_diagDeal_symm, Equiv.symm_apply_apply]

/-- **Erratum 2(a) counterexample**: on a `3 × 5` deck, `rowToColPerm 3 5` sends card `1` (which
represents a unit in `ZMod 15`) to card `3`, whose residue in `ZMod 15` is not a unit. -/
theorem not_isUnit_val_rowToColPerm_three_five_one :
    ¬ IsUnit (((rowToColPerm 3 5 1).val : ℕ) : ZMod (3 * 5)) := by
  rw [rowToColPerm_three_five_examples.2.1]
  rintro ⟨u, hu⟩
  have hmul : u.inv * u.val * (5 : ZMod (3 * 5)) = 5 := by
    rw [u.inv_val, one_mul]
  have hzero : u.val * (5 : ZMod (3 * 5)) = 0 := by
    rw [hu]
    decide
  rw [mul_assoc, hzero, mul_zero] at hmul
  exact absurd hmul (by decide)

/-- **Erratum 2(b) counterexample**: at `(m, n) = (3, 5)` and card `1`, `ZMod.chineseRemainder`
evaluates to `(1, 1)`, disagreeing with the grid coordinates of `rowToColPerm 3 5 1 = 3` under both
the row deal `(R)` (`(0, 3)`) and the column deal `(C)` (`(0, 1)`). -/
theorem chineseRemainder_ne_rowToColPerm_three_five :
    ZMod.chineseRemainder (by decide : Nat.Coprime 3 5) (1 : ZMod (3 * 5)) ≠
        ((((rowDeal 3 5).symm (rowToColPerm 3 5 1)).1.val : ZMod 3),
         (((rowDeal 3 5).symm (rowToColPerm 3 5 1)).2.val : ZMod 5)) ∧
      ZMod.chineseRemainder (by decide : Nat.Coprime 3 5) (1 : ZMod (3 * 5)) ≠
        ((((colDeal 3 5).symm (rowToColPerm 3 5 1)).1.val : ZMod 3),
         (((colDeal 3 5).symm (rowToColPerm 3 5 1)).2.val : ZMod 5)) := by
  rw [rowToColPerm_three_five_examples.2.1, map_one]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrArg Prod.fst h
    rw [Prod.fst_one, val_fst_rowDeal_symm] at h1
    exact absurd h1 (by decide)
  · have h1 := congrArg Prod.fst h
    rw [Prod.fst_one, val_fst_colDeal_symm] at h1
    exact absurd h1 (by decide)

/-- **Frobenius–Zolotarev Theorem**: for coprime odd natural numbers `m` and `n`, the integer value
of Zolotarev's multiplication-sign homomorphism `ZMod.zolotarevHom n` at `m` equals the Jacobi
symbol `jacobiSym m n`. -/
theorem frobenius_zolotarev {m n : ℕ} (hm : Odd m) (hn : Odd n) (hmn : Nat.Coprime m n) :
    haveI : NeZero n := ⟨hn.pos.ne'⟩
    (ZMod.zolotarevHom n (ZMod.unitOfCoprime m hmn) : ℤ) = jacobiSym m n := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  rcases hm with ⟨k, rfl⟩
  exact ZMod.coe_zolotarevHom_unitOfCoprime_eq_jacobiSym hn hmn

/-- **Quadratic Reciprocity for the Jacobi symbol (via Frobenius–Zolotarev and card dealing)**: for
coprime odd natural numbers `m` and `n`,
`jacobiSym m n * jacobiSym n m = (-1) ^ ((m - 1) * (n - 1) / 4)`. -/
theorem jacobiSym_mul_jacobiSym_via_zolotarev {m n : ℕ}
    (hm : Odd m) (hn : Odd n) (hmn : Nat.Coprime m n) :
    jacobiSym m n * jacobiSym n m = (-1 : ℤ) ^ ((m - 1) * (n - 1) / 4) := by
  have : NeZero m := ⟨hm.pos.ne'⟩
  have : NeZero n := ⟨hn.pos.ne'⟩
  have h := congrArg ((↑) : ℤˣ → ℤ)
    (zolotarevHom_mul_zolotarevHom_eq_neg_one_pow hm hn hmn)
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    frobenius_zolotarev hm hn hmn, frobenius_zolotarev hn hm hmn.symm] at h
  exact h

/-- Concrete prime benchmark at `(p, q) = (3, 7)`: both primes are `3 mod 4`, so the product of
their Legendre symbols is `-1`. -/
theorem legendreSym_three_seven_mul_via_zolotarev :
    @legendreSym 7 ⟨by decide⟩ 3 * @legendreSym 3 ⟨by decide⟩ 7 = -1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h := legendreSym_mul_legendreSym_via_zolotarev (p := 3) (q := 7)
    (by decide) (by decide) (by decide)
  norm_num at h
  exact h

/-- Concrete composite odd coprime benchmark at `(m, n) = (27, 35)`: neither `27` nor `35` is prime,
and `jacobiSym 27 35 * jacobiSym 35 27 = -1`. -/
theorem jacobiSym_twentySeven_thirtyFive_benchmark :
    ¬ Nat.Prime 27 ∧ ¬ Nat.Prime 35 ∧ jacobiSym 27 35 * jacobiSym 35 27 = -1 := by
  refine ⟨by decide, by decide, ?_⟩
  have h := jacobiSym_mul_jacobiSym_via_zolotarev (m := 27) (n := 35)
    (by decide) (by decide) (by decide)
  norm_num at h
  exact h

end Papers.arxiv_2603_00278
