module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Mella, "Completing the Existence
   Problem for Integer Relative Heffter Arrays $\mathrm{H}_k(n;k)$", arXiv:2609.24399,
   https://arxiv.org/abs/2609.24399. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HeffterArray.Defs

/-!
# Auxiliary Blocks Q(a), T(a), Block Embedding, and Index Permutation π

Auxiliary combinatorial constructions for building integer relative Heffter arrays `H_5(n; 5)` when
`4 ∣ n` and `16 ≤ n`:
- The main-diagonal index permutation `diagPerm : Equiv.Perm (Fin (n / 2))` (`π`), swapping pairs
  when `n % 8 = 0` and cycling `(0 1 2)` followed by shifted pairs when `n % 8 = 4` and `12 ≤ n`.
- The `2 × 2` block `qBlock` (`Q(a)`), the partially filled `3 × 3` block `tBlock` (`T(a)`), and
  the submatrix embedding `embedBlock` along injective row and column index maps, with complete
  row/column count, row/column sum, support, and cell-disjointness APIs.

## Main declarations

- `Papers.arxiv_2609_24399.diagPerm`, `Papers.arxiv_2609_24399.diagPerm_mod8_even`,
  `Papers.arxiv_2609_24399.diagPerm_mod8_odd`, `Papers.arxiv_2609_24399.diagPerm_fixed_ge`,
  `Papers.arxiv_2609_24399.diagPerm_mod4_zero`,
  `Papers.arxiv_2609_24399.diagPerm_mod4_one`, `Papers.arxiv_2609_24399.diagPerm_mod4_two`,
  `Papers.arxiv_2609_24399.diagPerm_mod4_pair_first`,
  `Papers.arxiv_2609_24399.diagPerm_mod4_pair_second`.
- `Papers.arxiv_2609_24399.qBlock`, `Papers.arxiv_2609_24399.rowCount_qBlock`,
  `Papers.arxiv_2609_24399.colCount_qBlock`, `Papers.arxiv_2609_24399.rowSum_qBlock_zero`,
  `Papers.arxiv_2609_24399.rowSum_qBlock_one`, `Papers.arxiv_2609_24399.colSum_qBlock`,
  `Papers.arxiv_2609_24399.qBlock_pos`, `Papers.arxiv_2609_24399.qBlock_ne_zero`,
  `Papers.arxiv_2609_24399.supportFinset_qBlock`.
- `Papers.arxiv_2609_24399.tBlock`, `Papers.arxiv_2609_24399.rowCount_tBlock`,
  `Papers.arxiv_2609_24399.colCount_tBlock`, `Papers.arxiv_2609_24399.rowSum_tBlock_zero`,
  `Papers.arxiv_2609_24399.rowSum_tBlock_one`, `Papers.arxiv_2609_24399.rowSum_tBlock_two`,
  `Papers.arxiv_2609_24399.colSum_tBlock`, `Papers.arxiv_2609_24399.tBlock_pos`,
  `Papers.arxiv_2609_24399.tBlock_ne_zero`, `Papers.arxiv_2609_24399.supportFinset_tBlock`.
- `Papers.arxiv_2609_24399.embedBlock`, `Papers.arxiv_2609_24399.embedBlock_apply_mem`,
  `Papers.arxiv_2609_24399.embedBlock_eq_none_of_notMem_row`,
  `Papers.arxiv_2609_24399.embedBlock_eq_none_of_notMem_col`,
  `Papers.arxiv_2609_24399.embedBlock_eq_some_iff`,
  `Papers.arxiv_2609_24399.embedBlock_ne_zero`,
  `Papers.arxiv_2609_24399.rowCount_embedBlock_apply`,
  `Papers.arxiv_2609_24399.rowCount_embedBlock_of_notMem`,
  `Papers.arxiv_2609_24399.colCount_embedBlock_apply`,
  `Papers.arxiv_2609_24399.colCount_embedBlock_of_notMem`,
  `Papers.arxiv_2609_24399.rowSum_embedBlock_apply`,
  `Papers.arxiv_2609_24399.rowSum_embedBlock_of_notMem`,
  `Papers.arxiv_2609_24399.colSum_embedBlock_apply`,
  `Papers.arxiv_2609_24399.colSum_embedBlock_of_notMem`,
  `Papers.arxiv_2609_24399.supportFinset_embedBlock`,
  `Papers.arxiv_2609_24399.disjointCells_embedBlock`,
  `Papers.arxiv_2609_24399.disjointCells_of_off_diags_embedBlock`.

## Source correspondence

- `main.tex`, Section 2 (lines 272–287, 313–326):
  - Lines 272–287: `Papers.arxiv_2609_24399.diagPerm` and its forward and inverse evaluation
    theorems.
  - Lines 313–326: `Papers.arxiv_2609_24399.qBlock`, `Papers.arxiv_2609_24399.tBlock`,
    `Papers.arxiv_2609_24399.embedBlock`, and their row/column count, sum, positivity, and
    support identities.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_24399

open HeffterArray
open scoped Finset

/-! ### Diagonal index permutation `π` -/

section DiagPerm

/-- Permutation `π` on `Fin (n / 2)` used to permute main-diagonal absolute values:
- when `n % 8 = 0`, swaps `2 * r` and `2 * r + 1` for `2 * r + 1 < n / 4` and fixes
  `[n / 4, n / 2)`;
- when `n % 8 = 4` and `12 ≤ n`, cycles `0 ↦ 1 ↦ 2 ↦ 0`, swaps `2 * r + 1` and `2 * r + 2` for
  `1 ≤ r` with `2 * r + 2 < n / 4`, and fixes `[n / 4, n / 2)`;
- defaults to `Equiv.refl _` otherwise. -/
def diagPerm (n : ℕ) : Equiv.Perm (Fin (n / 2)) :=
  if h8 : n % 8 = 0 then
    Function.Involutive.toPerm
      (fun i : Fin (n / 2) ↦
        if hlt : i.1 < n / 4 then
          if i.1 % 2 = 0 then ⟨i.1 + 1, by omega⟩ else ⟨i.1 - 1, by omega⟩
        else i)
      fun i ↦ by
        by_cases hlt : i.1 < n / 4
        · by_cases hev : i.1 % 2 = 0
          · have hlt' : i.1 + 1 < n / 4 := by omega
            have hodd : (i.1 + 1) % 2 ≠ 0 := by omega
            simp only [hlt, ↓reduceDIte, hev, ↓reduceIte, hlt', hodd]
            exact Fin.ext (by dsimp only; omega)
          · have hlt' : i.1 - 1 < n / 4 := by omega
            have hev' : (i.1 - 1) % 2 = 0 := by omega
            simp only [hlt, ↓reduceDIte, hev, ↓reduceIte, hlt', hev']
            exact Fin.ext (by dsimp only; omega)
        · simp [hlt]
  else if h4 : n % 8 = 4 ∧ 12 ≤ n then
    (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩) *
      Function.Involutive.toPerm
        (fun i : Fin (n / 2) ↦
          if hlt : 3 ≤ i.1 ∧ i.1 < n / 4 then
            if i.1 % 2 = 1 then ⟨i.1 + 1, by omega⟩ else ⟨i.1 - 1, by omega⟩
          else i)
        fun i ↦ by
          rcases h4 with ⟨h4mod, hn12⟩
          by_cases hlt : 3 ≤ i.1 ∧ i.1 < n / 4
          · by_cases hodd : i.1 % 2 = 1
            · have hlt1 : 3 ≤ i.1 + 1 := by omega
              have hlt2 : i.1 + 1 < n / 4 := by omega
              have hev' : (i.1 + 1) % 2 ≠ 1 := by omega
              simp only [hlt, ↓reduceDIte, hodd, ↓reduceIte, Fin.val_mk, hlt1, hlt2, and_self, hev']
              exact Fin.ext (by dsimp only; omega)
            · have hlt1 : 3 ≤ i.1 - 1 := by omega
              have hlt2 : i.1 - 1 < n / 4 := by omega
              have hodd' : (i.1 - 1) % 2 = 1 := by omega
              simp only [hlt, ↓reduceDIte, hodd, ↓reduceIte, Fin.val_mk, hlt1, hlt2, and_self,
                hodd']
              exact Fin.ext (by dsimp only; omega)
          · simp [hlt]
  else
    Equiv.refl (Fin (n / 2))

@[simp] theorem diagPerm_mod8_even {n r : ℕ} (h8 : n % 8 = 0) (hr : 2 * r + 1 < n / 4)
    (h : 2 * r < n / 2) : diagPerm n ⟨2 * r, h⟩ = ⟨2 * r + 1, by omega⟩ := by
  have hlt : 2 * r < n / 4 := by omega
  have hev : (2 * r) % 2 = 0 := by omega
  simp [diagPerm, h8, Function.Involutive.toPerm, hlt, hev]

@[simp] theorem diagPerm_mod8_odd {n r : ℕ} (h8 : n % 8 = 0) (hr : 2 * r + 1 < n / 4)
    (h : 2 * r + 1 < n / 2) : diagPerm n ⟨2 * r + 1, h⟩ = ⟨2 * r, by omega⟩ := by
  simp [diagPerm, h8, Function.Involutive.toPerm, hr]

@[simp] theorem diagPerm_fixed_ge {n : ℕ} {i : Fin (n / 2)} (hi : n / 4 ≤ i.1) :
    diagPerm n i = i := by
  have hnotlt : ¬ i.1 < n / 4 := by omega
  by_cases h8 : n % 8 = 0
  · simp [diagPerm, h8, Function.Involutive.toPerm, hnotlt]
  · by_cases h4 : n % 8 = 4 ∧ 12 ≤ n
    · have hi0 : i ≠ ⟨0, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      have hi1 : i ≠ ⟨1, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      have hi2 : i ≠ ⟨2, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      simp [diagPerm, h4, Function.Involutive.toPerm, hnotlt, Equiv.swap_apply_of_ne_of_ne,
        hi0, hi1, hi2]
    · simp [diagPerm, h8, h4]

@[simp] theorem diagPerm_mod4_zero {n : ℕ} (h4 : n % 8 = 4) (hn : 12 ≤ n) (h : 0 < n / 2) :
    diagPerm n ⟨0, h⟩ = ⟨1, by omega⟩ := by
  have hc : n % 8 = 4 ∧ 12 ≤ n := ⟨h4, hn⟩
  have hne1 : (⟨0, h⟩ : Fin (n / 2)) ≠ ⟨1, by omega⟩ := by simp
  have hne2 : (⟨0, h⟩ : Fin (n / 2)) ≠ ⟨2, by omega⟩ := by simp
  simp [diagPerm, hc, Function.Involutive.toPerm, Equiv.swap_apply_of_ne_of_ne hne1 hne2]

@[simp] theorem diagPerm_mod4_one {n : ℕ} (h4 : n % 8 = 4) (hn : 12 ≤ n) (h : 1 < n / 2) :
    diagPerm n ⟨1, h⟩ = ⟨2, by omega⟩ := by
  have hc : n % 8 = 4 ∧ 12 ≤ n := ⟨h4, hn⟩
  have hne0 : (⟨2, by omega⟩ : Fin (n / 2)) ≠ ⟨0, by omega⟩ := by simp
  have hne1 : (⟨2, by omega⟩ : Fin (n / 2)) ≠ ⟨1, by omega⟩ := by simp
  simp [diagPerm, hc, Function.Involutive.toPerm, Equiv.swap_apply_of_ne_of_ne hne0 hne1]

@[simp] theorem diagPerm_mod4_two {n : ℕ} (h4 : n % 8 = 4) (hn : 12 ≤ n) (h : 2 < n / 2) :
    diagPerm n ⟨2, h⟩ = ⟨0, by omega⟩ := by
  have hc : n % 8 = 4 ∧ 12 ≤ n := ⟨h4, hn⟩
  simp [diagPerm, hc, Function.Involutive.toPerm]

@[simp] theorem diagPerm_mod4_pair_first {n r : ℕ} (h4 : n % 8 = 4) (hr1 : 1 ≤ r)
    (hr2 : 2 * r + 2 < n / 4) (h : 2 * r + 1 < n / 2) :
    diagPerm n ⟨2 * r + 1, h⟩ = ⟨2 * r + 2, by omega⟩ := by
  have hc : n % 8 = 4 ∧ 12 ≤ n := ⟨h4, by omega⟩
  have h3a : 3 ≤ 2 * r + 1 := by omega
  have h3b : 2 * r + 1 < n / 4 := by omega
  have hodd : (2 * r + 1) % 2 = 1 := by omega
  have hn0 : (⟨2 * r + 2, by omega⟩ : Fin (n / 2)) ≠ ⟨0, by omega⟩ := by simp
  have hn1 : (⟨2 * r + 2, by omega⟩ : Fin (n / 2)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hn2 : (⟨2 * r + 2, by omega⟩ : Fin (n / 2)) ≠ ⟨2, by omega⟩ := by
    simp [Fin.ext_iff]; omega
  simp [diagPerm, hc, Function.Involutive.toPerm, h3a, h3b, hodd,
    Equiv.swap_apply_of_ne_of_ne, hn0, hn1, hn2]

@[simp] theorem diagPerm_mod4_pair_second {n r : ℕ} (h4 : n % 8 = 4) (hr1 : 1 ≤ r)
    (hr2 : 2 * r + 2 < n / 4) (h : 2 * r + 2 < n / 2) :
    diagPerm n ⟨2 * r + 2, h⟩ = ⟨2 * r + 1, by omega⟩ := by
  have hc : n % 8 = 4 ∧ 12 ≤ n := ⟨h4, by omega⟩
  have h3a : 3 ≤ 2 * r + 2 := by omega
  have hn0 : (⟨2 * r + 1, by omega⟩ : Fin (n / 2)) ≠ ⟨0, by omega⟩ := by simp
  have hn1 : (⟨2 * r + 1, by omega⟩ : Fin (n / 2)) ≠ ⟨1, by omega⟩ := by
    simp [Fin.ext_iff]; omega
  have hn2 : (⟨2 * r + 1, by omega⟩ : Fin (n / 2)) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  simp [diagPerm, hc, Function.Involutive.toPerm, h3a, hr2, Equiv.swap_apply_of_ne_of_ne,
    hn0, hn1, hn2]

@[simp] theorem diagPerm_symm_mod8 {n : ℕ} (h8 : n % 8 = 0) :
    (diagPerm n).symm = diagPerm n := by
  ext i; simp [diagPerm, h8, Function.Involutive.toPerm]

@[simp] theorem diagPerm_symm_fixed_ge {n : ℕ} {i : Fin (n / 2)} (hi : n / 4 ≤ i.1) :
    (diagPerm n).symm i = i :=
  (diagPerm n).symm_apply_eq.mpr (diagPerm_fixed_ge hi).symm

@[simp] theorem diagPerm_symm_mod4_zero {n : ℕ} (h4 : n % 8 = 4) (hn : 12 ≤ n) (h : 0 < n / 2) :
    (diagPerm n).symm ⟨0, h⟩ = ⟨2, by omega⟩ :=
  (diagPerm n).symm_apply_eq.mpr (diagPerm_mod4_two h4 hn (by omega)).symm

@[simp] theorem diagPerm_symm_mod4_one {n : ℕ} (h4 : n % 8 = 4) (hn : 12 ≤ n) (h : 1 < n / 2) :
    (diagPerm n).symm ⟨1, h⟩ = ⟨0, by omega⟩ :=
  (diagPerm n).symm_apply_eq.mpr (diagPerm_mod4_zero h4 hn (by omega)).symm

@[simp] theorem diagPerm_symm_mod4_two {n : ℕ} (h4 : n % 8 = 4) (hn : 12 ≤ n) (h : 2 < n / 2) :
    (diagPerm n).symm ⟨2, h⟩ = ⟨1, by omega⟩ :=
  (diagPerm n).symm_apply_eq.mpr (diagPerm_mod4_one h4 hn (by omega)).symm

@[simp] theorem diagPerm_symm_mod4_pair_first {n r : ℕ} (h4 : n % 8 = 4) (hr1 : 1 ≤ r)
    (hr2 : 2 * r + 2 < n / 4) (h : 2 * r + 1 < n / 2) :
    (diagPerm n).symm ⟨2 * r + 1, h⟩ = ⟨2 * r + 2, by omega⟩ :=
  (diagPerm n).symm_apply_eq.mpr (diagPerm_mod4_pair_second h4 hr1 hr2 (by omega)).symm

@[simp] theorem diagPerm_symm_mod4_pair_second {n r : ℕ} (h4 : n % 8 = 4) (hr1 : 1 ≤ r)
    (hr2 : 2 * r + 2 < n / 4) (h : 2 * r + 2 < n / 2) :
    (diagPerm n).symm ⟨2 * r + 2, h⟩ = ⟨2 * r + 1, by omega⟩ :=
  (diagPerm n).symm_apply_eq.mpr (diagPerm_mod4_pair_first h4 hr1 hr2 (by omega)).symm

end DiagPerm

/-! ### Auxiliary blocks `Q(a)` and `T(a)` -/

section Blocks

private lemma univ_fin_two : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
private lemma univ_fin_three : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide

private lemma sum_fin_two (f : Fin 2 → ℤ) : ∑ i : Fin 2, f i = f 0 + f 1 := by
  rw [univ_fin_two]; simp

private lemma sum_fin_three (f : Fin 3 → ℤ) : ∑ i : Fin 3, f i = f 0 + f 1 + f 2 := by
  rw [univ_fin_three]; simp [← add_assoc]

/-- Auxiliary `2 × 2` block `Q(a)` with entries `4n + 2 - a`, `a + 1` in row `0` and
`a`, `4n + 1 - a` in row `1`. -/
def qBlock (n a : ℕ) : Fin 2 → Fin 2 → Option ℤ
  | 0, 0 => some (4 * (n : ℤ) + 2 - (a : ℤ))
  | 0, 1 => some ((a : ℤ) + 1)
  | 1, 0 => some (a : ℤ)
  | 1, 1 => some (4 * (n : ℤ) + 1 - (a : ℤ))

@[simp] lemma qBlock_zero_zero (n a : ℕ) : qBlock n a 0 0 = some (4 * (n : ℤ) + 2 - (a : ℤ)) := rfl
@[simp] lemma qBlock_zero_one (n a : ℕ) : qBlock n a 0 1 = some ((a : ℤ) + 1) := rfl
@[simp] lemma qBlock_one_zero (n a : ℕ) : qBlock n a 1 0 = some (a : ℤ) := rfl
@[simp] lemma qBlock_one_one (n a : ℕ) : qBlock n a 1 1 = some (4 * (n : ℤ) + 1 - (a : ℤ)) := rfl

@[simp] theorem rowCount_qBlock (n a : ℕ) (i : Fin 2) : rowCount (qBlock n a) i = 2 := by
  rw [rowCount_def, univ_fin_two]
  fin_cases i <;> simp [Finset.filter_insert, Finset.filter_singleton]

@[simp] theorem colCount_qBlock (n a : ℕ) (j : Fin 2) : colCount (qBlock n a) j = 2 := by
  rw [colCount_def, univ_fin_two]
  fin_cases j <;> simp [Finset.filter_insert, Finset.filter_singleton]

@[simp] theorem rowSum_qBlock_zero (n a : ℕ) : rowSum (qBlock n a) 0 = 4 * (n : ℤ) + 3 := by
  rw [rowSum_def, sum_fin_two, qBlock_zero_zero, qBlock_zero_one]
  dsimp only [Option.getD_some]; omega

@[simp] theorem rowSum_qBlock_one (n a : ℕ) : rowSum (qBlock n a) 1 = 4 * (n : ℤ) + 1 := by
  rw [rowSum_def, sum_fin_two, qBlock_one_zero, qBlock_one_one]
  dsimp only [Option.getD_some]; omega

@[simp] theorem colSum_qBlock (n a : ℕ) (j : Fin 2) : colSum (qBlock n a) j = 4 * (n : ℤ) + 2 := by
  rw [colSum_def, sum_fin_two]
  fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, qBlock_zero_zero, qBlock_one_zero, qBlock_zero_one,
      qBlock_one_one, Option.getD_some]; omega)

/-- Every filled entry of `qBlock n a` is strictly positive when `1 ≤ a` and `a + 1 ≤ 4 * n`. -/
theorem qBlock_pos {n a : ℕ} (ha1 : 1 ≤ a) (ha2 : a + 1 ≤ 4 * n)
    {i j : Fin 2} {z : ℤ} (hz : qBlock n a i j = some z) : 0 < z := by
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, qBlock_zero_zero, qBlock_zero_one, qBlock_one_zero,
      qBlock_one_one, Option.some.injEq] at hz; omega)

/-- Every filled entry of `qBlock n a` is nonzero when `1 ≤ a` and `a + 1 ≤ 4 * n`. -/
theorem qBlock_ne_zero {n a : ℕ} (ha1 : 1 ≤ a) (ha2 : a + 1 ≤ 4 * n)
    {i j : Fin 2} {z : ℤ} (hz : qBlock n a i j = some z) : z ≠ 0 :=
  (qBlock_pos ha1 ha2 hz).ne'

/-- Support finset of `qBlock n a` equals `{a, a + 1, 4 * n + 1 - a, 4 * n + 2 - a}` when
`a + 1 ≤ 4 * n`. -/
theorem supportFinset_qBlock {n a : ℕ} (ha : a + 1 ≤ 4 * n) :
    supportFinset (qBlock n a) = {a, a + 1, 4 * n + 1 - a, 4 * n + 2 - a} := by
  ext m
  simp only [mem_supportFinset, Fin.exists_fin_two, qBlock_zero_zero, qBlock_zero_one,
    qBlock_one_zero, qBlock_one_one, Option.some.injEq, exists_eq_left', Finset.mem_insert,
    Finset.mem_singleton]
  have h1 : (4 * (n : ℤ) + 2 - (a : ℤ)).natAbs = 4 * n + 2 - a := by omega
  have h2 : ((a : ℤ) + 1).natAbs = a + 1 := by omega
  have h3 : (a : ℤ).natAbs = a := Int.natAbs_natCast a
  have h4 : (4 * (n : ℤ) + 1 - (a : ℤ)).natAbs = 4 * n + 1 - a := by omega
  rw [h1, h2, h3, h4]; tauto

/-- Auxiliary `3 × 3` partially filled block `T(a)` with two filled cells in every row and column,
row sums `(4n + 3, 4n + 3, 4n)`, and column sums `(4n + 2, 4n + 2, 4n + 2)`. -/
def tBlock (n a : ℕ) : Fin 3 → Fin 3 → Option ℤ
  | 0, 0 => some (4 * (n : ℤ) + 2 - (a : ℤ))
  | 0, 1 => some ((a : ℤ) + 1)
  | 0, 2 => none
  | 1, 0 => none
  | 1, 1 => some (4 * (n : ℤ) + 1 - (a : ℤ))
  | 1, 2 => some ((a : ℤ) + 2)
  | 2, 0 => some (a : ℤ)
  | 2, 1 => none
  | 2, 2 => some (4 * (n : ℤ) - (a : ℤ))

@[simp] lemma tBlock_zero_zero (n a : ℕ) : tBlock n a 0 0 = some (4 * (n : ℤ) + 2 - (a : ℤ)) := rfl
@[simp] lemma tBlock_zero_one (n a : ℕ) : tBlock n a 0 1 = some ((a : ℤ) + 1) := rfl
@[simp] lemma tBlock_zero_two (n a : ℕ) : tBlock n a 0 2 = none := rfl
@[simp] lemma tBlock_one_zero (n a : ℕ) : tBlock n a 1 0 = none := rfl
@[simp] lemma tBlock_one_one (n a : ℕ) : tBlock n a 1 1 = some (4 * (n : ℤ) + 1 - (a : ℤ)) := rfl
@[simp] lemma tBlock_one_two (n a : ℕ) : tBlock n a 1 2 = some ((a : ℤ) + 2) := rfl
@[simp] lemma tBlock_two_zero (n a : ℕ) : tBlock n a 2 0 = some (a : ℤ) := rfl
@[simp] lemma tBlock_two_one (n a : ℕ) : tBlock n a 2 1 = none := rfl
@[simp] lemma tBlock_two_two (n a : ℕ) : tBlock n a 2 2 = some (4 * (n : ℤ) - (a : ℤ)) := rfl

@[simp] theorem rowCount_tBlock (n a : ℕ) (i : Fin 3) : rowCount (tBlock n a) i = 2 := by
  rw [rowCount_def, univ_fin_three]
  fin_cases i <;> simp [Finset.filter_insert, Finset.filter_singleton]

@[simp] theorem colCount_tBlock (n a : ℕ) (j : Fin 3) : colCount (tBlock n a) j = 2 := by
  rw [colCount_def, univ_fin_three]
  fin_cases j <;> simp [Finset.filter_insert, Finset.filter_singleton]

@[simp] theorem rowSum_tBlock_zero (n a : ℕ) : rowSum (tBlock n a) 0 = 4 * (n : ℤ) + 3 := by
  rw [rowSum_def, sum_fin_three, tBlock_zero_zero, tBlock_zero_one, tBlock_zero_two]
  dsimp only [Option.getD_some, Option.getD_none]; omega

@[simp] theorem rowSum_tBlock_one (n a : ℕ) : rowSum (tBlock n a) 1 = 4 * (n : ℤ) + 3 := by
  rw [rowSum_def, sum_fin_three, tBlock_one_zero, tBlock_one_one, tBlock_one_two]
  dsimp only [Option.getD_some, Option.getD_none]; omega

@[simp] theorem rowSum_tBlock_two (n a : ℕ) : rowSum (tBlock n a) 2 = 4 * (n : ℤ) := by
  rw [rowSum_def, sum_fin_three, tBlock_two_zero, tBlock_two_one, tBlock_two_two]
  dsimp only [Option.getD_some, Option.getD_none]; omega

@[simp] theorem colSum_tBlock (n a : ℕ) (j : Fin 3) : colSum (tBlock n a) j = 4 * (n : ℤ) + 2 := by
  rw [colSum_def, sum_fin_three]
  fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, tBlock_zero_zero, tBlock_one_zero,
      tBlock_two_zero, tBlock_zero_one, tBlock_one_one, tBlock_two_one, tBlock_zero_two,
      tBlock_one_two, tBlock_two_two, Option.getD_some, Option.getD_none]; omega)

/-- Every filled entry of `tBlock n a` is strictly positive when `1 ≤ a` and `a + 2 ≤ 4 * n`. -/
theorem tBlock_pos {n a : ℕ} (ha1 : 1 ≤ a) (ha2 : a + 2 ≤ 4 * n)
    {i j : Fin 3} {z : ℤ} (hz : tBlock n a i j = some z) : 0 < z := by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, tBlock_zero_zero, tBlock_zero_one,
      tBlock_zero_two, tBlock_one_zero, tBlock_one_one, tBlock_one_two, tBlock_two_zero,
      tBlock_two_one, tBlock_two_two, Option.some.injEq, reduceCtorEq] at hz <;> omega

/-- Every filled entry of `tBlock n a` is nonzero when `1 ≤ a` and `a + 2 ≤ 4 * n`. -/
theorem tBlock_ne_zero {n a : ℕ} (ha1 : 1 ≤ a) (ha2 : a + 2 ≤ 4 * n)
    {i j : Fin 3} {z : ℤ} (hz : tBlock n a i j = some z) : z ≠ 0 :=
  (tBlock_pos ha1 ha2 hz).ne'

/-- Support finset of `tBlock n a` equals
`{a, a + 1, a + 2, 4 * n - a, 4 * n + 1 - a, 4 * n + 2 - a}` when `a + 2 ≤ 4 * n`. -/
theorem supportFinset_tBlock {n a : ℕ} (ha : a + 2 ≤ 4 * n) :
    supportFinset (tBlock n a) =
      {a, a + 1, a + 2, 4 * n - a, 4 * n + 1 - a, 4 * n + 2 - a} := by
  ext m
  simp only [mem_supportFinset, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, tBlock_zero_zero, tBlock_zero_one,
    tBlock_zero_two, tBlock_one_zero, tBlock_one_one, tBlock_one_two, tBlock_two_zero,
    tBlock_two_one, tBlock_two_two, Option.some.injEq, reduceCtorEq, false_and, exists_false,
    exists_eq_left', Finset.mem_insert, Finset.mem_singleton]
  have h1 : (4 * (n : ℤ) + 2 - (a : ℤ)).natAbs = 4 * n + 2 - a := by omega
  have h2 : ((a : ℤ) + 1).natAbs = a + 1 := by omega
  have h3 : (4 * (n : ℤ) + 1 - (a : ℤ)).natAbs = 4 * n + 1 - a := by omega
  have h4 : ((a : ℤ) + 2).natAbs = a + 2 := by omega
  have h5 : (a : ℤ).natAbs = a := Int.natAbs_natCast a
  have h6 : (4 * (n : ℤ) - (a : ℤ)).natAbs = 4 * n - a := by omega
  rw [h1, h2, h3, h4, h5, h6]; tauto

end Blocks

/-! ### Submatrix block embedding `embedBlock` -/

section EmbedBlock

/-- Embeds an `m × m` partial integer block `blk` into an `n × n` partial array at the cells
`(rows i, cols j)`, filling all cells outside `Set.range rows × Set.range cols` with `none`. -/
def embedBlock {m n : ℕ} (rows cols : Fin m ↪ Fin n) (blk : Fin m → Fin m → Option ℤ) :
    Fin n → Fin n → Option ℤ :=
  fun r c ↦
    match (List.finRange m).find? (fun i ↦ rows i == r),
          (List.finRange m).find? (fun j ↦ cols j == c) with
    | some i, some j => blk i j
    | _, _ => none

lemma embedBlock_def {m n : ℕ} (rows cols : Fin m ↪ Fin n) (blk : Fin m → Fin m → Option ℤ) :
    embedBlock rows cols blk = fun r c ↦
      match (List.finRange m).find? (fun i ↦ rows i == r),
            (List.finRange m).find? (fun j ↦ cols j == c) with
      | some i, some j => blk i j
      | _, _ => none := rfl

private lemma find_finRange_emb_apply {m n : ℕ} (f : Fin m ↪ Fin n) (i : Fin m) :
    (List.finRange m).find? (fun k ↦ f k == f i) = some i := by
  cases h : (List.finRange m).find? (fun k ↦ f k == f i) with
  | none =>
    have hnone := List.find?_eq_none.mp h i (List.mem_finRange i)
    simp at hnone
  | some j =>
    have hj := List.find?_some h
    simp only [beq_iff_eq] at hj
    exact congrArg some (f.injective hj)

private lemma find_finRange_emb_notMem {m n : ℕ} (f : Fin m ↪ Fin n) {x : Fin n}
    (hx : x ∉ Set.range f) :
    (List.finRange m).find? (fun k ↦ f k == x) = none := by
  refine List.find?_eq_none.mpr fun k _ ↦ ?_
  simp only [beq_iff_eq]; rintro rfl; exact hx ⟨k, rfl⟩

@[simp] theorem embedBlock_apply_mem {m n : ℕ} (rows cols : Fin m ↪ Fin n)
    (blk : Fin m → Fin m → Option ℤ) (i j : Fin m) :
    embedBlock rows cols blk (rows i) (cols j) = blk i j := by
  simp only [embedBlock, find_finRange_emb_apply]

/-- `embedBlock` evaluates to `none` on any row outside `Set.range rows`. -/
theorem embedBlock_eq_none_of_notMem_row {m n : ℕ} (rows cols : Fin m ↪ Fin n)
    (blk : Fin m → Fin m → Option ℤ) {r : Fin n} (hr : r ∉ Set.range rows) (c : Fin n) :
    embedBlock rows cols blk r c = none := by
  simp only [embedBlock, find_finRange_emb_notMem rows hr]

/-- `embedBlock` evaluates to `none` on any column outside `Set.range cols`. -/
theorem embedBlock_eq_none_of_notMem_col {m n : ℕ} (rows cols : Fin m ↪ Fin n)
    (blk : Fin m → Fin m → Option ℤ) (r : Fin n) {c : Fin n} (hc : c ∉ Set.range cols) :
    embedBlock rows cols blk r c = none := by
  simp only [embedBlock, find_finRange_emb_notMem cols hc]
  cases (List.finRange m).find? (fun i ↦ rows i == r) <;> rfl

/-- Characterization of filled entries of `embedBlock`. -/
theorem embedBlock_eq_some_iff {m n : ℕ} (rows cols : Fin m ↪ Fin n)
    (blk : Fin m → Fin m → Option ℤ) {r c : Fin n} {z : ℤ} :
    embedBlock rows cols blk r c = some z ↔
      ∃ i j : Fin m, rows i = r ∧ cols j = c ∧ blk i j = some z := by
  constructor
  · intro h
    by_cases hr : r ∈ Set.range rows
    · by_cases hc : c ∈ Set.range cols
      · rcases hr with ⟨i, rfl⟩; rcases hc with ⟨j, rfl⟩
        rw [embedBlock_apply_mem] at h; exact ⟨i, j, rfl, rfl, h⟩
      · rw [embedBlock_eq_none_of_notMem_col rows cols blk r hc] at h; cases h
    · rw [embedBlock_eq_none_of_notMem_row rows cols blk hr c] at h; cases h
  · rintro ⟨i, j, rfl, rfl, hij⟩; rwa [embedBlock_apply_mem]

/-- Nonzero-entry preservation under `embedBlock`. -/
theorem embedBlock_ne_zero {m n : ℕ} (rows cols : Fin m ↪ Fin n)
    {blk : Fin m → Fin m → Option ℤ} (hblk : ∀ i j z, blk i j = some z → z ≠ 0)
    {r c : Fin n} {z : ℤ} (h : embedBlock rows cols blk r c = some z) : z ≠ 0 := by
  obtain ⟨i, j, -, -, hij⟩ := (embedBlock_eq_some_iff rows cols blk).mp h
  exact hblk i j z hij

@[simp] theorem transposeArray_embedBlock {m n : ℕ} (rows cols : Fin m ↪ Fin n)
    (blk : Fin m → Fin m → Option ℤ) :
    transposeArray (embedBlock rows cols blk) = embedBlock cols rows (transposeArray blk) := by
  ext r c; simp only [transposeArray_apply, embedBlock]
  cases (List.finRange m).find? (fun i ↦ rows i == c) <;>
    cases (List.finRange m).find? (fun j ↦ cols j == r) <;> rfl

@[simp] theorem negArray_embedBlock {m n : ℕ} (rows cols : Fin m ↪ Fin n)
    (blk : Fin m → Fin m → Option ℤ) :
    negArray (embedBlock rows cols blk) = embedBlock rows cols (negArray blk) := by
  ext r c; simp only [negArray_apply, embedBlock]
  cases (List.finRange m).find? (fun i ↦ rows i == r) <;>
    cases (List.finRange m).find? (fun j ↦ cols j == c) <;> simp

@[simp] theorem rowCount_embedBlock_apply {m n : ℕ} (rows cols : Fin m ↪ Fin n)
    (blk : Fin m → Fin m → Option ℤ) (i : Fin m) :
    rowCount (embedBlock rows cols blk) (rows i) = rowCount blk i := by
  rw [rowCount_def, rowCount_def]
  have hfilter : (Finset.univ.filter fun c ↦ (embedBlock rows cols blk (rows i) c).isSome) =
      (Finset.univ.filter fun j ↦ (blk i j).isSome).map cols := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hc; by_contra hnot
      have hcnot : c ∉ Set.range cols := by
        rintro ⟨j, rfl⟩; rw [embedBlock_apply_mem] at hc; exact hnot ⟨j, hc, rfl⟩
      rw [embedBlock_eq_none_of_notMem_col rows cols blk (rows i) hcnot] at hc; simp at hc
    · rintro ⟨j, hj, rfl⟩; rwa [embedBlock_apply_mem]
  rw [hfilter, Finset.card_map]

/-- `rowCount` of `embedBlock` vanishes outside `Set.range rows`. -/
theorem rowCount_embedBlock_of_notMem {m n : ℕ} (rows cols : Fin m ↪ Fin n)
    (blk : Fin m → Fin m → Option ℤ) {r : Fin n} (hr : r ∉ Set.range rows) :
    rowCount (embedBlock rows cols blk) r = 0 := by
  rw [rowCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _; simp [embedBlock_eq_none_of_notMem_row rows cols blk hr c]

@[simp] theorem colCount_embedBlock_apply {m n : ℕ} (rows cols : Fin m ↪ Fin n)
    (blk : Fin m → Fin m → Option ℤ) (j : Fin m) :
    colCount (embedBlock rows cols blk) (cols j) = colCount blk j := by
  rw [← rowCount_transposeArray, transposeArray_embedBlock, rowCount_embedBlock_apply,
    rowCount_transposeArray]

/-- `colCount` of `embedBlock` vanishes outside `Set.range cols`. -/
theorem colCount_embedBlock_of_notMem {m n : ℕ} (rows cols : Fin m ↪ Fin n)
    (blk : Fin m → Fin m → Option ℤ) {c : Fin n} (hc : c ∉ Set.range cols) :
    colCount (embedBlock rows cols blk) c = 0 := by
  rw [← rowCount_transposeArray, transposeArray_embedBlock]
  exact rowCount_embedBlock_of_notMem cols rows (transposeArray blk) hc

@[simp] theorem rowSum_embedBlock_apply {m n : ℕ} (rows cols : Fin m ↪ Fin n)
    (blk : Fin m → Fin m → Option ℤ) (i : Fin m) :
    rowSum (embedBlock rows cols blk) (rows i) = rowSum blk i := by
  rw [rowSum_def, rowSum_def, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map cols))]
  · simp only [Finset.sum_map, embedBlock_apply_mem]
  · intro c _ hc
    have hnot : c ∉ Set.range cols :=
      fun ⟨j, hj⟩ ↦ hc (hj ▸ Finset.mem_map_of_mem cols (Finset.mem_univ j))
    rw [embedBlock_eq_none_of_notMem_col rows cols blk (rows i) hnot]; rfl

/-- `rowSum` of `embedBlock` vanishes outside `Set.range rows`. -/
theorem rowSum_embedBlock_of_notMem {m n : ℕ} (rows cols : Fin m ↪ Fin n)
    (blk : Fin m → Fin m → Option ℤ) {r : Fin n} (hr : r ∉ Set.range rows) :
    rowSum (embedBlock rows cols blk) r = 0 := by
  rw [rowSum_def]
  exact Finset.sum_eq_zero fun c _ ↦ by
    rw [embedBlock_eq_none_of_notMem_row rows cols blk hr c]; rfl

@[simp] theorem colSum_embedBlock_apply {m n : ℕ} (rows cols : Fin m ↪ Fin n)
    (blk : Fin m → Fin m → Option ℤ) (j : Fin m) :
    colSum (embedBlock rows cols blk) (cols j) = colSum blk j := by
  rw [← rowSum_transposeArray, transposeArray_embedBlock, rowSum_embedBlock_apply,
    rowSum_transposeArray]

/-- `colSum` of `embedBlock` vanishes outside `Set.range cols`. -/
theorem colSum_embedBlock_of_notMem {m n : ℕ} (rows cols : Fin m ↪ Fin n)
    (blk : Fin m → Fin m → Option ℤ) {c : Fin n} (hc : c ∉ Set.range cols) :
    colSum (embedBlock rows cols blk) c = 0 := by
  rw [← rowSum_transposeArray, transposeArray_embedBlock]
  exact rowSum_embedBlock_of_notMem cols rows (transposeArray blk) hc

@[simp] theorem supportFinset_embedBlock {m n : ℕ} (rows cols : Fin m ↪ Fin n)
    (blk : Fin m → Fin m → Option ℤ) :
    supportFinset (embedBlock rows cols blk) = supportFinset blk := by
  ext k; simp only [mem_supportFinset, embedBlock_eq_some_iff]
  exact ⟨fun ⟨_, _, z, ⟨i, j, rfl, rfl, hij⟩, hk⟩ ↦ ⟨i, j, z, hij, hk⟩,
    fun ⟨i, j, z, hij, hk⟩ ↦ ⟨rows i, cols j, z, ⟨i, j, rfl, rfl, hij⟩, hk⟩⟩

/-- Two embedded blocks have disjoint filled cells whenever either their row index ranges are
disjoint or their column index ranges are disjoint. -/
theorem disjointCells_embedBlock {m₁ m₂ n : ℕ}
    (rows₁ cols₁ : Fin m₁ ↪ Fin n) (blk₁ : Fin m₁ → Fin m₁ → Option ℤ)
    (rows₂ cols₂ : Fin m₂ ↪ Fin n) (blk₂ : Fin m₂ → Fin m₂ → Option ℤ)
    (h : Disjoint (Set.range rows₁) (Set.range rows₂) ∨
      Disjoint (Set.range cols₁) (Set.range cols₂)) :
    DisjointCells (embedBlock rows₁ cols₁ blk₁) (embedBlock rows₂ cols₂ blk₂) := by
  rw [disjointCells_iff]; intro r c
  rcases h with hrow | hcol
  · by_cases hr₁ : r ∈ Set.range rows₁
    · exact Or.inr (embedBlock_eq_none_of_notMem_row rows₂ cols₂ blk₂
        (Set.disjoint_left.mp hrow hr₁) c)
    · exact Or.inl (embedBlock_eq_none_of_notMem_row rows₁ cols₁ blk₁ hr₁ c)
  · by_cases hc₁ : c ∈ Set.range cols₁
    · exact Or.inr (embedBlock_eq_none_of_notMem_col rows₂ cols₂ blk₂ r
        (Set.disjoint_left.mp hcol hc₁))
    · exact Or.inl (embedBlock_eq_none_of_notMem_col rows₁ cols₁ blk₁ r hc₁)

/-- An array `B` whose filled cells lie on diagonal offsets in `S` is cell-disjoint from any
`embedBlock rows cols blk` whose index differences `cols j - rows i` avoid `S`. -/
theorem disjointCells_of_off_diags_embedBlock {m n : ℕ} {B : Fin n → Fin n → Option ℤ}
    {S : Finset (Fin n)} (hB : ∀ r c z, B r c = some z → c - r ∈ S)
    (rows cols : Fin m ↪ Fin n) (blk : Fin m → Fin m → Option ℤ)
    (hoff : ∀ i j : Fin m, cols j - rows i ∉ S) :
    DisjointCells B (embedBlock rows cols blk) := by
  rw [disjointCells_iff]; intro r c
  cases hb : B r c with
  | none => exact Or.inl rfl
  | some z =>
    refine Or.inr ?_
    cases he : embedBlock rows cols blk r c with
    | none => rfl
    | some w =>
      obtain ⟨i, j, rfl, rfl, -⟩ := (embedBlock_eq_some_iff rows cols blk).mp he
      exact False.elim (hoff i j (hB (rows i) (cols j) z hb))

end EmbedBlock

end Papers.arxiv_2609_24399
