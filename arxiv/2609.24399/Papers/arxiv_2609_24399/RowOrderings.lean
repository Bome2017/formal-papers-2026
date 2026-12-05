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
# Row and Column Index Orderings P and N

Row and column index orderings `posRowOrder` (`P`) and `negRowOrder` (`N`) for the Section 2
construction of `H_5(n; 5)` when `4 ∣ n`:
- `posRowOrder`, `negRowOrder`, bundled embeddings `posRowEmb` and `negRowEmb`, the partition
  equivalence `posNegRowEquiv : Fin (n / 2) ⊕ Fin (n / 2) ≃ Fin n`, and unique membership
  `forall_fin_eq_posRowOrder_or_negRowOrder`.
- Off-tridiagonal spacing theorems `posRowOrder_off_three_diags`,
  `posRowOrder_off_three_diags_symm`, `negRowOrder_off_three_diags`, and
  `negRowOrder_off_three_diags_symm` ensuring inserted blocks avoid `{0, 1, -1}` in `Fin n`.

## Main declarations

- `Papers.arxiv_2609_24399.posRowOrder`, `Papers.arxiv_2609_24399.negRowOrder`,
  `Papers.arxiv_2609_24399.posRowEmb`, `Papers.arxiv_2609_24399.negRowEmb`,
  `Papers.arxiv_2609_24399.posNegRowEquiv`,
  `Papers.arxiv_2609_24399.posRowOrder_injective`,
  `Papers.arxiv_2609_24399.negRowOrder_injective`,
  `Papers.arxiv_2609_24399.posRowOrder_ne_negRowOrder`,
  `Papers.arxiv_2609_24399.forall_fin_eq_posRowOrder_or_negRowOrder`.
- `Papers.arxiv_2609_24399.val_sub_posRowOrder_bounds`,
  `Papers.arxiv_2609_24399.val_sub_negRowOrder_bounds`,
  `Papers.arxiv_2609_24399.posRowOrder_off_three_diags`,
  `Papers.arxiv_2609_24399.posRowOrder_off_three_diags_symm`,
  `Papers.arxiv_2609_24399.negRowOrder_off_three_diags`,
  `Papers.arxiv_2609_24399.negRowOrder_off_three_diags_symm`.

## Source correspondence

- `main.tex`, Section 2 (lines 265–271, 361, 411):
  - Lines 265–271: `Papers.arxiv_2609_24399.posRowOrder`,
    `Papers.arxiv_2609_24399.negRowOrder`,
    `Papers.arxiv_2609_24399.posNegRowEquiv`,
    `Papers.arxiv_2609_24399.forall_fin_eq_posRowOrder_or_negRowOrder`.
  - Lines 361, 411: `Papers.arxiv_2609_24399.posRowOrder_off_three_diags`,
    `Papers.arxiv_2609_24399.posRowOrder_off_three_diags_symm`,
    `Papers.arxiv_2609_24399.negRowOrder_off_three_diags`,
    `Papers.arxiv_2609_24399.negRowOrder_off_three_diags_symm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_24399

open HeffterArray
open scoped Finset

/-! ### Row and column index orderings `P` and `N` -/

section RowOrderings

/-- Ordering `P` of the `n / 2` positive main-diagonal row/column indices in `0`-indexed `Fin n`,
mapping `i : Fin (n / 2)` to `i + 1 ∈ {1, ..., n / 2}`. -/
def posRowOrder (n : ℕ) (hn : 4 ≤ n) (i : Fin (n / 2)) : Fin n :=
  ⟨i.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt i.2) (Nat.div_lt_self (by omega) (by decide))⟩

lemma posRowOrder_def (n : ℕ) (hn : 4 ≤ n) (i : Fin (n / 2)) :
    posRowOrder n hn i =
      ⟨i.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt i.2)
        (Nat.div_lt_self (by omega) (by decide))⟩ := rfl

@[simp] lemma val_posRowOrder (n : ℕ) (hn : 4 ≤ n) (i : Fin (n / 2)) :
    (posRowOrder n hn i).1 = i.1 + 1 := rfl

/-- Injectivity of `posRowOrder n hn`. -/
theorem posRowOrder_injective (n : ℕ) (hn : 4 ≤ n) : Function.Injective (posRowOrder n hn) :=
  fun _ _ hij ↦ Fin.ext (by simpa using congrArg Fin.val hij)

/-- Bundled embedding `Fin (n / 2) ↪ Fin n` induced by `posRowOrder`. -/
def posRowEmb (n : ℕ) (hn : 4 ≤ n) : Fin (n / 2) ↪ Fin n :=
  ⟨posRowOrder n hn, posRowOrder_injective n hn⟩

lemma posRowEmb_def (n : ℕ) (hn : 4 ≤ n) :
    posRowEmb n hn = ⟨posRowOrder n hn, posRowOrder_injective n hn⟩ := rfl

@[simp] lemma posRowEmb_apply (n : ℕ) (hn : 4 ≤ n) (i : Fin (n / 2)) :
    posRowEmb n hn i = posRowOrder n hn i := rfl

/-- Ordering `N` of the `n / 2` negative main-diagonal row/column indices in `0`-indexed `Fin n`,
listing `n / 2 + 2, ..., n - 1` followed by `0` and `n / 2 + 1`. -/
def negRowOrder (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) (i : Fin (n / 2)) : Fin n :=
  if hlt : i.1 + 2 < n / 2 then
    ⟨n / 2 + 2 + i.1, by
      calc n / 2 + 2 + i.1 < n / 2 + n / 2 := by omega
        _ = 2 * (n / 2) := (two_mul _).symm
        _ = n := Nat.mul_div_cancel' (dvd_trans ⟨2, rfl⟩ h4)⟩
  else if i.1 + 2 = n / 2 then
    ⟨0, by omega⟩
  else
    ⟨n / 2 + 1, by omega⟩

lemma negRowOrder_def (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) (i : Fin (n / 2)) :
    negRowOrder n hn h4 i =
      if hlt : i.1 + 2 < n / 2 then
        ⟨n / 2 + 2 + i.1, by
          calc n / 2 + 2 + i.1 < n / 2 + n / 2 := by omega
            _ = 2 * (n / 2) := (two_mul _).symm
            _ = n := Nat.mul_div_cancel' (dvd_trans ⟨2, rfl⟩ h4)⟩
      else if i.1 + 2 = n / 2 then ⟨0, by omega⟩
      else ⟨n / 2 + 1, by omega⟩ := rfl

@[simp] lemma val_negRowOrder_of_lt {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) {i : Fin (n / 2)}
    (hi : i.1 + 2 < n / 2) : (negRowOrder n hn h4 i).1 = n / 2 + 2 + i.1 := by
  simp [negRowOrder, hi]

@[simp] lemma val_negRowOrder_of_eq {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) {i : Fin (n / 2)}
    (hi : i.1 + 2 = n / 2) : (negRowOrder n hn h4 i).1 = 0 := by
  simp [negRowOrder, hi]

@[simp] lemma val_negRowOrder_of_last {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) {i : Fin (n / 2)}
    (hi : i.1 + 1 = n / 2) : (negRowOrder n hn h4 i).1 = n / 2 + 1 := by
  have hnot1 : ¬ i.1 + 2 < n / 2 := by omega
  have hnot2 : i.1 + 2 ≠ n / 2 := by omega
  simp [negRowOrder, hnot1, hnot2]

/-- Equivalence `Fin (n / 2) ⊕ Fin (n / 2) ≃ Fin n` given by `Sum.elim posRowOrder negRowOrder`
when `4 ≤ n` and `4 ∣ n`. -/
def posNegRowEquiv (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) : Fin (n / 2) ⊕ Fin (n / 2) ≃ Fin n where
  toFun := Sum.elim (posRowOrder n hn) (negRowOrder n hn h4)
  invFun r :=
    if h0 : r.1 = 0 then Sum.inr ⟨n / 2 - 2, by omega⟩
    else if hle : r.1 ≤ n / 2 then Sum.inl ⟨r.1 - 1, by omega⟩
    else if hmid : r.1 = n / 2 + 1 then Sum.inr ⟨n / 2 - 1, by omega⟩
    else Sum.inr ⟨r.1 - (n / 2 + 2), by
      have h2 : 2 * (n / 2) = n := Nat.mul_div_cancel' (dvd_trans ⟨2, rfl⟩ h4)
      have hr : r.1 < 2 * (n / 2) := h2.symm ▸ r.2
      omega⟩
  left_inv s := by
    rcases s with i | i
    · have hi1 : i.1 + 1 ≠ 0 := by omega
      have hi2 : i.1 + 1 ≤ n / 2 := by omega
      simp only [Sum.elim_inl, val_posRowOrder, hi1, hi2, ↓reduceDIte, Sum.inl.injEq]
      exact Fin.ext (by dsimp only; omega)
    · by_cases hlt : i.1 + 2 < n / 2
      · have hv := val_negRowOrder_of_lt hn h4 hlt
        have hne0 : (negRowOrder n hn h4 i).1 ≠ 0 := by omega
        have hnle : ¬ (negRowOrder n hn h4 i).1 ≤ n / 2 := by omega
        have hnmid : (negRowOrder n hn h4 i).1 ≠ n / 2 + 1 := by omega
        simp only [Sum.elim_inr, hne0, hnle, hnmid, ↓reduceDIte, Sum.inr.injEq]
        exact Fin.ext (by dsimp only; omega)
      · by_cases heq : i.1 + 2 = n / 2
        · have hv := val_negRowOrder_of_eq hn h4 heq
          simp only [Sum.elim_inr, hv, ↓reduceDIte, Sum.inr.injEq]
          exact Fin.ext (by dsimp only; omega)
        · have hlast : i.1 + 1 = n / 2 := by omega
          have hv := val_negRowOrder_of_last hn h4 hlast
          have hne0 : n / 2 + 1 ≠ 0 := by omega
          have hnle : ¬ n / 2 + 1 ≤ n / 2 := by omega
          simp only [Sum.elim_inr, hv, hne0, hnle, ↓reduceDIte, Sum.inr.injEq]
          exact Fin.ext (by dsimp only; omega)
  right_inv r := by
    have h2 : 2 * (n / 2) = n := Nat.mul_div_cancel' (dvd_trans ⟨2, rfl⟩ h4)
    by_cases h0 : r.1 = 0
    · simp only [h0, ↓reduceDIte, Sum.elim_inr]
      exact Fin.ext (by rw [val_negRowOrder_of_eq hn h4 (by dsimp only; omega)]; omega)
    · by_cases hle : r.1 ≤ n / 2
      · simp only [h0, hle, ↓reduceDIte, Sum.elim_inl]
        exact Fin.ext (by simp; omega)
      · by_cases hmid : r.1 = n / 2 + 1
        · have hnle : ¬ n / 2 + 1 ≤ n / 2 := by omega
          simp only [hmid, Nat.add_eq_zero_iff, one_ne_zero, and_false, hnle, ↓reduceDIte,
            Sum.elim_inr]
          exact Fin.ext (by rw [val_negRowOrder_of_last hn h4 (by dsimp only; omega)]; omega)
        · simp only [h0, hle, hmid, ↓reduceDIte, Sum.elim_inr]
          exact Fin.ext (by
            rw [val_negRowOrder_of_lt hn h4 (by dsimp only; omega)]; dsimp only; omega)

lemma posNegRowEquiv_def (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) :
    ⇑(posNegRowEquiv n hn h4) = Sum.elim (posRowOrder n hn) (negRowOrder n hn h4) := rfl

@[simp] lemma posNegRowEquiv_inl (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) (i : Fin (n / 2)) :
    posNegRowEquiv n hn h4 (Sum.inl i) = posRowOrder n hn i := rfl

@[simp] lemma posNegRowEquiv_inr (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) (i : Fin (n / 2)) :
    posNegRowEquiv n hn h4 (Sum.inr i) = negRowOrder n hn h4 i := rfl

@[simp] lemma posNegRowEquiv_symm_posRowOrder (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n)
    (i : Fin (n / 2)) :
    (posNegRowEquiv n hn h4).symm (posRowOrder n hn i) = Sum.inl i :=
  (posNegRowEquiv n hn h4).symm_apply_apply (Sum.inl i)

@[simp] lemma posNegRowEquiv_symm_negRowOrder (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n)
    (i : Fin (n / 2)) :
    (posNegRowEquiv n hn h4).symm (negRowOrder n hn h4 i) = Sum.inr i :=
  (posNegRowEquiv n hn h4).symm_apply_apply (Sum.inr i)

/-- Injectivity of `negRowOrder n hn h4`. -/
theorem negRowOrder_injective (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) :
    Function.Injective (negRowOrder n hn h4) :=
  (posNegRowEquiv n hn h4).injective.comp Sum.inr_injective

/-- Bundled embedding `Fin (n / 2) ↪ Fin n` induced by `negRowOrder`. -/
def negRowEmb (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) : Fin (n / 2) ↪ Fin n :=
  ⟨negRowOrder n hn h4, negRowOrder_injective n hn h4⟩

lemma negRowEmb_def (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) :
    negRowEmb n hn h4 = ⟨negRowOrder n hn h4, negRowOrder_injective n hn h4⟩ := rfl

@[simp] lemma negRowEmb_apply (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) (i : Fin (n / 2)) :
    negRowEmb n hn h4 i = negRowOrder n hn h4 i := rfl

/-- Positive and negative row orderings `posRowOrder` and `negRowOrder` have disjoint images. -/
theorem posRowOrder_ne_negRowOrder (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) (i j : Fin (n / 2)) :
    posRowOrder n hn i ≠ negRowOrder n hn h4 j :=
  fun h ↦ Sum.inl_ne_inr ((posNegRowEquiv n hn h4).injective h)

/-- Every index `r : Fin n` lies uniquely in the image of `posRowOrder` or `negRowOrder` when
`4 ≤ n` and `4 ∣ n`. -/
theorem forall_fin_eq_posRowOrder_or_negRowOrder (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) (r : Fin n) :
    (∃! i : Fin (n / 2), posRowOrder n hn i = r) ∨
      (∃! i : Fin (n / 2), negRowOrder n hn h4 i = r) := by
  obtain ⟨s, hs⟩ := (posNegRowEquiv n hn h4).surjective r
  rcases s with i | i
  · exact Or.inl ⟨i, hs, fun j hj ↦ posRowOrder_injective n hn (hj.trans hs.symm)⟩
  · exact Or.inr ⟨i, hs, fun j hj ↦ negRowOrder_injective n hn h4 (hj.trans hs.symm)⟩

/-! ### Off-diagonal spacing outside `{0, 1, -1}` -/

private lemma notMem_three_diags_of_val_bounds {n : ℕ} [NeZero n] (hn : 4 ≤ n) {d : Fin n}
    (hlo : 2 ≤ d.1) (hhi : d.1 + 2 ≤ n) :
    d ∉ ({0, 1, -1} : Finset (Fin n)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  have h0 : (0 : Fin n).1 = 0 := Fin.val_zero n
  have h1 : (1 : Fin n).1 = 1 := Fin.val_one' n ▸ Nat.mod_eq_of_lt (by omega)
  have hm1 : (-1 : Fin n).1 = n - 1 := by
    rw [Fin.neg_def, h1]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨fun h ↦ by rw [h, h0] at hlo; omega, fun h ↦ by rw [h, h1] at hlo; omega,
    fun h ↦ by rw [h, hm1] at hhi; omega⟩

private lemma symm_notMem_three_diags {n : ℕ} [NeZero n] {a b : Fin n}
    (h : b - a ∉ ({0, 1, -1} : Finset (Fin n))) :
    a - b ∉ ({0, 1, -1} : Finset (Fin n)) := by
  intro hab; apply h; rw [(neg_sub a b).symm]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hab ⊢
  rcases hab with h0 | h1 | hm1
  · exact Or.inl (by simp [h0])
  · exact Or.inr (Or.inr (by simp [h1]))
  · exact Or.inr (Or.inl (by simp [hm1]))

/-- Numerical distance bounds in `Fin n` between `posRowOrder` at `n / 4 + j` and `i` whenever
`16 ≤ n`, `4 ∣ n`, and `|i - j| ≤ 2`. -/
theorem val_sub_posRowOrder_bounds {n : ℕ} {hn : 4 ≤ n} (hn16 : 16 ≤ n) (h4 : 4 ∣ n)
    (i j : Fin (n / 4)) (hij : |((i.1 : ℤ) - (j.1 : ℤ))| ≤ 2) :
    2 ≤ (posRowOrder n hn ⟨n / 4 + j.1, by omega⟩ - posRowOrder n hn ⟨i.1, by omega⟩).1 ∧
      (posRowOrder n hn ⟨n / 4 + j.1, by omega⟩ - posRowOrder n hn ⟨i.1, by omega⟩).1 + 2 ≤ n := by
  have habs := abs_le.mp hij
  have hdvd : 4 * (n / 4) = n := Nat.mul_div_cancel' h4
  have hval : (posRowOrder n hn ⟨n / 4 + j.1, by omega⟩ - posRowOrder n hn ⟨i.1, by omega⟩).1 =
      (n - (i.1 + 1) + (n / 4 + j.1 + 1)) % n := rfl
  have hlt : n - (i.1 + 1) + (n / 4 + j.1 + 1) = n + (n / 4 + j.1 - i.1) := by omega
  rw [hval, hlt, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Numerical distance bounds in `Fin n` between `negRowOrder` at `n / 4 + j` and `i` whenever
`16 ≤ n`, `4 ∣ n`, and `|i - j| ≤ 2`. -/
theorem val_sub_negRowOrder_bounds {n : ℕ} {hn : 4 ≤ n} (hn16 : 16 ≤ n) (h4 : 4 ∣ n)
    (i j : Fin (n / 4)) (hij : |((i.1 : ℤ) - (j.1 : ℤ))| ≤ 2) :
    2 ≤ (negRowOrder n hn h4 ⟨n / 4 + j.1, by omega⟩ - negRowOrder n hn h4 ⟨i.1, by omega⟩).1 ∧
      (negRowOrder n hn h4 ⟨n / 4 + j.1, by omega⟩ -
        negRowOrder n hn h4 ⟨i.1, by omega⟩).1 + 2 ≤ n := by
  have habs := abs_le.mp hij
  have hdvd4 : 4 * (n / 4) = n := Nat.mul_div_cancel' h4
  have hlo : (negRowOrder n hn h4 ⟨i.1, by omega⟩).1 = n / 2 + 2 + i.1 :=
    val_negRowOrder_of_lt hn h4 (by dsimp only; omega)
  have hval : (negRowOrder n hn h4 ⟨n / 4 + j.1, by omega⟩ -
      negRowOrder n hn h4 ⟨i.1, by omega⟩).1 =
        (n - (negRowOrder n hn h4 ⟨i.1, by omega⟩).1 +
          (negRowOrder n hn h4 ⟨n / 4 + j.1, by omega⟩).1) % n := rfl
  rw [hval, hlo]
  by_cases hjlt : (n / 4 + j.1) + 2 < n / 2
  · have hhi : (negRowOrder n hn h4 ⟨n / 4 + j.1, by omega⟩).1 = n / 2 + 2 + (n / 4 + j.1) :=
      val_negRowOrder_of_lt hn h4 hjlt
    have hsum : n - (n / 2 + 2 + i.1) + (n / 2 + 2 + (n / 4 + j.1)) =
        n + (n / 4 + j.1 - i.1) := by omega
    rw [hhi, hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
  · by_cases hjeq : (n / 4 + j.1) + 2 = n / 2
    · have hhi : (negRowOrder n hn h4 ⟨n / 4 + j.1, by omega⟩).1 = 0 :=
        val_negRowOrder_of_eq hn h4 hjeq
      rw [hhi, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; omega
    · have hjlast : (n / 4 + j.1) + 1 = n / 2 := by omega
      have hhi : (negRowOrder n hn h4 ⟨n / 4 + j.1, by omega⟩).1 = n / 2 + 1 :=
        val_negRowOrder_of_last hn h4 hjlast
      rw [hhi, Nat.mod_eq_of_lt (by omega)]; omega

/-- For `16 ≤ n` with `4 ∣ n` and `|i - j| ≤ 2`, the difference between `posRowOrder` at
`n / 4 + j` and `i` avoids `{0, 1, -1}` in `Fin n`. -/
theorem posRowOrder_off_three_diags {n : ℕ} [NeZero n] {hn : 4 ≤ n} (hn16 : 16 ≤ n) (h4 : 4 ∣ n)
    (i j : Fin (n / 4)) (hij : |((i.1 : ℤ) - (j.1 : ℤ))| ≤ 2) :
    posRowOrder n hn ⟨n / 4 + j.1, by omega⟩ - posRowOrder n hn ⟨i.1, by omega⟩ ∉
      ({0, 1, -1} : Finset (Fin n)) :=
  let ⟨hlo, hhi⟩ := val_sub_posRowOrder_bounds hn16 h4 i j hij
  notMem_three_diags_of_val_bounds hn hlo hhi

/-- Symmetric form of `posRowOrder_off_three_diags` for `posRowOrder` at `i` minus `n / 4 + j`. -/
theorem posRowOrder_off_three_diags_symm {n : ℕ} [NeZero n] {hn : 4 ≤ n} (hn16 : 16 ≤ n)
    (h4 : 4 ∣ n) (i j : Fin (n / 4)) (hij : |((i.1 : ℤ) - (j.1 : ℤ))| ≤ 2) :
    posRowOrder n hn ⟨i.1, by omega⟩ - posRowOrder n hn ⟨n / 4 + j.1, by omega⟩ ∉
      ({0, 1, -1} : Finset (Fin n)) :=
  symm_notMem_three_diags (posRowOrder_off_three_diags hn16 h4 i j hij)

/-- For `16 ≤ n` with `4 ∣ n` and `|i - j| ≤ 2`, the difference between `negRowOrder` at
`n / 4 + j` and `i` avoids `{0, 1, -1}` in `Fin n`. -/
theorem negRowOrder_off_three_diags {n : ℕ} [NeZero n] {hn : 4 ≤ n} (hn16 : 16 ≤ n) (h4 : 4 ∣ n)
    (i j : Fin (n / 4)) (hij : |((i.1 : ℤ) - (j.1 : ℤ))| ≤ 2) :
    negRowOrder n hn h4 ⟨n / 4 + j.1, by omega⟩ - negRowOrder n hn h4 ⟨i.1, by omega⟩ ∉
      ({0, 1, -1} : Finset (Fin n)) :=
  let ⟨hlo, hhi⟩ := val_sub_negRowOrder_bounds hn16 h4 i j hij
  notMem_three_diags_of_val_bounds hn hlo hhi

/-- Symmetric form of `negRowOrder_off_three_diags` for `negRowOrder` at `i` minus `n / 4 + j`. -/
theorem negRowOrder_off_three_diags_symm {n : ℕ} [NeZero n] {hn : 4 ≤ n} (hn16 : 16 ≤ n)
    (h4 : 4 ∣ n) (i j : Fin (n / 4)) (hij : |((i.1 : ℤ) - (j.1 : ℤ))| ≤ 2) :
    negRowOrder n hn h4 ⟨i.1, by omega⟩ - negRowOrder n hn h4 ⟨n / 4 + j.1, by omega⟩ ∉
      ({0, 1, -1} : Finset (Fin n)) :=
  symm_notMem_three_diags (negRowOrder_off_three_diags hn16 h4 i j hij)

end RowOrderings

end Papers.arxiv_2609_24399
