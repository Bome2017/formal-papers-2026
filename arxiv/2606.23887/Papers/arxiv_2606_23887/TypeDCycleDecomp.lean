module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin T. Luu, "Weyl orbit particles",
   arXiv:2606.23887, https://arxiv.org/abs/2606.23887, DOI:
   https://doi.org/10.1088/1751-8121/ae02cd. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23887.TypeDSignedPerm

import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Disjoint Cycle Decomposition $\sigma = \sigma_1 \sigma_2$, Order $2n$, and Orbit Sizes

This module establishes the signed-permutation cycle decomposition $\sigma = \sigma_1 \sigma_2$
of the representative $\sigma = \sigma_+ \sigma_-$ of $D_{2n}(a_{n-1})$ ($n \ge 2$), proves
$\sigma^n = -1$ and $\mathrm{ord}(\sigma) = 2n$, and shows every $\langle \sigma \rangle$-orbit
of roots has trivial stabilizer and cardinality $2n$ from Lemma `\ref{orbit-lemma}` of
Martin T. Luu, *Weyl orbit particles* (`arXiv:2606.23887`, `JPA-Toda-mathematics-revised.tex`).

## Main declarations

* `Papers.arxiv_2606_23887.typeDCycle1`, `Papers.arxiv_2606_23887.typeDCycle2`:
  the two commuting signed $n$-cycles $\sigma_1$ (on `< n`) and $\sigma_2$ (on `≥ n`).
* `Papers.arxiv_2606_23887.typeDCycle1Equiv`, `Papers.arxiv_2606_23887.typeDCycle2Equiv`:
  explicit relabellings conjugating `stdSignedCycle n` to the two blocks of $\sigma_1 \sigma_2$.
* `Papers.arxiv_2606_23887.weylGroupToPerm_typeDSigma_eq`: disjoint cycle decomposition
  $\sigma = \sigma_1 \sigma_2$ in `SignedPerm (2 * n)`.
* `Papers.arxiv_2606_23887.typeDSigma_pow_n_smul`,
  `Papers.arxiv_2606_23887.orderOf_typeDSigma`,
  `Papers.arxiv_2606_23887.stabilizer_typeDSigma_eq_bot`,
  `Papers.arxiv_2606_23887.natCard_orbit_typeDSigma`,
  `Papers.arxiv_2606_23887.card_orbit_typeDSigma`: proof that $\sigma^n = -1$,
  $\mathrm{ord}(\sigma) = 2n$, and every root orbit has size $2n$.

## Source correspondence

* `\label{orbit-lemma}` (`JPA-Toda-mathematics-revised.tex:371-399`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2606_23887

open TauCeti TauCeti.DynkinType RootPairing

private abbrev eVec {m : ℕ} (k : Fin m) : Fin m → ℤ := Pi.single k 1

/-! ### 1. Signed $n$-Cycles $\sigma_1$ and $\sigma_2$ -/

section SignedCycles

private def cycle1Fun (n : ℕ) (hn : 2 ≤ n) (i : Fin (2 * n)) : Fin (2 * n) :=
  if hi : i.val < n then
    if i.val = 0 then ⟨1, by omega⟩
    else if i.val % 2 = 1 then
      if i.val + 2 < n then ⟨i.val + 2, by omega⟩
      else if i.val + 1 < n then ⟨i.val + 1, by omega⟩
      else ⟨i.val - 1, by omega⟩
    else ⟨i.val - 2, by omega⟩
  else i

private def cycle1Inv (n : ℕ) (hn : 2 ≤ n) (i : Fin (2 * n)) : Fin (2 * n) :=
  if hi : i.val < n then
    if i.val = 1 then ⟨0, by omega⟩
    else if i.val % 2 = 1 then ⟨i.val - 2, by omega⟩
    else if i.val + 2 < n then ⟨i.val + 2, by omega⟩
    else if i.val + 1 < n then ⟨i.val + 1, by omega⟩
    else ⟨i.val - 1, by omega⟩
  else i

private lemma cycle1Fun_val (n : ℕ) (hn : 2 ≤ n) (i : Fin (2 * n)) :
    (cycle1Fun n hn i).val =
      if i.val < n then
        if i.val = 0 then 1
        else if i.val % 2 = 1 then
          if i.val + 2 < n then i.val + 2
          else if i.val + 1 < n then i.val + 1
          else i.val - 1
        else i.val - 2
      else i.val := by
  dsimp only [cycle1Fun]
  split_ifs <;> rfl

private lemma cycle1Inv_val (n : ℕ) (hn : 2 ≤ n) (i : Fin (2 * n)) :
    (cycle1Inv n hn i).val =
      if i.val < n then
        if i.val = 1 then 0
        else if i.val % 2 = 1 then i.val - 2
        else if i.val + 2 < n then i.val + 2
        else if i.val + 1 < n then i.val + 1
        else i.val - 1
      else i.val := by
  dsimp only [cycle1Inv]
  split_ifs <;> rfl

private lemma cycle1Fun_lt {n : ℕ} (hn : 2 ≤ n) {i : Fin (2 * n)} (hi : i.val < n) :
    (cycle1Fun n hn i).val < n := by
  rw [cycle1Fun_val]
  simp only [hi, ↓reduceIte]
  split_ifs <;> omega

private lemma cycle1Inv_lt {n : ℕ} (hn : 2 ≤ n) {i : Fin (2 * n)} (hi : i.val < n) :
    (cycle1Inv n hn i).val < n := by
  dsimp only [cycle1Inv]
  simp only [hi, ↓reduceDIte]
  split_ifs <;> dsimp only <;> omega

private lemma cycle1Inv_cycle1Fun (n : ℕ) (hn : 2 ≤ n) (i : Fin (2 * n)) :
    cycle1Inv n hn (cycle1Fun n hn i) = i := by
  ext
  by_cases hi : i.val < n
  · have hfun : ∀ x : Fin (2 * n), x = cycle1Fun n hn i →
        (cycle1Inv n hn x).val = i.val := by
      rintro x hx
      have hxlt : x.val < n := hx ▸ cycle1Fun_lt hn hi
      have hxv : x.val = (cycle1Fun n hn i).val := congrArg Fin.val hx
      dsimp only [cycle1Fun] at hxv
      simp only [hi, ↓reduceDIte] at hxv
      dsimp only [cycle1Inv]
      simp only [hxlt, ↓reduceDIte]
      split_ifs at hxv ⊢ <;> dsimp only at hxv ⊢ <;> omega
    exact hfun _ rfl
  · dsimp only [cycle1Fun, cycle1Inv]
    simp only [hi, ↓reduceDIte]

private lemma cycle1Fun_cycle1Inv (n : ℕ) (hn : 2 ≤ n) (i : Fin (2 * n)) :
    cycle1Fun n hn (cycle1Inv n hn i) = i := by
  ext
  by_cases hi : i.val < n
  · have hfun : ∀ x : Fin (2 * n), x = cycle1Inv n hn i →
        (cycle1Fun n hn x).val = i.val := by
      rintro x hx
      have hxlt : x.val < n := hx ▸ cycle1Inv_lt hn hi
      have hxv : x.val = (cycle1Inv n hn i).val := congrArg Fin.val hx
      dsimp only [cycle1Inv] at hxv
      simp only [hi, ↓reduceDIte] at hxv
      dsimp only [cycle1Fun]
      simp only [hxlt, ↓reduceDIte]
      split_ifs at hxv ⊢ <;> dsimp only at hxv ⊢ <;> omega
    exact hfun _ rfl
  · dsimp only [cycle1Fun, cycle1Inv]
    simp only [hi, ↓reduceDIte]

/-- The first signed `n`-cycle `\sigma_1` in `SignedPerm (2 * n)` acting on `< n` and fixing `≥ n`
(`JPA-Toda-mathematics-revised.tex:375,380`). -/
def typeDCycle1 (n : ℕ) (hn : 2 ≤ n) : SignedPerm (2 * n) where
  perm :=
    { toFun := cycle1Fun n hn
      invFun := cycle1Inv n hn
      left_inv := cycle1Inv_cycle1Fun n hn
      right_inv := cycle1Fun_cycle1Inv n hn }
  sign := fun i ↦
    i.val < n ∧ i.val = if n % 2 = 0 then n - 1 else n - 2

private lemma typeDCycle1_perm_apply (n : ℕ) (hn : 2 ≤ n) (i : Fin (2 * n)) :
    (typeDCycle1 n hn).perm i = cycle1Fun n hn i := rfl

private lemma typeDCycle1_perm_symm_apply (n : ℕ) (hn : 2 ≤ n) (i : Fin (2 * n)) :
    (typeDCycle1 n hn).perm⁻¹ i = cycle1Inv n hn i := rfl

/-- The second signed `n`-cycle `\sigma_2` in `SignedPerm (2 * n)` acting on `≥ n` and fixing
`< n` (`JPA-Toda-mathematics-revised.tex:376,381`). On `n + j`, its underlying permutation is the
shift of `(typeDCycle1 n hn).perm` for even `n`, and of `(typeDCycle1 n hn).perm⁻¹` for odd
`n`. -/
def typeDCycle2 (n : ℕ) (hn : 2 ≤ n) : SignedPerm (2 * n) where
  perm :=
    { toFun := fun i ↦
        if hi : n ≤ i.val then
          if n % 2 = 0 then
            ⟨n + ((typeDCycle1 n hn).perm ⟨i.val - n, by omega⟩).val, by
              have hsub : (⟨i.val - n, by omega⟩ : Fin (2 * n)).val < n := by dsimp; omega
              have hlt := cycle1Fun_lt hn hsub
              change n + (cycle1Fun n hn ⟨i.val - n, by omega⟩).val < 2 * n
              omega⟩
          else
            ⟨n + ((typeDCycle1 n hn).perm⁻¹ ⟨i.val - n, by omega⟩).val, by
              have hsub : (⟨i.val - n, by omega⟩ : Fin (2 * n)).val < n := by dsimp; omega
              have hlt := cycle1Inv_lt hn hsub
              change n + (cycle1Inv n hn ⟨i.val - n, by omega⟩).val < 2 * n
              omega⟩
        else i
      invFun := fun i ↦
        if hi : n ≤ i.val then
          if n % 2 = 0 then
            ⟨n + ((typeDCycle1 n hn).perm⁻¹ ⟨i.val - n, by omega⟩).val, by
              have hsub : (⟨i.val - n, by omega⟩ : Fin (2 * n)).val < n := by dsimp; omega
              have hlt := cycle1Inv_lt hn hsub
              change n + (cycle1Inv n hn ⟨i.val - n, by omega⟩).val < 2 * n
              omega⟩
          else
            ⟨n + ((typeDCycle1 n hn).perm ⟨i.val - n, by omega⟩).val, by
              have hsub : (⟨i.val - n, by omega⟩ : Fin (2 * n)).val < n := by dsimp; omega
              have hlt := cycle1Fun_lt hn hsub
              change n + (cycle1Fun n hn ⟨i.val - n, by omega⟩).val < 2 * n
              omega⟩
        else i
      left_inv := fun i ↦ by
        ext; dsimp only
        by_cases h1 : n ≤ i.val
        · by_cases hp : n % 2 = 0
          · simp only [h1, hp, ↓reduceDIte, ↓reduceIte]
            have h2 : n ≤ n + ((typeDCycle1 n hn).perm ⟨i.val - n, by omega⟩).val := by omega
            simp only [h2, ↓reduceDIte]
            have hsub : (⟨n + ((typeDCycle1 n hn).perm ⟨i.val - n, by omega⟩).val - n,
                  by omega⟩ : Fin (2 * n)) =
                (typeDCycle1 n hn).perm ⟨i.val - n, by omega⟩ :=
              Fin.ext (by simp)
            rw [hsub, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
            dsimp only; omega
          · simp only [h1, hp, ↓reduceDIte, ↓reduceIte]
            have h2 : n ≤ n + ((typeDCycle1 n hn).perm⁻¹ ⟨i.val - n, by omega⟩).val := by omega
            simp only [h2, ↓reduceDIte]
            have hsub : (⟨n + ((typeDCycle1 n hn).perm⁻¹ ⟨i.val - n, by omega⟩).val - n,
                  by omega⟩ : Fin (2 * n)) =
                (typeDCycle1 n hn).perm⁻¹ ⟨i.val - n, by omega⟩ :=
              Fin.ext (by simp)
            rw [hsub, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
            dsimp only; omega
        · simp only [h1, ↓reduceDIte]
      right_inv := fun i ↦ by
        ext; dsimp only
        by_cases h1 : n ≤ i.val
        · by_cases hp : n % 2 = 0
          · simp only [h1, hp, ↓reduceDIte, ↓reduceIte]
            have h2 : n ≤ n + ((typeDCycle1 n hn).perm⁻¹ ⟨i.val - n, by omega⟩).val := by omega
            simp only [h2, ↓reduceDIte]
            have hsub : (⟨n + ((typeDCycle1 n hn).perm⁻¹ ⟨i.val - n, by omega⟩).val - n,
                  by omega⟩ : Fin (2 * n)) =
                (typeDCycle1 n hn).perm⁻¹ ⟨i.val - n, by omega⟩ :=
              Fin.ext (by simp)
            rw [hsub, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
            dsimp only; omega
          · simp only [h1, hp, ↓reduceDIte, ↓reduceIte]
            have h2 : n ≤ n + ((typeDCycle1 n hn).perm ⟨i.val - n, by omega⟩).val := by omega
            simp only [h2, ↓reduceDIte]
            have hsub : (⟨n + ((typeDCycle1 n hn).perm ⟨i.val - n, by omega⟩).val - n,
                  by omega⟩ : Fin (2 * n)) =
                (typeDCycle1 n hn).perm ⟨i.val - n, by omega⟩ :=
              Fin.ext (by simp)
            rw [hsub, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
            dsimp only; omega
        · simp only [h1, ↓reduceDIte] }
  sign := fun i ↦
    n ≤ i.val ∧ i.val = if n % 2 = 0 then n else n + 1

theorem typeDCycle1_acts_lt (n : ℕ) (hn : 2 ≤ n) {k : Fin (2 * n)} (hk : k.val < n) :
    ((typeDCycle1 n hn).perm k).val < n :=
  cycle1Fun_lt hn hk

theorem typeDCycle1_fixes_ge (n : ℕ) (hn : 2 ≤ n) {k : Fin (2 * n)} (hk : n ≤ k.val) :
    (typeDCycle1 n hn).perm k = k ∧ (typeDCycle1 n hn).sign k = false := by
  have hnot : ¬ k.val < n := by omega
  refine ⟨Fin.ext ?_, ?_⟩
  · rw [typeDCycle1_perm_apply, cycle1Fun]; simp [hnot]
  · simp [typeDCycle1, hnot]

theorem typeDCycle2_fixes_lt (n : ℕ) (hn : 2 ≤ n) {k : Fin (2 * n)} (hk : k.val < n) :
    (typeDCycle2 n hn).perm k = k ∧ (typeDCycle2 n hn).sign k = false := by
  have hnot : ¬ n ≤ k.val := by omega
  refine ⟨Fin.ext ?_, ?_⟩
  · dsimp only [typeDCycle2, Equiv.coe_fn_mk]; simp [hnot]
  · simp [typeDCycle2, hnot]

theorem typeDCycle2_acts_ge (n : ℕ) (hn : 2 ≤ n) {k : Fin (2 * n)} (hk : n ≤ k.val) :
    n ≤ ((typeDCycle2 n hn).perm k).val := by
  dsimp only [typeDCycle2, Equiv.coe_fn_mk]
  simp only [hk, ↓reduceDIte]
  split_ifs <;> dsimp only <;> omega

theorem commute_typeDCycle1_typeDCycle2 (n : ℕ) (hn : 2 ≤ n) :
    Commute (typeDCycle1 n hn) (typeDCycle2 n hn) := by
  refine SignedPerm.ext (Equiv.Perm.ext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
    by_cases hk : k.val < n
  · simp only [SignedPerm.mul_perm, Equiv.Perm.mul_apply,
      (typeDCycle2_fixes_lt n hn hk).1,
      (typeDCycle2_fixes_lt n hn (typeDCycle1_acts_lt n hn hk)).1]
  · have hge : n ≤ k.val := by omega
    simp only [SignedPerm.mul_perm, Equiv.Perm.mul_apply,
      (typeDCycle1_fixes_ge n hn hge).1,
      (typeDCycle1_fixes_ge n hn (typeDCycle2_acts_ge n hn hge)).1]
  · rw [SignedPerm.mul_sign, SignedPerm.mul_sign, (typeDCycle2_fixes_lt n hn hk).1,
      (typeDCycle2_fixes_lt n hn hk).2,
      (typeDCycle2_fixes_lt n hn (typeDCycle1_acts_lt n hn hk)).2,
      Bool.xor_false, Bool.false_xor]
  · have hge : n ≤ k.val := by omega
    rw [SignedPerm.mul_sign, SignedPerm.mul_sign, (typeDCycle1_fixes_ge n hn hge).1,
      (typeDCycle1_fixes_ge n hn hge).2,
      (typeDCycle1_fixes_ge n hn (typeDCycle2_acts_ge n hn hge)).2,
      Bool.xor_false, Bool.false_xor]

/-- Relabelling equivalence `Fin n ≃ Fin n` conjugating `stdSignedCycle n` to the left block of
`typeDCycle1 n hn`. -/
def typeDCycle1Equiv (n : ℕ) (hn : 2 ≤ n) : Fin n ≃ Fin n where
  toFun t :=
    if ht : t.val ≤ (n - 1) / 2 then ⟨2 * ((n - 1) / 2 - t.val), by omega⟩
    else ⟨2 * (t.val - (n - 1) / 2) - 1, by omega⟩
  invFun j :=
    if hj : j.val % 2 = 0 then ⟨(n - 1) / 2 - j.val / 2, by omega⟩
    else ⟨(n - 1) / 2 + (j.val + 1) / 2, by omega⟩
  left_inv t := by
    ext; dsimp only
    by_cases ht : t.val ≤ (n - 1) / 2
    · simp only [ht, ↓reduceDIte]
      have hev : (2 * ((n - 1) / 2 - t.val)) % 2 = 0 := by omega
      simp only [hev, ↓reduceDIte]; omega
    · simp only [ht, ↓reduceDIte]
      have hod : ¬ (2 * (t.val - (n - 1) / 2) - 1) % 2 = 0 := by omega
      simp only [hod, ↓reduceDIte]; omega
  right_inv j := by
    ext; dsimp only
    by_cases hj : j.val % 2 = 0
    · simp only [hj, ↓reduceDIte]
      have hle : (n - 1) / 2 - j.val / 2 ≤ (n - 1) / 2 := by omega
      simp only [hle, ↓reduceDIte]; omega
    · simp only [hj, ↓reduceDIte]
      have hgt : ¬ (n - 1) / 2 + (j.val + 1) / 2 ≤ (n - 1) / 2 := by omega
      simp only [hgt, ↓reduceDIte]; omega

/-- Relabelling equivalence `Fin n ≃ Fin n` conjugating `stdSignedCycle n` to the right block of
`typeDCycle2 n hn`. -/
def typeDCycle2Equiv (n : ℕ) (hn : 2 ≤ n) : Fin n ≃ Fin n where
  toFun t :=
    if hpar : n % 2 = 0 then
      if ht : t.val < n / 2 then ⟨2 * t.val + 1, by omega⟩ else ⟨2 * (n - 1 - t.val), by omega⟩
    else
      if ht : t.val ≤ n / 2 then ⟨2 * t.val, by omega⟩ else ⟨2 * (n - 1 - t.val) + 1, by omega⟩
  invFun j :=
    if hj : (n + j.val) % 2 = 0 then ⟨n - 1 - j.val / 2, by omega⟩ else ⟨j.val / 2, by omega⟩
  left_inv t := by
    ext; dsimp only
    by_cases hpar : n % 2 = 0
    · simp only [hpar, ↓reduceDIte]
      by_cases ht : t.val < n / 2
      · simp only [ht, ↓reduceDIte]
        have hodd : ¬ (n + (2 * t.val + 1)) % 2 = 0 := by omega
        simp only [hodd, ↓reduceDIte]; omega
      · simp only [ht, ↓reduceDIte]
        have hev : (n + 2 * (n - 1 - t.val)) % 2 = 0 := by omega
        simp only [hev, ↓reduceDIte]; omega
    · simp only [hpar, ↓reduceDIte]
      by_cases ht : t.val ≤ n / 2
      · simp only [ht, ↓reduceDIte]
        have hodd : ¬ (n + 2 * t.val) % 2 = 0 := by omega
        simp only [hodd, ↓reduceDIte]; omega
      · simp only [ht, ↓reduceDIte]
        have hev : (n + (2 * (n - 1 - t.val) + 1)) % 2 = 0 := by omega
        simp only [hev, ↓reduceDIte]; omega
  right_inv j := by
    ext; dsimp only
    by_cases hpar : n % 2 = 0
    · simp only [hpar, ↓reduceDIte]
      by_cases hj : (n + j.val) % 2 = 0
      · simp only [hj, ↓reduceDIte]
        have hge : ¬ n - 1 - j.val / 2 < n / 2 := by omega
        simp only [hge, ↓reduceDIte]; omega
      · simp only [hj, ↓reduceDIte]
        have hlt : j.val / 2 < n / 2 := by omega
        simp only [hlt, ↓reduceDIte]; omega
    · simp only [hpar, ↓reduceDIte]
      by_cases hj : (n + j.val) % 2 = 0
      · simp only [hj, ↓reduceDIte]
        have hgt : ¬ n - 1 - j.val / 2 ≤ n / 2 := by omega
        simp only [hgt, ↓reduceDIte]; omega
      · simp only [hj, ↓reduceDIte]
        have hle : j.val / 2 ≤ n / 2 := by omega
        simp only [hle, ↓reduceDIte]; omega

@[simp] theorem typeDCycle1Equiv_symm_val (n : ℕ) (hn : 2 ≤ n) (j : Fin n) :
    ((typeDCycle1Equiv n hn).symm j).val =
      if j.val % 2 = 0 then (n - 1) / 2 - j.val / 2 else (n - 1) / 2 + (j.val + 1) / 2 := by
  dsimp only [typeDCycle1Equiv, Equiv.coe_fn_symm_mk]
  split_ifs <;> rfl

@[simp] theorem typeDCycle2Equiv_symm_val (n : ℕ) (hn : 2 ≤ n) (j : Fin n) :
    ((typeDCycle2Equiv n hn).symm j).val =
      if (n + j.val) % 2 = 0 then n - 1 - j.val / 2 else j.val / 2 := by
  dsimp only [typeDCycle2Equiv, Equiv.coe_fn_symm_mk]
  split_ifs <;> rfl

private lemma finRotate_val_ite {n : ℕ} (hn : 0 < n) (t : Fin n) :
    (finRotate n t).val = if t.val + 1 < n then t.val + 1 else 0 := by
  rw [finRotate_val hn]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : t.val + 1 = n := by omega
    rw [this, Nat.mod_self]

private lemma typeDCycle1Equiv_conj_apply_val (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    ((typeDCycle1Equiv n hn) (finRotate n ((typeDCycle1Equiv n hn).symm i))).val =
      (cycle1Fun n hn ⟨i.val, by omega⟩).val := by
  set u := (typeDCycle1Equiv n hn).symm i
  have hu : u.val = if i.val % 2 = 0 then (n - 1) / 2 - i.val / 2
      else (n - 1) / 2 + (i.val + 1) / 2 :=
    typeDCycle1Equiv_symm_val n hn i
  have hfr := finRotate_val_ite (by omega : 0 < n) u
  set v := finRotate n u
  have hv : (typeDCycle1Equiv n hn v).val =
      if v.val ≤ (n - 1) / 2 then 2 * ((n - 1) / 2 - v.val)
      else 2 * (v.val - (n - 1) / 2) - 1 := by
    dsimp only [typeDCycle1Equiv, Equiv.coe_fn_mk]
    split_ifs <;> rfl
  rw [hv, cycle1Fun_val]
  have hilt : (⟨i.val, by omega⟩ : Fin (2 * n)).val < n := i.isLt
  simp only [hilt, ↓reduceIte]
  split_ifs at hu hfr ⊢ <;> omega

private lemma typeDCycle2Equiv_conj_apply_val (n : ℕ) (hn : 2 ≤ n) (r : Fin n) :
    ((typeDCycle2Equiv n hn) (finRotate n ((typeDCycle2Equiv n hn).symm r))).val =
      if n % 2 = 0 then (cycle1Fun n hn ⟨r.val, by omega⟩).val
      else (cycle1Inv n hn ⟨r.val, by omega⟩).val := by
  set u := (typeDCycle2Equiv n hn).symm r
  have hu : u.val = if (n + r.val) % 2 = 0 then n - 1 - r.val / 2 else r.val / 2 :=
    typeDCycle2Equiv_symm_val n hn r
  have hfr := finRotate_val_ite (by omega : 0 < n) u
  set v := finRotate n u
  have hv : (typeDCycle2Equiv n hn v).val =
      if n % 2 = 0 then
        if v.val < n / 2 then 2 * v.val + 1 else 2 * (n - 1 - v.val)
      else
        if v.val ≤ n / 2 then 2 * v.val else 2 * (n - 1 - v.val) + 1 := by
    dsimp only [typeDCycle2Equiv, Equiv.coe_fn_mk]
    split_ifs <;> rfl
  rw [hv, cycle1Fun_val, cycle1Inv_val]
  have hrlt : (⟨r.val, by omega⟩ : Fin (2 * n)).val < n := r.isLt
  simp only [hrlt, ↓reduceIte]
  by_cases hpar : n % 2 = 0
  · simp only [hpar, ↓reduceIte]
    split_ifs at hu hfr ⊢ <;> omega
  · simp only [hpar, ↓reduceIte]
    split_ifs at hu hfr ⊢ <;> omega

private lemma typeDCycle1_eq_pairEmbed (n : ℕ) (hn : 2 ≤ n) :
    typeDCycle1 n hn =
      pairEmbed n (conjSignedPerm (typeDCycle1Equiv n hn) (stdSignedCycle n), 1) := by
  refine SignedPerm.ext (Equiv.Perm.ext fun i ↦ Fin.ext ?_) (funext fun i ↦ ?_)
  · by_cases hi : i.val < n
    · rw [typeDCycle1_perm_apply, pairEmbed_perm_lt _ hi, conjSignedPerm_perm,
        Equiv.permCongr_apply, stdSignedCycle_perm, leftIdx_val]
      exact (typeDCycle1Equiv_conj_apply_val n hn ⟨i.val, hi⟩).symm
    · rw [typeDCycle1_perm_apply, pairEmbed_perm_ge _ hi, SignedPerm.one_perm,
        Equiv.Perm.one_apply, rightIdx_val]
      rw [cycle1Fun_val]
      simp only [hi, ↓reduceIte]
      omega
  · by_cases hi : i.val < n
    · rw [pairEmbed_sign_lt _ hi, conjSignedPerm_sign, stdSignedCycle_sign,
        typeDCycle1Equiv_symm_val]
      dsimp only [typeDCycle1]
      simp only [hi, true_and, decide_eq_decide]
      by_cases hn2 : n % 2 = 0 <;> by_cases hi2 : i.val % 2 = 0 <;>
        simp only [hn2, hi2, ↓reduceIte] <;> constructor <;> intro h <;> omega
    · rw [pairEmbed_sign_ge _ hi, SignedPerm.one_sign]
      dsimp only [typeDCycle1]
      simp [hi]

private lemma typeDCycle2_eq_pairEmbed (n : ℕ) (hn : 2 ≤ n) :
    typeDCycle2 n hn =
      pairEmbed n (1, conjSignedPerm (typeDCycle2Equiv n hn) (stdSignedCycle n)) := by
  refine SignedPerm.ext (Equiv.Perm.ext fun i ↦ Fin.ext ?_) (funext fun i ↦ ?_)
  · by_cases hi : n ≤ i.val
    · have hnot : ¬ i.val < n := by omega
      have hlt : i.val - n < n := by omega
      rw [pairEmbed_perm_ge _ hnot, conjSignedPerm_perm, Equiv.permCongr_apply,
        stdSignedCycle_perm, rightIdx_val,
        typeDCycle2Equiv_conj_apply_val n hn ⟨i.val - n, hlt⟩]
      dsimp only [typeDCycle2, Equiv.coe_fn_mk]
      simp only [hi, ↓reduceDIte]
      split_ifs <;> simp [typeDCycle1_perm_apply, typeDCycle1_perm_symm_apply]
    · have hlt : i.val < n := by omega
      rw [pairEmbed_perm_lt _ hlt, SignedPerm.one_perm, Equiv.Perm.one_apply, leftIdx_val]
      dsimp only [typeDCycle2, Equiv.coe_fn_mk]
      simp [hi]
  · by_cases hi : n ≤ i.val
    · have hnot : ¬ i.val < n := by omega
      have hlt : i.val - n < n := by omega
      rw [pairEmbed_sign_ge _ hnot, conjSignedPerm_sign, stdSignedCycle_sign,
        typeDCycle2Equiv_symm_val]
      dsimp only [typeDCycle2]
      simp only [hi, true_and, decide_eq_decide]
      by_cases hn2 : n % 2 = 0 <;> by_cases hi2 : (i.val - n) % 2 = 0
      · have hsum : (n + (i.val - n)) % 2 = 0 := by omega
        simp only [hn2, hsum, ↓reduceIte]; constructor <;> intro h <;> omega
      · have hsum : ¬ (n + (i.val - n)) % 2 = 0 := by omega
        simp only [hn2, hsum, ↓reduceIte]; constructor <;> intro h <;> omega
      · have hsum : ¬ (n + (i.val - n)) % 2 = 0 := by omega
        simp only [hn2, hsum, ↓reduceIte]; constructor <;> intro h <;> omega
      · have hsum : (n + (i.val - n)) % 2 = 0 := by omega
        simp only [hn2, hsum, ↓reduceIte]; constructor <;> intro h <;> omega
    · have hlt : i.val < n := by omega
      rw [pairEmbed_sign_lt _ hlt, SignedPerm.one_sign]
      dsimp only [typeDCycle2]
      simp [hi]

theorem typeDCycle1_mul_typeDCycle2_zpow (n : ℕ) (hn : 2 ≤ n) (k : ℤ) :
    (typeDCycle1 n hn * typeDCycle2 n hn) ^ k =
      pairEmbed n
        (conjSignedPerm (typeDCycle1Equiv n hn) (stdSignedCycle n) ^ k,
         conjSignedPerm (typeDCycle2Equiv n hn) (stdSignedCycle n) ^ k) := by
  rw [typeDCycle1_eq_pairEmbed, typeDCycle2_eq_pairEmbed, ← map_mul, Prod.mk_mul_mk, mul_one,
    one_mul, ← map_zpow]
  rfl

theorem typeDCycle1_pow_n (n : ℕ) (hn : 2 ≤ n) :
    typeDCycle1 n hn ^ n = ⟨1, fun i ↦ decide (i.val < n)⟩ := by
  rw [typeDCycle1_eq_pairEmbed, ← map_pow, Prod.pow_mk, one_pow, ← map_pow,
    stdSignedCycle_pow_n n hn]
  refine SignedPerm.ext (Equiv.Perm.ext fun i ↦ Fin.ext ?_) (funext fun i ↦ ?_)
  · by_cases h : i.val < n
    · rw [pairEmbed_perm_lt _ h, conjSignedPerm_perm, Equiv.permCongr_apply, leftIdx_val]
      simp
    · rw [pairEmbed_perm_ge _ h, SignedPerm.one_perm, Equiv.Perm.one_apply, rightIdx_val]
      simp; omega
  · by_cases h : i.val < n
    · rw [pairEmbed_sign_lt _ h, conjSignedPerm_sign]; simp [h]
    · rw [pairEmbed_sign_ge _ h, SignedPerm.one_sign]; simp [h]

theorem typeDCycle2_pow_n (n : ℕ) (hn : 2 ≤ n) :
    typeDCycle2 n hn ^ n = ⟨1, fun i ↦ decide (n ≤ i.val)⟩ := by
  rw [typeDCycle2_eq_pairEmbed, ← map_pow, Prod.pow_mk, one_pow, ← map_pow,
    stdSignedCycle_pow_n n hn]
  refine SignedPerm.ext (Equiv.Perm.ext fun i ↦ Fin.ext ?_) (funext fun i ↦ ?_)
  · by_cases h : i.val < n
    · rw [pairEmbed_perm_lt _ h, SignedPerm.one_perm, Equiv.Perm.one_apply, leftIdx_val]
      simp
    · rw [pairEmbed_perm_ge _ h, conjSignedPerm_perm, Equiv.permCongr_apply, rightIdx_val]
      simp; omega
  · by_cases h : i.val < n
    · rw [pairEmbed_sign_lt _ h, SignedPerm.one_sign]; simp [show ¬ n ≤ i.val by omega]
    · rw [pairEmbed_sign_ge _ h, conjSignedPerm_sign]; simp [show n ≤ i.val by omega]

theorem typeDCycle1_mul_typeDCycle2_pow_n (n : ℕ) (hn : 2 ≤ n) :
    (typeDCycle1 n hn * typeDCycle2 n hn) ^ n = ⟨1, fun _ ↦ true⟩ := by
  rw [(commute_typeDCycle1_typeDCycle2 n hn).mul_pow, typeDCycle1_pow_n, typeDCycle2_pow_n]
  ext i
  · simp
  · simp only [SignedPerm.mul_sign, Equiv.Perm.one_apply]
    by_cases hi : i.val < n
    · simp [hi, show ¬ n ≤ i.val by omega]
    · simp [hi, show n ≤ i.val by omega]

theorem typeDCycle1_mul_typeDCycle2_pow_two_mul_n (n : ℕ) (hn : 2 ≤ n) :
    (typeDCycle1 n hn * typeDCycle2 n hn) ^ (2 * n) = 1 := by
  rw [congrArg ((typeDCycle1 n hn * typeDCycle2 n hn) ^ ·) (two_mul n),
    pow_add, typeDCycle1_mul_typeDCycle2_pow_n]
  ext k <;> simp

end SignedCycles

/-! ### 2. Disjoint Cycle Decomposition $\sigma = \sigma_1 \sigma_2$, Order $2n$, and Orbit Sizes -/

section CycleDecomposition

private def adjSwapFun (a m k : ℕ) : ℕ :=
  if a ≤ k ∧ k < a + 2 * m then if (k - a) % 2 = 0 then k + 1 else k - 1 else k

private lemma adjSwapFun_lt {n a m k : ℕ} (hm : a + 2 * m ≤ 2 * n) (hk : k < 2 * n) :
    adjSwapFun a m k < 2 * n := by
  dsimp only [adjSwapFun]; split_ifs <;> omega

private lemma adjSwapFun_invol (a m k : ℕ) : adjSwapFun a m (adjSwapFun a m k) = k := by
  by_cases h : a ≤ k ∧ k < a + 2 * m
  · by_cases he : (k - a) % 2 = 0
    · have h1 : a ≤ k + 1 ∧ k + 1 < a + 2 * m := by omega
      have he1 : ¬ (k + 1 - a) % 2 = 0 := by omega
      simp only [adjSwapFun, h, he, h1, he1, and_self, ↓reduceIte]; omega
    · have h1 : a ≤ k - 1 ∧ k - 1 < a + 2 * m := by omega
      have he1 : (k - 1 - a) % 2 = 0 := by omega
      simp only [adjSwapFun, h, he, h1, he1, and_self, ↓reduceIte]; omega
  · simp [adjSwapFun, h]

private def adjSwapBlock (n a m : ℕ) (hm : a + 2 * m ≤ 2 * n) : SignedPerm (2 * n) where
  perm :=
    { toFun := fun i ↦ ⟨adjSwapFun a m i.val, adjSwapFun_lt hm i.isLt⟩
      invFun := fun i ↦ ⟨adjSwapFun a m i.val, adjSwapFun_lt hm i.isLt⟩
      left_inv := fun i ↦ Fin.ext (adjSwapFun_invol a m i.val)
      right_inv := fun i ↦ Fin.ext (adjSwapFun_invol a m i.val) }
  sign := fun _ ↦ false

private lemma adjSwapBlock_perm_val (n a m : ℕ) (hm : a + 2 * m ≤ 2 * n) (i : Fin (2 * n)) :
    ((adjSwapBlock n a m hm).perm i).val =
      if a ≤ i.val ∧ i.val < a + 2 * m then
        if (i.val - a) % 2 = 0 then i.val + 1 else i.val - 1
      else i.val := rfl

private lemma adjSwapBlock_sign (n a m : ℕ) (hm : a + 2 * m ≤ 2 * n) (i : Fin (2 * n)) :
    (adjSwapBlock n a m hm).sign i = false := rfl

private lemma swap_val_eval {m : ℕ} (a b k : Fin m) :
    (Equiv.swap a b k).val =
      if k.val = a.val then b.val else if k.val = b.val then a.val else k.val := by
  by_cases ha : k = a
  · subst ha; simp [Equiv.swap_apply_left]
  · by_cases hb : k = b
    · have hne : b.val ≠ a.val := fun h ↦ ha (Fin.ext (by rw [hb]; exact h))
      subst hb; rw [Equiv.swap_apply_right]; simp [hne]
    · have h1 : k.val ≠ a.val := fun h ↦ ha (Fin.ext h)
      have h2 : k.val ≠ b.val := fun h ↦ hb (Fin.ext h)
      rw [Equiv.swap_apply_of_ne_of_ne ha hb]
      simp [h1, h2]

private lemma listProd_signedPermSwapPos_eq_adjSwapBlock (n a m : ℕ) (hm : a + 2 * m ≤ 2 * n) :
    (List.ofFn (fun k : Fin m ↦
        signedPermSwapPos (⟨a + 2 * k.val, by omega⟩ : Fin (2 * n))
          ⟨a + 2 * k.val + 1, by omega⟩)).prod = adjSwapBlock n a m hm := by
  induction m generalizing a with
  | zero =>
    refine SignedPerm.ext (Equiv.Perm.ext fun i ↦ Fin.ext ?_) (funext fun i ↦ ?_)
    · rw [List.ofFn_zero, List.prod_nil, SignedPerm.one_perm, Equiv.Perm.one_apply,
        adjSwapBlock_perm_val]
      split_ifs <;> omega
    · rw [List.ofFn_zero, List.prod_nil, SignedPerm.one_sign, adjSwapBlock_sign]
  | succ m ih =>
    have htail : (List.ofFn fun i : Fin m ↦
        signedPermSwapPos (⟨a + 2 * i.succ.val, by omega⟩ : Fin (2 * n))
          ⟨a + 2 * i.succ.val + 1, by omega⟩) =
        List.ofFn fun k : Fin m ↦
          signedPermSwapPos (⟨a + 2 + 2 * k.val, by omega⟩ : Fin (2 * n))
            ⟨a + 2 + 2 * k.val + 1, by omega⟩ := by
      congr 1; funext k; congr 1 <;> ext <;> simp <;> omega
    rw [List.ofFn_succ, List.prod_cons, htail, ih (a + 2) (by omega)]
    refine SignedPerm.ext (Equiv.Perm.ext fun i ↦ Fin.ext ?_) (funext fun i ↦ ?_)
    · rw [SignedPerm.mul_perm, Equiv.Perm.mul_apply, signedPermSwapPos_perm,
        swap_val_eval, adjSwapBlock_perm_val, adjSwapBlock_perm_val]
      simp only [Fin.val_zero, mul_zero, add_zero]
      set x : ℕ :=
        if a + 2 ≤ i.val ∧ i.val < a + 2 + 2 * m then
          if (i.val - (a + 2)) % 2 = 0 then i.val + 1 else i.val - 1
        else i.val
      have hx : x =
          if a + 2 ≤ i.val ∧ i.val < a + 2 + 2 * m then
            if (i.val - (a + 2)) % 2 = 0 then i.val + 1 else i.val - 1
          else i.val := rfl
      split_ifs at hx ⊢ <;> omega
    · rw [SignedPerm.mul_sign, signedPermSwapPos_sign, adjSwapBlock_sign, adjSwapBlock_sign]
      simp

private lemma typeDSigmaPlus_signedPerm (n : ℕ) (hn : 2 ≤ n) :
    (typeDRootSystem n hn).weylGroupToPerm (typeDSigmaPlus n hn) =
      signedPermToRootPerm n hn
        (adjSwapBlock n 0 n (by omega) * signedPermSwapNeg ⟨n - 1, by omega⟩ ⟨n, by omega⟩) := by
  rw [typeDSigmaPlus_def, map_mul, weylGroupToPerm_ofIdx_typeDBeta, map_list_prod]
  have hlist :
      List.map (typeDRootSystem n hn).weylGroupToPerm
        (List.ofFn fun k : Fin n ↦ weylGroup.ofIdx (typeDRootSystem n hn)
          (typeDSimpleIdx n hn ⟨2 * k.val, by omega⟩)) =
      List.map (signedPermToRootPerm n hn)
        (List.ofFn fun k : Fin n ↦ signedPermSwapPos
          (⟨0 + 2 * k.val, by omega⟩ : Fin (2 * n)) ⟨0 + 2 * k.val + 1, by omega⟩) := by
    simp only [List.map_ofFn]
    congr 1; funext k; simp only [Function.comp_def, zero_add]
    exact weylGroupToPerm_ofIdx_typeDSimpleIdx n hn (by omega)
  rw [hlist, ← map_list_prod, listProd_signedPermSwapPos_eq_adjSwapBlock, ← map_mul]

private lemma typeDSigmaMinus_signedPerm (n : ℕ) (hn : 2 ≤ n) :
    (typeDRootSystem n hn).weylGroupToPerm (typeDSigmaMinus n hn) =
      signedPermToRootPerm n hn (adjSwapBlock n 1 (n - 1) (by omega)) := by
  rw [typeDSigmaMinus_def, map_list_prod]
  have hlist :
      List.map (typeDRootSystem n hn).weylGroupToPerm
        (List.ofFn fun k : Fin (n - 1) ↦ weylGroup.ofIdx (typeDRootSystem n hn)
          (typeDSimpleIdx n hn ⟨2 * k.val + 1, by omega⟩)) =
      List.map (signedPermToRootPerm n hn)
        (List.ofFn fun k : Fin (n - 1) ↦ signedPermSwapPos
          (⟨1 + 2 * k.val, by omega⟩ : Fin (2 * n)) ⟨1 + 2 * k.val + 1, by omega⟩) := by
    simp only [List.map_ofFn]
    congr 1; funext k; simp only [Function.comp_def]
    rw [show (⟨2 * k.val + 1, by omega⟩ : Fin (2 * n)) = ⟨1 + 2 * k.val, by omega⟩ from
      Fin.ext (by simp; omega)]
    exact weylGroupToPerm_ofIdx_typeDSimpleIdx n hn (by omega)
  rw [hlist, ← map_list_prod, listProd_signedPermSwapPos_eq_adjSwapBlock]

private lemma adjSwapBlock_full_val (n : ℕ) (i : Fin (2 * n)) :
    ((adjSwapBlock n 0 n (by omega)).perm i).val =
      if i.val % 2 = 0 then i.val + 1 else i.val - 1 := by
  rw [adjSwapBlock_perm_val]
  simp [i.isLt]

private lemma adjSwapBlock_inner_val (n : ℕ) (hn : 2 ≤ n) (i : Fin (2 * n)) :
    ((adjSwapBlock n 1 (n - 1) (by omega)).perm i).val =
      if i.val = 0 then 0
      else if i.val = 2 * n - 1 then 2 * n - 1
      else if i.val % 2 = 1 then i.val + 1 else i.val - 1 := by
  rw [adjSwapBlock_perm_val]
  split_ifs <;> omega

private def asb1 (n k : ℕ) : ℕ :=
  if k = 0 then 0 else if k = 2 * n - 1 then 2 * n - 1 else if k % 2 = 1 then k + 1 else k - 1

private def asb2 (n x : ℕ) : ℕ :=
  if x = n - 1 then n else if x = n then n - 1 else x

private def asb3 (y : ℕ) : ℕ :=
  if y % 2 = 0 then y + 1 else y - 1

private lemma asb1_mid {n k : ℕ} (h0 : k ≠ 0) (h1 : k ≠ 2 * n - 1) :
    asb1 n k = if k % 2 = 1 then k + 1 else k - 1 := by
  simp [asb1, h0, h1]

private lemma asb2_of_ne {n x : ℕ} (h1 : x ≠ n - 1) (h2 : x ≠ n) : asb2 n x = x := by
  simp [asb2, h1, h2]

private lemma typeDSigma_asb_step (n : ℕ) (hn : 2 ≤ n) (k : Fin (2 * n)) :
    ((adjSwapBlock n 0 n (by omega) * signedPermSwapNeg ⟨n - 1, by omega⟩ ⟨n, by omega⟩ *
        adjSwapBlock n 1 (n - 1) (by omega)).perm k).val =
      asb3 (asb2 n (asb1 n k.val)) := by
  rw [SignedPerm.mul_perm, SignedPerm.mul_perm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    adjSwapBlock_full_val, signedPermSwapNeg_perm, swap_val_eval, adjSwapBlock_inner_val n hn]
  rfl

private lemma typeDSigma_asb_lt (n : ℕ) (hn : 2 ≤ n) (k : Fin (2 * n)) (hk : k.val < n) :
    (cycle1Fun n hn k).val =
      ((adjSwapBlock n 0 n (by omega) * signedPermSwapNeg ⟨n - 1, by omega⟩ ⟨n, by omega⟩ *
        adjSwapBlock n 1 (n - 1) (by omega)).perm k).val := by
  rw [typeDSigma_asb_step n hn k, cycle1Fun_val]
  simp only [hk, ↓reduceIte]
  by_cases hk0 : k.val = 0
  · simp [hk0, asb1, asb2, asb3, show (0 : ℕ) ≠ n - 1 by omega, show (0 : ℕ) ≠ n by omega]
  · rw [asb1_mid hk0 (by omega)]
    by_cases hkpar : k.val % 2 = 1
    · simp only [hkpar, ↓reduceIte]
      by_cases hk2 : k.val + 2 < n
      · have h2 : asb2 n (k.val + 1) = k.val + 1 := asb2_of_ne (by omega) (by omega)
        have h3 : asb3 (k.val + 1) = k.val + 2 := by simp [asb3, show (k.val + 1) % 2 = 0 by omega]
        simp [hk0, hk2, h2, h3]
      · by_cases hk1 : k.val + 1 < n
        · have heq : k.val + 1 = n - 1 := by omega
          simp only [hk0, hk2, hk1, ↓reduceIte]
          rw [heq]
          simp [asb2, asb3, show ¬ n % 2 = 0 by omega]
        · have heq : k.val + 1 = n := by omega
          simp only [hk0, hk2, hk1, ↓reduceIte]
          rw [heq]
          simp [asb2, asb3, show n ≠ n - 1 by omega, show ¬ (n - 1) % 2 = 0 by omega]; omega
    · simp only [hkpar, ↓reduceIte]
      have h2 : asb2 n (k.val - 1) = k.val - 1 := asb2_of_ne (by omega) (by omega)
      have h3 : asb3 (k.val - 1) = k.val - 2 := by
        simp [asb3, show ¬ (k.val - 1) % 2 = 0 by omega]; omega
      simp [hk0, h2, h3]

private lemma typeDSigma_asb_ge (n : ℕ) (hn : 2 ≤ n) (k : Fin (2 * n)) (hk : n ≤ k.val) :
    (if n % 2 = 0 then n + (cycle1Fun n hn ⟨k.val - n, by omega⟩).val
     else n + (cycle1Inv n hn ⟨k.val - n, by omega⟩).val) =
      ((adjSwapBlock n 0 n (by omega) * signedPermSwapNeg ⟨n - 1, by omega⟩ ⟨n, by omega⟩ *
        adjSwapBlock n 1 (n - 1) (by omega)).perm k).val := by
  rw [typeDSigma_asb_step n hn k, cycle1Fun_val, cycle1Inv_val]
  have hkis : k.val < 2 * n := k.isLt
  have hk0 : k.val ≠ 0 := by omega
  have hlt : (⟨k.val - n, by omega⟩ : Fin (2 * n)).val < n := by dsimp; omega
  simp only [hlt, ↓reduceIte]
  change (if n % 2 = 0 then n + _ else n + _) = _
  by_cases hlast : k.val = 2 * n - 1
  · have h1 : asb1 n k.val = 2 * n - 1 := by rw [hlast]; simp [asb1]; omega
    have h2 : asb2 n (2 * n - 1) = 2 * n - 1 := asb2_of_ne (by omega) (by omega)
    have h3 : asb3 (2 * n - 1) = 2 * n - 2 := by
      simp [asb3, show ¬ (2 * n - 1) % 2 = 0 by omega]; omega
    rw [h1, h2, h3]
    by_cases hpar : n % 2 = 0
    · have hs : k.val - n = n - 1 := by omega
      simp [hpar, hs, show n - 1 ≠ 0 by omega, show (n - 1) % 2 = 1 by omega,
        show ¬ n - 1 + 2 < n by omega, show ¬ n - 1 + 1 < n by omega]; omega
    · have hs : k.val - n = n - 1 := by omega
      simp [hpar, hs, show n - 1 ≠ 1 by omega, show ¬ (n - 1) % 2 = 1 by omega,
        show ¬ n - 1 + 2 < n by omega, show ¬ n - 1 + 1 < n by omega]; omega
  · rw [asb1_mid hk0 hlast]
    by_cases hkn : k.val = n
    · rw [hkn, Nat.sub_self]
      by_cases hpar : n % 2 = 0
      · have h2 : asb2 n (n - 1) = n := by simp [asb2]
        have h3 : asb3 n = n + 1 := by simp [asb3, hpar]
        simp [hpar, h2, h3]
      · have hkp : n % 2 = 1 := by omega
        have h2 : asb2 n (n + 1) = n + 1 := asb2_of_ne (by omega) (by omega)
        have h3 : asb3 (n + 1) = n + 2 := by simp [asb3, show (n + 1) % 2 = 0 by omega]
        simp [hkp, h2, h3, show ¬ (0 : ℕ) = 1 by omega, show (0 : ℕ) + 2 < n by omega]
    · have hkgt : n < k.val := by omega
      by_cases hkpar : k.val % 2 = 1
      · have h2 : asb2 n (k.val + 1) = k.val + 1 := asb2_of_ne (by omega) (by omega)
        have h3 : asb3 (k.val + 1) = k.val + 2 := by simp [asb3, show (k.val + 1) % 2 = 0 by omega]
        simp only [hkpar, ↓reduceIte, h2, h3]
        by_cases hpar : n % 2 = 0
        · simp [hpar, show k.val - n ≠ 0 by omega, show (k.val - n) % 2 = 1 by omega,
            show k.val - n + 2 < n by omega]; omega
        · simp [hpar, show k.val - n ≠ 1 by omega, show ¬ (k.val - n) % 2 = 1 by omega,
            show k.val - n + 2 < n by omega]; omega
      · simp only [hkpar, ↓reduceIte]
        by_cases hkn1 : k.val = n + 1
        · have hpar : ¬ n % 2 = 0 := by omega
          have hs : k.val - n = 1 := by omega
          have hx : k.val - 1 = n := by omega
          have h2 : asb2 n n = n - 1 := by simp [asb2, show n ≠ n - 1 by omega]
          have h3 : asb3 (n - 1) = n := by
            simp [asb3, show (n - 1) % 2 = 0 by omega]; omega
          simp [hpar, hs, hx, h2, h3]
        · have h2 : asb2 n (k.val - 1) = k.val - 1 := asb2_of_ne (by omega) (by omega)
          have h3 : asb3 (k.val - 1) = k.val - 2 := by
            simp [asb3, show ¬ (k.val - 1) % 2 = 0 by omega]; omega
          rw [h2, h3]
          by_cases hpar : n % 2 = 0
          · simp [hpar, show k.val - n ≠ 0 by omega, show ¬ (k.val - n) % 2 = 1 by omega]; omega
          · simp [hpar, show k.val - n ≠ 1 by omega, show (k.val - n) % 2 = 1 by omega]; omega

private lemma typeDCycle2_perm_val_ge (n : ℕ) (hn : 2 ≤ n) {k : Fin (2 * n)} (hk : n ≤ k.val) :
    ((typeDCycle2 n hn).perm k).val =
      if n % 2 = 0 then n + ((typeDCycle1 n hn).perm ⟨k.val - n, by omega⟩).val
      else n + ((typeDCycle1 n hn).perm⁻¹ ⟨k.val - n, by omega⟩).val := by
  dsimp only [typeDCycle2, Equiv.coe_fn_mk]
  simp only [hk, ↓reduceDIte]
  split_ifs <;> rfl

/-- Disjoint cycle decomposition `\sigma = \sigma_1 \sigma_2` (`\label{orbit-lemma}`,
`JPA-Toda-mathematics-revised.tex:383`): the root permutation induced by `typeDSigma n hn` equals
that induced by `typeDCycle1 n hn * typeDCycle2 n hn` in `SignedPerm (2 * n)`. -/
theorem weylGroupToPerm_typeDSigma_eq (n : ℕ) (hn : 2 ≤ n) :
    (typeDRootSystem n hn).weylGroupToPerm (typeDSigma n hn) =
      signedPermToRootPerm n hn (typeDCycle1 n hn * typeDCycle2 n hn) := by
  rw [typeDSigma_def, map_mul, typeDSigmaPlus_signedPerm, typeDSigmaMinus_signedPerm, ← map_mul]
  congr 1
  refine SignedPerm.ext (Equiv.Perm.ext fun k ↦ Fin.ext ?_) (funext fun k ↦ ?_)
  · simp only [SignedPerm.mul_perm, Equiv.Perm.mul_apply]
    by_cases hlt : k.val < n
    · rw [(typeDCycle2_fixes_lt n hn hlt).1, typeDCycle1_perm_apply]
      exact (typeDSigma_asb_lt n hn k hlt).symm
    · have hge : n ≤ k.val := by omega
      rw [(typeDCycle1_fixes_ge n hn (typeDCycle2_acts_ge n hn hge)).1,
        typeDCycle2_perm_val_ge n hn hge, typeDCycle1_perm_apply, typeDCycle1_perm_symm_apply]
      exact (typeDSigma_asb_ge n hn k hge).symm
  · simp only [SignedPerm.mul_sign]
    by_cases hlt : k.val < n
    · have h2 := typeDCycle2_fixes_lt n hn hlt
      rw [h2.1, h2.2, Bool.xor_false]
      dsimp only [typeDCycle1]
      simp only [adjSwapBlock_sign, signedPermSwapNeg_sign, Bool.false_xor, Bool.xor_false,
        Fin.ext_iff, decide_eq_decide]
      rw [adjSwapBlock_inner_val n hn]
      split_ifs <;> omega
    · have hge : n ≤ k.val := by omega
      rw [(typeDCycle1_fixes_ge n hn (typeDCycle2_acts_ge n hn hge)).2, Bool.false_xor]
      dsimp only [typeDCycle2]
      simp only [adjSwapBlock_sign, signedPermSwapNeg_sign, Bool.false_xor, Bool.xor_false,
        Fin.ext_iff, decide_eq_decide]
      rw [adjSwapBlock_inner_val n hn]
      split_ifs <;> omega

/-- The `n`-th power `\sigma^n` negates every vector in the weight space. -/
theorem typeDSigma_pow_n_smul (n : ℕ) (hn : 2 ≤ n)
    (x : Fin (DynkinType.D (2 * n)).rank → ℂ) :
    ((typeDSigma n hn) ^ n) • x = -x := by
  have hroot : ∀ k : Fin (DynkinType.D (2 * n)).numRoots,
      ((typeDSigma n hn) ^ n) • (typeDRootSystem n hn).root k =
        -(typeDRootSystem n hn).root k := fun k ↦ by
    rw [weylGroup_apply_root, map_pow, weylGroupToPerm_typeDSigma_eq, ← map_pow,
      typeDCycle1_mul_typeDCycle2_pow_n]
    refine typeDRootSystem_root_eq_of_dotProduct_eq n hn fun j ↦ ?_
    rw [typeDRootEquiv_signedPermToRootPerm, signedPerm_smul_typeDRoot_val]
    have hneg : (⟨1, fun _ ↦ true⟩ : SignedPerm (2 * n)) •
        (typeDRootEquiv (2 * n) (by omega) k).1 = -(typeDRootEquiv (2 * n) (by omega) k).1 := by
      ext i; simp [signedPerm_smul_apply, SignedPerm.inv_sign]
    rw [hneg, neg_dotProduct, Int.cast_neg, ← typeDRootSystem_root_apply]
    rfl
  have hx : x ∈ Submodule.span ℂ (Set.range (typeDRootSystem n hn).root) := by
    rw [RootPairing.IsRootSystem.span_root_eq_top]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem _ hy => obtain ⟨k, rfl⟩ := hy; exact hroot k
  | zero => rw [smul_zero, neg_zero]
  | add _ _ _ _ hy hz => rw [smul_add, hy, hz, neg_add]
  | smul _ _ _ hy => rw [smul_comm, hy, smul_neg]

private lemma two_mul_dvd_of_zpow_smul_eVec (n : ℕ) (hn : 2 ≤ n) (t : ℤ) (c : Fin (2 * n))
    (hc : ((typeDCycle1 n hn * typeDCycle2 n hn) ^ t) • eVec c = eVec c) :
    (2 * n : ℤ) ∣ t := by
  have hiff : ∀ {m : ℕ} {p₁ p₂ : Fin m} {s₁ : Bool},
      (if s₁ then (-1 : ℤ) else 1) • eVec p₁ = eVec p₂ → p₁ = p₂ ∧ s₁ = false := by
    intro m p₁ p₂ s₁ heq
    have hv := congrFun heq p₁
    simp only [eVec, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at hv
    have hp : p₁ = p₂ := by
      by_contra hne; rw [Pi.single_eq_of_ne hne] at hv; split_ifs at hv; omega
    subst hp
    rw [Pi.single_eq_same] at hv
    exact ⟨rfl, by cases s₁ <;> simp at hv ⊢⟩
  rw [typeDCycle1_mul_typeDCycle2_zpow] at hc
  by_cases hlt : c.val < n
  · have hc' : (conjSignedPerm (typeDCycle1Equiv n hn) (stdSignedCycle n) ^ t) •
        eVec ⟨c.val, hlt⟩ = eVec ⟨c.val, hlt⟩ := by
      ext j
      have hcon := congrFun hc (leftIdx n j)
      rw [pairEmbed_smul_leftIdx_apply] at hcon
      have hfun : (fun t ↦ eVec c (leftIdx n t)) = eVec ⟨c.val, hlt⟩ := by
        ext u; simp [eVec, Pi.single_apply, Fin.ext_iff]
      have hrhs : eVec c (leftIdx n j) = eVec ⟨c.val, hlt⟩ j := congrFun hfun j
      rw [hfun, hrhs] at hcon
      exact hcon
    rw [signedPerm_smul_single] at hc'
    obtain ⟨hp, hs⟩ := hiff (by simpa [eVec] using hc')
    have hcon := (conj_stdSignedCycle_zpow_iff n hn (typeDCycle1Equiv n hn) t
      ⟨c.val, hlt⟩ ⟨c.val, hlt⟩ false false).mp
      ⟨by simpa [Fin.ext_iff] using hp, (Bool.false_xor _).trans hs⟩
    simpa [sub_self, ZMod.intCast_zmod_eq_zero_iff_dvd] using hcon
  · have hge : n ≤ c.val := by omega
    have hcn : c.val - n < n := by have := c.isLt; omega
    have hc' : (conjSignedPerm (typeDCycle2Equiv n hn) (stdSignedCycle n) ^ t) •
        eVec ⟨c.val - n, hcn⟩ = eVec ⟨c.val - n, hcn⟩ := by
      ext j
      have hcon := congrFun hc (rightIdx n j)
      rw [pairEmbed_smul_rightIdx_apply] at hcon
      have hfun : (fun t ↦ eVec c (rightIdx n t)) = eVec ⟨c.val - n, hcn⟩ := by
        ext u; simp [eVec, Pi.single_apply, Fin.ext_iff]; omega
      have hrhs : eVec c (rightIdx n j) = eVec ⟨c.val - n, hcn⟩ j := congrFun hfun j
      rw [hfun, hrhs] at hcon
      exact hcon
    rw [signedPerm_smul_single] at hc'
    obtain ⟨hp, hs⟩ := hiff (by simpa [eVec] using hc')
    have hcon := (conj_stdSignedCycle_zpow_iff n hn (typeDCycle2Equiv n hn) t
      ⟨c.val - n, hcn⟩ ⟨c.val - n, hcn⟩ false false).mp
      ⟨by simpa [Fin.ext_iff] using hp, (Bool.false_xor _).trans hs⟩
    simpa [sub_self, ZMod.intCast_zmod_eq_zero_iff_dvd] using hcon

theorem orderOf_typeDCycle1_mul_typeDCycle2 (n : ℕ) (hn : 2 ≤ n) :
    orderOf (typeDCycle1 n hn * typeDCycle2 n hn) = 2 * n := by
  refine orderOf_eq_iff (by omega) |>.mpr ⟨typeDCycle1_mul_typeDCycle2_pow_two_mul_n n hn, ?_⟩
  intro m hm_lt hm_pos hpow
  have hdvd : (2 * n : ℤ) ∣ (m : ℤ) := two_mul_dvd_of_zpow_smul_eVec n hn m ⟨0, by omega⟩ (by
    rw [zpow_natCast, hpow, one_smul])
  have hnat : 2 * n ∣ m := Int.ofNat_dvd.mp (by exact_mod_cast hdvd)
  exact absurd (Nat.le_of_dvd hm_pos hnat) (by omega)

/-- The order of `\sigma` in `(typeDRootSystem n hn).weylGroup` is `2 * n`. -/
theorem orderOf_typeDSigma (n : ℕ) (hn : 2 ≤ n) :
    orderOf (typeDSigma n hn) = 2 * n := by
  rw [← orderOf_injective (typeDRootSystem n hn).weylGroupToPerm
      (RootPairing.weylGroupToPerm_injective _) (typeDSigma n hn),
    weylGroupToPerm_typeDSigma_eq,
    orderOf_injective (signedPermToRootPerm n hn) (signedPermToRootPerm_injective n hn)]
  exact orderOf_typeDCycle1_mul_typeDCycle2 n hn

private lemma two_mul_dvd_of_zpow_smul_typeDRoot_eq (n : ℕ) (hn : 2 ≤ n) (k : ℤ)
    (x : TypeDRoot (2 * n))
    (hx : ((typeDCycle1 n hn * typeDCycle2 n hn) ^ k) • x = x) :
    (2 * n : ℤ) ∣ k := by
  let w : SignedPerm (2 * n) := (typeDCycle1 n hn * typeDCycle2 n hn) ^ k
  obtain ⟨a, b, hab, hshape⟩ := TypeDRoot.exists_eq_single_sub_or_add_or_neg_add x
  obtain ⟨s₁, s₂, hs₁, hs₂, hxab⟩ : ∃ s₁ s₂ : ℤ,
      (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧ x.1 = s₁ • eVec a + s₂ • eVec b := by
    rcases hshape with h | h | h
    · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, by rw [h]; simp [eVec, sub_eq_add_neg]⟩
    · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by rw [h]; simp [eVec]⟩
    · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, by rw [h]; simp [eVec]; abel⟩
  have hwx : w • x.1 = x.1 := congrArg Subtype.val hx
  have hwab : s₁ • (w • eVec a) + s₂ • (w • eVec b) = x.1 := by
    rw [← signedPerm_smul_zsmul, ← signedPerm_smul_zsmul, ← signedPerm_smul_add, ← hxab]
    exact hwx
  rw [signedPerm_smul_single, signedPerm_smul_single] at hwab
  have hpa_mem : w.perm a = a ∨ w.perm a = b := by
    by_contra hnot; push Not at hnot
    have h1 := congrFun hwab (w.perm a)
    have hne_ab : w.perm b ≠ w.perm a := fun h ↦ hab (w.perm.injective h.symm)
    rw [hxab] at h1
    simp only [eVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
      Pi.single_eq_of_ne hne_ab.symm, Pi.single_eq_of_ne hnot.1,
      Pi.single_eq_of_ne hnot.2, mul_zero, add_zero] at h1
    rcases hs₁ with rfl | rfl <;> split_ifs at h1 <;> omega
  rcases hpa_mem with hpa | hpa
  · have hsign_a : w.sign a = false := by
      have h1 := congrFun hwab a
      have hne_ba : w.perm b ≠ a := by rw [← hpa]; exact fun h ↦ hab (w.perm.injective h.symm)
      rw [hxab] at h1
      simp only [eVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hpa, Pi.single_eq_same, mul_one,
        Pi.single_eq_of_ne hne_ba.symm, Pi.single_eq_of_ne hab, mul_zero, add_zero] at h1
      rcases hs₁ with rfl | rfl <;> cases hs : w.sign a <;> simp [hs] at h1 ⊢
    exact two_mul_dvd_of_zpow_smul_eVec n hn k a (by
      change w • eVec a = eVec a; rw [signedPerm_smul_single, hpa, hsign_a]; simp)
  · have hpb : w.perm b = a := by
      by_contra hpb_ne
      have hne_ab : w.perm b ≠ b := fun h ↦ hab (w.perm.injective (hpa.trans h.symm))
      have h1 := congrFun hwab (w.perm b)
      rw [hxab] at h1
      simp only [eVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hpa, Pi.single_eq_of_ne hne_ab,
        Pi.single_eq_same, mul_one, Pi.single_eq_of_ne hpb_ne, mul_zero, zero_add] at h1
      rcases hs₂ with rfl | rfl <;> split_ifs at h1 <;> omega
    have hsign_eq : w.sign a = w.sign b := by
      have ha1 := congrFun hwab a
      have hb1 := congrFun hwab b
      rw [hxab] at ha1 hb1
      simp only [eVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hpa, hpb, Pi.single_eq_same,
        mul_one, Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hab.symm, mul_zero, zero_add,
        add_zero] at ha1 hb1
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
        cases hsa : w.sign a <;> cases hsb : w.sign b <;> simp [hsa, hsb] at ha1 hb1 ⊢
    have hw2 : ((typeDCycle1 n hn * typeDCycle2 n hn) ^ (2 * k)) • eVec a = eVec a := by
      rw [two_mul k, zpow_add, mul_smul]
      change w • (w • eVec a) = eVec a
      rw [signedPerm_smul_single, hpa, signedPerm_smul_zsmul, signedPerm_smul_single, hpb,
        hsign_eq, smul_smul]
      cases w.sign b <;> simp
    obtain ⟨q, hq⟩ := two_mul_dvd_of_zpow_smul_eVec n hn (2 * k) a hw2
    obtain ⟨m, rfl⟩ : (n : ℤ) ∣ k := ⟨q, by linarith⟩
    have hwperm : w.perm = 1 := by
      dsimp only [w]
      rw [zpow_mul, zpow_natCast, typeDCycle1_mul_typeDCycle2_pow_n]
      have hp2 : (⟨1, fun _ ↦ true⟩ : SignedPerm (2 * n)) ^ (2 : ℤ) = 1 := by
        change (⟨1, fun _ ↦ true⟩ : SignedPerm (2 * n)) ^ ((2 : ℕ) : ℤ) = 1
        rw [zpow_natCast, sq]
        ext i <;> simp
      rw [← Int.mul_ediv_add_emod m 2, zpow_add, zpow_mul, hp2, one_zpow, one_mul]
      rcases Int.emod_two_eq_zero_or_one m with h | h <;> simp [h]
    rw [hwperm, Equiv.Perm.one_apply] at hpa
    exact False.elim (hab hpa)

/-- The stabilizer of any root index under `Subgroup.zpowers (typeDSigma n hn)` is trivial. -/
theorem stabilizer_typeDSigma_eq_bot (n : ℕ) (hn : 2 ≤ n)
    (r : Fin (DynkinType.D (2 * n)).numRoots) :
    MulAction.stabilizer (Subgroup.zpowers (typeDSigma n hn)) r = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨g, hg⟩ hstab
  rw [Subgroup.mem_bot, Subtype.ext_iff]
  rw [MulAction.mem_stabilizer_iff] at hstab
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  have hperm_fix : (signedPermToRootPerm n hn ((typeDCycle1 n hn * typeDCycle2 n hn) ^ k)) r =
      r := by
    rw [map_zpow, ← weylGroupToPerm_typeDSigma_eq, ← map_zpow]
    exact hstab
  have hroot_fix : ((typeDCycle1 n hn * typeDCycle2 n hn) ^ k) •
      (typeDRootEquiv (2 * n) (by omega) r) = typeDRootEquiv (2 * n) (by omega) r := by
    have he := congrArg (typeDRootEquiv (2 * n) (by omega)) hperm_fix
    rwa [typeDRootEquiv_signedPermToRootPerm] at he
  obtain ⟨m, rfl⟩ := two_mul_dvd_of_zpow_smul_typeDRoot_eq n hn k _ hroot_fix
  have hpow_nat : typeDSigma n hn ^ (2 * n) = 1 := by
    have ho := orderOf_typeDSigma n hn
    calc
      typeDSigma n hn ^ (2 * n) = typeDSigma n hn ^ orderOf (typeDSigma n hn) := by rw [ho]
      _ = 1 := pow_orderOf_eq_one _
  have hpow : typeDSigma n hn ^ (2 * n : ℤ) = 1 := by
    change typeDSigma n hn ^ ((2 * n : ℕ) : ℤ) = 1
    rw [zpow_natCast, hpow_nat]
  change typeDSigma n hn ^ ((2 * n : ℤ) * m) = 1
  rw [zpow_mul, hpow, one_zpow]

/-- Every `⟨typeDSigma n hn⟩`-orbit of roots has cardinality `2 * n` (using `Nat.card`). -/
theorem natCard_orbit_typeDSigma (n : ℕ) (hn : 2 ≤ n)
    (r : Fin (DynkinType.D (2 * n)).numRoots) :
    Nat.card (MulAction.orbit (Subgroup.zpowers (typeDSigma n hn)) r) = 2 * n := by
  classical
  have hfinW : Finite (typeDRootSystem n hn).weylGroup := RootPairing.finite_weylGroup _
  let instW : Fintype (typeDRootSystem n hn).weylGroup := Fintype.ofFinite _
  let G := Subgroup.zpowers (typeDSigma n hn)
  have hcard := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G := G) r
  have hstab : Fintype.card ↥(MulAction.stabilizer G r) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨1, fun ⟨x, hx⟩ ↦
      Subtype.ext (Subgroup.mem_bot.mp (stabilizer_typeDSigma_eq_bot n hn r ▸ hx))⟩
  rw [hstab, mul_one] at hcard
  have hg : Fintype.card ↥G = 2 * n := by
    change Fintype.card ↥(Subgroup.zpowers (typeDSigma n hn)) = 2 * n
    rw [Fintype.card_zpowers, orderOf_typeDSigma n hn]
  exact Nat.card_eq_fintype_card.trans (hcard.trans hg)

/-- Every `⟨typeDSigma n hn⟩`-orbit of roots has cardinality `2 * n`. -/
theorem card_orbit_typeDSigma (n : ℕ) (hn : 2 ≤ n)
    (r : Fin (DynkinType.D (2 * n)).numRoots)
    [Fintype (MulAction.orbit (Subgroup.zpowers (typeDSigma n hn)) r)] :
    Fintype.card (MulAction.orbit (Subgroup.zpowers (typeDSigma n hn)) r) = 2 * n :=
  Nat.card_eq_fintype_card.symm.trans (natCard_orbit_typeDSigma n hn r)

end CycleDecomposition

end Papers.arxiv_2606_23887
