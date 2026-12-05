module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Daugherty, Michaela Fahnestock,
   Shawn Huxtable, Michael Larson, Nourah Al Munayes, Storey Peacock, "Counting and constructing
   Latin tableaux", arXiv:2610.29291v1, https://arxiv.org/abs/2610.29291v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29291.WideStructure
public import PaperLib.Combinatorics.Young.FrobeniusSymbol

import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.Perm.Fin

/-!
# Special Enumeration Formulas for Latin Tableaux

Formalization of first-row erasure on Latin tableaux and Propositions 4.4, 4.5, and 4.6 from
Section 4 of Daugherty et al. (`arXiv:2610.29291`).

## Main declarations

- `Papers.arxiv_2610_29291.eraseFirstRowTableau`: removing row `0` from a Latin tableau.
- `Papers.arxiv_2610_29291.twoRowDiagram`,
  `Papers.arxiv_2610_29291.ltCount_twoRowDiagram`: **Proposition 4.4**, two-row Latin
  tableaux formula `k! ∑_{i=0}^k (-1)^i C(k, i) (n - i)!` (for `k ≤ n`).
- `Papers.arxiv_2610_29291.ltCount_staircase`,
  `Papers.arxiv_2610_29291.ltCount_eq_one_iff_staircase`: **Proposition 4.5**, `ltCount lam = 1`
  if and only if `lam` is a staircase `YoungDiagram.staircase k`.
- `Papers.arxiv_2610_29291.extStaircase`,
  `Papers.arxiv_2610_29291.ltCount_extStaircase`: **Proposition 4.6**, extended staircase
  formula `ltCount (extStaircase k t) = t! * (t + 1)^k`.

## Source correspondence

Corresponds to Section 4 of Daugherty et al. (`arXiv:2610.29291`).
-/

@[expose] public section

namespace Papers.arxiv_2610_29291

open scoped BigOperators Finset Nat
open YoungDiagram (IsLatin LatinTableau ltCount ltCount_def isLatin_iff_ltCount_pos)

/-! ### Helper Transport and First-Row Erasure on Latin Tableaux -/

/-- Transport a `LatinTableau` along an equality of Young diagrams `h : lam₁ = lam₂`. -/
def castLatinTableau {lam₁ lam₂ : YoungDiagram} (h : lam₁ = lam₂) (T : LatinTableau lam₁) :
    LatinTableau lam₂ :=
  h ▸ T

/-- Entrywise evaluation of `castLatinTableau h T` agrees with `T.val`. -/
@[simp]
theorem castLatinTableau_val {lam₁ lam₂ : YoungDiagram} (h : lam₁ = lam₂)
    (T : LatinTableau lam₁) (i j : ℕ) : (castLatinTableau h T).val i j = T.val i j := by
  subst h
  rfl

/-- Delete row `0` from a `LatinTableau lam` and shift remaining rows up by `1`. -/
def eraseFirstRowTableau {lam : YoungDiagram} (T : LatinTableau lam) :
    LatinTableau lam.eraseFirstRow :=
  LatinTableau.mkOfRowIcc
    (fun i j ↦ if (i, j) ∈ lam.eraseFirstRow then T.val (i + 1) j else 0)
    (fun i j hij ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hij)
    (fun i j hij ↦ by
      simp only [hij, ↓reduceIte, YoungDiagram.rowLen_eraseFirstRow]
      exact T.val_mem_Icc_rowLen (YoungDiagram.mem_eraseFirstRow.mp hij))
    (fun i j₁ hj₁ j₂ hj₂ heq ↦ by
      change (i, j₁) ∈ lam.eraseFirstRow at hj₁
      change (i, j₂) ∈ lam.eraseFirstRow at hj₂
      simp only [hj₁, hj₂, ↓reduceIte] at heq
      exact T.row_injOn (i + 1) (YoungDiagram.mem_eraseFirstRow.mp hj₁)
        (YoungDiagram.mem_eraseFirstRow.mp hj₂) heq)
    (fun j i₁ hi₁ i₂ hi₂ heq ↦ by
      change (i₁, j) ∈ lam.eraseFirstRow at hi₁
      change (i₂, j) ∈ lam.eraseFirstRow at hi₂
      simp only [hi₁, hi₂, ↓reduceIte] at heq
      have h := T.col_injOn j (YoungDiagram.mem_eraseFirstRow.mp hi₁)
        (YoungDiagram.mem_eraseFirstRow.mp hi₂) heq
      omega)

/-- Entry `(i, j)` of `eraseFirstRowTableau T` is `T.val (i + 1) j` inside `lam.eraseFirstRow`.
-/
@[simp]
theorem eraseFirstRowTableau_val {lam : YoungDiagram} (T : LatinTableau lam) (i j : ℕ) :
    (eraseFirstRowTableau T).val i j =
      if (i, j) ∈ lam.eraseFirstRow then T.val (i + 1) j else 0 :=
  LatinTableau.mkOfRowIcc_val _ _ _ _ _ i j

/-- For `(i, j) ∈ lam.eraseFirstRow`, `(eraseFirstRowTableau T).val i j = T.val (i + 1) j`. -/
theorem eraseFirstRowTableau_val_of_mem {lam : YoungDiagram} (T : LatinTableau lam)
    {i j : ℕ} (h : (i, j) ∈ lam.eraseFirstRow) :
    (eraseFirstRowTableau T).val i j = T.val (i + 1) j := by
  simp [h]

/-! ### Proposition 4.4: Two-Row Diagrams `(n, k)` -/

/-- Antitonicity helper for `twoRowDiagram`. -/
theorem twoRowDiagram_anti {n k : ℕ} (hkn : k ≤ n) : Antitone ![n, k] := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | exact le_rfl | exact absurd hab (by decide) | exact hkn

/-- Two-row Young diagram `(n, k)` for `k ≤ n` (specializing to `(n)` when `k = 0`). -/
def twoRowDiagram (n k : ℕ) (hkn : k ≤ n) : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![n, k] (twoRowDiagram_anti hkn)

/-- Row lengths of `twoRowDiagram n k hkn` are `n`, `k`, and `0` thereafter. -/
@[simp]
theorem rowLen_twoRowDiagram {n k : ℕ} (hkn : k ≤ n) (i : ℕ) :
    (twoRowDiagram n k hkn).rowLen i = if i = 0 then n else if i = 1 then k else 0 := by
  rcases i with _ | _ | i
  · simpa [twoRowDiagram] using
      YoungDiagram.rowLen_ofRowLensFin _ (twoRowDiagram_anti hkn) ⟨0, by decide⟩
  · simpa [twoRowDiagram] using
      YoungDiagram.rowLen_ofRowLensFin _ (twoRowDiagram_anti hkn) ⟨1, by decide⟩
  · exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ (twoRowDiagram_anti hkn)
      (by omega : 2 ≤ i + 2)

private noncomputable def liftSubPerm {k n : ℕ} (hkn : k ≤ n) (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun x : Fin n ↦ if hx : x.val < k then Fin.castLE hkn (σ ⟨x.val, hx⟩) else x)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b heq ↦ by
      dsimp only at heq
      by_cases ha : a.val < k <;> by_cases hb : b.val < k
      · simp only [ha, hb, ↓reduceDIte] at heq
        have hσ := σ.injective (Fin.castLE_injective hkn heq)
        exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) hσ)
      · simp only [ha, hb, ↓reduceDIte] at heq
        have hlt : (Fin.castLE hkn (σ ⟨a.val, ha⟩)).val < k := (σ ⟨a.val, ha⟩).isLt
        have heqv := congrArg Fin.val heq
        omega
      · simp only [ha, hb, ↓reduceDIte] at heq
        have hlt : (Fin.castLE hkn (σ ⟨b.val, hb⟩)).val < k := (σ ⟨b.val, hb⟩).isLt
        have heqv := congrArg Fin.val heq
        omega
      · simp only [ha, hb, ↓reduceDIte] at heq
        exact heq, rfl⟩)

private theorem liftSubPerm_castLE {k n : ℕ} (hkn : k ≤ n) (σ : Equiv.Perm (Fin k))
    (j : Fin k) :
    liftSubPerm hkn σ (Fin.castLE hkn j) = Fin.castLE hkn (σ j) := by
  simp [liftSubPerm, j.isLt]

private theorem card_perm_fixing {n : ℕ} (S : Finset (Fin n)) :
    Fintype.card { π : Equiv.Perm (Fin n) // ∀ x ∈ S, π x = x } = (n - S.card)! := by
  classical
  let e : { π : Equiv.Perm (Fin n) // ∀ x ∈ S, π x = x } ≃ Equiv.Perm { x : Fin n // x ∉ S } :=
    { toFun := fun ⟨π, hfix⟩ ↦
        { toFun := fun ⟨x, hx⟩ ↦ ⟨π x, fun hmem ↦ hx (by
            have hinv := hfix (π x) hmem
            have := π.injective hinv
            rwa [this] at hmem)⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨π.symm x, fun hmem ↦ hx (by
            have hinv := hfix (π.symm x) hmem
            have hsym : π.symm x = x := by
              rw [π.apply_symm_apply x] at hinv
              exact hinv.symm
            rwa [hsym] at hmem)⟩
          left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (π.symm_apply_apply x)
          right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (π.apply_symm_apply x) }
      invFun := fun ρ ↦
        ⟨{ toFun := fun x ↦ if hx : x ∈ S then x else (ρ ⟨x, hx⟩).1
           invFun := fun x ↦ if hx : x ∈ S then x else (ρ.symm ⟨x, hx⟩).1
           left_inv := fun x ↦ by
             by_cases hx : x ∈ S
             · simp [hx]
             · simp [hx, (ρ ⟨x, hx⟩).2]
           right_inv := fun x ↦ by
             by_cases hx : x ∈ S
             · simp [hx]
             · simp [hx, (ρ.symm ⟨x, hx⟩).2] },
          fun x hx ↦ by simp [hx]⟩
      left_inv := fun ⟨π, hfix⟩ ↦ by
        ext x
        by_cases hx : x ∈ S
        · simp [hx, hfix x hx]
        · simp [hx]
      right_inv := fun ρ ↦ by
        ext ⟨x, hx⟩
        simp [hx] }
  rw [Fintype.card_congr e, Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_coe]

/-- Inclusion–exclusion formula for two-row diagrams: for `k ≤ n`,
`(ltCount (twoRowDiagram n k hkn) : ℤ)` equals
`k! * ∑ i ∈ Finset.range (k + 1), (-1)^i * C(k, i) * (n - i)!`. -/
theorem ltCount_twoRowDiagram {n k : ℕ} (hkn : k ≤ n) :
    (ltCount (twoRowDiagram n k hkn) : ℤ) =
      (k ! : ℤ) * ∑ i ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ i * (Nat.choose k i : ℤ) * ((n - i)! : ℤ) := by
  classical
  let lam := twoRowDiagram n k hkn
  let Der := { π : Equiv.Perm (Fin n) // ∀ j : Fin k, π (Fin.castLE hkn j) ≠ Fin.castLE hkn j }
  have hrow0 : lam.rowLen 0 = n := by simp [lam]
  have hrow1 : lam.rowLen 1 = k := by simp [lam]
  have hmem_row0 : ∀ j : Fin n, (0, j.val) ∈ lam := fun j ↦
    YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [hrow0]; exact j.isLt)
  have hmem_row1 : ∀ j : Fin k, (1, j.val) ∈ lam := fun j ↦
    YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [hrow1]; exact j.isLt)
  let bwd : Equiv.Perm (Fin k) × Der → LatinTableau lam := fun ⟨σ, ⟨π, hπ⟩⟩ ↦
    let τ : Equiv.Perm (Fin n) := π.trans (liftSubPerm hkn σ)
    LatinTableau.mkOfRowIcc
      (fun i j ↦ if h : i = 0 ∧ j < n then (τ ⟨j, h.2⟩).val + 1
        else if h : i = 1 ∧ j < k then (σ ⟨j, h.2⟩).val + 1 else 0)
      (fun i j hij ↦ by
        rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_twoRowDiagram] at hij
        split_ifs at hij ⊢ with h0 h1 <;> omega)
      (fun i j hij ↦ by
        rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_twoRowDiagram] at hij
        by_cases h0 : i = 0 ∧ j < n
        · rcases h0 with ⟨rfl, hjn⟩
          simp only [hjn, and_self, ↓reduceDIte, hrow0, Finset.mem_Icc]
          exact ⟨Nat.succ_pos _, (τ ⟨j, hjn⟩).isLt⟩
        · by_cases h1 : i = 1 ∧ j < k
          · rcases h1 with ⟨rfl, hjk⟩
            simp only [h0, hjk, and_self, ↓reduceDIte, hrow1, Finset.mem_Icc]
            exact ⟨Nat.succ_pos _, (σ ⟨j, hjk⟩).isLt⟩
          · exfalso
            split_ifs at hij <;> omega)
      (fun i j₁ hj₁ j₂ hj₂ heq ↦ by
        change (i, j₁) ∈ lam at hj₁
        change (i, j₂) ∈ lam at hj₂
        rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_twoRowDiagram] at hj₁ hj₂
        by_cases hi0 : i = 0
        · subst hi0
          simp only [↓reduceIte] at hj₁ hj₂
          simp only [hj₁, hj₂, and_self, ↓reduceDIte] at heq
          have hfin : τ ⟨j₁, hj₁⟩ = τ ⟨j₂, hj₂⟩ := Fin.ext (by omega)
          exact congrArg Fin.val (τ.injective hfin)
        · by_cases hi1 : i = 1
          · subst hi1
            simp only [Nat.one_ne_zero, ↓reduceIte] at hj₁ hj₂
            simp only [hi0, hj₁, hj₂, and_self, ↓reduceDIte, false_and] at heq
            have hfin : σ ⟨j₁, hj₁⟩ = σ ⟨j₂, hj₂⟩ := Fin.ext (by omega)
            exact congrArg Fin.val (σ.injective hfin)
          · simp only [hi0, hi1, ↓reduceIte] at hj₁
            omega)
      (fun j i₁ hi₁ i₂ hi₂ heq ↦ by
        change (i₁, j) ∈ lam at hi₁
        change (i₂, j) ∈ lam at hi₂
        rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_twoRowDiagram] at hi₁ hi₂
        rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
        · have hi10 : i₁ = 0 ∧ i₂ = 1 := by split_ifs at hi₁ hi₂ <;> omega
          rcases hi10 with ⟨rfl, rfl⟩
          have hj_lt : j < k := by simpa [lam] using hi₂
          have hjn : j < n := hj_lt.trans_le hkn
          have heqv : (τ ⟨j, hjn⟩).val = (σ ⟨j, hj_lt⟩).val := by
            simp only [hjn, hj_lt, and_self, ↓reduceDIte, Nat.one_ne_zero, false_and] at heq
            omega
          have hτ_eq : liftSubPerm hkn σ (π (Fin.castLE hkn ⟨j, hj_lt⟩)) =
              liftSubPerm hkn σ (Fin.castLE hkn ⟨j, hj_lt⟩) := by
            rw [liftSubPerm_castLE]
            exact Fin.ext heqv
          exact absurd ((liftSubPerm hkn σ).injective hτ_eq) (hπ ⟨j, hj_lt⟩)
        · rfl
        · have hi21 : i₂ = 0 ∧ i₁ = 1 := by split_ifs at hi₁ hi₂ <;> omega
          rcases hi21 with ⟨rfl, rfl⟩
          have hj_lt : j < k := by simpa [lam] using hi₁
          have hjn : j < n := hj_lt.trans_le hkn
          have heqv : (σ ⟨j, hj_lt⟩).val = (τ ⟨j, hjn⟩).val := by
            simp only [hjn, hj_lt, and_self, ↓reduceDIte, Nat.one_ne_zero, false_and] at heq
            omega
          have hτ_eq : liftSubPerm hkn σ (π (Fin.castLE hkn ⟨j, hj_lt⟩)) =
              liftSubPerm hkn σ (Fin.castLE hkn ⟨j, hj_lt⟩) := by
            rw [liftSubPerm_castLE]
            exact Fin.ext heqv.symm
          exact absurd ((liftSubPerm hkn σ).injective hτ_eq) (hπ ⟨j, hj_lt⟩))
  have hbwd_val : ∀ (p : Equiv.Perm (Fin k) × Der) (i j : ℕ),
      (bwd p).val i j =
        if h : i = 0 ∧ j < n then ((p.2.1.trans (liftSubPerm hkn p.1)) ⟨j, h.2⟩).val + 1
        else if h : i = 1 ∧ j < k then (p.1 ⟨j, h.2⟩).val + 1 else 0 :=
    fun p i j ↦ LatinTableau.mkOfRowIcc_val _ _ _ _ _ i j
  let row1Perm : LatinTableau lam → Equiv.Perm (Fin k) := fun T ↦
    Equiv.ofBijective
      (fun j : Fin k ↦ ⟨T.val 1 j.val - 1, by
        have hIcc := T.val_mem_Icc_rowLen (hmem_row1 j)
        rw [hrow1] at hIcc
        have := Finset.mem_Icc.mp hIcc
        omega⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b heq ↦ by
        have ha := (Finset.mem_Icc.mp (T.val_mem_Icc_rowLen (hmem_row1 a))).1
        have hb := (Finset.mem_Icc.mp (T.val_mem_Icc_rowLen (hmem_row1 b))).1
        have hv : T.val 1 a.val - 1 = T.val 1 b.val - 1 := congrArg Fin.val heq
        have hval : T.val 1 a.val = T.val 1 b.val := by omega
        exact Fin.ext (T.row_injOn 1 (hmem_row1 a) (hmem_row1 b) hval), rfl⟩)
  let row0Perm : LatinTableau lam → Equiv.Perm (Fin n) := fun T ↦
    Equiv.ofBijective
      (fun j : Fin n ↦ ⟨T.val 0 j.val - 1, by
        have hIcc := T.val_mem_Icc_rowLen (hmem_row0 j)
        rw [hrow0] at hIcc
        have := Finset.mem_Icc.mp hIcc
        omega⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b heq ↦ by
        have ha := (Finset.mem_Icc.mp (T.val_mem_Icc_rowLen (hmem_row0 a))).1
        have hb := (Finset.mem_Icc.mp (T.val_mem_Icc_rowLen (hmem_row0 b))).1
        have hv : T.val 0 a.val - 1 = T.val 0 b.val - 1 := congrArg Fin.val heq
        have hval : T.val 0 a.val = T.val 0 b.val := by omega
        exact Fin.ext (T.row_injOn 0 (hmem_row0 a) (hmem_row0 b) hval), rfl⟩)
  have hrow1Perm_val : ∀ (T : LatinTableau lam) (j : Fin k),
      (row1Perm T j).val = T.val 1 j.val - 1 := fun _ _ ↦ rfl
  have hrow0Perm_val : ∀ (T : LatinTableau lam) (j : Fin n),
      (row0Perm T j).val = T.val 0 j.val - 1 := fun _ _ ↦ rfl
  let fwd : LatinTableau lam → Equiv.Perm (Fin k) × Der := fun T ↦
    let σ := row1Perm T
    let τ := row0Perm T
    let π : Equiv.Perm (Fin n) := τ.trans (liftSubPerm hkn σ).symm
    have hπ : ∀ j : Fin k, π (Fin.castLE hkn j) ≠ Fin.castLE hkn j := fun j heq ↦ by
      have heq' : τ (Fin.castLE hkn j) = liftSubPerm hkn σ (Fin.castLE hkn j) :=
        (Equiv.symm_apply_eq (liftSubPerm hkn σ)).mp heq
      rw [liftSubPerm_castLE] at heq'
      have h01 := T.col_ne (hmem_row0 (Fin.castLE hkn j)) (hmem_row1 j) (by decide)
      have ha := (Finset.mem_Icc.mp (T.val_mem_Icc_rowLen
        (hmem_row0 (Fin.castLE hkn j)))).1
      have hb := (Finset.mem_Icc.mp (T.val_mem_Icc_rowLen (hmem_row1 j))).1
      have hv : (τ (Fin.castLE hkn j)).val = (Fin.castLE hkn (σ j)).val :=
        congrArg Fin.val heq'
      dsimp only [τ, σ] at hv
      rw [hrow0Perm_val, Fin.val_castLE, Fin.val_castLE, hrow1Perm_val] at hv
      rw [Fin.val_castLE] at ha
      have hval : T.val 0 (Fin.castLE hkn j).val = T.val 1 j.val := by
        rw [Fin.val_castLE]
        omega
      exact h01 hval
    (σ, ⟨π, hπ⟩)
  have e : LatinTableau lam ≃ Equiv.Perm (Fin k) × Der :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun T ↦ by
        ext i j
        rw [hbwd_val (fwd T)]
        by_cases hij : (i, j) ∈ lam
        · have hmem := YoungDiagram.mem_iff_lt_rowLen.mp hij
          rw [rowLen_twoRowDiagram] at hmem
          by_cases hi0 : i = 0
          · subst hi0
            simp only [↓reduceIte] at hmem
            have ha := (Finset.mem_Icc.mp (T.val_mem_Icc_rowLen (hmem_row0 ⟨j, hmem⟩))).1
            rw [dite_eq_left ⟨rfl, hmem⟩]
            change ((row0Perm T).trans (liftSubPerm hkn (row1Perm T)).symm |>.trans
              (liftSubPerm hkn (row1Perm T)) ⟨j, hmem⟩).val + 1 = T.val 0 j
            rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply, hrow0Perm_val]
            dsimp only at ha ⊢
            omega
          · by_cases hi1 : i = 1
            · subst hi1
              simp only [Nat.one_ne_zero, ↓reduceIte] at hmem
              have hb := (Finset.mem_Icc.mp (T.val_mem_Icc_rowLen (hmem_row1 ⟨j, hmem⟩))).1
              rw [dite_eq_right (by omega), dite_eq_left ⟨rfl, hmem⟩]
              change (row1Perm T ⟨j, hmem⟩).val + 1 = T.val 1 j
              rw [hrow1Perm_val]
              dsimp only at hb ⊢
              omega
            · simp only [hi0, hi1, ↓reduceIte] at hmem
              omega
        · rw [T.val_eq_zero_of_notMem i j hij]
          rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_twoRowDiagram] at hij
          split_ifs at hij ⊢ <;> first | rfl | omega
      right_inv := fun ⟨σ, ⟨π, hπ⟩⟩ ↦ by
        have hσ : row1Perm (bwd (σ, ⟨π, hπ⟩)) = σ := by
          ext j
          rw [hrow1Perm_val, hbwd_val (σ, ⟨π, hπ⟩), dite_eq_right (by omega),
            dite_eq_left ⟨rfl, j.isLt⟩, Nat.add_sub_cancel]
        have hτ : row0Perm (bwd (σ, ⟨π, hπ⟩)) = π.trans (liftSubPerm hkn σ) := by
          ext j
          rw [hrow0Perm_val, hbwd_val (σ, ⟨π, hπ⟩), dite_eq_left ⟨rfl, j.isLt⟩,
            Nat.add_sub_cancel]
        refine Prod.ext hσ (Subtype.ext ?_)
        change (row0Perm (bwd (σ, ⟨π, hπ⟩))).trans
          (liftSubPerm hkn (row1Perm (bwd (σ, ⟨π, hπ⟩)))).symm = π
        rw [hσ, hτ, Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl] }
  rw [ltCount_def, Fintype.card_congr e, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
    Nat.cast_mul]
  congr 1
  let U : Finset (Equiv.Perm (Fin n)) := Finset.univ
  have hder : (Fintype.card Der : ℤ) =
      ∑ X : Finset (Fin k),
        (-1 : ℤ) ^ X.card *
          ((Fintype.card { π : Equiv.Perm (Fin n) //
            ∀ j ∈ X, π (Fin.castLE hkn j) = Fin.castLE hkn j } : ℕ) : ℤ) := by
    have hcard_der : Fintype.card Der =
        (U.filter fun π ↦ ∀ j : Fin k, π (Fin.castLE hkn j) ≠ Fin.castLE hkn j).card := by
      rw [Fintype.card_subtype]
    rw [hcard_der]
    let bad (π : Equiv.Perm (Fin n)) : Finset (Fin k) :=
      Finset.univ.filter fun j ↦ π (Fin.castLE hkn j) = Fin.castLE hkn j
    have hie : ((U.filter fun π ↦ ∀ j : Fin k, π (Fin.castLE hkn j) ≠ Fin.castLE hkn j).card :
        ℤ) = ∑ π ∈ U, ∑ X ∈ (bad π).powerset, (-1 : ℤ) ^ X.card := by
      simp_rw [Finset.sum_powerset_neg_one_pow_card]
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      have heq_bad : (bad π = ∅) ↔ ∀ j : Fin k, π (Fin.castLE hkn j) ≠ Fin.castLE hkn j := by
        simp [bad, Finset.eq_empty_iff_forall_notMem]
      by_cases h : ∀ j : Fin k, π (Fin.castLE hkn j) ≠ Fin.castLE hkn j
      · rw [ite_eq_left_iff.mpr fun h' ↦ absurd (heq_bad.mpr h) h',
          ite_eq_left_iff.mpr fun h' ↦ absurd h h']
      · rw [ite_eq_right_iff.mpr fun h' ↦ absurd (heq_bad.mp h') h,
          ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    rw [hie]
    have hswap : (∑ π ∈ U, ∑ X ∈ (bad π).powerset, (-1 : ℤ) ^ X.card) =
        ∑ X : Finset (Fin k),
          (-1 : ℤ) ^ X.card *
            ((U.filter fun π ↦ ∀ j ∈ X, π (Fin.castLE hkn j) = Fin.castLE hkn j).card : ℤ) := by
      have h1 : (∑ π ∈ U, ∑ X ∈ (bad π).powerset, (-1 : ℤ) ^ X.card) =
          ∑ π ∈ U, ∑ X : Finset (Fin k),
            if ∀ j ∈ X, π (Fin.castLE hkn j) = Fin.castLE hkn j then (-1 : ℤ) ^ X.card else 0 := by
        refine Finset.sum_congr rfl fun π _ ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext X
        simp [bad, Finset.subset_iff]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    congr 2
    rw [← Fintype.card_subtype]
  rw [hder]
  have hterm : ∀ X : Finset (Fin k),
      ((Fintype.card { π : Equiv.Perm (Fin n) //
        ∀ j ∈ X, π (Fin.castLE hkn j) = Fin.castLE hkn j } : ℕ) : ℤ) =
        ((n - X.card)! : ℤ) := fun X ↦ by
    congr 1
    let S := X.image (Fin.castLE hkn)
    have hcardS : S.card = X.card :=
      Finset.card_image_of_injective X (Fin.castLE_injective hkn)
    have hfix : Fintype.card { π : Equiv.Perm (Fin n) //
        ∀ j ∈ X, π (Fin.castLE hkn j) = Fin.castLE hkn j } =
        Fintype.card { π : Equiv.Perm (Fin n) // ∀ x ∈ S, π x = x } := by
      refine Fintype.card_congr ?_
      exact
        { toFun := fun ⟨π, h⟩ ↦ ⟨π, fun x hx ↦ by
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
            exact h j hj⟩
          invFun := fun ⟨π, h⟩ ↦ ⟨π, fun j hj ↦ h _ (Finset.mem_image_of_mem _ hj)⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [hfix, card_perm_fixing S, hcardS]
  simp_rw [hterm]
  have hmaps : ∀ X ∈ (Finset.univ : Finset (Finset (Fin k))),
      X.card ∈ Finset.range (k + 1) := fun X _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using X.card_le_univ))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfilt : ((Finset.univ : Finset (Finset (Fin k))).filter fun X ↦ X.card = i) =
      (Finset.univ : Finset (Fin k)).powersetCard i := by
    ext X
    simp [Finset.mem_powersetCard]
  rw [hfilt]
  have hconst : ∑ X ∈ (Finset.univ : Finset (Fin k)).powersetCard i,
      (-1 : ℤ) ^ X.card * ((n - X.card)! : ℤ) =
      ∑ _ ∈ (Finset.univ : Finset (Fin k)).powersetCard i,
        (-1 : ℤ) ^ i * ((n - i)! : ℤ) :=
    Finset.sum_congr rfl fun X hX ↦ by rw [(Finset.mem_powersetCard.mp hX).2]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-! ### Proposition 4.5: Unique Latin Tableau Iff Staircase -/

private theorem rowLen_staircase (k i : ℕ) :
    (YoungDiagram.staircase k).rowLen i = k - i := by
  rw [YoungDiagram.staircase_def, YoungDiagram.rowLen_shiftedStaircase, zero_add]
  split_ifs with hi
  · rfl
  · omega

private theorem eraseFirstRow_staircase (k : ℕ) :
    (YoungDiagram.staircase k).eraseFirstRow = YoungDiagram.staircase (k - 1) := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  rw [YoungDiagram.rowLen_eraseFirstRow, rowLen_staircase, rowLen_staircase]
  omega

/-- Every cell `(i, j)` of a Latin tableau `T` on `YoungDiagram.staircase k` is uniquely forced to
equal `k - i - j`. -/
theorem val_staircase_tableau {k : ℕ} (T : LatinTableau (YoungDiagram.staircase k))
    {i j : ℕ} (h : (i, j) ∈ YoungDiagram.staircase k) :
    T.val i j = k - i - j := by
  induction k generalizing i j with
  | zero =>
    rw [YoungDiagram.staircase_zero] at h
    exact absurd h (YoungDiagram.notMem_bot _)
  | succ k ih =>
    have hlt : i + j < k + 1 := by
      have hm := YoungDiagram.mem_iff_lt_rowLen.mp h
      rw [rowLen_staircase] at hm
      omega
    have hT_cast : (YoungDiagram.staircase (k + 1)).eraseFirstRow = YoungDiagram.staircase k := by
      rw [eraseFirstRow_staircase, Nat.add_sub_cancel]
    rcases i with _ | i
    · have htail : ∀ {a b : ℕ}, (a + 1, b) ∈ YoungDiagram.staircase (k + 1) →
          T.val (a + 1) b = k - a - b := fun {a b} hab ↦ by
        have hm_er : (a, b) ∈ (YoungDiagram.staircase (k + 1)).eraseFirstRow :=
          YoungDiagram.mem_eraseFirstRow.mpr hab
        have hm_k : (a, b) ∈ YoungDiagram.staircase k := hT_cast ▸ hm_er
        have heq := ih (castLatinTableau hT_cast (eraseFirstRowTableau T)) hm_k
        rw [castLatinTableau_val, eraseFirstRowTableau_val_of_mem T hm_er] at heq
        exact heq
      have hdesc : ∀ d : ℕ, d ≤ k → T.val 0 (k - d) = d + 1 := by
        intro d
        induction d using Nat.strong_induction_on with
        | ind d ihd =>
          intro hd
          have hv_mem : d + 1 ∈ Finset.Icc 1 ((YoungDiagram.staircase (k + 1)).rowLen 0) := by
            rw [rowLen_staircase, Nat.sub_zero, Finset.mem_Icc]
            omega
          rw [← T.row_image_eq_Icc 0] at hv_mem
          obtain ⟨c, hc, hval⟩ := Finset.mem_image.mp hv_mem
          have hc_lt : c < k + 1 := by
            rw [Finset.mem_range, rowLen_staircase, Nat.sub_zero] at hc
            exact hc
          have hnot_gt : ¬ k - d < c := fun hjc ↦ by
            have hd' : k - c < d := by omega
            have hih := ihd (k - c) hd' (by omega)
            rw [show k - (k - c) = c by omega] at hih
            omega
          have hnot_lt : ¬ c < k - d := fun hcj ↦ by
            have hmem_sub : (k - d - c, c) ∈ YoungDiagram.staircase (k + 1) :=
              YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [rowLen_staircase]; omega)
            have hval_sub : T.val (k - d - c) c = d + 1 := by
              have hst := htail (a := k - d - c - 1) (b := c)
                (by rwa [show k - d - c - 1 + 1 = k - d - c by omega])
              rw [show k - d - c - 1 + 1 = k - d - c by omega] at hst
              omega
            have h0_mem : (0, c) ∈ YoungDiagram.staircase (k + 1) :=
              YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [rowLen_staircase]; omega)
            have hne_col := T.col_ne h0_mem hmem_sub (by omega)
            omega
          have hceq : c = k - d := by omega
          rw [← hceq, hval]
      have hres := hdesc (k - j) (Nat.sub_le k j)
      rw [Nat.sub_sub_self (by omega)] at hres
      omega
    · have hm_er : (i, j) ∈ (YoungDiagram.staircase (k + 1)).eraseFirstRow :=
        YoungDiagram.mem_eraseFirstRow.mpr h
      have hm_k : (i, j) ∈ YoungDiagram.staircase k := hT_cast ▸ hm_er
      have heq := ih (castLatinTableau hT_cast (eraseFirstRowTableau T)) hm_k
      rw [castLatinTableau_val, eraseFirstRowTableau_val_of_mem T hm_er] at heq
      omega

/-- Every staircase `YoungDiagram.staircase k` admits a unique Latin tableau (`ltCount = 1`). -/
theorem ltCount_staircase (k : ℕ) : ltCount (YoungDiagram.staircase k) = 1 := by
  have hstrict : (YoungDiagram.staircase k).IsStrictPartition :=
    isStrictPartition_and_isWide_indecomposable_iff_staircase.mpr ⟨k, rfl⟩ |>.1
  obtain ⟨T₀⟩ := YoungDiagram.isLatin_iff.mp (isLatin_of_isStrictPartition hstrict)
  have hsub : Subsingleton (LatinTableau (YoungDiagram.staircase k)) := ⟨fun T₁ T₂ ↦ by
    ext i j
    by_cases h : (i, j) ∈ YoungDiagram.staircase k
    · rw [val_staircase_tableau T₁ h, val_staircase_tableau T₂ h]
    · rw [T₁.val_eq_zero_of_notMem i j h, T₂.val_eq_zero_of_notMem i j h]⟩
  have huniq : Unique (LatinTableau (YoungDiagram.staircase k)) :=
    { default := T₀, uniq := fun T ↦ Subsingleton.elim T T₀ }
  rw [ltCount_def, Fintype.card_unique]

private theorem two_le_ltCount_of_rowLen_eq {lam : YoungDiagram} (hlat : IsLatin lam)
    {r : ℕ} (hr : r + 1 < lam.colLen 0) (heq : lam.rowLen r = lam.rowLen (r + 1)) :
    2 ≤ ltCount lam := by
  obtain ⟨T⟩ := YoungDiagram.isLatin_iff.mp hlat
  let T' : LatinTableau lam :=
    LatinTableau.mkOfRowIcc
      (fun i j ↦ if i = r then T.val (r + 1) j else if i = r + 1 then T.val r j else T.val i j)
      (fun i j hij ↦ by
        split_ifs with h1 h2
        · subst i
          have hnot : (r + 1, j) ∉ lam := fun hm ↦ hij (YoungDiagram.mem_iff_lt_rowLen.mpr
            (heq ▸ YoungDiagram.mem_iff_lt_rowLen.mp hm))
          exact T.val_eq_zero_of_notMem (r + 1) j hnot
        · subst i
          have hnot : (r, j) ∉ lam := fun hm ↦ hij (YoungDiagram.mem_iff_lt_rowLen.mpr
            (heq.symm ▸ YoungDiagram.mem_iff_lt_rowLen.mp hm))
          exact T.val_eq_zero_of_notMem r j hnot
        · exact T.val_eq_zero_of_notMem i j hij)
      (fun i j hij ↦ by
        split_ifs with h1 h2
        · subst i
          have hm : (r + 1, j) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr
            (heq ▸ YoungDiagram.mem_iff_lt_rowLen.mp hij)
          simpa [heq] using T.val_mem_Icc_rowLen hm
        · subst i
          have hm : (r, j) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr
            (heq.symm ▸ YoungDiagram.mem_iff_lt_rowLen.mp hij)
          simpa [← heq] using T.val_mem_Icc_rowLen hm
        · exact T.val_mem_Icc_rowLen hij)
      (fun i j₁ hj₁ j₂ hj₂ hval ↦ by
        change (i, j₁) ∈ lam at hj₁
        change (i, j₂) ∈ lam at hj₂
        dsimp only at hval
        split_ifs at hval with h1 h2
        · subst i
          have h₁' : (r + 1, j₁) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr
            (heq ▸ YoungDiagram.mem_iff_lt_rowLen.mp hj₁)
          have h₂' : (r + 1, j₂) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr
            (heq ▸ YoungDiagram.mem_iff_lt_rowLen.mp hj₂)
          exact T.row_injOn (r + 1) h₁' h₂' hval
        · subst i
          have h₁' : (r, j₁) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr
            (heq.symm ▸ YoungDiagram.mem_iff_lt_rowLen.mp hj₁)
          have h₂' : (r, j₂) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr
            (heq.symm ▸ YoungDiagram.mem_iff_lt_rowLen.mp hj₂)
          exact T.row_injOn r h₁' h₂' hval
        · exact T.row_injOn i hj₁ hj₂ hval)
      (fun j i₁ hi₁ i₂ hi₂ hval ↦ by
        change (i₁, j) ∈ lam at hi₁
        change (i₂, j) ∈ lam at hi₂
        dsimp only at hval
        let sw : ℕ → ℕ := fun i ↦ if i = r then r + 1 else if i = r + 1 then r else i
        have hsw_inj : Function.Injective sw := by
          intro a b hab
          dsimp [sw] at hab
          split_ifs at hab <;> omega
        have hmem_sw : ∀ i, (i, j) ∈ lam → (sw i, j) ∈ lam := fun i hi ↦ by
          dsimp [sw]
          split_ifs with h1 h2
          · subst i
            exact YoungDiagram.mem_iff_lt_rowLen.mpr (heq ▸ YoungDiagram.mem_iff_lt_rowLen.mp hi)
          · subst i
            exact YoungDiagram.mem_iff_lt_rowLen.mpr
              (heq.symm ▸ YoungDiagram.mem_iff_lt_rowLen.mp hi)
          · exact hi
        have hval_sw : ∀ i,
            (if i = r then T.val (r + 1) j else if i = r + 1 then T.val r j else T.val i j) =
              T.val (sw i) j := fun i ↦ by
          dsimp only [sw]
          split_ifs <;> rfl
        have hval' : T.val (sw i₁) j = T.val (sw i₂) j := by
          rw [← hval_sw i₁, ← hval_sw i₂]
          exact hval
        exact hsw_inj (T.col_injOn j (hmem_sw i₁ hi₁) (hmem_sw i₂ hi₂) hval'))
  have hne : T ≠ T' := fun hEq ↦ by
    have hmem0 : (r, 0) ∈ lam := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    have hmem1 : (r + 1, 0) ∈ lam := YoungDiagram.mem_iff_lt_colLen.mpr hr
    have hT'_val : T'.val r 0 = T.val (r + 1) 0 :=
      (LatinTableau.mkOfRowIcc_val _ _ _ _ _ r 0).trans (ite_eq_left rfl)
    have hv := congrArg (fun S : LatinTableau lam ↦ S.val r 0) hEq
    rw [hT'_val] at hv
    exact T.col_ne hmem0 hmem1 (by omega) hv
  rw [ltCount_def]
  exact Fintype.one_lt_card_iff.mpr ⟨T, T', hne⟩

private theorem two_le_ltCount_of_colLen_eq {lam : YoungDiagram} (hlat : IsLatin lam)
    {c : ℕ} (hc : c + 1 < lam.rowLen 0) (heq : lam.colLen c = lam.colLen (c + 1)) :
    2 ≤ ltCount lam := by
  obtain ⟨T⟩ := YoungDiagram.isLatin_iff.mp hlat
  let T' : LatinTableau lam :=
    LatinTableau.mkOfRowIcc
      (fun i j ↦ if j = c then T.val i (c + 1) else if j = c + 1 then T.val i c else T.val i j)
      (fun i j hij ↦ by
        split_ifs with h1 h2
        · subst j
          have hnot : (i, c + 1) ∉ lam := fun hm ↦ hij (YoungDiagram.mem_iff_lt_colLen.mpr
            (heq ▸ YoungDiagram.mem_iff_lt_colLen.mp hm))
          exact T.val_eq_zero_of_notMem i (c + 1) hnot
        · subst j
          have hnot : (i, c) ∉ lam := fun hm ↦ hij (YoungDiagram.mem_iff_lt_colLen.mpr
            (heq.symm ▸ YoungDiagram.mem_iff_lt_colLen.mp hm))
          exact T.val_eq_zero_of_notMem i c hnot
        · exact T.val_eq_zero_of_notMem i j hij)
      (fun i j hij ↦ by
        split_ifs with h1 h2
        · subst j
          have hm : (i, c + 1) ∈ lam := YoungDiagram.mem_iff_lt_colLen.mpr
            (heq ▸ YoungDiagram.mem_iff_lt_colLen.mp hij)
          exact T.val_mem_Icc_rowLen hm
        · subst j
          have hm : (i, c) ∈ lam := YoungDiagram.mem_iff_lt_colLen.mpr
            (heq.symm ▸ YoungDiagram.mem_iff_lt_colLen.mp hij)
          exact T.val_mem_Icc_rowLen hm
        · exact T.val_mem_Icc_rowLen hij)
      (fun i j₁ hj₁ j₂ hj₂ hval ↦ by
        change (i, j₁) ∈ lam at hj₁
        change (i, j₂) ∈ lam at hj₂
        dsimp only at hval
        let sw : ℕ → ℕ := fun j ↦ if j = c then c + 1 else if j = c + 1 then c else j
        have hsw_inj : Function.Injective sw := by
          intro a b hab
          dsimp [sw] at hab
          split_ifs at hab <;> omega
        have hmem_sw : ∀ j, (i, j) ∈ lam → (i, sw j) ∈ lam := fun j hj ↦ by
          dsimp [sw]
          split_ifs with h1 h2
          · subst j
            exact YoungDiagram.mem_iff_lt_colLen.mpr (heq ▸ YoungDiagram.mem_iff_lt_colLen.mp hj)
          · subst j
            exact YoungDiagram.mem_iff_lt_colLen.mpr
              (heq.symm ▸ YoungDiagram.mem_iff_lt_colLen.mp hj)
          · exact hj
        have hval_sw : ∀ j,
            (if j = c then T.val i (c + 1) else if j = c + 1 then T.val i c else T.val i j) =
              T.val i (sw j) := fun j ↦ by
          dsimp only [sw]
          split_ifs <;> rfl
        have hval' : T.val i (sw j₁) = T.val i (sw j₂) := by
          rw [← hval_sw j₁, ← hval_sw j₂]
          exact hval
        exact hsw_inj (T.row_injOn i (hmem_sw j₁ hj₁) (hmem_sw j₂ hj₂) hval'))
      (fun j i₁ hi₁ i₂ hi₂ hval ↦ by
        change (i₁, j) ∈ lam at hi₁
        change (i₂, j) ∈ lam at hi₂
        dsimp only at hval
        split_ifs at hval with h1 h2
        · subst j
          have h₁' : (i₁, c + 1) ∈ lam := YoungDiagram.mem_iff_lt_colLen.mpr
            (heq ▸ YoungDiagram.mem_iff_lt_colLen.mp hi₁)
          have h₂' : (i₂, c + 1) ∈ lam := YoungDiagram.mem_iff_lt_colLen.mpr
            (heq ▸ YoungDiagram.mem_iff_lt_colLen.mp hi₂)
          exact T.col_injOn (c + 1) h₁' h₂' hval
        · subst j
          have h₁' : (i₁, c) ∈ lam := YoungDiagram.mem_iff_lt_colLen.mpr
            (heq.symm ▸ YoungDiagram.mem_iff_lt_colLen.mp hi₁)
          have h₂' : (i₂, c) ∈ lam := YoungDiagram.mem_iff_lt_colLen.mpr
            (heq.symm ▸ YoungDiagram.mem_iff_lt_colLen.mp hi₂)
          exact T.col_injOn c h₁' h₂' hval
        · exact T.col_injOn j hi₁ hi₂ hval)
  have hne : T ≠ T' := fun hEq ↦ by
    have hmem0 : (0, c) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    have hmem1 : (0, c + 1) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr hc
    have hT'_val : T'.val 0 c = T.val 0 (c + 1) :=
      (LatinTableau.mkOfRowIcc_val _ _ _ _ _ 0 c).trans (ite_eq_left rfl)
    have hv := congrArg (fun S : LatinTableau lam ↦ S.val 0 c) hEq
    rw [hT'_val] at hv
    exact T.row_ne hmem0 hmem1 (by omega) hv
  rw [ltCount_def]
  exact Fintype.one_lt_card_iff.mpr ⟨T, T', hne⟩

/-- A Young diagram `lam` and its transpose `lam.transpose` are both strict partitions if and only
if `lam = YoungDiagram.staircase k` for some `k : ℕ`. -/
theorem isStrictPartition_and_transpose_iff_exists_staircase {lam : YoungDiagram} :
    lam.IsStrictPartition ∧ lam.transpose.IsStrictPartition ↔
      ∃ k : ℕ, lam = YoungDiagram.staircase k := by
  constructor
  · rintro ⟨hs, hst⟩
    have hrow_ge : ∀ i < lam.colLen 0, lam.colLen 0 - i ≤ lam.rowLen i := fun i hi ↦ by
      have hm : lam.colLen 0 - 1 - i < lam.colLen 0 := by omega
      have hsub := hs.add_rowLen_le_of_le (i := i) (j := lam.colLen 0 - 1) (by omega)
        (YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr
          (by omega : lam.colLen 0 - 1 < lam.colLen 0)))
      have hlast : 1 ≤ lam.rowLen (lam.colLen 0 - 1) :=
        YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
      omega
    have hcol_ge : ∀ j < lam.rowLen 0, lam.rowLen 0 - j ≤ lam.colLen j := fun j hj ↦ by
      have hcol_tr : lam.transpose.colLen 0 = lam.rowLen 0 := YoungDiagram.colLen_transpose lam 0
      have hrow_tr : ∀ a, lam.transpose.rowLen a = lam.colLen a := YoungDiagram.rowLen_transpose lam
      have hsub := hst.add_rowLen_le_of_le (i := j) (j := lam.rowLen 0 - 1) (by omega)
        (YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr
          (by rw [hcol_tr]; omega)))
      have hlast : 1 ≤ lam.colLen (lam.rowLen 0 - 1) :=
        YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
      rw [hrow_tr, hrow_tr] at hsub
      omega
    have h0_le : lam.colLen 0 ≤ lam.rowLen 0 := by
      rcases Nat.eq_zero_or_pos (lam.colLen 0) with h0 | hp
      · rw [h0]; exact Nat.zero_le _
      · simpa using hrow_ge 0 hp
    have h0_ge : lam.rowLen 0 ≤ lam.colLen 0 := by
      rcases Nat.eq_zero_or_pos (lam.rowLen 0) with h0 | hp
      · rw [h0]; exact Nat.zero_le _
      · simpa using hcol_ge 0 hp
    have hsq : lam.rowLen 0 = lam.colLen 0 := le_antisymm h0_ge h0_le
    refine ⟨lam.colLen 0, YoungDiagram.rowLen_injective (funext fun i ↦ ?_)⟩
    rw [rowLen_staircase]
    by_cases hi : i < lam.colLen 0
    · have hle_st := hrow_ge i hi
      have hpos : 0 < lam.rowLen i :=
        YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)
      have hle_top := hs.add_rowLen_le_of_le i.zero_le hpos
      omega
    · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (Nat.not_lt.mp hi)]
      omega
  · rintro ⟨k, rfl⟩
    have hs : (YoungDiagram.staircase k).IsStrictPartition :=
      (isStrictPartition_and_isWide_indecomposable_iff_staircase.mpr ⟨k, rfl⟩).1
    have hsym : (YoungDiagram.staircase k).transpose = YoungDiagram.staircase k := by
      ext ⟨i, j⟩
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, YoungDiagram.mem_iff_lt_rowLen,
        YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, rowLen_staircase, rowLen_staircase]
      dsimp only [Prod.swap]
      omega
    exact ⟨hs, by rw [hsym]; exact hs⟩

/-- A Young diagram `lam` has a unique Latin tableau (`ltCount lam = 1`) if and only if
`lam = YoungDiagram.staircase k` for some `k : ℕ`. -/
theorem ltCount_eq_one_iff_staircase {lam : YoungDiagram} :
    ltCount lam = 1 ↔ ∃ k : ℕ, lam = YoungDiagram.staircase k := by
  refine ⟨fun h1 ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ ltCount_staircase k⟩
  have hlat : IsLatin lam := isLatin_iff_ltCount_pos.mpr (by omega)
  have hs : lam.IsStrictPartition := by
    rw [YoungDiagram.isStrictPartition_iff_rowLen_succ_lt]
    intro i hi
    by_cases hi1 : i + 1 < lam.colLen 0
    · have hle := lam.rowLen_anti i (i + 1) (Nat.le_succ i)
      by_contra! hge
      have heq : lam.rowLen i = lam.rowLen (i + 1) := by omega
      have h2 := two_le_ltCount_of_rowLen_eq hlat hi1 heq
      omega
    · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (Nat.not_lt.mp hi1)]
      exact hi
  have hst : lam.transpose.IsStrictPartition := by
    rw [YoungDiagram.isStrictPartition_iff_rowLen_succ_lt]
    intro j hj
    simp_rw [YoungDiagram.rowLen_transpose] at hj ⊢
    by_cases hj1 : j + 1 < lam.rowLen 0
    · have hle := lam.colLen_anti j (j + 1) (Nat.le_succ j)
      by_contra! hge
      have heq : lam.colLen j = lam.colLen (j + 1) := by omega
      have h2 := two_le_ltCount_of_colLen_eq hlat hj1 heq
      omega
    · rw [← YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_eq_zero_of_colLen_le
        (by simpa [YoungDiagram.colLen_transpose] using Nat.not_lt.mp hj1)]
      exact hj
  exact isStrictPartition_and_transpose_iff_exists_staircase.mp ⟨hs, hst⟩

/-! ### Proposition 4.6: Extended Staircase `(k + t, k - 1, ..., 1)` -/

/-- Antitonicity helper for `extStaircase`. -/
theorem extStaircase_anti (k t : ℕ) :
    Antitone (fun i : Fin (max 1 k) ↦ if i.val = 0 then k + t else k - i.val) := by
  intro a b hab
  change a.val ≤ b.val at hab
  dsimp only
  split_ifs <;> omega

/-- Extended staircase shape `(k + t, k - 1, k - 2, ..., 1)` (using `Fin (max 1 k)` rows so that
`k = 0` yields the single row `(t)`). -/
def extStaircase (k t : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin (max 1 k) ↦ if i.val = 0 then k + t else k - i.val)
    (extStaircase_anti k t)

/-- Row lengths of `extStaircase k t`: `k + t` at row `0`, `k - i` for `0 < i < k`, else `0`. -/
@[simp]
theorem rowLen_extStaircase (k t i : ℕ) :
    (extStaircase k t).rowLen i =
      if i = 0 then k + t else if i < k then k - i else 0 := by
  by_cases hi : i < max 1 k
  · have hr := YoungDiagram.rowLen_ofRowLensFin _ (extStaircase_anti k t) ⟨i, hi⟩
    change (extStaircase k t).rowLen i = _ at hr
    dsimp only at hr
    rw [hr]
    rcases i with _ | i
    · simp
    · have hik : i + 1 < k := by omega
      simp [hik]
  · have hr := YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ (extStaircase_anti k t)
      (Nat.not_lt.mp hi)
    change (extStaircase k t).rowLen i = 0 at hr
    rw [hr]
    split_ifs <;> omega

/-- Erasing row `0` of `extStaircase k t` gives `YoungDiagram.staircase (k - 1)`. -/
@[simp]
theorem eraseFirstRow_extStaircase (k t : ℕ) :
    (extStaircase k t).eraseFirstRow = YoungDiagram.staircase (k - 1) := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  rw [YoungDiagram.rowLen_eraseFirstRow, rowLen_extStaircase, rowLen_staircase,
    ite_eq_right (Nat.succ_ne_zero i)]
  split_ifs <;> omega

private theorem card_extPerm_step (t k₀ : ℕ) :
    Fintype.card { f : Equiv.Perm (Fin ((k₀ + t + 1) + 1)) //
      ∀ j : Fin (k₀ + 2), k₀ + 1 - j.val ≤ (f ⟨j.val, by omega⟩).val } =
      (t + 1) * Fintype.card { g : Equiv.Perm (Fin (k₀ + t + 1)) //
        ∀ j : Fin (k₀ + 1), k₀ - j.val ≤ (g ⟨j.val, by omega⟩).val } := by
  let S₁ := { f : Equiv.Perm (Fin ((k₀ + t + 1) + 1)) //
    ∀ j : Fin (k₀ + 2), k₀ + 1 - j.val ≤ (f ⟨j.val, by omega⟩).val }
  let S₀ := { g : Equiv.Perm (Fin (k₀ + t + 1)) //
    ∀ j : Fin (k₀ + 1), k₀ - j.val ≤ (g ⟨j.val, by omega⟩).val }
  have hsuccAbove_ge_iff : ∀ {x : Fin ((k₀ + t + 1) + 1)} {m : ℕ} (hx : k₀ + 1 ≤ x.val)
      (hm : m < k₀ + 1) (y : Fin (k₀ + t + 1)),
      m ≤ (x.succAbove y).val ↔ m ≤ y.val := fun {x m} hx hm y ↦ by
    rcases lt_or_ge y.castSucc x with hyx | hxy
    · rw [Fin.succAbove_of_castSucc_lt x y hyx, Fin.val_castSucc]
    · rw [Fin.succAbove_of_le_castSucc x y hxy, Fin.val_succ]
      have hy_ge : k₀ + 1 ≤ y.val := by
        have : x.val ≤ y.val := by simpa [Fin.le_def] using hxy
        omega
      constructor <;> intro <;> omega
  have hf_decomp_symm : ∀ f : Equiv.Perm (Fin ((k₀ + t + 1) + 1)),
      Equiv.Perm.decomposeFin'Symm (Equiv.Perm.decomposeFin' f).1
        (Equiv.Perm.decomposeFin' f).2 = f := fun f ↦ by
    rw [← Equiv.Perm.decomposeFin'_symm]
    exact Equiv.Perm.decomposeFin'.symm_apply_apply f
  have hf_fst_eq : ∀ f : Equiv.Perm (Fin ((k₀ + t + 1) + 1)),
      (Equiv.Perm.decomposeFin' f).1 = f 0 := fun f ↦ by
    have h0 := DFunLike.congr_fun (hf_decomp_symm f) 0
    rwa [Equiv.Perm.decomposeFin'Symm_zero] at h0
  have hf_succ_eq : ∀ (f : Equiv.Perm (Fin ((k₀ + t + 1) + 1))) (y : Fin (k₀ + t + 1)),
      (Equiv.Perm.decomposeFin' f).1.succAbove ((Equiv.Perm.decomposeFin' f).2 y) = f y.succ :=
    fun f y ↦ by
      have hy := DFunLike.congr_fun (hf_decomp_symm f) y.succ
      rwa [Equiv.Perm.decomposeFin'Symm_succ] at hy
  let e : S₁ ≃ Fin (t + 1) × S₀ :=
    { toFun := fun ⟨f, hf⟩ ↦
        let p := Equiv.Perm.decomposeFin' f
        have hf0 : k₀ + 1 ≤ (f ⟨0, by omega⟩).val := by
          have := hf ⟨0, by omega⟩
          dsimp only at this
          omega
        have hp1 : k₀ + 1 ≤ p.1.val := by
          change k₀ + 1 ≤ (Equiv.Perm.decomposeFin' f).1.val
          rw [hf_fst_eq f]
          exact hf0
        let c : Fin (t + 1) := ⟨p.1.val - (k₀ + 1), by omega⟩
        have hg : ∀ j : Fin (k₀ + 1), k₀ - j.val ≤ (p.2 ⟨j.val, by omega⟩).val := fun j ↦ by
          have hfsucc := hf ⟨j.val + 1, by omega⟩
          dsimp only at hfsucc
          have h_eq := hf_succ_eq f ⟨j.val, by omega⟩
          change p.1.succAbove (p.2 ⟨j.val, by omega⟩) = f ⟨j.val + 1, by omega⟩ at h_eq
          have hm_lt : k₀ - j.val < k₀ + 1 := by omega
          rw [← hsuccAbove_ge_iff hp1 hm_lt, h_eq]
          omega
        (c, ⟨p.2, hg⟩)
      invFun := fun ⟨c, ⟨g, hg⟩⟩ ↦
        let x : Fin ((k₀ + t + 1) + 1) := ⟨k₀ + 1 + c.val, by omega⟩
        let f := Equiv.Perm.decomposeFin'Symm x g
        ⟨f, fun j ↦ by
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · have hf0 : f 0 = x := Equiv.Perm.decomposeFin'Symm_zero x g
            have heq0 : (⟨(0 : Fin (k₀ + 2)).val, by omega⟩ : Fin ((k₀ + t + 1) + 1)) = 0 :=
              Fin.ext (by simp)
            rw [heq0, hf0]
            dsimp only [x]
            simp only [Fin.val_zero]
            omega
          · let j_sub : Fin (k₀ + t + 1) := ⟨j'.val, by omega⟩
            have heq_s : (⟨j'.succ.val, by omega⟩ : Fin ((k₀ + t + 1) + 1)) = j_sub.succ :=
              Fin.ext rfl
            have hsucc : f j_sub.succ = x.succAbove (g j_sub) :=
              Equiv.Perm.decomposeFin'Symm_succ x g j_sub
            have hgj : k₀ - j'.val ≤ (g j_sub).val := hg ⟨j'.val, by omega⟩
            have hj_pos : 1 ≤ j'.succ.val := by rw [Fin.val_succ]; omega
            have hiff := hsuccAbove_ge_iff (x := x) (m := k₀ + 1 - j'.succ.val)
              (by dsimp only [x]; omega) (by omega) (g j_sub)
            rw [heq_s, hsucc, hiff]
            rw [Fin.val_succ]
            omega⟩
      left_inv := fun ⟨f, hf⟩ ↦ by
        apply Subtype.ext
        dsimp only
        have hf0 : k₀ + 1 ≤ (f ⟨0, by omega⟩).val := by
          have := hf ⟨0, by omega⟩
          dsimp only at this
          omega
        have hp1 : k₀ + 1 ≤ (Equiv.Perm.decomposeFin' f).1.val := by
          rw [hf_fst_eq f]
          have harg0 : (0 : Fin ((k₀ + t + 1) + 1)) = ⟨0, by omega⟩ := Fin.ext (by simp)
          rw [harg0]
          exact hf0
        have hx_eq :
            (⟨k₀ + 1 + ((Equiv.Perm.decomposeFin' f).1.val - (k₀ + 1)), by omega⟩ :
              Fin ((k₀ + t + 1) + 1)) = (Equiv.Perm.decomposeFin' f).1 :=
          Fin.ext (by dsimp only; omega)
        rw [hx_eq]
        exact hf_decomp_symm f
      right_inv := fun ⟨c, ⟨g, hg⟩⟩ ↦ by
        let x : Fin ((k₀ + t + 1) + 1) := ⟨k₀ + 1 + c.val, by omega⟩
        have hdp : Equiv.Perm.decomposeFin' (Equiv.Perm.decomposeFin'Symm x g) = (x, g) := by
          rw [← Equiv.Perm.decomposeFin'_symm]
          exact Equiv.Perm.decomposeFin'.apply_symm_apply (x, g)
        refine Prod.ext (Fin.ext ?_) (Subtype.ext ?_)
        · have hx1_val : (Equiv.Perm.decomposeFin' (Equiv.Perm.decomposeFin'Symm x g)).1.val =
              k₀ + 1 + c.val := congrArg Fin.val (congrArg Prod.fst hdp)
          change (Equiv.Perm.decomposeFin' (Equiv.Perm.decomposeFin'Symm x g)).1.val - (k₀ + 1) =
            c.val
          rw [hx1_val]
          omega
        · exact congrArg Prod.snd hdp }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]

private theorem card_extPerm_aux (t : ℕ) : ∀ k : ℕ,
    Fintype.card { f : Equiv.Perm (Fin (k + t)) //
      ∀ j : Fin k, k - 1 - j.val ≤ (f ⟨j.val, by omega⟩).val } = t ! * (t + 1) ^ k
  | 0 => by
    simp only [pow_zero, mul_one]
    let e : { f : Equiv.Perm (Fin (0 + t)) //
        ∀ j : Fin 0, 0 - 1 - j.val ≤ (f ⟨j.val, by omega⟩).val } ≃ Equiv.Perm (Fin t) :=
      { toFun := fun f ↦ Equiv.permCongr (Fin.castOrderIso (Nat.zero_add t)).toEquiv f.1
        invFun := fun f ↦
          ⟨Equiv.permCongr (Fin.castOrderIso (Nat.zero_add t).symm).toEquiv f,
            fun j ↦ Fin.elim0 j⟩
        left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (Equiv.ext fun x ↦ by simp)
        right_inv := fun f ↦ Equiv.ext fun x ↦ by simp }
    rw [Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]
  | 1 => by
    simp only [pow_one]
    let e : { f : Equiv.Perm (Fin (1 + t)) //
        ∀ j : Fin 1, 1 - 1 - j.val ≤ (f ⟨j.val, by omega⟩).val } ≃ Equiv.Perm (Fin (1 + t)) :=
      { toFun := Subtype.val
        invFun := fun f ↦ ⟨f, fun j ↦ by simp [Fin.eq_zero j]⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin, add_comm 1 t,
      Nat.factorial_succ, mul_comm (t + 1)]
  | k₀ + 2 => by
    have ih := card_extPerm_aux t (k₀ + 1)
    let cast1 : Fin (k₀ + 2 + t) ≃ Fin ((k₀ + t + 1) + 1) :=
      (Fin.castOrderIso (by omega)).toEquiv
    let cast0 : Fin (k₀ + 1 + t) ≃ Fin (k₀ + t + 1) :=
      (Fin.castOrderIso (by omega)).toEquiv
    have e1 : { f : Equiv.Perm (Fin (k₀ + 2 + t)) //
          ∀ j : Fin (k₀ + 2), k₀ + 2 - 1 - j.val ≤ (f ⟨j.val, by omega⟩).val } ≃
        { f : Equiv.Perm (Fin ((k₀ + t + 1) + 1)) //
          ∀ j : Fin (k₀ + 2), k₀ + 1 - j.val ≤ (f ⟨j.val, by omega⟩).val } :=
      { toFun := fun ⟨f, hf⟩ ↦ ⟨Equiv.permCongr cast1 f, fun j ↦ by
          have hfj := hf j
          change k₀ + 1 - j.val ≤ (cast1 (f (cast1.symm ⟨j.val, _⟩))).val
          have harg : cast1.symm ⟨j.val, by omega⟩ = ⟨j.val, by omega⟩ := Fin.ext rfl
          rw [harg]
          have hval : ∀ w : Fin (k₀ + 2 + t), (cast1 w).val = w.val := fun _ ↦ rfl
          rw [hval]
          omega⟩
        invFun := fun ⟨f, hf⟩ ↦ ⟨Equiv.permCongr cast1.symm f, fun j ↦ by
          have hfj := hf j
          change k₀ + 2 - 1 - j.val ≤ (cast1.symm (f (cast1 ⟨j.val, _⟩))).val
          have harg : cast1 ⟨j.val, by omega⟩ = ⟨j.val, by omega⟩ := Fin.ext rfl
          rw [harg]
          have hval : ∀ w : Fin ((k₀ + t + 1) + 1), (cast1.symm w).val = w.val := fun _ ↦ rfl
          rw [hval]
          omega⟩
        left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (Equiv.ext fun x ↦ by simp)
        right_inv := fun ⟨f, _⟩ ↦ Subtype.ext (Equiv.ext fun x ↦ by simp) }
    have e0 : { g : Equiv.Perm (Fin (k₀ + t + 1)) //
          ∀ j : Fin (k₀ + 1), k₀ - j.val ≤ (g ⟨j.val, by omega⟩).val } ≃
        { g : Equiv.Perm (Fin (k₀ + 1 + t)) //
          ∀ j : Fin (k₀ + 1), k₀ + 1 - 1 - j.val ≤ (g ⟨j.val, by omega⟩).val } :=
      { toFun := fun ⟨g, hg⟩ ↦ ⟨Equiv.permCongr cast0.symm g, fun j ↦ by
          have hgj := hg j
          change k₀ + 1 - 1 - j.val ≤ (cast0.symm (g (cast0 ⟨j.val, _⟩))).val
          have harg : cast0 ⟨j.val, by omega⟩ = ⟨j.val, by omega⟩ := Fin.ext rfl
          rw [harg]
          have hval : ∀ w : Fin (k₀ + t + 1), (cast0.symm w).val = w.val := fun _ ↦ rfl
          rw [hval]
          omega⟩
        invFun := fun ⟨g, hg⟩ ↦ ⟨Equiv.permCongr cast0 g, fun j ↦ by
          have hgj := hg j
          change k₀ - j.val ≤ (cast0 (g (cast0.symm ⟨j.val, _⟩))).val
          have harg : cast0.symm ⟨j.val, by omega⟩ = ⟨j.val, by omega⟩ := Fin.ext rfl
          rw [harg]
          have hval : ∀ w : Fin (k₀ + 1 + t), (cast0 w).val = w.val := fun _ ↦ rfl
          rw [hval]
          omega⟩
        left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (Equiv.ext fun x ↦ by simp)
        right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (Equiv.ext fun x ↦ by simp) }
    rw [Fintype.card_congr e1, card_extPerm_step, Fintype.card_congr e0, ih, pow_succ]
    ring

/-- Extended staircase count: `ltCount (extStaircase k t) = t! * (t + 1) ^ k`. -/
theorem ltCount_extStaircase (k t : ℕ) : ltCount (extStaircase k t) = t ! * (t + 1) ^ k := by
  classical
  let lam := extStaircase k t
  have hrow0 : lam.rowLen 0 = k + t := by simp [lam]
  have hmem_row0 : ∀ j : Fin (k + t), (0, j.val) ∈ lam := fun j ↦
    YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [hrow0]; exact j.isLt)
  let PermSub := { f : Equiv.Perm (Fin (k + t)) //
    ∀ j : Fin k, k - 1 - j.val ≤ (f ⟨j.val, by omega⟩).val }
  let fwd : LatinTableau lam → Equiv.Perm (Fin (k + t)) := fun T ↦
    Equiv.ofBijective
      (fun j : Fin (k + t) ↦ ⟨T.val 0 j.val - 1, by
        have hIcc := T.val_mem_Icc_rowLen (hmem_row0 j)
        rw [hrow0] at hIcc
        have := Finset.mem_Icc.mp hIcc
        omega⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b heq ↦ by
        have ha := (Finset.mem_Icc.mp (T.val_mem_Icc_rowLen (hmem_row0 a))).1
        have hb := (Finset.mem_Icc.mp (T.val_mem_Icc_rowLen (hmem_row0 b))).1
        have hv : T.val 0 a.val - 1 = T.val 0 b.val - 1 := congrArg Fin.val heq
        have hval : T.val 0 a.val = T.val 0 b.val := by omega
        exact Fin.ext (T.row_injOn 0 (hmem_row0 a) (hmem_row0 b) hval), rfl⟩)
  have hfwd_val : ∀ (T : LatinTableau lam) (j : Fin (k + t)),
      (fwd T j).val = T.val 0 j.val - 1 := fun _ _ ↦ rfl
  let bwd : PermSub → LatinTableau lam := fun ⟨f, hf⟩ ↦
    LatinTableau.mkOfRowIcc
      (fun i j ↦ if hmem : (i, j) ∈ lam then
        if hi0 : i = 0 then (f ⟨j, by
          have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hmem
          rw [hi0, hrow0] at hlt
          exact hlt⟩).val + 1
        else k - i - j
      else 0)
      (fun i j hij ↦ by simp [hij])
      (fun i j hij ↦ by
        simp only [hij, ↓reduceDIte]
        have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hij
        by_cases hi : i = 0
        · subst hi
          simp only [↓reduceDIte, hrow0, Finset.mem_Icc] at hlt ⊢
          omega
        · simp only [hi, ↓reduceDIte, Finset.mem_Icc]
          rw [rowLen_extStaircase] at hlt ⊢
          simp only [hi, ↓reduceIte] at hlt ⊢
          split_ifs at hlt ⊢ <;> omega)
      (fun i j₁ hj₁ j₂ hj₂ heq ↦ by
        change (i, j₁) ∈ lam at hj₁
        change (i, j₂) ∈ lam at hj₂
        simp only [hj₁, hj₂, ↓reduceDIte] at heq
        by_cases hi : i = 0
        · subst hi
          simp only [↓reduceDIte] at heq
          have h1 := YoungDiagram.mem_iff_lt_rowLen.mp hj₁
          have h2 := YoungDiagram.mem_iff_lt_rowLen.mp hj₂
          rw [hrow0] at h1 h2
          have hfin : (⟨j₁, h1⟩ : Fin (k + t)) = ⟨j₂, h2⟩ :=
            f.injective (Fin.ext (by omega))
          exact congrArg Fin.val hfin
        · simp only [hi, ↓reduceDIte] at heq
          have h1 := YoungDiagram.mem_iff_lt_rowLen.mp hj₁
          have h2 := YoungDiagram.mem_iff_lt_rowLen.mp hj₂
          rw [rowLen_extStaircase] at h1 h2
          simp only [hi, ↓reduceIte] at h1 h2
          split_ifs at h1 h2 <;> omega)
      (fun j i₁ hi₁ i₂ hi₂ heq ↦ by
        change (i₁, j) ∈ lam at hi₁
        change (i₂, j) ∈ lam at hi₂
        simp only [hi₁, hi₂, ↓reduceDIte] at heq
        have h1 := YoungDiagram.mem_iff_lt_rowLen.mp hi₁
        have h2 := YoungDiagram.mem_iff_lt_rowLen.mp hi₂
        rw [rowLen_extStaircase] at h1 h2
        rcases lt_trichotomy i₁ i₂ with hlt | heq_i | hgt
        · by_cases hi1 : i₁ = 0
          · subst hi1
            simp only [↓reduceDIte, Nat.ne_of_gt hlt, ↓reduceIte] at heq h2
            split_ifs at h2 with hi2k
            · have hfk := hf ⟨j, by omega⟩
              dsimp only at hfk
              omega
            · omega
          · simp only [hi1, Nat.ne_of_gt (by omega : 0 < i₂), ↓reduceDIte, ↓reduceIte]
              at heq h1 h2
            split_ifs at h1 h2 <;> omega
        · exact heq_i
        · by_cases hi2 : i₂ = 0
          · subst hi2
            simp only [↓reduceDIte, Nat.ne_of_gt hgt, ↓reduceIte] at heq h1
            split_ifs at h1 with hi1k
            · have hfk := hf ⟨j, by omega⟩
              dsimp only at hfk
              omega
            · omega
          · simp only [hi2, Nat.ne_of_gt (by omega : 0 < i₁), ↓reduceDIte, ↓reduceIte]
              at heq h1 h2
            split_ifs at h1 h2 <;> omega)
  have hbwd_val : ∀ (p : PermSub) {i j : ℕ} (hmem : (i, j) ∈ lam),
      (bwd p).val i j =
        if hi0 : i = 0 then (p.1 ⟨j, by
          have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hmem
          rw [hi0, hrow0] at hlt
          exact hlt⟩).val + 1
        else k - i - j := fun ⟨f, hf⟩ i j hmem ↦
    (LatinTableau.mkOfRowIcc_val _ _ _ _ _ i j).trans (dite_eq_left hmem)
  let fwdSub : LatinTableau lam → PermSub := fun T ↦ ⟨fwd T, fun j ↦ by
        by_cases hj : j.val < k - 1
        · have hmem_er : (k - 2 - j.val, j.val) ∈ lam.eraseFirstRow := by
            rw [eraseFirstRow_extStaircase, YoungDiagram.mem_iff_lt_rowLen, rowLen_staircase]
            omega
          have hval_er : (eraseFirstRowTableau T).val (k - 2 - j.val) j.val = 1 := by
            have hst := val_staircase_tableau
              (castLatinTableau (eraseFirstRow_extStaircase k t) (eraseFirstRowTableau T))
              (by rwa [← eraseFirstRow_extStaircase])
            rw [castLatinTableau_val] at hst
            omega
          have hmem_sub : (k - 1 - j.val, j.val) ∈ lam := by
            have h1 := YoungDiagram.mem_eraseFirstRow.mp hmem_er
            rwa [show k - 2 - j.val + 1 = k - 1 - j.val by omega] at h1
          have hval_sub : T.val (k - 1 - j.val) j.val = 1 := by
            rw [eraseFirstRowTableau_val_of_mem T hmem_er] at hval_er
            rwa [show k - 2 - j.val + 1 = k - 1 - j.val by omega] at hval_er
          have h0ne1 : T.val 0 j.val ≠ 1 := by
            have hne := T.col_ne (hmem_row0 ⟨j.val, by omega⟩) hmem_sub (by omega)
            dsimp only at hne
            omega
          have ha0 := (Finset.mem_Icc.mp (T.val_mem_Icc_rowLen
            (hmem_row0 ⟨j.val, by omega⟩))).1
          dsimp only at ha0
          have hf_pos : 0 < (fwd T ⟨j.val, by omega⟩).val := by
            rw [hfwd_val]
            dsimp only
            omega
          by_contra! hlt
          have hrow_r : (k - 2 - j.val - (fwd T ⟨j.val, by omega⟩).val, j.val) ∈
              lam.eraseFirstRow := by
            rw [eraseFirstRow_extStaircase, YoungDiagram.mem_iff_lt_rowLen, rowLen_staircase]
            omega
          have hval_r := val_staircase_tableau
            (castLatinTableau (eraseFirstRow_extStaircase k t) (eraseFirstRowTableau T))
            (by rwa [← eraseFirstRow_extStaircase])
          rw [castLatinTableau_val, eraseFirstRowTableau_val_of_mem T hrow_r] at hval_r
          have hm_sub : (k - 2 - j.val - (fwd T ⟨j.val, by omega⟩).val + 1, j.val) ∈ lam :=
            YoungDiagram.mem_eraseFirstRow.mp hrow_r
          have hne := T.col_ne (hmem_row0 ⟨j.val, by omega⟩) hm_sub (by omega)
          have hf_def : (fwd T ⟨j.val, by omega⟩).val = T.val 0 j.val - 1 := hfwd_val T _
          dsimp only at hne
          omega
        · have hz : k - 1 - j.val = 0 := by omega
          rw [hz]
          exact Nat.zero_le _⟩
  have e : LatinTableau lam ≃ PermSub :=
    { toFun := fwdSub
      invFun := bwd
      left_inv := fun T ↦ by
        ext i j
        by_cases hij : (i, j) ∈ lam
        · rw [hbwd_val (fwdSub T) hij]
          by_cases hi : i = 0
          · subst hi
            rw [dite_eq_left rfl]
            have hj_lt : j < k + t := by
              simpa [hrow0] using YoungDiagram.mem_iff_lt_rowLen.mp hij
            have hfv := hfwd_val T ⟨j, hj_lt⟩
            dsimp only at hfv
            have ha := (Finset.mem_Icc.mp (T.val_mem_Icc_rowLen hij)).1
            change (fwd T ⟨j, _⟩).val + 1 = T.val 0 j
            rw [hfwd_val]
            dsimp only
            omega
          · rw [dite_eq_right hi]
            have hm_er : (i - 1, j) ∈ lam.eraseFirstRow := by
              rw [YoungDiagram.mem_eraseFirstRow, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]
              exact hij
            have hst := val_staircase_tableau
              (castLatinTableau (eraseFirstRow_extStaircase k t) (eraseFirstRowTableau T))
              (by rwa [← eraseFirstRow_extStaircase])
            rw [castLatinTableau_val, eraseFirstRowTableau_val_of_mem T hm_er,
              Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)] at hst
            omega
        · rw [T.val_eq_zero_of_notMem i j hij, (bwd (fwdSub T)).val_eq_zero_of_notMem i j hij]
      right_inv := fun ⟨f, hf⟩ ↦ by
        apply Subtype.ext
        ext j
        change (fwd (bwd ⟨f, hf⟩) j).val = (f j).val
        rw [hfwd_val, hbwd_val ⟨f, hf⟩ (hmem_row0 j), dite_eq_left rfl]
        simp only [Fin.eta]
        omega }
  rw [ltCount_def, Fintype.card_congr e, card_extPerm_aux]

end Papers.arxiv_2610_29291
