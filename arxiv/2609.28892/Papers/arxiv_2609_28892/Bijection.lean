module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hexuan Liu, "Trident Tableaux for
   Tree-Child Networks with One Reticulation Node: A Bijection with Two-Wall Tableaux",
   arXiv:2609.28892, https://arxiv.org/abs/2609.28892v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28892.Tableaux
public import Papers.arxiv_2609_28892.ChungFellerCode
public import Papers.arxiv_2609_28892.GeneratingFunction
public import Papers.arxiv_2609_28892.Insertion

import TauCeti.Data.List.OfFn

/-!
# Inverse Deletion, Main Bijection, and Exact Enumeration

This module constructs the inverse deletion map `tridentToCode` from `TridentTableau (n + 1)` to
`ChungFellerCode n`, proves that `codeToTrident` and `tridentToCode` are mutual inverses preserving
the three-part partition, establishes Theorem `thm:main-bijection` (`mainBijection` and
`mainBijectionSub`), derives the exact subclass and total counts `aCount_eq`, and specializes the
formal and real-analytic ordinary generating functions to `aCount` from Hexuan Liu, *Trident
Tableaux for Tree-Child Networks with One Reticulation Node: A Bijection with Two-Wall Tableaux*
(`arXiv:2609.28892v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2609_28892.tridentToCode`: inverse deletion map $\mathcal{A}_{n+1} \to
  \mathcal{E}_n$, with `subclass_tridentToCode`.
- `Papers.arxiv_2609_28892.tridentToCode_codeToTrident` and
  `Papers.arxiv_2609_28892.codeToTrident_tridentToCode`: mutual inverse proofs yielding
  `Papers.arxiv_2609_28892.codeToTridentEquiv` and
  `Papers.arxiv_2609_28892.codeSubToTridentEquiv`.
- `Papers.arxiv_2609_28892.mainBijection` and `Papers.arxiv_2609_28892.mainBijectionSub`:
  Theorem `thm:main-bijection` ($\mathcal{B}_n \simeq \mathcal{A}_{n+1}$ and
  $\mathcal{B}_n^{(e)} \simeq \mathcal{A}_{n+1}^{(e)}$ for $n \ge 2$).
- `Papers.arxiv_2609_28892.aSubCount_zero`, `Papers.arxiv_2609_28892.aSubCount_one`,
  `Papers.arxiv_2609_28892.aSubCount_two`, `Papers.arxiv_2609_28892.aCount_add_one`, and
  `Papers.arxiv_2609_28892.aCount_eq`: exact subclass counts and $a_n = \binom{n}{2} C_{n-1}$
  for all $n : \mathbb{N}$.
- `Papers.arxiv_2609_28892.aCountOGF`, `Papers.arxiv_2609_28892.aCountOGF_eq_tridentOGF`,
  `Papers.arxiv_2609_28892.aCountOGF_sq_mul_one_sub_four_X_cube`, and
  `Papers.arxiv_2609_28892.hasSum_aCount`: ordinary generating function specialization to
  `aCount`.

## Source correspondence

- `arxiv.tex` §1 (lines 115–127): `aCount_eq`, `aCountOGF`, `aCountOGF_eq_tridentOGF`,
  `aCountOGF_sq_mul_one_sub_four_X_cube`, `hasSum_aCount`.
- `arxiv.tex` §5.2 (`\label{sec:bijection}`, Inverse of the insertion): `tridentToCode`,
  `subclass_tridentToCode`, `tridentToCode_codeToTrident`, `codeToTrident_tridentToCode`,
  `codeToTridentEquiv`, `codeSubToTridentEquiv`.
- `arxiv.tex` §5.2: `mainBijection`, `mainBijectionSub`,
  `aSubCount_zero`, `aSubCount_one`, `aSubCount_two`, `aCount_add_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_28892

open Finset

/-! ### Three-point shift and unshift helpers -/

private def skip3 (a b d i : ℕ) : ℕ :=
  i + (if a ≤ i then 1 else 0) + (if b ≤ i + 1 then 1 else 0) + (if d ≤ i + 2 then 1 else 0)

private def unskip3 (a b d y : ℕ) : ℕ :=
  y - (if a < y then 1 else 0) - (if b < y then 1 else 0) - (if d < y then 1 else 0)

private theorem skip3_eq_gaps {gq gs gc i : ℕ} :
    skip3 gq (gs + 1) (gc + 2) i =
      i + (if gq ≤ i then 1 else 0) + (if gs ≤ i then 1 else 0) +
        (if gc ≤ i then 1 else 0) := by
  dsimp only [skip3]; split_ifs <;> omega

private theorem skip3_strictMono (a b d : ℕ) : StrictMono (skip3 a b d) := fun i₁ i₂ h ↦ by
  dsimp only [skip3]
  have h1 : (if a ≤ i₁ then 1 else 0) ≤ (if a ≤ i₂ then 1 else 0) := by split_ifs <;> omega
  have h2 : (if b ≤ i₁ + 1 then 1 else 0) ≤ (if b ≤ i₂ + 1 then 1 else 0) := by
    split_ifs <;> omega
  have h3 : (if d ≤ i₁ + 2 then 1 else 0) ≤ (if d ≤ i₂ + 2 then 1 else 0) := by
    split_ifs <;> omega
  omega

private theorem skip3_le_add_three (a b d i : ℕ) : skip3 a b d i ≤ i + 3 := by
  dsimp only [skip3]; split_ifs <;> omega

private theorem skip3_ne_of_lt {a b d i : ℕ} (hab : a < b) (hbd : b < d) :
    skip3 a b d i ≠ a ∧ skip3 a b d i ≠ b ∧ skip3 a b d i ≠ d := by
  dsimp only [skip3]; refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega

private theorem unskip3_skip3 {a b d i : ℕ} (hab : a < b) (hbd : b < d) :
    unskip3 a b d (skip3 a b d i) = i := by
  dsimp only [unskip3, skip3]; split_ifs <;> omega

private theorem skip3_unskip3 {a b d y : ℕ} (hab : a < b) (hbd : b < d)
    (hna : y ≠ a) (hnb : y ≠ b) (hnd : y ≠ d) :
    skip3 a b d (unskip3 a b d y) = y := by
  dsimp only [unskip3, skip3]
  rcases lt_trichotomy y a with hya | rfl | hay
  · split_ifs <;> omega
  · exact (hna rfl).elim
  · rcases lt_trichotomy y b with hyb | rfl | hby
    · split_ifs <;> omega
    · exact (hnb rfl).elim
    · rcases lt_trichotomy y d with hyd | rfl | hdy
      · split_ifs <;> omega
      · exact (hnd rfl).elim
      · split_ifs <;> omega

private theorem unskip3_lt_of_lt {a b d y m : ℕ} (hab : a < b) (hbd : b < d) (hd : d < m + 3)
    (hy : y < m + 3) (hna : y ≠ a) (hnb : y ≠ b) (hnd : y ≠ d) :
    unskip3 a b d y < m := by
  dsimp only [unskip3]; split_ifs <;> omega

private theorem unskip3_lt_sub_one_iff {a b d y : ℕ} (hab : a < b) (hbd : b < d)
    (hna : y ≠ a) (hnb : y ≠ b) (hnd : y ≠ d) :
    unskip3 a b d y < b - 1 ↔ y < b := by
  dsimp only [unskip3]; split_ifs <;> omega

/-! ### Inverse deletion map `tridentToCode` -/

private def delUIdx {n : ℕ} (T : TridentShapeTableau (n + 1)) (j : Fin n) : Fin (2 * n) :=
  let c := T.bottomCol
  ⟨unskip3 T.bottom.val (T.middle c).val (T.top c).val (T.middle (c.succAbove j)).val,
    unskip3_lt_of_lt T.bottom_lt_middle (T.middle_lt_top c) (T.top c).isLt
      (T.middle (c.succAbove j)).isLt
      (Fin.val_ne_of_ne (T.bottom_ne_middle (c.succAbove j)).symm)
      (Fin.val_ne_of_ne (T.middle_strictMono.injective.ne (Fin.succAbove_ne c j)))
      (Fin.val_ne_of_ne (T.disjoint_top_middle c (c.succAbove j)).symm)⟩

private def delDIdx {n : ℕ} (T : TridentShapeTableau (n + 1)) (j : Fin n) : Fin (2 * n) :=
  let c := T.bottomCol
  ⟨unskip3 T.bottom.val (T.middle c).val (T.top c).val (T.top (c.succAbove j)).val,
    unskip3_lt_of_lt T.bottom_lt_middle (T.middle_lt_top c) (T.top c).isLt
      (T.top (c.succAbove j)).isLt
      (Fin.val_ne_of_ne (T.bottom_ne_top (c.succAbove j)).symm)
      (Fin.val_ne_of_ne (T.disjoint_top_middle (c.succAbove j) c))
      (Fin.val_ne_of_ne (T.top_strictMono.injective.ne (Fin.succAbove_ne c j)))⟩

private theorem skip3_delUIdx {n : ℕ} (T : TridentShapeTableau (n + 1)) (j : Fin n) :
    skip3 T.bottom.val (T.middle T.bottomCol).val (T.top T.bottomCol).val (delUIdx T j).val =
      (T.middle (T.bottomCol.succAbove j)).val :=
  skip3_unskip3 T.bottom_lt_middle (T.middle_lt_top T.bottomCol)
    (Fin.val_ne_of_ne (T.bottom_ne_middle _).symm)
    (Fin.val_ne_of_ne (T.middle_strictMono.injective.ne (Fin.succAbove_ne _ j)))
    (Fin.val_ne_of_ne (T.disjoint_top_middle _ _).symm)

private theorem skip3_delDIdx {n : ℕ} (T : TridentShapeTableau (n + 1)) (j : Fin n) :
    skip3 T.bottom.val (T.middle T.bottomCol).val (T.top T.bottomCol).val (delDIdx T j).val =
      (T.top (T.bottomCol.succAbove j)).val :=
  skip3_unskip3 T.bottom_lt_middle (T.middle_lt_top T.bottomCol)
    (Fin.val_ne_of_ne (T.bottom_ne_top _).symm)
    (Fin.val_ne_of_ne (T.disjoint_top_middle _ _))
    (Fin.val_ne_of_ne (T.top_strictMono.injective.ne (Fin.succAbove_ne _ j)))

private theorem delUIdx_strictMono {n : ℕ} (T : TridentShapeTableau (n + 1)) :
    StrictMono (delUIdx T) := fun i j hij ↦
  (skip3_strictMono _ _ _).lt_iff_lt.mp (by
    rw [skip3_delUIdx, skip3_delUIdx]
    exact T.middle_strictMono (Fin.strictMono_succAbove T.bottomCol hij))

private theorem delDIdx_strictMono {n : ℕ} (T : TridentShapeTableau (n + 1)) :
    StrictMono (delDIdx T) := fun i j hij ↦
  (skip3_strictMono _ _ _).lt_iff_lt.mp (by
    rw [skip3_delDIdx, skip3_delDIdx]
    exact T.top_strictMono (Fin.strictMono_succAbove T.bottomCol hij))

private theorem delUIdx_lt_delDIdx {n : ℕ} (T : TridentShapeTableau (n + 1)) (j : Fin n) :
    delUIdx T j < delDIdx T j :=
  (skip3_strictMono _ _ _).lt_iff_lt.mp (by
    rw [skip3_delUIdx, skip3_delDIdx]; exact T.middle_lt_top _)

private def delStep {n : ℕ} (T : TridentShapeTableau (n + 1)) (i : Fin (2 * n)) : DyckStep :=
  have hlt : skip3 T.bottom.val (T.middle T.bottomCol).val (T.top T.bottomCol).val i.val <
      2 * (n + 1) + 1 := by
    have := skip3_le_add_three T.bottom.val (T.middle T.bottomCol).val (T.top T.bottomCol).val i.val
    omega
  if T.rowSymbolAt ⟨_, hlt⟩ = .middle then .U else .D

private def delList {n : ℕ} (T : TridentShapeTableau (n + 1)) : List DyckStep :=
  List.ofFn (delStep T)

private theorem delStep_eq_U_iff {n : ℕ} (T : TridentShapeTableau (n + 1)) (i : Fin (2 * n)) :
    delStep T i = .U ↔ ∃ j : Fin n, delUIdx T j = i := by
  simp only [delStep, ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not,
    T.rowSymbolAt_eq_middle_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hne : k ≠ T.bottomCol := fun h ↦ by
      subst h
      exact (skip3_ne_of_lt T.bottom_lt_middle (T.middle_lt_top T.bottomCol)).2.1
        (congrArg Fin.val hk).symm
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
    refine ⟨j, Fin.ext ?_⟩
    have hskip := unskip3_skip3 (a := T.bottom.val) (b := (T.middle T.bottomCol).val)
      (d := (T.top T.bottomCol).val) (i := i.val) T.bottom_lt_middle (T.middle_lt_top T.bottomCol)
    dsimp [delUIdx]; rw [congrArg Fin.val hk, hskip]
  · rintro ⟨j, rfl⟩
    exact ⟨T.bottomCol.succAbove j, Fin.ext (skip3_delUIdx T j).symm⟩

private theorem delStep_eq_D_iff {n : ℕ} (T : TridentShapeTableau (n + 1)) (i : Fin (2 * n)) :
    delStep T i = .D ↔ ∃ j : Fin n, delDIdx T j = i := by
  have hlt : skip3 T.bottom.val (T.middle T.bottomCol).val (T.top T.bottomCol).val i.val <
      2 * (n + 1) + 1 := by
    have := skip3_le_add_three T.bottom.val (T.middle T.bottomCol).val (T.top T.bottomCol).val i.val
    omega
  let p : Fin (2 * (n + 1) + 1) := ⟨_, hlt⟩
  change (if T.rowSymbolAt p = .middle then DyckStep.U else .D) = .D ↔
    ∃ j : Fin n, delDIdx T j = i
  rw [ite_eq_right_iff]; simp only [reduceCtorEq, imp_false]
  have hne := skip3_ne_of_lt T.bottom_lt_middle (T.middle_lt_top T.bottomCol) (i := i.val)
  have hns : T.rowSymbolAt p ≠ .star := by
    rw [ne_eq, T.rowSymbolAt_eq_star_iff]; exact Fin.ne_of_val_ne hne.1
  have htop : ¬ T.rowSymbolAt p = .middle ↔ T.rowSymbolAt p = .top := by
    rcases RowSymbol.trichotomy (T.rowSymbolAt p) with h | h | h <;> simp_all
  rw [htop, T.rowSymbolAt_eq_top_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hnek : k ≠ T.bottomCol := fun h ↦ by subst h; exact hne.2.2 (congrArg Fin.val hk).symm
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hnek
    refine ⟨j, Fin.ext ?_⟩
    have hskip := unskip3_skip3 (a := T.bottom.val) (b := (T.middle T.bottomCol).val)
      (d := (T.top T.bottomCol).val) (i := i.val) T.bottom_lt_middle (T.middle_lt_top T.bottomCol)
    dsimp [delDIdx]; rw [congrArg Fin.val hk, hskip]
  · rintro ⟨j, rfl⟩
    exact ⟨T.bottomCol.succAbove j, Fin.ext (skip3_delDIdx T j).symm⟩

private theorem count_take_delList {n : ℕ} (T : TridentShapeTableau (n + 1)) (s : DyckStep)
    (g : Fin n → Fin (2 * n)) (hg : StrictMono g)
    (hiff : ∀ i : Fin (2 * n), delStep T i = s ↔ ∃ j : Fin n, g j = i) (m : ℕ) :
    ((delList T).take m).count s = #{j : Fin n | (g j).val < m} := by
  rw [delList, List.count_take_ofFn]
  refine (Finset.card_bij (fun j _ ↦ g j) ?_ (fun _ _ _ _ h ↦ hg.injective h) ?_).symm
  · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact ⟨hj, (hiff (g j)).mpr ⟨j, rfl⟩⟩
  · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi
    obtain ⟨j, rfl⟩ := (hiff i).mp hi.2; exact ⟨j, by simpa using hi.1, rfl⟩

private theorem count_delList {n : ℕ} (T : TridentShapeTableau (n + 1)) (s : DyckStep)
    (g : Fin n → Fin (2 * n)) (hg : StrictMono g)
    (hiff : ∀ i : Fin (2 * n), delStep T i = s ↔ ∃ j : Fin n, g j = i) :
    (delList T).count s = n := by
  have htake : (delList T).take (2 * n) = delList T := by
    simp [delList, List.take_of_length_le]
  rw [← htake, count_take_delList T s g hg hiff]; simp [(g _).isLt]

private theorem nthPos_delList {n : ℕ} (T : TridentShapeTableau (n + 1)) (s : DyckStep)
    (g : Fin n → Fin (2 * n)) (hg : StrictMono g)
    (hiff : ∀ i : Fin (2 * n), delStep T i = s ↔ ∃ j : Fin n, g j = i) (j : Fin n) :
    nthPos s (delList T) j.val = (g j).val := by
  have hc := count_delList T s g hg hiff
  rw [nthPos_eq_iff (by omega : j.val < (delList T).count s)]
  have hlen : (g j).val < (delList T).length := by simp [delList, (g j).isLt]
  refine ⟨hlen, ?_, ?_⟩
  · rw [List.getElem?_eq_getElem hlen, Option.some.injEq]
    simp [delList, (hiff (g j)).mpr ⟨j, rfl⟩]
  · rw [count_take_delList T s g hg hiff]
    have hcard : #{i : Fin n | i < j} = j.val := by
      rw [← Fintype.card_subtype (· < j)]
      exact (Fintype.card_congr ⟨fun x ↦ ⟨x.1.val, x.2⟩,
        fun i ↦ ⟨⟨i.val, i.isLt.trans j.isLt⟩, i.isLt⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans
        (Fintype.card_fin j.val)
    rw [← hcard]; congr 1; ext i; simp [hg.lt_iff_lt]

private def delDyck {n : ℕ} (T : TridentShapeTableau (n + 1)) :
    {P : DyckWord // P.semilength = n} :=
  have hcU := count_delList T .U (delUIdx T) (delUIdx_strictMono T) (delStep_eq_U_iff T)
  have hcD := count_delList T .D (delDIdx T) (delDIdx_strictMono T) (delStep_eq_D_iff T)
  ⟨{ toList := delList T
     count_U_eq_count_D := hcU.trans hcD.symm
     count_D_le_count_U := fun m ↦ by
       rw [count_take_delList T .D (delDIdx T) (delDIdx_strictMono T) (delStep_eq_D_iff T),
         count_take_delList T .U (delUIdx T) (delUIdx_strictMono T) (delStep_eq_U_iff T)]
       refine Finset.card_le_card fun j hj ↦ ?_
       simp only [mem_filter, mem_univ, true_and] at hj ⊢
       exact lt_trans (delUIdx_lt_delDIdx T j) hj },
   hcU⟩

/-- Inverse deletion map $\mathcal{A}_{n+1} \to \mathcal{E}_n$: deletes `.star`, `X_c`, and `Y_c`
from `A` and records `(q, s) = (A.succBottomCol, A.succMiddleCol)`. -/
def tridentToCode {n : ℕ} (A : TridentTableau (n + 1)) : ChungFellerCode n :=
  ⟨(delDyck A.1).1, A.succBottomCol, A.succMiddleCol, (delDyck A.1).2,
    A.succBottomCol_lt_succMiddleCol⟩

@[simp] theorem tridentToCode_q {n : ℕ} (A : TridentTableau (n + 1)) :
    (tridentToCode A).q = A.succBottomCol := by rfl

@[simp] theorem tridentToCode_s {n : ℕ} (A : TridentTableau (n + 1)) :
    (tridentToCode A).s = A.succMiddleCol := by rfl

private theorem tridentToCode_dyck_toList {n : ℕ} (A : TridentTableau (n + 1)) :
    (tridentToCode A).dyck.toList = delList A.1 := by rfl

/-- `tridentToCode` preserves the three-part subclass partition. -/
@[simp] theorem subclass_tridentToCode {n : ℕ} (A : TridentTableau (n + 1)) :
    (tridentToCode A).subclass = A.subclass := by
  rw [ChungFellerCode.subclass_def, TridentTableau.subclass_def, tridentToCode_q, tridentToCode_s]
  obtain ⟨_, hsc⟩ := trident_decomposition A
  rcases hsc with hlt | ⟨heq, hlast⟩
  · have hsn : A.succMiddleCol.val < n :=
      lt_of_lt_of_le hlt (Nat.le_of_lt_succ A.1.bottomCol.isLt)
    simp [hlt, hsn]
  · have hns : ¬ A.succMiddleCol.val < n := by omega
    have hnl : ¬ A.succMiddleCol < A.1.bottomCol := by rw [heq]; exact lt_irrefl _
    simp only [hns, ↓reduceIte, hnl]
    have hiff : A.succBottomCol.val + 1 < n ↔ A.succBottomCol.val + 1 < A.1.bottomCol.val := by
      omega
    split_ifs with h1 h2 <;> first | rfl | omega

/-! ### Mutual inverses and the main bijection -/

/-- Left inverse: `tridentToCode (codeToTrident E) = E`. -/
@[simp] theorem tridentToCode_codeToTrident {n : ℕ} (E : ChungFellerCode n) :
    tridentToCode (codeToTrident E) = E := by
  refine ChungFellerCode.ext (DyckWord.ext ?_) (succBottomCol_codeToTrident E)
    (succMiddleCol_codeToTrident E)
  rw [tridentToCode_dyck_toList]
  refine List.ext_getElem (by simp [delList, ← E.dyck.two_mul_semilength_eq_length,
    E.semilength_dyck]) fun i hi₁ hi₂ ↦ ?_
  have hi : i < 2 * n := by simpa [delList] using hi₁
  set A := codeToTrident E
  have hdelU : ∀ j : Fin n, (delUIdx A.1 j).val = nthPos .U E.dyck.toList j.val :=
    fun j ↦ by
      dsimp only [delUIdx]
      rw [codeToTrident_bottom_val, codeToTrident_middle_bottomCol_val,
        codeToTrident_top_bottomCol_val, codeToTrident_bottomCol,
        codeToTrident_middle_succAbove_val, ← skip3_eq_gaps]
      exact unskip3_skip3 (Nat.lt_succ_of_lt (gapPos_strictMono E.semilength_dyck E.q_lt_s))
        (Nat.succ_lt_succ (Nat.lt_succ_of_le
          ((gapPos_strictMono E.semilength_dyck).monotone (s_le_insertCol E))))
  have hstepU : delStep A.1 ⟨i, hi⟩ = .U ↔ E.dyck.toList[i] = .U := by
    rw [delStep_eq_U_iff]
    constructor
    · rintro ⟨j, hj⟩
      have hpos := (congrArg Fin.val hj).symm.trans (hdelU j)
      have hjU : j.val < E.dyck.toList.count .U := by
        rw [show E.dyck.toList.count .U = n from E.semilength_dyck]; exact j.isLt
      have hg := nthPos_getElem? hjU
      rw [← hpos, List.getElem?_eq_getElem hi₂, Option.some.injEq] at hg; exact hg
    · intro hiU
      have hget : E.dyck.toList[i]? = some .U := by rw [List.getElem?_eq_getElem hi₂, hiU]
      have hcU : E.dyck.toList.count .U = n := E.semilength_dyck
      have hle := (List.take_sublist (i + 1) E.dyck.toList).count_le .U
      rw [List.take_add_one, hget, Option.toList_some, List.count_append, hcU] at hle
      simp only [List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at hle
      refine ⟨⟨(E.dyck.toList.take i).count .U, by omega⟩, Fin.ext ?_⟩
      rw [hdelU]
      exact (nthPos_eq_iff (by rw [hcU]; omega) i).mpr ⟨hi₂, hget, rfl⟩
  simp only [delList, List.getElem_ofFn]
  cases h : E.dyck.toList[i]
  · exact hstepU.mpr h
  · cases hd : delStep A.1 ⟨i, hi⟩ with
    | U => rw [h] at hstepU; exact absurd (hstepU.mp hd) (by decide)
    | D => rfl

private theorem gapPos_tridentToCode_q {n : ℕ} (A : TridentTableau (n + 1)) :
    gapPos (tridentToCode A).dyck n (tridentToCode A).q = A.1.bottom.val := by
  set q := A.succBottomCol
  have hqc : q < A.1.bottomCol := A.succBottomCol_lt_bottomCol
  have hqn : q.val < n := lt_of_lt_of_le hqc (Nat.le_of_lt_succ A.1.bottomCol.isLt)
  rw [tridentToCode_q, gapPos_of_lt hqn, tridentToCode_dyck_toList,
    show q.val = (⟨q.val, hqn⟩ : Fin n).val from rfl,
    nthPos_delList A.1 .D (delDIdx A.1) (delDIdx_strictMono A.1) (delStep_eq_D_iff A.1)]
  dsimp only [delDIdx]
  have hca : A.1.bottomCol.succAbove ⟨q.val, hqn⟩ = q :=
    Fin.succAbove_of_castSucc_lt _ _ hqc
  rw [hca, A.succBottomCol_spec]
  have hne : A.1.bottom.val + 1 ≠ (A.1.middle A.1.bottomCol).val := by
    rw [← A.succBottomCol_spec]
    exact Fin.val_ne_of_ne (A.1.disjoint_top_middle q A.1.bottomCol)
  have h1 := A.1.bottom_lt_middle; have h2 := A.1.middle_lt_top A.1.bottomCol
  dsimp only [unskip3]; split_ifs <;> omega

private theorem gapPos_tridentToCode_s_add_one {n : ℕ} (A : TridentTableau (n + 1)) :
    gapPos (tridentToCode A).dyck n (tridentToCode A).s + 1 =
      (A.1.middle A.1.bottomCol).val := by
  rw [tridentToCode_s]
  obtain ⟨_, hsc⟩ := trident_decomposition A
  rcases hsc with hlt | ⟨heq, hlast⟩
  · have hsn : A.succMiddleCol.val < n :=
      lt_of_lt_of_le hlt (Nat.le_of_lt_succ A.1.bottomCol.isLt)
    rw [gapPos_of_lt hsn, tridentToCode_dyck_toList,
      show A.succMiddleCol.val = (⟨A.succMiddleCol.val, hsn⟩ : Fin n).val from rfl,
      nthPos_delList A.1 .D (delDIdx A.1) (delDIdx_strictMono A.1) (delStep_eq_D_iff A.1)]
    dsimp only [delDIdx]
    have hca : A.1.bottomCol.succAbove ⟨A.succMiddleCol.val, hsn⟩ = A.succMiddleCol :=
      Fin.succAbove_of_castSucc_lt _ _ hlt
    rw [hca, A.succMiddleCol_spec]
    have h1 := A.1.bottom_lt_middle; have h2 := A.1.middle_lt_top A.1.bottomCol
    have hsd : (A.1.top A.succMiddleCol).val < (A.1.top A.1.bottomCol).val := A.1.top_strictMono hlt
    rw [A.succMiddleCol_spec] at hsd
    dsimp only [unskip3]; split_ifs <;> omega
  · have hsl : A.succMiddleCol = Fin.last n := Fin.ext (by rw [heq, Fin.val_last]; omega)
    rw [hsl, gapPos_last]
    have htop := A.top_bottomCol_val_of_succMiddleCol_eq heq
    have hms := A.succMiddleCol_spec; rw [heq] at hms; omega

private theorem gapPos_tridentToCode_c_add_two {n : ℕ} (A : TridentTableau (n + 1)) :
    gapPos (tridentToCode A).dyck n A.1.bottomCol + 2 = (A.1.top A.1.bottomCol).val := by
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ A.1.bottomCol.isLt) with hc | hc
  · rw [gapPos_of_lt hc, tridentToCode_dyck_toList,
      show A.1.bottomCol.val = (⟨A.1.bottomCol.val, hc⟩ : Fin n).val from rfl,
      nthPos_delList A.1 .D (delDIdx A.1) (delDIdx_strictMono A.1) (delStep_eq_D_iff A.1)]
    dsimp only [delDIdx]
    have hca : A.1.bottomCol.succAbove ⟨A.1.bottomCol.val, hc⟩ =
        ⟨A.1.bottomCol.val + 1, by omega⟩ := by
      rw [Fin.succAbove_of_le_castSucc _ _ (by simp)]; rfl
    have hsucc : (A.1.top ⟨A.1.bottomCol.val + 1, by omega⟩).val =
        (A.1.top A.1.bottomCol).val + 1 := by
      have hlt_top : (A.1.top A.1.bottomCol).val < 2 * (n + 1) :=
        lt_of_lt_of_le (A.1.top_strictMono
            (show A.1.bottomCol < ⟨A.1.bottomCol.val + 1, by omega⟩ by simp [Fin.lt_def]))
          (Nat.le_of_lt_succ (A.1.top ⟨A.1.bottomCol.val + 1, by omega⟩).isLt)
      have htri := (TridentShapeTableau.isTridentTableau_def A.1).mp A.2
      obtain ⟨r, hr⟩ := htri.2.2.resolve_right (by omega)
      have hcr : A.1.bottomCol < r :=
        A.1.top_strictMono.lt_iff_lt.mp
          (show (A.1.top A.1.bottomCol).val < (A.1.top r).val by omega)
      have hle : (A.1.top ⟨A.1.bottomCol.val + 1, by omega⟩).val ≤ (A.1.top r).val :=
        A.1.top_strictMono.monotone (by simp [Fin.le_def]; omega)
      have hgt : (A.1.top A.1.bottomCol).val <
          (A.1.top ⟨A.1.bottomCol.val + 1, by omega⟩).val :=
        A.1.top_strictMono (by simp [Fin.lt_def])
      omega
    rw [hca, hsucc]
    have h1 := A.1.bottom_lt_middle; have h2 := A.1.middle_lt_top A.1.bottomCol
    dsimp only [unskip3]; split_ifs <;> omega
  · have hcl : A.1.bottomCol = Fin.last n := Fin.ext hc
    rw [hcl, gapPos_last, A.1.top_last_val (by omega)]; omega

private theorem insertCol_tridentToCode {n : ℕ} (A : TridentTableau (n + 1)) :
    insertCol (tridentToCode A) = A.1.bottomCol := by
  apply Fin.ext; rw [insertCol_def, tridentToCode_dyck_toList]
  rw [count_take_delList A.1 .U (delUIdx A.1) (delUIdx_strictMono A.1) (delStep_eq_U_iff A.1)]
  have hgs : gapPos (tridentToCode A).dyck n (tridentToCode A).s =
      (A.1.middle A.1.bottomCol).val - 1 := by
    have := gapPos_tridentToCode_s_add_one A; omega
  rw [hgs]
  have hfilt : (Finset.univ.filter fun j : Fin n ↦
      (delUIdx A.1 j).val < (A.1.middle A.1.bottomCol).val - 1) =
      Finset.univ.filter fun j : Fin n ↦ j.val < A.1.bottomCol.val := by
    ext j; simp only [mem_filter, mem_univ, true_and]
    rw [show (delUIdx A.1 j).val = unskip3 A.1.bottom.val (A.1.middle A.1.bottomCol).val
      (A.1.top A.1.bottomCol).val (A.1.middle (A.1.bottomCol.succAbove j)).val from rfl,
      unskip3_lt_sub_one_iff A.1.bottom_lt_middle (A.1.middle_lt_top A.1.bottomCol)
        (Fin.val_ne_of_ne (A.1.bottom_ne_middle _).symm)
        (Fin.val_ne_of_ne (A.1.middle_strictMono.injective.ne (Fin.succAbove_ne _ j)))
        (Fin.val_ne_of_ne (A.1.disjoint_top_middle _ _).symm)]
    change A.1.middle (A.1.bottomCol.succAbove j) < A.1.middle A.1.bottomCol ↔ _
    rw [A.1.middle_strictMono.lt_iff_lt]
    rcases lt_or_ge j.castSucc A.1.bottomCol with h | h
    · rw [Fin.succAbove_of_castSucc_lt _ _ h]; exact ⟨fun _ ↦ h, fun _ ↦ h⟩
    · rw [Fin.succAbove_of_le_castSucc _ _ h]
      have h1 : ¬ j.succ < A.1.bottomCol := by
        simp [Fin.lt_def]; change A.1.bottomCol.val ≤ j.val at h; omega
      have h2 : ¬ j.val < A.1.bottomCol.val := by change A.1.bottomCol.val ≤ j.val at h; omega
      simp [h1, h2]
  change (Finset.univ.filter fun j : Fin n ↦
    (delUIdx A.1 j).val < (A.1.middle A.1.bottomCol).val - 1).card = _
  rw [hfilt, ← Fintype.card_subtype]
  refine (Fintype.card_congr ?_).trans (Fintype.card_fin A.1.bottomCol.val)
  exact ⟨fun x ↦ ⟨x.1.val, x.2⟩,
    fun i ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ A.1.bottomCol.isLt)⟩, i.isLt⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Right inverse: `codeToTrident (tridentToCode A) = A`. -/
@[simp] theorem codeToTrident_tridentToCode {n : ℕ} (A : TridentTableau (n + 1)) :
    codeToTrident (tridentToCode A) = A := by
  set E := tridentToCode A
  have hc : insertCol E = A.1.bottomCol := insertCol_tridentToCode A
  have ha : gapPos E.dyck n E.q = A.1.bottom.val := gapPos_tridentToCode_q A
  have hb : gapPos E.dyck n E.s + 1 = (A.1.middle A.1.bottomCol).val :=
    gapPos_tridentToCode_s_add_one A
  have hd : gapPos E.dyck n (insertCol E) + 2 = (A.1.top A.1.bottomCol).val := by
    rw [hc]; exact gapPos_tridentToCode_c_add_two A
  apply Subtype.ext; ext k
  · rcases eq_or_ne k A.1.bottomCol with rfl | hk
    · conv_lhs => rw [← hc, ← codeToTrident_bottomCol E]
      rw [codeToTrident_top_bottomCol_val, hd]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      conv_lhs => rw [← hc]
      rw [codeToTrident_top_succAbove_val, ← skip3_eq_gaps, ha, hb, hd]
      change skip3 _ _ _ (nthPos .D (delList A.1) j.val) = _
      rw [nthPos_delList A.1 .D (delDIdx A.1) (delDIdx_strictMono A.1) (delStep_eq_D_iff A.1)]
      exact skip3_delDIdx A.1 j
  · rcases eq_or_ne k A.1.bottomCol with rfl | hk
    · conv_lhs => rw [← hc, ← codeToTrident_bottomCol E]
      rw [codeToTrident_middle_bottomCol_val, hb]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      conv_lhs => rw [← hc]
      rw [codeToTrident_middle_succAbove_val, ← skip3_eq_gaps, ha, hb, hd]
      change skip3 _ _ _ (nthPos .U (delList A.1) j.val) = _
      rw [nthPos_delList A.1 .U (delUIdx A.1) (delUIdx_strictMono A.1) (delStep_eq_U_iff A.1)]
      exact skip3_delUIdx A.1 j
  · rw [codeToTrident_bottomCol, hc]
  · rw [codeToTrident_bottom_val, ha]

/-- Explicit bijection $\mathcal{E}_n \simeq \mathcal{A}_{n+1}$ between Chung–Feller codes of
order `n` and trident tableaux with `n + 1` columns. -/
def codeToTridentEquiv (n : ℕ) : ChungFellerCode n ≃ TridentTableau (n + 1) where
  toFun := codeToTrident
  invFun := tridentToCode
  left_inv := tridentToCode_codeToTrident
  right_inv := codeToTrident_tridentToCode

@[simp] theorem codeToTridentEquiv_apply (n : ℕ) (E : ChungFellerCode n) :
    codeToTridentEquiv n E = codeToTrident E := by rfl

@[simp] theorem codeToTridentEquiv_symm_apply (n : ℕ) (A : TridentTableau (n + 1)) :
    (codeToTridentEquiv n).symm A = tridentToCode A := by rfl

/-- Subclass-restricted bijection $\mathcal{E}_n^{(e)} \simeq \mathcal{A}_{n+1}^{(e)}$ for
every `n : ℕ` and `e : Fin 3`. -/
def codeSubToTridentEquiv (n : ℕ) (e : Fin 3) :
    {E : ChungFellerCode n // E.subclass = e} ≃ TridentSub e (n + 1) where
  toFun E := ⟨codeToTrident E.1, (subclass_codeToTrident E.1).trans E.2⟩
  invFun A := ⟨tridentToCode A.1, (subclass_tridentToCode A.1).trans A.2⟩
  left_inv E := Subtype.ext (tridentToCode_codeToTrident E.1)
  right_inv A := Subtype.ext (codeToTrident_tridentToCode A.1)

@[simp] theorem codeSubToTridentEquiv_apply_coe (n : ℕ) (e : Fin 3)
    (E : {E : ChungFellerCode n // E.subclass = e}) :
    (codeSubToTridentEquiv n e E).1 = codeToTrident E.1 := by rfl

@[simp] theorem codeSubToTridentEquiv_symm_apply_coe (n : ℕ) (e : Fin 3)
    (A : TridentSub e (n + 1)) :
    ((codeSubToTridentEquiv n e).symm A).1 = tridentToCode A.1 := by rfl

/-- **Main Bijection** (`thm:main-bijection`): for every `2 ≤ n`, an explicit bijection between
two-wall tableaux $\mathcal{B}_n$ and trident tableaux $\mathcal{A}_{n+1}$. -/
def mainBijection {n : ℕ} (hn : 2 ≤ n) : TwoWallTableau n ≃ TridentTableau (n + 1) :=
  (twoWallToCodeEquiv hn).trans (codeToTridentEquiv n)

@[simp] theorem mainBijection_apply {n : ℕ} (hn : 2 ≤ n) (B : TwoWallTableau n) :
    mainBijection hn B = codeToTrident (twoWallToCode hn B) := by
  dsimp only [mainBijection]; rw [Equiv.trans_apply, twoWallToCodeEquiv_apply,
    codeToTridentEquiv_apply]

@[simp] theorem mainBijection_symm_apply {n : ℕ} (hn : 2 ≤ n) (A : TridentTableau (n + 1)) :
    (mainBijection hn).symm A = codeToTwoWall hn (tridentToCode A) := by
  dsimp only [mainBijection]
  rw [Equiv.symm_trans_apply, codeToTridentEquiv_symm_apply, twoWallToCodeEquiv_symm_apply]

theorem subclass_mainBijection {n : ℕ} (hn : 2 ≤ n) (B : TwoWallTableau n) :
    (mainBijection hn B).subclass =
      ⟨B.decreasingCount, Nat.lt_succ_of_le B.decreasingCount_le_two⟩ := by
  rw [mainBijection_apply, subclass_codeToTrident, subclass_twoWallToCode]

/-- Subclass-restricted bijection $\mathcal{B}_n^{(e)} \simeq \mathcal{A}_{n+1}^{(e)}$ for
every `2 ≤ n` and `e : Fin 3`. -/
def mainBijectionSub {n : ℕ} (hn : 2 ≤ n) (e : Fin 3) :
    TwoWallSub e n ≃ TridentSub e (n + 1) :=
  (twoWallSubToCodeEquiv hn e).trans (codeSubToTridentEquiv n e)

@[simp] theorem mainBijectionSub_apply_coe {n : ℕ} (hn : 2 ≤ n) (e : Fin 3)
    (B : TwoWallSub e n) : (mainBijectionSub hn e B).1 = mainBijection hn B.1 := by
  dsimp only [mainBijectionSub]
  rw [Equiv.trans_apply, codeSubToTridentEquiv_apply_coe, twoWallSubToCodeEquiv_apply_coe,
    mainBijection_apply]

@[simp] theorem mainBijectionSub_symm_apply_coe {n : ℕ} (hn : 2 ≤ n) (e : Fin 3)
    (A : TridentSub e (n + 1)) :
    ((mainBijectionSub hn e).symm A).1 = (mainBijection hn).symm A.1 := by
  dsimp only [mainBijectionSub]
  rw [Equiv.symm_trans_apply, twoWallSubToCodeEquiv_symm_apply_coe,
    codeSubToTridentEquiv_symm_apply_coe, mainBijection_symm_apply]

/-! ### Exact enumerations and generating function specialization -/

theorem aSubCount_eq_bSubCount {n : ℕ} (hn : 2 ≤ n) (e : Fin 3) :
    aSubCount e (n + 1) = bSubCount e n := by
  rw [aSubCount_def, bSubCount_def]; exact (Fintype.card_congr (mainBijectionSub hn e)).symm

/-- Number of trident tableaux in $\mathcal{A}_{n+1}^{(0)}$ for `2 ≤ n`. -/
theorem aSubCount_zero {n : ℕ} (hn : 2 ≤ n) : aSubCount 0 (n + 1) = n.choose 2 * catalan n := by
  rw [aSubCount_eq_bSubCount hn 0, bSubCount_zero hn]

/-- Number of trident tableaux in $\mathcal{A}_{n+1}^{(1)}$ for `2 ≤ n`. -/
theorem aSubCount_one {n : ℕ} (hn : 2 ≤ n) : aSubCount 1 (n + 1) = (n - 1) * catalan n := by
  rw [aSubCount_eq_bSubCount hn 1, bSubCount_one hn]

/-- Number of trident tableaux in $\mathcal{A}_{n+1}^{(2)}$ for `2 ≤ n`. -/
theorem aSubCount_two {n : ℕ} (hn : 2 ≤ n) : aSubCount 2 (n + 1) = catalan n := by
  rw [aSubCount_eq_bSubCount hn 2, bSubCount_two hn]

/-- Shifted identity $a_{n+1} = b_n$ for every `2 ≤ n`. -/
theorem aCount_add_one {n : ℕ} (hn : 2 ≤ n) : aCount (n + 1) = bCount n := by
  rw [aCount_def, bCount_def]; exact (Fintype.card_congr (mainBijection hn)).symm

/-- Exact count $a_{n+1} = \binom{n+1}{2} C_n$ for every `2 ≤ n`. -/
theorem aCount_add_one_eq {n : ℕ} (hn : 2 ≤ n) :
    aCount (n + 1) = (n + 1).choose 2 * catalan n := by
  rw [aCount_add_one hn, bCount_eq hn]

/-- Unified exact formula $a_n = \binom{n}{2} C_{n-1}$ (`tridentFormula n`) for every `n : ℕ`. -/
theorem aCount_eq (n : ℕ) : aCount n = tridentFormula n := by
  rcases n with _ | _ | _ | k
  · simp
  · simp
  · simp
  · rw [aCount_add_one_eq (n := k + 2) (by omega), tridentFormula_def]; simp

theorem aCount_three : aCount 3 = 6 := by rw [aCount_eq, tridentFormula_three]
theorem aCount_four : aCount 4 = 30 := by rw [aCount_eq, tridentFormula_four]
theorem aCount_five : aCount 5 = 140 := by rw [aCount_eq, tridentFormula_five]
theorem aCount_six : aCount 6 = 630 := by rw [aCount_eq, tridentFormula_six]
theorem aCount_seven : aCount 7 = 2772 := by rw [aCount_eq, tridentFormula_seven]

/-- Formal ordinary generating function $\sum_{n \ge 0} a_n X^n$ over `ℚ`. -/
noncomputable def aCountOGF : PowerSeries ℚ := PowerSeries.mk fun n ↦ (aCount n : ℚ)

theorem aCountOGF_def : aCountOGF = PowerSeries.mk fun n ↦ (aCount n : ℚ) := by rfl

@[simp] theorem coeff_aCountOGF (n : ℕ) : PowerSeries.coeff n aCountOGF = (aCount n : ℚ) := by
  rw [aCountOGF_def, PowerSeries.coeff_mk]

/-- Specialization of the formal OGF: `aCountOGF = tridentOGF`. -/
theorem aCountOGF_eq_tridentOGF : aCountOGF = tridentOGF := by
  ext n; rw [coeff_aCountOGF, coeff_tridentOGF, aCount_eq]

/-- Algebraic equation $A(X)^2 (1 - 4 X)^3 = X^4$ satisfied by `aCountOGF`. -/
theorem aCountOGF_sq_mul_one_sub_four_X_cube :
    aCountOGF ^ 2 * (1 - 4 • PowerSeries.X) ^ 3 = PowerSeries.X ^ 4 := by
  rw [aCountOGF_eq_tridentOGF, tridentOGF_sq_mul_one_sub_four_X_cube]

/-- Real-analytic ordinary generating function identity: for `|z| < 1 / 4`,
$\sum_{n=0}^\infty a_n z^n = \frac{z^2}{(1 - 4z)^{3/2}}$. -/
theorem hasSum_aCount {z : ℝ} (hz : |z| < 1 / 4) :
    HasSum (fun n : ℕ ↦ (aCount n : ℝ) * z ^ n) (z ^ 2 / (1 - 4 * z) ^ ((3 : ℝ) / 2)) :=
  (hasSum_tridentFormula hz).congr_fun fun n ↦ by rw [aCount_eq]

end Papers.arxiv_2609_28892
