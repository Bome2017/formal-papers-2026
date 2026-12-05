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

public import Papers.arxiv_2609_28892.Bijection
public import Papers.arxiv_2609_28892.TridentNetwork
public import Papers.arxiv_2609_28892.NetworkDecodingProps

import Mathlib.Tactic.FinCases

/-!
# Concrete Examples and Figure Verifications

This module formalizes and verifies all concrete tableau and bijection examples from Hexuan Liu,
*Trident Tableaux for Tree-Child Networks with One Reticulation Node: A Bijection with Two-Wall
Tableaux* (`arXiv:2609.28892v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2609_28892.fig1TridentOne`, `Papers.arxiv_2609_28892.fig1TridentTwo`,
  `Papers.arxiv_2609_28892.fig2TwoWallOne`, `Papers.arxiv_2609_28892.fig2TwoWallTwo`:
  Figure 1 and Figure 2 tableaux, together with `fig2TwoWallOne_bijection` and
  `fig2TwoWallTwo_bijection`.
- `Papers.arxiv_2609_28892.fig3Tableau`, `Papers.arxiv_2609_28892.fig3Net`,
  `Papers.arxiv_2609_28892.fig3Choice`, `Papers.arxiv_2609_28892.fig3_spec`:
  Figure 3 (`trident-correspondence.pdf`) network–tableau trident correspondence witness.
- `Papers.arxiv_2609_28892.fig5Dyck`, `Papers.arxiv_2609_28892.fig5Code`,
  `Papers.arxiv_2609_28892.fig5Trident`, `Papers.arxiv_2609_28892.fig5_spec`:
  Figure 5 gap-insertion verification (`P = XXXYXYYXYY`, `(q, s) = (0, 2)`, `c = 4`).
- `Papers.arxiv_2609_28892.appExample1TwoWall`, `Papers.arxiv_2609_28892.appExample2TwoWall`,
  `Papers.arxiv_2609_28892.appExample3TwoWall` and matching codes, trident tableaux, and
  `_spec` theorems for Appendix Examples A.1, A.2, and A.3 across all three subclasses `0, 1, 2`.

## Source correspondence

- `arxiv.tex` §2 (Figures 1 and 2, `trident-tableaux.pdf`, `2-wall-tableaux.pdf`):
  `fig1TridentOne`, `fig1TridentTwo`, `fig2TwoWallOne`, `fig2TwoWallTwo`,
  `fig2TwoWallOne_bijection`, `fig2TwoWallOne_spec`, `fig2TwoWallTwo_bijection`,
  `fig2TwoWallTwo_spec`.
- `arxiv.tex` §2.2 (`\label{fig:trident-correspondence}`, `trident-correspondence.pdf`,
  lines 211–223): `fig3Tableau`, `fig3Net`, `fig3Choice`, `fig3_spec`.
- `arxiv.tex` §5.2 (`\label{fig:bijection-example}`, `bijection-example.pdf`): `fig5Dyck`,
  `fig5Code`, `fig5Trident`, `fig5_spec`.
- `arxiv.tex` Appendix A (`\label{app:examples}`, lines 536–706): `appExample1TwoWall`..
  `appExample3_spec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_28892

open Combinatorics

private theorem count_D_le_count_U_of_fin {l : List DyckStep}
    (h : ∀ i : Fin (l.length + 1), (l.take i.val).count .D ≤ (l.take i.val).count .U) (i : ℕ) :
    (l.take i).count .D ≤ (l.take i).count .U := by
  rcases lt_or_ge i l.length with hi | hi
  · exact h ⟨i, Nat.lt_succ_of_lt hi⟩
  · rw [List.take_of_length_le hi]; simpa using h ⟨l.length, Nat.lt_succ_self _⟩

private theorem twoWallWordList_eq_of_decide {n : ℕ} (B : TwoWallTableau n) (l : List DyckStep)
    (hlen : l.length = 2 * n)
    (hstep : ∀ k : Fin (2 * n),
      (l[k.val]? = some .U → ∃ j : Fin n, B.bottom j = k) ∧
      (l[k.val]? = some .D → ∃ j : Fin n, B.top j = k)) :
    B.twoWallWordList = l := by
  refine List.ext_getElem (by rw [B.twoWallWordList_length, hlen]) fun k hk₁ hk₂ ↦ ?_
  have hk : k < 2 * n := by rwa [B.twoWallWordList_length] at hk₁
  rw [B.twoWallWordList_getElem k hk]
  have hget : l[k]? = some l[k] := List.getElem?_eq_getElem hk₂
  cases hl : l[k] <;> rw [hl] at hget
  · obtain ⟨j, hj⟩ := (hstep ⟨k, hk⟩).1 hget; rw [← hj, B.stepAt_bottom]
  · obtain ⟨j, hj⟩ := (hstep ⟨k, hk⟩).2 hget; rw [← hj, B.stepAt_top]

private def nthPosEval : DyckStep → List DyckStep → ℕ → ℕ
  | _, [], _ => 0
  | s, a :: t, 0 => if a = s then 0 else 1 + nthPosEval s t 0
  | s, a :: t, r + 1 => if a = s then 1 + nthPosEval s t r else 1 + nthPosEval s t (r + 1)

private theorem nthPos_eq_nthPosEval (s : DyckStep) (l : List DyckStep) (r : ℕ) :
    nthPos s l r = nthPosEval s l r := by
  induction l generalizing r with
  | nil => rw [nthPos_nil]; rfl
  | cons a t ih =>
    cases r with
    | zero => rw [nthPos_cons_zero, ih]; rfl
    | succ r' => rw [nthPos_cons_succ, ih r', ih (r' + 1)]; rfl

private theorem insertCol_eq_of {n : ℕ} {E : ChungFellerCode n} {c : Fin (n + 1)}
    (h : (E.dyck.toList.take
      (if E.s.val < n then nthPosEval .D E.dyck.toList E.s.val else 2 * n)).count .U =
      c.val) : insertCol E = c :=
  Fin.ext (by rw [insertCol_def, gapPos_def]; simpa only [nthPos_eq_nthPosEval] using h)

private theorem codeToTrident_eq_of {n : ℕ} (E : ChungFellerCode n) (T : TridentTableau (n + 1))
    (hc : insertCol E = T.1.bottomCol)
    (hb : (if E.q.val < n then nthPosEval .D E.dyck.toList E.q.val else 2 * n) = T.1.bottom.val)
    (hmc : (if E.s.val < n then nthPosEval .D E.dyck.toList E.s.val else 2 * n) + 1 =
      (T.1.middle T.1.bottomCol).val)
    (htc : (if T.1.bottomCol.val < n then
        nthPosEval .D E.dyck.toList T.1.bottomCol.val else 2 * n) + 2 =
      (T.1.top T.1.bottomCol).val)
    (hm : ∀ j : Fin n,
      (let p := nthPosEval .U E.dyck.toList j.val
       let gq := if E.q.val < n then nthPosEval .D E.dyck.toList E.q.val else 2 * n
       let gs := if E.s.val < n then nthPosEval .D E.dyck.toList E.s.val else 2 * n
       let gc := if T.1.bottomCol.val < n then
         nthPosEval .D E.dyck.toList T.1.bottomCol.val else 2 * n
       p + (if gq ≤ p then 1 else 0) + (if gs ≤ p then 1 else 0) +
         (if gc ≤ p then 1 else 0)) =
        (T.1.middle (T.1.bottomCol.succAbove j)).val)
    (ht : ∀ j : Fin n,
      (let p := nthPosEval .D E.dyck.toList j.val
       let gq := if E.q.val < n then nthPosEval .D E.dyck.toList E.q.val else 2 * n
       let gs := if E.s.val < n then nthPosEval .D E.dyck.toList E.s.val else 2 * n
       let gc := if T.1.bottomCol.val < n then
         nthPosEval .D E.dyck.toList T.1.bottomCol.val else 2 * n
       p + (if gq ≤ p then 1 else 0) + (if gs ≤ p then 1 else 0) +
         (if gc ≤ p then 1 else 0)) =
        (T.1.top (T.1.bottomCol.succAbove j)).val) :
    codeToTrident E = T := by
  apply Subtype.ext; ext k
  · rcases eq_or_ne k T.1.bottomCol with rfl | hk
    · conv_lhs => rw [← hc, ← codeToTrident_bottomCol E]
      rw [codeToTrident_top_bottomCol_val, hc, gapPos_def, nthPos_eq_nthPosEval]; exact htc
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      conv_lhs => rw [← hc]
      rw [codeToTrident_top_succAbove_val, hc]
      simp only [gapPos_def, nthPos_eq_nthPosEval]; exact ht j
  · rcases eq_or_ne k T.1.bottomCol with rfl | hk
    · conv_lhs => rw [← hc, ← codeToTrident_bottomCol E]
      rw [codeToTrident_middle_bottomCol_val, gapPos_def, nthPos_eq_nthPosEval]; exact hmc
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      conv_lhs => rw [← hc]
      rw [codeToTrident_middle_succAbove_val, hc]
      simp only [gapPos_def, nthPos_eq_nthPosEval]; exact hm j
  · rw [codeToTrident_bottomCol, hc]
  · rw [codeToTrident_bottom_val, gapPos_def, nthPos_eq_nthPosEval]; exact hb

/-! ### Figures 1 and 2 (`n = 5` / `n + 1 = 6`) -/

/-- Figure 1(i) trident tableau on `6` columns (0-indexed entries in `Fin 13`). -/
def fig1TridentOne : TridentTableau 6 :=
  ⟨{ top := ![1, 4, 7, 9, 10, 12]
     middle := ![0, 2, 5, 6, 8, 11]
     bottomCol := 3
     bottom := 3
     top_strictMono := by decide
     middle_strictMono := by decide
     middle_lt_top := by decide
     bottom_lt_middle := by decide
     disjoint_top_middle := by decide
     bottom_ne_top := by decide
     bottom_ne_middle := by decide }, by decide⟩

/-- Figure 1(ii) trident tableau on `6` columns (0-indexed entries in `Fin 13`). -/
def fig1TridentTwo : TridentTableau 6 :=
  ⟨{ top := ![3, 7, 8, 10, 11, 12]
     middle := ![0, 1, 4, 5, 6, 9]
     bottomCol := 5
     bottom := 2
     top_strictMono := by decide
     middle_strictMono := by decide
     middle_lt_top := by decide
     bottom_lt_middle := by decide
     disjoint_top_middle := by decide
     bottom_ne_top := by decide
     bottom_ne_middle := by decide }, by decide⟩

/-- Figure 2(i) two-wall tableau on `5` columns (0-indexed entries in `Fin 10`, with red dashed
walls in the 2nd and 3rd columns, 0-indexed `{1, 2}`). -/
def fig2TwoWallOne : TwoWallTableau 5 :=
  ⟨![1, 3, 5, 7, 9], ![0, 2, 4, 6, 8], {1, 2},
    by decide, by decide, by decide, by decide, by decide⟩

/-- Figure 2(ii) two-wall tableau on `5` columns (0-indexed entries in `Fin 10`, with red dashed
walls in the 1st and 4th columns, 0-indexed `{0, 3}`). -/
def fig2TwoWallTwo : TwoWallTableau 5 :=
  ⟨![2, 6, 7, 8, 9], ![0, 1, 3, 4, 5], {0, 3},
    by decide, by decide, by decide, by decide, by decide⟩

/-- Dyck word `XYXYXYXYXY` of `fig2TwoWallOne`. -/
def fig2OneDyck : DyckWord :=
  ⟨[.U, .D, .U, .D, .U, .D, .U, .D, .U, .D], by decide, count_D_le_count_U_of_fin (by decide)⟩

/-- Chung–Feller code of `fig2TwoWallOne`: `P = XYXYXYXYXY`, `(q, s) = (1, 2)` (0-indexed). -/
def fig2OneCode : ChungFellerCode 5 :=
  ⟨fig2OneDyck, 1, 2, by decide, by decide⟩

/-- Dyck word `XXYXXXYYYY` of `fig2TwoWallTwo`. -/
def fig2TwoDyck : DyckWord :=
  ⟨[.U, .U, .D, .U, .U, .U, .D, .D, .D, .D], by decide, count_D_le_count_U_of_fin (by decide)⟩

/-- Chung–Feller code of `fig2TwoWallTwo`: `P = XXYXXXYYYY`, `(q, s) = (0, 3)` (0-indexed). -/
def fig2TwoCode : ChungFellerCode 5 :=
  ⟨fig2TwoDyck, 0, 3, by decide, by decide⟩

private theorem codeToTrident_fig2OneCode : codeToTrident fig2OneCode = fig1TridentOne := by
  have hc : insertCol fig2OneCode = 3 := insertCol_eq_of (by decide)
  exact codeToTrident_eq_of fig2OneCode fig1TridentOne hc
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Figure 2(i) corresponds under `mainBijection` to Figure 1(i). -/
theorem fig2TwoWallOne_bijection :
    mainBijection (by decide) fig2TwoWallOne = fig1TridentOne := by
  have hw : fig2TwoWallOne.twoWallWordList = [.U, .D, .U, .D, .U, .D, .U, .D, .U, .D] :=
    twoWallWordList_eq_of_decide fig2TwoWallOne _ (by decide) (by decide)
  have hd : fig2TwoWallOne.decreasingCount = 0 := by
    rw [fig2TwoWallOne.decreasingCount_def]
    have hcols : fig2TwoWallOne.decreasingCols = ∅ := by
      ext r; rw [fig2TwoWallOne.mem_decreasingCols, fig2TwoWallOne.isDecreasingCol_def]
      fin_cases r <;> decide
    rw [hcols]; rfl
  obtain ⟨hdyck, hq, hs⟩ := twoWallToCode_of_decreasingCount_eq_zero (by decide) hd
    (q₀ := 1) (s₀ := 2) (by decide) (by decide)
  have hcode : twoWallToCode (by decide) fig2TwoWallOne = fig2OneCode :=
    ChungFellerCode.ext (DyckWord.ext (hdyck.trans hw)) hq hs
  rw [mainBijection_apply, hcode]; exact codeToTrident_fig2OneCode

/-- Full specification for Figure 2(i) and Figure 1(i), including subclass `0`, inverse, and
Chung–Feller code. -/
theorem fig2TwoWallOne_spec :
    fig2TwoWallOne.decreasingCount = 0 ∧
      mainBijection (by decide) fig2TwoWallOne = fig1TridentOne ∧
      (mainBijection (by decide)).symm fig1TridentOne = fig2TwoWallOne ∧
      fig1TridentOne.subclass = 0 ∧
      tridentToCode fig1TridentOne = fig2OneCode := by
  have hbij := fig2TwoWallOne_bijection
  have hsymm : (mainBijection (by decide)).symm fig1TridentOne = fig2TwoWallOne :=
    (Equiv.symm_apply_eq _).mpr hbij.symm
  have hsub1 : fig1TridentOne.subclass = 0 := by
    rw [fig1TridentOne.subclass_eq_zero_iff,
      (fig1TridentOne.succMiddleCol_eq_iff (s := 2)).mpr (by decide)]
    decide
  refine ⟨?_, hbij, hsymm, hsub1, ?_⟩
  · have hsub := subclass_mainBijection (by decide) fig2TwoWallOne
    rw [hbij, hsub1] at hsub; exact (congrArg Fin.val hsub).symm
  · rw [← codeToTrident_fig2OneCode, tridentToCode_codeToTrident]

private theorem codeToTrident_fig2TwoCode : codeToTrident fig2TwoCode = fig1TridentTwo := by
  have hc : insertCol fig2TwoCode = 5 := insertCol_eq_of (by decide)
  exact codeToTrident_eq_of fig2TwoCode fig1TridentTwo hc
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Figure 2(ii) corresponds under `mainBijection` to Figure 1(ii). -/
theorem fig2TwoWallTwo_bijection :
    mainBijection (by decide) fig2TwoWallTwo = fig1TridentTwo := by
  have hw : fig2TwoWallTwo.twoWallWordList = [.U, .U, .D, .U, .U, .U, .D, .D, .D, .D] :=
    twoWallWordList_eq_of_decide fig2TwoWallTwo _ (by decide) (by decide)
  have hd : fig2TwoWallTwo.decreasingCount = 0 := by
    rw [fig2TwoWallTwo.decreasingCount_def]
    have hcols : fig2TwoWallTwo.decreasingCols = ∅ := by
      ext r; rw [fig2TwoWallTwo.mem_decreasingCols, fig2TwoWallTwo.isDecreasingCol_def]
      fin_cases r <;> decide
    rw [hcols]; rfl
  obtain ⟨hdyck, hq, hs⟩ := twoWallToCode_of_decreasingCount_eq_zero (by decide) hd
    (q₀ := 0) (s₀ := 3) (by decide) (by decide)
  have hcode : twoWallToCode (by decide) fig2TwoWallTwo = fig2TwoCode :=
    ChungFellerCode.ext (DyckWord.ext (hdyck.trans hw)) hq hs
  rw [mainBijection_apply, hcode]; exact codeToTrident_fig2TwoCode

/-- Full specification for Figure 2(ii) and Figure 1(ii), including subclass `0`, inverse, and
Chung–Feller code. -/
theorem fig2TwoWallTwo_spec :
    fig2TwoWallTwo.decreasingCount = 0 ∧
      mainBijection (by decide) fig2TwoWallTwo = fig1TridentTwo ∧
      (mainBijection (by decide)).symm fig1TridentTwo = fig2TwoWallTwo ∧
      fig1TridentTwo.subclass = 0 ∧
      tridentToCode fig1TridentTwo = fig2TwoCode := by
  have hbij := fig2TwoWallTwo_bijection
  have hsymm : (mainBijection (by decide)).symm fig1TridentTwo = fig2TwoWallTwo :=
    (Equiv.symm_apply_eq _).mpr hbij.symm
  have hsub1 : fig1TridentTwo.subclass = 0 := by
    rw [fig1TridentTwo.subclass_eq_zero_iff,
      (fig1TridentTwo.succMiddleCol_eq_iff (s := 3)).mpr (by decide)]
    decide
  refine ⟨?_, hbij, hsymm, hsub1, ?_⟩
  · have hsub := subclass_mainBijection (by decide) fig2TwoWallTwo
    rw [hbij, hsub1] at hsub; exact (congrArg Fin.val hsub).symm
  · rw [← codeToTrident_fig2TwoCode, tridentToCode_codeToTrident]

/-! ### Figure 3 (`trident-correspondence.pdf`) -/

/-- Concrete 6-column trident tableau realizing Figure 3 (`trident-correspondence.pdf`), with
three-cell column `bottomCol = 3` holding `(k, j, i) = (3, 6, 10)`, `k + 1 = 4` in `top 0`,
`j + 1 = 7` in `top 2`, and `i + 1 = 11` in `top 4` (illustrating the `i + 1` top-row case). -/
def fig3Tableau : TridentTableau 6 :=
  ⟨{ top := ![4, 5, 7, 10, 11, 12]
     middle := ![0, 1, 2, 6, 8, 9]
     bottomCol := 3
     bottom := 3
     top_strictMono := by decide
     middle_strictMono := by decide
     middle_lt_top := by decide
     bottom_lt_middle := by decide
     disjoint_top_middle := by decide
     bottom_ne_top := by decide
     bottom_ne_middle := by decide }, by decide⟩

/-- Decoded one-reticulation tree-child network realizing Figure 3 (`m = 7` leaves). -/
def fig3Net : OneRetTreeChild (DecodeVertex fig3Tableau.1) 7 :=
  decodeNetRaw fig3Tableau.1 (Equiv.refl (Fin 7))

/-- Canonical free-edge choice on `fig3Net` recovering `fig3Tableau.1` under `encodeTableau`. -/
def fig3Choice : FreeEdgeChoice fig3Net.1 :=
  decodeFreeChoiceRaw fig3Tableau.1 (Equiv.refl (Fin 7))

/-- Verification of Figure 3 (`trident-correspondence.pdf`): `fig3Tableau` has `bottomCol = 3`
with `k + 1`, `j + 1`, `i + 1` in top columns `0, 2, 4` (`subclass = 0`), `encodeTableau` on
`(fig3Net, fig3Choice)` recovers `fig3Tableau.1`, `HasTrident fig3Net.1` holds, and `fig3Net.1`
exhibits the exact local trident `(ρ, p₁, p₂, ℓ₀, ℓ₁, ℓ₂)` at `.ret` and leaves `4, 0, 2`. -/
theorem fig3_spec :
    fig3Tableau.1.bottomCol = 3 ∧
      (fig3Tableau.1.top 0).val = fig3Tableau.1.bottom.val + 1 ∧
      (fig3Tableau.1.top 2).val = (fig3Tableau.1.middle 3).val + 1 ∧
      (fig3Tableau.1.top 4).val = (fig3Tableau.1.top 3).val + 1 ∧
      fig3Tableau.subclass = 0 ∧
      encodeTableau fig3Net fig3Choice = fig3Tableau.1 ∧
      HasTrident fig3Net.1 ∧
      fig3Net.1.IsRetNode .ret ∧
      fig3Net.1.IsTreeNode (.tree ⟨fig3Tableau.1.bottom, by simp⟩) ∧
      fig3Net.1.IsTreeNode (.tree ⟨fig3Tableau.1.middle 3, by simp⟩) ∧
      (.tree ⟨fig3Tableau.1.bottom, by simp⟩ : DecodeVertex fig3Tableau.1) ≠
        .tree ⟨fig3Tableau.1.middle 3, by simp⟩ ∧
      fig3Net.1.IsLeaf (.leaf 0) ∧
      fig3Net.1.IsLeaf (.leaf 2) ∧
      fig3Net.1.IsLeaf (.leaf 4) ∧
      fig3Net.1.digraph.Adj .ret (.leaf 4) ∧
      fig3Net.1.digraph.Adj (.tree ⟨fig3Tableau.1.bottom, by simp⟩) .ret ∧
      fig3Net.1.digraph.Adj (.tree ⟨fig3Tableau.1.bottom, by simp⟩) (.leaf 0) ∧
      fig3Net.1.digraph.Adj (.tree ⟨fig3Tableau.1.middle 3, by simp⟩) .ret ∧
      fig3Net.1.digraph.Adj (.tree ⟨fig3Tableau.1.middle 3, by simp⟩) (.leaf 2) := by
  have hbcol : fig3Tableau.1.bottomCol = 3 := rfl
  have hk : (fig3Tableau.1.top 0).val = fig3Tableau.1.bottom.val + 1 := by decide
  have hj : (fig3Tableau.1.top 2).val = (fig3Tableau.1.middle 3).val + 1 := by decide
  have hi : (fig3Tableau.1.top 4).val = (fig3Tableau.1.top 3).val + 1 := by decide
  have hsub : fig3Tableau.subclass = 0 := by
    rw [fig3Tableau.subclass_eq_zero_iff,
      (fig3Tableau.succMiddleCol_eq_iff (s := 2)).mpr (by decide)]
    decide
  have henc : encodeTableau fig3Net fig3Choice = fig3Tableau.1 :=
    encodeTableau_decodeNetRaw fig3Tableau.1 (Equiv.refl (Fin 7))
  have htrid : HasTrident fig3Net.1 :=
    (hasTrident_iff_isTridentTableau fig3Net fig3Choice).mpr (by rw [henc]; exact fig3Tableau.2)
  have hret : fig3Net.1.IsRetNode .ret := (decodeNetRaw_isRetNode_iff _ _ _).mpr rfl
  have ht1 : fig3Net.1.IsTreeNode (.tree ⟨fig3Tableau.1.bottom, by simp⟩) :=
    (decodeNetRaw_isTreeNode_iff _ _ _).mpr ⟨_, rfl⟩
  have ht2 : fig3Net.1.IsTreeNode (.tree ⟨fig3Tableau.1.middle 3, by simp⟩) :=
    (decodeNetRaw_isTreeNode_iff _ _ _).mpr ⟨_, rfl⟩
  have hne : (.tree ⟨fig3Tableau.1.bottom, by simp⟩ : DecodeVertex fig3Tableau.1) ≠
      .tree ⟨fig3Tableau.1.middle 3, by simp⟩ := fun h ↦
    fig3Tableau.1.bottom_ne_middle 3 (congrArg Subtype.val (DecodeVertex.tree.inj h))
  have hl0 : fig3Net.1.IsLeaf (.leaf 0) := (decodeNetRaw_isLeaf_iff _ _ _).mpr ⟨0, rfl⟩
  have hl2 : fig3Net.1.IsLeaf (.leaf 2) := (decodeNetRaw_isLeaf_iff _ _ _).mpr ⟨2, rfl⟩
  have hl4 : fig3Net.1.IsLeaf (.leaf 4) := (decodeNetRaw_isLeaf_iff _ _ _).mpr ⟨4, rfl⟩
  have hc_b : compIdxT fig3Tableau.1 fig3Tableau.1.bottom = 0 := by
    have hlt : (compIdxT fig3Tableau.1 fig3Tableau.1.bottom).val < 1 :=
      (compIdxT_lt_succ_iff _ _ 0).mpr (by decide)
    exact Fin.ext (Nat.lt_one_iff.mp hlt)
  have hc_m : compIdxT fig3Tableau.1 (fig3Tableau.1.middle 3) = 2 := by
    have hlt : (compIdxT fig3Tableau.1 (fig3Tableau.1.middle 3)).val < 3 := by
      simpa [Fin.lt_def] using (compIdxT_lt_succ_iff fig3Tableau.1 _ 2).mpr (by decide)
    have hle : 2 ≤ (compIdxT fig3Tableau.1 (fig3Tableau.1.middle 3)).val := by
      simpa [Fin.le_def] using (succ_le_compIdxT_iff fig3Tableau.1 _ 1).mpr (by decide)
    apply Fin.ext
    change (compIdxT fig3Tableau.1 (fig3Tableau.1.middle 3)).val = 2
    omega
  have hdig : fig3Net.1.digraph = decodeDigraph fig3Tableau.1 (Equiv.refl (Fin 7)) :=
    decodeNetRaw_digraph fig3Tableau.1 (Equiv.refl (Fin 7))
  have ha0 : fig3Net.1.digraph.Adj .ret (.leaf 4) := by
    rw [hdig, decodeDigraph_adj_ret, eq_comm, firstInComp_eq_leaf_iff]
    refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun r hr ↦ ?_, by simp [hbcol]⟩
    rw [mem_compNonTop] at hr
    have hle : (3 : Fin 6).succ ≤ compIdxT fig3Tableau.1 r := hr.1 ▸ le_rfl
    have hlt : compIdxT fig3Tableau.1 r < (4 : Fin 6).succ := by rw [hr.1, hbcol]; decide
    have h1 := (succ_le_compIdxT_iff _ _ 3).mp hle
    have h2 := (compIdxT_lt_succ_iff _ _ 4).mp hlt
    have hr10 : r = fig3Tableau.1.top 3 := Fin.ext (by
      have hv1 : (fig3Tableau.1.top 3).val = 10 := by decide
      have hv2 : (fig3Tableau.1.top 4).val = 11 := by decide
      have hr1 : (fig3Tableau.1.top 3).val ≤ r.val := h1
      have hr2 : r.val < (fig3Tableau.1.top 4).val := h2
      omega)
    exact hr.2 (hr10 ▸ fig3Tableau.1.rowSymbolAt_top 3)
  have ha1 : fig3Net.1.digraph.Adj (.tree ⟨fig3Tableau.1.bottom, by simp⟩) .ret := by
    rw [hdig, decodeDigraph_adj_tree]; exact .inr (by simp)
  have hb1 : fig3Net.1.digraph.Adj (.tree ⟨fig3Tableau.1.bottom, by simp⟩) (.leaf 0) := by
    rw [hdig, decodeDigraph_adj_tree]; left; symm; rw [nextInComp_eq_leaf_iff]
    refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun r hr ↦ ?_, by simp [hc_b]⟩
    rw [mem_nextNonTop, hc_b] at hr
    have h2 : r < fig3Tableau.1.top 0 :=
      (compIdxT_lt_succ_iff _ _ 0).mp (hr.2.1 ▸ (by decide : (0 : Fin 7) < (0 : Fin 6).succ))
    have h1 : fig3Tableau.1.bottom.val < r.val := hr.1
    have hv1 : fig3Tableau.1.bottom.val = 3 := rfl
    have hv2 : (fig3Tableau.1.top 0).val = 4 := by decide
    have hr2 : r.val < (fig3Tableau.1.top 0).val := h2
    omega
  have ha2 : fig3Net.1.digraph.Adj (.tree ⟨fig3Tableau.1.middle 3, by simp⟩) .ret := by
    rw [hdig, decodeDigraph_adj_tree]; right; simp [hbcol]
  have hb2 : fig3Net.1.digraph.Adj (.tree ⟨fig3Tableau.1.middle 3, by simp⟩) (.leaf 2) := by
    rw [hdig, decodeDigraph_adj_tree]; left; symm; rw [nextInComp_eq_leaf_iff]
    refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun r hr ↦ ?_, by simp [hc_m]⟩
    rw [mem_nextNonTop, hc_m] at hr
    have h2 : r < fig3Tableau.1.top 2 :=
      (compIdxT_lt_succ_iff _ _ 2).mp (hr.2.1 ▸ (by decide : (2 : Fin 7) < (2 : Fin 6).succ))
    have h1 : (fig3Tableau.1.middle 3).val < r.val := hr.1
    have hv1 : (fig3Tableau.1.middle 3).val = 6 := by decide
    have hv2 : (fig3Tableau.1.top 2).val = 7 := by decide
    have hr2 : r.val < (fig3Tableau.1.top 2).val := h2
    omega
  exact ⟨hbcol, hk, hj, hi, hsub, henc, htrid, hret, ht1, ht2, hne, hl0, hl2, hl4,
    ha0, ha1, hb1, ha2, hb2⟩

/-! ### Figure 5 (`bijection-example.pdf`) -/

/-- Dyck word `P = XXXYXYYXYY` of Figure 5 (`semilength = 5`). -/
def fig5Dyck : DyckWord :=
  ⟨[.U, .U, .U, .D, .U, .D, .D, .U, .D, .D], by decide, count_D_le_count_U_of_fin (by decide)⟩

/-- Chung–Feller code `(P, q, s)` of Figure 5 with `P = XXXYXYYXYY` and `(q, s) = (0, 2)`
(1-indexed `(1, 3)`). -/
def fig5Code : ChungFellerCode 5 :=
  ⟨fig5Dyck, 0, 2, by decide, by decide⟩

/-- Trident tableau resulting from gap insertion on `fig5Code`: word
`X1 X2 X3 * Y1 X4 Y2 X5 Y3 X6 Y4 Y5 Y6` with three-cell column `c = 4` (1-indexed `5`). -/
def fig5Trident : TridentTableau 6 :=
  ⟨{ top := ![4, 6, 8, 10, 11, 12]
     middle := ![0, 1, 2, 5, 7, 9]
     bottomCol := 4
     bottom := 3
     top_strictMono := by decide
     middle_strictMono := by decide
     middle_lt_top := by decide
     bottom_lt_middle := by decide
     disjoint_top_middle := by decide
     bottom_ne_top := by decide
     bottom_ne_middle := by decide }, by decide⟩

/-- Verification of Figure 5: `insertCol fig5Code = 4`, forward insertion yields `fig5Trident`,
inverse deletion recovers `fig5Code`, and the subclass is `0`. -/
theorem fig5_spec :
    insertCol fig5Code = 4 ∧
      codeToTrident fig5Code = fig5Trident ∧
      tridentToCode fig5Trident = fig5Code ∧
      fig5Trident.subclass = 0 := by
  have hc : insertCol fig5Code = 4 := insertCol_eq_of (by decide)
  have hct : codeToTrident fig5Code = fig5Trident :=
    codeToTrident_eq_of fig5Code fig5Trident hc
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsub : fig5Trident.subclass = 0 := by
    rw [fig5Trident.subclass_eq_zero_iff,
      (fig5Trident.succMiddleCol_eq_iff (s := 2)).mpr (by decide)]
    decide
  exact ⟨hc, hct, hct ▸ tridentToCode_codeToTrident fig5Code, hsub⟩

/-! ### Appendix Examples A.1, A.2, and A.3 (`n = 3`) -/

/-- Appendix Example A.1 two-wall tableau (subclass `0`): top `3, 4, 6`, bottom `1, 2, 5`, walls
`{0, 1}` (1-indexed `{1, 2}`). -/
def appExample1TwoWall : TwoWallTableau 3 :=
  ⟨![2, 3, 5], ![0, 1, 4], {0, 1}, by decide, by decide, by decide, by decide, by decide⟩

/-- Dyck word `XXYYXY` shared by Examples A.1 and A.2 (`semilength = 3`). -/
def appExample1Dyck : DyckWord :=
  ⟨[.U, .U, .D, .D, .U, .D], by decide, count_D_le_count_U_of_fin (by decide)⟩

/-- Chung–Feller code `(XXYYXY, 0, 1)` (1-indexed `(1, 2)`) of Example A.1. -/
def appExample1Code : ChungFellerCode 3 :=
  ⟨appExample1Dyck, 0, 1, by decide, by decide⟩

/-- Resulting trident tableau of Example A.1 (`subclass = 0`). -/
def appExample1Trident : TridentTableau 4 :=
  ⟨{ top := ![3, 5, 7, 8]
     middle := ![0, 1, 4, 6]
     bottomCol := 2
     bottom := 2
     top_strictMono := by decide
     middle_strictMono := by decide
     middle_lt_top := by decide
     bottom_lt_middle := by decide
     disjoint_top_middle := by decide
     bottom_ne_top := by decide
     bottom_ne_middle := by decide }, by decide⟩

/-- Verification of Appendix Example A.1 (no decreasing wall columns, subclass `0`). -/
theorem appExample1_spec :
    appExample1TwoWall.twoWallWordList = [.U, .U, .D, .D, .U, .D] ∧
      appExample1TwoWall.decreasingCols = ∅ ∧
      appExample1TwoWall.decreasingCount = 0 ∧
      twoWallToCode (by decide) appExample1TwoWall = appExample1Code ∧
      insertCol appExample1Code = 2 ∧
      mainBijection (by decide) appExample1TwoWall = appExample1Trident ∧
      appExample1Trident.subclass = 0 ∧
      (mainBijection (by decide)).symm appExample1Trident = appExample1TwoWall := by
  have hw : appExample1TwoWall.twoWallWordList = [.U, .U, .D, .D, .U, .D] :=
    twoWallWordList_eq_of_decide appExample1TwoWall _ (by decide) (by decide)
  have hdcols : appExample1TwoWall.decreasingCols = ∅ := by
    ext r; rw [appExample1TwoWall.mem_decreasingCols, appExample1TwoWall.isDecreasingCol_def]
    fin_cases r <;> decide
  have hd : appExample1TwoWall.decreasingCount = 0 := by
    rw [appExample1TwoWall.decreasingCount_def, hdcols]; rfl
  obtain ⟨hdyck, hq, hs⟩ := twoWallToCode_of_decreasingCount_eq_zero (by decide) hd
    (q₀ := 0) (s₀ := 1) (by decide) (by decide)
  have hcode : twoWallToCode (by decide) appExample1TwoWall = appExample1Code :=
    ChungFellerCode.ext (DyckWord.ext (hdyck.trans hw)) hq hs
  have hc : insertCol appExample1Code = 2 := insertCol_eq_of (by decide)
  have hbij : mainBijection (by decide) appExample1TwoWall = appExample1Trident := by
    rw [mainBijection_apply, hcode]
    exact codeToTrident_eq_of appExample1Code appExample1Trident hc
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsub : appExample1Trident.subclass = 0 := by
    rw [appExample1Trident.subclass_eq_zero_iff,
      (appExample1Trident.succMiddleCol_eq_iff (s := 1)).mpr (by decide)]
    decide
  exact ⟨hw, hdcols, hd, hcode, hc, hbij, hsub, (Equiv.symm_apply_eq _).mpr hbij.symm⟩

/-- Appendix Example A.2 two-wall tableau (subclass `1`): top `2, 3, 6`, bottom `1, 4, 5`, walls
`{1, 2}` (1-indexed `{2, 3}`), with unique decreasing column `1`. -/
def appExample2TwoWall : TwoWallTableau 3 :=
  ⟨![1, 2, 5], ![0, 3, 4], {1, 2}, by decide, by decide, by decide, by decide, by decide⟩

/-- Chung–Feller code `(XXYYXY, 1, 3)` (1-indexed `(2, 4)`) of Example A.2. -/
def appExample2Code : ChungFellerCode 3 :=
  ⟨appExample1Dyck, 1, 3, by decide, by decide⟩

/-- Resulting trident tableau of Example A.2 (`subclass = 1`). -/
def appExample2Trident : TridentTableau 4 :=
  ⟨{ top := ![2, 4, 6, 8]
     middle := ![0, 1, 5, 7]
     bottomCol := 3
     bottom := 3
     top_strictMono := by decide
     middle_strictMono := by decide
     middle_lt_top := by decide
     bottom_lt_middle := by decide
     disjoint_top_middle := by decide
     bottom_ne_top := by decide
     bottom_ne_middle := by decide }, by decide⟩

/-- Verification of Appendix Example A.2 (one decreasing wall column, subclass `1`). -/
theorem appExample2_spec :
    appExample2TwoWall.twoWallWordList = [.U, .D, .D, .U, .U, .D] ∧
      appExample2TwoWall.decreasingCols = {1} ∧
      appExample2TwoWall.decreasingCount = 1 ∧
      twoWallToCode (by decide) appExample2TwoWall = appExample2Code ∧
      insertCol appExample2Code = 3 ∧
      mainBijection (by decide) appExample2TwoWall = appExample2Trident ∧
      appExample2Trident.subclass = 1 ∧
      (mainBijection (by decide)).symm appExample2Trident = appExample2TwoWall := by
  have hw : appExample2TwoWall.twoWallWordList = [.U, .D, .D, .U, .U, .D] :=
    twoWallWordList_eq_of_decide appExample2TwoWall _ (by decide) (by decide)
  have hdcols : appExample2TwoWall.decreasingCols = {1} := by
    ext r; rw [appExample2TwoWall.mem_decreasingCols, appExample2TwoWall.isDecreasingCol_def]
    fin_cases r <;> decide
  have hd : appExample2TwoWall.decreasingCount = 1 := by
    rw [appExample2TwoWall.decreasingCount_def, hdcols]; rfl
  obtain ⟨hdyck, hq, hs⟩ := twoWallToCode_of_decreasingCount_eq_one (by decide)
    (v := 1) (r := 2) (by decide) hdcols (by decide)
  have hinv : (twoWallToCode (by decide) appExample2TwoWall).dyck.toList =
      [.U, .U, .D, .D, .U, .D] := by
    rw [hdyck, hw]
    have hdecomp : ([.U, .D, .D, .U, .U, .D] : List DyckStep) =
        [.U, .D] ++ [.D] ++ [] ++ [.U] ++ [.U, .D] := rfl
    rw [hdecomp, chenDownList_of_decomp
      ((isDyckList_iff_negDownCount_eq_zero _).mpr ⟨rfl, by decide⟩)
      ((isNegDyckList_iff_posUpCount_eq_zero _).mpr ⟨rfl, rfl⟩)]
    rfl
  have hcode : twoWallToCode (by decide) appExample2TwoWall = appExample2Code :=
    ChungFellerCode.ext (DyckWord.ext hinv) (Fin.ext (hq.trans (by decide))) hs
  have hc : insertCol appExample2Code = 3 := insertCol_eq_of (by decide)
  have hbij : mainBijection (by decide) appExample2TwoWall = appExample2Trident := by
    rw [mainBijection_apply, hcode]
    exact codeToTrident_eq_of appExample2Code appExample2Trident hc
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsub : appExample2Trident.subclass = 1 := by
    rw [appExample2Trident.subclass_eq_one_iff,
      (appExample2Trident.succMiddleCol_eq_iff (s := 3)).mpr (by decide),
      (appExample2Trident.succBottomCol_eq_iff (q := 1)).mpr (by decide)]
    decide
  exact ⟨hw, hdcols, hd, hcode, hc, hbij, hsub, (Equiv.symm_apply_eq _).mpr hbij.symm⟩

/-- Appendix Example A.3 two-wall tableau (subclass `2`): top `1, 4, 5`, bottom `2, 3, 6`, walls
`{0, 2}` (1-indexed `{1, 3}`), both decreasing. -/
def appExample3TwoWall : TwoWallTableau 3 :=
  ⟨![0, 3, 4], ![1, 2, 5], {0, 2}, by decide, by decide, by decide, by decide, by decide⟩

/-- Dyck word `XXYXYY` of Example A.3 (`semilength = 3`). -/
def appExample3Dyck : DyckWord :=
  ⟨[.U, .U, .D, .U, .D, .D], by decide, count_D_le_count_U_of_fin (by decide)⟩

/-- Chung–Feller code `(XXYXYY, 2, 3)` (1-indexed `(3, 4)`) of Example A.3. -/
def appExample3Code : ChungFellerCode 3 :=
  ⟨appExample3Dyck, 2, 3, by decide, by decide⟩

/-- Resulting trident tableau of Example A.3 (`subclass = 2`). -/
def appExample3Trident : TridentTableau 4 :=
  ⟨{ top := ![2, 4, 6, 8]
     middle := ![0, 1, 3, 7]
     bottomCol := 3
     bottom := 5
     top_strictMono := by decide
     middle_strictMono := by decide
     middle_lt_top := by decide
     bottom_lt_middle := by decide
     disjoint_top_middle := by decide
     bottom_ne_top := by decide
     bottom_ne_middle := by decide }, by decide⟩

/-- Verification of Appendix Example A.3 (two decreasing wall columns, subclass `2`). -/
theorem appExample3_spec :
    appExample3TwoWall.twoWallWordList = [.D, .U, .U, .D, .D, .U] ∧
      appExample3TwoWall.decreasingCols = {0, 2} ∧
      appExample3TwoWall.decreasingCount = 2 ∧
      twoWallToCode (by decide) appExample3TwoWall = appExample3Code ∧
      insertCol appExample3Code = 3 ∧
      mainBijection (by decide) appExample3TwoWall = appExample3Trident ∧
      appExample3Trident.subclass = 2 ∧
      (mainBijection (by decide)).symm appExample3Trident = appExample3TwoWall := by
  have hw : appExample3TwoWall.twoWallWordList = [.D, .U, .U, .D, .D, .U] :=
    twoWallWordList_eq_of_decide appExample3TwoWall _ (by decide) (by decide)
  have hdcols : appExample3TwoWall.decreasingCols = {0, 2} := by
    ext r; rw [appExample3TwoWall.mem_decreasingCols, appExample3TwoWall.isDecreasingCol_def]
    fin_cases r <;> decide
  have hd : appExample3TwoWall.decreasingCount = 2 := by
    rw [appExample3TwoWall.decreasingCount_def, hdcols]; rfl
  obtain ⟨hdyck, hq, hs⟩ := twoWallToCode_of_decreasingCount_eq_two (by decide) hd
  have hinv₁ : chenDownList appExample3TwoWall.twoWallWordList = [.U, .D, .U, .D, .D, .U] := by
    rw [hw]
    have hdecomp : ([.D, .U, .U, .D, .D, .U] : List DyckStep) =
        [] ++ [.D] ++ [] ++ [.U] ++ [.U, .D, .D, .U] := rfl
    rw [hdecomp, chenDownList_of_decomp
      ((isDyckList_iff_negDownCount_eq_zero _).mpr ⟨rfl, rfl⟩)
      ((isNegDyckList_iff_posUpCount_eq_zero _).mpr ⟨rfl, rfl⟩)]
    rfl
  have hinv₂ : (twoWallToCode (by decide) appExample3TwoWall).dyck.toList =
      [.U, .U, .D, .U, .D, .D] := by
    rw [hdyck, hinv₁]
    have hdecomp : ([.U, .D, .U, .D, .D, .U] : List DyckStep) =
        [.U, .D, .U, .D] ++ [.D] ++ [] ++ [.U] ++ [] := rfl
    rw [hdecomp, chenDownList_of_decomp
      ((isDyckList_iff_negDownCount_eq_zero _).mpr ⟨rfl, by decide⟩)
      ((isNegDyckList_iff_posUpCount_eq_zero _).mpr ⟨rfl, rfl⟩)]
    rfl
  have hcode : twoWallToCode (by decide) appExample3TwoWall = appExample3Code :=
    ChungFellerCode.ext (DyckWord.ext hinv₂) (Fin.ext hq) hs
  have hc : insertCol appExample3Code = 3 := insertCol_eq_of (by decide)
  have hbij : mainBijection (by decide) appExample3TwoWall = appExample3Trident := by
    rw [mainBijection_apply, hcode]
    exact codeToTrident_eq_of appExample3Code appExample3Trident hc
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsub : appExample3Trident.subclass = 2 := by
    rw [appExample3Trident.subclass_eq_two_iff,
      (appExample3Trident.succMiddleCol_eq_iff (s := 3)).mpr (by decide),
      (appExample3Trident.succBottomCol_eq_iff (q := 2)).mpr (by decide)]
    decide
  exact ⟨hw, hdcols, hd, hcode, hc, hbij, hsub, (Equiv.symm_apply_eq _).mpr hbij.symm⟩

end Papers.arxiv_2609_28892
