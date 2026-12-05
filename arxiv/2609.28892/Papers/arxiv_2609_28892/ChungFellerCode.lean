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

public import PaperLib.Combinatorics.LatticePath.BalancedPath
public import PaperLib.Combinatorics.LatticePath.ChungFeller
public import Papers.arxiv_2609_28892.Tableaux

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# Two-Wall Tableau Enumeration and the Chung–Feller Encoding

This module bridges two-wall tableaux (`TwoWallTableau`) with balanced `DyckStep` lists
(`Combinatorics.BalancedStepList`), proves the exact subclass and total enumerations via
`Combinatorics.card_mountainStepSlice` from the Chung–Feller theorem, and constructs the
Chung–Feller encoding bijection between two-wall tableaux and Dyck-word triples (`ChungFellerCode`)
from Hexuan Liu, *Trident Tableaux for Tree-Child Networks with One Reticulation Node: A Bijection
with Two-Wall Tableaux* (`arXiv:2609.28892v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2609_28892.flawCols`, `Papers.arxiv_2609_28892.TwoWallTableau.toBalancedWord`,
  `Papers.arxiv_2609_28892.TwoWallTableau.ofBalancedWord`, and
  `Papers.arxiv_2609_28892.twoWallBalancedWordEquiv`: mutual inverse bridge between
  `TwoWallTableau n` and balanced step lists paired with two wall columns containing all flaw
  columns.
- `Papers.arxiv_2609_28892.bSubCount_zero`, `Papers.arxiv_2609_28892.bSubCount_one`,
  `Papers.arxiv_2609_28892.bSubCount_two`, and `Papers.arxiv_2609_28892.bCount_eq`: exact
  enumerations $b_n^{(0)} = \binom{n}{2} C_n$, $b_n^{(1)} = (n - 1) C_n$, $b_n^{(2)} = C_n$, and
  $b_n = \binom{n + 1}{2} C_n$ for $n \ge 2$.
- `Papers.arxiv_2609_28892.ChungFellerCode`, `Papers.arxiv_2609_28892.twoWallToCode`,
  `Papers.arxiv_2609_28892.codeToTwoWall`, `Papers.arxiv_2609_28892.twoWallToCodeEquiv`, and
  `Papers.arxiv_2609_28892.twoWallSubToCodeEquiv`: Dyck-word triples $\mathcal{E}_n$ with
  three-part partition `ChungFellerCode.subclass` and explicit subclass-preserving bijection
  $\mathcal{B}_n \simeq \mathcal{E}_n$ for $n \ge 2$.
- `Papers.arxiv_2609_28892.fig4TwoWall` and `Papers.arxiv_2609_28892.fig4TwoWall_spec`:
  concrete `n = 3` witness verifying the balanced word, decreasing column, and Chung–Feller code.

## Source correspondence

- `arxiv.tex` §4: `flawCols`, `card_flawCols`,
  `TwoWallTableau.toBalancedWord`, `TwoWallTableau.nthPos_U_toBalancedWord`,
  `TwoWallTableau.nthPos_D_toBalancedWord`, `TwoWallTableau.isDecreasingCol_iff_nthPos_lt`,
  `TwoWallTableau.decreasingCount_eq_negDownCount`, `TwoWallTableau.ofBalancedWord`,
  `twoWallBalancedWordEquiv`, `bSubCount_eq_choose_mul_catalan`, `bSubCount_zero`, `bSubCount_one`,
  `bSubCount_two`, `bCount_eq`, `fig4TwoWall`.
- `arxiv.tex` §5.1 (`\label{sec:bijection}`, The Chung–Feller encoding): `ChungFellerCode`,
  `ChungFellerCode.subclass`, `ChungFellerCode.subclass_eq_zero_iff`,
  `ChungFellerCode.subclass_eq_one_iff`, `ChungFellerCode.subclass_eq_two_iff`, `twoWallToCode`,
  `twoWallToCode_of_decreasingCount_eq_zero`, `twoWallToCode_of_decreasingCount_eq_one`,
  `twoWallToCode_of_decreasingCount_eq_two`, `codeToTwoWall`, `twoWallToCodeEquiv`,
  `subclass_twoWallToCode`, `twoWallSubToCodeEquiv`, `fig4TwoWall_spec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_28892

open Finset Combinatorics

/-! ### Flaw columns and balanced-word bridge for `TwoWallTableau` -/

private theorem balancedStepList_length {n : ℕ} (w : BalancedStepList n) : w.1.length = 2 * n := by
  have := count_U_add_count_D w.1; rw [w.2.1, w.2.2] at this; omega

private theorem dyckHeight_balancedStepList {n : ℕ} (w : BalancedStepList n) :
    dyckHeight w.1 = 0 := by
  rw [dyckHeight_def, w.2.1, w.2.2, sub_self]

private theorem balancedStepList_count_eq {n : ℕ} (w : BalancedStepList n) (s : DyckStep) :
    w.1.count s = n := by cases s; exacts [w.2.1, w.2.2]

private theorem balancedStepList_nthPos_lt {n : ℕ} (w : BalancedStepList n) (s : DyckStep)
    (r : Fin n) : nthPos s w.1 r.val < 2 * n := by
  rw [← balancedStepList_length w]
  exact nthPos_lt_length (by rw [balancedStepList_count_eq]; exact r.isLt)

private theorem balancedStepList_nthPos_strictMono {n : ℕ} (w : BalancedStepList n)
    (s : DyckStep) : StrictMono (fun r : Fin n ↦ nthPos s w.1 r.val) := fun r₁ r₂ hlt ↦ by
  have hr₁ : r₁.val < w.1.count s := by rw [balancedStepList_count_eq]; exact r₁.isLt
  have hr₂ : r₂.val < w.1.count s := by rw [balancedStepList_count_eq]; exact r₂.isLt
  dsimp only
  refine (count_take_le_iff_le_nthPos hr₂ _).mp ?_
  rw [List.take_add_one, nthPos_getElem? hr₁, Option.toList_some, List.count_append,
    count_take_nthPos hr₁]
  simp only [List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte]; exact hlt

private theorem balancedStepList_nthPos_D_ne_U {n : ℕ} (w : BalancedStepList n)
    (i j : Fin n) : nthPos .D w.1 i.val ≠ nthPos .U w.1 j.val := fun heq ↦ by
  have hD := nthPos_getElem? (s := .D) (by rw [w.2.2]; exact i.isLt)
  have hU := nthPos_getElem? (s := .U) (by rw [w.2.1]; exact j.isLt)
  rw [heq, hU] at hD; cases hD

private theorem exists_nthPos_of_getElem? {n : ℕ} (w : BalancedStepList n) {s : DyckStep} {k : ℕ}
    (hk : k < w.1.length) (hget : w.1[k]? = some s) :
    ∃ r : Fin n, nthPos s w.1 r.val = k := by
  have hle := (List.take_sublist (k + 1) w.1).count_le s
  rw [List.take_add_one, hget, Option.toList_some, List.count_append,
    balancedStepList_count_eq w s] at hle
  simp only [List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at hle
  refine ⟨⟨(w.1.take k).count s, by omega⟩, ?_⟩
  exact (nthPos_eq_iff (by rw [balancedStepList_count_eq]; omega) k).mpr ⟨hk, hget, rfl⟩

private theorem dyckHeight_cons (s : DyckStep) (t : List DyckStep) :
    dyckHeight (s :: t) = dyckHeight [s] + dyckHeight t := by
  rw [← List.singleton_append, dyckHeight_append]

private theorem negDownCount_eq_card_filter (h₀ : ℤ) (l : List DyckStep) :
    negDownCount h₀ l =
      #{i : Fin l.length | l[i] = .D ∧ h₀ + dyckHeight (l.take i.val) ≤ 0} := by
  induction l generalizing h₀ with
  | nil => simp
  | cons s t ih =>
    rw [Finset.card_filter]; change _ = ∑ i : Fin (t.length + 1),
      if (s :: t)[i] = .D ∧ h₀ + dyckHeight ((s :: t).take i.val) ≤ 0 then 1 else 0
    rw [Fin.sum_univ_succ, show (∑ i : Fin t.length, _) = negDownCount (h₀ + dyckHeight [s]) t by
      rw [ih, Finset.card_filter]; refine Finset.sum_congr rfl fun i _ ↦ if_congr ?_ rfl rfl
      simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ, List.take_succ_cons]
      rw [dyckHeight_cons, add_assoc]]
    cases s <;> simp [dyckHeight_nil, show dyckHeight [.U] = 1 from rfl,
      show dyckHeight [.D] = -1 from rfl, sub_eq_add_neg]

/-- Set of column indices `r : Fin n` where the `r`-th `.D` precedes the `r`-th `.U` in `w`. -/
def flawCols {n : ℕ} (w : BalancedStepList n) : Finset (Fin n) :=
  Finset.univ.filter fun r : Fin n ↦ nthPos .D w.1 r.val < nthPos .U w.1 r.val

theorem flawCols_def {n : ℕ} (w : BalancedStepList n) :
    flawCols w = Finset.univ.filter fun r : Fin n ↦ nthPos .D w.1 r.val < nthPos .U w.1 r.val := by
  rfl

@[simp] theorem mem_flawCols {n : ℕ} (w : BalancedStepList n) (r : Fin n) :
    r ∈ flawCols w ↔ nthPos .D w.1 r.val < nthPos .U w.1 r.val := by simp [flawCols_def]

@[simp] theorem card_flawCols {n : ℕ} (w : BalancedStepList n) :
    (flawCols w).card = negDownCount 0 w.1 := by
  rw [flawCols_def, negDownCount_eq_card_filter]
  refine Finset.card_bij (fun r _ ↦ ⟨nthPos .D w.1 r.val,
    nthPos_lt_length (by rw [w.2.2]; exact r.isLt)⟩) ?_ ?_ ?_
  · intro r hr
    have hlt : nthPos .D w.1 r.val < nthPos .U w.1 r.val := by
      simpa only [mem_filter, mem_univ, true_and] using hr
    have hrD : r.val < w.1.count .D := by rw [w.2.2]; exact r.isLt
    have hrU : r.val < w.1.count .U := by rw [w.2.1]; exact r.isLt
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · have hg := nthPos_getElem? hrD
      rw [List.getElem?_eq_getElem (nthPos_lt_length hrD), Option.some.injEq] at hg; exact hg
    · rw [zero_add, dyckHeight_def, count_take_nthPos hrD]
      have := (count_take_le_iff_le_nthPos hrU (nthPos .D w.1 r.val)).mpr hlt.le
      dsimp only at *; omega
  · intro r₁ _ r₂ _ heq
    have hv := congrArg Fin.val heq
    have hcnt := congrArg (fun k ↦ (w.1.take k).count .D) hv
    dsimp only at hcnt
    rw [count_take_nthPos (by rw [w.2.2]; exact r₁.isLt),
      count_take_nthPos (by rw [w.2.2]; exact r₂.isLt)] at hcnt
    exact Fin.ext hcnt
  · intro i hi
    obtain ⟨_, hiD, hdy⟩ := mem_filter.mp hi
    have hget : w.1[i.val]? = some .D := by
      rw [List.getElem?_eq_getElem i.isLt]; exact congrArg some hiD
    have hle := (List.take_sublist (i.val + 1) w.1).count_le .D
    rw [List.take_add_one, hget, Option.toList_some, List.count_append, w.2.2] at hle
    simp only [List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at hle
    let r : Fin n := ⟨(w.1.take i.val).count .D, by omega⟩
    have hrD : r.val < w.1.count .D := by rw [w.2.2]; exact r.isLt
    have hrU : r.val < w.1.count .U := by rw [w.2.1]; exact r.isLt
    have hpos : nthPos .D w.1 r.val = i.val := (nthPos_eq_iff hrD i.val).mpr ⟨i.isLt, hget, rfl⟩
    rw [zero_add, dyckHeight_def] at hdy
    have hleU : i.val ≤ nthPos .U w.1 r.val := by
      refine (count_take_le_iff_le_nthPos hrU i.val).mp ?_
      dsimp only [r]; omega
    have hlt : nthPos .D w.1 r.val < nthPos .U w.1 r.val :=
      lt_of_le_of_ne (hpos ▸ hleU) (balancedStepList_nthPos_D_ne_U w r r)
    exact ⟨r, mem_filter.mpr ⟨mem_univ _, hlt⟩, Fin.ext hpos⟩

theorem flawCols_eq_empty_iff {n : ℕ} (w : BalancedStepList n) :
    flawCols w = ∅ ↔ negDownCount 0 w.1 = 0 := by rw [← Finset.card_eq_zero, card_flawCols]

namespace TwoWallTableau

/-- Balanced step list of semilength `n` associated to a two-wall tableau `B`. -/
def toBalancedWord {n : ℕ} (B : TwoWallTableau n) : BalancedStepList n :=
  ⟨B.twoWallWordList, B.count_U_twoWallWordList, B.count_D_twoWallWordList⟩

theorem toBalancedWord_def {n : ℕ} (B : TwoWallTableau n) :
    B.toBalancedWord =
      ⟨B.twoWallWordList, B.count_U_twoWallWordList, B.count_D_twoWallWordList⟩ := by rfl
@[simp] theorem toBalancedWord_val {n : ℕ} (B : TwoWallTableau n) :
    B.toBalancedWord.1 = B.twoWallWordList := by rfl

/-- The `r`-th `.U` step of `B.twoWallWordList` occurs at index `(B.bottom r).val`. -/
@[simp] theorem nthPos_U_twoWallWordList {n : ℕ} (B : TwoWallTableau n) (r : Fin n) :
    nthPos .U B.twoWallWordList r.val = (B.bottom r).val := by
  refine (nthPos_eq_iff (by rw [B.count_U_twoWallWordList]; exact r.isLt) _).mpr ?_
  exact ⟨by rw [B.twoWallWordList_length]; exact (B.bottom r).isLt,
    (B.twoWallWordList_U_pos_iff r (B.bottom r)).mpr rfl⟩

/-- The `r`-th `.D` step of `B.twoWallWordList` occurs at index `(B.top r).val`. -/
@[simp] theorem nthPos_D_twoWallWordList {n : ℕ} (B : TwoWallTableau n) (r : Fin n) :
    nthPos .D B.twoWallWordList r.val = (B.top r).val := by
  refine (nthPos_eq_iff (by rw [B.count_D_twoWallWordList]; exact r.isLt) _).mpr ?_
  exact ⟨by rw [B.twoWallWordList_length]; exact (B.top r).isLt,
    (B.twoWallWordList_D_pos_iff r (B.top r)).mpr rfl⟩

/-- The `r`-th `.U` step of `B.toBalancedWord` occurs at index `(B.bottom r).val`. -/
theorem nthPos_U_toBalancedWord {n : ℕ} (B : TwoWallTableau n) (r : Fin n) :
    nthPos .U B.toBalancedWord.1 r.val = (B.bottom r).val :=
  B.nthPos_U_twoWallWordList r

/-- The `r`-th `.D` step of `B.toBalancedWord` occurs at index `(B.top r).val`. -/
theorem nthPos_D_toBalancedWord {n : ℕ} (B : TwoWallTableau n) (r : Fin n) :
    nthPos .D B.toBalancedWord.1 r.val = (B.top r).val :=
  B.nthPos_D_twoWallWordList r

/-- Column `r` is decreasing in `B` iff the `r`-th `.D` precedes the `r`-th `.U` in
`B.toBalancedWord`. -/
theorem isDecreasingCol_iff_nthPos_lt {n : ℕ} (B : TwoWallTableau n) (r : Fin n) :
    B.isDecreasingCol r ↔ nthPos .D B.toBalancedWord.1 r.val < nthPos .U B.toBalancedWord.1 r.val :=
  by rw [B.isDecreasingCol_def, B.nthPos_D_toBalancedWord, B.nthPos_U_toBalancedWord]; rfl

@[simp] theorem flawCols_toBalancedWord {n : ℕ} (B : TwoWallTableau n) :
    flawCols B.toBalancedWord = B.decreasingCols := by
  ext r; rw [mem_flawCols, B.mem_decreasingCols, B.isDecreasingCol_iff_nthPos_lt]

theorem negDownCount_toBalancedWord {n : ℕ} (B : TwoWallTableau n) :
    negDownCount 0 B.toBalancedWord.1 = B.decreasingCount := by
  rw [← card_flawCols, B.flawCols_toBalancedWord, B.decreasingCount_def]

/-- The number of decreasing columns of `B` equals `negDownCount 0 B.twoWallWordList`. -/
theorem decreasingCount_eq_negDownCount {n : ℕ} (B : TwoWallTableau n) :
    B.decreasingCount = negDownCount 0 B.twoWallWordList := B.negDownCount_toBalancedWord.symm

/-- Reconstructs a two-wall tableau from a balanced step list `w` and a two-element wall set
`walls` containing every flaw column of `w`. -/
def ofBalancedWord {n : ℕ} (w : BalancedStepList n) (walls : Finset (Fin n))
    (hwalls : walls.card = 2)
    (hflaw : ∀ r : Fin n, nthPos .D w.1 r.val < nthPos .U w.1 r.val → r ∈ walls) :
    TwoWallTableau n where
  top r := ⟨nthPos .D w.1 r.val, balancedStepList_nthPos_lt w .D r⟩
  bottom r := ⟨nthPos .U w.1 r.val, balancedStepList_nthPos_lt w .U r⟩
  walls := walls
  top_strictMono := fun _ _ h ↦ balancedStepList_nthPos_strictMono w .D h
  bottom_strictMono := fun _ _ h ↦ balancedStepList_nthPos_strictMono w .U h
  disjoint_top_bottom i j h := balancedStepList_nthPos_D_ne_U w i j (congrArg Fin.val h)
  walls_card := hwalls
  nonwall_lt r hr := Fin.lt_def.mpr (lt_of_le_of_ne
    (Nat.le_of_not_lt fun hlt ↦ hr (hflaw r hlt)) (balancedStepList_nthPos_D_ne_U w r r).symm)

@[simp] theorem ofBalancedWord_top_val {n : ℕ} (w : BalancedStepList n) (walls : Finset (Fin n))
    (hwalls : walls.card = 2) (hflaw) (r : Fin n) :
    ((ofBalancedWord w walls hwalls hflaw).top r).val = nthPos .D w.1 r.val := by rfl
@[simp] theorem ofBalancedWord_bottom_val {n : ℕ} (w : BalancedStepList n) (walls : Finset (Fin n))
    (hwalls : walls.card = 2) (hflaw) (r : Fin n) :
    ((ofBalancedWord w walls hwalls hflaw).bottom r).val = nthPos .U w.1 r.val := by rfl
@[simp] theorem ofBalancedWord_walls {n : ℕ} (w : BalancedStepList n) (walls : Finset (Fin n))
    (hwalls : walls.card = 2) (hflaw) :
    (ofBalancedWord w walls hwalls hflaw).walls = walls := by rfl

/-- Reconstructing from `B.toBalancedWord` and `B.walls` recovers `B`. -/
@[simp] theorem ofBalancedWord_toBalancedWord {n : ℕ} (B : TwoWallTableau n) :
    ofBalancedWord B.toBalancedWord B.walls B.walls_card
      (fun r hr ↦ B.decreasing_mem_walls ((B.isDecreasingCol_iff_nthPos_lt r).mpr hr)) = B := by
  ext r <;> simp

/-- Taking `toBalancedWord` after `ofBalancedWord` recovers `w`. -/
@[simp] theorem toBalancedWord_ofBalancedWord {n : ℕ} (w : BalancedStepList n)
    (walls : Finset (Fin n)) (hwalls : walls.card = 2) (hflaw) :
    (ofBalancedWord w walls hwalls hflaw).toBalancedWord = w := by
  set B := ofBalancedWord w walls hwalls hflaw
  ext1; rw [B.toBalancedWord_val]
  refine List.ext_getElem (by rw [B.twoWallWordList_length, balancedStepList_length w])
    fun k _ hk₂ ↦ ?_
  have hk : k < 2 * n := by rwa [balancedStepList_length w] at hk₂
  obtain ⟨r, hr⟩ := exists_nthPos_of_getElem? w hk₂ (List.getElem?_eq_getElem hk₂)
  rw [B.twoWallWordList_getElem k hk]
  cases hs : w.1[k] <;> simp only [hs] at hr
  · rw [show (⟨k, hk⟩ : Fin (2 * n)) = B.bottom r from Fin.ext (by simp [B, hr]), B.stepAt_bottom]
  · rw [show (⟨k, hk⟩ : Fin (2 * n)) = B.top r from Fin.ext (by simp [B, hr]), B.stepAt_top]

@[simp] theorem decreasingCols_ofBalancedWord {n : ℕ} (w : BalancedStepList n)
    (walls : Finset (Fin n)) (hwalls : walls.card = 2) (hflaw) :
    (ofBalancedWord w walls hwalls hflaw).decreasingCols = flawCols w := by
  rw [← flawCols_toBalancedWord, toBalancedWord_ofBalancedWord]
theorem decreasingCols_ofBalancedWord_eq_filter {n : ℕ} (w : BalancedStepList n)
    (walls : Finset (Fin n)) (hwalls : walls.card = 2) (hflaw) :
    (ofBalancedWord w walls hwalls hflaw).decreasingCols =
      ({r : Fin n | nthPos .D w.1 r.val < nthPos .U w.1 r.val} : Finset (Fin n)) := by
  rw [decreasingCols_ofBalancedWord, flawCols_def]
@[simp] theorem decreasingCount_ofBalancedWord {n : ℕ} (w : BalancedStepList n)
    (walls : Finset (Fin n)) (hwalls : walls.card = 2) (hflaw) :
    (ofBalancedWord w walls hwalls hflaw).decreasingCount = negDownCount 0 w.1 := by
  rw [← negDownCount_toBalancedWord, toBalancedWord_ofBalancedWord]

end TwoWallTableau

/-! ### Exact enumeration of `TwoWallSub` and `TwoWallTableau` -/

private theorem sigma_subtype_ext {α β : Type*} {P : α → β → Prop}
    {a₁ a₂ : α} {b₁ b₂ : β} {h₁ : P a₁ b₁} {h₂ : P a₂ b₂} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    (⟨a₁, ⟨b₁, h₁⟩⟩ : Σ a, {b : β // P a b}) = ⟨a₂, ⟨b₂, h₂⟩⟩ := by cases ha; cases hb; rfl

/-- Equivalence between two-wall tableaux and pairs consisting of a balanced step list `w`
together with a two-element wall subset containing `flawCols w`. -/
def twoWallBalancedWordEquiv (n : ℕ) :
    TwoWallTableau n ≃
      Σ w : BalancedStepList n,
        {walls : Finset (Fin n) // walls.card = 2 ∧ flawCols w ⊆ walls} where
  toFun B := ⟨B.toBalancedWord, ⟨B.walls, B.walls_card,
    B.flawCols_toBalancedWord.symm ▸ B.decreasingCols_subset_walls⟩⟩
  invFun x := TwoWallTableau.ofBalancedWord x.1 x.2.1 x.2.2.1 fun r hr ↦
    x.2.2.2 ((mem_flawCols x.1 r).mpr hr)
  left_inv B := B.ofBalancedWord_toBalancedWord
  right_inv := fun ⟨w, walls, hcard, _⟩ ↦
    sigma_subtype_ext (P := fun u s ↦ s.card = 2 ∧ flawCols u ⊆ s)
      (TwoWallTableau.toBalancedWord_ofBalancedWord w walls hcard _) rfl

private theorem card_walls_fiber {n : ℕ} (S : Finset (Fin n)) (hS : S.card ≤ 2) :
    Fintype.card {walls : Finset (Fin n) // walls.card = 2 ∧ S ⊆ walls} =
      (n - S.card).choose (2 - S.card) := by
  have hc : ((Finset.univ \ S).powersetCard (2 - S.card)).card = (n - S.card).choose (2 - S.card) :=
    by rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, Fintype.card_fin]
  rw [Fintype.card_subtype, ← hc]
  refine Finset.card_bij (fun W _ ↦ W \ S) ?_ ?_ ?_
  · intro W hW; obtain ⟨hwc, hsub⟩ := (Finset.mem_filter.mp hW).2
    exact Finset.mem_powersetCard.mpr ⟨fun r hr ↦ Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ r, (Finset.mem_sdiff.mp hr).2⟩, by
        rw [Finset.card_sdiff_of_subset hsub, hwc]⟩
  · intro W₁ h₁ W₂ h₂ heq
    rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp h₁).2.2, heq,
      Finset.union_sdiff_of_subset (Finset.mem_filter.mp h₂).2.2]
  · intro T hT; obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
    have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun _ hS' hT' ↦
      (Finset.mem_sdiff.mp (hTsub hT')).2 hS'
    refine ⟨S ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega, Finset.subset_union_left⟩, ?_⟩
    ext r; simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨h, hn⟩ ↦ h.resolve_left hn,
      fun hr ↦ ⟨Or.inr hr, (Finset.mem_sdiff.mp (hTsub hr)).2⟩⟩

private def twoWallSubSigmaEquiv (e : Fin 3) (n : ℕ) :
    TwoWallSub e n ≃
      Σ w : MountainStepSlice n e.val,
        {walls : Finset (Fin n) // walls.card = 2 ∧ flawCols w.1 ⊆ walls} where
  toFun B := ⟨⟨B.1.toBalancedWord, B.1.negDownCount_toBalancedWord.trans B.2⟩,
    ⟨B.1.walls, B.1.walls_card, B.1.flawCols_toBalancedWord.symm ▸ B.1.decreasingCols_subset_walls⟩⟩
  invFun x := ⟨TwoWallTableau.ofBalancedWord x.1.1 x.2.1 x.2.2.1
    (fun r hr ↦ x.2.2.2 ((mem_flawCols x.1.1 r).mpr hr)),
    (TwoWallTableau.decreasingCount_ofBalancedWord _ _ _ _).trans x.1.2⟩
  left_inv B := Subtype.ext B.1.ofBalancedWord_toBalancedWord
  right_inv := fun ⟨⟨w, _⟩, walls, hcard, hsub⟩ ↦
    sigma_subtype_ext (P := fun u s ↦ s.card = 2 ∧ flawCols u.1 ⊆ s)
      (Subtype.ext (TwoWallTableau.toBalancedWord_ofBalancedWord w walls hcard
        fun r hr ↦ hsub ((mem_flawCols w r).mpr hr))) rfl

/-- Unified cardinality formula for `bSubCount e n` when `2 ≤ n`. -/
theorem bSubCount_eq_choose_mul_catalan {n : ℕ} (hn : 2 ≤ n) (e : Fin 3) :
    bSubCount e n = (n - e.val).choose (2 - e.val) * catalan n := by
  have he2 : e.val ≤ 2 := Nat.le_of_lt_succ e.isLt
  rw [bSubCount_def, Fintype.card_congr (twoWallSubSigmaEquiv e n), Fintype.card_sigma]
  have hfib : ∀ w : MountainStepSlice n e.val,
      Fintype.card {walls : Finset (Fin n) // walls.card = 2 ∧ flawCols w.1 ⊆ walls} =
        (n - e.val).choose (2 - e.val) := fun w ↦ by
    rw [card_walls_fiber (flawCols w.1) (by rw [card_flawCols, w.2]; omega), card_flawCols, w.2]
  simp only [hfib, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
  rw [Combinatorics.card_mountainStepSlice n e.val (he2.trans hn), mul_comm]

/-- Number of two-wall tableaux with `n` columns and `0` decreasing wall columns (`2 ≤ n`). -/
theorem bSubCount_zero {n : ℕ} (hn : 2 ≤ n) : bSubCount 0 n = n.choose 2 * catalan n := by
  simpa using bSubCount_eq_choose_mul_catalan hn 0

/-- Number of two-wall tableaux with `n` columns and `1` decreasing wall column (`2 ≤ n`). -/
theorem bSubCount_one {n : ℕ} (hn : 2 ≤ n) : bSubCount 1 n = (n - 1) * catalan n := by
  simpa using bSubCount_eq_choose_mul_catalan hn 1

/-- Number of two-wall tableaux with `n` columns and `2` decreasing wall columns (`2 ≤ n`). -/
theorem bSubCount_two {n : ℕ} (hn : 2 ≤ n) : bSubCount 2 n = catalan n := by
  simpa using bSubCount_eq_choose_mul_catalan hn 2

/-- Total number of two-wall tableaux with `n` columns (`2 ≤ n`):
`bCount n = (n + 1).choose 2 * catalan n`. -/
theorem bCount_eq {n : ℕ} (hn : 2 ≤ n) : bCount n = (n + 1).choose 2 * catalan n := by
  rw [bCount_eq_sum_bSubCount, show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, bSubCount_zero hn, bSubCount_one hn, bSubCount_two hn]
  have hpas : n.choose 2 + (n - 1) + 1 = (n + 1).choose 2 := by
    rw [add_assoc, show n - 1 + 1 = n by omega, Nat.choose_succ_succ n 1, Nat.choose_one_right,
      add_comm]
  rw [show n.choose 2 * catalan n + ((n - 1) * catalan n + catalan n) =
      (n.choose 2 + (n - 1) + 1) * catalan n by ring, hpas]

/-! ### Chung–Feller codes and the encoding bijection -/

/-- A Chung–Feller code of order `n`, representing $\mathcal{E}_n = \{(P, q, s) : P \in
\mathcal{D}_n,\ 0 \le q < s \le n\}$ (0-indexed `Fin (n + 1)` corresponding to
$1 \le q < s \le n + 1$). -/
@[ext]
structure ChungFellerCode (n : ℕ) where
  /-- Underlying Dyck word `P` of semilength `n`. -/
  dyck : DyckWord
  /-- Smaller gap index `q` in `Fin (n + 1)`. -/
  q : Fin (n + 1)
  /-- Larger gap index `s` in `Fin (n + 1)`. -/
  s : Fin (n + 1)
  /-- `dyck` has semilength `n`. -/
  semilength_dyck : dyck.semilength = n
  /-- Strict ordering `q < s`. -/
  q_lt_s : q < s

namespace ChungFellerCode

/-- Decidable equality on `ChungFellerCode n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (ChungFellerCode n) := fun E₁ E₂ ↦
  decidable_of_iff (E₁.dyck = E₂.dyck ∧ E₁.q = E₂.q ∧ E₁.s = E₂.s)
    ⟨fun ⟨h1, h2, h3⟩ ↦ ChungFellerCode.ext h1 h2 h3, fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩⟩

/-- `ChungFellerCode n` is finite for every `n`. -/
instance instFintype (n : ℕ) : Fintype (ChungFellerCode n) :=
  Fintype.ofEquiv
    ({P : DyckWord // P.semilength = n} × {qs : Fin (n + 1) × Fin (n + 1) // qs.1 < qs.2})
    ⟨fun ⟨P, qs⟩ ↦ ⟨P.1, qs.1.1, qs.1.2, P.2, qs.2⟩,
      fun E ↦ ⟨⟨E.dyck, E.semilength_dyck⟩, ⟨(E.q, E.s), E.q_lt_s⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Three-part subclass index of `E : ChungFellerCode n` in `Fin 3`: `0` when `E.s.val < n`,
`1` when `E.s.val = n` and `E.q.val + 1 < n`, and `2` when `E.s.val = n` and `E.q.val + 1 = n`. -/
def subclass {n : ℕ} (E : ChungFellerCode n) : Fin 3 :=
  if E.s.val < n then 0 else if E.q.val + 1 < n then 1 else 2

theorem subclass_def {n : ℕ} (E : ChungFellerCode n) :
    E.subclass = if E.s.val < n then 0 else if E.q.val + 1 < n then 1 else 2 := by rfl
theorem subclass_eq_zero_iff {n : ℕ} (E : ChungFellerCode n) : E.subclass = 0 ↔ E.s.val < n := by
  rw [subclass_def]; split_ifs <;> simp_all
theorem subclass_eq_one_iff {n : ℕ} (E : ChungFellerCode n) :
    E.subclass = 1 ↔ E.s.val = n ∧ E.q.val + 1 < n := by
  have := E.s.isLt; rw [subclass_def]; split_ifs with hs hq
  exacts [by simp [hs.ne], ⟨fun _ ↦ ⟨by omega, hq⟩, fun _ ↦ rfl⟩, by simp [hq]]
theorem subclass_eq_two_iff {n : ℕ} (E : ChungFellerCode n) :
    E.subclass = 2 ↔ E.s.val = n ∧ E.q.val + 1 = n := by
  have := E.s.isLt; have : E.q.val < E.s.val := E.q_lt_s; rw [subclass_def]; split_ifs with hs hq
  exacts [by simp [hs.ne], by simp [hq.ne], ⟨fun _ ↦ ⟨by omega, by omega⟩, fun _ ↦ rfl⟩]

end ChungFellerCode

private def mountainZeroEquivDyckWord (n : ℕ) :
    MountainStepSlice n 0 ≃ {P : DyckWord // P.semilength = n} where
  toFun w :=
    have hdy : IsDyckList w.1.1 :=
      (isDyckList_iff_negDownCount_eq_zero w.1.1).mpr ⟨dyckHeight_balancedStepList w.1, w.2⟩
    ⟨{ toList := w.1.1
       count_U_eq_count_D := w.1.2.1.trans w.1.2.2.symm
       count_D_le_count_U := fun i ↦ by
         have h := ((isDyckList_def w.1.1).mp hdy).2 i
         rw [dyckHeight_def] at h; omega }, w.1.2.1⟩
  invFun P :=
    ⟨⟨P.1.toList, P.2, P.1.semilength_eq_count_D.symm.trans P.2⟩,
      ((isDyckList_iff_negDownCount_eq_zero P.1.toList).mp (isDyckList_toList P.1)).2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (DyckWord.ext rfl)

private def dyckFlawEquiv₁ {n : ℕ} (hn : 2 ≤ n) :
    MountainStepSlice n 1 ≃ {P : DyckWord // P.semilength = n} :=
  (chenMountainStepEquiv n 0 (by omega)).symm.trans (mountainZeroEquivDyckWord n)
private theorem dyckFlawEquiv₁_dyck_toList {n : ℕ} (hn : 2 ≤ n) (w : MountainStepSlice n 1) :
    (dyckFlawEquiv₁ hn w).1.toList = chenDownList w.1.1 :=
  coe_chenMountainStepEquiv_symm_apply n 0 (by omega) w
private def dyckFlawEquiv₂ {n : ℕ} (hn : 2 ≤ n) :
    MountainStepSlice n 2 ≃ {P : DyckWord // P.semilength = n} :=
  (chenMountainStepEquiv n 1 (by omega)).symm.trans (dyckFlawEquiv₁ hn)
private theorem dyckFlawEquiv₂_dyck_toList {n : ℕ} (hn : 2 ≤ n) (w : MountainStepSlice n 2) :
    (dyckFlawEquiv₂ hn w).1.toList = chenDownList (chenDownList w.1.1) :=
  (dyckFlawEquiv₁_dyck_toList hn _).trans
    (congrArg chenDownList (coe_chenMountainStepEquiv_symm_apply n 1 (by omega) w))

private theorem card_two_min_lt_max {n : ℕ} {S : Finset (Fin n)} (hS : S.card = 2) :
    S.min' (Finset.card_pos.mp (by omega)) < S.max' (Finset.card_pos.mp (by omega)) := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  refine lt_of_le_of_ne (S.min'_le _ (S.max'_mem hne)) fun heq ↦ ?_
  have hle := Finset.card_le_card (s := S) (t := {S.min' hne}) fun x hx ↦
    Finset.mem_singleton.mpr (le_antisymm (heq ▸ S.le_max' x hx) (S.min'_le x hx))
  rw [hS, Finset.card_singleton] at hle; omega
private theorem pair_min_max_eq {n : ℕ} {S : Finset (Fin n)} (hS : S.card = 2) :
    ({S.min' (Finset.card_pos.mp (by omega)), S.max' (Finset.card_pos.mp (by omega))} :
        Finset (Fin n)) = S := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
    (by rw [Finset.card_pair (card_two_min_lt_max hS).ne]; exact hS.le)
  rcases Finset.mem_insert.mp hx with rfl | hx
  exacts [S.min'_mem hne, (Finset.mem_singleton.mp hx) ▸ S.max'_mem hne]
private theorem min_pair_of_lt {n : ℕ} {a b : Fin n} (hab : a < b) :
    ({a, b} : Finset (Fin n)).min' (by simp) = a := by
  refine le_antisymm (Finset.min'_le _ a (by simp)) (Finset.le_min' _ _ _ fun x hx ↦ ?_)
  rcases Finset.mem_insert.mp hx with rfl | hx
  exacts [le_rfl, (Finset.mem_singleton.mp hx) ▸ hab.le]
private theorem max_pair_of_lt {n : ℕ} {a b : Fin n} (hab : a < b) :
    ({a, b} : Finset (Fin n)).max' (by simp) = b := by
  refine le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_) (Finset.le_max' _ b (by simp))
  rcases Finset.mem_insert.mp hx with rfl | hx
  exacts [hab.le, (Finset.mem_singleton.mp hx) ▸ le_rfl]
private theorem card_one_eq_singleton_min {n : ℕ} {S : Finset (Fin n)} (hS : S.card = 1) :
    S = {S.min' (Finset.card_pos.mp (by omega))} :=
  (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (S.min'_mem _))
    (by rw [Finset.card_singleton, hS])).symm
private theorem min_congr {n : ℕ} {S T : Finset (Fin n)} (hST : S = T) (hT : T.Nonempty)
    (hS : S.Nonempty) : S.min' hS = T.min' hT := by cases hST; rfl
private theorem max_congr {n : ℕ} {S T : Finset (Fin n)} (hST : S = T) (hT : T.Nonempty)
    (hS : S.Nonempty) : S.max' hS = T.max' hT := by cases hST; rfl
private theorem min_eq_of_eq_singleton {n : ℕ} {S : Finset (Fin n)} {v : Fin n}
    (hS : S = {v}) (hne : S.Nonempty) : S.min' hne = v := by cases hS; simp

private def otherWall {n : ℕ} {S : Finset (Fin n)} (hS : S.card = 2) {v : Fin n} (hv : v ∈ S) :
    {r : Fin n // r ≠ v} :=
  let hne : (S.erase v).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv, hS]; decide)
  ⟨(S.erase v).min' hne, Finset.ne_of_mem_erase ((S.erase v).min'_mem hne)⟩
private theorem pair_otherWall {n : ℕ} {S : Finset (Fin n)} (hS : S.card = 2) {v : Fin n}
    (hv : v ∈ S) : ({v, (otherWall hS hv).1} : Finset (Fin n)) = S := by
  have herase : (S.erase v).card = 1 := by rw [Finset.card_erase_of_mem hv, hS]
  dsimp only [otherWall]; change insert v {((S.erase v).min' _)} = S
  rw [← card_one_eq_singleton_min herase, Finset.insert_erase hv]
private theorem otherWall_eq_of_eq_pair {n : ℕ} {S : Finset (Fin n)} {v₀ v r : Fin n}
    (hS : S.card = 2) (hv₀ : v₀ ∈ S) (hvv : v₀ = v) (hr : r ≠ v) (heq : S = {v, r}) :
    (otherWall hS hv₀).1 = r := by
  cases hvv; cases heq; dsimp only [otherWall]
  exact min_eq_of_eq_singleton (Finset.erase_insert (Finset.notMem_singleton.mpr hr.symm)) _

private def punctureCol {n : ℕ} (v r : Fin n) : Fin (n + 1) :=
  ⟨if r < v then r.val else r.val - 1, by have := r.isLt; split_ifs <;> omega⟩
private theorem punctureCol_add_one_lt {n : ℕ} (v r : Fin n) (hr : r ≠ v) :
    (punctureCol v r).val + 1 < n := by
  dsimp [punctureCol]; have := r.isLt; have := v.isLt; have := Fin.val_ne_of_ne hr
  split_ifs <;> omega
private def unpunctureCol {n : ℕ} (v : Fin n) (q : Fin (n + 1)) (hq : q.val + 1 < n) : Fin n :=
  ⟨if q.val < v.val then q.val else q.val + 1, by split_ifs <;> omega⟩
private theorem unpunctureCol_ne {n : ℕ} (v : Fin n) (q : Fin (n + 1)) (hq : q.val + 1 < n) :
    unpunctureCol v q hq ≠ v := fun heq ↦ by
  have hval := congrArg Fin.val heq; dsimp [unpunctureCol] at hval; split_ifs at hval <;> omega
private theorem unpunctureCol_punctureCol {n : ℕ} (v r : Fin n) (hr : r ≠ v) :
    unpunctureCol v (punctureCol v r) (punctureCol_add_one_lt v r hr) = r := by
  apply Fin.ext; dsimp [unpunctureCol, punctureCol]
  have := Fin.val_ne_of_ne hr; have := v.isLt; split_ifs <;> omega
private theorem punctureCol_unpunctureCol {n : ℕ} (v : Fin n) (q : Fin (n + 1))
    (hq : q.val + 1 < n) : punctureCol v (unpunctureCol v q hq) = q := by
  apply Fin.ext; dsimp [punctureCol, unpunctureCol]
  change (if (if q.val < v.val then q.val else q.val + 1) < v.val then _ else _ - 1) = q.val
  split_ifs <;> omega
private theorem unpunctureCol_congr_punctureCol {n : ℕ} {v' v r : Fin n} (hv : v' = v)
    (hr : r ≠ v) (hq : (punctureCol v r).val + 1 < n) :
    ({v', unpunctureCol v' (punctureCol v r) hq} : Finset (Fin n)) = {v, r} := by
  subst hv; rw [unpunctureCol_punctureCol v' r hr]

private theorem ofBalancedWord_eq_self {n : ℕ} {B : TwoWallTableau n} {w : BalancedStepList n}
    {walls : Finset (Fin n)} {hc : walls.card = 2}
    {hf : ∀ r : Fin n, nthPos .D w.1 r.val < nthPos .U w.1 r.val → r ∈ walls}
    (hw : w = B.toBalancedWord) (hs : walls = B.walls) :
    TwoWallTableau.ofBalancedWord w walls hc hf = B := by
  subst hw hs; exact B.ofBalancedWord_toBalancedWord
private theorem dyck_eq_of_toBalancedWord {n e : ℕ}
    (f : MountainStepSlice n e ≃ {P : DyckWord // P.semilength = n})
    {B : TwoWallTableau n} {E : ChungFellerCode n} (he : negDownCount 0 B.toBalancedWord.1 = e)
    (hw : B.toBalancedWord = (f.symm ⟨E.dyck, E.semilength_dyck⟩).1) :
    (f ⟨B.toBalancedWord, he⟩).1 = E.dyck :=
  have hsub : (⟨B.toBalancedWord, he⟩ : MountainStepSlice n e) =
      f.symm ⟨E.dyck, E.semilength_dyck⟩ := Subtype.ext hw
  congrArg Subtype.val ((congrArg f hsub).trans (f.apply_symm_apply _))

private def encodeZero {n : ℕ} (B : TwoWallTableau n) (h0 : B.decreasingCount = 0) :
    ChungFellerCode n :=
  let P := mountainZeroEquivDyckWord n ⟨B.toBalancedWord, B.negDownCount_toBalancedWord.trans h0⟩
  let hne : B.walls.Nonempty := Finset.card_pos.mp (by rw [B.walls_card]; decide)
  ⟨P.1, Fin.castSucc (B.walls.min' hne), Fin.castSucc (B.walls.max' hne), P.2,
    Fin.castSucc_lt_castSucc_iff.mpr (card_two_min_lt_max B.walls_card)⟩
private def encodeOne {n : ℕ} (hn : 2 ≤ n) (B : TwoWallTableau n) (h1 : B.decreasingCount = 1) :
    ChungFellerCode n :=
  let P := dyckFlawEquiv₁ hn ⟨B.toBalancedWord, B.negDownCount_toBalancedWord.trans h1⟩
  let hdec : B.decreasingCols.Nonempty :=
    Finset.card_pos.mp (by rw [← B.decreasingCount_def, h1]; decide)
  let r := otherWall B.walls_card (B.decreasingCols_subset_walls (B.decreasingCols.min'_mem hdec))
  ⟨P.1, punctureCol (B.decreasingCols.min' hdec) r.1, Fin.last n, P.2,
    Fin.lt_def.mpr (by have := punctureCol_add_one_lt _ r.1 r.2; simp [Fin.last]; omega)⟩
private def encodeTwo {n : ℕ} (hn : 2 ≤ n) (B : TwoWallTableau n) (h2 : B.decreasingCount = 2) :
    ChungFellerCode n :=
  let P := dyckFlawEquiv₂ hn ⟨B.toBalancedWord, B.negDownCount_toBalancedWord.trans h2⟩
  ⟨P.1, ⟨n - 1, by omega⟩, Fin.last n, P.2, Fin.lt_def.mpr (by simp [Fin.last]; omega)⟩

/-- Forward Chung–Feller encoding $\mathcal{B}_n \to \mathcal{E}_n$ (`2 ≤ n`), dispatching on
`B.decreasingCount ∈ {0, 1, 2}` via zero, one, or two applications of `chenDownList`. -/
def twoWallToCode {n : ℕ} (hn : 2 ≤ n) (B : TwoWallTableau n) : ChungFellerCode n :=
  if h0 : B.decreasingCount = 0 then encodeZero B h0
  else if h1 : B.decreasingCount = 1 then encodeOne hn B h1
  else encodeTwo hn B (by have := B.decreasingCount_le_two; omega)

private theorem twoWallToCode_def_aux {n : ℕ} (hn : 2 ≤ n) (B : TwoWallTableau n) :
    twoWallToCode hn B = if h0 : B.decreasingCount = 0 then encodeZero B h0
      else if h1 : B.decreasingCount = 1 then encodeOne hn B h1
      else encodeTwo hn B (by have := B.decreasingCount_le_two; omega) := rfl

/-- On subclass `0` (`B.decreasingCount = 0`), `twoWallToCode` preserves the underlying word and
records the ordered pair of wall columns `q₀ < s₀`. -/
theorem twoWallToCode_of_decreasingCount_eq_zero {n : ℕ} (hn : 2 ≤ n) {B : TwoWallTableau n}
    (h0 : B.decreasingCount = 0) {q₀ s₀ : Fin n} (hqs : q₀ < s₀) (hwalls : B.walls = {q₀, s₀}) :
    (twoWallToCode hn B).dyck.toList = B.twoWallWordList ∧
      (twoWallToCode hn B).q = q₀.castSucc ∧ (twoWallToCode hn B).s = s₀.castSucc := by
  have heq : twoWallToCode hn B = encodeZero B h0 := by rw [twoWallToCode_def_aux]; split_ifs; rfl
  rw [heq]; dsimp only [encodeZero]
  exact ⟨B.toBalancedWord_val,
    congrArg Fin.castSucc ((min_congr hwalls (by simp) _).trans (min_pair_of_lt hqs)),
    congrArg Fin.castSucc ((max_congr hwalls (by simp) _).trans (max_pair_of_lt hqs))⟩

/-- On subclass `1` (`B.decreasingCols = {v}` and `B.walls = {v, r}` with `r ≠ v`),
`twoWallToCode` applies `chenDownList` once, sets `s = Fin.last n`, and punctures `v` from `r`. -/
theorem twoWallToCode_of_decreasingCount_eq_one {n : ℕ} (hn : 2 ≤ n) {B : TwoWallTableau n}
    {v r : Fin n} (hr : r ≠ v) (hdec : B.decreasingCols = {v}) (hwalls : B.walls = {v, r}) :
    (twoWallToCode hn B).dyck.toList = chenDownList B.twoWallWordList ∧
      (twoWallToCode hn B).q.val = (if r < v then r.val else r.val - 1) ∧
      (twoWallToCode hn B).s = Fin.last n := by
  have h1 : B.decreasingCount = 1 := by rw [B.decreasingCount_def, hdec, Finset.card_singleton]
  have heq : twoWallToCode hn B = encodeOne hn B h1 := by
    rw [twoWallToCode_def_aux]; split_ifs <;> first | omega | rfl
  rw [heq]; dsimp only [encodeOne]
  have hs1 : (dyckFlawEquiv₁ hn
      ⟨B.toBalancedWord, B.negDownCount_toBalancedWord.trans h1⟩).1.toList =
      chenDownList B.twoWallWordList :=
    (dyckFlawEquiv₁_dyck_toList hn _).trans (congrArg chenDownList B.toBalancedWord_val)
  have hv := min_eq_of_eq_singleton hdec
    (Finset.card_pos.mp (by rw [← B.decreasingCount_def, h1]; decide))
  exact ⟨hs1, congrArg Fin.val
    (congrArg₂ punctureCol hv (otherWall_eq_of_eq_pair B.walls_card _ hv hr hwalls)), rfl⟩

/-- On subclass `2` (`B.decreasingCount = 2`), `twoWallToCode` applies `chenDownList` twice and
sets `(q, s) = (n - 1, n)`. -/
theorem twoWallToCode_of_decreasingCount_eq_two {n : ℕ} (hn : 2 ≤ n) {B : TwoWallTableau n}
    (h2 : B.decreasingCount = 2) :
    (twoWallToCode hn B).dyck.toList = chenDownList (chenDownList B.twoWallWordList) ∧
      (twoWallToCode hn B).q.val = n - 1 ∧ (twoWallToCode hn B).s = Fin.last n := by
  have heq : twoWallToCode hn B = encodeTwo hn B h2 := by
    rw [twoWallToCode_def_aux]; split_ifs <;> first | omega | rfl
  rw [heq]; dsimp only [encodeTwo]
  have hs2 : (dyckFlawEquiv₂ hn
      ⟨B.toBalancedWord, B.negDownCount_toBalancedWord.trans h2⟩).1.toList =
      chenDownList (chenDownList B.twoWallWordList) :=
    (dyckFlawEquiv₂_dyck_toList hn _).trans
      (congrArg (fun l ↦ chenDownList (chenDownList l)) B.toBalancedWord_val)
  exact ⟨hs2, rfl, rfl⟩

private def decodeZero {n : ℕ} (E : ChungFellerCode n) (hs : E.s.val < n) : TwoWallTableau n :=
  let w₀ := (mountainZeroEquivDyckWord n).symm ⟨E.dyck, E.semilength_dyck⟩
  have hqs : (⟨E.q.val, lt_trans E.q_lt_s hs⟩ : Fin n) < ⟨E.s.val, hs⟩ := E.q_lt_s
  TwoWallTableau.ofBalancedWord w₀.1 {⟨E.q.val, lt_trans E.q_lt_s hs⟩, ⟨E.s.val, hs⟩}
    (Finset.card_pair hqs.ne) fun c hc ↦ by
      have hmem : c ∈ flawCols w₀.1 := (mem_flawCols w₀.1 c).mpr hc
      rw [(flawCols_eq_empty_iff w₀.1).mpr w₀.2] at hmem; exact absurd hmem (Finset.notMem_empty c)
private def decodeOne {n : ℕ} (hn : 2 ≤ n) (E : ChungFellerCode n) (hq : E.q.val + 1 < n) :
    TwoWallTableau n :=
  let w₁ := (dyckFlawEquiv₁ hn).symm ⟨E.dyck, E.semilength_dyck⟩
  have hcard1 : (flawCols w₁.1).card = 1 := (card_flawCols w₁.1).trans w₁.2
  let v := (flawCols w₁.1).min' (Finset.card_pos.mp (by omega))
  TwoWallTableau.ofBalancedWord w₁.1 {v, unpunctureCol v E.q hq}
    (Finset.card_pair (unpunctureCol_ne v E.q hq).symm) fun c hc ↦ by
      have hmem : c ∈ flawCols w₁.1 := (mem_flawCols w₁.1 c).mpr hc
      rw [card_one_eq_singleton_min hcard1, Finset.mem_singleton] at hmem
      exact hmem ▸ Finset.mem_insert_self v _
private def decodeTwo {n : ℕ} (hn : 2 ≤ n) (E : ChungFellerCode n) : TwoWallTableau n :=
  let w₂ := (dyckFlawEquiv₂ hn).symm ⟨E.dyck, E.semilength_dyck⟩
  TwoWallTableau.ofBalancedWord w₂.1 (flawCols w₂.1) ((card_flawCols w₂.1).trans w₂.2)
    fun c hc ↦ (mem_flawCols w₂.1 c).mpr hc

/-- Inverse Chung–Feller decoding $\mathcal{E}_n \to \mathcal{B}_n$ (`2 ≤ n`), dispatching on
`E.subclass ∈ {0, 1, 2}` via zero, one, or two applications of `chenUpList`. -/
def codeToTwoWall {n : ℕ} (hn : 2 ≤ n) (E : ChungFellerCode n) : TwoWallTableau n :=
  if hs : E.s.val < n then decodeZero E hs
  else if hq : E.q.val + 1 < n then decodeOne hn E hq
  else decodeTwo hn E

private theorem codeToTwoWall_def_aux {n : ℕ} (hn : 2 ≤ n) (E : ChungFellerCode n) :
    codeToTwoWall hn E = if hs : E.s.val < n then decodeZero E hs
      else if hq : E.q.val + 1 < n then decodeOne hn E hq else decodeTwo hn E := rfl

/-- `twoWallToCode` maps `B` to subclass `B.decreasingCount`. -/
@[simp] theorem subclass_twoWallToCode {n : ℕ} (hn : 2 ≤ n) (B : TwoWallTableau n) :
    (twoWallToCode hn B).subclass =
      ⟨B.decreasingCount, Nat.lt_succ_of_le B.decreasingCount_le_two⟩ := by
  rw [twoWallToCode_def_aux]; split_ifs with h0 h1
  · rw [(encodeZero B h0).subclass_eq_zero_iff.mpr (B.walls.max' _).isLt]; exact Fin.ext h0.symm
  · have hdec : B.decreasingCols.Nonempty :=
      Finset.card_pos.mp (by rw [← B.decreasingCount_def, h1]; decide)
    let r := otherWall B.walls_card (B.decreasingCols_subset_walls (B.decreasingCols.min'_mem hdec))
    rw [(encodeOne hn B h1).subclass_eq_one_iff.mpr ⟨rfl, punctureCol_add_one_lt _ r.1 r.2⟩]
    exact Fin.ext h1.symm
  · have h2 : B.decreasingCount = 2 := by have := B.decreasingCount_le_two; omega
    rw [(encodeTwo hn B h2).subclass_eq_two_iff.mpr ⟨rfl, by dsimp [encodeTwo]; omega⟩]
    exact Fin.ext h2.symm

/-- `codeToTwoWall` produces a two-wall tableau with `E.subclass.val` decreasing columns. -/
@[simp] theorem decreasingCount_codeToTwoWall {n : ℕ} (hn : 2 ≤ n) (E : ChungFellerCode n) :
    (codeToTwoWall hn E).decreasingCount = E.subclass.val := by
  rw [codeToTwoWall_def_aux, E.subclass_def]; split_ifs with hs hq
  · dsimp only [decodeZero]; rw [TwoWallTableau.decreasingCount_ofBalancedWord]
    exact ((mountainZeroEquivDyckWord n).symm ⟨E.dyck, E.semilength_dyck⟩).2
  · dsimp only [decodeOne]; rw [TwoWallTableau.decreasingCount_ofBalancedWord]
    exact ((dyckFlawEquiv₁ hn).symm ⟨E.dyck, E.semilength_dyck⟩).2
  · dsimp only [decodeTwo]; rw [TwoWallTableau.decreasingCount_ofBalancedWord]
    exact ((dyckFlawEquiv₂ hn).symm ⟨E.dyck, E.semilength_dyck⟩).2

/-- Left inverse: decoding after encoding recovers the two-wall tableau `B`. -/
@[simp] theorem codeToTwoWall_twoWallToCode {n : ℕ} (hn : 2 ≤ n) (B : TwoWallTableau n) :
    codeToTwoWall hn (twoWallToCode hn B) = B := by
  rw [twoWallToCode_def_aux]; split_ifs with h0 h1
  · set E := encodeZero B h0
    have hs : E.s.val < n := (B.walls.max' _).isLt
    have hcode : codeToTwoWall hn E = decodeZero E hs := by
      rw [codeToTwoWall_def_aux]; split_ifs; rfl
    rw [hcode]; dsimp only [decodeZero]
    exact ofBalancedWord_eq_self
      (congrArg Subtype.val ((mountainZeroEquivDyckWord n).symm_apply_apply
        ⟨B.toBalancedWord, B.negDownCount_toBalancedWord.trans h0⟩)) (pair_min_max_eq B.walls_card)
  · set E := encodeOne hn B h1
    have hdec : B.decreasingCols.Nonempty :=
      Finset.card_pos.mp (by rw [← B.decreasingCount_def, h1]; decide)
    set r := otherWall B.walls_card (B.decreasingCols_subset_walls (B.decreasingCols.min'_mem hdec))
    have hns : ¬ E.s.val < n := by dsimp [E, encodeOne, Fin.last]; omega
    have hq : E.q.val + 1 < n := punctureCol_add_one_lt _ r.1 r.2
    have hcode : codeToTwoWall hn E = decodeOne hn E hq := by
      rw [codeToTwoWall_def_aux]; split_ifs; rfl
    rw [hcode]; dsimp only [decodeOne]
    have hw : ((dyckFlawEquiv₁ hn).symm ⟨E.dyck, E.semilength_dyck⟩).1 = B.toBalancedWord :=
      congrArg Subtype.val ((dyckFlawEquiv₁ hn).symm_apply_apply
        ⟨B.toBalancedWord, B.negDownCount_toBalancedWord.trans h1⟩)
    have hv := min_congr ((congrArg flawCols hw).trans B.flawCols_toBalancedWord) hdec
    exact ofBalancedWord_eq_self hw
      ((unpunctureCol_congr_punctureCol (hv _) r.2 hq).trans (pair_otherWall B.walls_card _))
  · have h2 : B.decreasingCount = 2 := by have := B.decreasingCount_le_two; omega
    set E := encodeTwo hn B h2
    have hns : ¬ E.s.val < n := by dsimp [E, encodeTwo, Fin.last]; omega
    have hnq : ¬ E.q.val + 1 < n := by dsimp [E, encodeTwo]; omega
    have hcode : codeToTwoWall hn E = decodeTwo hn E := by
      rw [codeToTwoWall_def_aux]; split_ifs; rfl
    rw [hcode]; dsimp only [decodeTwo]
    have hw : ((dyckFlawEquiv₂ hn).symm ⟨E.dyck, E.semilength_dyck⟩).1 = B.toBalancedWord :=
      congrArg Subtype.val ((dyckFlawEquiv₂ hn).symm_apply_apply
        ⟨B.toBalancedWord, B.negDownCount_toBalancedWord.trans h2⟩)
    have hwalls : flawCols ((dyckFlawEquiv₂ hn).symm ⟨E.dyck, E.semilength_dyck⟩).1 = B.walls := by
      rw [hw, B.flawCols_toBalancedWord, B.decreasingCols_eq_walls_of_decreasingCount_eq_two h2]
    exact ofBalancedWord_eq_self hw hwalls

/-- Right inverse: encoding after decoding recovers the Chung–Feller code `E`. -/
@[simp] theorem twoWallToCode_codeToTwoWall {n : ℕ} (hn : 2 ≤ n) (E : ChungFellerCode n) :
    twoWallToCode hn (codeToTwoWall hn E) = E := by
  rw [codeToTwoWall_def_aux]; split_ifs with hs hq
  · have h0 : (decodeZero E hs).decreasingCount = 0 := by
      dsimp only [decodeZero]; rw [TwoWallTableau.decreasingCount_ofBalancedWord]
      exact ((mountainZeroEquivDyckWord n).symm ⟨E.dyck, E.semilength_dyck⟩).2
    have hcode : twoWallToCode hn (decodeZero E hs) = encodeZero (decodeZero E hs) h0 := by
      rw [twoWallToCode_def_aux]; split_ifs; rfl
    rw [hcode]; refine ChungFellerCode.ext ?_ (Fin.ext ?_) (Fin.ext ?_)
    · dsimp only [encodeZero]
      exact dyck_eq_of_toBalancedWord (mountainZeroEquivDyckWord n) _
        (by dsimp only [decodeZero]; exact TwoWallTableau.toBalancedWord_ofBalancedWord _ _ _ _)
    · dsimp only [encodeZero, decodeZero, Fin.val_castSucc]
      exact congrArg Fin.val
        (min_pair_of_lt (show (⟨E.q.val, _⟩ : Fin n) < ⟨E.s.val, hs⟩ from E.q_lt_s))
    · dsimp only [encodeZero, decodeZero, Fin.val_castSucc]
      exact congrArg Fin.val
        (max_pair_of_lt (show (⟨E.q.val, _⟩ : Fin n) < ⟨E.s.val, hs⟩ from E.q_lt_s))
  · have h1 : (decodeOne hn E hq).decreasingCount = 1 := by
      dsimp only [decodeOne]; rw [TwoWallTableau.decreasingCount_ofBalancedWord]
      exact ((dyckFlawEquiv₁ hn).symm ⟨E.dyck, E.semilength_dyck⟩).2
    have hcode : twoWallToCode hn (decodeOne hn E hq) = encodeOne hn (decodeOne hn E hq) h1 := by
      rw [twoWallToCode_def_aux]; split_ifs <;> first | omega | rfl
    rw [hcode]
    set w₁ := (dyckFlawEquiv₁ hn).symm ⟨E.dyck, E.semilength_dyck⟩
    have hcard1 : (flawCols w₁.1).card = 1 := (card_flawCols w₁.1).trans w₁.2
    set v := (flawCols w₁.1).min' (Finset.card_pos.mp (by omega))
    refine ChungFellerCode.ext ?_ ?_ (Fin.ext ?_)
    · dsimp only [encodeOne]
      exact dyck_eq_of_toBalancedWord (dyckFlawEquiv₁ hn) _
        (by dsimp only [decodeOne]; exact TwoWallTableau.toBalancedWord_ofBalancedWord _ _ _ _)
    · dsimp only [encodeOne]
      have hdcols : (decodeOne hn E hq).decreasingCols = flawCols w₁.1 := by
        dsimp only [decodeOne]; exact TwoWallTableau.decreasingCols_ofBalancedWord _ _ _ _
      have hv_eq := min_congr hdcols (Finset.card_pos.mp (by omega))
      exact (congrArg₂ punctureCol (hv_eq _)
        (otherWall_eq_of_eq_pair (decodeOne hn E hq).walls_card _ (hv_eq _)
          (unpunctureCol_ne v E.q hq) rfl)).trans (punctureCol_unpunctureCol v E.q hq)
    · have := E.s.isLt; dsimp only [encodeOne, Fin.val_last]; omega
  · have h2 : (decodeTwo hn E).decreasingCount = 2 := by
      dsimp only [decodeTwo]; rw [TwoWallTableau.decreasingCount_ofBalancedWord]
      exact ((dyckFlawEquiv₂ hn).symm ⟨E.dyck, E.semilength_dyck⟩).2
    have hcode : twoWallToCode hn (decodeTwo hn E) = encodeTwo hn (decodeTwo hn E) h2 := by
      rw [twoWallToCode_def_aux]; split_ifs <;> first | omega | rfl
    rw [hcode]; refine ChungFellerCode.ext ?_ (Fin.ext ?_) (Fin.ext ?_)
    · dsimp only [encodeTwo]
      exact dyck_eq_of_toBalancedWord (dyckFlawEquiv₂ hn) _
        (by dsimp only [decodeTwo]; exact TwoWallTableau.toBalancedWord_ofBalancedWord _ _ _ _)
    · have := E.s.isLt; have : E.q.val < E.s.val := E.q_lt_s; dsimp only [encodeTwo]; omega
    · have := E.s.isLt; dsimp only [encodeTwo, Fin.val_last]; omega

/-- Explicit Chung–Feller bijection $\mathcal{B}_n \simeq \mathcal{E}_n$ between two-wall tableaux
with `n` columns and Chung–Feller codes of order `n`, for `2 ≤ n`. -/
def twoWallToCodeEquiv {n : ℕ} (hn : 2 ≤ n) : TwoWallTableau n ≃ ChungFellerCode n where
  toFun := twoWallToCode hn
  invFun := codeToTwoWall hn
  left_inv := codeToTwoWall_twoWallToCode hn
  right_inv := twoWallToCode_codeToTwoWall hn

@[simp] theorem twoWallToCodeEquiv_apply {n : ℕ} (hn : 2 ≤ n) (B : TwoWallTableau n) :
    twoWallToCodeEquiv hn B = twoWallToCode hn B := by rfl
@[simp] theorem twoWallToCodeEquiv_symm_apply {n : ℕ} (hn : 2 ≤ n) (E : ChungFellerCode n) :
    (twoWallToCodeEquiv hn).symm E = codeToTwoWall hn E := by rfl
theorem subclass_twoWallToCodeEquiv {n : ℕ} (hn : 2 ≤ n) (B : TwoWallTableau n) :
    (twoWallToCodeEquiv hn B).subclass =
      ⟨B.decreasingCount, Nat.lt_succ_of_le B.decreasingCount_le_two⟩ :=
  subclass_twoWallToCode hn B

/-- Subclass-restricted Chung–Feller bijection $\mathcal{B}_n^{(e)} \simeq \mathcal{E}_n^{(e)}$
for `2 ≤ n` and `e : Fin 3`. -/
def twoWallSubToCodeEquiv {n : ℕ} (hn : 2 ≤ n) (e : Fin 3) :
    TwoWallSub e n ≃ {E : ChungFellerCode n // E.subclass = e} where
  toFun B := ⟨twoWallToCode hn B.1, (subclass_twoWallToCode hn B.1).trans (Fin.ext B.2)⟩
  invFun E := ⟨codeToTwoWall hn E.1, (decreasingCount_codeToTwoWall hn E.1).trans
    (congrArg Fin.val E.2)⟩
  left_inv B := Subtype.ext (codeToTwoWall_twoWallToCode hn B.1)
  right_inv E := Subtype.ext (twoWallToCode_codeToTwoWall hn E.1)

@[simp] theorem twoWallSubToCodeEquiv_apply_coe {n : ℕ} (hn : 2 ≤ n) (e : Fin 3)
    (B : TwoWallSub e n) : (twoWallSubToCodeEquiv hn e B).1 = twoWallToCode hn B.1 := by rfl
@[simp] theorem twoWallSubToCodeEquiv_symm_apply_coe {n : ℕ} (hn : 2 ≤ n) (e : Fin 3)
    (E : {E : ChungFellerCode n // E.subclass = e}) :
    ((twoWallSubToCodeEquiv hn e).symm E).1 = codeToTwoWall hn E.1 := by rfl

/-! ### Concrete `n = 3` Chung–Feller encoding example -/

/-- Concrete two-wall tableau in `TwoWallTableau 3` with top row `(2, 4, 5)` (`![1, 3, 4]`),
bottom row `(1, 3, 6)` (`![0, 2, 5]`), and walls in columns `0` and `2` (1-indexed `1` and `3`). -/
def fig4TwoWall : TwoWallTableau 3 :=
  ⟨![1, 3, 4], ![0, 2, 5], {0, 2}, by decide, by decide, by decide, by decide, by decide⟩

/-- Verification of the `n = 3` two-wall tableau witness `fig4TwoWall`: its balanced word is
`[.U, .D, .U, .D, .D, .U]` (`XYXYYX`), its unique decreasing column is column `2` (the third
column), and its Chung–Feller code has Dyck word `[.U, .U, .D, .U, .D, .D]` (`XXYXYY`), `q = 0`,
`s = 3` (1-indexed `(1, 4)`), and `subclass = 1`. -/
theorem fig4TwoWall_spec :
    fig4TwoWall.twoWallWordList = [.U, .D, .U, .D, .D, .U] ∧
      fig4TwoWall.walls = {0, 2} ∧ fig4TwoWall.decreasingCols = {2} ∧
      fig4TwoWall.decreasingCount = 1 ∧
      (twoWallToCode (by decide) fig4TwoWall).dyck.toList = [.U, .U, .D, .U, .D, .D] ∧
      (twoWallToCode (by decide) fig4TwoWall).q = 0 ∧
      (twoWallToCode (by decide) fig4TwoWall).s = 3 ∧
      (twoWallToCode (by decide) fig4TwoWall).subclass = 1 := by
  have hw_list : fig4TwoWall.twoWallWordList = [.U, .D, .U, .D, .D, .U] := by
    refine List.ext_getElem (by rw [fig4TwoWall.twoWallWordList_length]; rfl) fun k _ hk₂ ↦ ?_
    have hk : k < 6 := by simpa using hk₂
    rw [fig4TwoWall.twoWallWordList_getElem k hk]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    exacts [fig4TwoWall.stepAt_bottom 0, fig4TwoWall.stepAt_top 0, fig4TwoWall.stepAt_bottom 1,
      fig4TwoWall.stepAt_top 1, fig4TwoWall.stepAt_top 2, fig4TwoWall.stepAt_bottom 2]
  have hdcols : fig4TwoWall.decreasingCols = {2} := by
    ext r; rw [fig4TwoWall.mem_decreasingCols, fig4TwoWall.isDecreasingCol_def]
    fin_cases r <;> decide
  have hd : fig4TwoWall.decreasingCount = 1 := by rw [fig4TwoWall.decreasingCount_def, hdcols]; rfl
  obtain ⟨hdyck, hq, hs⟩ := twoWallToCode_of_decreasingCount_eq_one (by decide)
    (v := 2) (r := 0) (by decide) hdcols (by decide)
  refine ⟨hw_list, rfl, hdcols, hd, hdyck.trans ?_, Fin.ext hq, hs, ?_⟩
  · rw [hw_list]
    have hdecomp : ([.U, .D, .U, .D, .D, .U] : List DyckStep) =
        [.U, .D, .U, .D] ++ [.D] ++ [] ++ [.U] ++ [] := rfl
    rw [hdecomp, chenDownList_of_decomp
      ((isDyckList_iff_negDownCount_eq_zero _).mpr ⟨rfl, by decide⟩)
      ((isNegDyckList_iff_posUpCount_eq_zero _).mpr ⟨rfl, rfl⟩)]
    rfl
  · rw [subclass_twoWallToCode]; exact Fin.ext hd

end Papers.arxiv_2609_28892
