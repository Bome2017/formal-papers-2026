module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Duchêne, Valentin Gledel, Miloš
   Stojaković, "Positional s-of-k games", arXiv:2603.05007 (v1),
   https://arxiv.org/abs/2603.05007v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2603_05007.Basic
public import Papers.arxiv_2603_05007.GameMaps
public import Papers.arxiv_2603_05007.GeneralBounds
public import Papers.arxiv_2603_05007.RhombusGrid
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rhombus Grid $s = 4$, Dual $s = 1$, and Table 2: Section 5.4 (Theorem 14)

This module formalizes Section 5.4 (`\label{sec:rhombus}`, Theorem 14), the dual $s = 1$ upper
bound, and the concrete Table 2
instantiation (`toroidalRhombusGridGame_table2`) from Duchêne, Gledel, and Stojaković
(*"Positional $s$-of-$k$ games"*, `arXiv:2603.05007v1`) on both toroidal rhombus grids
`toroidalRhombusGridGame` (exact with zero boundary error) and finite planar rhombus grids
`rhombusGridGame` (explicit $O(R + C)$ boundary loss and asymptotic $o(n)$ forms) under standard
Lean axioms:

- **Canonical 6-Star Subgame `baseStarGame`**: the 13-vertex, 12-rhombus 6-star incident to
  `(0, 0)`. Using its order-6 rotational symmetry `rot60 (x, y) := (x - y, x)` and the
  double-extension pair lemma, `one_le_baseStarGame_score` proves `1 ≤ baseStarGame.score 4`.
- **Disjoint Pair-of-Stars Combinator**: `min_score_le_scoreBreakerFirst_of_disjoint_pair` proves
  that the disjoint union of two 6-stars satisfies `1 ≤ G_pair.scoreBreakerFirst 4`.
- **Lattice $L_{13}$ Tiling (`thm_rhom_maker_s4_*`, `thm_rhom_s1_upper_*`,
  `thm_rhom_s4_s1_planar_asymp`)**: stars centered at `(cx, cy)` with `(cx + 3 * cy) % 13 = 0` are
  pairwise vertex-disjoint on both `ZMod (26 * A) × ZMod (13 * B)` and `ℤ × ℤ`, yielding
  `n ≤ 78 * score 4` and `78 * score 1 ≤ 77 * n`.
- **Table 2 on Toroidal Rhombus Grids (`toroidalRhombusGridGame_table2`)**: instantiates the
  corrected $(k, \ell, q) = (4, 12, 5)$ LP upper bounds ($95/96$, $157/192$) and $q$-independent
  bounds ($5/16$, $1/16$) for $R, C \ge 4$.

## Source correspondence

- `main_journal.tex`, Section 5.4 (`\label{thm:rhombus-maker-s4}`,
  lines 740–766), Figure 16 (`figures/rhombus-s4-maker-new.pdf`), and Table 2.

## Formalization Notes

See `RhombusGrid.lean` and `GeneralBounds.lean` for the $q = 5$ geometric codegree erratum on
Table 2.
-/

public section

namespace Papers.arxiv_2603_05007

open scoped BigOperators

/-! ### 1. Minimax Monotonicity, Pair-Extension, and Disjoint-Pair Helpers -/

private lemma terminalScore_le_breakerScoreFrom {V : Type*} [DecidableEq V]
    (G : PositionalGame V) (s : ℕ) :
    ∀ (k : ℕ) (rem M : Finset V), rem.card = k →
      G.terminalScore s M ≤ G.breakerScoreFrom s rem M := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro rem M hk
    by_cases hne : rem.Nonempty
    · rw [G.breakerScoreFrom_of_nonempty s hne M]
      refine Finset.le_inf' hne _ fun b hb ↦ ?_
      by_cases hneEr : (rem.erase b).Nonempty
      · obtain ⟨m, hm⟩ := hneEr
        have hLt : ((rem.erase b).erase m).card < k := by
          have := Finset.card_erase_lt_of_mem hm; have := Finset.card_erase_lt_of_mem hb; omega
        exact ((G.terminalScore_mono s (Finset.subset_insert m M)).trans
          (ih _ hLt ((rem.erase b).erase m) (insert m M) rfl)).trans
          (G.breakerScoreFrom_erase_insert_le_makerScoreFrom s hm M)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hneEr, PositionalGame.makerScoreFrom_empty]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, PositionalGame.breakerScoreFrom_empty]

private lemma one_le_breakerScoreFrom_of_pair {V : Type*} [DecidableEq V]
    (G : PositionalGame V) (s : ℕ) {rem M : Finset V} {p₁ p₂ : V} (hp : p₁ ≠ p₂)
    (hp1 : p₁ ∈ rem) (hp2 : p₂ ∈ rem)
    (h1 : 1 ≤ G.terminalScore s (insert p₁ M)) (h2 : 1 ≤ G.terminalScore s (insert p₂ M)) :
    1 ≤ G.breakerScoreFrom s rem M := by
  rw [G.breakerScoreFrom_of_nonempty s ⟨p₁, hp1⟩ M]
  refine Finset.le_inf' ⟨p₁, hp1⟩ _ fun b _ ↦ ?_
  by_cases hbp1 : b = p₁
  · have hp2' : p₂ ∈ rem.erase b := Finset.mem_erase.mpr ⟨hbp1 ▸ hp.symm, hp2⟩
    exact (h2.trans (terminalScore_le_breakerScoreFrom G s _ _ _ rfl)).trans
      (G.breakerScoreFrom_erase_insert_le_makerScoreFrom s hp2' M)
  · have hp1' : p₁ ∈ rem.erase b := Finset.mem_erase.mpr ⟨Ne.symm hbp1, hp1⟩
    exact (h1.trans (terminalScore_le_breakerScoreFrom G s _ _ _ rfl)).trans
      (G.breakerScoreFrom_erase_insert_le_makerScoreFrom s hp1' M)

private lemma breakerScoreFrom_subgame_le {V : Type*} [DecidableEq V]
    (G sub : PositionalGame V) (s : ℕ) (hWin : sub.winningSets ⊆ G.winningSets) :
    ∀ (k : ℕ) (rem remSub M : Finset V), rem.card = k → remSub ⊆ rem →
      sub.breakerScoreFrom s remSub M ≤ G.breakerScoreFrom s rem M := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro rem remSub M hk hSub
    have hTerm : ∀ N : Finset V, sub.terminalScore s N ≤ G.terminalScore s N := fun N ↦ by
      simp only [PositionalGame.terminalScore_def]
      exact Finset.card_le_card fun e he ↦ by
        rw [PositionalGame.mem_goodWinningSets] at he ⊢; exact ⟨hWin he.1, he.2⟩
    by_cases hne : rem.Nonempty
    · rw [G.breakerScoreFrom_of_nonempty s hne M]
      refine Finset.le_inf' hne _ fun b hb ↦ ?_
      have hStepWithMove : ∀ m ∈ rem.erase b,
          sub.breakerScoreFrom s ((remSub.erase b).erase m) (insert m M) ≤
            G.makerScoreFrom s (rem.erase b) M := fun m hm ↦ by
        have hLt : ((rem.erase b).erase m).card < k := by
          have := Finset.card_erase_lt_of_mem hm; have := Finset.card_erase_lt_of_mem hb; omega
        exact (ih _ hLt ((rem.erase b).erase m) ((remSub.erase b).erase m) (insert m M) rfl
          (Finset.erase_subset_erase m (Finset.erase_subset_erase b hSub))).trans
          (G.breakerScoreFrom_erase_insert_le_makerScoreFrom s hm M)
      by_cases hAct : b ∈ remSub ∧ (remSub.erase b).Nonempty
      · obtain ⟨hbSub, hneSub⟩ := hAct
        obtain ⟨m, hmSub, hSup⟩ := Finset.exists_mem_eq_sup' hneSub
          (fun u ↦ sub.breakerScoreFrom s ((remSub.erase b).erase u) (insert u M))
        have h1 : sub.breakerScoreFrom s remSub M ≤ sub.makerScoreFrom s (remSub.erase b) M :=
          sub.breakerScoreFrom_le_makerScoreFrom_erase s hbSub M
        rw [sub.makerScoreFrom_of_nonempty s hneSub M, hSup] at h1
        exact h1.trans (hStepWithMove m (Finset.erase_subset_erase b hSub hmSub))
      · have hEachErase :
            sub.breakerScoreFrom s remSub M ≤ sub.breakerScoreFrom s (remSub.erase b) M := by
          by_cases hbi : b ∈ remSub
          · have hEmp : remSub.erase b = ∅ :=
              Finset.not_nonempty_iff_eq_empty.mp (fun h ↦ hAct ⟨hbi, h⟩)
            have h1 := sub.breakerScoreFrom_le_makerScoreFrom_erase s hbi M
            rw [hEmp, PositionalGame.makerScoreFrom_empty,
              ← PositionalGame.breakerScoreFrom_empty sub s M] at h1
            rwa [hEmp]
          · rw [Finset.erase_eq_of_notMem hbi]
        by_cases hneEr : (rem.erase b).Nonempty
        · obtain ⟨m, hm⟩ := hneEr
          exact (hEachErase.trans
            (sub.breakerScoreFrom_le_breakerScoreFrom_erase_insert_any
              s (remSub.erase b) M m)).trans
            (hStepWithMove m hm)
        · have hEmpEr : rem.erase b = ∅ := Finset.not_nonempty_iff_eq_empty.mp hneEr
          have hEmpSub : remSub.erase b = ∅ :=
            Finset.subset_empty.mp (hEmpEr ▸ Finset.erase_subset_erase b hSub)
          rw [hEmpEr, PositionalGame.makerScoreFrom_empty]
          rw [hEmpSub, PositionalGame.breakerScoreFrom_empty] at hEachErase
          exact hEachErase.trans (hTerm M)
    · have hEmp : rem = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hEmpSub : remSub = ∅ := Finset.subset_empty.mp (hEmp ▸ hSub)
      rw [hEmp, PositionalGame.breakerScoreFrom_empty, hEmpSub,
        PositionalGame.breakerScoreFrom_empty]
      exact hTerm M

/-- Disjoint pair-of-subgames second-player combinator: if `G₁` and `G₂` have disjoint boards,
then on `G₁ ∪ G₂` even when Breaker plays first, Maker guarantees at least
`min (G₁.score s) (G₂.score s)`. -/
theorem min_score_le_scoreBreakerFirst_of_disjoint_pair {V : Type*} [DecidableEq V]
    (G₁ G₂ : PositionalGame V) (s : ℕ) (hDisj : Disjoint G₁.board G₂.board) :
    let G : PositionalGame V :=
      { board := G₁.board ∪ G₂.board
        winningSets := G₁.winningSets ∪ G₂.winningSets
        winningSets_subset_board := fun e he ↦ by
          rcases Finset.mem_union.mp he with he1 | he2
          · exact (G₁.winningSets_subset_board e he1).trans Finset.subset_union_left
          · exact (G₂.winningSets_subset_board e he2).trans Finset.subset_union_right }
    min (G₁.score s) (G₂.score s) ≤ G.scoreBreakerFirst s := by
  intro G
  have hWin1 : G₁.winningSets ⊆ G.winningSets := Finset.subset_union_left
  have hWin2 : G₂.winningSets ⊆ G.winningSets := Finset.subset_union_right
  have hFrom : ∀ (A B : PositionalGame V), A.winningSets ⊆ G.winningSets →
      A.board ⊆ G.board → Disjoint A.board B.board → ∀ b ∈ B.board,
      A.score s ≤ G.makerScoreFrom s (G.board.erase b) ∅ := by
    intro A B hWinA hSubA hAB b hbB
    by_cases hneA : A.board.Nonempty
    · obtain ⟨m, hmA, hSup⟩ := Finset.exists_mem_eq_sup' hneA
        (fun u ↦ A.breakerScoreFrom s (A.board.erase u) (insert u ∅))
      have hScore : A.score s = A.breakerScoreFrom s (A.board.erase m) {m} := by
        rw [PositionalGame.score_def, A.makerScoreFrom_of_nonempty s hneA ∅, hSup]; rfl
      have hmb : m ≠ b := fun hEq ↦ Finset.disjoint_left.mp hAB hmA (hEq ▸ hbB)
      have hmIn : m ∈ G.board.erase b := Finset.mem_erase.mpr ⟨hmb, hSubA hmA⟩
      have hSubRem : A.board.erase m ⊆ (G.board.erase b).erase m :=
        fun x hx ↦ Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx,
          Finset.mem_erase.mpr ⟨fun hxb ↦ Finset.disjoint_left.mp hAB (Finset.mem_of_mem_erase hx)
            (hxb ▸ hbB), hSubA (Finset.mem_of_mem_erase hx)⟩⟩
      rw [hScore]
      exact (breakerScoreFrom_subgame_le G A s hWinA ((G.board.erase b).erase m).card
        ((G.board.erase b).erase m) (A.board.erase m) {m} rfl hSubRem).trans
        (by simpa using G.breakerScoreFrom_erase_insert_le_makerScoreFrom s hmIn ∅)
    · have hEmpA : A.board = ∅ := Finset.not_nonempty_iff_eq_empty.mp hneA
      rw [PositionalGame.score_def, hEmpA, PositionalGame.makerScoreFrom_empty]
      have hT : A.terminalScore s ∅ ≤ G.terminalScore s ∅ := by
        simp only [PositionalGame.terminalScore_def]
        exact Finset.card_le_card fun e he ↦ by
          rw [PositionalGame.mem_goodWinningSets] at he ⊢; exact ⟨hWinA he.1, he.2⟩
      exact hT.trans ((terminalScore_le_breakerScoreFrom G s _ _ _ rfl).trans
        (G.breakerScoreFrom_le_makerScoreFrom s (G.board.erase b) ∅))
  by_cases hneG : G.board.Nonempty
  · rw [PositionalGame.scoreBreakerFirst_def, G.breakerScoreFrom_of_nonempty s hneG ∅]
    refine Finset.le_inf' hneG _ fun b hb ↦ ?_
    rcases Finset.mem_union.mp hb with hb1 | hb2
    · exact (min_le_right _ _).trans (hFrom G₂ G₁ hWin2 Finset.subset_union_right hDisj.symm b hb1)
    · exact (min_le_left _ _).trans (hFrom G₁ G₂ hWin1 Finset.subset_union_left hDisj b hb2)
  · have hEmpG : G.board = ∅ := Finset.not_nonempty_iff_eq_empty.mp hneG
    have hEmp1 : G₁.board = ∅ := Finset.subset_empty.mp (hEmpG ▸ Finset.subset_union_left)
    rw [PositionalGame.scoreBreakerFirst_def, hEmpG, PositionalGame.breakerScoreFrom_empty]
    refine (min_le_left _ _).trans ?_
    rw [PositionalGame.score_def, hEmp1, PositionalGame.makerScoreFrom_empty]
    simp only [PositionalGame.terminalScore_def]
    exact Finset.card_le_card fun e he ↦ by
      rw [PositionalGame.mem_goodWinningSets] at he ⊢; exact ⟨hWin1 he.1, he.2⟩

/-! ### 2. Canonical 6-Star Subgame `baseStarGame` and Rotational Symmetry (`rot60`) -/

/-- The 13-vertex canonical 6-star board around `(0, 0)` on $\mathbb{Z} \times \mathbb{Z}$. -/
@[expose] def baseStarBoard : Finset (ℤ × ℤ) :=
  baseIncidentRhombi.biUnion id

/-- Definitional unfolding of `baseStarBoard`. -/
lemma baseStarBoard_def : baseStarBoard = baseIncidentRhombi.biUnion id := rfl

@[simp] lemma card_baseStarBoard : baseStarBoard.card = 13 := by decide

/-- Canonical 13-vertex, 12-rhombus 6-star subgame around `(0, 0)` on $\mathbb{Z}^2$. -/
@[expose] def baseStarGame : PositionalGame (ℤ × ℤ) where
  board := baseStarBoard
  winningSets := baseIncidentRhombi
  winningSets_subset_board e he _ hx := Finset.mem_biUnion.mpr ⟨e, he, hx⟩

/-- Definitional unfolding of `baseStarGame.board`. -/
lemma baseStarGame_board_def : baseStarGame.board = baseStarBoard := rfl

/-- Definitional unfolding of `baseStarGame.winningSets`. -/
lemma baseStarGame_winningSets_def : baseStarGame.winningSets = baseIncidentRhombi := rfl

private def rot60 (p : ℤ × ℤ) : ℤ × ℤ := (p.1 - p.2, p.1)

private def rot60Emb : (ℤ × ℤ) ↪ (ℤ × ℤ) :=
  ⟨rot60, fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp only [rot60, Prod.mk.injEq] at h; ext <;> omega⟩

private lemma baseStarBoard_rot60_image : baseStarBoard.image rot60 = baseStarBoard := by decide

private lemma baseIncidentRhombi_rot60_image :
    baseIncidentRhombi.image (Finset.image rot60) = baseIncidentRhombi := by decide

private lemma baseStarGame_map_rot60 : baseStarGame.map rot60Emb = baseStarGame := by
  ext1
  · change baseStarBoard.map rot60Emb = baseStarBoard
    rw [Finset.map_eq_image]; exact baseStarBoard_rot60_image
  · change baseIncidentRhombi.map (PositionalGame.finsetEmb rot60Emb) = baseIncidentRhombi
    rw [Finset.map_eq_image]
    have hImg : (⇑(PositionalGame.finsetEmb rot60Emb) : Finset (ℤ × ℤ) → Finset (ℤ × ℤ)) =
        Finset.image rot60 := funext fun e ↦ by
      rw [PositionalGame.finsetEmb_apply, Finset.map_eq_image]; rfl
    rw [hImg]; exact baseIncidentRhombi_rot60_image

private lemma baseStarGame_makerScoreFrom_rot60 (b : ℤ × ℤ) :
    baseStarGame.makerScoreFrom 4 ((baseStarBoard.erase (0, 0)).erase (rot60 b)) {(0, 0)} =
      baseStarGame.makerScoreFrom 4 ((baseStarBoard.erase (0, 0)).erase b) {(0, 0)} := by
  have h := (baseStarGame.makerScoreFrom_map rot60Emb 4
    ((baseStarBoard.erase (0, 0)).erase b) {(0, 0)}).symm
  rw [baseStarGame_map_rot60] at h
  have hB : baseStarBoard.map rot60Emb = baseStarBoard := by
    rw [Finset.map_eq_image]; exact baseStarBoard_rot60_image
  have h0 : rot60Emb (0, 0) = (0, 0) := rfl
  have hRem : ((baseStarBoard.erase (0, 0)).erase b).map rot60Emb =
      (baseStarBoard.erase (0, 0)).erase (rot60 b) := by
    rw [Finset.map_erase, Finset.map_erase, hB, h0]; rfl
  have hM : ({(0, 0)} : Finset (ℤ × ℤ)).map rot60Emb = {(0, 0)} := by
    rw [Finset.map_singleton, h0]
  rw [hRem, hM] at h; exact h.symm

private lemma baseStarGame_makerScoreFrom_rot60_iter (k : ℕ) (b : ℤ × ℤ) :
    baseStarGame.makerScoreFrom 4 ((baseStarBoard.erase (0, 0)).erase (rot60^[k] b)) {(0, 0)} =
      baseStarGame.makerScoreFrom 4 ((baseStarBoard.erase (0, 0)).erase b) {(0, 0)} := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', baseStarGame_makerScoreFrom_rot60, ih]

private lemma baseStarBoard_orbit :
    ∀ b ∈ baseStarBoard.erase (0, 0),
      ∃ k ∈ Finset.range 6, b = rot60^[k] (1, 0) ∨ b = rot60^[k] (1, -1) := by decide

private lemma baseStar_two_cases (b₁ : ℤ × ℤ) (hb1 : b₁ = (1, 0) ∨ b₁ = (1, -1)) :
    1 ≤ baseStarGame.makerScoreFrom 4 ((baseStarBoard.erase (0, 0)).erase b₁) {(0, 0)} := by
  have hMem : b₁ ∈ ({(1, 0), (1, -1)} : Finset (ℤ × ℤ)) := by
    rcases hb1 with rfl | rfl <;> simp
  have hm1 : (-1, 0) ∈ (baseStarBoard.erase (0, 0)).erase b₁ :=
    (by decide : ∀ x ∈ ({(1, 0), (1, -1)} : Finset (ℤ × ℤ)),
      (-1, 0) ∈ (baseStarBoard.erase (0, 0)).erase x) b₁ hMem
  refine le_trans ?_ (baseStarGame.breakerScoreFrom_erase_insert_le_makerScoreFrom 4 hm1 _)
  let rem₂ := ((baseStarBoard.erase (0, 0)).erase b₁).erase (-1, 0)
  let M₂ := insert (-1, 0) ({(0, 0)} : Finset (ℤ × ℤ))
  have hne : rem₂.Nonempty := ⟨(-1, -1),
    (by decide : ∀ x ∈ ({(1, 0), (1, -1)} : Finset (ℤ × ℤ)),
      (-1, -1) ∈ ((baseStarBoard.erase (0, 0)).erase x).erase (-1, 0)) b₁ hMem⟩
  rw [baseStarGame.breakerScoreFrom_of_nonempty 4 hne M₂]
  refine Finset.le_inf' hne _ fun b₂ _ ↦ ?_
  by_cases hA : b₂ = (-1, -1)
  · subst hA
    have hm2 : (0, 1) ∈ rem₂.erase (-1, -1) :=
      (by decide : ∀ x ∈ ({(1, 0), (1, -1)} : Finset (ℤ × ℤ)),
        (0, 1) ∈ (((baseStarBoard.erase (0, 0)).erase x).erase (-1, 0)).erase (-1, -1)) b₁ hMem
    refine le_trans ?_ (baseStarGame.breakerScoreFrom_erase_insert_le_makerScoreFrom 4 hm2 _)
    exact one_le_breakerScoreFrom_of_pair baseStarGame 4 (p₁ := (-1, 1)) (p₂ := (1, 1))
      (by decide)
      ((by decide : ∀ x ∈ ({(1, 0), (1, -1)} : Finset (ℤ × ℤ)), (-1, 1) ∈
        ((((baseStarBoard.erase (0, 0)).erase x).erase (-1, 0)).erase (-1, -1)).erase (0, 1))
        b₁ hMem)
      ((by decide : ∀ x ∈ ({(1, 0), (1, -1)} : Finset (ℤ × ℤ)), (1, 1) ∈
        ((((baseStarBoard.erase (0, 0)).erase x).erase (-1, 0)).erase (-1, -1)).erase (0, 1))
        b₁ hMem)
      (by decide) (by decide)
  · by_cases hB : b₂ = (-2, -1)
    · subst hB
      have hm2 : (-1, -1) ∈ rem₂.erase (-2, -1) :=
        (by decide : ∀ x ∈ ({(1, 0), (1, -1)} : Finset (ℤ × ℤ)),
          (-1, -1) ∈ (((baseStarBoard.erase (0, 0)).erase x).erase (-1, 0)).erase (-2, -1))
          b₁ hMem
      refine le_trans ?_ (baseStarGame.breakerScoreFrom_erase_insert_le_makerScoreFrom 4 hm2 _)
      exact one_le_breakerScoreFrom_of_pair baseStarGame 4 (p₁ := (0, -1)) (p₂ := (0, 1))
        (by decide)
        ((by decide : ∀ x ∈ ({(1, 0), (1, -1)} : Finset (ℤ × ℤ)), (0, -1) ∈
          ((((baseStarBoard.erase (0, 0)).erase x).erase (-1, 0)).erase (-2, -1)).erase (-1, -1))
          b₁ hMem)
        ((by decide : ∀ x ∈ ({(1, 0), (1, -1)} : Finset (ℤ × ℤ)), (0, 1) ∈
          ((((baseStarBoard.erase (0, 0)).erase x).erase (-1, 0)).erase (-2, -1)).erase (-1, -1))
          b₁ hMem)
        (by decide) (by decide)
    · by_cases hC : b₂ = (0, -1)
      · subst hC
        have hm2 : (-1, -1) ∈ rem₂.erase (0, -1) :=
          (by decide : ∀ x ∈ ({(1, 0), (1, -1)} : Finset (ℤ × ℤ)),
            (-1, -1) ∈ (((baseStarBoard.erase (0, 0)).erase x).erase (-1, 0)).erase (0, -1))
            b₁ hMem
        refine le_trans ?_
          (baseStarGame.breakerScoreFrom_erase_insert_le_makerScoreFrom 4 hm2 _)
        exact one_le_breakerScoreFrom_of_pair baseStarGame 4 (p₁ := (-2, -1)) (p₂ := (0, 1))
          (by decide)
          ((by decide : ∀ x ∈ ({(1, 0), (1, -1)} : Finset (ℤ × ℤ)), (-2, -1) ∈
            ((((baseStarBoard.erase (0, 0)).erase x).erase (-1, 0)).erase (0, -1)).erase (-1, -1))
            b₁ hMem)
          ((by decide : ∀ x ∈ ({(1, 0), (1, -1)} : Finset (ℤ × ℤ)), (0, 1) ∈
            ((((baseStarBoard.erase (0, 0)).erase x).erase (-1, 0)).erase (0, -1)).erase (-1, -1))
            b₁ hMem)
          (by decide) (by decide)
      · have hm2 : (-1, -1) ∈ rem₂.erase b₂ :=
          Finset.mem_erase.mpr ⟨Ne.symm hA,
            (by decide : ∀ x ∈ ({(1, 0), (1, -1)} : Finset (ℤ × ℤ)),
              (-1, -1) ∈ ((baseStarBoard.erase (0, 0)).erase x).erase (-1, 0)) b₁ hMem⟩
        refine le_trans ?_
          (baseStarGame.breakerScoreFrom_erase_insert_le_makerScoreFrom 4 hm2 _)
        exact one_le_breakerScoreFrom_of_pair baseStarGame 4 (p₁ := (-2, -1)) (p₂ := (0, -1))
          (by decide)
          (Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨Ne.symm hB,
            (by decide : ∀ x ∈ ({(1, 0), (1, -1)} : Finset (ℤ × ℤ)),
              (-2, -1) ∈ ((baseStarBoard.erase (0, 0)).erase x).erase (-1, 0)) b₁ hMem⟩⟩)
          (Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨Ne.symm hC,
            (by decide : ∀ x ∈ ({(1, 0), (1, -1)} : Finset (ℤ × ℤ)),
              (0, -1) ∈ ((baseStarBoard.erase (0, 0)).erase x).erase (-1, 0)) b₁ hMem⟩⟩)
          (by decide) (by decide)

/-- Maker wins at least one full $4$-rhombus in the $13$-vertex 6-star `baseStarGame`. -/
theorem one_le_baseStarGame_score : 1 ≤ baseStarGame.score 4 := by
  rw [PositionalGame.score_def]
  have hm0 : (0, 0) ∈ baseStarGame.board := by decide
  refine le_trans ?_ (baseStarGame.breakerScoreFrom_erase_insert_le_makerScoreFrom 4 hm0 ∅)
  change 1 ≤ baseStarGame.breakerScoreFrom 4 (baseStarBoard.erase (0, 0)) {(0, 0)}
  have hne : (baseStarBoard.erase (0, 0)).Nonempty := ⟨(1, 0), by decide⟩
  rw [baseStarGame.breakerScoreFrom_of_nonempty 4 hne {(0, 0)}]
  refine Finset.le_inf' hne _ fun b hb ↦ ?_
  obtain ⟨k, _, hk⟩ := baseStarBoard_orbit b hb
  rcases hk with rfl | rfl <;> rw [baseStarGame_makerScoreFrom_rot60_iter]
  · exact baseStar_two_cases (1, 0) (Or.inl rfl)
  · exact baseStar_two_cases (1, -1) (Or.inr rfl)

/-! ### 3. Lattice $L_{13}$ Disjointness and Star Embeddings -/

private lemma baseStarBoard_zmod13_inj :
    ∀ p ∈ baseStarBoard, ∀ q ∈ baseStarBoard,
      (p.1 + 3 * p.2) % 13 = (q.1 + 3 * q.2) % 13 → p = q := by decide

private lemma baseStarBoard_bounds :
    ∀ p ∈ baseStarBoard, -2 ≤ p.1 ∧ p.1 ≤ 2 ∧ -2 ≤ p.2 ∧ p.2 ≤ 2 := by decide

private def baseStarSub : PositionalGame {p : ℤ × ℤ // p ∈ baseStarBoard} where
  board := Finset.univ
  winningSets := baseIncidentRhombi.image (fun e ↦ Finset.univ.filter (fun p ↦ p.1 ∈ e))
  winningSets_subset_board _ _ _ _ := Finset.mem_univ _

private lemma one_le_baseStarSub_score : 1 ≤ baseStarSub.score 4 := by
  let emb : {p : ℤ × ℤ // p ∈ baseStarBoard} ↪ ℤ × ℤ := Function.Embedding.subtype _
  have hMap : baseStarSub.map emb = baseStarGame := by
    ext1
    · ext x; simp [baseStarSub, baseStarGame, emb, Finset.mem_map]
    · ext e; simp only [PositionalGame.map_winningSets, baseStarSub, baseStarGame,
        Finset.mem_map, Finset.mem_image, PositionalGame.finsetEmb_apply]
      constructor
      · rintro ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩
        have hEq : (Finset.univ.filter (fun p : {p // p ∈ baseStarBoard} ↦ p.1 ∈ e₀)).map emb =
            e₀ := by
          ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
            Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
          exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨Finset.mem_biUnion.mpr ⟨e₀, he₀, hx⟩, hx⟩⟩
        rwa [hEq]
      · intro he
        refine ⟨Finset.univ.filter (fun p ↦ p.1 ∈ e), ⟨e, he, rfl⟩, ?_⟩
        ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
          Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨Finset.mem_biUnion.mpr ⟨e, he, hx⟩, hx⟩⟩
  rw [← baseStarSub.score_map emb 4, hMap]
  exact one_le_baseStarGame_score

private def torusStarEmb (R C : ℕ) (hR : 4 ≤ R) (hC : 4 ≤ C) (u : ZMod R) (v : ZMod C) :
    {p : ℤ × ℤ // p ∈ baseStarBoard} ↪ ZMod R × ZMod C where
  toFun p := torusShift R C u v p.1
  inj' p q hEq := Subtype.ext (baseIncidentRhombi_zmod_inj hR hC p.2 q.2 hEq)

private def torusStarGame (R C : ℕ) (hR : 4 ≤ R) (hC : 4 ≤ C) (u : ZMod R) (v : ZMod C) :
    PositionalGame (ZMod R × ZMod C) :=
  baseStarSub.map (torusStarEmb R C hR hC u v)

private lemma one_le_torusStarGame_score {R C : ℕ} (hR : 4 ≤ R) (hC : 4 ≤ C)
    (u : ZMod R) (v : ZMod C) : 1 ≤ (torusStarGame R C hR hC u v).score 4 := by
  dsimp only [torusStarGame]; rw [PositionalGame.score_map]; exact one_le_baseStarSub_score

private lemma torusStarGame_board {R C : ℕ} (hR : 4 ≤ R) (hC : 4 ≤ C)
    (u : ZMod R) (v : ZMod C) :
    (torusStarGame R C hR hC u v).board = baseStarBoard.image (torusShift R C u v) := by
  ext x
  simp only [torusStarGame, PositionalGame.map_board, baseStarSub, Finset.mem_map,
    Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨fun ⟨⟨p, hp⟩, h⟩ ↦ ⟨p, hp, h⟩, fun ⟨p, hp, h⟩ ↦ ⟨⟨p, hp⟩, h⟩⟩

private lemma torusStarGame_winningSets_subset {R C : ℕ} (hR : 4 ≤ R) (hC : 4 ≤ C)
    (u : ZMod R) (v : ZMod C) :
    (torusStarGame R C hR hC u v).winningSets ⊆ (toroidalRhombusGridGame R C).winningSets := by
  intro e he
  simp only [torusStarGame, PositionalGame.map_winningSets, baseStarSub, Finset.mem_map,
    Finset.mem_image, PositionalGame.finsetEmb_apply] at he
  obtain ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩ := he
  have hEq : (Finset.univ.filter (fun p : {p // p ∈ baseStarBoard} ↦ p.1 ∈ e₀)).map
      (torusStarEmb R C hR hC u v) = e₀.image (torusShift R C u v) := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, torusStarEmb,
      Finset.mem_image, Subtype.exists]
    exact ⟨fun ⟨p, _, hp, h⟩ ↦ ⟨p, hp, h⟩,
      fun ⟨p, hp, h⟩ ↦ ⟨p, Finset.mem_biUnion.mpr ⟨e₀, he₀, hp⟩, hp, h⟩⟩
  rw [hEq]
  have hR0 : 0 < R := by omega
  have hC0 : 0 < C := by omega
  have h1 : ∀ a b : ℤ, (rhombusDir1 a b).image (torusShift R C u v) ∈
      (toroidalRhombusGridGame R C).winningSets := fun a b ↦ by
    rw [torusShift_rhom1]; exact torusRhom1_mem_winningSets hR0 hC0 _ _
  have h2 : ∀ a b : ℤ, (rhombusDir2 a b).image (torusShift R C u v) ∈
      (toroidalRhombusGridGame R C).winningSets := fun a b ↦ by
    rw [torusShift_rhom2]; exact torusRhom2_mem_winningSets hR0 hC0 _ _
  have h3 : ∀ a b : ℤ, (rhombusDir3 a b).image (torusShift R C u v) ∈
      (toroidalRhombusGridGame R C).winningSets := fun a b ↦ by
    rw [torusShift_rhom3]; exact torusRhom3_mem_winningSets hR0 hC0 _ _
  rw [baseIncidentRhombi_def] at he₀
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at he₀
  rcases he₀ with ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) |
    (rfl | rfl | rfl | rfl)
  · exact h1 0 0
  · exact h1 (-1) 0
  · exact h1 0 (-1)
  · exact h1 (-1) (-1)
  · exact h2 0 0
  · exact h2 (-1) 0
  · exact h2 (-1) (-1)
  · exact h2 (-2) (-1)
  · exact h3 0 0
  · exact h3 0 (-1)
  · exact h3 (-1) (-1)
  · exact h3 (-1) (-2)

private lemma torusShift_apply (R C : ℕ) (x : ZMod R) (y : ZMod C) (p : ℤ × ℤ) :
    torusShift R C x y p = (x + p.1, y + p.2) := rfl

private lemma torusStarBoard_disj {A B : ℕ} {c₁ c₂ : ℤ × ℤ}
    (h1 : (c₁.1 + 3 * c₁.2) % 13 = 0) (h2 : (c₂.1 + 3 * c₂.2) % 13 = 0)
    (hNe : ((c₁.1 : ZMod (26 * A)), (c₁.2 : ZMod (13 * B))) ≠
      ((c₂.1 : ZMod (26 * A)), (c₂.2 : ZMod (13 * B)))) :
    Disjoint (baseStarBoard.image (torusShift (26 * A) (13 * B) c₁.1 c₁.2))
      (baseStarBoard.image (torusShift (26 * A) (13 * B) c₂.1 c₂.2)) := by
  rw [Finset.disjoint_left]; intro w hw1 hw2; apply hNe
  obtain ⟨p, hp, hwp⟩ := Finset.mem_image.mp hw1
  obtain ⟨q, hq, hwq⟩ := Finset.mem_image.mp hw2
  have hEq : torusShift (26 * A) (13 * B) (c₁.1 : ZMod (26 * A)) (c₁.2 : ZMod (13 * B)) p =
      torusShift (26 * A) (13 * B) (c₂.1 : ZMod (26 * A)) (c₂.2 : ZMod (13 * B)) q :=
    hwp.trans hwq.symm
  rw [torusShift_apply, torusShift_apply, Prod.mk.injEq] at hEq
  let π₁ : ZMod (26 * A) →+* ZMod 13 := ZMod.castHom ⟨2 * A, by ring⟩ (ZMod 13)
  let π₂ : ZMod (13 * B) →+* ZMod 13 := ZMod.castHom ⟨B, rfl⟩ (ZMod 13)
  have hMod : ((p.1 + 3 * p.2 : ℤ) : ZMod 13) = ((q.1 + 3 * q.2 : ℤ) : ZMod 13) := by
    have hX := congrArg π₁ hEq.1
    have hY := congrArg π₂ hEq.2
    rw [map_add, map_add, map_intCast, map_intCast, map_intCast, map_intCast] at hX hY
    have hSum : ((c₁.1 + 3 * c₁.2 : ℤ) : ZMod 13) + ((p.1 + 3 * p.2 : ℤ) : ZMod 13) =
        ((c₂.1 + 3 * c₂.2 : ℤ) : ZMod 13) + ((q.1 + 3 * q.2 : ℤ) : ZMod 13) := by
      calc ((c₁.1 + 3 * c₁.2 : ℤ) : ZMod 13) + ((p.1 + 3 * p.2 : ℤ) : ZMod 13)
          = ((c₁.1 : ZMod 13) + (p.1 : ZMod 13)) + 3 * ((c₁.2 : ZMod 13) + (p.2 : ZMod 13)) := by
            push_cast; ring
        _ = ((c₂.1 : ZMod 13) + (q.1 : ZMod 13)) + 3 * ((c₂.2 : ZMod 13) + (q.2 : ZMod 13)) := by
            rw [hX, hY]
        _ = ((c₂.1 + 3 * c₂.2 : ℤ) : ZMod 13) + ((q.1 + 3 * q.2 : ℤ) : ZMod 13) := by
            push_cast; ring
    have hz1 : ((c₁.1 + 3 * c₁.2 : ℤ) : ZMod 13) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mpr (Int.dvd_of_emod_eq_zero h1)
    have hz2 : ((c₂.1 + 3 * c₂.2 : ℤ) : ZMod 13) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mpr (Int.dvd_of_emod_eq_zero h2)
    rw [hz1, hz2, zero_add, zero_add] at hSum; exact hSum
  have hpq : p = q := baseStarBoard_zmod13_inj p hp q hq (by
    have hdvd : (13 : ℤ) ∣ (q.1 + 3 * q.2) - (p.1 + 3 * p.2) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 13).mp hMod
    omega)
  subst hpq
  exact Prod.ext (add_right_cancel hEq.1) (add_right_cancel hEq.2)

private lemma planarStarBoard_disj {c₁ c₂ : ℤ × ℤ}
    (h1 : (c₁.1 + 3 * c₁.2) % 13 = 0) (h2 : (c₂.1 + 3 * c₂.2) % 13 = 0) (hNe : c₁ ≠ c₂) :
    Disjoint (baseStarBoard.map (rhomShiftPt c₁.1 c₁.2))
      (baseStarBoard.map (rhomShiftPt c₂.1 c₂.2)) := by
  rw [Finset.disjoint_left]; intro w hw1 hw2; apply hNe
  obtain ⟨p, hp, hwp⟩ := Finset.mem_map.mp hw1
  obtain ⟨q, hq, hwq⟩ := Finset.mem_map.mp hw2
  have hEq : (p.1 + c₁.1, p.2 + c₁.2) = (q.1 + c₂.1, q.2 + c₂.2) := hwp.trans hwq.symm
  rw [Prod.mk.injEq] at hEq
  have hpq : p = q := baseStarBoard_zmod13_inj p hp q hq (by omega)
  subst hpq; ext <;> omega

private lemma planar_err_le_s4 (E D : ℕ) (hD : 0 < D) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ R C : ℕ, N ≤ R → N ≤ C →
      (E : ℝ) * ((R : ℝ) + C) ≤ (D : ℝ) * ε * ((rhombusGridGame R C).numWinningSets : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * (E : ℝ)) / (3 * (D : ℝ) * ε))
  refine ⟨max N 1, fun R C hR hC ↦ ?_⟩
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast le_trans (le_max_right N 1) hR
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast le_trans (le_max_right N 1) hC
  have hRN : (N : ℝ) ≤ R := by exact_mod_cast le_trans (le_max_left N 1) hR
  have hCN : (N : ℝ) ≤ C := by exact_mod_cast le_trans (le_max_left N 1) hC
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hDen : 0 < 3 * (D : ℝ) * ε := by positivity
  have h1 : 2 * (E : ℝ) ≤ (N : ℝ) * (3 * (D : ℝ) * ε) := ((div_lt_iff₀ hDen).mp hN).le
  have hER : 2 * (E : ℝ) * R ≤ 3 * (D : ℝ) * ε * R * C := by
    have : 2 * (E : ℝ) ≤ 3 * (D : ℝ) * ε * C := h1.trans (by nlinarith); nlinarith
  have hEC : 2 * (E : ℝ) * C ≤ 3 * (D : ℝ) * ε * R * C := by
    have : 2 * (E : ℝ) ≤ 3 * (D : ℝ) * ε * R := h1.trans (by nlinarith); nlinarith
  rw [rhombusGridGame_numWinningSets]; push_cast; linarith

/-! ### 4. Section 5.4, Theorem 14 (`n / 78 ≤ SC(G, 4)`) and Dual $s = 1$ on Torus and Plane -/

/-- **Section 5.4, Theorem 14 on Toroidal Rhombus Grid**:
on `toroidalRhombusGridGame (26 * A) (13 * B)` ($A, B \ge 1$, $n = 1014 A B$ rhombi),
$n \le 78 \cdot \mathrm{scoreBreakerFirst}(\mathcal{G}, 4)$,
$n \le 78 \cdot \mathrm{SC}(\mathcal{G}, 4)$, and $n / 78 \le \mathrm{SC}(\mathcal{G}, 4)$
with zero boundary error. -/
theorem thm_rhom_maker_s4_torus {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    (toroidalRhombusGridGame (26 * A) (13 * B)).numWinningSets ≤
      78 * (toroidalRhombusGridGame (26 * A) (13 * B)).scoreBreakerFirst 4 ∧
    (toroidalRhombusGridGame (26 * A) (13 * B)).numWinningSets ≤
      78 * (toroidalRhombusGridGame (26 * A) (13 * B)).score 4 ∧
    ((toroidalRhombusGridGame (26 * A) (13 * B)).numWinningSets : ℝ) / 78 ≤
      ((toroidalRhombusGridGame (26 * A) (13 * B)).score 4 : ℝ) := by
  have hR4 : 4 ≤ 26 * A := by omega
  have hC4 : 4 ≤ 13 * B := by omega
  let G := toroidalRhombusGridGame (26 * A) (13 * B)
  let I := Finset.range A ×ˢ Finset.range (13 * B)
  let c1 : ℕ × ℕ → ℤ × ℤ := fun jy ↦
    (26 * (jy.1 : ℤ) + ((13 - (3 * (jy.2 : ℤ)) % 13) % 13), (jy.2 : ℤ))
  let c2 : ℕ × ℕ → ℤ × ℤ := fun jy ↦ ((c1 jy).1 + 13, (c1 jy).2)
  have hMod1 : ∀ jy, ((c1 jy).1 + 3 * (c1 jy).2) % 13 = 0 := fun jy ↦ by dsimp [c1]; omega
  have hMod2 : ∀ jy, ((c2 jy).1 + 3 * (c2 jy).2) % 13 = 0 := fun jy ↦ by
    dsimp [c2, c1]; omega
  let star1 : ℕ × ℕ → PositionalGame (ZMod (26 * A) × ZMod (13 * B)) := fun jy ↦
    torusStarGame (26 * A) (13 * B) hR4 hC4 ((c1 jy).1 : ZMod (26 * A)) ((c1 jy).2 : ZMod (13 * B))
  let star2 : ℕ × ℕ → PositionalGame (ZMod (26 * A) × ZMod (13 * B)) := fun jy ↦
    torusStarGame (26 * A) (13 * B) hR4 hC4 ((c2 jy).1 : ZMod (26 * A)) ((c2 jy).2 : ZMod (13 * B))
  have hStarProjNe : ∀ {jy₁ jy₂ : ℕ × ℕ} (a b : ℕ),
      jy₁ ∈ I → jy₂ ∈ I → (jy₁, a) ≠ (jy₂, b) → a < 2 → b < 2 →
      (((if a = 0 then c1 jy₁ else c2 jy₁).1 : ZMod (26 * A)),
        ((if a = 0 then c1 jy₁ else c2 jy₁).2 : ZMod (13 * B))) ≠
      (((if b = 0 then c1 jy₂ else c2 jy₂).1 : ZMod (26 * A)),
        ((if b = 0 then c1 jy₂ else c2 jy₂).2 : ZMod (13 * B))) := by
    intro ⟨j₁, y₁⟩ ⟨j₂, y₂⟩ a b h1 h2 hne ha hb hEq
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at h1 h2
    rw [Prod.mk.injEq] at hEq
    have hyEq : y₁ = y₂ := by
      have hy' : (y₁ : ZMod (13 * B)) = (y₂ : ZMod (13 * B)) := by
        rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
          rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
          simpa [c1, c2] using hEq.2
      have : NeZero (13 * B) := ⟨by omega⟩
      have hv := congrArg ZMod.val hy'
      rwa [ZMod.val_natCast_of_lt h1.2, ZMod.val_natCast_of_lt h2.2] at hv
    subst hyEq
    have hr0 : 0 ≤ (13 - (3 * (y₁ : ℤ)) % 13) % 13 := by omega
    have hr13 : (13 - (3 * (y₁ : ℤ)) % 13) % 13 < 13 := Int.emod_lt_of_pos _ (by omega)
    obtain ⟨r, hrLt, hrZ⟩ :
        ∃ r : ℕ, r < 13 ∧ (r : ℤ) = (13 - (3 * (y₁ : ℤ)) % 13) % 13 :=
      ⟨((13 - (3 * (y₁ : ℤ)) % 13) % 13).toNat, by omega, Int.toNat_of_nonneg hr0⟩
    have hX : ((26 * j₁ + r + 13 * a : ℕ) : ZMod (26 * A)) =
        ((26 * j₂ + r + 13 * b : ℕ) : ZMod (26 * A)) := by
      have h1' := hEq.1
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
        rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
        (dsimp [c1, c2] at h1'; rw [← hrZ] at h1'; push_cast at h1' ⊢; simpa using h1')
    have : NeZero (26 * A) := ⟨by omega⟩
    have hv := congrArg ZMod.val hX
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    have hjEq : j₁ = j₂ := by omega
    have habEq : a = b := by omega
    exact hne (by simp [hjEq, habEq])
  have hPairDisj : ∀ jy ∈ I, Disjoint (star1 jy).board (star2 jy).board := fun jy hjy ↦ by
    rw [torusStarGame_board hR4 hC4, torusStarGame_board hR4 hC4]
    exact torusStarBoard_disj (hMod1 jy) (hMod2 jy)
      (hStarProjNe 0 1 hjy hjy (by simp) (by omega) (by omega))
  let sub : ℕ × ℕ → PositionalGame (ZMod (26 * A) × ZMod (13 * B)) := fun jy ↦
    { board := (star1 jy).board ∪ (star2 jy).board
      winningSets := (star1 jy).winningSets ∪ (star2 jy).winningSets
      winningSets_subset_board := fun e he ↦ by
        rcases Finset.mem_union.mp he with he1 | he2
        · exact ((star1 jy).winningSets_subset_board e he1).trans Finset.subset_union_left
        · exact ((star2 jy).winningSets_subset_board e he2).trans Finset.subset_union_right }
  have hBoard : ∀ jy ∈ I, (sub jy).board ⊆ G.board := fun jy _ v _ ↦
    mem_torusGridBoard (by omega) (by omega) v
  have hBoardDisj : (I : Set (ℕ × ℕ)).PairwiseDisjoint (fun jy ↦ (sub jy).board) := by
    intro jy₁ h1 jy₂ h2 hne
    rw [Finset.mem_coe] at h1 h2
    dsimp only [Function.onFun, sub]
    rw [torusStarGame_board hR4 hC4, torusStarGame_board hR4 hC4,
      torusStarGame_board hR4 hC4, torusStarGame_board hR4 hC4]
    refine Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr
        ⟨torusStarBoard_disj (hMod1 jy₁) (hMod1 jy₂)
          (hStarProjNe 0 0 h1 h2 (fun h ↦ hne (congrArg Prod.fst h)) (by omega) (by omega)),
         torusStarBoard_disj (hMod1 jy₁) (hMod2 jy₂)
          (hStarProjNe 0 1 h1 h2 (fun h ↦ hne (congrArg Prod.fst h)) (by omega) (by omega))⟩,
       Finset.disjoint_union_right.mpr
        ⟨torusStarBoard_disj (hMod2 jy₁) (hMod1 jy₂)
          (hStarProjNe 1 0 h1 h2 (fun h ↦ hne (congrArg Prod.fst h)) (by omega) (by omega)),
         torusStarBoard_disj (hMod2 jy₁) (hMod2 jy₂)
          (hStarProjNe 1 1 h1 h2 (fun h ↦ hne (congrArg Prod.fst h)) (by omega) (by omega))⟩⟩
  have hWin : ∀ jy ∈ I, (sub jy).winningSets ⊆ G.winningSets := fun jy _ ↦
    Finset.union_subset (torusStarGame_winningSets_subset hR4 hC4 _ _)
      (torusStarGame_winningSets_subset hR4 hC4 _ _)
  have hSubUnif : ∀ jy ∈ I, (sub jy).IsUniform 4 := fun jy hjy e he ↦
    toroidalRhombusGridGame_isUniform (by omega) (by omega) e (hWin jy hjy he)
  have hWinDisj : (I : Set (ℕ × ℕ)).PairwiseDisjoint (fun jy ↦ (sub jy).winningSets) :=
    pairwiseDisjoint_winningSets_of_boards I sub (by omega) hSubUnif hBoardDisj
  have hSuper := G.le_scoreBreakerFirst_of_disjoint_subgames I sub 4 hBoard hBoardDisj hWin hWinDisj
  have hSub1 : ∀ jy ∈ I, 1 ≤ (sub jy).scoreBreakerFirst 4 := fun jy hjy ↦ by
    have hMin := min_score_le_scoreBreakerFirst_of_disjoint_pair (star1 jy) (star2 jy) 4
      (hPairDisj jy hjy)
    have hs1 := one_le_torusStarGame_score hR4 hC4
      ((c1 jy).1 : ZMod (26 * A)) ((c1 jy).2 : ZMod (13 * B))
    have hs2 := one_le_torusStarGame_score hR4 hC4
      ((c2 jy).1 : ZMod (26 * A)) ((c2 jy).2 : ZMod (13 * B))
    change min (star1 jy |>.score 4) (star2 jy |>.score 4) ≤ (sub jy).scoreBreakerFirst 4 at hMin
    exact (le_min hs1 hs2).trans hMin
  have hCardI : I.card ≤ G.scoreBreakerFirst 4 :=
    le_trans (by simpa using Finset.sum_le_sum hSub1) hSuper
  have hNum : G.numWinningSets = 1014 * (A * B) := by
    change (toroidalRhombusGridGame (26 * A) (13 * B)).numWinningSets = 1014 * (A * B)
    rw [toroidalRhombusGridGame_numWinningSets (by omega) (by omega)]; ring
  have hIC : I.card = 13 * (A * B) := by
    simp [I, Finset.card_product, Finset.card_range]; ring
  have hBF : G.numWinningSets ≤ 78 * G.scoreBreakerFirst 4 := by omega
  have hSc : G.numWinningSets ≤ 78 * G.score 4 :=
    hBF.trans (Nat.mul_le_mul_left 78 (G.scoreBreakerFirst_le_score 4))
  have hR : (G.numWinningSets : ℝ) ≤ 78 * (G.score 4 : ℝ) := by exact_mod_cast hSc
  exact ⟨hBF, hSc, by linarith⟩

/-- **Section 5.4, Theorem 14 Dual Upper Bound on Toroidal Rhombus Grid**:
on `toroidalRhombusGridGame (26 * A) (13 * B)` ($A, B \ge 1$), Observation 1 duality gives
$78 \cdot \mathrm{SC}(\mathcal{G}, 1) \le 77 n$ and $\mathrm{SC}(\mathcal{G}, 1) \le 77 n / 78$. -/
theorem thm_rhom_s1_upper_torus {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    78 * (toroidalRhombusGridGame (26 * A) (13 * B)).score 1 ≤
      77 * (toroidalRhombusGridGame (26 * A) (13 * B)).numWinningSets ∧
    ((toroidalRhombusGridGame (26 * A) (13 * B)).score 1 : ℝ) ≤
      77 * ((toroidalRhombusGridGame (26 * A) (13 * B)).numWinningSets : ℝ) / 78 := by
  let G := toroidalRhombusGridGame (26 * A) (13 * B)
  have hUnif : G.IsUniform 4 := toroidalRhombusGridGame_isUniform (by omega) (by omega)
  have hDual : G.score 1 + G.scoreBreakerFirst 4 = G.numWinningSets := by
    simpa using G.obs_one_exact_duality hUnif (s := 1) (by omega)
  have hS4 := (thm_rhom_maker_s4_torus hA hB).1
  change G.numWinningSets ≤ 78 * G.scoreBreakerFirst 4 at hS4
  have hNat : 78 * G.score 1 ≤ 77 * G.numWinningSets := by omega
  have hReal : (78 : ℝ) * (G.score 1 : ℝ) ≤ 77 * (G.numWinningSets : ℝ) := by
    exact_mod_cast hNat
  exact ⟨hNat, by linarith⟩

/-- **Section 5.4, Theorem 14 on Finite Planar Rhombus Grid**:
for all $R, C \in \mathbb{N}$,
$n \le 78 \cdot \mathrm{scoreBreakerFirst}(\mathcal{G}_\lozenge, 4) + 81 (R + C)$ and
$n \le 78 \cdot \mathrm{SC}(\mathcal{G}_\lozenge, 4) + 81 (R + C)$. -/
theorem thm_rhom_maker_s4_planar (R C : ℕ) :
    (rhombusGridGame R C).numWinningSets ≤
      78 * (rhombusGridGame R C).scoreBreakerFirst 4 + 81 * (R + C) ∧
    (rhombusGridGame R C).numWinningSets ≤
      78 * (rhombusGridGame R C).score 4 + 81 * (R + C) := by
  have hMain : (rhombusGridGame R C).numWinningSets ≤
      78 * (rhombusGridGame R C).scoreBreakerFirst 4 + 81 * (R + C) := by
    rw [rhombusGridGame_numWinningSets]
    by_cases hRC : R < 28 ∨ C < 3
    · rcases hRC with hR | hC <;> nlinarith
    push Not at hRC; obtain ⟨hR28, hC3⟩ := hRC
    let q := (R - 2) / 26; let p := C - 2
    let I := Finset.range q ×ˢ Finset.range p
    let c1 : ℕ × ℕ → ℤ × ℤ := fun jy ↦
      (26 * (jy.1 : ℤ) + 2 + ((13 - (2 + 3 * ((jy.2 : ℤ) + 2)) % 13) % 13), (jy.2 : ℤ) + 2)
    let c2 : ℕ × ℕ → ℤ × ℤ := fun jy ↦ ((c1 jy).1 + 13, (c1 jy).2)
    have hMod1 : ∀ jy, ((c1 jy).1 + 3 * (c1 jy).2) % 13 = 0 := fun jy ↦ by dsimp [c1]; omega
    have hMod2 : ∀ jy, ((c2 jy).1 + 3 * (c2 jy).2) % 13 = 0 := fun jy ↦ by
      dsimp [c2, c1]; omega
    have hBnd1 : ∀ jy ∈ I, 2 ≤ (c1 jy).1 ∧ (c1 jy).1 < R ∧ 2 ≤ (c1 jy).2 ∧ (c1 jy).2 < C :=
      fun ⟨j, y⟩ hjy ↦ by
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hjy
        have hqLe : 26 * q ≤ R - 2 := Nat.mul_div_le (R - 2) 26
        dsimp [c1, p] at hjy ⊢; omega
    have hBnd2 : ∀ jy ∈ I, 2 ≤ (c2 jy).1 ∧ (c2 jy).1 < R ∧ 2 ≤ (c2 jy).2 ∧ (c2 jy).2 < C :=
      fun ⟨j, y⟩ hjy ↦ by
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hjy
        have hqLe : 26 * q ≤ R - 2 := Nat.mul_div_le (R - 2) 26
        dsimp [c2, c1, p] at hjy ⊢; omega
    let star1 : ℕ × ℕ → PositionalGame (ℤ × ℤ) := fun jy ↦
      baseStarGame.map (rhomShiftPt (c1 jy).1 (c1 jy).2)
    let star2 : ℕ × ℕ → PositionalGame (ℤ × ℤ) := fun jy ↦
      baseStarGame.map (rhomShiftPt (c2 jy).1 (c2 jy).2)
    have hCenterNe : ∀ {jy₁ jy₂ : ℕ × ℕ} (a b : ℕ), (jy₁, a) ≠ (jy₂, b) → a < 2 → b < 2 →
        (if a = 0 then c1 jy₁ else c2 jy₁) ≠ (if b = 0 then c1 jy₂ else c2 jy₂) := by
      intro ⟨j₁, y₁⟩ ⟨j₂, y₂⟩ a b hne ha hb hEq
      rw [Prod.mk.injEq] at hEq
      have hy : y₁ = y₂ := by
        rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
          rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
          (dsimp [c1, c2] at hEq; omega)
      subst hy
      obtain ⟨off, hoff⟩ :
          ∃ off : ℤ, off = (13 - (2 + 3 * ((y₁ : ℤ) + 2)) % 13) % 13 := ⟨_, rfl⟩
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
        rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · dsimp [c1] at hEq; rw [← hoff] at hEq
        have hj : j₁ = j₂ := by omega
        exact hne (by simp [hj])
      · dsimp [c1, c2] at hEq; rw [← hoff] at hEq; omega
      · dsimp [c1, c2] at hEq; rw [← hoff] at hEq; omega
      · dsimp [c1, c2] at hEq; rw [← hoff] at hEq
        have hj : j₁ = j₂ := by omega
        exact hne (by simp [hj])
    have hStarBoard : ∀ c : ℤ × ℤ,
        (baseStarGame.map (rhomShiftPt c.1 c.2)).board = baseStarBoard.map (rhomShiftPt c.1 c.2) :=
      fun _ ↦ rfl
    have hStarBoardSub : ∀ c : ℤ × ℤ, 2 ≤ c.1 → c.1 < R → 2 ≤ c.2 → c.2 < C →
        baseStarBoard.map (rhomShiftPt c.1 c.2) ⊆ (rhombusGridGame R C).board := by
      intro c hx2 hxR hy2 hyC v hv
      obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_map.mp hv
      have hpB := baseStarBoard_bounds p₀ hp₀
      have hApp : rhomShiftPt c.1 c.2 p₀ = (p₀.1 + c.1, p₀.2 + c.2) := rfl
      rw [mem_rhombusGridBoard, hApp]; omega
    have hStarWinSub : ∀ c : ℤ × ℤ, 2 ≤ c.1 → c.1 < R → 2 ≤ c.2 → c.2 < C →
        (baseStarGame.map (rhomShiftPt c.1 c.2)).winningSets ⊆
          (rhombusGridGame R C).winningSets := by
      intro c hx2 hxR hy2 hyC e he
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he
      rw [PositionalGame.finsetEmb_apply]
      have hApp : ∀ x y : ℤ, rhomShiftPt c.1 c.2 (x, y) = (x + c.1, y + c.2) := fun _ _ ↦ rfl
      have hS1 : ∀ a b : ℤ, (rhombusDir1 a b).map (rhomShiftPt c.1 c.2) =
          rhombusDir1 (a + c.1) (b + c.2) := fun a b ↦ by
        rw [Finset.map_eq_image]
        simp only [rhombusDir1_def, Finset.image_insert, Finset.image_singleton,
          hApp, add_right_comm]
      have hS2 : ∀ a b : ℤ, (rhombusDir2 a b).map (rhomShiftPt c.1 c.2) =
          rhombusDir2 (a + c.1) (b + c.2) := fun a b ↦ by
        rw [Finset.map_eq_image]
        simp only [rhombusDir2_def, Finset.image_insert, Finset.image_singleton,
          hApp, add_right_comm]
      have hS3 : ∀ a b : ℤ, (rhombusDir3 a b).map (rhomShiftPt c.1 c.2) =
          rhombusDir3 (a + c.1) (b + c.2) := fun a b ↦ by
        rw [Finset.map_eq_image]
        simp only [rhombusDir3_def, Finset.image_insert, Finset.image_singleton,
          hApp, add_right_comm]
      rw [baseStarGame_winningSets_def, baseIncidentRhombi_def] at he₀
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at he₀
      rcases he₀ with ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) |
        (rfl | rfl | rfl | rfl)
      · rw [hS1]; exact rhombusDir1_mem_winningSets (by omega) (by omega) (by omega) (by omega)
      · rw [hS1]; exact rhombusDir1_mem_winningSets (by omega) (by omega) (by omega) (by omega)
      · rw [hS1]; exact rhombusDir1_mem_winningSets (by omega) (by omega) (by omega) (by omega)
      · rw [hS1]; exact rhombusDir1_mem_winningSets (by omega) (by omega) (by omega) (by omega)
      · rw [hS2]; exact rhombusDir2_mem_winningSets (by omega) (by omega) (by omega) (by omega)
      · rw [hS2]; exact rhombusDir2_mem_winningSets (by omega) (by omega) (by omega) (by omega)
      · rw [hS2]; exact rhombusDir2_mem_winningSets (by omega) (by omega) (by omega) (by omega)
      · rw [hS2]; exact rhombusDir2_mem_winningSets (by omega) (by omega) (by omega) (by omega)
      · rw [hS3]; exact rhombusDir3_mem_winningSets (by omega) (by omega) (by omega) (by omega)
      · rw [hS3]; exact rhombusDir3_mem_winningSets (by omega) (by omega) (by omega) (by omega)
      · rw [hS3]; exact rhombusDir3_mem_winningSets (by omega) (by omega) (by omega) (by omega)
      · rw [hS3]; exact rhombusDir3_mem_winningSets (by omega) (by omega) (by omega) (by omega)
    have hPairDisj : ∀ jy ∈ I, Disjoint (star1 jy).board (star2 jy).board := fun jy _ ↦ by
      rw [hStarBoard, hStarBoard]
      exact planarStarBoard_disj (hMod1 jy) (hMod2 jy)
        (hCenterNe 0 1 (by simp) (by omega) (by omega))
    let sub : ℕ × ℕ → PositionalGame (ℤ × ℤ) := fun jy ↦
      { board := (star1 jy).board ∪ (star2 jy).board
        winningSets := (star1 jy).winningSets ∪ (star2 jy).winningSets
        winningSets_subset_board := fun e he ↦ by
          rcases Finset.mem_union.mp he with he1 | he2
          · exact ((star1 jy).winningSets_subset_board e he1).trans Finset.subset_union_left
          · exact ((star2 jy).winningSets_subset_board e he2).trans Finset.subset_union_right }
    have hBoard : ∀ jy ∈ I, (sub jy).board ⊆ (rhombusGridGame R C).board := fun jy hjy ↦ by
      obtain ⟨h1a, h1b, h1c, h1d⟩ := hBnd1 jy hjy
      obtain ⟨h2a, h2b, h2c, h2d⟩ := hBnd2 jy hjy
      exact Finset.union_subset (hStarBoardSub _ h1a h1b h1c h1d)
        (hStarBoardSub _ h2a h2b h2c h2d)
    have hBoardDisj : (I : Set (ℕ × ℕ)).PairwiseDisjoint (fun jy ↦ (sub jy).board) := by
      intro jy₁ _ jy₂ _ hne
      dsimp only [Function.onFun, sub]
      rw [hStarBoard, hStarBoard, hStarBoard, hStarBoard]
      refine Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr
          ⟨planarStarBoard_disj (hMod1 jy₁) (hMod1 jy₂)
            (hCenterNe 0 0 (fun h ↦ hne (congrArg Prod.fst h)) (by omega) (by omega)),
           planarStarBoard_disj (hMod1 jy₁) (hMod2 jy₂)
            (hCenterNe 0 1 (fun h ↦ hne (congrArg Prod.fst h)) (by omega) (by omega))⟩,
         Finset.disjoint_union_right.mpr
          ⟨planarStarBoard_disj (hMod2 jy₁) (hMod1 jy₂)
            (hCenterNe 1 0 (fun h ↦ hne (congrArg Prod.fst h)) (by omega) (by omega)),
           planarStarBoard_disj (hMod2 jy₁) (hMod2 jy₂)
            (hCenterNe 1 1 (fun h ↦ hne (congrArg Prod.fst h)) (by omega) (by omega))⟩⟩
    have hWin : ∀ jy ∈ I, (sub jy).winningSets ⊆ (rhombusGridGame R C).winningSets :=
      fun jy hjy ↦ by
        obtain ⟨h1a, h1b, h1c, h1d⟩ := hBnd1 jy hjy
        obtain ⟨h2a, h2b, h2c, h2d⟩ := hBnd2 jy hjy
        exact Finset.union_subset (hStarWinSub _ h1a h1b h1c h1d) (hStarWinSub _ h2a h2b h2c h2d)
    have hSubUnif : ∀ jy ∈ I, (sub jy).IsUniform 4 := fun jy hjy e he ↦
      rhombusGridGame_isUniform R C e (hWin jy hjy he)
    have hWinDisj : (I : Set (ℕ × ℕ)).PairwiseDisjoint (fun jy ↦ (sub jy).winningSets) :=
      pairwiseDisjoint_winningSets_of_boards I sub (by omega) hSubUnif hBoardDisj
    have hSuper := (rhombusGridGame R C).le_scoreBreakerFirst_of_disjoint_subgames
      I sub 4 hBoard hBoardDisj hWin hWinDisj
    have hSub1 : ∀ jy ∈ I, 1 ≤ (sub jy).scoreBreakerFirst 4 := fun jy hjy ↦ by
      have hMin := min_score_le_scoreBreakerFirst_of_disjoint_pair (star1 jy) (star2 jy) 4
        (hPairDisj jy hjy)
      have hs1 : 1 ≤ (star1 jy).score 4 := by
        dsimp [star1]; rw [PositionalGame.score_map]; exact one_le_baseStarGame_score
      have hs2 : 1 ≤ (star2 jy).score 4 := by
        dsimp [star2]; rw [PositionalGame.score_map]; exact one_le_baseStarGame_score
      exact (le_min hs1 hs2).trans hMin
    have hCardI : q * p ≤ (rhombusGridGame R C).scoreBreakerFirst 4 := by
      have hSum := le_trans (by simpa using Finset.sum_le_sum hSub1) hSuper
      simpa [I, Finset.card_product, Finset.card_range] using hSum
    have hr : R ≤ 26 * q + 27 := by dsimp [q]; omega
    have hc : C = p + 2 := by dsimp [p]; omega
    have hqLe : 26 * q ≤ R - 2 := by dsimp [q]; omega
    have hProd := Nat.mul_le_mul hr hc.le
    zify [show 2 ≤ R by omega, show 2 ≤ C by omega] at hProd hqLe ⊢
    nlinarith
  exact ⟨hMain, hMain.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left 78 ((rhombusGridGame R C).scoreBreakerFirst_le_score 4)) _)⟩

/-- **Section 5.4, Theorem 14 Dual Upper Bound on Finite Planar Rhombus Grid**:
for all $R, C \in \mathbb{N}$,
$78 \cdot \mathrm{SC}(\mathcal{G}_\lozenge, 1) \le 77 n + 81 (R + C)$. -/
theorem thm_rhom_s1_upper_planar (R C : ℕ) :
    78 * (rhombusGridGame R C).score 1 ≤
      77 * (rhombusGridGame R C).numWinningSets + 81 * (R + C) := by
  have hUnif : (rhombusGridGame R C).IsUniform 4 := rhombusGridGame_isUniform R C
  have hDual : (rhombusGridGame R C).score 1 + (rhombusGridGame R C).scoreBreakerFirst 4 =
      (rhombusGridGame R C).numWinningSets := by
    simpa using (rhombusGridGame R C).obs_one_exact_duality hUnif (s := 1) (by omega)
  have hS4 := (thm_rhom_maker_s4_planar R C).1
  omega

/-- Asymptotic $o(n)$ form of **Theorem 14** and its dual $s = 1$ bound on finite planar rhombus
grids: for every $\varepsilon > 0$ and sufficiently large $R, C$,
$(1/78 - \varepsilon) n \le \mathrm{SC}(\mathcal{G}_\lozenge, 4)$ and
$\mathrm{SC}(\mathcal{G}_\lozenge, 1) \le (77/78 + \varepsilon) n$. -/
theorem thm_rhom_s4_s1_planar_asymp :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ R C : ℕ, N ≤ R → N ≤ C →
      (1 / 78 - ε) * ((rhombusGridGame R C).numWinningSets : ℝ) ≤
        ((rhombusGridGame R C).score 4 : ℝ) ∧
      ((rhombusGridGame R C).score 1 : ℝ) ≤
        (77 / 78 + ε) * ((rhombusGridGame R C).numWinningSets : ℝ) := by
  intro ε hε
  obtain ⟨N, hN⟩ := planar_err_le_s4 81 78 (by omega) hε
  refine ⟨N, fun R C hR hC ↦ ?_⟩
  have hErr := hN R C hR hC
  have hS : ((rhombusGridGame R C).numWinningSets : ℝ) ≤
      ((78 * (rhombusGridGame R C).score 4 + 81 * (R + C) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (thm_rhom_maker_s4_planar R C).2
  have hD : ((78 * (rhombusGridGame R C).score 1 : ℕ) : ℝ) ≤
      ((77 * (rhombusGridGame R C).numWinningSets + 81 * (R + C) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (thm_rhom_s1_upper_planar R C)
  push_cast at hS hD hErr; exact ⟨by linarith, by linarith⟩

/-! ### 5. Table 2 Instantiation on Toroidal Rhombus Grids -/

/-- **Table 2 Instantiation on Toroidal Rhombus Grid**:
for $R, C \ge 4$, `toroidalRhombusGridGame R C` ($k = 4$, $12$-regular, true maximum codegree
$q = 5$) satisfies the pairing LP upper bounds $95/96$ ($s = 1$), $157/192$ ($s = 2$),
$5/16$ ($s = 3$), and $1/16$ ($s = 4$). -/
theorem toroidalRhombusGridGame_table2 {R C : ℕ} (hR : 4 ≤ R) (hC : 4 ≤ C) :
    ((toroidalRhombusGridGame R C).pairingScore 1 : ℝ) ≤
      (95 / 96 : ℝ) * ((toroidalRhombusGridGame R C).numWinningSets : ℝ) ∧
    ((toroidalRhombusGridGame R C).pairingScore 2 : ℝ) ≤
      (157 / 192 : ℝ) * ((toroidalRhombusGridGame R C).numWinningSets : ℝ) ∧
    ((toroidalRhombusGridGame R C).pairingScore 3 : ℝ) ≤
      (5 / 16 : ℝ) * ((toroidalRhombusGridGame R C).numWinningSets : ℝ) ∧
    ((toroidalRhombusGridGame R C).pairingScore 4 : ℝ) ≤
      (1 / 16 : ℝ) * ((toroidalRhombusGridGame R C).numWinningSets : ℝ) :=
  let G := toroidalRhombusGridGame R C
  have hU := toroidalRhombusGridGame_isUniform (by omega) (by omega)
  have hReg := toroidalRhombusGridGame_isRegular (by omega) (by omega)
  have hCod := toroidalRhombusGridGame_hasMaxCodegree_five hR hC
  ⟨G.table2_rhombus_q5_s1 hU hReg hCod, G.table2_rhombus_q5_s2 hU hReg hCod,
   G.table2_rhombus_s3 hU hReg hCod, G.table2_rhombus_s4 hU hReg hCod⟩

end Papers.arxiv_2603_05007
