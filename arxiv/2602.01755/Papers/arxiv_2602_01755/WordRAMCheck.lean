module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis M. B. Varona, "A polynomial-time
   algorithm for recognizing high-bandwidth graphs", arXiv:2602.01755,
   https://arxiv.org/abs/2602.01755. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.BoundedExec
public import CslibFrontier.Computability.WordRAM.ListOutput
public import Papers.arxiv_2602_01755.Algorithm
public import Papers.arxiv_2602_01755.WordRAMCheckSort

import CslibFrontier.Algorithms.Lean.Query.BinarySearch
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Word-RAM Hall Binary Search and Layout Construction (`arXiv:2602.01755`)

Formalizes Stages 3 and 4 of the inner per-left-partial-layout check in **Algorithm 1**
(`algorithm:1`, lines 16–24, `main.tex:436-455`) and **Proposition 4.1** (`main.tex:373-393`):
verifying all Hall conditions `|A_j| ≥ n - k - j - 1` via binary search on `blockedArr[0..k]`
(`hallBinarySearchCode`), constructing the full witness layout `π` from `L ++ blockedArr`
(`buildLayoutCode`), and combining all four stages in `checkAndBuildCode`.

## Main definitions

* `Papers.arxiv_2602_01755.hallBinarySearchCode`, `buildLayoutCode`, `checkAndBuildCode`:
  Word-RAM subroutines for Hall verification, layout construction, and the full per-`L` check.

## Main results

* `Papers.arxiv_2602_01755.checkAndBuildCode_execBounded`: executes in `≤ 100 * n²` instructions
  with all memory accesses `< L_mem`, preserves registers `0..11` and `28..31` and memory outside
  the scratch/output region, sets `rV = 1` iff `L` satisfies all Hall conditions of Theorem 3.2,
  and on `rV = 1` writes a verified layout `π` with `layoutBandwidth g.graph π ≤ k` into `outBase`.
-/

public section

namespace Papers.arxiv_2602_01755

open Cslib.WordRAM AGReg Cslib.Algorithms.Lean

/-! ### Stage 3: Binary-Search Verification of All Hall Conditions -/

/-- Binary-search loop on `[rHead, rTail)` finding the first index `t` with
`bMap[bArr[t]] ≥ rLvlEnd` (where `rLvlEnd = j + 1`). -/
def bsearchLoopCode : Code .standard 32 :=
  .loop (.lt rHead rTail)
    (.seq (ram[ rU ← rHead + rTail; rU ← rU / rTwo; rAddr ← rAlpha + rU ])
      (.seq (ram[ rW ← *rAddr ])
        (.seq (ram[ rAddr ← rAuxB + rW ])
          (.seq (ram[ rTmp ← *rAddr ])
            (ram[ if rTmp < rLvlEnd then [ rHead ← rU + rOne ] else [ rTail ← rU ] ])))))

/-- One iteration of the Hall-condition check for index `j = rStamp`. -/
def hallIterCode : Code .standard 32 :=
  .seq (ram[ rHead ← #0; rTail ← rDepth; rLvlEnd ← rStamp + rOne ])
    (.seq bsearchLoopCode
      (ram[
        rAlphaV ← rDepth - rHead;
        rGammaV ← rD - rStamp;
        if rAlphaV < rGammaV then [ rV ← rZero ] else [ rTmp ← rZero ];
        rStamp ← rStamp + rOne
      ]))

/-- Full Stage 3 code setting `rV := 1` iff `|A_j| ≥ n - k - j - 1` for all `0 ≤ j < d`. -/
def hallBinarySearchCode : Code .standard 32 :=
  .seq (ram[ rV ← #1; rDepth ← rK + rOne; rStamp ← #0 ])
    (.loop (.lt rStamp rD) hallIterCode)

/-! ### Stage 4: Full Layout Construction into `outBase` (`Proposition 4.1`) -/

/-- Writes length header `n + 1` and affirmative flag `1` at `rOutBase`, setting
`rHead := outBase + 2`. -/
def buildLayoutHeaderCode : Code .standard 32 :=
  .seq (ram[ rTmp ← rN + rOne ])
    (.seq (ram[ *rOutBase ← rTmp ])
      (.seq (ram[ rAddr ← rOutBase + rOne ])
        (.seq (ram[ *rAddr ← rOne ]) (ram[ rHead ← rOutBase + rTwo ]))))

/-- Places left partial layout entries `π(L[i]) := i` for `i = 0 .. d - 1`. -/
def buildLayoutLeftCode : Code .standard 32 :=
  .seq (ram[ rStamp ← #0 ])
    (.loop (.lt rStamp rD)
      (.seq (ram[ rAddr ← rVisBase + rStamp ])
        (.seq (ram[ rU ← *rAddr ])
          (.seq (ram[ rAddr ← rHead + rU ])
            (.seq (ram[ *rAddr ← rStamp ]) (ram[ rStamp ← rStamp + rOne ]))))))

/-- Places remaining entries `π(bArr[t]) := d + t` for `t = 0 .. k` (`rDepth = k + 1`). -/
def buildLayoutRightCode : Code .standard 32 :=
  .seq (ram[ rStamp ← #0 ])
    (.loop (.lt rStamp rDepth)
      (.seq (ram[ rAddr ← rAlpha + rStamp ])
        (.seq (ram[ rU ← *rAddr ])
          (.seq (ram[ rW ← rD + rStamp; rAddr ← rHead + rU ])
            (.seq (ram[ *rAddr ← rW ]) (ram[ rStamp ← rStamp + rOne ]))))))

/-- Conditional Stage 4: constructs full layout `[1, π(0), ..., π(n - 1)]` at `rOutBase` when
`rV = 1`. -/
def buildLayoutCode : Code .standard 32 :=
  .branch (.eq rV rOne)
    (.seq buildLayoutHeaderCode (.seq buildLayoutLeftCode buildLayoutRightCode))
    (ram[ rTmp ← rZero ])

/-- Full per-left-partial-layout feasibility check and layout construction subroutine. -/
def checkAndBuildCode : Code .standard 32 :=
  .seq fillBMapCode (.seq countingSortCode (.seq hallBinarySearchCode buildLayoutCode))


/-! ### Stage 3: Binary-Search Hall Check Proof -/

private lemma hallBinarySearchCode_execBounded {w L_mem offBase arcBase outBase lBase usedBase
    bMapBase : ℕ} {g : CSRGraph} {k : ℕ} [DecidableRel g.graph.Adj]
    {L : LeftPartialLayout (Fin g.n) k} {arr : List (Fin g.n)} (x : Data 32)
    (hlay : CheckMemLayout g k offBase arcBase outBase lBase usedBase bMapBase L_mem)
    (hreg : CheckRegs g k offBase arcBase outBase lBase usedBase bMapBase x)
    (hAlpha : x.regs rAlpha = bMapBase + g.n)
    (hbMap : ∀ v : Fin g.n, x.mem (bMapBase + v.val) = blockedVal g.graph k L v)
    (harr : IsBlockedArr g.graph k L arr)
    (harrMem : ∀ t (ht : t < arr.length), x.mem (bMapBase + g.n + t) = (arr[t]'ht).val)
    (hfit : Fits w L_mem) :
    ∃ y, ExecBounded w L_mem hallBinarySearchCode x y (15 * g.n * g.n + 25 * g.n + 10) ∧
      (∀ i : Fin 32, i.val < 13 ∨ 28 ≤ i.val → y.regs i = x.regs i) ∧
      y.regs rDepth = k + 1 ∧ y.mem = x.mem ∧
      (y.regs rV = 0 ∨ y.regs rV = 1) ∧
      (y.regs rV = 1 ↔ ∀ j : Fin (Fintype.card (Fin g.n) - k - 1),
        g.n - k - j.val - 1 ≤ (candidateSet g.graph k L j).card) := by
  have hk_hi := hlay.hk_hi
  have harr_len : arr.length = k + 1 := harr.length_eq (by simp; omega)
  have hbmL := hlay.hBMapL
  have h2n_fit : Fits w (2 * g.n) := hfit.of_le (by omega)
  -- Inner binary search lemma matching `Cslib.Algorithms.Lean.lowerBound`
  have hbsearch : ∀ (j : ℕ) (hj : j < g.n - k - 1),
      let pred : ℕ → Bool := fun t ↦ match arr[t]? with
        | some v => decide (blockedVal g.graph k L v ≤ j)
        | none => false
      ∀ (rem lo hi : ℕ) (_ : hi - lo ≤ rem) (_ : lo ≤ hi) (_ : hi ≤ k + 1) (z : Data 32),
        CheckRegs g k offBase arcBase outBase lBase usedBase bMapBase z →
        z.regs rAlpha = bMapBase + g.n → z.regs rHead = lo → z.regs rTail = hi →
        z.regs rLvlEnd = j + 1 → z.mem = x.mem →
        ∃ y, ExecBounded w L_mem bsearchLoopCode z y (14 * rem + 2) ∧
          (∀ i : Fin 32, i ≠ rHead ∧ i ≠ rTail ∧ i ≠ rU ∧ i ≠ rW ∧ i ≠ rAddr ∧ i ≠ rTmp →
            y.regs i = z.regs i) ∧
          y.regs rHead = lowerBound pred lo hi ∧ y.mem = x.mem := by
    intro j hj pred rem
    induction rem with
    | zero =>
      intro lo hi hle hlo _ z _ _ hzH hzT _ hzm
      have heq : hi ≤ lo := by omega
      have hnot : ¬ Cond.Holds (.lt rHead rTail) z := by simp only [Cond.holds_lt, hzH, hzT]; omega
      exact ⟨z, ExecBounded.loop_exit hnot, fun _ _ ↦ rfl,
        by rw [hzH, lowerBound_of_le pred heq], hzm⟩
    | succ rem ih =>
      intro lo hi hle hlo hhi z hzcr hzA hzH hzT hzL hzm
      by_cases hlt : lo < hi
      · have hcond : Cond.Holds (.lt rHead rTail) z := by
          simp only [Cond.holds_lt, hzH, hzT]; exact hlt
        set mid := (lo + hi) / 2
        have hmid_lt : mid < arr.length := by omega
        have hmid_lo : lo ≤ mid := by omega
        have hmid_hi : mid < hi := by omega
        set z1 := ((z.set rU (lo + hi)).set rU mid).set rAddr (bMapBase + g.n + mid)
        have hp1 : ExecBounded w L_mem
            (ram[ rU ← rHead + rTail; rU ← rU / rTwo; rAddr ← rAlpha + rU ] : Code .standard 32)
            z z1 3 := by
          refine ExecBounded.of_execWithin_regOnly (by decide) (WP.execWithin ?_)
          have hf1 : Fits w (lo + hi) := h2n_fit.of_le (by omega)
          have hf2 : Fits w ((lo + hi) / 2) := h2n_fit.of_le (by omega)
          have hf3 : Fits w (bMapBase + g.n + (lo + hi) / 2) := hfit.of_le (by omega)
          wram_exec [hzH, hzT, hzcr.hTwo, hzA, hf1, hf2, hf3]; rfl
        have hp2 := execBounded_load (w := w) (L := L_mem) (d := rW) (a := rAddr) (x := z1)
          (by wram_simp [z1])
          (show z1.mem (bMapBase + g.n + mid) = (arr[mid]'hmid_lt).val by
            change z.mem _ = _; rw [hzm]; exact harrMem mid hmid_lt)
          (by omega)
        set z2 := z1.set rW (arr[mid]'hmid_lt).val
        have hp3 := execBounded_add (w := w) (L := L_mem) (d := rAddr) (i := rAuxB) (j := rW)
          (x := z2) (by wram_simp [z2, z1, hzcr.hBMap]; rfl) (by wram_simp [z2]; rfl)
          (hfit.of_le (by have := (arr[mid]'hmid_lt).isLt; omega))
        set z3 := z2.set rAddr (bMapBase + (arr[mid]'hmid_lt).val)
        set bv := blockedVal g.graph k L (arr[mid]'hmid_lt)
        have hp4 := execBounded_load (w := w) (L := L_mem) (d := rTmp) (a := rAddr) (x := z3)
          (by wram_simp [z3])
          (show z3.mem (bMapBase + (arr[mid]'hmid_lt).val) = bv by
            change z.mem _ = _; rw [hzm]; exact hbMap (arr[mid]'hmid_lt))
          (by have := (arr[mid]'hmid_lt).isLt; omega)
        set z4 := z3.set rTmp bv
        have hlb_unfold : lowerBound pred lo hi =
            if bv < j + 1 then lowerBound pred (mid + 1) hi else lowerBound pred lo mid := by
          rw [lowerBound]; simp only [hlt, ↓reduceDIte]
          have hpm : pred mid = decide (bv ≤ j) := by
            simp [pred, List.getElem?_eq_getElem hmid_lt, bv]
          rw [show (lo + hi) / 2 = mid from rfl, hpm]
          by_cases hbv : bv ≤ j
          · simp [hbv, show bv < j + 1 by omega]
          · simp [hbv, show ¬ bv < j + 1 by omega]
        by_cases hbv : bv < j + 1
        · have hbr_c : Cond.Holds (.lt rTmp rLvlEnd) z4 := by
            simp only [Cond.holds_lt]; wram_simp [z4, z3, z2, z1, hzL]; exact hbv
          have hp5 : ExecBounded w L_mem
              (ram[ if rTmp < rLvlEnd then [ rHead ← rU + rOne ] else [ rTail ← rU ] ] :
                Code .standard 32) z4 (z4.set rHead (mid + 1)) 2 :=
            ExecBounded.branch_pos hbr_c (execBounded_add (w := w) (L := L_mem) (d := rHead)
              (i := rU) (j := rOne) (x := z4) (by wram_simp [z4, z3, z2, z1])
              (by wram_simp [z4, z3, z2, z1, hzcr.hOne]) (hfit.of_le (by omega)))
          set z5 := z4.set rHead (mid + 1)
          have hz5_pres : ∀ i : Fin 32,
              i ≠ rHead ∧ i ≠ rTail ∧ i ≠ rU ∧ i ≠ rW ∧ i ≠ rAddr ∧ i ≠ rTmp →
              z5.regs i = z.regs i := by
            intro i ⟨h1, _, h3, h4, h5, h6⟩
            simp [z5, z4, z3, z2, z1, Data.set_regs, Function.update_of_ne h1,
              Function.update_of_ne h6, Function.update_of_ne h5, Function.update_of_ne h4,
              Function.update_of_ne h3]
          obtain ⟨y, hrest, hyr, hyH, hym⟩ :=
            ih (mid + 1) hi (by omega) (by omega) hhi z5
              (checkRegs_of_pres hzcr fun i hi' ↦ hz5_pres i (by
                rcases hi' with h | h <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                  intro heq <;> subst heq <;> simp at h))
              (hz5_pres rAlpha (by decide) |>.trans hzA) (by wram_simp [z5])
              (by wram_simp [z5, z4, z3, z2, z1, hzT])
              (hz5_pres rLvlEnd (by decide) |>.trans hzL) hzm
          have hbody := hp1.seq (hp2.seq (hp3.seq (hp4.seq hp5)))
          refine ⟨y, (ExecBounded.loop_iter hcond hbody hrest).mono (by omega),
            fun i hi' ↦ (hyr i hi').trans (hz5_pres i hi'),
            by simpa [hlb_unfold, hbv] using hyH, hym⟩
        · have hbr_c : ¬ Cond.Holds (.lt rTmp rLvlEnd) z4 := by
            simp only [Cond.holds_lt]; wram_simp [z4, z3, z2, z1, hzL]; exact hbv
          have hp5 : ExecBounded w L_mem
              (ram[ if rTmp < rLvlEnd then [ rHead ← rU + rOne ] else [ rTail ← rU ] ] :
                Code .standard 32) z4 (z4.set rTail mid) 3 :=
            ExecBounded.branch_neg hbr_c (execBounded_copy (w := w) (L := L_mem) (d := rTail)
              (s := rU) (x := z4) (by wram_simp [z4, z3, z2, z1]))
          set z5 := z4.set rTail mid
          have hz5_pres : ∀ i : Fin 32,
              i ≠ rHead ∧ i ≠ rTail ∧ i ≠ rU ∧ i ≠ rW ∧ i ≠ rAddr ∧ i ≠ rTmp →
              z5.regs i = z.regs i := by
            intro i ⟨_, h2, h3, h4, h5, h6⟩
            simp [z5, z4, z3, z2, z1, Data.set_regs, Function.update_of_ne h2,
              Function.update_of_ne h6, Function.update_of_ne h5, Function.update_of_ne h4,
              Function.update_of_ne h3]
          obtain ⟨y, hrest, hyr, hyH, hym⟩ :=
            ih lo mid (by omega) hmid_lo (by omega) z5
              (checkRegs_of_pres hzcr fun i hi' ↦ hz5_pres i (by
                rcases hi' with h | h <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                  intro heq <;> subst heq <;> simp at h))
              (hz5_pres rAlpha (by decide) |>.trans hzA)
              (by wram_simp [z5, z4, z3, z2, z1, hzH]) (by wram_simp [z5])
              (hz5_pres rLvlEnd (by decide) |>.trans hzL) hzm
          have hbody := hp1.seq (hp2.seq (hp3.seq (hp4.seq hp5)))
          refine ⟨y, (ExecBounded.loop_iter hcond hbody hrest).mono (by omega),
            fun i hi' ↦ (hyr i hi').trans (hz5_pres i hi'),
            by simpa [hlb_unfold, hbv] using hyH, hym⟩
      · have heq : hi ≤ lo := not_lt.mp hlt
        have hnot : ¬ Cond.Holds (.lt rHead rTail) z := by
          simp only [Cond.holds_lt, hzH, hzT]; omega
        exact ⟨z, (ExecBounded.loop_exit hnot).mono (by omega), fun _ _ ↦ rfl,
          by rw [hzH, lowerBound_of_le pred heq], hzm⟩
  -- Init: rV := 1, rDepth := k + 1, rStamp := 0
  set x1 := ((x.set rV 1).set rDepth (k + 1)).set rStamp 0
  have hp_init : ExecBounded w L_mem (ram[ rV ← #1; rDepth ← rK + rOne; rStamp ← #0 ]) x x1 3 := by
    refine ExecBounded.of_execWithin_regOnly (by decide) (WP.execWithin ?_)
    have hf0 : Fits w 0 := hfit.of_le (Nat.zero_le _)
    have hf1 : Fits w 1 := hfit.of_le (by omega)
    have hfk : Fits w (k + 1) := hfit.of_le (by omega)
    wram_exec [hreg.hK, hreg.hOne, hf0, hf1, hfk]; rfl
  -- Outer loop over j = 0 .. d - 1
  have houter : ∀ (rem j : ℕ) (_ : j + rem = g.n - k - 1) (ok : Bool) (z : Data 32),
      CheckRegs g k offBase arcBase outBase lBase usedBase bMapBase z →
      z.regs rAlpha = bMapBase + g.n → z.regs rDepth = k + 1 → z.regs rStamp = j →
      z.regs rV = (if ok then 1 else 0) → z.mem = x.mem →
      (ok = true ↔ ∀ j' : Fin (Fintype.card (Fin g.n) - k - 1), j'.val < j →
        g.n - k - j'.val - 1 ≤ (candidateSet g.graph k L j').card) →
      (∀ i : Fin 32, i.val < 13 ∨ 28 ≤ i.val → z.regs i = x.regs i) →
      ∃ y, ExecBounded w L_mem (.loop (.lt rStamp rD) hallIterCode) z y
          (rem * (14 * g.n + 16) + 2) ∧
        (∀ i : Fin 32, i.val < 13 ∨ 28 ≤ i.val → y.regs i = x.regs i) ∧
        y.regs rDepth = k + 1 ∧ y.mem = x.mem ∧ (y.regs rV = 0 ∨ y.regs rV = 1) ∧
        (y.regs rV = 1 ↔ ∀ j' : Fin (Fintype.card (Fin g.n) - k - 1),
          g.n - k - j'.val - 1 ≤ (candidateSet g.graph k L j').card) := by
    intro rem
    induction rem with
    | zero =>
      intro j hsum ok z hzcr _ hzDep hzSt hzV hzm hok hzreg
      have hj : j = g.n - k - 1 := by omega
      subst hj
      have hnot : ¬ Cond.Holds (.lt rStamp rD) z := by simp [Cond.holds_lt, hzSt, hzcr.hD]
      refine ⟨z, (ExecBounded.loop_exit hnot).mono (by omega), hzreg, hzDep, hzm,
        by cases ok <;> simp [hzV], ?_⟩
      cases ok with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, false_iff] at hzV hok
        simp only [hzV, zero_ne_one, false_iff]
        exact fun hall ↦ hok fun j' _ ↦ hall j'
      | true =>
        simp only [↓reduceIte, true_iff] at hzV hok
        simp only [hzV, true_iff]
        exact fun j' ↦ hok j' (by simpa only [Fintype.card_fin] using j'.isLt)
    | succ rem ih =>
      intro j hsum ok z hzcr hzA hzDep hzSt hzV hzm hok hzreg
      have hj_lt : j < g.n - k - 1 := by omega
      let fj : Fin (Fintype.card (Fin g.n) - k - 1) := ⟨j, by simp; omega⟩
      have hcond : Cond.Holds (.lt rStamp rD) z := by simp [Cond.holds_lt, hzSt, hzcr.hD, hj_lt]
      set z1 := ((z.set rHead 0).set rTail (k + 1)).set rLvlEnd (j + 1)
      have hs1 : ExecBounded w L_mem
          (ram[ rHead ← #0; rTail ← rDepth; rLvlEnd ← rStamp + rOne ]) z z1 3 := by
        refine ExecBounded.of_execWithin_regOnly (by decide) (WP.execWithin ?_)
        have hf0 : Fits w 0 := hfit.of_le (Nat.zero_le _)
        have hfj : Fits w (j + 1) := hfit.of_le (by omega)
        wram_exec [hzDep, hzSt, hzcr.hOne, hf0, hfj]; rfl
      have hz1_cr := checkRegs_of_pres (y := z1) hzcr fun i hi ↦ by
        have hnot : i ≠ rLvlEnd ∧ i ≠ rTail ∧ i ≠ rHead := by
          rcases hi with h | h <;> refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> simp at h
        simp [z1, Data.set_regs, Function.update_of_ne hnot.1,
          Function.update_of_ne hnot.2.1, Function.update_of_ne hnot.2.2]
      obtain ⟨z2, hbs, hz2reg, hz2H, hz2m⟩ :=
        hbsearch j hj_lt g.n 0 (k + 1) (by omega) (Nat.zero_le _) le_rfl z1 hz1_cr
          (by wram_simp [z1, hzA]) (by wram_simp [z1]) (by wram_simp [z1]) (by wram_simp [z1]) hzm
      have hcnt_eq : z2.regs rHead = (blockedLeFinset g.graph k L j).card := by
        rw [hz2H, ← harr_len]
        have h1 := (blockedCountByBinarySearch_eq_lowerBound g.graph k L arr j).symm.trans
          (blockedCountByBinarySearch_eq_card harr (by simp; omega))
        refine Eq.trans ?_ h1
        congr 1; funext t; cases arr[t]? <;> rfl
      have hcand_eq : (k + 1) - z2.regs rHead = (candidateSet g.graph k L fj).card := by
        rw [hcnt_eq, card_candidateSet_eq_sub_blockedMap (G := g.graph) (by simp; omega) L fj]
      set ok' : Bool := ok && decide (g.n - k - j - 1 ≤ (candidateSet g.graph k L fj).card)
      have hs3 : ∃ z3, ExecBounded w L_mem
          (ram[
            rAlphaV ← rDepth - rHead; rGammaV ← rD - rStamp;
            if rAlphaV < rGammaV then [ rV ← rZero ] else [ rTmp ← rZero ];
            rStamp ← rStamp + rOne
          ] : Code .standard 32) z2 z3 8 ∧
          (∀ i : Fin 32, i ≠ rAlphaV ∧ i ≠ rGammaV ∧ i ≠ rV ∧ i ≠ rTmp ∧ i ≠ rStamp →
            z3.regs i = z2.regs i) ∧
          z3.regs rV = (if ok' then 1 else 0) ∧ z3.regs rStamp = j + 1 ∧ z3.mem = x.mem := by
        have hregOnly : IsRegOnlyCode (ram[
            rAlphaV ← rDepth - rHead; rGammaV ← rD - rStamp;
            if rAlphaV < rGammaV then [ rV ← rZero ] else [ rTmp ← rZero ];
            rStamp ← rStamp + rOne
          ] : Code .standard 32) := by decide
        suffices h : ∃ z3, ExecWithin w (ram[
            rAlphaV ← rDepth - rHead; rGammaV ← rD - rStamp;
            if rAlphaV < rGammaV then [ rV ← rZero ] else [ rTmp ← rZero ];
            rStamp ← rStamp + rOne
          ] : Code .standard 32) z2 z3 8 ∧
          (∀ i : Fin 32, i ≠ rAlphaV ∧ i ≠ rGammaV ∧ i ≠ rV ∧ i ≠ rTmp ∧ i ≠ rStamp →
            z3.regs i = z2.regs i) ∧
          z3.regs rV = (if ok' then 1 else 0) ∧ z3.regs rStamp = j + 1 ∧ z3.mem = x.mem by
          rcases h with ⟨z3, h3, rest⟩
          exact ⟨z3, ExecBounded.of_execWithin_regOnly hregOnly h3, rest⟩
        refine WP.exists_execWithin ?_
        have hDep2 : z2.regs rDepth = k + 1 :=
          (hz2reg _ (by decide)).trans (by wram_simp [z1, hzDep])
        have hD2 : z2.regs rD = g.n - k - 1 := (hz2reg _ (by decide)).trans hz1_cr.hD
        have hSt2 : z2.regs rStamp = j := (hz2reg _ (by decide)).trans (by wram_simp [z1, hzSt])
        have h02 : z2.regs rZero = 0 := (hz2reg _ (by decide)).trans hz1_cr.hZero
        have h12 : z2.regs rOne = 1 := (hz2reg _ (by decide)).trans hz1_cr.hOne
        have hV2 : z2.regs rV = (if ok then 1 else 0) :=
          (hz2reg _ (by decide)).trans (by wram_simp [z1, hzV])
        have hf1 : Fits w (k + 1 - z2.regs rHead) := hfit.of_le (by omega)
        have hf2 : Fits w (g.n - k - 1 - j) := hfit.of_le (by omega)
        have hf3 : Fits w (j + 1) := hfit.of_le (by omega)
        wram_exec [hDep2, hD2, hSt2, h02, h12, hV2, hf1, hf2, hf3]
        all_goals
          refine ⟨fun i ⟨h1, h2, h3, h4, h5⟩ ↦ by wram_simp, ?_, by wram_simp, hz2m⟩
        · wram_simp; simp only [ok', Bool.and_eq_true, decide_eq_true_eq]
          have : ¬ g.n - k - j - 1 ≤ (candidateSet g.graph k L fj).card := by omega
          simp [this]
        · wram_simp [hV2]; simp only [ok', Bool.and_eq_true, decide_eq_true_eq]
          have : g.n - k - j - 1 ≤ (candidateSet g.graph k L fj).card := by omega
          cases ok <;> simp [this]
      obtain ⟨z3, hs3b, hz3reg, hz3V, hz3St, hz3m⟩ := hs3
      have hz3_pres : ∀ i : Fin 32, i.val < 13 ∨ 28 ≤ i.val → z3.regs i = z.regs i := by
        intro i hi
        have h1 : i ≠ rAlphaV ∧ i ≠ rGammaV ∧ i ≠ rV ∧ i ≠ rTmp ∧ i ≠ rStamp := by
          rcases hi with h | h <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;>
            simp at h
        have h2 : i ≠ rHead ∧ i ≠ rTail ∧ i ≠ rU ∧ i ≠ rW ∧ i ≠ rAddr ∧ i ≠ rTmp := by
          rcases hi with h | h <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;>
            simp at h
        have h3 : i ≠ rLvlEnd ∧ i ≠ rTail ∧ i ≠ rHead := by
          rcases hi with h | h <;> refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> simp at h
        rw [hz3reg i h1, hz2reg i h2]
        simp [z1, Data.set_regs, Function.update_of_ne h3.1,
          Function.update_of_ne h3.2.1, Function.update_of_ne h3.2.2]
      have hok' : ok' = true ↔ ∀ j' : Fin (Fintype.card (Fin g.n) - k - 1), j'.val < j + 1 →
          g.n - k - j'.val - 1 ≤ (candidateSet g.graph k L j').card := by
        simp only [ok', Bool.and_eq_true, decide_eq_true_eq, hok]
        constructor
        · rintro ⟨hprev, hcur⟩ j' hj'
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj') with hlt' | heq'
          · exact hprev j' hlt'
          · have hjeq : j' = fj := Fin.ext heq'; rwa [hjeq]
        · intro hall
          exact ⟨fun j' hj' ↦ hall j' (by omega), hall fj (by simp [fj])⟩
      obtain ⟨y, hrest, hyr, hyDep, hym, hy01, hyiff⟩ :=
        ih (j + 1) (by omega) ok' z3 (checkRegs_of_pres hzcr fun i hi ↦ hz3_pres i (by omega))
          ((hz3_pres rAlpha (Or.inl (by decide))).trans hzA)
          ((hz3reg rDepth (by decide)).trans ((hz2reg rDepth (by decide)).trans
            (by wram_simp [z1, hzDep]))) hz3St hz3V hz3m hok'
          (fun i hi ↦ (hz3_pres i hi).trans (hzreg i hi))
      exact ⟨y, (ExecBounded.loop_iter hcond (hs1.seq (hbs.seq hs3b)) hrest).mono
        (by ring_nf; omega), hyr, hyDep, hym, hy01, hyiff⟩
  have hx1_pres : ∀ i : Fin 32, i.val < 13 ∨ 28 ≤ i.val → x1.regs i = x.regs i := by
    intro i hi
    have hnot : i ≠ rStamp ∧ i ≠ rDepth ∧ i ≠ rV := by
      rcases hi with h | h <;> refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> simp at h
    simp [x1, Data.set_regs, Function.update_of_ne hnot.1,
      Function.update_of_ne hnot.2.1, Function.update_of_ne hnot.2.2]
  obtain ⟨y, hloop, hyr, hyDep, hym, hy01, hyiff⟩ :=
    houter (g.n - k - 1) 0 (Nat.zero_add _) true x1
      (checkRegs_of_pres hreg fun i hi ↦ hx1_pres i (by omega))
      ((hx1_pres rAlpha (Or.inl (by decide))).trans hAlpha)
      (by wram_simp [x1]) (by wram_simp [x1]) (by wram_simp [x1]) rfl
      (by simp) hx1_pres
  have hdn_mul : (g.n - k - 1) * (14 * g.n + 16) ≤ 14 * g.n * g.n + 16 * g.n := by
    calc (g.n - k - 1) * (14 * g.n + 16) ≤ g.n * (14 * g.n + 16) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 14 * g.n * g.n + 16 * g.n := by ring
  exact ⟨y, (hp_init.seq hloop).mono (by nlinarith), hyr, hyDep, hym, hy01, hyiff⟩

/-! ### Stage 4: Full Layout Construction Proof & Combined `checkAndBuildCode_execBounded` -/

private lemma buildLayoutCode_execBounded {w L_mem offBase arcBase outBase lBase usedBase
    bMapBase : ℕ} {g : CSRGraph} {k : ℕ}
    {L : LeftPartialLayout (Fin g.n) k} {arr : List (Fin g.n)} (x : Data 32)
    (hlay : CheckMemLayout g k offBase arcBase outBase lBase usedBase bMapBase L_mem)
    (hreg : CheckRegs g k offBase arcBase outBase lBase usedBase bMapBase x)
    (hmem : CheckMemState g k offBase arcBase lBase usedBase L x.mem)
    (hAlpha : x.regs rAlpha = bMapBase + g.n) (hDepth : x.regs rDepth = k + 1)
    (harr : IsBlockedArr g.graph k L arr)
    (harrMem : ∀ t (ht : t < arr.length), x.mem (bMapBase + g.n + t) = (arr[t]'ht).val)
    (hHall : x.regs rV = 1 → ∀ j : Fin (Fintype.card (Fin g.n) - k - 1),
      g.n - k - j.val - 1 ≤ (candidateSet g.graph k L j).card)
    (hfit : Fits w L_mem) :
    ∃ y, ExecBounded w L_mem buildLayoutCode x y (15 * g.n + 25) ∧
      (∀ i : Fin 32, i.val < 12 ∨ 28 ≤ i.val → y.regs i = x.regs i) ∧
      y.regs rV = x.regs rV ∧
      (x.regs rV = 1 → ∃ π : Layout (Fin g.n),
        layoutBandwidth g.graph π ≤ k ∧
        outputList y.mem outBase = 1 :: (List.finRange g.n).map (fun v ↦ (π v).val)) ∧
      (∀ a, ¬ (outBase ≤ a ∧ a < outBase + g.n + 2) → y.mem a = x.mem a) := by
  have hk_lo := hlay.hk_lo
  have hk_hi := hlay.hk_hi
  have harr_len : arr.length = k + 1 := harr.length_eq (by simp; omega)
  have houtL := hlay.hOutL
  by_cases hok : x.regs rV = 1
  · have hcond : Cond.Holds (.eq rV rOne) x := by simp only [Cond.holds_eq, hok, hreg.hOne]
    have hHall' : ∀ j : Fin (Fintype.card (Fin g.n) - k - 1),
        Fintype.card (Fin g.n) - k - j.val - 1 ≤ (candidateSet g.graph k L j).card := by
      simpa using hHall hok
    let π := layoutOfLeftAndBlockedArr (by simp; omega) L harr
    have hbw : layoutBandwidth g.graph π ≤ k :=
      layoutOfLeftAndBlockedArr_bandwidth_le (by simp; omega) (by simp; omega) L harr hHall'
    -- Header writes out[0] := n + 1, out[1] := 1, rHead := outBase + 2
    have hh1 := execBounded_add (w := w) (L := L_mem) (d := rTmp) hreg.hN hreg.hOne
      (hfit.of_le (by omega))
    set h1 := x.set rTmp (g.n + 1)
    have hh2 := execBounded_store (w := w) (L := L_mem) (a := rOutBase) (s := rTmp) (x := h1)
      (by wram_simp [h1, hreg.hOut]; rfl) (by wram_simp [h1]; rfl) (by omega)
    set h2 := h1.write outBase (g.n + 1)
    have hh3 := execBounded_add (w := w) (L := L_mem) (d := rAddr) (i := rOutBase) (j := rOne)
      (x := h2) (by wram_simp [h2, h1, hreg.hOut]; rfl) (by wram_simp [h2, h1, hreg.hOne]; rfl)
      (hfit.of_le (by omega))
    set h3 := h2.set rAddr (outBase + 1)
    have hh4 := execBounded_store (w := w) (L := L_mem) (a := rAddr) (s := rOne) (x := h3)
      (by wram_simp [h3]; rfl) (by wram_simp [h3, h2, h1, hreg.hOne]; rfl) (by omega)
    set h4 := h3.write (outBase + 1) 1
    have hh5 := execBounded_add (w := w) (L := L_mem) (d := rHead) (i := rOutBase) (j := rTwo)
      (x := h4) (by wram_simp [h4, h3, h2, h1, hreg.hOut]; rfl)
      (by wram_simp [h4, h3, h2, h1, hreg.hTwo]; rfl) (hfit.of_le (by omega))
    set h5 := h4.set rHead (outBase + 2)
    have hp_hdr : ExecBounded w L_mem buildLayoutHeaderCode x h5 5 :=
      hh1.seq (hh2.seq (hh3.seq (hh4.seq hh5)))
    have hh5_pres : ∀ i : Fin 32, i.val < 15 ∨ i = rDepth ∨ 28 ≤ i.val → h5.regs i = x.regs i := by
      intro i hi
      have hnot : i ≠ rHead ∧ i ≠ rAddr ∧ i ≠ rTmp := by
        rcases hi with h | rfl | h
        · refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> simp at h
        · decide
        · refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> simp at h
      simp [h5, h4, h3, h2, h1, Data.set_regs, Data.write_regs,
        Function.update_of_ne hnot.1, Function.update_of_ne hnot.2.1,
        Function.update_of_ne hnot.2.2]
    have hh5_keep : ∀ a, ¬ (outBase ≤ a ∧ a < outBase + 2) → h5.mem a = x.mem a := by
      intro a ha
      have hne1 : a ≠ outBase + 1 := fun h ↦ ha ⟨by omega, by omega⟩
      have hne2 : a ≠ outBase := fun h ↦ ha ⟨by omega, by omega⟩
      simp [h5, h4, h3, h2, h1, Data.set_mem, Data.write_mem,
        Function.update_of_ne hne1, Function.update_of_ne hne2]
    -- Left loop: i = 0 .. d - 1 writes out[2 + (L i)] := i
    have hL_init := execBounded_const (w := w) (L := L_mem) (d := rStamp) (x := h5)
      (hfit.of_le (Nat.zero_le _))
    set l0 := h5.set rStamp 0
    have hleft_loop : ∀ (rem i : ℕ) (_ : i + rem = g.n - k - 1) (z : Data 32),
        CheckRegs g k offBase arcBase outBase lBase usedBase bMapBase z →
        z.regs rHead = outBase + 2 → z.regs rStamp = i →
        (∀ j : Fin (Fintype.card (Fin g.n) - k - 1), j.val < i →
          z.mem (outBase + 2 + (L j).val) = j.val) →
        (∀ j : Fin (Fintype.card (Fin g.n) - k - 1), z.mem (lBase + j.val) = (L j).val) →
        (∀ a, ¬ (outBase + 2 ≤ a ∧ a < outBase + g.n + 2) → z.mem a = h5.mem a) →
        (∀ r : Fin 32, r.val < 15 ∨ r = rDepth ∨ 28 ≤ r.val → z.regs r = x.regs r) →
        ∃ y, ExecBounded w L_mem
            (.loop (.lt rStamp rD)
              (.seq (ram[ rAddr ← rVisBase + rStamp ])
                (.seq (ram[ rU ← *rAddr ])
                  (.seq (ram[ rAddr ← rHead + rU ])
                    (.seq (ram[ *rAddr ← rStamp ]) (ram[ rStamp ← rStamp + rOne ]))))))
            z y (rem * 7 + 2) ∧
          (∀ r : Fin 32, r.val < 15 ∨ r = rDepth ∨ 28 ≤ r.val → y.regs r = x.regs r) ∧
          y.regs rHead = outBase + 2 ∧
          (∀ j : Fin (Fintype.card (Fin g.n) - k - 1), y.mem (outBase + 2 + (L j).val) = j.val) ∧
          (∀ a, ¬ (outBase + 2 ≤ a ∧ a < outBase + g.n + 2) → y.mem a = h5.mem a) := by
      intro rem
      induction rem with
      | zero =>
        intro i hsum z hzcr hzH hzSt hzL _ hzkeep hzreg
        have hi : i = g.n - k - 1 := by omega
        subst hi
        have hnot : ¬ Cond.Holds (.lt rStamp rD) z := by simp [Cond.holds_lt, hzSt, hzcr.hD]
        exact ⟨z, (ExecBounded.loop_exit hnot).mono (by omega), hzreg, hzH,
          fun j ↦ hzL j (by simpa only [Fintype.card_fin] using j.isLt), hzkeep⟩
      | succ rem ih =>
        intro i hsum z hzcr hzH hzSt hzL hzLm hzkeep hzreg
        have hi_lt : i < g.n - k - 1 := by omega
        let fi : Fin (Fintype.card (Fin g.n) - k - 1) := ⟨i, by simp; omega⟩
        have hcond : Cond.Holds (.lt rStamp rD) z := by simp [Cond.holds_lt, hzSt, hzcr.hD, hi_lt]
        have hs1 := execBounded_add (w := w) (L := L_mem) (d := rAddr) hzcr.hL hzSt
          (hfit.of_le (by have := hlay.hLL; omega))
        set z1 := z.set rAddr (lBase + i)
        have hs2 := execBounded_load (w := w) (L := L_mem) (d := rU) (a := rAddr) (x := z1)
          (by wram_simp [z1]; rfl) (hzLm fi)
          (by have := hlay.hLL; change lBase + i < L_mem; omega)
        set z2 := z1.set rU (L fi).val
        have hs3 := execBounded_add (w := w) (L := L_mem) (d := rAddr) (i := rHead) (j := rU)
          (x := z2) (by wram_simp [z2, z1, hzH]; rfl) (by wram_simp [z2]; rfl)
          (hfit.of_le (by have := (L fi).isLt; omega))
        set z3 := z2.set rAddr (outBase + 2 + (L fi).val)
        have hs4 := execBounded_store (w := w) (L := L_mem) (a := rAddr) (s := rStamp) (x := z3)
          (by wram_simp [z3]; rfl) (by wram_simp [z3, z2, z1, hzSt]; rfl)
          (by have := (L fi).isLt; omega)
        set z4 := z3.write (outBase + 2 + (L fi).val) i
        have hs5 := execBounded_add (w := w) (L := L_mem) (d := rStamp) (i := rStamp) (j := rOne)
          (x := z4) (by wram_simp [z4, z3, z2, z1, hzSt]; rfl)
          (by wram_simp [z4, z3, z2, z1, hzcr.hOne]; rfl) (hfit.of_le (by omega))
        set z5 := z4.set rStamp (i + 1)
        have hz5_pres : ∀ r : Fin 32, r.val < 15 ∨ r = rDepth ∨ 28 ≤ r.val →
            z5.regs r = z.regs r := by
          intro r hr
          have hnot : r ≠ rStamp ∧ r ≠ rAddr ∧ r ≠ rU := by
            rcases hr with h | rfl | h
            · refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> simp at h
            · decide
            · refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> simp at h
          simp [z5, z4, z3, z2, z1, Data.set_regs, Data.write_regs,
            Function.update_of_ne hnot.1, Function.update_of_ne hnot.2.1,
            Function.update_of_ne hnot.2.2]
        have hz5_keep : ∀ a, ¬ (outBase + 2 ≤ a ∧ a < outBase + g.n + 2) → z5.mem a = h5.mem a := by
          intro a ha
          have hne : a ≠ outBase + 2 + (L fi).val := fun h ↦
            ha ⟨by omega, by have := (L fi).isLt; omega⟩
          simpa [z5, z4, z3, z2, z1, Data.set_mem, Data.write_mem, Function.update_of_ne hne] using
            hzkeep a ha
        obtain ⟨y, hrest, hyr, hyH, hyL, hyk⟩ :=
          ih (i + 1) (by omega) z5
            (checkRegs_of_pres hzcr fun r hr ↦ hz5_pres r (by rcases hr with h | h <;> omega))
            (by wram_simp [z5, z4, z3, z2, z1, hzH]) (by wram_simp [z5])
            (fun j hj ↦ by
              by_cases hji : j = fi
              · subst hji; simp [z5, z4, Data.set_mem, Data.write_mem, fi]
              · have hne : outBase + 2 + (L j).val ≠ outBase + 2 + (L fi).val := fun h ↦
                  hji (L.injective (Fin.ext (by omega)))
                simp [z5, z4, z3, z2, z1, Data.set_mem, Data.write_mem,
                  Function.update_of_ne hne, hzL j (by
                    have : j.val ≠ i := fun h ↦ hji (Fin.ext h); omega)])
            (fun j ↦ by
              have hne : lBase + j.val ≠ outBase + 2 + (L fi).val := by
                have := hlay.hDisjOut.1; have := (L fi).isLt; omega
              simpa [z5, z4, z3, z2, z1, Data.set_mem, Data.write_mem,
                Function.update_of_ne hne] using hzLm j)
            hz5_keep (fun r hr ↦ (hz5_pres r hr).trans (hzreg r hr))
        exact ⟨y, (ExecBounded.loop_iter hcond (hs1.seq (hs2.seq (hs3.seq (hs4.seq hs5))))
          hrest).mono (by omega), hyr, hyH, hyL, hyk⟩
    obtain ⟨l1, hp_left, hl1reg, hl1H, hl1L, hl1keep⟩ :=
      hleft_loop (g.n - k - 1) 0 (Nat.zero_add _) l0
        (checkRegs_of_pres hreg fun r hr ↦ by
          have hne : r ≠ rStamp := by rcases hr with h | h <;> intro heq <;> subst heq <;> simp at h
          rw [Data.set_regs_of_ne hne, hh5_pres r (by rcases hr with h | h <;> omega)])
        (by wram_simp [l0, h5]) (by wram_simp [l0]) (fun _ h ↦ by omega)
        (fun j ↦ by
          change h5.mem (lBase + j.val) = (L j).val
          rw [hh5_keep _ (by have := hlay.hDisjOut.1; omega)]; exact hmem.hLmem j)
        (fun _ _ ↦ rfl)
        (fun r hr ↦ by
          have hne : r ≠ rStamp := by
            rcases hr with h | rfl | h
            · intro heq; subst heq; simp at h
            · decide
            · intro heq; subst heq; simp at h
          rw [Data.set_regs_of_ne hne, hh5_pres r hr])
    -- Right loop: t = 0 .. k writes out[2 + arr[t]] := d + t
    have hR_init := execBounded_const (w := w) (L := L_mem) (d := rStamp) (x := l1)
      (hfit.of_le (Nat.zero_le _))
    set r0 := l1.set rStamp 0
    have hl1_cr := checkRegs_of_pres hreg fun r hr ↦ hl1reg r (by rcases hr with h | h <;> omega)
    have hright_loop : ∀ (rem t : ℕ) (_ : t + rem = k + 1) (z : Data 32),
        CheckRegs g k offBase arcBase outBase lBase usedBase bMapBase z →
        z.regs rAlpha = bMapBase + g.n → z.regs rHead = outBase + 2 →
        z.regs rDepth = k + 1 → z.regs rStamp = t →
        (∀ j : Fin (Fintype.card (Fin g.n) - k - 1), z.mem (outBase + 2 + (L j).val) = j.val) →
        (∀ s (hs : s < t), z.mem (outBase + 2 + (arr[s]'(by omega)).val) = (g.n - k - 1) + s) →
        (∀ s (hs : s < arr.length), z.mem (bMapBase + g.n + s) = (arr[s]'hs).val) →
        (∀ a, ¬ (outBase + 2 ≤ a ∧ a < outBase + g.n + 2) → z.mem a = h5.mem a) →
        (∀ r : Fin 32, r.val < 15 ∨ 28 ≤ r.val → z.regs r = x.regs r) →
        ∃ y, ExecBounded w L_mem
            (.loop (.lt rStamp rDepth)
              (.seq (ram[ rAddr ← rAlpha + rStamp ])
                (.seq (ram[ rU ← *rAddr ])
                  (.seq (ram[ rW ← rD + rStamp; rAddr ← rHead + rU ])
                    (.seq (ram[ *rAddr ← rW ]) (ram[ rStamp ← rStamp + rOne ]))))))
            z y (rem * 8 + 2) ∧
          (∀ r : Fin 32, r.val < 15 ∨ 28 ≤ r.val → y.regs r = x.regs r) ∧
          (∀ j : Fin (Fintype.card (Fin g.n) - k - 1), y.mem (outBase + 2 + (L j).val) = j.val) ∧
          (∀ s (hs : s < arr.length), y.mem (outBase + 2 + (arr[s]'hs).val) = (g.n - k - 1) + s) ∧
          (∀ a, ¬ (outBase + 2 ≤ a ∧ a < outBase + g.n + 2) → y.mem a = h5.mem a) := by
      intro rem
      induction rem with
      | zero =>
        intro t hsum z _ _ _ hzDep hzSt hzL hzR _ hzkeep hzreg
        have ht : t = k + 1 := by omega
        subst ht
        have hnot : ¬ Cond.Holds (.lt rStamp rDepth) z := by simp [Cond.holds_lt, hzSt, hzDep]
        exact ⟨z, (ExecBounded.loop_exit hnot).mono (by omega), hzreg, hzL,
          fun s hs ↦ hzR s (by omega), hzkeep⟩
      | succ rem ih =>
        intro t hsum z hzcr hzA hzH hzDep hzSt hzL hzR hzArr hzkeep hzreg
        have ht_lt : t < k + 1 := by omega
        have ht_arr : t < arr.length := by omega
        set ut := arr[t]'ht_arr
        have hcond : Cond.Holds (.lt rStamp rDepth) z := by simp [Cond.holds_lt, hzSt, hzDep, ht_lt]
        have hs1 := execBounded_add (w := w) (L := L_mem) (d := rAddr) hzA hzSt
          (hfit.of_le (by have := hlay.hBMapL; omega))
        set z1 := z.set rAddr (bMapBase + g.n + t)
        have hs2 := execBounded_load (w := w) (L := L_mem) (d := rU) (a := rAddr) (x := z1)
          (by wram_simp [z1]) (hzArr t ht_arr) (by have := hlay.hBMapL; omega)
        set z2 := z1.set rU ut.val
        set z3 := (z2.set rW ((g.n - k - 1) + t)).set rAddr (outBase + 2 + ut.val)
        have hs3 : ExecBounded w L_mem
            (ram[ rW ← rD + rStamp; rAddr ← rHead + rU ] : Code .standard 32) z2 z3 2 := by
          refine ExecBounded.of_execWithin_regOnly (by decide) (WP.execWithin ?_)
          have hf1 : Fits w ((g.n - k - 1) + t) := hfit.of_le (by omega)
          have hf2 : Fits w (outBase + 2 + ut.val) := hfit.of_le (by have := ut.isLt; omega)
          have hD2 : z2.regs rD = g.n - k - 1 := by wram_simp [z2, z1, hzcr.hD]
          have hSt2 : z2.regs rStamp = t := by wram_simp [z2, z1, hzSt]
          have hH2 : z2.regs rHead = outBase + 2 := by wram_simp [z2, z1, hzH]
          have hU2 : z2.regs rU = ut.val := by wram_simp [z2]
          wram_exec [hD2, hSt2, hH2, hU2, hf1, hf2]; rfl
        have hs4 := execBounded_store (w := w) (L := L_mem) (a := rAddr) (s := rW) (x := z3)
          (by wram_simp [z3]; rfl) (by wram_simp [z3]; rfl) (by have := ut.isLt; omega)
        set z4 := z3.write (outBase + 2 + ut.val) ((g.n - k - 1) + t)
        have hs5 := execBounded_add (w := w) (L := L_mem) (d := rStamp) (i := rStamp) (j := rOne)
          (x := z4) (by wram_simp [z4, z3, z2, z1, hzSt]; rfl)
          (by wram_simp [z4, z3, z2, z1, hzcr.hOne]; rfl) (hfit.of_le (by omega))
        set z5 := z4.set rStamp (t + 1)
        have hz5_pres : ∀ r : Fin 32, r.val < 15 ∨ 28 ≤ r.val → z5.regs r = z.regs r := by
          intro r hr
          have hnot : r ≠ rStamp ∧ r ≠ rAddr ∧ r ≠ rW ∧ r ≠ rU := by
            rcases hr with h | h <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;>
              simp at h
          simp [z5, z4, z3, z2, z1, Data.set_regs, Data.write_regs,
            Function.update_of_ne hnot.1, Function.update_of_ne hnot.2.1,
            Function.update_of_ne hnot.2.2.1, Function.update_of_ne hnot.2.2.2]
        have hz5_keep : ∀ a, ¬ (outBase + 2 ≤ a ∧ a < outBase + g.n + 2) → z5.mem a = h5.mem a := by
          intro a ha
          have hne : a ≠ outBase + 2 + ut.val := fun h ↦ ha ⟨by omega, by have := ut.isLt; omega⟩
          simpa [z5, z4, z3, z2, z1, Data.set_mem, Data.write_mem, Function.update_of_ne hne] using
            hzkeep a ha
        have hut_notL : ut ∉ Set.range L := (harr.mem_iff ut).mp (List.getElem_mem ht_arr)
        obtain ⟨y, hrest, hyr, hyL, hyR, hyk⟩ :=
          ih (t + 1) (by omega) z5 (checkRegs_of_pres hzcr fun r hr ↦ hz5_pres r (by omega))
            ((hz5_pres rAlpha (Or.inl (by decide))).trans hzA)
            (by wram_simp [z5, z4, z3, z2, z1, hzH]) (by wram_simp [z5, z4, z3, z2, z1, hzDep])
            (by wram_simp [z5])
            (fun j ↦ by
              have hne : outBase + 2 + (L j).val ≠ outBase + 2 + ut.val := fun h ↦
                hut_notL ⟨j, Fin.ext (by omega)⟩
              simp [z5, z4, z3, z2, z1, Data.set_mem, Data.write_mem,
                Function.update_of_ne hne, hzL j])
            (fun s hs ↦ by
              by_cases hst : s = t
              · subst hst; simp [z5, z4, Data.set_mem, Data.write_mem, ut]
              · have hne : outBase + 2 + (arr[s]'(by omega)).val ≠ outBase + 2 + ut.val := by
                  intro h
                  have heq : arr[s]'(by omega) = arr[t]'ht_arr := Fin.ext (by omega)
                  exact hst ((List.Nodup.getElem_inj_iff harr.nodup).mp heq)
                simp [z5, z4, z3, z2, z1, Data.set_mem, Data.write_mem,
                  Function.update_of_ne hne, hzR s (by omega)])
            (fun s hs ↦ by
              have hne : bMapBase + g.n + s ≠ outBase + 2 + ut.val := by
                have := hlay.hDisjOut; have := ut.isLt; omega
              simpa [z5, z4, z3, z2, z1, Data.set_mem, Data.write_mem,
                Function.update_of_ne hne] using hzArr s hs)
            hz5_keep (fun r hr ↦ (hz5_pres r hr).trans (hzreg r hr))
        exact ⟨y, (ExecBounded.loop_iter hcond (hs1.seq (hs2.seq (hs3.seq (hs4.seq hs5))))
          hrest).mono (by omega), hyr, hyL, hyR, hyk⟩
    have hl1_depth : l1.regs rDepth = k + 1 :=
      (hl1reg rDepth (Or.inr (Or.inl rfl))).trans hDepth
    obtain ⟨y, hp_right, hyr, hyL, hyR, hyk⟩ :=
      hright_loop (k + 1) 0 (Nat.zero_add _) r0
        (checkRegs_of_pres hl1_cr fun r hr ↦ by
          have hne : r ≠ rStamp := by rcases hr with h | h <;> intro heq <;> subst heq <;> simp at h
          rw [Data.set_regs_of_ne hne])
        (by wram_simp [r0, hl1reg rAlpha (Or.inl (by decide)), hAlpha])
        (by wram_simp [r0, hl1H]) (by wram_simp [r0, hl1_depth]) (by wram_simp [r0])
        hl1L (fun _ h ↦ by omega)
        (fun s hs ↦ by
          change l1.mem (bMapBase + g.n + s) = (arr[s]'hs).val
          rw [hl1keep _ (by have := hlay.hDisjOut; omega),
            hh5_keep _ (by have := hlay.hDisjOut; omega)]
          exact harrMem s hs)
        hl1keep
        (fun r hr ↦ by
          have hne : r ≠ rStamp := by rcases hr with h | h <;> intro heq <;> subst heq <;> simp at h
          rw [Data.set_regs_of_ne hne, hl1reg r (by rcases hr with h | h <;> omega)])
    have hout_eq : outputList y.mem outBase = 1 :: (List.finRange g.n).map (fun v ↦ (π v).val) := by
      rw [outputList_eq_iff]
      refine ⟨?_, fun idx ↦ ?_⟩
      · simp only [List.length_cons, List.length_map, List.length_finRange]
        rw [hyk outBase (by omega)]
        simp [h5, h4, h3, h2, Data.set_mem, Data.write_mem]
      · rcases idx with ⟨idx, hidx_lt⟩
        cases idx with
        | zero =>
          simp only [Block.read, Nat.add_zero, Fin.getElem_fin, List.getElem_cons_zero]
          rw [hyk (outBase + 1) (by omega)]
          simp [h5, h4, Data.set_mem, Data.write_mem]
        | succ v =>
          have hv : v < g.n := by simpa using hidx_lt
          simp only [Block.read, Fin.getElem_fin, List.getElem_cons_succ, List.getElem_map,
            List.getElem_finRange, Fin.cast_mk]
          rw [show outBase + 1 + (v + 1) = outBase + 2 + v by omega]
          let vf : Fin g.n := ⟨v, hv⟩
          change y.mem (outBase + 2 + vf.val) = (π vf).val
          by_cases hmemL : vf ∈ Set.range L
          · rcases hmemL with ⟨j, hj⟩
            rw [← hj, layoutOfLeftAndBlockedArr_apply_left (by simp; omega) L harr j, hyL j]
          · have hv_arr : vf ∈ arr := (harr.mem_iff vf).mpr hmemL
            obtain ⟨s, hs, hseq⟩ := List.getElem_of_mem hv_arr
            rw [← hseq, layoutOfLeftAndBlockedArr_apply_right (by simp; omega) L harr hs,
              Fintype.card_fin, hyR s hs]
    refine ⟨y,
      (ExecBounded.branch_pos hcond
        (hp_hdr.seq ((hL_init.seq hp_left).seq (hR_init.seq hp_right)))).mono (by omega),
      fun i hi ↦ hyr i (by omega), hyr rV (Or.inl (by decide)),
      fun _ ↦ ⟨π, hbw, hout_eq⟩,
      fun a ha ↦ (hyk a (fun h ↦ ha ⟨by omega, h.2⟩)).trans
        (hh5_keep a (fun h ↦ ha ⟨h.1, by omega⟩))⟩
  · have hnot : ¬ Cond.Holds (.eq rV rOne) x := by simp only [Cond.holds_eq, hreg.hOne]; exact hok
    have hcp := execBounded_copy (w := w) (L := L_mem) (d := rTmp) (s := rZero) (x := x) hreg.hZero
    refine ⟨x.set rTmp 0, (ExecBounded.branch_neg hnot hcp).mono (by omega), ?_,
      by wram_simp, fun h ↦ absurd h hok, fun _ _ ↦ rfl⟩
    intro i hi
    have hne : i ≠ rTmp := by rcases hi with h | h <;> intro heq <;> subst heq <;> simp at h
    simp [Data.set_regs, Function.update_of_ne hne]

/-- **Per-left-partial-layout Word-RAM subroutine specification (`algorithm:1`, lines 5–24,
`Proposition 4.1`)**: On any CSR graph `g`, `k` with `⌊(n - 1)/2⌋ ≤ k < n - 1`, and injective left
partial layout `L` stored at `lBase` with membership table `used` at `usedBase`,
`checkAndBuildCode` executes within `105 * g.n * g.n` standard-basis instructions with all memory
accesses strictly below `L_mem`, preserves registers `0..11` and `28..31` and memory outside
`out[0..n+1] ∪ bMap[0..n-1] ∪ bArr[0..n-1] ∪ cnt[0..n]`, sets `rV = 1` iff `L` satisfies all Hall
conditions of Theorem 3.2, and on `rV = 1` writes `[1, π(0), ..., π(n - 1)]` at `outBase` for a
verified layout `π` with `layoutBandwidth g.graph π ≤ k`. -/
theorem checkAndBuildCode_execBounded {w L_mem offBase arcBase outBase lBase usedBase bMapBase : ℕ}
    {g : CSRGraph} {k : ℕ} {L : LeftPartialLayout (Fin g.n) k} (x : Data 32)
    (hlay : CheckMemLayout g k offBase arcBase outBase lBase usedBase bMapBase L_mem)
    (hZero : x.regs rZero = 0) (hOne : x.regs rOne = 1) (hTwo : x.regs rTwo = 2)
    (hN : x.regs rN = g.n) (hOff : x.regs rOffBase = offBase) (hArc : x.regs rArcBase = arcBase)
    (hOut : x.regs rOutBase = outBase) (hL : x.regs rVisBase = lBase)
    (hUsed : x.regs rQBase = usedBase) (hK : x.regs rK = k)
    (hD : x.regs rD = g.n - k - 1) (hBMap : x.regs rAuxB = bMapBase)
    (hcsr : g.HasCSRMem offBase arcBase x.mem)
    (hLmem : ∀ i : Fin (Fintype.card (Fin g.n) - k - 1), x.mem (lBase + i.val) = (L i).val)
    (hUsedMem : ∀ v : Fin g.n, x.mem (usedBase + v.val) = if v ∈ Set.range L then 1 else 0)
    (hfit : Fits w L_mem) :
    ∃ y, ExecBounded w L_mem checkAndBuildCode x y (105 * g.n * g.n) ∧
      (∀ i : Fin 32, i.val < 12 ∨ 28 ≤ i.val → y.regs i = x.regs i) ∧
      (y.regs rV = 0 ∨ y.regs rV = 1) ∧
      (y.regs rV = 1 ↔ ∀ j : Fin (Fintype.card (Fin g.n) - k - 1),
        g.n - k - j.val - 1 ≤ (candidateSet g.graph k L j).card) ∧
      (y.regs rV = 1 → ∃ π : Layout (Fin g.n),
        layoutBandwidth g.graph π ≤ k ∧
        outputList y.mem outBase = 1 :: (List.finRange g.n).map (fun v ↦ (π v).val)) ∧
      (∀ a, ¬ ((outBase ≤ a ∧ a < outBase + g.n + 2) ∨
        (bMapBase ≤ a ∧ a < bMapBase + 3 * g.n + 1)) → y.mem a = x.mem a) := by
  classical
  have hn2 : 2 ≤ g.n := by have := hlay.hk_hi; omega
  have hreg : CheckRegs g k offBase arcBase outBase lBase usedBase bMapBase x :=
    ⟨hZero, hOne, hTwo, hN, hOff, hArc, hOut, hL, hUsed, hK, hD, hBMap⟩
  have hmem : CheckMemState g k offBase arcBase lBase usedBase L x.mem := ⟨hcsr, hLmem, hUsedMem⟩
  have hcm_of_keep : ∀ (mem' : ℕ → ℕ),
      (∀ a, ¬ ((outBase ≤ a ∧ a < outBase + g.n + 2) ∨
        (bMapBase ≤ a ∧ a < bMapBase + 3 * g.n + 1)) → mem' a = x.mem a) →
      CheckMemState g k offBase arcBase lBase usedBase L mem' := by
    intro mem' hkeep
    have hd := hlay.hDisjOut
    have hcb := hlay.hCSRBefore
    refine ⟨⟨fun i hi ↦ ?_, fun e he ↦ ?_⟩, fun i ↦ ?_, fun v ↦ ?_⟩
    · rw [hkeep _ (by omega)]; exact hcsr.off_eq i hi
    · rw [hkeep _ (by rw [g.arcs_length] at he; omega)]; exact hcsr.arc_eq e he
    · have hi : i.val < g.n - k - 1 := by simpa only [Fintype.card_fin] using i.isLt
      rw [hkeep _ (by omega)]; exact hLmem i
    · rw [hkeep _ (by have := v.isLt; omega)]; exact hUsedMem v
  obtain ⟨y1, he1, hy1r, hy1bm, hy1k⟩ := fillBMapCode_execBounded g x hlay hreg hmem hfit
  have hy1cm := hcm_of_keep y1.mem fun a ha ↦ hy1k a (fun h ↦ ha (Or.inr ⟨h.1, by omega⟩))
  obtain ⟨y2, he2, hy2r, hy2A, _, hy2arr, hy2k⟩ :=
    countingSortCode_execBounded g y1 hlay (checkRegs_of_pres hreg hy1r) hy1cm hy1bm hfit
  have hy2bm : ∀ v : Fin g.n, y2.mem (bMapBase + v.val) = blockedVal g.graph k L v := fun v ↦ by
    rw [hy2k _ (by have := v.isLt; omega)]; exact hy1bm v
  have harr := isBlockedArr_countingSortArr g hlay.hk_hi L
  obtain ⟨y3, he3, hy3r, hy3Dep, hy3m, hy301, hy3iff⟩ :=
    hallBinarySearchCode_execBounded y2 hlay
      (checkRegs_of_pres hreg fun i hi ↦ (hy2r i hi).trans (hy1r i hi)) hy2A hy2bm harr hy2arr hfit
  have hy3cm := hcm_of_keep y3.mem fun a ha ↦ by
    rw [hy3m, hy2k a (fun h ↦ ha (Or.inr ⟨by omega, h.2⟩)),
      hy1k a (fun h ↦ ha (Or.inr ⟨h.1, by omega⟩))]
  obtain ⟨y4, he4, hy4r, hy4V, hy4out, hy4k⟩ :=
    buildLayoutCode_execBounded y3 hlay
      (checkRegs_of_pres hreg fun i hi ↦ (hy3r i (by omega)).trans ((hy2r i hi).trans (hy1r i hi)))
      hy3cm ((hy3r rAlpha (Or.inl (by decide))).trans hy2A) hy3Dep harr
      (fun t ht ↦ by rw [hy3m]; exact hy2arr t ht) hy3iff.mp hfit
  have htime : (10 * g.n * g.n + 20 * g.n + 10) +
      ((55 * g.n + 35) + ((15 * g.n * g.n + 25 * g.n + 10) + (15 * g.n + 25))) ≤
      105 * g.n * g.n := by
    have hnsq : 2 * g.n ≤ g.n * g.n := Nat.mul_le_mul_right g.n hn2
    have h4 : 4 ≤ g.n * g.n := by nlinarith
    nlinarith
  refine ⟨y4, (he1.seq (he2.seq (he3.seq he4))).mono htime,
    fun i hi ↦ (hy4r i hi).trans ((hy3r i (by omega)).trans ((hy2r i hi).trans (hy1r i hi))),
    hy4V ▸ hy301, hy4V ▸ hy3iff, hy4V ▸ hy4out, fun a ha ↦ ?_⟩
  rw [hy4k a (fun h ↦ ha (Or.inl h)), hy3m,
    hy2k a (fun h ↦ ha (Or.inr ⟨by omega, h.2⟩)),
    hy1k a (fun h ↦ ha (Or.inr ⟨h.1, by omega⟩))]

theorem checkAndBuildCode_isRandFree : checkAndBuildCode.IsRandFree := by
  have h1 : hallBinarySearchCode.IsRandFree := by decide
  have h2 : buildLayoutCode.IsRandFree := by decide
  exact ⟨fillBMapCode_isRandFree, countingSortCode_isRandFree, h1, h2⟩

theorem checkAndBuildCode_not_readsWidth : ¬ checkAndBuildCode.ReadsWidth := by
  have h1 : ¬ hallBinarySearchCode.ReadsWidth := by decide
  have h2 : ¬ buildLayoutCode.ReadsWidth := by decide
  simp only [checkAndBuildCode, Code.ReadsWidth, fillBMapCode_not_readsWidth,
    countingSortCode_not_readsWidth, h1, h2, or_self, not_false_eq_true]

end Papers.arxiv_2602_01755
