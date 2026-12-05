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
public import Papers.arxiv_2602_01755.Algorithm
public import Papers.arxiv_2602_01755.WordRAMCSR

import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card

/-!
# Word-RAM `blockedMap` Construction and Linear-Time Counting Sort (`arXiv:2602.01755`)

Formalizes Stages 1 and 2 of the inner per-left-partial-layout check in **Algorithm 1**
(`algorithm:1`, lines 5–15, `main.tex:411-435`): filling `blockedMap[0..n-1]` via CSR adjacency
scans of `L(0), ..., L(d - 1)` (`fillBMapCode`) and sorting `V \ im(L)` by `blockedMap` into
`blockedArr[0..k]` via linear-time counting sort (`countingSortCode`).

## Main definitions

* `Papers.arxiv_2602_01755.CheckMemLayout`, `CheckRegs`, `CheckMemState`: shared memory and
  register contracts for Algorithm 1 per-`L` verification.
* `Papers.arxiv_2602_01755.fillBMapCode`, `countingSortCode`: Stages 1 and 2 Word-RAM code.
* `Papers.arxiv_2602_01755.countingSortArr`: canonical sorted list produced by counting sort.

## Main results

* `Papers.arxiv_2602_01755.fillBMapCode_execBounded`: exactness and `O(n²)` bounded execution
  of `fillBMapCode`.
* `Papers.arxiv_2602_01755.isBlockedArr_countingSortArr`, `countingSortCode_execBounded`:
  exactness, `IsBlockedArr`, and `O(n)` bounded execution of `countingSortCode`.
-/

public section

namespace Papers.arxiv_2602_01755

open Cslib.WordRAM AGReg

/-! ### Stage 1: Filling `blockedMap[0..n-1]` via CSR Scan of `L[0..d-1]` -/

/-- Initializes `bMap[0..n-1] := d`. -/
def fillBMapInitCode : Code .standard 32 := ram[
  rStamp ← #0;
  while rStamp < rN do [
    rAddr ← rAuxB + rStamp;
    *rAddr ← rD;
    rStamp ← rStamp + rOne
  ]
]

/-- Marks neighbors of `L[rStamp]` whose current `bMap` entry is still `rD` with `rStamp`. -/
def markBlockedArcsCode : Code .standard 32 := ram[
  while rE < rEEnd do [
    rAddr ← rArcBase + rE;
    rW ← *rAddr;
    rE ← rE + rOne;
    rAddr ← rAuxB + rW;
    rTmp ← *rAddr;
    if rTmp = rD then [ *rAddr ← rStamp ] else [ rTmp ← rZero ]
  ]
]

/-- Scans `i = 0 .. d - 1` and updates `bMap` for all CSR neighbors of `L[i]`. -/
def fillBMapLoopCode : Code .standard 32 :=
  .seq (ram[ rStamp ← #0 ])
    (.loop (.lt rStamp rD)
      (.seq (ram[ rAddr ← rVisBase + rStamp ])
        (.seq (ram[ rU ← *rAddr ])
          (.seq (ram[ rAddr ← rOffBase + rU ])
            (.seq (ram[ rE ← *rAddr ])
              (.seq (ram[ rAddr ← rAddr + rOne ])
                (.seq (ram[ rEEnd ← *rAddr ])
                  (.seq markBlockedArcsCode (ram[ rStamp ← rStamp + rOne ])))))))))

/-- Full Stage 1 code computing `bMap[v] = blockedVal g.graph k L v` for all `v : Fin n`. -/
def fillBMapCode : Code .standard 32 :=
  .seq fillBMapInitCode fillBMapLoopCode

/-! ### Stage 2: Linear-Time Counting Sort of `V \ im(L)` into `bArr[0..k]` -/

/-- Computes `rAlpha := bMapBase + n` (`bArrBase`), `rGamma := bArrBase + n` (`cntBase`),
and `rTail := d + 2`. -/
def csSetupCode : Code .standard 32 := ram[
  rAlpha ← rAuxB + rN;
  rGamma ← rAlpha + rN;
  rTail ← rD + rTwo
]

/-- Zero-fills `cnt[0..d+1]` at `rGamma`. -/
def csZeroCntCode : Code .standard 32 := ram[
  rStamp ← #0;
  while rStamp < rTail do [
    rAddr ← rGamma + rStamp;
    *rAddr ← rZero;
    rStamp ← rStamp + rOne
  ]
]

/-- Counts unplaced vertices (`used[v] = 0`) into `cnt[bMap[v] + 1]`. -/
def csCountBody : Code .standard 32 :=
  .seq (ram[ rAddr ← rQBase + rStamp ])
    (.seq (ram[ rTmp ← *rAddr ])
      (.seq
        (.branch (.eq rTmp rZero)
          (.seq (ram[ rAddr ← rAuxB + rStamp ])
            (.seq (ram[ rU ← *rAddr ])
              (.seq (ram[ rU ← rU + rOne ])
                (.seq (ram[ rAddr ← rGamma + rU ])
                  (.seq (ram[ rW ← *rAddr ])
                    (.seq (ram[ rW ← rW + rOne ]) (ram[ *rAddr ← rW ])))))))
          (ram[ rTmp ← rZero ]))
        (ram[ rStamp ← rStamp + rOne ])))

/-- Stage 2b: histogram counts of `blockedVal` over unplaced vertices. -/
def csCountCode : Code .standard 32 :=
  .seq (ram[ rStamp ← #0 ]) (.loop (.lt rStamp rN) csCountBody)

/-- Stage 2c: prefix sum `cnt[c] := cnt[c] + cnt[c - 1]` for `c = 1 .. d`. -/
def csPrefixBody : Code .standard 32 :=
  .seq (ram[ rU ← rStamp - rOne ])
    (.seq (ram[ rAddr ← rGamma + rU ])
      (.seq (ram[ rW ← *rAddr ])
        (.seq (ram[ rAddr ← rGamma + rStamp ])
          (.seq (ram[ rTmp ← *rAddr ])
            (.seq (ram[ rTmp ← rTmp + rW ])
              (.seq (ram[ *rAddr ← rTmp ]) (ram[ rStamp ← rStamp + rOne ])))))))

/-- Prefix-sum loop over `c = 1 .. d`. -/
def csPrefixCode : Code .standard 32 :=
  .seq (ram[ rStamp ← #1; rTail ← rD + rOne ]) (.loop (.lt rStamp rTail) csPrefixBody)

/-- Stage 2d body: scatters unplaced vertex `v = rStamp` into `bArr[cnt[bMap[v]]++]`. -/
def csScatterBody : Code .standard 32 :=
  .seq (ram[ rAddr ← rQBase + rStamp ])
    (.seq (ram[ rTmp ← *rAddr ])
      (.seq
        (.branch (.eq rTmp rZero)
          (.seq (ram[ rAddr ← rAuxB + rStamp ])
            (.seq (ram[ rU ← *rAddr ])
              (.seq (ram[ rAddr ← rGamma + rU ])
                (.seq (ram[ rW ← *rAddr ])
                  (.seq (ram[ rTmp ← rAlpha + rW ])
                    (.seq (ram[ *rTmp ← rStamp ])
                      (.seq (ram[ rW ← rW + rOne ]) (ram[ *rAddr ← rW ]))))))))
          (ram[ rTmp ← rZero ]))
        (ram[ rStamp ← rStamp + rOne ])))

/-- Stage 2d: scatters all unplaced vertices into `bArr[0..k]` sorted by `bMap`. -/
def csScatterCode : Code .standard 32 :=
  .seq (ram[ rStamp ← #0 ]) (.loop (.lt rStamp rN) csScatterBody)

/-- Full Stage 2 counting-sort code producing `bArr[0..k]` sorted by `bMap`. -/
def countingSortCode : Code .standard 32 :=
  .seq csSetupCode (.seq csZeroCntCode (.seq csCountCode (.seq csPrefixCode csScatterCode)))


/-! ### Memory Layout Context and Verification Proofs -/

/-- Register and memory-layout context for `checkAndBuildCode` on an instance `(g, k)` with
left partial layout `L` stored at `lBase` and membership indicator `used` at `usedBase`. -/
structure CheckMemLayout (g : CSRGraph) (k : ℕ)
    (offBase arcBase outBase lBase usedBase bMapBase L_mem : ℕ) : Prop where
  hk_lo : (g.n - 1) / 2 ≤ k
  hk_hi : k + 1 < g.n
  hOffL : offBase + g.n + 1 ≤ L_mem
  hArcL : arcBase + 2 * g.m ≤ L_mem
  hOutL : outBase + g.n + 2 ≤ L_mem
  hLL : lBase + (g.n - k - 1) ≤ L_mem
  hUsedL : usedBase + g.n ≤ L_mem
  hBMapL : bMapBase + 3 * g.n + 1 ≤ L_mem
  hDisjOut : outBase + g.n + 2 ≤ lBase ∧ lBase + g.n ≤ usedBase ∧
    usedBase + g.n ≤ bMapBase
  hCSRBefore : offBase + g.n + 1 ≤ outBase ∧ arcBase + 2 * g.m ≤ outBase

/-- Predicate characterizing scratch and output addresses writable by `checkAndBuildCode`. -/
def InCheckScratch (g : CSRGraph) (outBase bMapBase a : ℕ) : Prop :=
  (outBase ≤ a ∧ a < outBase + g.n + 2) ∨ (bMapBase ≤ a ∧ a < bMapBase + 3 * g.n + 1)

/-- Register invariant preserved across the per-`L` check-and-build subroutines. -/
structure CheckRegs (g : CSRGraph) (k offBase arcBase outBase lBase usedBase bMapBase : ℕ)
    (x : Data 32) : Prop where
  hZero : x.regs rZero = 0
  hOne : x.regs rOne = 1
  hTwo : x.regs rTwo = 2
  hN : x.regs rN = g.n
  hOff : x.regs rOffBase = offBase
  hArc : x.regs rArcBase = arcBase
  hOut : x.regs rOutBase = outBase
  hL : x.regs rVisBase = lBase
  hUsed : x.regs rQBase = usedBase
  hK : x.regs rK = k
  hD : x.regs rD = g.n - k - 1
  hBMap : x.regs rAuxB = bMapBase

/-- Read-only memory invariant for the CSR graph and active left partial layout `L`. -/
structure CheckMemState (g : CSRGraph) (k offBase arcBase lBase usedBase : ℕ)
    (L : LeftPartialLayout (Fin g.n) k) (mem : ℕ → ℕ) : Prop where
  hcsr : g.HasCSRMem offBase arcBase mem
  hLmem : ∀ i : Fin (Fintype.card (Fin g.n) - k - 1), mem (lBase + i.val) = (L i).val
  hUsedMem : ∀ v : Fin g.n, mem (usedBase + v.val) = if v ∈ Set.range L then 1 else 0

theorem checkMemState_of_keep {g : CSRGraph} {k offBase arcBase outBase lBase usedBase
    bMapBase L_mem : ℕ} {L : LeftPartialLayout (Fin g.n) k} {mem mem' : ℕ → ℕ}
    (hlay : CheckMemLayout g k offBase arcBase outBase lBase usedBase bMapBase L_mem)
    (hm : CheckMemState g k offBase arcBase lBase usedBase L mem)
    (hkeep : ∀ a, ¬ InCheckScratch g outBase bMapBase a → mem' a = mem a) :
    CheckMemState g k offBase arcBase lBase usedBase L mem' := by
  have hd := hlay.hDisjOut
  have hcb := hlay.hCSRBefore
  refine ⟨⟨fun i hi ↦ ?_, fun e he ↦ ?_⟩, fun i ↦ ?_, fun v ↦ ?_⟩
  · rw [hkeep _ (by unfold InCheckScratch; omega)]; exact hm.hcsr.off_eq i hi
  · rw [hkeep _ (by unfold InCheckScratch; rw [g.arcs_length] at he; omega)]
    exact hm.hcsr.arc_eq e he
  · have hi : i.val < g.n - k - 1 := by simpa only [Fintype.card_fin] using i.isLt
    rw [hkeep _ (by unfold InCheckScratch; omega)]; exact hm.hLmem i
  · rw [hkeep _ (by unfold InCheckScratch; have := v.isLt; omega)]; exact hm.hUsedMem v

theorem checkRegs_of_pres {g : CSRGraph} {k offBase arcBase outBase lBase usedBase
    bMapBase : ℕ} {x y : Data 32}
    (hr : CheckRegs g k offBase arcBase outBase lBase usedBase bMapBase x)
    (hpres : ∀ i : Fin 32, i.val < 12 ∨ 28 ≤ i.val → y.regs i = x.regs i) :
    CheckRegs g k offBase arcBase outBase lBase usedBase bMapBase y :=
  ⟨(hpres _ (Or.inl (by decide))).trans hr.hZero,
   (hpres _ (Or.inl (by decide))).trans hr.hOne,
   (hpres _ (Or.inl (by decide))).trans hr.hTwo,
   (hpres _ (Or.inl (by decide))).trans hr.hN,
   (hpres _ (Or.inl (by decide))).trans hr.hOff,
   (hpres _ (Or.inl (by decide))).trans hr.hArc,
   (hpres _ (Or.inl (by decide))).trans hr.hOut,
   (hpres _ (Or.inl (by decide))).trans hr.hL,
   (hpres _ (Or.inl (by decide))).trans hr.hUsed,
   (hpres _ (Or.inr (by decide))).trans hr.hK,
   (hpres _ (Or.inr (by decide))).trans hr.hD,
   (hpres _ (Or.inr (by decide))).trans hr.hBMap⟩

/-- Generic `fill` loop `rStamp ← #0; while rStamp < rLen do [ rAddr ← rBase + rStamp;
*rAddr ← rVal; rStamp ← rStamp + rOne ]` with bounded accesses `< L_mem`. -/
theorem fillLoop_execBounded {w L_mem base len val : ℕ} {rBase rLen rVal : Fin 32}
    (hne1 : rBase ≠ rStamp ∧ rBase ≠ rAddr) (hne2 : rLen ≠ rStamp ∧ rLen ≠ rAddr)
    (hne3 : rVal ≠ rStamp ∧ rVal ≠ rAddr) (x : Data 32)
    (hOne : x.regs rOne = 1) (hB : x.regs rBase = base) (hL : x.regs rLen = len)
    (hV : x.regs rVal = val) (hBL : base + len ≤ L_mem) (hfit : Fits w L_mem) :
    ∃ y, ExecBounded w L_mem
        (ram[
          rStamp ← #0;
          while rStamp < rLen do [
            rAddr ← rBase + rStamp; *rAddr ← rVal; rStamp ← rStamp + rOne
          ]
        ] : Code .standard 32) x y (5 * len + 3) ∧
      (∀ i : Fin 32, i ≠ rStamp ∧ i ≠ rAddr → y.regs i = x.regs i) ∧
      (∀ t < len, y.mem (base + t) = val) ∧
      (∀ a, ¬ (base ≤ a ∧ a < base + len) → y.mem a = x.mem a) := by
  let xs : ℕ → Data 32 := fun i ↦
    ⟨((x.set rStamp i).set rAddr (if i = 0 then x.regs rAddr else base + (i - 1))).regs,
      fun a ↦ if base ≤ a ∧ a < base + i then val else x.mem a⟩
  have h0 : xs 0 = x.set rStamp 0 := by
    ext a
    · simp only [xs, ↓reduceIte, Data.set_regs]
      by_cases ha : a = rAddr
      · subst ha; rw [Function.update_self, Function.update_of_ne (by decide)]
      · rw [Function.update_of_ne ha]
    · simp [xs, Data.set_mem]
  have hstep : ∀ i < len,
      ExecBounded w L_mem
        (ram[ rAddr ← rBase + rStamp; *rAddr ← rVal; rStamp ← rStamp + rOne ] : Code .standard 32)
        (xs i) (xs (i + 1)) 3 := by
    intro i hi
    have hS : (xs i).regs rStamp = i := by wram_simp [xs]
    have hBi : (xs i).regs rBase = base := by
      simp [xs, Data.set_regs, Function.update_of_ne hne1.2, Function.update_of_ne hne1.1, hB]
    have hVi : (xs i).regs rVal = val := by
      simp [xs, Data.set_regs, Function.update_of_ne hne3.2, Function.update_of_ne hne3.1, hV]
    have h1i : (xs i).regs rOne = 1 := by wram_simp [xs, hOne]
    have h1 := execBounded_add (w := w) (L := L_mem) (d := rAddr) hBi hS (hfit.of_le (by omega))
    have h2 := execBounded_store (w := w) (L := L_mem) (a := rAddr) (s := rVal)
      (x := (xs i).set rAddr (base + i)) (by wram_simp; rfl)
      (by simp [Data.set_regs, Function.update_of_ne hne3.2, hVi]; rfl) (by omega)
    have h3 := execBounded_add (w := w) (L := L_mem) (d := rStamp) (i := rStamp) (j := rOne)
      (x := ((xs i).set rAddr (base + i)).write (base + i) val)
      (by wram_simp [hS]; rfl) (by wram_simp [h1i]; rfl) (hfit.of_le (by omega))
    have heq : (((xs i).set rAddr (base + i)).write (base + i) val).set rStamp (i + 1) =
        xs (i + 1) := by
      ext a
      · simp only [xs, Data.set_regs, Data.write_regs, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, Nat.add_sub_cancel]
        by_cases haS : a = rStamp
        · subst haS; simp [Function.update_self]
        · by_cases haA : a = rAddr
          · subst haA; simp [Function.update_self]
          · simp [Function.update_of_ne haS, Function.update_of_ne haA]
      · simp only [xs, Data.set_mem, Data.write_mem]
        by_cases ha : a = base + i
        · subst ha; simp [Function.update_self]
        · rw [Function.update_of_ne ha]; split_ifs <;> omega
    exact (h1.seq (h2.seq (heq ▸ h3))).mono (by omega)
  have hloop : ExecBounded w L_mem
      (.loop (.lt rStamp rLen)
        ram[ rAddr ← rBase + rStamp; *rAddr ← rVal; rStamp ← rStamp + rOne ])
      (xs 0) (xs len) (len * (3 + 2) + 2) :=
    ExecBounded.loop xs len 3
      (fun i hi ↦ by
        simp only [Cond.holds_lt, xs, Data.set_regs, Function.update_of_ne hne2.2,
          Function.update_of_ne hne2.1, hL, Function.update_of_ne (by decide : rStamp ≠ rAddr),
          Function.update_self]
        exact hi)
      (by
        simp only [Cond.holds_lt, xs, Data.set_regs, Function.update_of_ne hne2.2,
          Function.update_of_ne hne2.1, hL, Function.update_of_ne (by decide : rStamp ≠ rAddr),
          Function.update_self, Nat.lt_irrefl, not_false_eq_true])
      hstep
  refine ⟨xs len, ((h0 ▸ execBounded_const (hfit.of_le (Nat.zero_le _))).seq hloop).mono (by omega),
    fun i ⟨h1, h2⟩ ↦ by
      simp [xs, Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2],
    fun t ht ↦ by simp [xs, ht], fun a ha ↦ by simp [xs, ha]⟩

/-- Prefix blocked value after processing `L(0), ..., L(t - 1)`. -/
private def blockedPrefix (g : CSRGraph) (k : ℕ) [DecidableRel g.graph.Adj]
    (L : LeftPartialLayout (Fin g.n) k) (t : ℕ) (w : Fin g.n) : ℕ :=
  match ((List.finRange (Fintype.card (Fin g.n) - k - 1)).take t).find?
      (fun i ↦ decide (g.graph.Adj (L i) w)) with
  | some i => i.val
  | none => g.n - k - 1

private lemma blockedPrefix_zero (g : CSRGraph) (k : ℕ) [DecidableRel g.graph.Adj]
    (L : LeftPartialLayout (Fin g.n) k) (w : Fin g.n) :
    blockedPrefix g k L 0 w = g.n - k - 1 := by
  simp [blockedPrefix]

private lemma blockedPrefix_all (g : CSRGraph) (k : ℕ) [DecidableRel g.graph.Adj]
    (L : LeftPartialLayout (Fin g.n) k) (w : Fin g.n) :
    blockedPrefix g k L (g.n - k - 1) w = blockedVal g.graph k L w := by
  have hcard : Fintype.card (Fin g.n) = g.n := Fintype.card_fin g.n
  have hp_le : blockedPrefix g k L (g.n - k - 1) w ≤ g.n - k - 1 := by
    unfold blockedPrefix
    cases h : ((List.finRange (Fintype.card (Fin g.n) - k - 1)).take (g.n - k - 1)).find?
        (fun i ↦ decide (g.graph.Adj (L i) w)) with
    | none => exact le_rfl
    | some i =>
      have : i.val < g.n - k - 1 := by simpa only [Fintype.card_fin] using i.isLt
      dsimp only; omega
  have hb_le : blockedVal g.graph k L w ≤ g.n - k - 1 := by
    have := blockedVal_le_domainSize g.graph k L w; rwa [hcard] at this
  have htake : (List.finRange (Fintype.card (Fin g.n) - k - 1)).take (g.n - k - 1) =
      List.finRange (Fintype.card (Fin g.n) - k - 1) := by
    rw [List.take_of_length_le]; simp [hcard]
  have hiff : ∀ j < g.n - k - 1,
      blockedPrefix g k L (g.n - k - 1) w ≤ j ↔ blockedVal g.graph k L w ≤ j := by
    intro j hj
    rw [blockedVal_le_iff_blockedMap_le (by rw [hcard]; exact hj), blockedMap_le_iff]
    unfold blockedPrefix; rw [htake]
    cases h : (List.finRange (Fintype.card (Fin g.n) - k - 1)).find?
        (fun i ↦ decide (g.graph.Adj (L i) w)) with
    | none =>
      constructor
      · intro hle; dsimp only at hle; omega
      · rintro ⟨i, _, hadj⟩
        have hfalse := List.find?_eq_none.mp h i (List.mem_finRange i)
        simp [hadj] at hfalse
    | some i₀ =>
      have hadj₀ : g.graph.Adj (L i₀) w := by simpa using List.find?_some h
      constructor
      · intro hle; exact ⟨i₀, hle, hadj₀⟩
      · rintro ⟨i, hij, hadj⟩
        by_contra hgt
        dsimp only at hgt
        rcases List.find?_eq_some_iff_append.mp h with ⟨_, xs, ys, happ, hxs⟩
        have hlen_xs : xs.length = i₀.val := by
          have hget : (List.finRange (Fintype.card (Fin g.n) - k - 1))[xs.length]'(by
              rw [happ]; simp) = i₀ := by simp [happ]
          simpa using congrArg Fin.val hget
        have hi_xs : i.val < xs.length := by omega
        have hi_len : i.val < (List.finRange (Fintype.card (Fin g.n) - k - 1)).length := by
          rw [List.length_finRange]; exact i.isLt
        have himem : i ∈ xs := by
          have h1 : (List.finRange (Fintype.card (Fin g.n) - k - 1))[i.val]'hi_len = i := by simp
          have h2 : (List.finRange (Fintype.card (Fin g.n) - k - 1))[i.val]'hi_len =
              xs[i.val]'hi_xs := by simp [happ, List.getElem_append_left hi_xs]
          rw [← h1, h2]; exact List.getElem_mem hi_xs
        have hfalse := hxs i himem
        simp [hadj] at hfalse
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := (hiff _ (by omega)).mp le_rfl; omega
  · have := (hiff _ (by omega)).mpr le_rfl; omega

private lemma blockedPrefix_succ (g : CSRGraph) (k : ℕ) [DecidableRel g.graph.Adj]
    (L : LeftPartialLayout (Fin g.n) k) {i : ℕ} (hi : i < g.n - k - 1) (w : Fin g.n) :
    blockedPrefix g k L (i + 1) w =
      if blockedPrefix g k L i w = g.n - k - 1 ∧ g.graph.Adj (L ⟨i, by simp; omega⟩) w then i
      else blockedPrefix g k L i w := by
  have hcard : Fintype.card (Fin g.n) = g.n := Fintype.card_fin g.n
  unfold blockedPrefix
  rw [List.take_succ_eq_append_getElem (by simp [hcard]; omega), List.find?_append]
  simp only [List.getElem_finRange]
  cases h : ((List.finRange (Fintype.card (Fin g.n) - k - 1)).take i).find?
      (fun j ↦ decide (g.graph.Adj (L j) w)) with
  | none =>
    simp only [Option.none_or, List.find?_cons, List.find?_nil, true_and]
    by_cases hadj : g.graph.Adj (L ⟨i, by simp; omega⟩) w
    · simp [hadj]
    · simp [hadj]
  | some j =>
    have hj : j.val < g.n - k - 1 := by simpa only [Fintype.card_fin] using j.isLt
    simp only [Option.some_or, show j.val ≠ g.n - k - 1 by omega, false_and, ↓reduceIte]

theorem fillBMapCode_execBounded {w L_mem offBase arcBase outBase lBase usedBase
    bMapBase : ℕ} (g : CSRGraph) {k : ℕ} [DecidableRel g.graph.Adj]
    {L : LeftPartialLayout (Fin g.n) k} (x : Data 32)
    (hlay : CheckMemLayout g k offBase arcBase outBase lBase usedBase bMapBase L_mem)
    (hreg : CheckRegs g k offBase arcBase outBase lBase usedBase bMapBase x)
    (hmem : CheckMemState g k offBase arcBase lBase usedBase L x.mem) (hfit : Fits w L_mem) :
    ∃ y, ExecBounded w L_mem fillBMapCode x y (10 * g.n * g.n + 20 * g.n + 10) ∧
      (∀ i : Fin 32, i.val < 12 ∨ 28 ≤ i.val → y.regs i = x.regs i) ∧
      (∀ v : Fin g.n, y.mem (bMapBase + v.val) = blockedVal g.graph k L v) ∧
      (∀ a, ¬ (bMapBase ≤ a ∧ a < bMapBase + g.n) → y.mem a = x.mem a) := by
  have hd_le_n : g.n - k - 1 ≤ g.n := by omega
  have hbmL : bMapBase + g.n ≤ L_mem := by have := hlay.hBMapL; omega
  obtain ⟨x1, hinit, hx1reg, hx1mem, hx1keep⟩ :=
    fillLoop_execBounded (rBase := rAuxB) (rLen := rN) (rVal := rD)
      (by decide) (by decide) (by decide) x hreg.hOne hreg.hBMap hreg.hN hreg.hD hbmL hfit
  have hx1_reg_pres : ∀ i : Fin 32, i.val < 12 ∨ 28 ≤ i.val → x1.regs i = x.regs i := by
    intro i hi
    refine hx1reg i ⟨?_, ?_⟩ <;> (intro heq; subst heq; simp at hi)
  have hx1_cr := checkRegs_of_pres hreg hx1_reg_pres
  have hx1_cm : CheckMemState g k offBase arcBase lBase usedBase L x1.mem :=
    checkMemState_of_keep hlay hmem fun a ha ↦ hx1keep a (fun h ↦ ha (Or.inr ⟨h.1, by omega⟩))
  -- Inner arc-marking loop for a fixed `i`
  have hmark : ∀ (i : Fin (Fintype.card (Fin g.n) - k - 1)) (z : Data 32) (f : Fin g.n → ℕ),
      CheckRegs g k offBase arcBase outBase lBase usedBase bMapBase z →
      CheckMemState g k offBase arcBase lBase usedBase L z.mem →
      z.regs rStamp = i.val → z.regs rE = g.off (L i).val →
      z.regs rEEnd = g.off ((L i).val + 1) →
      (∀ v : Fin g.n, z.mem (bMapBase + v.val) = f v) →
      ∃ y, ExecBounded w L_mem markBlockedArcsCode z y (10 * (g.adj (L i)).length + 2) ∧
        (∀ r : Fin 32, r.val < 16 ∨ 28 ≤ r.val → y.regs r = z.regs r) ∧
        (∀ v : Fin g.n, y.mem (bMapBase + v.val) =
          if f v = g.n - k - 1 ∧ g.graph.Adj (L i) v then i.val else f v) ∧
        (∀ a, ¬ (bMapBase ≤ a ∧ a < bMapBase + g.n) → y.mem a = z.mem a) := by
    intro i z f hzcr hzcm hzSt hzE hzEE hzf
    set u := L i
    have hoff_succ := g.off_succ u
    have hoff_le := g.off_le (u.val + 1)
    suffices hgen : ∀ (rem e : ℕ) (_ : e + rem = (g.adj u).length) (f0 : Fin g.n → ℕ)
        (z0 : Data 32),
        CheckRegs g k offBase arcBase outBase lBase usedBase bMapBase z0 →
        CheckMemState g k offBase arcBase lBase usedBase L z0.mem →
        z0.regs rStamp = i.val → z0.regs rE = g.off u.val + e →
        z0.regs rEEnd = g.off (u.val + 1) →
        (∀ v : Fin g.n, z0.mem (bMapBase + v.val) = f0 v) →
        ∃ y, ExecBounded w L_mem markBlockedArcsCode z0 y (10 * rem + 2) ∧
          (∀ r : Fin 32, r.val < 16 ∨ 28 ≤ r.val → y.regs r = z0.regs r) ∧
          (∀ v : Fin g.n, y.mem (bMapBase + v.val) =
            if f0 v = g.n - k - 1 ∧ v ∈ (g.adj u).drop e then i.val else f0 v) ∧
          (∀ a, ¬ (bMapBase ≤ a ∧ a < bMapBase + g.n) → y.mem a = z0.mem a) by
      obtain ⟨y, he, hyr, hym, hyk⟩ := hgen (g.adj u).length 0 (Nat.zero_add _) f z hzcr hzcm
        hzSt (by simpa using hzE) hzEE hzf
      refine ⟨y, he, hyr, fun v ↦ ?_, hyk⟩
      simpa [List.drop_zero, g.mem_adj_iff] using hym v
    intro rem
    induction rem with
    | zero =>
      intro e he_sum f0 z0 _ _ _ hz0E hz0EE hz0f
      have hdrop : (g.adj u).drop e = [] := List.drop_eq_nil_of_le (by omega)
      have hnot : ¬ Cond.Holds (.lt rE rEEnd) z0 := by
        simp only [Cond.holds_lt, hz0E, hz0EE, hoff_succ]; omega
      exact ⟨z0, ExecBounded.loop_exit hnot, fun _ _ ↦ rfl,
        fun v ↦ by simp [hdrop, hz0f v], fun _ _ ↦ rfl⟩
    | succ rem ih =>
      intro e he_sum f0 z0 hz0cr hz0cm hz0St hz0E hz0EE hz0f
      have he_lt : e < (g.adj u).length := by omega
      have hcond : Cond.Holds (.lt rE rEEnd) z0 := by
        simp only [Cond.holds_lt, hz0E, hz0EE, hoff_succ]; omega
      set nb := (g.adj u)[e]'he_lt
      have harc_val : z0.mem (arcBase + (g.off u.val + e)) = nb.val := by
        rw [hz0cm.hcsr.arc_eq (g.off u.val + e) (by rw [g.arcs_length]; omega)]
        exact g.arcs_getElem_eq u e he_lt
      have hb1 := execBounded_add (w := w) (L := L_mem) (d := rAddr) hz0cr.hArc hz0E
        (hfit.of_le (by have := hlay.hArcL; omega))
      set a1 := z0.set rAddr (arcBase + (g.off u.val + e))
      have hb2 := execBounded_load (w := w) (L := L_mem) (d := rW) (a := rAddr) (x := a1)
        (by wram_simp [a1]) harc_val (by have := hlay.hArcL; omega)
      set a2 := a1.set rW nb.val
      have hb3 := execBounded_add (w := w) (L := L_mem) (d := rE) (i := rE) (j := rOne) (x := a2)
        (by wram_simp [a2, a1, hz0E]; rfl) (by wram_simp [a2, a1, hz0cr.hOne]; rfl)
        (hfit.of_le (by have := hlay.hArcL; omega))
      set a3 := a2.set rE (g.off u.val + e + 1)
      have hb4 := execBounded_add (w := w) (L := L_mem) (d := rAddr) (i := rAuxB) (j := rW)
        (x := a3) (by wram_simp [a3, a2, a1, hz0cr.hBMap]; rfl) (by wram_simp [a3, a2]; rfl)
        (hfit.of_le (by have := nb.isLt; omega))
      set a4 := a3.set rAddr (bMapBase + nb.val)
      have hb5 := execBounded_load (w := w) (L := L_mem) (d := rTmp) (a := rAddr) (x := a4)
        (by wram_simp [a4]) (show a4.mem (bMapBase + nb.val) = f0 nb from hz0f nb)
        (by have := nb.isLt; omega)
      set a5 := a4.set rTmp (f0 nb)
      set f1 : Fin g.n → ℕ := fun v ↦
        if v = nb ∧ f0 nb = g.n - k - 1 then i.val else f0 v
      have hbr_step : ∃ a6, ExecBounded w L_mem
          (ram[ if rTmp = rD then [ *rAddr ← rStamp ] else [ rTmp ← rZero ] ] : Code .standard 32)
          a5 a6 3 ∧
          (∀ r : Fin 32, r ≠ rTmp → a6.regs r = a5.regs r) ∧
          (∀ v : Fin g.n, a6.mem (bMapBase + v.val) = f1 v) ∧
          (∀ a, ¬ (bMapBase ≤ a ∧ a < bMapBase + g.n) → a6.mem a = z0.mem a) := by
        by_cases hfd : f0 nb = g.n - k - 1
        · have hce : Cond.Holds (.eq rTmp rD) a5 := by
            simp only [Cond.holds_eq]; wram_simp [a5, a4, a3, a2, a1, hz0cr.hD, hfd]
          have hst := execBounded_store (w := w) (L := L_mem) (a := rAddr) (s := rStamp) (x := a5)
            (by wram_simp [a5, a4]; rfl) (by wram_simp [a5, a4, a3, a2, a1, hz0St]; rfl)
            (by have := nb.isLt; omega)
          refine ⟨a5.write (bMapBase + nb.val) i.val,
            (ExecBounded.branch_pos hce hst).mono (by omega), fun _ _ ↦ rfl, fun v ↦ ?_,
            fun a ha ↦ ?_⟩
          · by_cases hv : v = nb
            · subst hv; simp [f1, hfd, Data.write_mem]
            · have hne : bMapBase + v.val ≠ bMapBase + nb.val := fun h ↦ hv (Fin.ext (by omega))
              simp [f1, hv, Data.write_mem, Function.update_of_ne hne, a5, a4, a3, a2, a1, hz0f v]
          · have hne : a ≠ bMapBase + nb.val := fun h ↦ ha ⟨by omega, by have := nb.isLt; omega⟩
            simp [Data.write_mem, Function.update_of_ne hne, a5, a4, a3, a2, a1]
        · have hne : ¬ Cond.Holds (.eq rTmp rD) a5 := by
            simp only [Cond.holds_eq]; wram_simp [a5, a4, a3, a2, a1, hz0cr.hD]; exact hfd
          have hcp := execBounded_copy (w := w) (L := L_mem) (d := rTmp) (s := rZero) (x := a5)
            (by wram_simp [a5, a4, a3, a2, a1, hz0cr.hZero]; rfl)
          refine ⟨a5.set rTmp 0, (ExecBounded.branch_neg hne hcp).mono (by omega),
            fun r hr ↦ by simp [Data.set_regs, Function.update_of_ne hr],
            fun v ↦ by simp [f1, hfd, a5, a4, a3, a2, a1, hz0f v], fun _ _ ↦ rfl⟩
      obtain ⟨a6, ha6b, ha6reg, ha6mem, ha6keep⟩ := hbr_step
      have hbody := (hb1.seq (hb2.seq (hb3.seq (hb4.seq (hb5.seq ha6b))))).mono (T₂ := 8)
        (by omega)
      have ha6_pres : ∀ r : Fin 32, r.val < 16 ∨ 28 ≤ r.val → a6.regs r = z0.regs r := by
        intro r hr
        have hnot : r ≠ rTmp ∧ r ≠ rAddr ∧ r ≠ rE ∧ r ≠ rW := by
          rcases hr with h | h <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> simp at h
        rw [ha6reg r hnot.1]
        simp [a5, a4, a3, a2, a1, Data.set_regs, Function.update_of_ne hnot.1,
          Function.update_of_ne hnot.2.1, Function.update_of_ne hnot.2.2.1,
          Function.update_of_ne hnot.2.2.2]
      have ha6_cr := checkRegs_of_pres hz0cr fun r hr ↦ ha6_pres r (by omega)
      have ha6_cm := checkMemState_of_keep hlay hz0cm fun a ha ↦
        ha6keep a (fun h ↦ ha (Or.inr ⟨h.1, by omega⟩))
      obtain ⟨y, hrest, hyr, hym, hyk⟩ :=
        ih (e + 1) (by omega) f1 a6 ha6_cr ha6_cm
          ((ha6_pres rStamp (Or.inl (by decide))).trans hz0St)
          (by rw [ha6reg rE (by decide)]; wram_simp [a5, a4, a3]; omega)
          (by rw [ha6reg rEEnd (by decide)]; wram_simp [a5, a4, a3, a2, a1, hz0EE]) ha6mem
      refine ⟨y, (ExecBounded.loop_iter hcond hbody hrest).mono (by omega),
        fun r hr ↦ (hyr r hr).trans (ha6_pres r hr), fun v ↦ ?_,
        fun a ha ↦ (hyk a ha).trans (ha6keep a ha)⟩
      simp only [hym v, List.drop_eq_getElem_cons he_lt, List.mem_cons]
      by_cases hvn : v = nb
      · rw [hvn]
        by_cases hfd : f0 nb = g.n - k - 1
        · have hi_ne : i.val ≠ g.n - k - 1 := by
            have : i.val < g.n - k - 1 := by simpa only [Fintype.card_fin] using i.isLt
            omega
          simp [f1, nb, hfd, hi_ne]
        · simp [f1, nb, hfd]
      · simp [f1, nb, hvn]
  -- Outer loop over i = 0 .. d - 1
  have hst0 := execBounded_const (w := w) (L := L_mem) (d := rStamp) (x := x1)
    (hfit.of_le (Nat.zero_le _))
  set x2 := x1.set rStamp 0
  have houter : ∀ (rem i : ℕ) (_ : i + rem = g.n - k - 1) (z : Data 32),
      CheckRegs g k offBase arcBase outBase lBase usedBase bMapBase z →
      CheckMemState g k offBase arcBase lBase usedBase L z.mem →
      z.regs rStamp = i →
      (∀ v : Fin g.n, z.mem (bMapBase + v.val) = blockedPrefix g k L i v) →
      (∀ r : Fin 32, r.val < 12 ∨ 28 ≤ r.val → z.regs r = x.regs r) →
      (∀ a, ¬ (bMapBase ≤ a ∧ a < bMapBase + g.n) → z.mem a = x.mem a) →
      ∃ y, ExecBounded w L_mem
          (.loop (.lt rStamp rD)
            (.seq (ram[ rAddr ← rVisBase + rStamp ])
              (.seq (ram[ rU ← *rAddr ])
                (.seq (ram[ rAddr ← rOffBase + rU ])
                  (.seq (ram[ rE ← *rAddr ])
                    (.seq (ram[ rAddr ← rAddr + rOne ])
                      (.seq (ram[ rEEnd ← *rAddr ])
                        (.seq markBlockedArcsCode (ram[ rStamp ← rStamp + rOne ])))))))))
          z y (rem * (10 * g.n + 12) + 2) ∧
        (∀ r : Fin 32, r.val < 12 ∨ 28 ≤ r.val → y.regs r = x.regs r) ∧
        (∀ v : Fin g.n, y.mem (bMapBase + v.val) = blockedVal g.graph k L v) ∧
        (∀ a, ¬ (bMapBase ≤ a ∧ a < bMapBase + g.n) → y.mem a = x.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro i hsum z hzcr _ hzSt hzb hzreg hzkeep
      have hi : i = g.n - k - 1 := by omega
      subst hi
      have hnot : ¬ Cond.Holds (.lt rStamp rD) z := by simp [Cond.holds_lt, hzSt, hzcr.hD]
      exact ⟨z, (ExecBounded.loop_exit hnot).mono (by omega), hzreg,
        fun v ↦ (hzb v).trans (blockedPrefix_all g k L v), hzkeep⟩
    | succ rem ih =>
      intro i hsum z hzcr hzcm hzSt hzb hzreg hzkeep
      have hi_lt : i < g.n - k - 1 := by omega
      let fi : Fin (Fintype.card (Fin g.n) - k - 1) := ⟨i, by simp; omega⟩
      have hcond : Cond.Holds (.lt rStamp rD) z := by simp [Cond.holds_lt, hzSt, hzcr.hD, hi_lt]
      have hs1 := execBounded_add (w := w) (L := L_mem) (d := rAddr) hzcr.hL hzSt
        (hfit.of_le (by have := hlay.hLL; omega))
      set z1 := z.set rAddr (lBase + i)
      have hs2 := execBounded_load (w := w) (L := L_mem) (d := rU) (a := rAddr) (x := z1)
        (by wram_simp [z1]; rfl) (hzcm.hLmem fi)
        (by have := hlay.hLL; change lBase + i < L_mem; omega)
      set z2 := z1.set rU (L fi).val
      have hs3 := execBounded_add (w := w) (L := L_mem) (d := rAddr) (i := rOffBase) (j := rU)
        (x := z2) (by wram_simp [z2, z1, hzcr.hOff]; rfl) (by wram_simp [z2]; rfl)
        (hfit.of_le (by have := (L fi).isLt; have := hlay.hOffL; omega))
      set z3 := z2.set rAddr (offBase + (L fi).val)
      have hs4 := execBounded_load (w := w) (L := L_mem) (d := rE) (a := rAddr) (x := z3)
        (by wram_simp [z3]) (hzcm.hcsr.off_eq (L fi).val (Nat.le_of_lt (L fi).isLt))
        (by have := (L fi).isLt; have := hlay.hOffL; omega)
      set z4 := z3.set rE (g.off (L fi).val)
      have hs5 := execBounded_add (w := w) (L := L_mem) (d := rAddr) (i := rAddr) (j := rOne)
        (x := z4) (by wram_simp [z4, z3]; rfl) (by wram_simp [z4, z3, z2, z1, hzcr.hOne]; rfl)
        (hfit.of_le (by have := (L fi).isLt; have := hlay.hOffL; omega))
      set z5 := z4.set rAddr (offBase + (L fi).val + 1)
      have hs6 := execBounded_load (w := w) (L := L_mem) (d := rEEnd) (a := rAddr) (x := z5)
        (by wram_simp [z5])
        (show z5.mem (offBase + (L fi).val + 1) = g.off ((L fi).val + 1) by
          rw [Nat.add_assoc]; exact hzcm.hcsr.off_eq ((L fi).val + 1) (L fi).isLt)
        (by have := (L fi).isLt; have := hlay.hOffL; omega)
      set z6 := z5.set rEEnd (g.off ((L fi).val + 1))
      have hz6_pres : ∀ r : Fin 32, r.val < 16 ∨ 28 ≤ r.val → z6.regs r = z.regs r := by
        intro r hr
        have hnot : r ≠ rEEnd ∧ r ≠ rAddr ∧ r ≠ rE ∧ r ≠ rU := by
          rcases hr with h | h <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> simp at h
        simp [z6, z5, z4, z3, z2, z1, Data.set_regs, Function.update_of_ne hnot.1,
          Function.update_of_ne hnot.2.1, Function.update_of_ne hnot.2.2.1,
          Function.update_of_ne hnot.2.2.2]
      obtain ⟨z7, hmk, hz7reg, hz7mem, hz7keep⟩ :=
        hmark fi z6 (blockedPrefix g k L i)
          (checkRegs_of_pres hzcr fun r hr ↦ hz6_pres r (by omega))
          hzcm ((hz6_pres rStamp (Or.inl (by decide))).trans hzSt)
          (by wram_simp [z6, z5, z4]) (by wram_simp [z6]) hzb
      have hs8 := execBounded_add (w := w) (L := L_mem) (d := rStamp) (i := rStamp) (j := rOne)
        (x := z7) ((hz7reg rStamp (Or.inl (by decide))).trans
          ((hz6_pres rStamp (Or.inl (by decide))).trans hzSt))
        ((hz7reg rOne (Or.inl (by decide))).trans
          ((hz6_pres rOne (Or.inl (by decide))).trans hzcr.hOne))
        (hfit.of_le (by have := hlay.hLL; omega))
      set z8 := z7.set rStamp (i + 1)
      have hz8_pres : ∀ r : Fin 32, r.val < 12 ∨ 28 ≤ r.val → z8.regs r = z.regs r := by
        intro r hr
        have hne : r ≠ rStamp := by rcases hr with h | h <;> intro heq <;> subst heq <;> simp at h
        rw [Data.set_regs_of_ne hne, hz7reg r (by omega), hz6_pres r (by omega)]
      have hbody := hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq (hmk.seq hs8))))))
      obtain ⟨y, hrest, hyr, hym, hyk⟩ :=
        ih (i + 1) (by omega) z8 (checkRegs_of_pres hzcr hz8_pres)
          (checkMemState_of_keep hlay hzcm fun a ha ↦
            hz7keep a (fun h ↦ ha (Or.inr ⟨h.1, by omega⟩)))
          (by wram_simp [z8])
          (fun v ↦ by
            change z7.mem (bMapBase + v.val) = blockedPrefix g k L (i + 1) v
            rw [hz7mem v, blockedPrefix_succ g k L hi_lt v])
          (fun r hr ↦ (hz8_pres r hr).trans (hzreg r hr))
          (fun a ha ↦ (hz7keep a ha).trans (hzkeep a ha))
      have hdeg_le : (g.adj (L fi)).length ≤ g.n := g.adj_length_le_n (L fi)
      exact ⟨y, (ExecBounded.loop_iter hcond hbody hrest).mono (by ring_nf; omega), hyr, hym, hyk⟩
  have hx2_pres : ∀ r : Fin 32, r.val < 12 ∨ 28 ≤ r.val → x2.regs r = x.regs r := by
    intro r hr
    have hne : r ≠ rStamp := by rcases hr with h | h <;> intro heq <;> subst heq <;> simp at h
    rw [Data.set_regs_of_ne hne, hx1_reg_pres r hr]
  obtain ⟨y, hloop, hyr, hym, hyk⟩ :=
    houter (g.n - k - 1) 0 (Nat.zero_add _) x2 (checkRegs_of_pres hreg hx2_pres) hx1_cm
      (by wram_simp [x2]) (fun v ↦ by rw [blockedPrefix_zero]; exact hx1mem v.val v.isLt)
      hx2_pres hx1keep
  have hdn_mul : (g.n - k - 1) * (10 * g.n + 12) ≤ 10 * g.n * g.n + 12 * g.n := by
    calc (g.n - k - 1) * (10 * g.n + 12) ≤ g.n * (10 * g.n + 12) := Nat.mul_le_mul_right _ hd_le_n
      _ = 10 * g.n * g.n + 12 * g.n := by ring
  exact ⟨y, (hinit.seq (hst0.seq hloop)).mono (by omega), hyr, hym, hyk⟩

/-! ### Counting Sort Specification & Stage 2 Proof -/

private def csBucket (g : CSRGraph) (k : ℕ) [DecidableRel g.graph.Adj]
    (L : LeftPartialLayout (Fin g.n) k) (c : ℕ) : List (Fin g.n) :=
  (List.finRange g.n).filter fun v ↦ decide (v ∉ Set.range L ∧ blockedVal g.graph k L v = c)

private def csBucketTake (g : CSRGraph) (k : ℕ) [DecidableRel g.graph.Adj]
    (L : LeftPartialLayout (Fin g.n) k) (c t : ℕ) : List (Fin g.n) :=
  ((List.finRange g.n).take t).filter fun v ↦
    decide (v ∉ Set.range L ∧ blockedVal g.graph k L v = c)

private def csBucketStart (g : CSRGraph) (k : ℕ) [DecidableRel g.graph.Adj]
    (L : LeftPartialLayout (Fin g.n) k) (c : ℕ) : ℕ :=
  ((List.range c).flatMap (csBucket g k L)).length

/-- Canonical counting-sort output ordering of the unplaced vertices `V \ im(L)` by `blockedVal`. -/
def countingSortArr (g : CSRGraph) (k : ℕ) [DecidableRel g.graph.Adj]
    (L : LeftPartialLayout (Fin g.n) k) : List (Fin g.n) :=
  (List.range (g.n - k)).flatMap (csBucket g k L)

private lemma csBucketTake_zero (g : CSRGraph) (k : ℕ) [DecidableRel g.graph.Adj]
    (L : LeftPartialLayout (Fin g.n) k) (c : ℕ) :
    csBucketTake g k L c 0 = [] := by
  simp [csBucketTake]

private lemma csBucketTake_all (g : CSRGraph) (k : ℕ) [DecidableRel g.graph.Adj]
    (L : LeftPartialLayout (Fin g.n) k) (c : ℕ) :
    csBucketTake g k L c g.n = csBucket g k L c := by
  simp [csBucketTake, csBucket, List.take_of_length_le]

private lemma csBucketTake_succ (g : CSRGraph) (k : ℕ) [DecidableRel g.graph.Adj]
    (L : LeftPartialLayout (Fin g.n) k) (c : ℕ) {t : ℕ} (ht : t < g.n) :
    csBucketTake g k L c (t + 1) =
      if (⟨t, ht⟩ : Fin g.n) ∉ Set.range L ∧ blockedVal g.graph k L ⟨t, ht⟩ = c then
        csBucketTake g k L c t ++ [⟨t, ht⟩]
      else csBucketTake g k L c t := by
  unfold csBucketTake
  rw [List.take_succ_eq_append_getElem (by simp; omega), List.filter_append]
  simp only [List.getElem_finRange, Fin.cast_mk, List.filter_cons, List.filter_nil,
    decide_eq_true_eq]
  split_ifs <;> simp

private lemma csBucketTake_length_le (g : CSRGraph) (k : ℕ) [DecidableRel g.graph.Adj]
    (L : LeftPartialLayout (Fin g.n) k) (c t : ℕ) :
    (csBucketTake g k L c t).length ≤ (csBucket g k L c).length := by
  have hsub := List.take_prefix t (List.finRange g.n)
  exact (hsub.filter _).length_le

private lemma csBucketStart_zero (g : CSRGraph) (k : ℕ) [DecidableRel g.graph.Adj]
    (L : LeftPartialLayout (Fin g.n) k) : csBucketStart g k L 0 = 0 := by
  simp [csBucketStart]

private lemma csBucketStart_succ (g : CSRGraph) (k : ℕ) [DecidableRel g.graph.Adj]
    (L : LeftPartialLayout (Fin g.n) k) (c : ℕ) :
    csBucketStart g k L (c + 1) = csBucketStart g k L c + (csBucket g k L c).length := by
  unfold csBucketStart
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]

private lemma csBucketStart_mono (g : CSRGraph) (k : ℕ) [DecidableRel g.graph.Adj]
    (L : LeftPartialLayout (Fin g.n) k) {c₁ c₂ : ℕ} (h : c₁ ≤ c₂) :
    csBucketStart g k L c₁ ≤ csBucketStart g k L c₂ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  induction r with
  | zero => simp
  | succ r ih => rw [← Nat.add_assoc, csBucketStart_succ]; omega

theorem isBlockedArr_countingSortArr (g : CSRGraph) {k : ℕ} [DecidableRel g.graph.Adj]
    (hk_hi : k + 1 < g.n) (L : LeftPartialLayout (Fin g.n) k) :
    IsBlockedArr g.graph k L (countingSortArr g k L) := by
  have hdom : Fintype.card (Fin g.n) - k - 1 = g.n - k - 1 := by simp
  have hrange_eq : g.n - k = (g.n - k - 1) + 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · unfold countingSortArr
    rw [List.nodup_flatMap]
    refine ⟨fun c _ ↦ (List.nodup_finRange g.n).filter _, ?_⟩
    exact (List.nodup_range (n := g.n - k)).pairwise_of_forall_ne fun c₁ _ c₂ _ hne ↦ by
      intro v hv1 hv2
      simp only [csBucket, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        at hv1 hv2
      exact hne (hv1.2.symm.trans hv2.2)
  · intro v
    simp only [countingSortArr, List.mem_flatMap, List.mem_range, csBucket, List.mem_filter,
      List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨_, _, hnot, _⟩; exact hnot
    · intro hnot
      have hle := blockedVal_le_domainSize g.graph k L v
      rw [hdom] at hle
      exact ⟨blockedVal g.graph k L v, by omega, hnot, rfl⟩
  · unfold countingSortArr
    rw [List.pairwise_flatMap]
    refine ⟨fun c _ ↦ ?_, ?_⟩
    · refine List.Pairwise.imp_of_mem (fun {a b} ha hb _ ↦ ?_) ((List.nodup_finRange g.n).filter _)
      simp only [csBucket, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        at ha hb
      exact blockedVal_le_blockedVal_iff.mp (by omega)
    · refine List.Pairwise.imp (fun {c₁ c₂} hlt a ha b hb ↦ ?_) (List.pairwise_lt_range)
      simp only [csBucket, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        at ha hb
      exact blockedVal_le_blockedVal_iff.mp (by omega)

private lemma countingSortArr_getElem_eq (g : CSRGraph) {k : ℕ} [DecidableRel g.graph.Adj]
    (hk_hi : k + 1 < g.n) (L : LeftPartialLayout (Fin g.n) k)
    {c t : ℕ} (hc : c ≤ g.n - k - 1) (ht : t < (csBucket g k L c).length) :
    (countingSortArr g k L)[csBucketStart g k L c + t]'(by
      have h1 : csBucketStart g k L (c + 1) ≤ (countingSortArr g k L).length := by
        have hlen : (countingSortArr g k L).length = csBucketStart g k L (g.n - k) := rfl
        rw [hlen]; exact csBucketStart_mono g k L (by omega)
      rw [csBucketStart_succ] at h1; omega) = (csBucket g k L c)[t]'ht := by
  have hsplit : List.range (g.n - k) =
      List.range c ++ [c] ++ (List.range (g.n - k)).drop (c + 1) := by
    have h1 := (List.take_append_drop c (List.range (g.n - k))).symm
    have h2 : (List.range (g.n - k)).take c = List.range c := by
      rw [List.take_range]; simp [Nat.min_eq_left (by omega : c ≤ g.n - k)]
    have h3 : (List.range (g.n - k)).drop c = c :: (List.range (g.n - k)).drop (c + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
    rw [h2, h3] at h1; simpa [List.append_assoc] using h1
  have harr : countingSortArr g k L =
      (List.range c).flatMap (csBucket g k L) ++ csBucket g k L c ++
        ((List.range (g.n - k)).drop (c + 1)).flatMap (csBucket g k L) := by
    unfold countingSortArr
    conv_lhs => rw [hsplit]
    simp [List.flatMap_append, List.append_assoc]
  have hlt1 : csBucketStart g k L c + t <
      ((List.range c).flatMap (csBucket g k L) ++ csBucket g k L c).length := by
    rw [List.length_append]; change csBucketStart g k L c + t < csBucketStart g k L c + _; omega
  simp only [harr, List.getElem_append_left hlt1]
  have hge : ((List.range c).flatMap (csBucket g k L)).length ≤ csBucketStart g k L c + t := by
    change csBucketStart g k L c ≤ _; omega
  rw [List.getElem_append_right hge]
  simp [csBucketStart]

private lemma countingSortArr_exists_bucket (g : CSRGraph) {k : ℕ} [DecidableRel g.graph.Adj]
    (hk_hi : k + 1 < g.n) (L : LeftPartialLayout (Fin g.n) k)
    {idx : ℕ} (hidx : idx < (countingSortArr g k L).length) :
    ∃ c ≤ g.n - k - 1, ∃ t < (csBucket g k L c).length,
      idx = csBucketStart g k L c + t := by
  have hlen : (countingSortArr g k L).length = csBucketStart g k L (g.n - k) := rfl
  rw [hlen] at hidx
  suffices h : ∀ m ≤ g.n - k, idx < csBucketStart g k L m →
      ∃ c < m, ∃ t < (csBucket g k L c).length,
        idx = csBucketStart g k L c + t by
    obtain ⟨c, hc, t, ht, heq⟩ := h (g.n - k) le_rfl hidx
    exact ⟨c, by omega, t, ht, heq⟩
  intro m
  induction m with
  | zero => intro _ h; rw [csBucketStart_zero] at h; omega
  | succ m ih =>
    intro hm hlt
    by_cases hprev : idx < csBucketStart g k L m
    · obtain ⟨c, hc, t, ht, heq⟩ := ih (by omega) hprev
      exact ⟨c, by omega, t, ht, heq⟩
    · rw [csBucketStart_succ] at hlt
      exact ⟨m, by omega, idx - csBucketStart g k L m, by omega, by omega⟩

theorem countingSortCode_execBounded {w L_mem offBase arcBase outBase lBase usedBase
    bMapBase : ℕ} (g : CSRGraph) {k : ℕ} [DecidableRel g.graph.Adj]
    {L : LeftPartialLayout (Fin g.n) k} (x : Data 32)
    (hlay : CheckMemLayout g k offBase arcBase outBase lBase usedBase bMapBase L_mem)
    (hreg : CheckRegs g k offBase arcBase outBase lBase usedBase bMapBase x)
    (hmem : CheckMemState g k offBase arcBase lBase usedBase L x.mem)
    (hbMap : ∀ v : Fin g.n, x.mem (bMapBase + v.val) = blockedVal g.graph k L v)
    (hfit : Fits w L_mem) :
    let arr := countingSortArr g k L
    ∃ y, ExecBounded w L_mem countingSortCode x y (55 * g.n + 35) ∧
      (∀ i : Fin 32, i.val < 12 ∨ 28 ≤ i.val → y.regs i = x.regs i) ∧
      y.regs rAlpha = bMapBase + g.n ∧ y.regs rGamma = bMapBase + 2 * g.n ∧
      (∀ t (ht : t < arr.length), y.mem (bMapBase + g.n + t) = (arr[t]'ht).val) ∧
      (∀ a, ¬ (bMapBase + g.n ≤ a ∧ a < bMapBase + 3 * g.n + 1) → y.mem a = x.mem a) := by
  intro arr
  have hk_hi := hlay.hk_hi
  have harr_ok := isBlockedArr_countingSortArr g hk_hi L
  have harr_len : arr.length = k + 1 := harr_ok.length_eq (by simp; omega)
  have hd_le_n : g.n - k - 1 ≤ g.n := by omega
  have hbmL := hlay.hBMapL
  set bArrBase := bMapBase + g.n
  set cntBase := bMapBase + 2 * g.n
  have hcntL : cntBase + (g.n - k - 1 + 2) ≤ L_mem := by omega
  -- 2a. Setup registers rAlpha, rGamma, rTail (3 ops, reg-only)
  set x1 := ((x.set rAlpha bArrBase).set rGamma cntBase).set rTail (g.n - k - 1 + 2)
  have hp_setup : ExecBounded w L_mem csSetupCode x x1 3 := by
    refine ExecBounded.of_execWithin_regOnly (by decide) (WP.execWithin ?_)
    have hf1 : Fits w (bMapBase + g.n) := hfit.of_le (by omega)
    have hf2 : Fits w (bMapBase + g.n + g.n) := hfit.of_le (by omega)
    have hf3 : Fits w (g.n - k - 1 + 2) := hfit.of_le (by omega)
    unfold csSetupCode
    wram_exec [hreg.hBMap, hreg.hN, hreg.hD, hreg.hTwo, hf1, hf2, hf3]
    ext a
    · simp only [x1, bArrBase, cntBase, Data.set_regs]
      by_cases h1 : a = rTail
      · subst h1; simp
      · by_cases h2 : a = rGamma
        · subst h2; simp; omega
        · by_cases h3 : a = rAlpha
          · subst h3; simp
          · simp [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
    · rfl
  -- 2b. Zero cnt[0..d+1]
  obtain ⟨x2, hp_zero, hx2reg, hx2cnt, hx2keep⟩ :=
    fillLoop_execBounded (rBase := rGamma) (rLen := rTail) (rVal := rZero)
      (by decide) (by decide) (by decide) x1 (by wram_simp [x1, hreg.hOne])
      (by wram_simp [x1]) (by wram_simp [x1]) (by wram_simp [x1, hreg.hZero]; rfl) hcntL hfit
  have hx2_pres : ∀ i : Fin 32, i.val < 14 ∨ 28 ≤ i.val → x2.regs i = x1.regs i := by
    intro i hi
    refine hx2reg i ⟨?_, ?_⟩ <;> (intro heq; subst heq; simp at hi)
  have hx2_pres_x : ∀ i : Fin 32, i.val < 12 ∨ 28 ≤ i.val → x2.regs i = x.regs i := by
    intro i hi
    rw [hx2_pres i (by omega)]
    have hnot : i ≠ rTail ∧ i ≠ rGamma ∧ i ≠ rAlpha := by
      rcases hi with h | h <;> refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> simp at h
    simp [x1, Data.set_regs, Function.update_of_ne hnot.1,
      Function.update_of_ne hnot.2.1, Function.update_of_ne hnot.2.2]
  have hx2_cm := checkMemState_of_keep hlay hmem fun a ha ↦
    hx2keep a (fun h ↦ ha (Or.inr ⟨by omega, by omega⟩))
  have hx2_bMap : ∀ v : Fin g.n, x2.mem (bMapBase + v.val) = blockedVal g.graph k L v := fun v ↦ by
    rw [hx2keep _ (by have := v.isLt; omega)]; exact hbMap v
  -- 2c. Count frequencies into cnt[c + 1]
  have hp_count_init := execBounded_const (w := w) (L := L_mem) (d := rStamp) (x := x2)
    (hfit.of_le (Nat.zero_le _))
  set x3 := x2.set rStamp 0
  have hcount_loop : ∀ (rem t : ℕ) (_ : t + rem = g.n) (z : Data 32),
      CheckRegs g k offBase arcBase outBase lBase usedBase bMapBase z →
      CheckMemState g k offBase arcBase lBase usedBase L z.mem →
      z.regs rAlpha = bArrBase → z.regs rGamma = cntBase → z.regs rStamp = t →
      z.mem cntBase = 0 →
      (∀ c ≤ g.n - k - 1, z.mem (cntBase + (c + 1)) = (csBucketTake g k L c t).length) →
      (∀ v : Fin g.n, z.mem (bMapBase + v.val) = blockedVal g.graph k L v) →
      (∀ i : Fin 32, i.val < 14 ∨ 28 ≤ i.val → z.regs i = x1.regs i) →
      (∀ a, ¬ (cntBase ≤ a ∧ a < cntBase + (g.n - k - 1 + 2)) → z.mem a = x.mem a) →
      ∃ y, ExecBounded w L_mem (.loop (.lt rStamp rN) csCountBody) z y (rem * 16 + 2) ∧
        (∀ i : Fin 32, i.val < 14 ∨ 28 ≤ i.val → y.regs i = x1.regs i) ∧
        y.mem cntBase = 0 ∧
        (∀ c ≤ g.n - k - 1, y.mem (cntBase + (c + 1)) = (csBucket g k L c).length) ∧
        (∀ a, ¬ (cntBase ≤ a ∧ a < cntBase + (g.n - k - 1 + 2)) → y.mem a = x.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro t hsum z hzcr _ _ _ hzSt hz0 hzcnt _ hzreg hzkeep
      have ht : t = g.n := by omega
      subst ht
      have hnot : ¬ Cond.Holds (.lt rStamp rN) z := by simp [Cond.holds_lt, hzSt, hzcr.hN]
      exact ⟨z, (ExecBounded.loop_exit hnot).mono (by omega), hzreg, hz0,
        fun c hc ↦ (hzcnt c hc).trans (by rw [csBucketTake_all]), hzkeep⟩
    | succ rem ih =>
      intro t hsum z hzcr hzcm hzA hzG hzSt hz0 hzcnt hzbm hzreg hzkeep
      have ht_lt : t < g.n := by omega
      let vt : Fin g.n := ⟨t, ht_lt⟩
      have hcond : Cond.Holds (.lt rStamp rN) z := by simp [Cond.holds_lt, hzSt, hzcr.hN, ht_lt]
      have hs1 := execBounded_add (w := w) (L := L_mem) (d := rAddr) hzcr.hUsed hzSt
        (hfit.of_le (by have := hlay.hUsedL; omega))
      set z1 := z.set rAddr (usedBase + t)
      have hs2 := execBounded_load (w := w) (L := L_mem) (d := rTmp) (a := rAddr) (x := z1)
        (by wram_simp [z1]; rfl) (hzcm.hUsedMem vt) (by have := hlay.hUsedL; omega)
      set z2 := z1.set rTmp (if vt ∈ Set.range L then 1 else 0)
      have hbr_step : ∃ z3, ExecBounded w L_mem
          (.branch (.eq rTmp rZero)
            (.seq (ram[ rAddr ← rAuxB + rStamp ])
              (.seq (ram[ rU ← *rAddr ])
                (.seq (ram[ rU ← rU + rOne ])
                  (.seq (ram[ rAddr ← rGamma + rU ])
                    (.seq (ram[ rW ← *rAddr ])
                      (.seq (ram[ rW ← rW + rOne ]) (ram[ *rAddr ← rW ])))))))
            (ram[ rTmp ← rZero ])) z2 z3 10 ∧
          (∀ i : Fin 32, i.val < 16 ∨ 28 ≤ i.val → z3.regs i = z2.regs i) ∧
          z3.mem cntBase = 0 ∧
          (∀ c ≤ g.n - k - 1, z3.mem (cntBase + (c + 1)) = (csBucketTake g k L c (t + 1)).length) ∧
          (∀ a, ¬ (cntBase ≤ a ∧ a < cntBase + (g.n - k - 1 + 2)) → z3.mem a = z.mem a) := by
        by_cases hmemL : vt ∈ Set.range L
        · have hnot0 : ¬ Cond.Holds (.eq rTmp rZero) z2 := by
            simp only [Cond.holds_eq]; wram_simp [z2, z1, hzcr.hZero, hmemL]
          have hcp := execBounded_copy (w := w) (L := L_mem) (d := rTmp) (s := rZero) (x := z2)
            (by wram_simp [z2, z1, hzcr.hZero]; rfl)
          refine ⟨z2.set rTmp 0, (ExecBounded.branch_neg hnot0 hcp).mono (by omega), ?_, hz0,
            fun c hc ↦ ?_, fun _ _ ↦ rfl⟩
          · intro i hi
            have hne : i ≠ rTmp := by rcases hi with h | h <;> intro heq <;> subst heq <;> simp at h
            simp [Data.set_regs, Function.update_of_ne hne]
          · rw [csBucketTake_succ g k L c ht_lt]
            have hnot : ¬ ((⟨t, ht_lt⟩ : Fin g.n) ∉ Set.range L ∧
                blockedVal g.graph k L ⟨t, ht_lt⟩ = c) := fun h ↦ h.1 hmemL
            simp only [hnot, ↓reduceIte]; exact hzcnt c hc
        · have hce0 : Cond.Holds (.eq rTmp rZero) z2 := by
            simp only [Cond.holds_eq]; wram_simp [z2, z1, hzcr.hZero, hmemL]
          set c0 := blockedVal g.graph k L vt
          have hc0_le : c0 ≤ g.n - k - 1 := by
            have := blockedVal_le_domainSize g.graph k L vt; simpa using this
          have hc_cnt_le : (csBucketTake g k L c0 t).length ≤ g.n :=
            (List.length_filter_le _ _).trans (by simp)
          have hb1 := execBounded_add (w := w) (L := L_mem) (d := rAddr) (i := rAuxB) (j := rStamp)
            (x := z2) (by wram_simp [z2, z1, hzcr.hBMap]; rfl) (by wram_simp [z2, z1, hzSt]; rfl)
            (hfit.of_le (by omega))
          set b1 := z2.set rAddr (bMapBase + t)
          have hb2 := execBounded_load (w := w) (L := L_mem) (d := rU) (a := rAddr) (x := b1)
            (by wram_simp [b1]) (show b1.mem (bMapBase + t) = c0 from hzbm vt) (by omega)
          set b2 := b1.set rU c0
          have hb3 := execBounded_add (w := w) (L := L_mem) (d := rU) (i := rU) (j := rOne)
            (x := b2) (by wram_simp [b2]; rfl) (by wram_simp [b2, b1, z2, z1, hzcr.hOne]; rfl)
            (hfit.of_le (by omega))
          set b3 := b2.set rU (c0 + 1)
          have hb4 := execBounded_add (w := w) (L := L_mem) (d := rAddr) (i := rGamma) (j := rU)
            (x := b3) (by wram_simp [b3, b2, b1, z2, z1, hzG]; rfl) (by wram_simp [b3]; rfl)
            (hfit.of_le (by omega))
          set b4 := b3.set rAddr (cntBase + (c0 + 1))
          have hb5 := execBounded_load (w := w) (L := L_mem) (d := rW) (a := rAddr) (x := b4)
            (by wram_simp [b4])
            (show b4.mem (cntBase + (c0 + 1)) = (csBucketTake g k L c0 t).length from
              hzcnt c0 hc0_le)
            (by omega)
          set b5 := b4.set rW (csBucketTake g k L c0 t).length
          have hb6 := execBounded_add (w := w) (L := L_mem) (d := rW) (i := rW) (j := rOne)
            (x := b5) (by wram_simp [b5]; rfl)
            (by wram_simp [b5, b4, b3, b2, b1, z2, z1, hzcr.hOne]; rfl) (hfit.of_le (by omega))
          set b6 := b5.set rW ((csBucketTake g k L c0 t).length + 1)
          have hb7 := execBounded_store (w := w) (L := L_mem) (a := rAddr) (s := rW) (x := b6)
            (by wram_simp [b6, b5, b4]; rfl) (by wram_simp [b6]; rfl) (by omega)
          set b7 := b6.write (cntBase + (c0 + 1)) ((csBucketTake g k L c0 t).length + 1)
          refine ⟨b7, (ExecBounded.branch_pos hce0
            (hb1.seq (hb2.seq (hb3.seq (hb4.seq (hb5.seq (hb6.seq hb7))))))).mono (by omega),
            ?_, ?_, fun c hc ↦ ?_, fun a ha ↦ ?_⟩
          · intro i hi
            have hnot : i ≠ rW ∧ i ≠ rAddr ∧ i ≠ rU := by
              rcases hi with h | h <;> refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> simp at h
            simp [b7, b6, b5, b4, b3, b2, b1, Data.set_regs, Data.write_regs,
              Function.update_of_ne hnot.1, Function.update_of_ne hnot.2.1,
              Function.update_of_ne hnot.2.2]
          · simp [b7, b6, b5, b4, b3, b2, b1, z2, z1, Data.write_mem, Data.set_mem, hz0]
          · rw [csBucketTake_succ g k L c ht_lt]
            by_cases hcc : c = c0
            · subst hcc; simp [b7, Data.write_mem, vt, hmemL, c0]
            · have hne : cntBase + (c + 1) ≠ cntBase + (c0 + 1) := by omega
              have hne_bv : blockedVal g.graph k L ⟨t, ht_lt⟩ ≠ c := fun h ↦ hcc h.symm
              simp [b7, b6, b5, b4, b3, b2, b1, z2, z1, Data.write_mem, Data.set_mem,
                Function.update_of_ne hne, hne_bv, hzcnt c hc]
          · have hne : a ≠ cntBase + (c0 + 1) := fun h ↦ ha ⟨by omega, by omega⟩
            simp [b7, b6, b5, b4, b3, b2, b1, z2, z1, Data.write_mem, Data.set_mem,
              Function.update_of_ne hne]
      obtain ⟨z3, hz3b, hz3reg, hz30, hz3cnt, hz3keep⟩ := hbr_step
      have hs4 := execBounded_add (w := w) (L := L_mem) (d := rStamp) (i := rStamp) (j := rOne)
        (vi := t) (vj := 1) (x := z3)
        ((hz3reg rStamp (Or.inl (by decide))).trans (by wram_simp [z2, z1, hzSt]))
        ((hz3reg rOne (Or.inl (by decide))).trans (by wram_simp [z2, z1, hzcr.hOne]))
        (hfit.of_le (by omega))
      set z4 := z3.set rStamp (t + 1)
      have hz4_pres : ∀ i : Fin 32, i.val < 14 ∨ 28 ≤ i.val → z4.regs i = z.regs i := by
        intro i hi
        have hnot : i ≠ rStamp ∧ i ≠ rTmp ∧ i ≠ rAddr := by
          rcases hi with h | h <;> refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> simp at h
        rw [Data.set_regs_of_ne hnot.1, hz3reg i (by omega)]
        simp [z2, z1, Data.set_regs, Function.update_of_ne hnot.2.1, Function.update_of_ne hnot.2.2]
      have hz4_keep : ∀ a, ¬ (cntBase ≤ a ∧ a < cntBase + (g.n - k - 1 + 2)) →
          z4.mem a = x.mem a := fun a ha ↦ (hz3keep a ha).trans (hzkeep a ha)
      obtain ⟨y, hrest, hyr, hy0, hycnt, hyk⟩ :=
        ih (t + 1) (by omega) z4 (checkRegs_of_pres hzcr fun i hi ↦ hz4_pres i (by omega))
          (checkMemState_of_keep hlay hmem fun a ha ↦
            hz4_keep a (fun h ↦ ha (Or.inr ⟨by omega, by omega⟩)))
          ((hz4_pres rAlpha (Or.inl (by decide))).trans hzA)
          ((hz4_pres rGamma (Or.inl (by decide))).trans hzG)
          (by wram_simp [z4]) hz30 hz3cnt
          (fun v ↦ by rw [hz4_keep _ (by have := v.isLt; omega)]; exact hbMap v)
          (fun i hi ↦ (hz4_pres i hi).trans (hzreg i hi)) hz4_keep
      exact ⟨y, (ExecBounded.loop_iter hcond (hs1.seq (hs2.seq (hz3b.seq hs4))) hrest).mono
        (by omega), hyr, hy0, hycnt, hyk⟩
  obtain ⟨x4, hp_count, hx4reg, hx40, hx4cnt, hx4keep⟩ :=
    hcount_loop g.n 0 (Nat.zero_add _) x3
      (checkRegs_of_pres hreg fun i hi ↦ by
        have hne : i ≠ rStamp := by rcases hi with h | h <;> intro heq <;> subst heq <;> simp at h
        rw [Data.set_regs_of_ne hne, hx2_pres_x i hi])
      hx2_cm (by wram_simp [x3, hx2_pres rAlpha (Or.inl (by decide)), x1])
      (by wram_simp [x3, hx2_pres rGamma (Or.inl (by decide)), x1]) (by wram_simp [x3])
      (by simpa [x3] using hx2cnt 0 (by omega))
      (fun c hc ↦ by simpa [x3, csBucketTake_zero] using hx2cnt (c + 1) (by omega))
      hx2_bMap (fun i hi ↦ by
        have hne : i ≠ rStamp := by rcases hi with h | h <;> intro heq <;> subst heq <;> simp at h
        rw [Data.set_regs_of_ne hne, hx2_pres i hi]) hx2keep
  -- 2d. Prefix sum cnt[c] := cnt[c] + cnt[c - 1] for c = 1 .. d
  have hx4_cr : CheckRegs g k offBase arcBase outBase lBase usedBase bMapBase x4 :=
    checkRegs_of_pres hreg fun i hi ↦ (hx4reg i (by omega)).trans (by
      have hnot : i ≠ rTail ∧ i ≠ rGamma ∧ i ≠ rAlpha := by
        rcases hi with h | h <;> refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> simp at h
      simp [x1, Data.set_regs, Function.update_of_ne hnot.1,
        Function.update_of_ne hnot.2.1, Function.update_of_ne hnot.2.2])
  set x5 := (x4.set rStamp 1).set rTail (g.n - k - 1 + 1)
  have hp_pref_init : ExecBounded w L_mem (ram[ rStamp ← #1; rTail ← rD + rOne ]) x4 x5 2 := by
    refine ExecBounded.of_execWithin_regOnly (by decide) (WP.execWithin ?_)
    have hf1 : Fits w 1 := hfit.of_le (by omega)
    have hf2 : Fits w (g.n - k - 1 + 1) := hfit.of_le (by omega)
    wram_exec [hx4_cr.hD, hx4_cr.hOne, hf1, hf2]; rfl
  have hpref_loop : ∀ (rem c : ℕ) (_ : c + rem = g.n - k - 1 + 1) (_ : 1 ≤ c) (z : Data 32),
      CheckRegs g k offBase arcBase outBase lBase usedBase bMapBase z →
      z.regs rAlpha = bArrBase → z.regs rGamma = cntBase →
      z.regs rStamp = c → z.regs rTail = g.n - k - 1 + 1 →
      (∀ r < c, z.mem (cntBase + r) = csBucketStart g k L r) →
      (∀ r, c ≤ r → r ≤ g.n - k - 1 → z.mem (cntBase + r) = (csBucket g k L (r - 1)).length) →
      (∀ i : Fin 32, i.val < 14 ∨ 28 ≤ i.val → z.regs i = x1.regs i) →
      (∀ a, ¬ (cntBase ≤ a ∧ a < cntBase + (g.n - k - 1 + 2)) → z.mem a = x.mem a) →
      ∃ y, ExecBounded w L_mem (.loop (.lt rStamp rTail) csPrefixBody) z y (rem * 10 + 2) ∧
        (∀ i : Fin 32, i.val < 14 ∨ 28 ≤ i.val → y.regs i = x1.regs i) ∧
        (∀ r ≤ g.n - k - 1, y.mem (cntBase + r) = csBucketStart g k L r) ∧
        (∀ a, ¬ (cntBase ≤ a ∧ a < cntBase + (g.n - k - 1 + 2)) → y.mem a = x.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro c hsum _ z _ _ _ hzSt hzT hpre _ hzreg hzkeep
      have hc : c = g.n - k - 1 + 1 := by omega
      subst hc
      have hnot : ¬ Cond.Holds (.lt rStamp rTail) z := by simp [Cond.holds_lt, hzSt, hzT]
      exact ⟨z, (ExecBounded.loop_exit hnot).mono (by omega), hzreg,
        fun r hr ↦ hpre r (by omega), hzkeep⟩
    | succ rem ih =>
      intro c hsum hc1 z hzcr hzA hzG hzSt hzT hpre hpost hzreg hzkeep
      have hc_le : c ≤ g.n - k - 1 := by omega
      have hcond : Cond.Holds (.lt rStamp rTail) z := by simp [Cond.holds_lt, hzSt, hzT]; omega
      have hstart_le : csBucketStart g k L c ≤ g.n := by
        have h1 : csBucketStart g k L c ≤ arr.length := csBucketStart_mono g k L (by omega)
        omega
      have hs1 := execBounded_sub (w := w) (L := L_mem) (d := rU) hzSt hzcr.hOne
        (hfit.of_le (by omega))
      set z1 := z.set rU (c - 1)
      have hs2 := execBounded_add (w := w) (L := L_mem) (d := rAddr) (i := rGamma) (j := rU)
        (x := z1) (by wram_simp [z1, hzG]; rfl) (by wram_simp [z1]; rfl) (hfit.of_le (by omega))
      set z2 := z1.set rAddr (cntBase + (c - 1))
      have hs3 := execBounded_load (w := w) (L := L_mem) (d := rW) (a := rAddr) (x := z2)
        (by wram_simp [z2]) (show z2.mem (cntBase + (c - 1)) = csBucketStart g k L (c - 1) from
          hpre (c - 1) (by omega)) (by omega)
      set z3 := z2.set rW (csBucketStart g k L (c - 1))
      have hs4 := execBounded_add (w := w) (L := L_mem) (d := rAddr) (i := rGamma) (j := rStamp)
        (x := z3) (by wram_simp [z3, z2, z1, hzG]; rfl) (by wram_simp [z3, z2, z1, hzSt]; rfl)
        (hfit.of_le (by omega))
      set z4 := z3.set rAddr (cntBase + c)
      have hs5 := execBounded_load (w := w) (L := L_mem) (d := rTmp) (a := rAddr) (x := z4)
        (by wram_simp [z4])
        (show z4.mem (cntBase + c) = (csBucket g k L (c - 1)).length from hpost c le_rfl hc_le)
        (by omega)
      set z5 := z4.set rTmp (csBucket g k L (c - 1)).length
      have hsum_eq : (csBucket g k L (c - 1)).length + csBucketStart g k L (c - 1) =
          csBucketStart g k L c := by
        have := csBucketStart_succ g k L (c - 1)
        rw [show c - 1 + 1 = c by omega] at this; omega
      have hs6 := execBounded_add (w := w) (L := L_mem) (d := rTmp) (i := rTmp) (j := rW) (x := z5)
        (by wram_simp [z5]; rfl) (by wram_simp [z5, z4, z3]; rfl) (hfit.of_le (by omega))
      set z6 := z5.set rTmp ((csBucket g k L (c - 1)).length + csBucketStart g k L (c - 1))
      have hs7 := execBounded_store (w := w) (L := L_mem) (a := rAddr) (s := rTmp) (x := z6)
        (by wram_simp [z6, z5, z4]; rfl) (by wram_simp [z6]; rfl) (by omega)
      set z7 := z6.write (cntBase + c)
        ((csBucket g k L (c - 1)).length + csBucketStart g k L (c - 1))
      have hs8 := execBounded_add (w := w) (L := L_mem) (d := rStamp) (i := rStamp) (j := rOne)
        (x := z7) (by wram_simp [z7, z6, z5, z4, z3, z2, z1, hzSt]; rfl)
        (by wram_simp [z7, z6, z5, z4, z3, z2, z1, hzcr.hOne]; rfl) (hfit.of_le (by omega))
      set z8 := z7.set rStamp (c + 1)
      have hz8_pres : ∀ i : Fin 32, i.val < 14 ∨ 28 ≤ i.val → z8.regs i = z.regs i := by
        intro i hi
        have hnot : i ≠ rStamp ∧ i ≠ rTmp ∧ i ≠ rAddr ∧ i ≠ rW ∧ i ≠ rU := by
          rcases hi with h | h <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;>
            simp at h
        simp [z8, z7, z6, z5, z4, z3, z2, z1, Data.set_regs, Data.write_regs,
          Function.update_of_ne hnot.1, Function.update_of_ne hnot.2.1,
          Function.update_of_ne hnot.2.2.1, Function.update_of_ne hnot.2.2.2.1,
          Function.update_of_ne hnot.2.2.2.2]
      obtain ⟨y, hrest, hyr, hycnt, hyk⟩ :=
        ih (c + 1) (by omega) (by omega) z8
          (checkRegs_of_pres hzcr fun i hi ↦ hz8_pres i (by omega))
          ((hz8_pres rAlpha (Or.inl (by decide))).trans hzA)
          ((hz8_pres rGamma (Or.inl (by decide))).trans hzG)
          (by wram_simp [z8]) (by wram_simp [z8, z7, z6, z5, z4, z3, z2, z1, hzT])
          (fun r hr ↦ by
            by_cases hrc : r = c
            · subst hrc; simp [z8, z7, Data.set_mem, Data.write_mem, hsum_eq]
            · have hne : cntBase + r ≠ cntBase + c := by omega
              simp [z8, z7, z6, z5, z4, z3, z2, z1, Data.set_mem, Data.write_mem,
                Function.update_of_ne hne, hpre r (by omega)])
          (fun r hr1 hr2 ↦ by
            have hne : cntBase + r ≠ cntBase + c := by omega
            simp [z8, z7, z6, z5, z4, z3, z2, z1, Data.set_mem, Data.write_mem,
              Function.update_of_ne hne, hpost r (by omega) hr2])
          (fun i hi ↦ (hz8_pres i hi).trans (hzreg i hi))
          (fun a ha ↦ by
            have hne : a ≠ cntBase + c := fun h ↦ ha ⟨by omega, by omega⟩
            simpa [z8, z7, z6, z5, z4, z3, z2, z1, Data.set_mem, Data.write_mem,
              Function.update_of_ne hne] using hzkeep a ha)
      have hbody := hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq (hs7.seq hs8))))))
      exact ⟨y, (ExecBounded.loop_iter hcond hbody hrest).mono (by omega), hyr, hycnt, hyk⟩
  obtain ⟨x6, hp_pref, hx6reg, hx6cnt, hx6keep⟩ :=
    hpref_loop (g.n - k - 1) 1 (by omega) le_rfl x5
      (checkRegs_of_pres hx4_cr fun i hi ↦ by
        have hnot : i ≠ rTail ∧ i ≠ rStamp := by
          rcases hi with h | h <;> refine ⟨?_, ?_⟩ <;> intro heq <;> subst heq <;> simp at h
        simp [x5, Data.set_regs, Function.update_of_ne hnot.1, Function.update_of_ne hnot.2])
      (by wram_simp [x5, hx4reg rAlpha (Or.inl (by decide)), x1])
      (by wram_simp [x5, hx4reg rGamma (Or.inl (by decide)), x1])
      (by wram_simp [x5]) (by wram_simp [x5])
      (fun r hr ↦ by have hr0 : r = 0 := (by omega); subst hr0; simp [x5, csBucketStart_zero, hx40])
      (fun r hr1 hr2 ↦ by
        have hr_eq : r - 1 + 1 = r := by omega
        simpa [x5, hr_eq] using hx4cnt (r - 1) (by omega))
      (fun i hi ↦ by
        have hnot : i ≠ rTail ∧ i ≠ rStamp := by
          rcases hi with h | h <;> refine ⟨?_, ?_⟩ <;> intro heq <;> subst heq <;> simp at h
        simp [x5, Data.set_regs, Function.update_of_ne hnot.1, Function.update_of_ne hnot.2,
          hx4reg i hi]) hx4keep
  -- 2e. Scatter unplaced vertices into bArr[0..k]
  have hp_scat_init := execBounded_const (w := w) (L := L_mem) (d := rStamp) (x := x6)
    (hfit.of_le (Nat.zero_le _))
  set x7 := x6.set rStamp 0
  have hscat_loop : ∀ (rem t : ℕ) (_ : t + rem = g.n) (z : Data 32),
      CheckRegs g k offBase arcBase outBase lBase usedBase bMapBase z →
      CheckMemState g k offBase arcBase lBase usedBase L z.mem →
      z.regs rAlpha = bArrBase → z.regs rGamma = cntBase → z.regs rStamp = t →
      (∀ c ≤ g.n - k - 1,
        z.mem (cntBase + c) = csBucketStart g k L c + (csBucketTake g k L c t).length) →
      (∀ c ≤ g.n - k - 1, ∀ (s : ℕ) (hs : s < (csBucketTake g k L c t).length),
        z.mem (bArrBase + (csBucketStart g k L c + s)) = ((csBucketTake g k L c t)[s]'hs).val) →
      (∀ v : Fin g.n, z.mem (bMapBase + v.val) = blockedVal g.graph k L v) →
      (∀ i : Fin 32, i.val < 14 ∨ 28 ≤ i.val → z.regs i = x1.regs i) →
      (∀ a, ¬ (bArrBase ≤ a ∧ a < bMapBase + 3 * g.n + 1) → z.mem a = x.mem a) →
      ∃ y, ExecBounded w L_mem (.loop (.lt rStamp rN) csScatterBody) z y (rem * 17 + 2) ∧
        (∀ i : Fin 32, i.val < 14 ∨ 28 ≤ i.val → y.regs i = x1.regs i) ∧
        (∀ idx (hidx : idx < arr.length), y.mem (bArrBase + idx) = (arr[idx]'hidx).val) ∧
        (∀ a, ¬ (bArrBase ≤ a ∧ a < bMapBase + 3 * g.n + 1) → y.mem a = x.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro t hsum z hzcr _ _ _ hzSt _ hzarr _ hzreg hzkeep
      have ht : t = g.n := by omega
      subst ht
      have hnot : ¬ Cond.Holds (.lt rStamp rN) z := by simp [Cond.holds_lt, hzSt, hzcr.hN]
      refine ⟨z, (ExecBounded.loop_exit hnot).mono (by omega), hzreg, fun idx hidx ↦ ?_, hzkeep⟩
      obtain ⟨c, hc, s, hs, rfl⟩ := countingSortArr_exists_bucket g hk_hi L hidx
      rw [countingSortArr_getElem_eq g hk_hi L hc hs]
      have hsc := hzarr c hc s (by rwa [csBucketTake_all])
      simpa only [csBucketTake_all] using hsc
    | succ rem ih =>
      intro t hsum z hzcr hzcm hzA hzG hzSt hzcnt hzarr hzbm hzreg hzkeep
      have ht_lt : t < g.n := by omega
      let vt : Fin g.n := ⟨t, ht_lt⟩
      have hcond : Cond.Holds (.lt rStamp rN) z := by simp [Cond.holds_lt, hzSt, hzcr.hN, ht_lt]
      have hs1 := execBounded_add (w := w) (L := L_mem) (d := rAddr) hzcr.hUsed hzSt
        (hfit.of_le (by have := hlay.hUsedL; omega))
      set z1 := z.set rAddr (usedBase + t)
      have hs2 := execBounded_load (w := w) (L := L_mem) (d := rTmp) (a := rAddr) (x := z1)
        (by wram_simp [z1]; rfl) (hzcm.hUsedMem vt) (by have := hlay.hUsedL; omega)
      set z2 := z1.set rTmp (if vt ∈ Set.range L then 1 else 0)
      have hbr_step : ∃ z3, ExecBounded w L_mem
          (.branch (.eq rTmp rZero)
            (.seq (ram[ rAddr ← rAuxB + rStamp ])
              (.seq (ram[ rU ← *rAddr ])
                (.seq (ram[ rAddr ← rGamma + rU ])
                  (.seq (ram[ rW ← *rAddr ])
                    (.seq (ram[ rTmp ← rAlpha + rW ])
                      (.seq (ram[ *rTmp ← rStamp ])
                        (.seq (ram[ rW ← rW + rOne ]) (ram[ *rAddr ← rW ]))))))))
            (ram[ rTmp ← rZero ])) z2 z3 11 ∧
          (∀ i : Fin 32, i.val < 16 ∨ 28 ≤ i.val → z3.regs i = z2.regs i) ∧
          (∀ c ≤ g.n - k - 1,
            z3.mem (cntBase + c) = csBucketStart g k L c + (csBucketTake g k L c (t + 1)).length) ∧
          (∀ c ≤ g.n - k - 1, ∀ (s : ℕ) (hs : s < (csBucketTake g k L c (t + 1)).length),
            z3.mem (bArrBase + (csBucketStart g k L c + s)) =
              ((csBucketTake g k L c (t + 1))[s]'hs).val) ∧
          (∀ a, ¬ (bArrBase ≤ a ∧ a < bMapBase + 3 * g.n + 1) → z3.mem a = z.mem a) := by
        by_cases hmemL : vt ∈ Set.range L
        · have hnot0 : ¬ Cond.Holds (.eq rTmp rZero) z2 := by
            simp only [Cond.holds_eq]; wram_simp [z2, z1, hzcr.hZero, hmemL]
          have hcp := execBounded_copy (w := w) (L := L_mem) (d := rTmp) (s := rZero) (x := z2)
            (by wram_simp [z2, z1, hzcr.hZero]; rfl)
          refine ⟨z2.set rTmp 0, (ExecBounded.branch_neg hnot0 hcp).mono (by omega), ?_,
            fun c hc ↦ by
              rw [csBucketTake_succ g k L c ht_lt]
              have hnot : ¬ ((⟨t, ht_lt⟩ : Fin g.n) ∉ Set.range L ∧
                  blockedVal g.graph k L ⟨t, ht_lt⟩ = c) := fun h ↦ h.1 hmemL
              simp only [hnot, ↓reduceIte]; exact hzcnt c hc,
            fun c hc s hs ↦ ?_, fun _ _ ↦ rfl⟩
          · intro i hi
            have hne : i ≠ rTmp := by rcases hi with h | h <;> intro heq <;> subst heq <;> simp at h
            simp [Data.set_regs, Function.update_of_ne hne]
          · have hstep_c : csBucketTake g k L c (t + 1) = csBucketTake g k L c t := by
              rw [csBucketTake_succ g k L c ht_lt]
              have hnot : ¬ ((⟨t, ht_lt⟩ : Fin g.n) ∉ Set.range L ∧
                  blockedVal g.graph k L ⟨t, ht_lt⟩ = c) := fun h ↦ h.1 hmemL
              simp only [hnot, ↓reduceIte]
            simp only [hstep_c] at hs ⊢
            exact hzarr c hc s hs
        · have hce0 : Cond.Holds (.eq rTmp rZero) z2 := by
            simp only [Cond.holds_eq]; wram_simp [z2, z1, hzcr.hZero, hmemL]
          set c0 := blockedVal g.graph k L vt
          have hc0_le : c0 ≤ g.n - k - 1 := by
            have := blockedVal_le_domainSize g.graph k L vt; simpa using this
          set pos := csBucketStart g k L c0 + (csBucketTake g k L c0 t).length
          have htake_lt : (csBucketTake g k L c0 t).length < (csBucket g k L c0).length := by
            have hsucc := csBucketTake_succ g k L c0 ht_lt
            have hlen_s : (csBucketTake g k L c0 (t + 1)).length =
                (csBucketTake g k L c0 t).length + 1 := by
              rw [hsucc]; simp [vt, hmemL, c0]
            have hle := csBucketTake_length_le g k L c0 (t + 1)
            omega
          have hpos_lt_n : pos < g.n := by
            have h1 : csBucketStart g k L (c0 + 1) ≤ arr.length :=
              csBucketStart_mono g k L (by omega)
            rw [csBucketStart_succ] at h1; omega
          have hb1 := execBounded_add (w := w) (L := L_mem) (d := rAddr) (i := rAuxB) (j := rStamp)
            (x := z2) (by wram_simp [z2, z1, hzcr.hBMap]; rfl) (by wram_simp [z2, z1, hzSt]; rfl)
            (hfit.of_le (by omega))
          set b1 := z2.set rAddr (bMapBase + t)
          have hb2 := execBounded_load (w := w) (L := L_mem) (d := rU) (a := rAddr) (x := b1)
            (by wram_simp [b1]) (show b1.mem (bMapBase + t) = c0 from hzbm vt) (by omega)
          set b2 := b1.set rU c0
          have hb3 := execBounded_add (w := w) (L := L_mem) (d := rAddr) (i := rGamma) (j := rU)
            (x := b2) (by wram_simp [b2, b1, z2, z1, hzG]; rfl) (by wram_simp [b2]; rfl)
            (hfit.of_le (by omega))
          set b3 := b2.set rAddr (cntBase + c0)
          have hb4 := execBounded_load (w := w) (L := L_mem) (d := rW) (a := rAddr) (x := b3)
            (by wram_simp [b3]) (show b3.mem (cntBase + c0) = pos from hzcnt c0 hc0_le) (by omega)
          set b4 := b3.set rW pos
          have hb5 := execBounded_add (w := w) (L := L_mem) (d := rTmp) (i := rAlpha) (j := rW)
            (x := b4) (by wram_simp [b4, b3, b2, b1, z2, z1, hzA]; rfl) (by wram_simp [b4]; rfl)
            (hfit.of_le (by omega))
          set b5 := b4.set rTmp (bArrBase + pos)
          have hb6 := execBounded_store (w := w) (L := L_mem) (a := rTmp) (s := rStamp) (x := b5)
            (by wram_simp [b5]; rfl) (by wram_simp [b5, b4, b3, b2, b1, z2, z1, hzSt]; rfl)
            (by omega)
          set b6 := b5.write (bArrBase + pos) t
          have hb7 := execBounded_add (w := w) (L := L_mem) (d := rW) (i := rW) (j := rOne)
            (x := b6) (by wram_simp [b6, b5, b4]; rfl)
            (by wram_simp [b6, b5, b4, b3, b2, b1, z2, z1, hzcr.hOne]; rfl) (hfit.of_le (by omega))
          set b7 := b6.set rW (pos + 1)
          have hb8 := execBounded_store (w := w) (L := L_mem) (a := rAddr) (s := rW) (x := b7)
            (by wram_simp [b7, b6, b5, b4, b3]; rfl) (by wram_simp [b7]; rfl) (by omega)
          set b8 := b7.write (cntBase + c0) (pos + 1)
          refine ⟨b8, (ExecBounded.branch_pos hce0
            (hb1.seq (hb2.seq (hb3.seq (hb4.seq (hb5.seq (hb6.seq (hb7.seq hb8)))))))).mono
              (by omega), ?_, fun c hc ↦ ?_, fun c hc s hs ↦ ?_, fun a ha ↦ ?_⟩
          · intro i hi
            have hnot : i ≠ rW ∧ i ≠ rTmp ∧ i ≠ rAddr ∧ i ≠ rU := by
              rcases hi with h | h <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;>
                simp at h
            simp [b8, b7, b6, b5, b4, b3, b2, b1, Data.set_regs, Data.write_regs,
              Function.update_of_ne hnot.1, Function.update_of_ne hnot.2.1,
              Function.update_of_ne hnot.2.2.1, Function.update_of_ne hnot.2.2.2]
          · rw [csBucketTake_succ g k L c ht_lt]
            by_cases hcc : c = c0
            · subst hcc; simp [b8, Data.write_mem, vt, hmemL, c0, pos]; omega
            · have hne1 : cntBase + c ≠ cntBase + c0 := by omega
              have hne2 : cntBase + c ≠ bArrBase + pos := by omega
              have hne_bv : blockedVal g.graph k L ⟨t, ht_lt⟩ ≠ c := fun h ↦ hcc h.symm
              simp [b8, b7, b6, b5, b4, b3, b2, b1, z2, z1, Data.write_mem, Data.set_mem,
                Function.update_of_ne hne1, Function.update_of_ne hne2, hne_bv, hzcnt c hc]
          · by_cases hcc : c = c0
            · subst hcc
              have hstep_c0 : csBucketTake g k L c0 (t + 1) =
                  csBucketTake g k L c0 t ++ [⟨t, ht_lt⟩] := by
                rw [csBucketTake_succ g k L c0 ht_lt]; simp [vt, hmemL, c0]
              simp only [hstep_c0, List.length_append, List.length_singleton] at hs ⊢
              have hne1 : bArrBase + (csBucketStart g k L c0 + s) ≠ cntBase + c0 := by
                have h1 : csBucketStart g k L (c0 + 1) ≤ arr.length :=
                  csBucketStart_mono g k L (by omega)
                rw [csBucketStart_succ] at h1
                have : csBucketStart g k L c0 + s < g.n := by omega
                omega
              by_cases hslt : s < (csBucketTake g k L c0 t).length
              · rw [List.getElem_append_left hslt]
                have hne2 : bArrBase + (csBucketStart g k L c0 + s) ≠ bArrBase + pos := by omega
                simp only [b8, b7, b6, b5, b4, b3, b2, b1, z2, z1, Data.write_mem, Data.set_mem,
                  Function.update_of_ne hne1, Function.update_of_ne hne2]
                exact hzarr c0 hc s hslt
              · have hseq : s = (csBucketTake g k L c0 t).length := by omega
                subst hseq
                simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
                simp [b8, b7, b6, Data.write_mem, Data.set_mem, Function.update_of_ne hne1, pos]
            · have hne_bv : blockedVal g.graph k L ⟨t, ht_lt⟩ ≠ c := fun h ↦ hcc h.symm
              have hstep_c : csBucketTake g k L c (t + 1) = csBucketTake g k L c t := by
                rw [csBucketTake_succ g k L c ht_lt]; simp [hne_bv]
              simp only [hstep_c] at hs ⊢
              have hs_lt_full : s < (csBucket g k L c).length :=
                lt_of_lt_of_le hs (csBucketTake_length_le g k L c t)
              have hne1 : bArrBase + (csBucketStart g k L c + s) ≠ cntBase + c0 := by
                have h1 : csBucketStart g k L (c + 1) ≤ arr.length :=
                  csBucketStart_mono g k L (by omega)
                rw [csBucketStart_succ] at h1
                have : csBucketStart g k L c + s < g.n := by omega
                omega
              have hne2 : bArrBase + (csBucketStart g k L c + s) ≠ bArrBase + pos := by
                rcases lt_or_gt_of_ne hcc with hlt | hgt
                · have h1 := csBucketStart_mono g k L (show c + 1 ≤ c0 by omega)
                  rw [csBucketStart_succ] at h1; omega
                · have h1 := csBucketStart_mono g k L (show c0 + 1 ≤ c by omega)
                  rw [csBucketStart_succ] at h1; omega
              simp only [b8, b7, b6, b5, b4, b3, b2, b1, z2, z1, Data.write_mem, Data.set_mem,
                Function.update_of_ne hne1, Function.update_of_ne hne2]
              exact hzarr c hc s hs
          · have hne1 : a ≠ cntBase + c0 := fun h ↦ ha ⟨by omega, by omega⟩
            have hne2 : a ≠ bArrBase + pos := fun h ↦ ha ⟨by omega, by omega⟩
            simp [b8, b7, b6, b5, b4, b3, b2, b1, z2, z1, Data.write_mem, Data.set_mem,
              Function.update_of_ne hne1, Function.update_of_ne hne2]
      obtain ⟨z3, hz3b, hz3reg, hz3cnt, hz3arr, hz3keep⟩ := hbr_step
      have hs4 := execBounded_add (w := w) (L := L_mem) (d := rStamp) (i := rStamp) (j := rOne)
        (vi := t) (vj := 1) (x := z3)
        ((hz3reg rStamp (Or.inl (by decide))).trans (by wram_simp [z2, z1, hzSt]))
        ((hz3reg rOne (Or.inl (by decide))).trans (by wram_simp [z2, z1, hzcr.hOne]))
        (hfit.of_le (by omega))
      set z4 := z3.set rStamp (t + 1)
      have hz4_pres : ∀ i : Fin 32, i.val < 14 ∨ 28 ≤ i.val → z4.regs i = z.regs i := by
        intro i hi
        have hnot : i ≠ rStamp ∧ i ≠ rTmp ∧ i ≠ rAddr := by
          rcases hi with h | h <;> refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> simp at h
        rw [Data.set_regs_of_ne hnot.1, hz3reg i (by omega)]
        simp [z2, z1, Data.set_regs, Function.update_of_ne hnot.2.1, Function.update_of_ne hnot.2.2]
      have hz4_keep : ∀ a, ¬ (bArrBase ≤ a ∧ a < bMapBase + 3 * g.n + 1) →
          z4.mem a = x.mem a := fun a ha ↦ (hz3keep a ha).trans (hzkeep a ha)
      obtain ⟨y, hrest, hyr, hyarr, hyk⟩ :=
        ih (t + 1) (by omega) z4 (checkRegs_of_pres hzcr fun i hi ↦ hz4_pres i (by omega))
          (checkMemState_of_keep hlay hmem fun a ha ↦
            hz4_keep a (fun h ↦ ha (Or.inr ⟨by omega, h.2⟩)))
          ((hz4_pres rAlpha (Or.inl (by decide))).trans hzA)
          ((hz4_pres rGamma (Or.inl (by decide))).trans hzG)
          (by wram_simp [z4]) hz3cnt hz3arr
          (fun v ↦ by rw [hz4_keep _ (by have := v.isLt; omega)]; exact hbMap v)
          (fun i hi ↦ (hz4_pres i hi).trans (hzreg i hi)) hz4_keep
      exact ⟨y, (ExecBounded.loop_iter hcond (hs1.seq (hs2.seq (hz3b.seq hs4))) hrest).mono
        (by omega), hyr, hyarr, hyk⟩
  have hx6_cr : CheckRegs g k offBase arcBase outBase lBase usedBase bMapBase x6 :=
    checkRegs_of_pres hreg fun i hi ↦ (hx6reg i (by omega)).trans (by
      have hnot : i ≠ rTail ∧ i ≠ rGamma ∧ i ≠ rAlpha := by
        rcases hi with h | h <;> refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> simp at h
      simp [x1, Data.set_regs, Function.update_of_ne hnot.1,
        Function.update_of_ne hnot.2.1, Function.update_of_ne hnot.2.2])
  have hx7_keep : ∀ a, ¬ (bArrBase ≤ a ∧ a < bMapBase + 3 * g.n + 1) → x7.mem a = x.mem a :=
    fun a ha ↦ hx6keep a (fun h ↦ ha ⟨by omega, by omega⟩)
  obtain ⟨y, hp_scat, hyr, hyarr, hyk⟩ :=
    hscat_loop g.n 0 (Nat.zero_add _) x7
      (checkRegs_of_pres hx6_cr fun i hi ↦ by
        have hne : i ≠ rStamp := by rcases hi with h | h <;> intro heq <;> subst heq <;> simp at h
        rw [Data.set_regs_of_ne hne])
      (checkMemState_of_keep hlay hmem fun a ha ↦ hx7_keep a (fun h ↦ ha (Or.inr ⟨by omega, h.2⟩)))
      (by wram_simp [x7, hx6reg rAlpha (Or.inl (by decide)), x1])
      (by wram_simp [x7, hx6reg rGamma (Or.inl (by decide)), x1]) (by wram_simp [x7])
      (fun c hc ↦ by simp [x7, csBucketTake_zero, hx6cnt c hc])
      (fun c _ s hs ↦ by simp [csBucketTake_zero] at hs)
      (fun v ↦ by rw [hx7_keep _ (by have := v.isLt; omega)]; exact hbMap v)
      (fun i hi ↦ by
        have hne : i ≠ rStamp := by rcases hi with h | h <;> intro heq <;> subst heq <;> simp at h
        rw [Data.set_regs_of_ne hne, hx6reg i hi]) hx7_keep
  refine ⟨y, (hp_setup.seq (hp_zero.seq ((hp_count_init.seq hp_count).seq
      ((hp_pref_init.seq hp_pref).seq (hp_scat_init.seq hp_scat))))).mono (by omega),
    fun i hi ↦ (hyr i (by omega)).trans (by
      have hnot : i ≠ rTail ∧ i ≠ rGamma ∧ i ≠ rAlpha := by
        rcases hi with h | h <;> refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> simp at h
      simp [x1, Data.set_regs, Function.update_of_ne hnot.1,
        Function.update_of_ne hnot.2.1, Function.update_of_ne hnot.2.2]),
    (hyr rAlpha (Or.inl (by decide))).trans (by wram_simp [x1]),
    (hyr rGamma (Or.inl (by decide))).trans (by wram_simp [x1]), hyarr, hyk⟩


theorem fillBMapCode_isRandFree : fillBMapCode.IsRandFree := by decide

theorem fillBMapCode_not_readsWidth : ¬ fillBMapCode.ReadsWidth := by decide

theorem countingSortCode_isRandFree : countingSortCode.IsRandFree := by decide

theorem countingSortCode_not_readsWidth : ¬ countingSortCode.ReadsWidth := by decide

end Papers.arxiv_2602_01755
