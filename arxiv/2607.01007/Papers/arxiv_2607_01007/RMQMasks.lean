module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Bille, Inge Li Gørtz, Máximo
   Pérez-López, Simon R. Tarnow, "Tighter Bounds for Wheeler Determinization", arXiv:2607.01007,
   https://arxiv.org/abs/2607.01007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01007.RMQBase
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.Ring

/-!
# Linear-Time Word-RAM RMQ In-Block Monotone-Stack Masks (Phase 4)

This module implements Phase 4 of linear-time RMQ preprocessing: computing in-block monotone-stack
bitmasks `mask[0..n-1]` and level-0 sparse-table block optima `st[0..m-1]` in `O(n)` total
Word-RAM instructions via amortized potential analysis.

## Main definitions

* `Papers.arxiv_2607_01007.rmqMasksCode`: monotone-stack mask & level-0 block-optima builder.

## Main results

* `Papers.arxiv_2607_01007.rmqMasksCode_spec`: proves `InBlockMaskValid` and level-0 sparse
  table correctness in at most `94 * n + 10` instructions.
-/

public section

namespace Papers.arxiv_2607_01007

open Cslib.WordRAM RMQReg

/-! #### Phase 4: Monotone-stack bitmasks `mask[0..n-1]` & level-0 sparse table `st[0..m-1]` -/

/-- Bitwise helper: clearing a set bit `p < b` in `m < 2^b` via XOR. -/
private theorem testBit_xor_one_shiftLeft_clear {m p b i : ℕ}
    (hm : m < 2 ^ b) (hp : p < b) (hset : m.testBit p = true) :
    (m ^^^ (1 <<< p)) < 2 ^ b ∧
    (m ^^^ (1 <<< p)).testBit i = if i = p then false else m.testBit i := by
  have h1 : (1 <<< p) < 2 ^ b := by
    rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) hp
  refine ⟨Nat.xor_lt_two_pow hm h1, ?_⟩
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases hi : i = p
  · subst hi; simp [hset]
  · simp only [hi, ↓reduceIte]
    by_cases hpi : p ≤ i
    · have hgt : 1 ≤ i - p := by
        omega
      have htb : (1 : ℕ).testBit (i - p) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ≤ 2 ^ (i - p) :=
          le_trans (show 2 = 2 ^ 1 from rfl).le (Nat.pow_le_pow_right (by omega) hgt)
        simp [Nat.div_eq_of_lt (by omega : 1 < 2 ^ (i - p))]
      simp [hpi, htb]
    · simp [hpi]

/-- Bitwise helper: setting bit `p < b` in `m < 2^b` via OR. -/
private theorem testBit_or_one_shiftLeft_lt {m p b i : ℕ}
    (hm : m < 2 ^ b) (hp : p < b) :
    (m ||| (1 <<< p)) < 2 ^ b ∧
    (m ||| (1 <<< p)).testBit i = (m.testBit i || decide (i = p)) := by
  have h1 : (1 <<< p) < 2 ^ b := by
    rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) hp
  refine ⟨Nat.or_lt_two_pow hm h1, ?_⟩
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i = p
  · subst hi; simp
  · by_cases hpi : p ≤ i
    · have hgt : 1 ≤ i - p := by
        omega
      have htb : (1 : ℕ).testBit (i - p) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ≤ 2 ^ (i - p) :=
          le_trans (show 2 = 2 ^ 1 from rfl).le (Nat.pow_le_pow_right (by omega) hgt)
        simp [Nat.div_eq_of_lt (by omega : 1 < 2 ^ (i - p))]
      simp [hi, hpi, htb]
    · simp [hi, hpi]

/-- Abstract monotone-stack invariant inside block `[blkStart, blkStart + off)` of size `≤ b`. -/
private structure StackInv (isMax : Bool) (A : ℕ → ℕ) (blkStart b off top curMask : ℕ)
    (stk : ℕ → ℕ) : Prop where
  top_le : top ≤ off
  mask_lt : curMask < 2 ^ b
  stk_lt : ∀ p < top, stk p < off
  stk_strict : ∀ p q, p < q → q < top → stk p < stk q
  stk_mono : ∀ p q, p ≤ q → q < top → rmqLe isMax (A (blkStart + stk p)) (A (blkStart + stk q))
  mask_iff : ∀ j, curMask.testBit j = true ↔ ∃ p < top, stk p = j
  popped_dom : ∀ j < off, (∀ p < top, stk p ≠ j) →
    ∃ p < top, j < stk p ∧ rmqBetter isMax (A (blkStart + stk p)) (A (blkStart + j))

/-- A valid monotone stack at `off + 1` (with `off` on top) certifies `InBlockMaskValid` at
position `blkStart + off`. -/
private theorem stackInv_certifies_mask {isMax : Bool} {A : ℕ → ℕ} {blkStart b off top curMask : ℕ}
    {stk : ℕ → ℕ} (_hoff : off < b)
    (hinv : StackInv isMax A blkStart b (off + 1) top curMask stk)
    (htop_pos : 0 < top) (htop_eq : stk (top - 1) = off) :
    curMask < 2 ^ b ∧
    ∀ offL ≤ off,
      0 < (curMask >>> offL) ∧
      ∀ d, IsLsb (curMask >>> offL) d →
        offL + d ≤ off ∧
        ∀ t, blkStart + offL ≤ t → t ≤ blkStart + off →
          rmqLe isMax (A (blkStart + offL + d)) (A t) := by
  refine ⟨hinv.mask_lt, fun offL hoffL ↦ ?_⟩
  have hbit_off : (curMask >>> offL).testBit (off - offL) = true := by
    rw [Nat.testBit_shiftRight, show offL + (off - offL) = off by omega]
    exact (hinv.mask_iff off).2 ⟨top - 1, by omega, htop_eq⟩
  have hpos : 0 < curMask >>> offL := by
    by_contra h0
    have heq : curMask >>> offL = 0 := Nat.eq_zero_of_not_pos h0
    rw [heq, Nat.zero_testBit] at hbit_off
    exact Bool.false_ne_true hbit_off
  refine ⟨hpos, fun d ⟨hd_true, hd_min⟩ ↦ ?_⟩
  have hd_le : d ≤ off - offL := by
    by_contra hgt
    exact Bool.false_ne_true ((hd_min (off - offL) (by omega)).symm.trans hbit_off)
  refine ⟨by omega, fun t ht1 ht2 ↦ ?_⟩
  -- `offL + d` is in the stack, say `stk p₀ = offL + d`, and is the smallest stack entry `≥ offL`.
  have hmem_d : curMask.testBit (offL + d) = true := by rwa [Nat.testBit_shiftRight] at hd_true
  obtain ⟨p₀, hp₀_lt, hp₀_eq⟩ := (hinv.mask_iff (offL + d)).1 hmem_d
  have hp₀_min : ∀ p < top, offL ≤ stk p → p₀ ≤ p := by
    intro p hp hge
    by_contra hlt
    push Not at hlt
    have hstk_lt : stk p < stk p₀ := hinv.stk_strict p p₀ hlt hp₀_lt
    have htb : (curMask >>> offL).testBit (stk p - offL) = true := by
      rw [Nat.testBit_shiftRight, show offL + (stk p - offL) = stk p by omega]
      exact (hinv.mask_iff (stk p)).2 ⟨p, hp, rfl⟩
    exact Bool.false_ne_true ((hd_min (stk p - offL) (by omega)).symm.trans htb)
  let j := t - blkStart
  have hj_lt : j < off + 1 := by omega
  have ht_eq : blkStart + j = t := by omega
  rw [← ht_eq, Nat.add_assoc, ← hp₀_eq]
  by_cases hin : ∃ p < top, stk p = j
  · obtain ⟨p, hp, hpeq⟩ := hin
    rw [← hpeq]
    exact hinv.stk_mono p₀ p (hp₀_min p hp (by omega)) hp
  · push Not at hin
    obtain ⟨p, hp, hjlt, hbet⟩ := hinv.popped_dom j hj_lt hin
    have hp₀_le_p : p₀ ≤ p := hp₀_min p hp (by omega)
    exact rmqLe_trans (hinv.stk_mono p₀ p hp₀_le_p hp) (rmqLe_of_better hbet)

/-- Bottom stack entry `stk 0` achieves the optimum over the entire block
`[blkStart, blkStart + len)`. -/
private theorem stackInv_bottom_opt {isMax : Bool} {A : ℕ → ℕ} {blkStart b len top curMask : ℕ}
    {stk : ℕ → ℕ} (hinv : StackInv isMax A blkStart b len top curMask stk) (htop : 0 < top) :
    stk 0 < len ∧
    ∀ t, blkStart ≤ t → t < blkStart + len → rmqLe isMax (A (blkStart + stk 0)) (A t) := by
  refine ⟨hinv.stk_lt 0 htop, fun t ht1 ht2 ↦ ?_⟩
  let j := t - blkStart
  have hj : j < len := by omega
  have hteq : blkStart + j = t := by omega
  rw [← hteq]
  by_cases hin : ∃ p < top, stk p = j
  · obtain ⟨p, hp, hpeq⟩ := hin
    rw [← hpeq]
    exact hinv.stk_mono 0 p (Nat.zero_le p) hp
  · push Not at hin
    obtain ⟨p, hp, _, hbet⟩ := hinv.popped_dom j hj hin
    exact rmqLe_trans (hinv.stk_mono 0 p (Nat.zero_le p) hp) (rmqLe_of_better hbet)

/-- Pure monotone-stack push transition: after popping down from `top` to `topEnd` and pushing
`off` at slot `topEnd` with `finalMask = maskEnd ||| (1 <<< off)`, `StackInv` holds at `off + 1`.
-/
private theorem stackInv_push_step {isMax : Bool} {A : ℕ → ℕ}
    {blkS b off top topEnd curMask maskEnd : ℕ}
    {stk stk' : ℕ → ℕ} (hoff_b : off < b)
    (hStk : StackInv isMax A blkS b off top curMask stk)
    (htopEnd_le : topEnd ≤ top) (hmaskEnd_lt : maskEnd < 2 ^ b)
    (hmaskEnd_iff : ∀ j, maskEnd.testBit j = true ↔ ∃ p < topEnd, stk p = j)
    (hpopEnd : ∀ p, topEnd ≤ p → p < top → rmqBetter isMax (A (blkS + off)) (A (blkS + stk p)))
    (hdone : 0 < topEnd → rmqLe isMax (A (blkS + stk (topEnd - 1))) (A (blkS + off)))
    (hstk' : ∀ p < topEnd + 1, stk' p = if p = topEnd then off else stk p) :
    StackInv isMax A blkS b (off + 1) (topEnd + 1) (maskEnd ||| (1 <<< off)) stk' := by
  have hor := testBit_or_one_shiftLeft_lt (i := 0) hmaskEnd_lt hoff_b
  have htop_le := hStk.top_le
  refine ⟨by omega, hor.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hstk' p hp]
    split_ifs with hpe
    · omega
    · exact Nat.lt_succ_of_lt (hStk.stk_lt p (by omega))
  · intro p q hpq hq
    rw [hstk' p (by omega), hstk' q hq]
    have hpn : p ≠ topEnd := by omega
    simp only [hpn, ↓reduceIte]
    split_ifs with hqe
    · exact hStk.stk_lt p (by omega)
    · exact hStk.stk_strict p q hpq (by omega)
  · intro p q hpq hq
    rw [hstk' p (by omega), hstk' q hq]
    by_cases hqe : q = topEnd
    · rw [hqe]
      by_cases hpe : p = topEnd
      · rw [hpe]; simp only [↓reduceIte]; exact rmqLe_refl isMax _
      · simp only [hpe, ↓reduceIte]
        exact rmqLe_trans (hStk.stk_mono p (topEnd - 1) (by omega) (by omega)) (hdone (by omega))
    · have hpn : p ≠ topEnd := by
        omega
      simp only [hpn, hqe, ↓reduceIte]
      exact hStk.stk_mono p q hpq (by omega)
  · intro idx
    rw [(testBit_or_one_shiftLeft_lt (i := idx) hmaskEnd_lt hoff_b).2,
      Bool.or_eq_true, decide_eq_true_eq, hmaskEnd_iff idx]
    constructor
    · rintro (⟨p, hp, hpeq⟩ | rfl)
      · refine ⟨p, by
        omega, ?_⟩
        rw [hstk' p (by omega)]; simp only [show p ≠ topEnd by omega, ↓reduceIte]; exact hpeq
      · refine ⟨topEnd, by
        omega, ?_⟩
        rw [hstk' topEnd (by omega)]; simp
    · rintro ⟨p, hp, hpeq⟩
      rw [hstk' p hp] at hpeq
      by_cases hpe : p = topEnd
      · simp only [hpe, ↓reduceIte] at hpeq; exact Or.inr hpeq.symm
      · simp only [hpe, ↓reduceIte] at hpeq; exact Or.inl ⟨p, by omega, hpeq⟩
  · intro idx hidx hnot
    have hidx_ne_off : idx ≠ off := fun heq ↦
      hnot topEnd (by lia) (by rw [hstk' topEnd (by lia)]; simp [heq])
    have hidx_lt : idx < off := by omega
    by_cases hin_old : ∃ p < top, stk p = idx
    · obtain ⟨p, hp, hpeq⟩ := hin_old
      have hp_ge : topEnd ≤ p := by
        by_contra hlt
        exact hnot p (by lia)
          (by rw [hstk' p (by omega)]; simp only [show p ≠ topEnd by omega, ↓reduceIte]; exact hpeq)
      refine ⟨topEnd, by
      omega, ?_, ?_⟩
      · rw [hstk' topEnd (by omega)]; simp [hidx_lt]
      · rw [hstk' topEnd (by omega)]; simp only [↓reduceIte, ← hpeq]; exact hpopEnd p hp_ge hp
    · push Not at hin_old
      obtain ⟨p, hp, hlt_stk, hbet_stk⟩ := hStk.popped_dom idx hidx_lt hin_old
      by_cases hplt : p < topEnd
      · refine ⟨p, by
        omega, ?_, ?_⟩
        · rw [hstk' p (by omega)]; simp only [show p ≠ topEnd by omega, ↓reduceIte]; exact hlt_stk
        · rw [hstk' p (by omega)]; simp only [show p ≠ topEnd by omega, ↓reduceIte]; exact hbet_stk
      · refine ⟨topEnd, by
        omega, ?_, ?_⟩
        · rw [hstk' topEnd (by omega)]; simp [hidx_lt]
        · rw [hstk' topEnd (by omega)]; simp only [↓reduceIte]
          have h1 := hpopEnd p (by omega) hp
          cases isMax
          · exact lt_trans h1 hbet_stk
          · exact lt_trans hbet_stk h1

/-- Test whether the monotone stack should pop: sets `rTmp ← 1` iff `rTop > 0` and
`rmqBetter isMax (regs rVal) (A (blkStart + stk[rTop - 1]))`, else `rTmp ← 0`. -/
@[expose]
def rmqPopCheckCode (isMax : Bool) : Code .standard 20 :=
  Code.branch (.lt rZero rTop)
    (ram[
      rTmp ← rTop - rOne;
      rAddr ← rWb + rN;
      rAddr ← rAddr + rN;
      rAddr ← rAddr + rN;
      rTmp2 ← #7;
      rAddr ← rAddr + rTmp2;
      rAddr ← rAddr + rTmp;
      rTmp ← *rAddr;
      rAddr ← rBlkS + rTmp;
      rAddr ← rA + rAddr;
      rTmp2 ← *rAddr
    ].seq (Code.branch (rmqCondBetter isMax rVal rTmp2)
      (ram[ rTmp ← #1 ])
      (ram[ rTmp ← #0 ])))
    (ram[ rTmp ← #0 ])

/-- One pop step: decrements `rTop`, clears bit `stk[rTop]` from `rMask`, then re-evaluates
`rmqPopCheckCode isMax`. -/
@[expose]
def rmqPopBodyCode (isMax : Bool) : Code .standard 20 :=
  ram[
    rTop ← rTop - rOne;
    rAddr ← rWb + rN;
    rAddr ← rAddr + rN;
    rAddr ← rAddr + rN;
    rTmp2 ← #7;
    rAddr ← rAddr + rTmp2;
    rAddr ← rAddr + rTop;
    rTmp ← *rAddr;
    rTmp2 ← rOne <<< rTmp;
    rMask ← rMask ^^^ rTmp2
  ].seq (rmqPopCheckCode isMax)

/-- Push `rK` onto stack and update `rTop`, `rMask` (10 instructions). -/
@[expose]
def rmqPush1Code : Code .standard 20 :=
  ram[
    rAddr ← rWb + rN;
    rAddr ← rAddr + rN;
    rAddr ← rAddr + rN;
    rTmp2 ← #7;
    rAddr ← rAddr + rTmp2;
    rAddr ← rAddr + rTop;
    *rAddr ← rK;
    rTop ← rTop + rOne;
    rTmp2 ← rOne <<< rK;
    rMask ← rMask ||| rTmp2
  ]

/-- Write `mask[rJ] ← rMask` and advance `rJ`, `rK` (8 instructions). -/
@[expose]
def rmqPush2Code : Code .standard 20 :=
  ram[
    rAddr ← rWb + rN;
    rAddr ← rAddr + rN;
    rTmp2 ← #7;
    rAddr ← rAddr + rTmp2;
    rAddr ← rAddr + rJ;
    *rAddr ← rMask;
    rJ ← rJ + rOne;
    rK ← rK + rOne
  ]

/-- Inner loop body for processing one element `rJ` (with block offset `rK = rJ - rBlkS`) inside
a block `[rBlkS, rBlkE)`: pops dominated elements, pushes `rK`, stores `mask[rJ]`. -/
@[expose]
def rmqBlockElemCode (isMax : Bool) : Code .standard 20 :=
  (ram[
    rAddr ← rA + rJ;
    rVal ← *rAddr
  ].seq (rmqPopCheckCode isMax)).seq
  ((Code.loop (.eq rTmp rOne) (rmqPopBodyCode isMax)).seq
  (rmqPush1Code.seq rmqPush2Code))

/-- Phase 4: builds `mask[0..n-1]` at `rmqMaskAddr wb n` and level-0 sparse table `st[0..m-1]`
at `rmqStAddr wb n` in `O(n)` total time via amortized monotone stacks. -/
@[expose]
def rmqMasksCode (isMax : Bool) : Code .standard 20 :=
  ram[
    rOne ← #1;
    rZero ← #0;
    rI ← #0;
    rBlkS ← #0
  ].seq (Code.loop (.lt rI rM)
    ((ram[
      rBlkE ← rBlkS + rB;
      if rN < rBlkE then [
        rBlkE ← rN
      ] else [
        rBlkE ← rBlkE
      ];
      rTop ← #0;
      rMask ← #0;
      rJ ← rBlkS;
      rK ← #0
    ]).seq ((Code.loop (.lt rJ rBlkE) (rmqBlockElemCode isMax)).seq
    (ram[
      rAddr ← rWb + rN;
      rAddr ← rAddr + rN;
      rAddr ← rAddr + rN;
      rTmp2 ← #7;
      rAddr ← rAddr + rTmp2;
      rTmp ← *rAddr;
      rVal ← rBlkS + rTmp;
      rAddr ← rAddr + rN;
      rAddr ← rAddr + rI;
      *rAddr ← rVal;
      rBlkS ← rBlkS + rB;
      rI ← rI + rOne
    ]))))

private theorem rmqPopCheckCode_spec (isMax : Bool) {n w aBase wb blkStart off top : ℕ}
    {A : ℕ → ℕ} (_hn : 1 ≤ n) (hfit : Fits w (wb + rmqSpace n))
    (hfitA : Fits w (aBase + n)) (hblk : blkStart + off < n)
    {x : Data 20} (hA : x.regs rA = aBase) (hN : x.regs rN = n) (hWb : x.regs rWb = wb)
    (h1 : x.regs rOne = 1) (h0 : x.regs rZero = 0)
    (hBlkS : x.regs rBlkS = blkStart) (hTop : x.regs rTop = top)
    (hVal : x.regs rVal = A (blkStart + off))
    (hmemA : ∀ i < n, x.mem (aBase + i) = A i)
    (htop_le : top ≤ off) (hstk_lt : ∀ p < top, x.mem (rmqStkAddr wb n + p) < off) :
    ∃ y, ExecWithin w (rmqPopCheckCode isMax) x y 15 ∧
      y.mem = x.mem ∧
      (∀ r : Fin 20, r ≠ rAddr → r ≠ rTmp → r ≠ rTmp2 → y.regs r = x.regs r) ∧
      (y.regs rTmp = 1 ↔
        0 < top ∧ rmqBetter isMax (A (blkStart + off))
          (A (blkStart + x.mem (rmqStkAddr wb n + (top - 1))))) ∧
      y.regs rTmp ≤ 1 := by
  have hfit8 : Fits w (wb + 8 * n + 7) := by simpa only [Nat.add_assoc] using hfit
  by_cases hpos : 0 < top
  · have hlt_off : x.mem (rmqStkAddr wb n + (top - 1)) < off := hstk_lt (top - 1) (by lia)
    have hcond0 : (Cond.lt rZero rTop).Holds x := by change x.regs rZero < x.regs rTop; lia
    have hstk_addr : wb + n + n + n + 7 + (top - 1) = rmqStkAddr wb n + (top - 1) := by lia
    have hmem_idx : x.mem (aBase + (blkStart + x.mem (rmqStkAddr wb n + (top - 1)))) =
        A (blkStart + x.mem (rmqStkAddr wb n + (top - 1))) :=
      hmemA _ (by lia)
    -- Execute straight-line lookup (11 instructions), then branch (1 or 2 instructions)
    let lookupCode : Code .standard 20 :=
      ram[ rTmp ← rTop - rOne; rAddr ← rWb + rN; rAddr ← rAddr + rN; rAddr ← rAddr + rN;
           rTmp2 ← #7; rAddr ← rAddr + rTmp2; rAddr ← rAddr + rTmp; rTmp ← *rAddr;
           rAddr ← rBlkS + rTmp; rAddr ← rA + rAddr; rTmp2 ← *rAddr ]
    obtain ⟨s₁, hs₁, hs₁_mem, hs₁_reg, hs₁_val, hs₁_t2⟩ :
        ∃ z, ExecWithin w lookupCode x z 11 ∧ z.mem = x.mem ∧
          (∀ r : Fin 20, r ≠ rAddr → r ≠ rTmp → r ≠ rTmp2 → z.regs r = x.regs r) ∧
          z.regs rVal = A (blkStart + off) ∧
          z.regs rTmp2 = A (blkStart + x.mem (rmqStkAddr wb n + (top - 1))) := by
        refine WP.exists_execWithin (by
        dsimp only [lookupCode]
        wram_exec [hA, hN, hWb, h1, hBlkS, hTop]
        · refine ⟨rfl, fun r hr1 hr2 hr3 ↦ ?_, by
            wram_simp [hVal],
            by wram_simp [hstk_addr, hmem_idx]⟩
          wram_simp [hr1, hr2, hr3]
        all_goals exact hfitA.of_le (by rw [hstk_addr]; lia))
    by_cases hbet : rmqBetter isMax (A (blkStart + off))
        (A (blkStart + x.mem (rmqStkAddr wb n + (top - 1))))
    · have hcb : (rmqCondBetter isMax rVal rTmp2).Holds s₁ := by
        rw [rmqCondBetter_holds, hs₁_val, hs₁_t2]; exact hbet
      have hbr : ExecWithin (B := .standard) w (Code.branch (rmqCondBetter isMax rVal rTmp2)
          (ram[ rTmp ← #1 ]) (ram[ rTmp ← #0 ])) s₁ (s₁.set rTmp 1) 2 :=
        ExecWithin.branch_pos hcb (ExecWithin.const (hfit8.of_le (by lia)))
      have hfull : ExecWithin w (rmqPopCheckCode isMax) x (s₁.set rTmp 1) (11 + 2 + 1) :=
        ExecWithin.branch_pos hcond0 (hs₁.seq hbr)
      refine ⟨s₁.set rTmp 1, hfull.mono (by omega), hs₁_mem, fun r hr1 hr2 hr3 ↦ ?_,
        by wram_simp [hpos, hbet], by wram_simp⟩
      rw [Data.set_regs_of_ne hr2]
      exact hs₁_reg r hr1 hr2 hr3
    · have hcb : ¬ (rmqCondBetter isMax rVal rTmp2).Holds s₁ := by
        rw [rmqCondBetter_holds, hs₁_val, hs₁_t2]; exact hbet
      have hbr : ExecWithin (B := .standard) w (Code.branch (rmqCondBetter isMax rVal rTmp2)
          (ram[ rTmp ← #1 ]) (ram[ rTmp ← #0 ])) s₁ (s₁.set rTmp 0) 3 :=
        ExecWithin.branch_neg hcb (ExecWithin.const (hfit8.of_le (by lia)))
      have hfull : ExecWithin w (rmqPopCheckCode isMax) x (s₁.set rTmp 0) (11 + 3 + 1) :=
        ExecWithin.branch_pos hcond0 (hs₁.seq hbr)
      refine ⟨s₁.set rTmp 0, hfull.mono (by omega), hs₁_mem, fun r hr1 hr2 hr3 ↦ ?_,
        by wram_simp [hbet]; simp, by wram_simp⟩
      rw [Data.set_regs_of_ne hr2]
      exact hs₁_reg r hr1 hr2 hr3
  · have hcond0 : ¬ (Cond.lt rZero rTop).Holds x := by
      change ¬ x.regs rZero < x.regs rTop; omega
    have hfull : ExecWithin w (rmqPopCheckCode isMax) x (x.set rTmp 0) 3 :=
      ExecWithin.branch_neg hcond0 (ExecWithin.const (hfit.of_le (by lia)))
    refine ⟨x.set rTmp 0, hfull.mono (by omega), rfl, fun r _ hr2 _ ↦ Data.set_regs_of_ne hr2 0,
      by wram_simp [hpos]; simp, by wram_simp⟩

private theorem rmqBetter_trans {isMax : Bool} {x y z : ℕ}
    (h1 : rmqBetter isMax x y) (h2 : rmqBetter isMax y z) : rmqBetter isMax x z := by
  cases isMax
  · exact lt_trans h1 h2
  · exact lt_trans h2 h1

private theorem rmqPopLoop_spec (isMax : Bool) {n w aBase wb blkS off topStart : ℕ}
    {A : ℕ → ℕ} (hn : 1 ≤ n) (hfit : Fits w (wb + rmqSpace n))
    (hfitA : Fits w (aBase + n)) (hblk : blkS + off < n) (hoff_b : off < rmqB n)
    (htopStart_le : topStart ≤ off) :
    ∀ (top curMask : ℕ) (x : Data 20),
      top ≤ topStart →
      x.regs rA = aBase → x.regs rN = n → x.regs rWb = wb →
      x.regs rOne = 1 → x.regs rZero = 0 →
      x.regs rBlkS = blkS → x.regs rTop = top → x.regs rMask = curMask →
      x.regs rVal = A (blkS + off) →
      (∀ i < n, x.mem (aBase + i) = A i) →
      (∀ p < topStart, x.mem (rmqStkAddr wb n + p) < off) →
      (∀ p q, p < q → q < topStart →
        x.mem (rmqStkAddr wb n + p) < x.mem (rmqStkAddr wb n + q)) →
      curMask < 2 ^ rmqB n →
      (∀ j, curMask.testBit j = true ↔ ∃ p < top, x.mem (rmqStkAddr wb n + p) = j) →
      (∀ p, top ≤ p → p < topStart →
        rmqBetter isMax (A (blkS + off)) (A (blkS + x.mem (rmqStkAddr wb n + p)))) →
      (x.regs rTmp = 1 ↔
        0 < top ∧ rmqBetter isMax (A (blkS + off))
          (A (blkS + x.mem (rmqStkAddr wb n + (top - 1))))) →
      ∃ y topEnd maskEnd,
        ExecWithin w (Code.loop (.eq rTmp rOne) (rmqPopBodyCode isMax)) x y
          (27 * (top - topEnd) + 2) ∧
        y.mem = x.mem ∧
        (∀ r : Fin 20, r ≠ rAddr → r ≠ rTmp → r ≠ rTmp2 → r ≠ rTop → r ≠ rMask →
          y.regs r = x.regs r) ∧
        topEnd ≤ top ∧ y.regs rTop = topEnd ∧ y.regs rMask = maskEnd ∧
        maskEnd < 2 ^ rmqB n ∧
        (∀ j, maskEnd.testBit j = true ↔ ∃ p < topEnd, x.mem (rmqStkAddr wb n + p) = j) ∧
        (∀ p, topEnd ≤ p → p < topStart →
          rmqBetter isMax (A (blkS + off)) (A (blkS + x.mem (rmqStkAddr wb n + p)))) ∧
        (0 < topEnd →
          rmqLe isMax (A (blkS + x.mem (rmqStkAddr wb n + (topEnd - 1)))) (A (blkS + off))) := by
  intro top
  induction top with
  | zero =>
    intro curMask x _ _ _ _ hr1 _ _ hTop hMask _ _ _ _ hMaskLt hMaskIff hPop hTmp
    have hstop : ¬ (Cond.eq rTmp rOne).Holds x := by
      change ¬ x.regs rTmp = x.regs rOne
      rw [hr1, hTmp]; simp
    exact ⟨x, 0, curMask, ExecWithin.loop_exit hstop, rfl, fun _ _ _ _ _ _ ↦ rfl,
      le_rfl, hTop, hMask, hMaskLt, hMaskIff, hPop, fun h ↦ by omega⟩
  | succ top ih =>
    intro curMask x htopLe hrA hrN hrWb hr1 hr0 hrBlkS hTop hMask hVal
      hmemA hstkLt hstkStr hMaskLt hMaskIff hPop hTmp
    by_cases hc : (Cond.eq rTmp rOne).Holds x
    · have htmp1 : x.regs rTmp = 1 := by
        change x.regs rTmp = x.regs rOne at hc; rwa [hr1] at hc
      have hbet : rmqBetter isMax (A (blkS + off))
          (A (blkS + x.mem (rmqStkAddr wb n + top))) := by
        have := hTmp.1 htmp1
        simpa only [Nat.add_sub_cancel] using this.2
      have hstk_p_lt : x.mem (rmqStkAddr wb n + top) < off := hstkLt top (by lia)
      have hstk_p_b : x.mem (rmqStkAddr wb n + top) < rmqB n := lt_trans hstk_p_lt hoff_b
      have hstk_addr : wb + n + n + n + 7 + top = rmqStkAddr wb n + top := by lia
      have hbit_set : curMask.testBit (x.mem (rmqStkAddr wb n + top)) = true :=
        (hMaskIff _).2 ⟨top, by lia, rfl⟩
      have hclr := testBit_xor_one_shiftLeft_clear (i := 0) hMaskLt hstk_p_b hbit_set
      have htwoB_le := rmqTwoB_le hn
      have hmask_fit : Fits w (1 <<< x.mem (rmqStkAddr wb n + top)) := by
        apply hfit.of_le
        have h1 : (1 <<< x.mem (rmqStkAddr wb n + top)) < 2 ^ rmqB n := by
          rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by lia) hstk_p_b
        change _ ≤ wb + rmqSpace n
        lia
      have hxor_fit : Fits w (curMask ^^^ (1 <<< x.mem (rmqStkAddr wb n + top))) := by
          apply hfit.of_le
          lia
      have hfit8 : Fits w (wb + 8 * n + 7) := by simpa only [Nat.add_assoc] using hfit
      -- Step 1: pop 10 instructions
      let pop10 : Code .standard 20 :=
        ram[ rTop ← rTop - rOne; rAddr ← rWb + rN; rAddr ← rAddr + rN; rAddr ← rAddr + rN;
             rTmp2 ← #7; rAddr ← rAddr + rTmp2; rAddr ← rAddr + rTop; rTmp ← *rAddr;
             rTmp2 ← rOne <<< rTmp; rMask ← rMask ^^^ rTmp2 ]
      set newMask := curMask ^^^ (1 <<< x.mem (rmqStkAddr wb n + top))
      obtain ⟨s₁, hs₁, hs₁_mem, hs₁_reg, hs₁_top, hs₁_mask⟩ :
          ∃ z, ExecWithin w pop10 x z 10 ∧ z.mem = x.mem ∧
            (∀ r : Fin 20, r ≠ rAddr → r ≠ rTmp → r ≠ rTmp2 → r ≠ rTop → r ≠ rMask →
              z.regs r = x.regs r) ∧
            z.regs rTop = top ∧ z.regs rMask = newMask := by
          refine WP.exists_execWithin (by
          dsimp only [pop10]
          wram_exec [hrN, hrWb, hr1, hTop, hMask]
          · refine ⟨rfl, fun r h1 h2 h3 h4 h5 ↦ ?_, by
            wram_simp, by wram_simp [hstk_addr, newMask]⟩
            wram_simp [h1, h2, h3, h4, h5]
          all_goals first
            | simpa only [hstk_addr] using hmask_fit
            | simpa only [hstk_addr] using hxor_fit)
      -- Step 2: pop check (15 instructions)
      obtain ⟨s₂, hs₂, hs₂_mem, hs₂_reg, hs₂_tmp, _⟩ := rmqPopCheckCode_spec isMax
        hn hfit hfitA hblk
        (by rw [hs₁_reg rA (by decide) (by decide) (by decide) (by decide) (by decide), hrA])
        (by rw [hs₁_reg rN (by decide) (by decide) (by decide) (by decide) (by decide), hrN])
        (by rw [hs₁_reg rWb (by decide) (by decide) (by decide) (by decide) (by decide), hrWb])
        (by rw [hs₁_reg rOne (by decide) (by decide) (by decide) (by decide) (by decide), hr1])
        (by rw [hs₁_reg rZero (by decide) (by decide) (by decide) (by decide) (by decide), hr0])
        (by rw [hs₁_reg rBlkS (by decide) (by decide) (by decide) (by decide) (by decide), hrBlkS])
        hs₁_top
        (by rw [hs₁_reg rVal (by decide) (by decide) (by decide) (by decide) (by decide), hVal])
        (by rw [hs₁_mem]; exact hmemA) (by omega)
        (fun p hp ↦ by rw [hs₁_mem]; exact hstkLt p (by omega))
      have hnewMask_iff : ∀ j, newMask.testBit j = true ↔
          ∃ p < top, s₂.mem (rmqStkAddr wb n + p) = j := by
        intro j
        rw [hs₂_mem, hs₁_mem,
          (testBit_xor_one_shiftLeft_clear (i := j) hMaskLt hstk_p_b hbit_set).2]
        by_cases hj : j = x.mem (rmqStkAddr wb n + top)
        · subst hj
          simp only [↓reduceIte, Bool.false_eq_true, false_iff, not_exists, not_and]
          intro p hp heq
          exact ne_of_lt (hstkStr p top hp (by lia)) heq
        · simp only [hj, ↓reduceIte, hMaskIff j]
          constructor
          · rintro ⟨p, hp, hpeq⟩
            by_cases hpt : p = top
            · exact absurd (hpt ▸ hpeq).symm hj
            · exact ⟨p, by omega, hpeq⟩
          · rintro ⟨p, hp, hpeq⟩
            exact ⟨p, by omega, hpeq⟩
      have hnewPop : ∀ p, top ≤ p → p < topStart →
          rmqBetter isMax (A (blkS + off)) (A (blkS + s₂.mem (rmqStkAddr wb n + p))) := by
        intro p hp1 hp2
        rw [hs₂_mem, hs₁_mem]
        by_cases hpt : p = top
        · subst hpt; exact hbet
        · exact hPop p (by lia) hp2
      have hs₂_eq_x : ∀ r : Fin 20, r ≠ rAddr → r ≠ rTmp → r ≠ rTmp2 → r ≠ rTop → r ≠ rMask →
          s₂.regs r = x.regs r := fun r h1 h2 h3 h4 h5 ↦
        (hs₂_reg r h1 h2 h3).trans (hs₁_reg r h1 h2 h3 h4 h5)
      obtain ⟨y, topEnd, maskEnd, hy, hy_mem, hy_reg, htopEnd_le, hy_top, hy_mask,
          hmaskEnd_lt, hmaskEnd_iff, hpopEnd, hdone⟩ := ih newMask s₂ (by omega)
        (by rw [hs₂_eq_x rA (by decide) (by decide) (by decide) (by decide) (by decide), hrA])
        (by rw [hs₂_eq_x rN (by decide) (by decide) (by decide) (by decide) (by decide), hrN])
        (by rw [hs₂_eq_x rWb (by decide) (by decide) (by decide) (by decide) (by decide), hrWb])
        (by rw [hs₂_eq_x rOne (by decide) (by decide) (by decide) (by decide) (by decide), hr1])
        (by rw [hs₂_eq_x rZero (by decide) (by decide) (by decide) (by decide) (by decide), hr0])
        (by rw [hs₂_eq_x rBlkS (by decide) (by decide) (by decide) (by decide) (by decide), hrBlkS])
        (by rw [hs₂_reg rTop (by decide) (by decide) (by decide), hs₁_top])
        (by rw [hs₂_reg rMask (by decide) (by decide) (by decide), hs₁_mask])
        (by rw [hs₂_eq_x rVal (by decide) (by decide) (by decide) (by decide) (by decide), hVal])
        (by rw [hs₂_mem, hs₁_mem]; exact hmemA)
        (by rw [hs₂_mem, hs₁_mem]; exact hstkLt)
        (by rw [hs₂_mem, hs₁_mem]; exact hstkStr)
        hclr.1 hnewMask_iff hnewPop (by rw [hs₂_mem]; exact hs₂_tmp)
      have hbody : ExecWithin w (rmqPopBodyCode isMax) x s₂ (10 + 15) := hs₁.seq hs₂
      have hstep : ExecWithin w (Code.loop (.eq rTmp rOne) (rmqPopBodyCode isMax)) x y
          (10 + 15 + (27 * (top - topEnd) + 2) + 2) :=
        ExecWithin.loop_iter hc hbody hy
      refine ⟨y, topEnd, maskEnd, hstep.mono (by omega),
        hy_mem.trans (hs₂_mem.trans hs₁_mem),
        fun r h1 h2 h3 h4 h5 ↦ (hy_reg r h1 h2 h3 h4 h5).trans (hs₂_eq_x r h1 h2 h3 h4 h5),
        by omega, hy_top, hy_mask, hmaskEnd_lt,
        by simpa only [hs₂_mem, hs₁_mem] using hmaskEnd_iff,
        by simpa only [hs₂_mem, hs₁_mem] using hpopEnd,
        by simpa only [hs₂_mem, hs₁_mem] using hdone⟩
    · have hnot : ¬ rmqBetter isMax (A (blkS + off))
          (A (blkS + x.mem (rmqStkAddr wb n + top))) := by
        intro hbet
        apply hc
        change x.regs rTmp = x.regs rOne
        rw [hr1, hTmp]
        exact ⟨Nat.succ_pos _, by simpa only [Nat.add_sub_cancel] using hbet⟩
      refine ⟨x, top + 1, curMask, (ExecWithin.loop_exit hc).mono (by lia), rfl,
        fun _ _ _ _ _ _ ↦ rfl, le_rfl, hTop, hMask, hMaskLt, hMaskIff, hPop, fun _ ↦ ?_⟩
      simpa only [Nat.add_sub_cancel] using rmqLe_of_not_better hnot

private theorem rmqPushCode_spec {n w wb topEnd maskEnd off j : ℕ}
    (hn : 1 ≤ n) (hfit : Fits w (wb + rmqSpace n))
    (htop_le : topEnd ≤ off) (hoff_b : off < rmqB n) (hj_lt : j < n)
    (hmask_lt : maskEnd < 2 ^ rmqB n) {v : Data 20}
    (hvN : v.regs rN = n) (hvWb : v.regs rWb = wb) (hv1 : v.regs rOne = 1)
    (hvTop : v.regs rTop = topEnd) (hvMask : v.regs rMask = maskEnd)
    (hvK : v.regs rK = off) (hvJ : v.regs rJ = j) :
    let finalMask := maskEnd ||| (1 <<< off)
    ∃ z, ExecWithin w (rmqPush1Code.seq rmqPush2Code) v z 18 ∧
      (∀ r : Fin 20, r ≠ rAddr → r ≠ rTmp2 → r ≠ rTop → r ≠ rMask → r ≠ rJ → r ≠ rK →
        z.regs r = v.regs r) ∧
      z.regs rTop = topEnd + 1 ∧ z.regs rMask = finalMask ∧
      z.regs rJ = j + 1 ∧ z.regs rK = off + 1 ∧
      z.mem = Function.update (Function.update v.mem (rmqStkAddr wb n + topEnd) off)
        (rmqMaskAddr wb n + j) finalMask := by
  intro finalMask
  have hfit8 : Fits w (wb + 8 * n + 7) := by simpa only [Nat.add_assoc] using hfit
  have htwoB_le := rmqTwoB_le hn
  have hb_le := rmqB_le hn
  have hor_prop := testBit_or_one_shiftLeft_lt (i := 0) hmask_lt hoff_b
  have hstk_w_addr : wb + n + n + n + 7 + topEnd = rmqStkAddr wb n + topEnd := by lia
  have hmask_w_addr : wb + n + n + 7 + j = rmqMaskAddr wb n + j := by lia
  have h1off_fit : Fits w (1 <<< off) := hfit8.of_le (by
     have h1 : (1 <<< off) < 2 ^ rmqB n := by
       rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by lia) hoff_b
     lia)
  have hfm_fit : Fits w finalMask := hfit8.of_le (by lia)
  obtain ⟨v₄, hv₄, hv₄_reg, hv₄_top, hv₄_mask, hv₄_mem⟩ :
      ∃ z, ExecWithin w rmqPush1Code v z 10 ∧
        (∀ r : Fin 20, r ≠ rAddr → r ≠ rTmp2 → r ≠ rTop → r ≠ rMask → z.regs r = v.regs r) ∧
        z.regs rTop = topEnd + 1 ∧ z.regs rMask = finalMask ∧
        z.mem = Function.update v.mem (rmqStkAddr wb n + topEnd) off := by
      refine WP.exists_execWithin (by
      dsimp only [rmqPush1Code]
      wram_exec [hvN, hvWb, hv1, hvTop, hvMask, hvK]
      · refine ⟨fun r h1 h2 h3 h4 ↦ ?_, by
          wram_simp, by wram_simp [finalMask],
          by wram_simp [hstk_w_addr]⟩
        wram_simp [h1, h2, h3, h4])
  obtain ⟨z, hz₂, hz₂_reg, hz₂_J, hz₂_K, hz_mem⟩ :
      ∃ z, ExecWithin w rmqPush2Code v₄ z 8 ∧
        (∀ r : Fin 20, r ≠ rAddr → r ≠ rTmp2 → r ≠ rJ → r ≠ rK → z.regs r = v₄.regs r) ∧
        z.regs rJ = j + 1 ∧ z.regs rK = off + 1 ∧
        z.mem = Function.update (Function.update v.mem (rmqStkAddr wb n + topEnd) off)
          (rmqMaskAddr wb n + j) finalMask := by
      refine WP.exists_execWithin (by
      dsimp only [rmqPush2Code]
      wram_exec [hv₄_reg rN (by decide) (by decide) (by decide) (by decide), hvN,
        hv₄_reg rWb (by decide) (by decide) (by decide) (by decide), hvWb,
        hv₄_reg rOne (by decide) (by decide) (by decide) (by decide), hv1,
        hv₄_reg rJ (by decide) (by decide) (by decide) (by decide), hvJ,
        hv₄_reg rK (by decide) (by decide) (by decide) (by decide), hvK, hv₄_mask]
      · refine ⟨fun r h1 h2 h3 h4 ↦ ?_, by
          wram_simp, by wram_simp,
          by wram_simp [hv₄_mem, hmask_w_addr, finalMask]⟩
        wram_simp [h1, h2, h3, h4])
  exact ⟨z, hv₄.seq hz₂,
    fun r h1 h2 h3 h4 h5 h6 ↦ (hz₂_reg r h1 h2 h5 h6).trans (hv₄_reg r h1 h2 h3 h4),
    (hz₂_reg rTop (by decide) (by decide) (by decide) (by decide)).trans hv₄_top,
    (hz₂_reg rMask (by decide) (by decide) (by decide) (by decide)).trans hv₄_mask,
    hz₂_J, hz₂_K, hz_mem⟩

/-- Inner per-block monotone-stack loop (`rJ ∈ [blkS, blkE)`) computing all `mask[r]` in block `B`
and leaving the block optimum offset at `stk[0]`. -/
private theorem rmqBlockLoop_spec (isMax : Bool) {n w aBase wb B blkE : ℕ} {A : ℕ → ℕ}
    (hn : 1 ≤ n) (hfit : Fits w (wb + rmqSpace n)) (hfitA : Fits w (aBase + n))
    (hA_disj : ∀ i < n, ¬ (Block.mk (rmqMaskAddr wb n) (2 * n + rmqM n)).Owns (aBase + i))
    (hB_lt : B < rmqM n) (hblkE_eq : blkE = min n (B * rmqB n + rmqB n))
    (hblkS_lt : B * rmqB n < n)
    {u₀ : Data 20} (hA : u₀.regs rA = aBase) (hN : u₀.regs rN = n) (hWb : u₀.regs rWb = wb)
    (hOne : u₀.regs rOne = 1) (hZero : u₀.regs rZero = 0)
    (hBlkS : u₀.regs rBlkS = B * rmqB n) (hBlkE : u₀.regs rBlkE = blkE)
    (hTop : u₀.regs rTop = 0) (hMask : u₀.regs rMask = 0)
    (hJ : u₀.regs rJ = B * rmqB n) (hK : u₀.regs rK = 0)
    (hmemA : ∀ i < n, u₀.mem (aBase + i) = A i)
    (hMasks0 : ∀ r < B * rmqB n,
      u₀.mem (rmqMaskAddr wb n + r) < 2 ^ rmqB n ∧
      ∀ offL ≤ r % rmqB n,
        0 < (u₀.mem (rmqMaskAddr wb n + r) >>> offL) ∧
        ∀ d, IsLsb (u₀.mem (rmqMaskAddr wb n + r) >>> offL) d →
          offL + d ≤ r % rmqB n ∧
          ∀ t, (r / rmqB n) * rmqB n + offL ≤ t → t ≤ r →
            rmqLe isMax (A ((r / rmqB n) * rmqB n + offL + d)) (A t)) :
    ∃ u₁, ExecWithin w (Code.loop (.lt rJ rBlkE) (rmqBlockElemCode isMax)) u₀ u₁
        (68 * (blkE - B * rmqB n) + 2) ∧
      (∀ r : Fin 20, r ≠ rAddr → r ≠ rVal → r ≠ rTmp → r ≠ rTmp2 →
        r ≠ rTop → r ≠ rMask → r ≠ rJ → r ≠ rK → u₁.regs r = u₀.regs r) ∧
      (∀ r < blkE,
        u₁.mem (rmqMaskAddr wb n + r) < 2 ^ rmqB n ∧
        ∀ offL ≤ r % rmqB n,
          0 < (u₁.mem (rmqMaskAddr wb n + r) >>> offL) ∧
          ∀ d, IsLsb (u₁.mem (rmqMaskAddr wb n + r) >>> offL) d →
            offL + d ≤ r % rmqB n ∧
            ∀ t, (r / rmqB n) * rmqB n + offL ≤ t → t ≤ r →
              rmqLe isMax (A ((r / rmqB n) * rmqB n + offL + d)) (A t)) ∧
      (let off0 := u₁.mem (rmqStkAddr wb n + 0)
       off0 < blkE - B * rmqB n ∧
       ∀ t, B * rmqB n ≤ t → t < blkE → rmqLe isMax (A (B * rmqB n + off0)) (A t)) ∧
      (∀ B' < B, u₁.mem (rmqStAddr wb n + B') = u₀.mem (rmqStAddr wb n + B')) ∧
      Modifies (Block.mk (rmqMaskAddr wb n) (2 * n + rmqM n)).footprint u₀.mem u₁.mem := by
  have hb_pos := rmqB_pos n
  have hb_le := rmqB_le hn
  set blkS := B * rmqB n
  let InnerInv (u : Data 20) : Prop :=
    (∀ r : Fin 20, r ≠ rAddr → r ≠ rVal → r ≠ rTmp → r ≠ rTmp2 →
      r ≠ rTop → r ≠ rMask → r ≠ rJ → r ≠ rK → u.regs r = u₀.regs r) ∧
    blkS ≤ u.regs rJ ∧ u.regs rJ ≤ blkE ∧ u.regs rK = u.regs rJ - blkS ∧
    StackInv isMax A blkS (rmqB n) (u.regs rK) (u.regs rTop) (u.regs rMask)
      (fun p ↦ u.mem (rmqStkAddr wb n + p)) ∧
    (0 < u.regs rK → 0 < u.regs rTop) ∧
    (∀ r < u.regs rJ,
      u.mem (rmqMaskAddr wb n + r) < 2 ^ rmqB n ∧
      ∀ offL ≤ r % rmqB n,
        0 < (u.mem (rmqMaskAddr wb n + r) >>> offL) ∧
        ∀ d, IsLsb (u.mem (rmqMaskAddr wb n + r) >>> offL) d →
          offL + d ≤ r % rmqB n ∧
          ∀ t, (r / rmqB n) * rmqB n + offL ≤ t → t ≤ r →
            rmqLe isMax (A ((r / rmqB n) * rmqB n + offL + d)) (A t)) ∧
    (∀ B' < B, u.mem (rmqStAddr wb n + B') = u₀.mem (rmqStAddr wb n + B')) ∧
    Modifies (Block.mk (rmqMaskAddr wb n) (2 * n + rmqM n)).footprint u₀.mem u.mem
  have hInner0 : InnerInv u₀ := by
    refine ⟨fun _ _ _ _ _ _ _ _ _ ↦ rfl, by rw [hJ], by rw [hJ]; lia,
      by rw [hJ, hK]; lia, ?_, by rw [hK]; lia,
      fun r hr ↦ hMasks0 r (by rw [hJ] at hr; exact hr), fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    rw [hK, hTop, hMask]
    exact ⟨le_rfl, Nat.two_pow_pos _, fun _ h ↦ by
      omega, fun _ _ _ h ↦ by
      omega,
      fun _ _ _ h ↦ by omega, fun j ↦ by simp, fun _ h ↦ by omega⟩
  let Φ_inner (u : Data 20) : ℕ := 68 * (blkE - u.regs rJ) + 27 * u.regs rTop
  obtain ⟨u₁, hu₁, hIu₁, hstopI⟩ := ExecWithin.loop_potential (w := w) (cond := .lt rJ rBlkE)
    (body := rmqBlockElemCode isMax) InnerInv Φ_inner (by
    intro u hu hcu
    obtain ⟨uReg, ujLo, ujHi, ukEq, hStk, _, uMasks, uSt, uMod⟩ := hu
    have urA : u.regs rA = aBase :=
      (uReg rA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hA
    have urN : u.regs rN = n :=
      (uReg rN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hN
    have urWb : u.regs rWb = wb :=
      (uReg rWb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hWb
    have ur1 : u.regs rOne = 1 :=
      (uReg rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hOne
    have ur0 : u.regs rZero = 0 :=
      (uReg rZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hZero
    have urBlkS : u.regs rBlkS = blkS :=
      (uReg rBlkS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hBlkS
    have urBlkE : u.regs rBlkE = blkE :=
      (uReg rBlkE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hBlkE
    set j := u.regs rJ with hj_reg
    set off := u.regs rK
    set top := u.regs rTop
    set curMask := u.regs rMask
    have hjlt : j < blkE := by change u.regs rJ < u.regs rBlkE at hcu; rwa [urBlkE] at hcu
    have hj_eq : blkS + off = j := by omega
    have hoff_b : off < rmqB n := by omega
    have hmemA_u : ∀ i < n, u.mem (aBase + i) = A i := fun i hi ↦ by
      rw [uMod (aBase + i) (by rw [Block.mem_footprint]; exact hA_disj i hi)]
      exact hmemA i hi
    -- Step A: load `val = A[j]` (2 instructions)
    let loadVal : Code .standard 20 := ram[ rAddr ← rA + rJ; rVal ← *rAddr ]
    obtain ⟨v₁, hv₁, hv₁_mem, hv₁_reg, hv₁_val⟩ :
        ∃ z, ExecWithin w loadVal u z 2 ∧ z.mem = u.mem ∧
          (∀ r : Fin 20, r ≠ rAddr → r ≠ rVal → z.regs r = u.regs r) ∧
          z.regs rVal = A (blkS + off) := by refine WP.exists_execWithin (by
        dsimp only [loadVal]
        wram_exec [urA, ← hj_reg]
        refine ⟨rfl, fun r h1 h2 ↦ ?_, by wram_simp [hmemA_u j (by omega), hj_eq]⟩
        wram_simp [h1, h2])
    -- Step B: initial pop check (15 instructions)
    obtain ⟨v₂, hv₂, hv₂_mem, hv₂_reg, hv₂_tmp, _⟩ := rmqPopCheckCode_spec isMax
      hn hfit hfitA (by lia)
      (by rw [hv₁_reg rA (by decide) (by decide), urA])
      (by rw [hv₁_reg rN (by decide) (by decide), urN])
      (by rw [hv₁_reg rWb (by decide) (by decide), urWb])
      (by rw [hv₁_reg rOne (by decide) (by decide), ur1])
      (by rw [hv₁_reg rZero (by decide) (by decide), ur0])
      (by rw [hv₁_reg rBlkS (by decide) (by decide), urBlkS])
      (by rw [hv₁_reg rTop (by decide) (by decide)])
      hv₁_val (by rw [hv₁_mem]; exact hmemA_u) hStk.top_le
      (fun p hp ↦ by rw [hv₁_mem]; exact hStk.stk_lt p hp)
    have hv₂_eq_u : ∀ r : Fin 20, r ≠ rAddr → r ≠ rVal → r ≠ rTmp → r ≠ rTmp2 →
        v₂.regs r = u.regs r := fun r h1 h2 h3 h4 ↦
      (hv₂_reg r h1 h3 h4).trans (hv₁_reg r h1 h2)
    -- Step C: pop loop (`27 * (top - topEnd) + 2` instructions)
    obtain ⟨v₃, topEnd, maskEnd, hv₃, hv₃_mem, hv₃_reg, htopEnd_le, hv₃_top, hv₃_mask,
        hmaskEnd_lt, hmaskEnd_iff, hpopEnd, hdone⟩ := rmqPopLoop_spec isMax
      (blkS := blkS) (off := off) (A := A) hn hfit hfitA
      (by omega) hoff_b hStk.top_le top curMask v₂ le_rfl
      (by rw [hv₂_eq_u rA (by decide) (by decide) (by decide) (by decide), urA])
      (by rw [hv₂_eq_u rN (by decide) (by decide) (by decide) (by decide), urN])
      (by rw [hv₂_eq_u rWb (by decide) (by decide) (by decide) (by decide), urWb])
      (by rw [hv₂_eq_u rOne (by decide) (by decide) (by decide) (by decide), ur1])
      (by rw [hv₂_eq_u rZero (by decide) (by decide) (by decide) (by decide), ur0])
      (by rw [hv₂_eq_u rBlkS (by decide) (by decide) (by decide) (by decide), urBlkS])
      (by rw [hv₂_eq_u rTop (by decide) (by decide) (by decide) (by decide)])
      (by rw [hv₂_eq_u rMask (by decide) (by decide) (by decide) (by decide)])
      (by rw [hv₂_reg rVal (by decide) (by decide) (by decide), hv₁_val])
      (by rw [hv₂_mem, hv₁_mem]; exact hmemA_u)
      (by rw [hv₂_mem, hv₁_mem]; exact hStk.stk_lt)
      (by rw [hv₂_mem, hv₁_mem]; exact hStk.stk_strict)
      hStk.mask_lt (by simpa only [hv₂_mem, hv₁_mem] using hStk.mask_iff)
      (fun p h1 h2 ↦ by omega) (by rw [hv₂_mem]; exact hv₂_tmp)
    have hv₃_mem_u : v₃.mem = u.mem := hv₃_mem.trans (hv₂_mem.trans hv₁_mem)
    have hv₃_eq_u : ∀ r : Fin 20, r ≠ rAddr → r ≠ rVal → r ≠ rTmp → r ≠ rTmp2 →
        r ≠ rTop → r ≠ rMask → v₃.regs r = u.regs r := fun r h1 h2 h3 h4 h5 h6 ↦
      (hv₃_reg r h1 h3 h4 h5 h6).trans (hv₂_eq_u r h1 h2 h3 h4)
    -- Step D: push `off` and write `mask[j]` (18 instructions)
    set finalMask := maskEnd ||| (1 <<< off)
    obtain ⟨u', hu', hu'_reg, hu'_top, hu'_mask, hu'_J, hu'_K, hu'_mem₀⟩ :=
      rmqPushCode_spec (j := j) hn hfit (by have := hStk.top_le; lia) hoff_b (by lia)
        hmaskEnd_lt
        (by
          rw [hv₃_eq_u rN (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), urN])
        (by
          rw [hv₃_eq_u rWb (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), urWb])
        (by
          rw [hv₃_eq_u rOne (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), ur1])
        hv₃_top hv₃_mask
        (by
          rw [hv₃_eq_u rK (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)])
        (by
          rw [hv₃_eq_u rJ (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)])
    have hu'_mem : u'.mem = Function.update (Function.update u.mem (rmqStkAddr wb n + topEnd) off)
        (rmqMaskAddr wb n + j) finalMask := by simpa only [hv₃_mem_u, finalMask] using hu'_mem₀
    have hu'_eq_u₀ : ∀ r : Fin 20, r ≠ rAddr → r ≠ rVal → r ≠ rTmp → r ≠ rTmp2 →
        r ≠ rTop → r ≠ rMask → r ≠ rJ → r ≠ rK → u'.regs r = u₀.regs r :=
      fun r h1 h2 h3 h4 h5 h6 h7 h8 ↦
        ((hu'_reg r h1 h4 h5 h6 h7 h8).trans (hv₃_eq_u r h1 h2 h3 h4 h5 h6)).trans
          (uReg r h1 h2 h3 h4 h5 h6 h7 h8)
    have hstk_u' : ∀ p < topEnd + 1,
        u'.mem (rmqStkAddr wb n + p) =
          if p = topEnd then off else u.mem (rmqStkAddr wb n + p) := by
      intro p hp
      rw [hu'_mem, Function.update_of_ne (by lia)]
      by_cases hpe : p = topEnd
      · subst hpe; simp
      · simp [hpe]
    have hStk_next : StackInv isMax A blkS (rmqB n) (off + 1) (topEnd + 1) finalMask
        (fun p ↦ u'.mem (rmqStkAddr wb n + p)) :=
      stackInv_push_step hoff_b hStk htopEnd_le hmaskEnd_lt
        (by simpa only [hv₂_mem, hv₁_mem] using hmaskEnd_iff)
        (by simpa only [hv₂_mem, hv₁_mem] using hpopEnd)
        (by simpa only [hv₂_mem, hv₁_mem] using hdone) hstk_u'
    have htop_le := hStk.top_le
    refine ⟨u', 2 + 15 + ((27 * (top - topEnd) + 2) + 18),
      (hv₁.seq hv₂).seq (hv₃.seq hu'), ?_, ?_⟩
    · refine ⟨hu'_eq_u₀, by
        rw [hu'_J]; omega, by rw [hu'_J]; omega, by rw [hu'_J, hu'_K]; omega,
        by rw [hu'_K, hu'_top, hu'_mask]; exact hStk_next, by rw [hu'_top]; omega, ?_, ?_, ?_⟩
      · intro r hr
        rw [hu'_J] at hr
        by_cases hrj : r = j
        · rw [hrj, hu'_mem, Function.update_self]
          have hdiv : j / rmqB n = B := by
            rw [← hj_eq]; dsimp only [blkS]
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hb_pos,
              Nat.div_eq_of_lt hoff_b, Nat.zero_add]
          have hmod : j % rmqB n = off := by
            rw [← hj_eq]; dsimp only [blkS]
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt hoff_b]
          rw [hdiv, hmod]
          have hcert := stackInv_certifies_mask hoff_b hStk_next (Nat.succ_pos _)
            (by simp only [Nat.add_sub_cancel]; rw [hstk_u' topEnd (by omega)]; simp)
          simpa only [blkS, hj_eq] using hcert
        · rw [hu'_mem,
            Function.update_of_ne (by lia : rmqMaskAddr wb n + r ≠ rmqMaskAddr wb n + j),
            Function.update_of_ne (by lia)]
          exact uMasks r (by lia)
      · intro B' hB'
        rw [hu'_mem, Function.update_of_ne (by lia),
          Function.update_of_ne (by lia)]
        exact uSt B' hB'
      · intro a ha
        rw [hu'_mem]
        have h1 : a ≠ rmqMaskAddr wb n + j := fun h ↦ ha (by
          simp only [Block.mem_footprint, Block.Owns, h]; lia)
        have h2 : a ≠ rmqStkAddr wb n + topEnd := fun h ↦ ha (by
          simp only [Block.mem_footprint, Block.Owns, h];  lia)
        rw [Function.update_of_ne h1, Function.update_of_ne h2]
        exact uMod a ha
    · dsimp only [Φ_inner]; rw [hu'_J, hu'_top]; lia) hInner0
  obtain ⟨u₁Reg, _, u₁Jle, u₁Keq, u₁Stk, u₁TopPos, u₁Masks, u₁St, u₁Mod⟩ := hIu₁
  have hu₁_BlkE : u₁.regs rBlkE = blkE :=
    (u₁Reg rBlkE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans hBlkE
  have hu₁_J : u₁.regs rJ = blkE := by
    change ¬ u₁.regs rJ < u₁.regs rBlkE at hstopI; rw [hu₁_BlkE] at hstopI; omega
  have hu₁_K : u₁.regs rK = blkE - blkS := by rw [u₁Keq, hu₁_J]
  have hbot := stackInv_bottom_opt u₁Stk (u₁TopPos (by omega))
  rw [hu₁_K] at hbot
  have hphi0 : Φ_inner u₀ = 68 * (blkE - blkS) := by dsimp only [Φ_inner]; rw [hJ, hTop]; omega
  refine ⟨u₁, hu₁.mono (by omega), u₁Reg, fun r hr ↦ u₁Masks r (by rw [hu₁_J]; exact hr),
    ⟨hbot.1, fun t ht1 ht2 ↦ hbot.2 t ht1 (by omega)⟩, u₁St, u₁Mod⟩

/-- Block epilogue: stores `st[B] ← blkS + stk[0]`, advances `blkS ← blkS + b`, `B ← B + 1`. -/
private theorem rmqBlockEpi_spec {n w wb B : ℕ}
    (hn : 1 ≤ n) (hfit : Fits w (wb + rmqSpace n)) (hB_lt : B < rmqM n)
    {u₁ : Data 20} (hstk0_lt : u₁.mem (rmqStkAddr wb n + 0) < rmqB n)
    (hN : u₁.regs rN = n) (hWb : u₁.regs rWb = wb)
    (hB : u₁.regs rB = rmqB n) (hOne : u₁.regs rOne = 1)
    (hI : u₁.regs rI = B) (hBlkS : u₁.regs rBlkS = B * rmqB n) :
    ∃ s', ExecWithin w (ram[
        rAddr ← rWb + rN; rAddr ← rAddr + rN; rAddr ← rAddr + rN;
        rTmp2 ← #7; rAddr ← rAddr + rTmp2; rTmp ← *rAddr;
        rVal ← rBlkS + rTmp; rAddr ← rAddr + rN; rAddr ← rAddr + rI;
        *rAddr ← rVal; rBlkS ← rBlkS + rB; rI ← rI + rOne
      ]) u₁ s' 12 ∧
      (∀ r : Fin 20, r ≠ rAddr → r ≠ rTmp2 → r ≠ rTmp → r ≠ rVal →
        r ≠ rBlkS → r ≠ rI → s'.regs r = u₁.regs r) ∧
      s'.regs rI = B + 1 ∧ s'.regs rBlkS = (B + 1) * rmqB n ∧
      s'.mem = Function.update u₁.mem (rmqStAddr wb n + B)
        (B * rmqB n + u₁.mem (rmqStkAddr wb n + 0)) := by
  have hfit8 : Fits w (wb + 8 * n + 7) := by simpa only [Nat.add_assoc] using hfit
  have hm_le := rmqM_le hn
  have hBlkE_raw : B * rmqB n + rmqB n < 2 * n := by
    have := rmqM_mul_b_lt hn
    have hle : (B + 1) * rmqB n ≤ rmqM n * rmqB n := Nat.mul_le_mul_right _ (by lia)
    rw [Nat.add_mul, one_mul] at hle; lia
  have hstk0_addr : wb + n + n + n + 7 = rmqStkAddr wb n := by lia
  have hstB_addr : rmqStkAddr wb n + n + B = rmqStAddr wb n + B := by lia
  simp only [Nat.add_zero] at hstk0_lt ⊢
  refine WP.exists_execWithin (by
    wram_exec [hN, hWb, hB, hOne, hI, hBlkS]
    · refine ⟨fun r h1 h2 h3 h4 h5 h6 ↦ ?_, by
        wram_simp, by wram_simp; ring,
        by wram_simp [hstk0_addr, hstB_addr]⟩
      wram_simp [h1, h2, h3, h4, h5, h6]
    · exact hfit8.of_le (by rw [hstk0_addr]; lia))

theorem rmqMasksCode_spec (isMax : Bool) {n w aBase wb : ℕ} {A : ℕ → ℕ}
    (hn : 1 ≤ n) (hfit : Fits w (wb + rmqSpace n)) (hfitA : Fits w (aBase + n))
    (hA_disj : ∀ i < n, ¬ (Block.mk (rmqMaskAddr wb n) (2 * n + rmqM n)).Owns (aBase + i))
    {x : Data 20} (hA : x.regs rA = aBase) (hN : x.regs rN = n) (hWb : x.regs rWb = wb)
    (hB : x.regs rB = rmqB n) (hTwoB : x.regs rTwoB = rmqTwoB n)
    (hM : x.regs rM = rmqM n) (hL : x.regs rL = rmqL n)
    (hmemA : ∀ i < n, x.mem (aBase + i) = A i) :
    ∃ y, ExecWithin w (rmqMasksCode isMax) x y (94 * n + 10) ∧
      y.regs rA = aBase ∧ y.regs rN = n ∧ y.regs rWb = wb ∧
      y.regs rB = rmqB n ∧ y.regs rTwoB = rmqTwoB n ∧
      y.regs rM = rmqM n ∧ y.regs rL = rmqL n ∧
      InBlockMaskValid isMax A n (rmqB n) (fun i ↦ y.mem (rmqMaskAddr wb n + i)) ∧
      (∀ B < rmqM n,
        let idx := y.mem (rmqStAddr wb n + B)
        B * rmqB n ≤ idx ∧ idx < min n ((B + 1) * rmqB n) ∧
        ∀ t, B * rmqB n ≤ t → t < min n ((B + 1) * rmqB n) → rmqLe isMax (A idx) (A t)) ∧
      Modifies (Block.mk (rmqMaskAddr wb n) (2 * n + rmqM n)).footprint x.mem y.mem := by
  have hfit8 : Fits w (wb + 8 * n + 7) := by simpa only [Nat.add_assoc] using hfit
  have hb_pos := rmqB_pos n
  have hm_le := rmqM_le hn
  let setupCode : Code .standard 20 := ram[ rOne ← #1; rZero ← #0; rI ← #0; rBlkS ← #0 ]
  obtain ⟨s₀, hs₀, hs₀_mem, hs₀_reg, hs₀_1, hs₀_0, hs₀_I, hs₀_BlkS⟩ :
      ∃ z, ExecWithin w setupCode x z 4 ∧ z.mem = x.mem ∧
        (∀ r : Fin 20, r ≠ rOne → r ≠ rZero → r ≠ rI → r ≠ rBlkS → z.regs r = x.regs r) ∧
        z.regs rOne = 1 ∧ z.regs rZero = 0 ∧ z.regs rI = 0 ∧ z.regs rBlkS = 0 := by
      refine WP.exists_execWithin (by
      dsimp only [setupCode]
      wram_exec
      exact ⟨rfl, fun r h1 h2 h3 h4 ↦ by
        wram_simp [h1, h2, h3, h4],
        by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩)
  let OuterInv (s : Data 20) : Prop :=
    let B := s.regs rI
    s.regs rA = aBase ∧ s.regs rN = n ∧ s.regs rWb = wb ∧ s.regs rB = rmqB n ∧
    s.regs rTwoB = rmqTwoB n ∧ s.regs rM = rmqM n ∧ s.regs rL = rmqL n ∧
    s.regs rOne = 1 ∧ s.regs rZero = 0 ∧
    B ≤ rmqM n ∧ s.regs rBlkS = B * rmqB n ∧
    (∀ r < min n (B * rmqB n),
      s.mem (rmqMaskAddr wb n + r) < 2 ^ rmqB n ∧
      ∀ offL ≤ r % rmqB n,
        0 < (s.mem (rmqMaskAddr wb n + r) >>> offL) ∧
        ∀ d, IsLsb (s.mem (rmqMaskAddr wb n + r) >>> offL) d →
          offL + d ≤ r % rmqB n ∧
          ∀ t, (r / rmqB n) * rmqB n + offL ≤ t → t ≤ r →
            rmqLe isMax (A ((r / rmqB n) * rmqB n + offL + d)) (A t)) ∧
    (∀ B' < B,
      let idx := s.mem (rmqStAddr wb n + B')
      B' * rmqB n ≤ idx ∧ idx < min n ((B' + 1) * rmqB n) ∧
      ∀ t, B' * rmqB n ≤ t → t < min n ((B' + 1) * rmqB n) → rmqLe isMax (A idx) (A t)) ∧
    Modifies (Block.mk (rmqMaskAddr wb n) (2 * n + rmqM n)).footprint x.mem s.mem
  let outerBody : Code .standard 20 :=
    (ram[
      rBlkE ← rBlkS + rB;
      if rN < rBlkE then [ rBlkE ← rN ] else [ rBlkE ← rBlkE ];
      rTop ← #0; rMask ← #0; rJ ← rBlkS; rK ← #0
    ]).seq ((Code.loop (.lt rJ rBlkE) (rmqBlockElemCode isMax)).seq
    (ram[
      rAddr ← rWb + rN; rAddr ← rAddr + rN; rAddr ← rAddr + rN;
      rTmp2 ← #7; rAddr ← rAddr + rTmp2; rTmp ← *rAddr;
      rVal ← rBlkS + rTmp; rAddr ← rAddr + rN; rAddr ← rAddr + rI;
      *rAddr ← rVal; rBlkS ← rBlkS + rB; rI ← rI + rOne
    ]))
  have hOuter0 : OuterInv s₀ := by
      refine ⟨(hs₀_reg rA (by decide) (by decide) (by decide) (by decide)).trans hA,
      (hs₀_reg rN (by decide) (by decide) (by decide) (by decide)).trans hN,
      (hs₀_reg rWb (by decide) (by decide) (by decide) (by decide)).trans hWb,
      (hs₀_reg rB (by decide) (by decide) (by decide) (by decide)).trans hB,
      (hs₀_reg rTwoB (by decide) (by decide) (by decide) (by decide)).trans hTwoB,
      (hs₀_reg rM (by decide) (by decide) (by decide) (by decide)).trans hM,
      (hs₀_reg rL (by decide) (by decide) (by decide) (by decide)).trans hL,
      hs₀_1, hs₀_0, by rw [hs₀_I]; exact Nat.zero_le _, by rw [hs₀_I, hs₀_BlkS]; simp,
      fun r hr ↦ by rw [hs₀_I] at hr; simp at hr,
      fun B' hB' ↦ by rw [hs₀_I] at hB'; omega,
      by rw [hs₀_mem]; exact fun _ _ ↦ rfl⟩
  let Φ_outer (s : Data 20) : ℕ :=
    68 * (n - min n (s.regs rI * rmqB n)) + 26 * (rmqM n - s.regs rI)
  obtain ⟨y, hy, hOy, hstopO⟩ := ExecWithin.loop_potential (w := w) (cond := .lt rI rM)
    (body := outerBody) OuterInv Φ_outer (by
    intro s hs hc
    obtain ⟨hrA, hrN, hrWb, hrB, hrTwoB, hrM, hrL, hr1, hr0, hBle, hBlkS, hMasks, hSt, hMod⟩ := hs
    set B := s.regs rI with hB_reg
    have hBlt : B < rmqM n := by change s.regs rI < s.regs rM at hc; rwa [hrM] at hc
    have hBlkS_lt_n : B * rmqB n < n := by
      have h1 : B ≤ rmqM n - 1 := by lia
      have h2 : (rmqM n - 1) * rmqB n < n := by
        have hd := Nat.div_add_mod (n + rmqB n - 1) (rmqB n)
        rw [Nat.mul_comm] at hd
        have hmod := Nat.mod_lt (n + rmqB n - 1) hb_pos
        have hsub : (n + rmqB n - 1) / rmqB n * rmqB n =
            ((n + rmqB n - 1) / rmqB n - 1) * rmqB n + rmqB n := by
          have hpos := rmqM_pos hn; rw [← Nat.add_one_mul, Nat.sub_add_cancel hpos]
        lia
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h1) h2
    have hBlkE_raw : B * rmqB n + rmqB n < 2 * n := by
      have := rmqM_mul_b_lt hn
      have hle : (B + 1) * rmqB n ≤ rmqM n * rmqB n := Nat.mul_le_mul_right _ (by lia)
      rw [Nat.add_mul, one_mul] at hle; lia
    set blkS := B * rmqB n
    set blkE := min n (blkS + rmqB n)
    -- Block init (8 instructions)
    let blkInit : Code .standard 20 :=
      ram[ rBlkE ← rBlkS + rB;
           if rN < rBlkE then [ rBlkE ← rN ] else [ rBlkE ← rBlkE ];
           rTop ← #0; rMask ← #0; rJ ← rBlkS; rK ← #0 ]
    obtain ⟨u₀, hu₀, hu₀_mem, hu₀_reg, hu₀_BlkE, hu₀_Top, hu₀_Mask, hu₀_J, hu₀_K⟩ :
        ∃ z, ExecWithin w blkInit s z 8 ∧ z.mem = s.mem ∧
          (∀ r : Fin 20, r ≠ rBlkE → r ≠ rTop → r ≠ rMask → r ≠ rJ → r ≠ rK →
            z.regs r = s.regs r) ∧
          z.regs rBlkE = blkE ∧ z.regs rTop = 0 ∧ z.regs rMask = 0 ∧
          z.regs rJ = blkS ∧ z.regs rK = 0 := by
        refine WP.exists_execWithin (by
        dsimp only [blkInit]
        wram_exec [hrN, hrB, hBlkS]
        · refine ⟨rfl, fun r h1 h2 h3 h4 h5 ↦ by
            wram_simp [h1, h2, h3, h4, h5],
            by wram_simp [blkE, blkS]; omega, by wram_simp, by wram_simp,
            by wram_simp [hBlkS], by wram_simp⟩
        · refine ⟨rfl, fun r h1 h2 h3 h4 h5 ↦ by
            wram_simp [h1, h2, h3, h4, h5],
            by wram_simp [blkE, blkS]; omega, by wram_simp, by wram_simp,
            by wram_simp [hBlkS], by wram_simp⟩)
    -- Inner block loop
    obtain ⟨u₁, hu₁, hu₁_reg, hu₁_masks, hu₁_bot, hu₁_st, hu₁_mod⟩ :=
      rmqBlockLoop_spec isMax (A := A) hn hfit hfitA hA_disj hBlt rfl hBlkS_lt_n
        ((hu₀_reg rA (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrA)
        ((hu₀_reg rN (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrN)
        ((hu₀_reg rWb (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrWb)
        ((hu₀_reg rOne (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr1)
        ((hu₀_reg rZero (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr0)
        ((hu₀_reg rBlkS (by decide) (by decide) (by decide) (by decide) (by decide)).trans hBlkS)
        hu₀_BlkE hu₀_Top hu₀_Mask hu₀_J hu₀_K
        (fun i hi ↦ by
          rw [hu₀_mem, hMod (aBase + i) (by rw [Block.mem_footprint]; exact hA_disj i hi)]
          exact hmemA i hi)
        (fun r hr ↦ by rw [hu₀_mem]; exact hMasks r (by omega))
    have hu₁_eq_s : ∀ r : Fin 20, r ≠ rAddr → r ≠ rVal → r ≠ rTmp → r ≠ rTmp2 →
        r ≠ rBlkE → r ≠ rTop → r ≠ rMask → r ≠ rJ → r ≠ rK → u₁.regs r = s.regs r :=
      fun r h1 h2 h3 h4 h5 h6 h7 h8 h9 ↦
        (hu₁_reg r h1 h2 h3 h4 h6 h7 h8 h9).trans (hu₀_reg r h5 h6 h7 h8 h9)
    -- Block epilogue (12 instructions)
    obtain ⟨s', hs', hs'_reg, hs'_I, hs'_BlkS, hs'_mem⟩ := rmqBlockEpi_spec hn hfit hBlt
      (lt_of_lt_of_le hu₁_bot.1 (by omega))
      ((hu₁_eq_s rN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans hrN)
      ((hu₁_eq_s rWb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans hrWb)
      ((hu₁_eq_s rB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans hrB)
      ((hu₁_eq_s rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans hr1)
      ((hu₁_eq_s rI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans hB_reg.symm)
      ((hu₁_eq_s rBlkS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans hBlkS)
    have hs'_eq_s : ∀ r : Fin 20, r ≠ rAddr → r ≠ rVal → r ≠ rTmp → r ≠ rTmp2 →
        r ≠ rBlkE → r ≠ rTop → r ≠ rMask → r ≠ rJ → r ≠ rK → r ≠ rBlkS → r ≠ rI →
        s'.regs r = s.regs r :=
      fun r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ↦
        (hs'_reg r h1 h4 h3 h2 h10 h11).trans (hu₁_eq_s r h1 h2 h3 h4 h5 h6 h7 h8 h9)
    have hmin_eq : min n ((B + 1) * rmqB n) = blkE := by
      simp only [blkE, blkS, Nat.add_mul, one_mul]
    refine ⟨s', 8 + ((68 * (blkE - blkS) + 2) + 12), hu₀.seq (hu₁.seq hs'), ?_, ?_⟩
    · refine ⟨(hs'_eq_s rA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrA,
        (hs'_eq_s rN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrN,
        (hs'_eq_s rWb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrWb,
        (hs'_eq_s rB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrB,
        (hs'_eq_s rTwoB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrTwoB,
        (hs'_eq_s rM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrM,
        (hs'_eq_s rL (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrL,
        (hs'_eq_s rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr1,
        (hs'_eq_s rZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr0,
        by rw [hs'_I]; omega, by rw [hs'_I, hs'_BlkS], ?_, ?_, ?_⟩
      · intro r hr
        rw [hs'_I, hmin_eq] at hr
        rw [hs'_mem, Function.update_of_ne (by lia)]
        exact hu₁_masks r hr
      · intro B' hB'
        rw [hs'_I] at hB'
        by_cases hBeq : B' = B
        · subst hBeq
          rw [hs'_mem, Function.update_self, hmin_eq]
          exact ⟨Nat.le_add_right _ _, by lia, hu₁_bot.2⟩
        · rw [hs'_mem, Function.update_of_ne (by lia : rmqStAddr wb n + B' ≠ rmqStAddr wb n + B),
            hu₁_st B' (by lia), hu₀_mem]
          exact hSt B' (by lia)
      · intro a ha
        rw [hs'_mem, Function.update_of_ne (fun h ↦ ha (by
          simp only [Block.mem_footprint, Block.Owns, h];  lia)),
          hu₁_mod a ha, hu₀_mem]
        exact hMod a ha
    · dsimp only [Φ_outer]
      rw [hs'_I, hmin_eq, Nat.min_eq_right hBlkS_lt_n.le]
      lia) hOuter0
  have hy_I : y.regs rI = rmqM n := by
    have h1 := hOy.2.2.2.2.2.2.2.2.2.1
    change ¬ y.regs rI < y.regs rM at hstopO
    rw [hOy.2.2.2.2.2.1] at hstopO
    lia
  have hmin_all : min n (rmqM n * rmqB n) = n := Nat.min_eq_left (rmqM_mul_b_ge hn)
  have hchain : ExecWithin w (rmqMasksCode isMax) x y (4 + (Φ_outer s₀ + 2)) :=
    hs₀.seq hy
  have hbound : 4 + (Φ_outer s₀ + 2) ≤ 94 * n + 10 := by
    dsimp only [Φ_outer]
    rw [hs₀_I]
    simp only [Nat.zero_mul, Nat.min_zero, Nat.sub_zero]
    omega
  refine ⟨y, hchain.mono hbound, hOy.1, hOy.2.1, hOy.2.2.1, hOy.2.2.2.1, hOy.2.2.2.2.1,
    hOy.2.2.2.2.2.1, hOy.2.2.2.2.2.2.1, ?_, ?_, hOy.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · intro r hr
    exact hOy.2.2.2.2.2.2.2.2.2.2.2.1 r (by rw [hy_I, hmin_all]; exact hr)
  · intro B hB
    exact hOy.2.2.2.2.2.2.2.2.2.2.2.2.1 B (by rw [hy_I]; exact hB)


end Papers.arxiv_2607_01007
