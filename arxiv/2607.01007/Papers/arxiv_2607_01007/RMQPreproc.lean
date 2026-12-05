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
public import Papers.arxiv_2607_01007.RMQMasks
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.Ring

/-!
# Linear-Time Word-RAM RMQ Sparse Table & Complete Preprocessing (Phase 5)

This module implements Phase 5 (`rmqSparseTableCode`) — filling the `O(m * log m) = O(n)`
inter-block sparse table — and composes Phases 1–5 into `rmqPreprocCode`, proving unconditional
`O(n)`-time, `O(n)`-space Word-RAM RMQ preprocessing (`RMQRep`) for both range minimum and range
maximum queries.

## Main definitions

* `Papers.arxiv_2607_01007.rmqSparseTableCode`: Phase 5 sparse table builder.
* `Papers.arxiv_2607_01007.rmqPreprocCode`: complete `O(n)`-time, `O(n)`-space RMQ preprocessor.

## Main results

* `Papers.arxiv_2607_01007.rmqSparseTableCode_spec`: builds levels `1 .. L - 1` of the sparse
  table in at most `152 * n + 14` instructions.
* `Papers.arxiv_2607_01007.rmqPreprocCode_spec`: builds `RMQRep isMax A n wb y.mem` in at most
  `284 * n + 88` instructions and `8 * n + 7` words of space.
-/

public section

namespace Papers.arxiv_2607_01007

open Cslib.WordRAM RMQReg

/-! #### Phase 5: Inter-block sparse table `st[k * m + j]` for `1 ≤ k < L` -/

/-- Inner loop body of Phase 5: computes `st[k * m + j]` from level `k - 1` and increments `rJ`. -/
@[expose]
def rmqSparseInnerCode (isMax : Bool) : Code .standard 20 :=
  (ram[
    rAddr ← rWb + rN; rAddr ← rAddr + rN; rAddr ← rAddr + rN; rAddr ← rAddr + rN;
    rTmp2 ← #7; rAddr ← rAddr + rTmp2;
    rAddr ← rAddr + rBlkS; rAddr ← rAddr + rJ;
    rVal ← *rAddr;
    rTmp ← rJ + rBlkE
  ]).seq ((Code.branch (.lt rTmp rM)
    ((ram[
      rAddr ← rAddr + rBlkE;
      rMask ← *rAddr;
      rAddr ← rA + rVal; rTmp ← *rAddr;
      rAddr ← rA + rMask; rTmp2 ← *rAddr
    ]).seq (Code.branch (rmqCondBetter isMax rTmp2 rTmp)
      (ram[ rVal ← rMask ])
      (ram[ rVal ← rVal ])))
    (ram[ rVal ← rVal ])).seq
  (ram[
    rAddr ← rWb + rN; rAddr ← rAddr + rN; rAddr ← rAddr + rN; rAddr ← rAddr + rN;
    rTmp2 ← #7; rAddr ← rAddr + rTmp2;
    rAddr ← rAddr + rTop; rAddr ← rAddr + rJ;
    *rAddr ← rVal;
    rJ ← rJ + rOne
  ]))

/-- Phase 5: fill levels `k = 1 .. L - 1` of the sparse table at `rmqStAddr wb n` in
`O(m * L) = O(n)` time. -/
@[expose]
def rmqSparseTableCode (isMax : Bool) : Code .standard 20 :=
  ram[
    rOne ← #1;
    rK ← #1;
    rBlkE ← #1;
    rBlkS ← #0
  ].seq (Code.loop (.lt rK rL)
    ((ram[
      rJ ← #0;
      rTop ← rBlkS + rM
    ]).seq ((Code.loop (.lt rJ rM) (rmqSparseInnerCode isMax)).seq
    (ram[
      rBlkS ← rTop;
      rBlkE ← rBlkE + rBlkE;
      rK ← rK + rOne
    ]))))

/-- Helper for Phase 5 inner loop store epilogue (`10` instructions): stores `rVal` at
`st[k * m + j]` and increments `rJ`. -/
private theorem rmqSparseStore_spec {n w wb k j best : ℕ}
    (hn : 1 ≤ n) (hfit : Fits w (wb + rmqSpace n))
    (hklt : k < rmqL n) (hjlt : j < rmqM n)
    {w₂ : Data 20} (hN : w₂.regs rN = n) (hWb : w₂.regs rWb = wb)
    (hTop : w₂.regs rTop = k * rmqM n) (hJ : w₂.regs rJ = j)
    (hOne : w₂.regs rOne = 1) (hVal : w₂.regs rVal = best) :
    ∃ u', ExecWithin w (ram[
        rAddr ← rWb + rN; rAddr ← rAddr + rN; rAddr ← rAddr + rN; rAddr ← rAddr + rN;
        rTmp2 ← #7; rAddr ← rAddr + rTmp2; rAddr ← rAddr + rTop; rAddr ← rAddr + rJ;
        *rAddr ← rVal; rJ ← rJ + rOne
      ]) w₂ u' 10 ∧
      (∀ r : Fin 20, r ≠ rAddr → r ≠ rTmp2 → r ≠ rJ → u'.regs r = w₂.regs r) ∧
      u'.regs rJ = j + 1 ∧
      u'.mem = Function.update w₂.mem (rmqStAddr wb n + k * rmqM n + j) best := by
  have hfit8 : Fits w (wb + 8 * n + 7) := by simpa only [Nat.add_assoc] using hfit
  have hm_le := rmqM_le hn
  have hmL_lt := rmqM_mul_L_lt hn
  have hrow_lt : k * rmqM n + rmqM n ≤ rmqM n * rmqL n := by
    have : (k + 1) * rmqM n ≤ rmqL n * rmqM n := Nat.mul_le_mul_right _ (by lia)
    rw [Nat.add_mul, one_mul] at this
    simpa only [Nat.mul_comm] using this
  have haddrW : wb + n + n + n + n + 7 + k * rmqM n + j =
      rmqStAddr wb n + k * rmqM n + j := by lia
  refine WP.exists_execWithin (by
    wram_exec [hN, hWb, hTop, hJ, hOne, hVal]
    refine ⟨fun r h1 h2 h3 ↦ ?_, by wram_simp, by wram_simp [haddrW]⟩
    wram_simp [h1, h2, h3])

/-- Inner level loop (`j = 0 .. m - 1`) filling level `k` of the sparse table from level `k - 1`. -/
private theorem rmqSparseLevel_spec (isMax : Bool) {n w aBase wb k : ℕ} {A : ℕ → ℕ}
    (hn : 1 ≤ n) (hfit : Fits w (wb + rmqSpace n)) (hfitA : Fits w (aBase + n))
    (hA_disj : ∀ i < n, ¬ (Block.mk (rmqStAddr wb n) (rmqM n * rmqL n)).Owns (aBase + i))
    (hk1 : 1 ≤ k) (hklt : k < rmqL n)
    {u₀ : Data 20} (hA : u₀.regs rA = aBase) (hN : u₀.regs rN = n) (hWb : u₀.regs rWb = wb)
    (hM : u₀.regs rM = rmqM n) (hOne : u₀.regs rOne = 1)
    (hBlkE : u₀.regs rBlkE = 2 ^ (k - 1)) (hBlkS : u₀.regs rBlkS = (k - 1) * rmqM n)
    (hTop : u₀.regs rTop = k * rmqM n) (hJ : u₀.regs rJ = 0)
    (hmemA : ∀ i < n, u₀.mem (aBase + i) = A i)
    (hst_lt : ∀ k' < k, ∀ j' < rmqM n, u₀.mem (rmqStAddr wb n + k' * rmqM n + j') < n)
    (hst_prev : ∀ k' < k, ∀ j, j + 2 ^ k' ≤ rmqM n →
      let idx := u₀.mem (rmqStAddr wb n + k' * rmqM n + j)
      j * rmqB n ≤ idx ∧ idx < min n ((j + 2 ^ k') * rmqB n) ∧
      ∀ t, j * rmqB n ≤ t → t < min n ((j + 2 ^ k') * rmqB n) → rmqLe isMax (A idx) (A t)) :
    ∃ u₁, ExecWithin w (Code.loop (.lt rJ rM) (rmqSparseInnerCode isMax)) u₀ u₁
        (rmqM n * 36 + 2) ∧
      (∀ r : Fin 20, r ≠ rAddr → r ≠ rTmp → r ≠ rTmp2 → r ≠ rVal → r ≠ rMask → r ≠ rJ →
        u₁.regs r = u₀.regs r) ∧
      (∀ k' < k + 1, ∀ j' < rmqM n, u₁.mem (rmqStAddr wb n + k' * rmqM n + j') < n) ∧
      (∀ k' < k + 1, ∀ j, j + 2 ^ k' ≤ rmqM n →
        let idx := u₁.mem (rmqStAddr wb n + k' * rmqM n + j)
        j * rmqB n ≤ idx ∧ idx < min n ((j + 2 ^ k') * rmqB n) ∧
        ∀ t, j * rmqB n ≤ t → t < min n ((j + 2 ^ k') * rmqB n) → rmqLe isMax (A idx) (A t)) ∧
      Modifies (Block.mk (rmqStAddr wb n) (rmqM n * rmqL n)).footprint u₀.mem u₁.mem := by
  have hfit8 : Fits w (wb + 8 * n + 7) := by simpa only [Nat.add_assoc] using hfit
  have hm_le := rmqM_le hn
  have hmL_lt := rmqM_mul_L_lt hn
  have hhalf_le : 2 ^ (k - 1) ≤ rmqM n := by
    have : k - 1 ≤ Nat.log 2 (rmqM n) := by lia
    exact (Nat.pow_le_pow_right (by lia) this).trans
      (Nat.pow_log_le_self 2 (by have := rmqM_pos hn; lia))
  have hcur_row : (k - 1) * rmqM n + rmqM n = k * rmqM n := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hk1]
  have hrow_lt : k * rmqM n + rmqM n ≤ rmqM n * rmqL n := by
    have : (k + 1) * rmqM n ≤ rmqL n * rmqM n := Nat.mul_le_mul_right _ (by lia)
    rw [Nat.add_mul, one_mul] at this
    simpa only [Nat.mul_comm] using this
  let InnerInv (j : ℕ) (u : Data 20) : Prop :=
    (∀ r : Fin 20, r ≠ rAddr → r ≠ rTmp → r ≠ rTmp2 → r ≠ rVal → r ≠ rMask → r ≠ rJ →
      u.regs r = u₀.regs r) ∧
    j ≤ rmqM n ∧
    (∀ k' < k, ∀ j' < rmqM n, u.mem (rmqStAddr wb n + k' * rmqM n + j') < n) ∧
    (∀ j' < j, u.mem (rmqStAddr wb n + k * rmqM n + j') < n) ∧
    (∀ k' < k, ∀ j', j' + 2 ^ k' ≤ rmqM n →
      let idx := u.mem (rmqStAddr wb n + k' * rmqM n + j')
      j' * rmqB n ≤ idx ∧ idx < min n ((j' + 2 ^ k') * rmqB n) ∧
      ∀ t, j' * rmqB n ≤ t → t < min n ((j' + 2 ^ k') * rmqB n) → rmqLe isMax (A idx) (A t)) ∧
    (∀ j' < j, j' + 2 ^ k ≤ rmqM n →
      let idx := u.mem (rmqStAddr wb n + k * rmqM n + j')
      j' * rmqB n ≤ idx ∧ idx < min n ((j' + 2 ^ k) * rmqB n) ∧
      ∀ t, j' * rmqB n ≤ t → t < min n ((j' + 2 ^ k) * rmqB n) → rmqLe isMax (A idx) (A t)) ∧
    Modifies (Block.mk (rmqStAddr wb n) (rmqM n * rmqL n)).footprint u₀.mem u.mem
  have hI0 : InnerInv (u₀.regs rJ) u₀ := by
    rw [hJ]
    exact ⟨fun _ _ _ _ _ _ _ ↦ rfl, Nat.zero_le _, hst_lt, fun _ h ↦ by
      lia,
      hst_prev, fun _ h _ ↦ by lia, fun _ _ ↦ rfl⟩
  obtain ⟨u₁, hu₁, hIu₁, _⟩ := ExecWithin.loop_count (w := w) (index := rJ) (limit := rM)
    (N := rmqM n) (T := 34) (body := rmqSparseInnerCode isMax) InnerInv
    (fun u hu ↦ (hu.1 rM (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hM) (by
    intro u hu hjlt
    obtain ⟨uReg, _, ustP_lt, ustC_lt, ustP, ustC, uMod⟩ := hu
    have urA : u.regs rA = aBase :=
      (uReg rA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hA
    have urN : u.regs rN = n :=
      (uReg rN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hN
    have urWb : u.regs rWb = wb :=
      (uReg rWb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hWb
    have urM : u.regs rM = rmqM n :=
      (uReg rM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hM
    have ur1 : u.regs rOne = 1 :=
      (uReg rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hOne
    have urH : u.regs rBlkE = 2 ^ (k - 1) :=
      (uReg rBlkE (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hBlkE
    have urP : u.regs rBlkS = (k - 1) * rmqM n :=
      (uReg rBlkS (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hBlkS
    have urT : u.regs rTop = k * rmqM n :=
      (uReg rTop (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hTop
    set j := u.regs rJ with hj_reg
    have hmemA_u : ∀ i < n, u.mem (aBase + i) = A i := fun i hi ↦ by
      rw [uMod (aBase + i) (by rw [Block.mem_footprint]; exact hA_disj i hi)]
      exact hmemA i hi
    have haddr1 : wb + n + n + n + n + 7 + (k - 1) * rmqM n + j =
        rmqStAddr wb n + (k - 1) * rmqM n + j := by lia
    set idx1 := u.mem (rmqStAddr wb n + (k - 1) * rmqM n + j)
    have hidx1_lt : idx1 < n := ustP_lt (k - 1) (by lia) j hjlt
    -- Part 1: load `idx1` and compute `j + half` (10 instrs)
    let p1 : Code .standard 20 :=
      ram[ rAddr ← rWb + rN; rAddr ← rAddr + rN; rAddr ← rAddr + rN; rAddr ← rAddr + rN;
           rTmp2 ← #7; rAddr ← rAddr + rTmp2; rAddr ← rAddr + rBlkS; rAddr ← rAddr + rJ;
           rVal ← *rAddr; rTmp ← rJ + rBlkE ]
    obtain ⟨w₁, hw₁, hw₁_mem, hw₁_reg, hw₁_addr, hw₁_val, hw₁_tmp⟩ :
        ∃ z, ExecWithin w p1 u z 10 ∧ z.mem = u.mem ∧
          (∀ r : Fin 20, r ≠ rAddr → r ≠ rTmp → r ≠ rTmp2 → r ≠ rVal → z.regs r = u.regs r) ∧
          z.regs rAddr = rmqStAddr wb n + (k - 1) * rmqM n + j ∧
          z.regs rVal = idx1 ∧ z.regs rTmp = j + 2 ^ (k - 1) := by
        refine WP.exists_execWithin (by
        dsimp only [p1]
        wram_exec [urN, urWb, urH, urP, ← hj_reg]
        refine ⟨rfl, fun r h1 h2 h3 h4 ↦ ?_, by
          wram_simp [haddr1],
          by wram_simp [haddr1, idx1], by wram_simp⟩
        wram_simp [h1, h2, h3, h4])
    -- Part 2: branch on `j + 2^(k-1) < m` (≤ 11 instrs)
    let p2 : Code .standard 20 :=
      Code.branch (.lt rTmp rM)
        ((ram[
          rAddr ← rAddr + rBlkE; rMask ← *rAddr;
          rAddr ← rA + rVal; rTmp ← *rAddr;
          rAddr ← rA + rMask; rTmp2 ← *rAddr
        ]).seq (Code.branch (rmqCondBetter isMax rTmp2 rTmp)
          (ram[ rVal ← rMask ])
          (ram[ rVal ← rVal ])))
        (ram[ rVal ← rVal ])
    have hp2_spec : ∃ w₂ best, ExecWithin w p2 w₁ w₂ 11 ∧ w₂.mem = u.mem ∧
        (∀ r : Fin 20, r ≠ rAddr → r ≠ rTmp → r ≠ rTmp2 → r ≠ rVal → r ≠ rMask →
          w₂.regs r = u.regs r) ∧
        w₂.regs rVal = best ∧ best < n ∧
        (j + 2 ^ k ≤ rmqM n →
          j * rmqB n ≤ best ∧ best < min n ((j + 2 ^ k) * rmqB n) ∧
          ∀ t, j * rmqB n ≤ t → t < min n ((j + 2 ^ k) * rmqB n) → rmqLe isMax (A best) (A t)) := by
      have hpow_split : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
        have : k = (k - 1) + 1 := by lia
        conv_lhs => rw [this, Nat.pow_succ]; rw [Nat.mul_two]
      by_cases hlt_m : j + 2 ^ (k - 1) < rmqM n
      · have hcond : (Cond.lt rTmp rM).Holds w₁ := by
          change w₁.regs rTmp < w₁.regs rM
          rw [hw₁_tmp, hw₁_reg rM (by decide) (by decide) (by decide) (by decide), urM]
          exact hlt_m
        have h1ok := ustP (k - 1) (by lia) j (by lia)
        have h2ok_opt : j + 2 ^ k ≤ rmqM n →
            let idx2 := u.mem (rmqStAddr wb n + (k - 1) * rmqM n + (j + 2 ^ (k - 1)))
            (j + 2 ^ (k - 1)) * rmqB n ≤ idx2 ∧
            idx2 < min n ((j + 2 ^ k) * rmqB n) ∧
            ∀ t, (j + 2 ^ (k - 1)) * rmqB n ≤ t → t < min n ((j + 2 ^ k) * rmqB n) →
              rmqLe isMax (A idx2) (A t) := by
          intro hfull
          have h := ustP (k - 1) (by lia) (j + 2 ^ (k - 1)) (by lia)
          have hadd : j + 2 ^ (k - 1) + 2 ^ (k - 1) = j + 2 ^ k := by lia
          simpa only [hadd] using h
        set idx2 := u.mem (rmqStAddr wb n + (k - 1) * rmqM n + (j + 2 ^ (k - 1)))
        have hidx2_lt : idx2 < n := ustP_lt (k - 1) (by lia) (j + 2 ^ (k - 1)) hlt_m
        have haddr2 : rmqStAddr wb n + (k - 1) * rmqM n + j + 2 ^ (k - 1) =
            rmqStAddr wb n + (k - 1) * rmqM n + (j + 2 ^ (k - 1)) := by lia
        have hmemA_w1_1 : w₁.mem (aBase + idx1) = A idx1 := by
          rw [hw₁_mem]; exact hmemA_u idx1 hidx1_lt
        have hw₁_A : w₁.regs rA = aBase := by
          rw [hw₁_reg rA (by decide) (by decide) (by decide) (by decide), urA]
        have hw₁_H : w₁.regs rBlkE = 2 ^ (k - 1) := by
          rw [hw₁_reg rBlkE (by decide) (by decide) (by decide) (by decide), urH]
        let load2 : Code .standard 20 :=
          ram[ rAddr ← rAddr + rBlkE; rMask ← *rAddr;
               rAddr ← rA + rVal; rTmp ← *rAddr;
               rAddr ← rA + rMask; rTmp2 ← *rAddr ]
        obtain ⟨m₁, hm₁, hm₁_mem, hm₁_reg, hm₁_val, hm₁_mask, hm₁_t1, hm₁_t2⟩ :
            ∃ z, ExecWithin w load2 w₁ z 6 ∧ z.mem = u.mem ∧
              (∀ r : Fin 20, r ≠ rAddr → r ≠ rTmp → r ≠ rTmp2 → r ≠ rVal → r ≠ rMask →
                z.regs r = u.regs r) ∧
              z.regs rVal = idx1 ∧ z.regs rMask = idx2 ∧
              z.regs rTmp = A idx1 ∧ z.regs rTmp2 = A idx2 := by
            refine WP.exists_execWithin (by
            dsimp only [load2]
            wram_exec [hw₁_addr, hw₁_val, hw₁_A, hw₁_H]
            · refine ⟨hw₁_mem, fun r h1 h2 h3 h4 h5 ↦ ?_, by
                wram_simp [hw₁_val],
                by wram_simp [hw₁_mem, haddr2, idx2], by wram_simp [hmemA_w1_1],
                by wram_simp [hw₁_mem, haddr2, idx2, hmemA_u idx2 hidx2_lt]⟩
              have hr := hw₁_reg r h1 h2 h3 h4
              wram_simp [h1, h2, h3, h4, h5, hr]
            · exact hfitA.of_le (by rw [hw₁_mem, haddr2]; lia))
        by_cases hbet : rmqBetter isMax (A idx2) (A idx1)
        · have hcb : (rmqCondBetter isMax rTmp2 rTmp).Holds m₁ := by
            rw [rmqCondBetter_holds, hm₁_t2, hm₁_t1]; exact hbet
          have hcp : ExecWithin (B := .standard) w (ram[ rVal ← rMask ])
              m₁ (m₁.set rVal idx2) 1 := by
            have hc := ExecWithin.copy (B := .standard) (w := w) (d := rVal) (s := rMask) (x := m₁)
            rwa [hm₁_mask] at hc
          have hbr : ExecWithin w p2 w₁ (m₁.set rVal idx2) (6 + 2 + 1) :=
            ExecWithin.branch_pos hcond (hm₁.seq (ExecWithin.branch_pos hcb hcp))
          refine ⟨m₁.set rVal idx2, idx2, hbr.mono (by omega), hm₁_mem,
            fun r h1 h2 h3 h4 h5 ↦ (Data.set_regs_of_ne h4 _).trans (hm₁_reg r h1 h2 h3 h4 h5),
            by wram_simp, hidx2_lt, fun hfull ↦ ?_⟩
          have h2 := h2ok_opt hfull
          refine ⟨le_trans (Nat.mul_le_mul_right _ (by omega)) h2.1, h2.2.1, fun t ht1 ht2 ↦ ?_⟩
          by_cases ht_split : t < (j + 2 ^ (k - 1)) * rmqB n
          · exact rmqLe_trans (rmqLe_of_better hbet)
              (h1ok.2.2 t ht1 (lt_min (lt_of_lt_of_le ht2 (Nat.min_le_left _ _)) ht_split))
          · exact h2.2.2 t (by omega) ht2
        · have hcb : ¬ (rmqCondBetter isMax rTmp2 rTmp).Holds m₁ := by
            rw [rmqCondBetter_holds, hm₁_t2, hm₁_t1]; exact hbet
          have hcp : ExecWithin (B := .standard) w (ram[ rVal ← rVal ])
              m₁ (m₁.set rVal idx1) 1 := by
            have hc := ExecWithin.copy (B := .standard) (w := w) (d := rVal) (s := rVal) (x := m₁)
            rwa [hm₁_val] at hc
          have hbr : ExecWithin w p2 w₁ (m₁.set rVal idx1) (6 + 3 + 1) :=
            ExecWithin.branch_pos hcond (hm₁.seq (ExecWithin.branch_neg hcb hcp))
          refine ⟨m₁.set rVal idx1, idx1, hbr.mono (by omega), hm₁_mem,
            fun r h1 h2 h3 h4 h5 ↦ (Data.set_regs_of_ne h4 _).trans (hm₁_reg r h1 h2 h3 h4 h5),
            by wram_simp, hidx1_lt, fun hfull ↦ ?_⟩
          have h2 := h2ok_opt hfull
          have hmin_le : min n ((j + 2 ^ (k - 1)) * rmqB n) ≤ min n ((j + 2 ^ k) * rmqB n) :=
            min_le_min_left n (Nat.mul_le_mul_right _ (by omega))
          refine ⟨h1ok.1, lt_of_lt_of_le h1ok.2.1 hmin_le, fun t ht1 ht2 ↦ ?_⟩
          by_cases ht_split : t < (j + 2 ^ (k - 1)) * rmqB n
          · exact h1ok.2.2 t ht1 (lt_min (lt_of_lt_of_le ht2 (Nat.min_le_left _ _)) ht_split)
          · exact rmqLe_trans (rmqLe_of_not_better hbet) (h2.2.2 t (by omega) ht2)
      · have hcond : ¬ (Cond.lt rTmp rM).Holds w₁ := by
          change ¬ w₁.regs rTmp < w₁.regs rM
          rw [hw₁_tmp, hw₁_reg rM (by decide) (by decide) (by decide) (by decide), urM]
          exact hlt_m
        have hbr : ExecWithin w p2 w₁ (w₁.set rVal idx1) 3 := by
          have hc := ExecWithin.copy (B := .standard) (w := w) (d := rVal) (s := rVal) (x := w₁)
          rw [hw₁_val] at hc
          exact ExecWithin.branch_neg hcond hc
        refine ⟨w₁.set rVal idx1, idx1, hbr.mono (by omega), hw₁_mem,
          fun r h1 h2 h3 h4 _ ↦ (Data.set_regs_of_ne h4 _).trans (hw₁_reg r h1 h2 h3 h4),
          by wram_simp, hidx1_lt, fun hfull ↦ by omega⟩
    -- Part 3: write `st[k * m + j] ← best`, `j ← j + 1` (10 instrs)
    obtain ⟨w₂, best, hw₂, hw₂_mem, hw₂_reg, hw₂_val, hbest_lt, hbest⟩ := hp2_spec
    obtain ⟨u', hu', hu'_reg, hu'_J, hu'_mem₀⟩ := rmqSparseStore_spec hn hfit hklt hjlt
      (by rw [hw₂_reg rN (by decide) (by decide) (by decide) (by decide) (by decide), urN])
      (by rw [hw₂_reg rWb (by decide) (by decide) (by decide) (by decide) (by decide), urWb])
      (by rw [hw₂_reg rTop (by decide) (by decide) (by decide) (by decide) (by decide), urT])
      (by rw [hw₂_reg rJ (by decide) (by decide) (by decide) (by decide) (by decide)])
      (by rw [hw₂_reg rOne (by decide) (by decide) (by decide) (by decide) (by decide), ur1])
      hw₂_val
    have hu'_mem : u'.mem = Function.update u.mem (rmqStAddr wb n + k * rmqM n + j) best := by
      simpa only [hw₂_mem] using hu'_mem₀
    have hu'_eq_u₀ : ∀ r : Fin 20, r ≠ rAddr → r ≠ rTmp → r ≠ rTmp2 → r ≠ rVal →
        r ≠ rMask → r ≠ rJ → u'.regs r = u₀.regs r := fun r h1 h2 h3 h4 h5 h6 ↦
      ((hu'_reg r h1 h3 h6).trans (hw₂_reg r h1 h2 h3 h4 h5)).trans (uReg r h1 h2 h3 h4 h5 h6)
    refine ⟨u', (hw₁.seq (hw₂.seq hu')).mono (by omega),
      ⟨hu'_eq_u₀, by omega, ?_, ?_, ?_, ?_, ?_⟩, hu'_J⟩
    · intro k' hk' j' hj'
      have hne : rmqStAddr wb n + k' * rmqM n + j' ≠ rmqStAddr wb n + k * rmqM n + j := by
        have h1 : (k' + 1) * rmqM n ≤ k * rmqM n := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega
      rw [hu'_mem, Function.update_of_ne hne]
      exact ustP_lt k' hk' j' hj'
    · intro j' hj'
      by_cases hj'eq : j' = j
      · subst hj'eq; rw [hu'_mem, Function.update_self]; exact hbest_lt
      · rw [hu'_mem, Function.update_of_ne (by
          omega :
          rmqStAddr wb n + k * rmqM n + j' ≠ rmqStAddr wb n + k * rmqM n + j)]
        exact ustC_lt j' (by omega)
    · intro k' hk' j' hj'
      have hne : rmqStAddr wb n + k' * rmqM n + j' ≠ rmqStAddr wb n + k * rmqM n + j := by
        have h1 : (k' + 1) * rmqM n ≤ k * rmqM n := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1
        have : j' < rmqM n := by have := Nat.two_pow_pos k'; omega
        omega
      rw [hu'_mem, Function.update_of_ne hne]
      exact ustP k' hk' j' hj'
    · intro j' hj' hfull
      by_cases hj'eq : j' = j
      · subst hj'eq; rw [hu'_mem, Function.update_self]; exact hbest hfull
      · rw [hu'_mem, Function.update_of_ne (by
          omega :
          rmqStAddr wb n + k * rmqM n + j' ≠ rmqStAddr wb n + k * rmqM n + j)]
        exact ustC j' (by omega) hfull
    · intro a ha
      rw [hu'_mem, Function.update_of_ne (fun h ↦ ha (by
        simp only [Block.mem_footprint, Block.Owns, h]; omega))]
      exact uMod a ha) (by rw [hJ]; exact Nat.zero_le _) hI0
  rw [hJ, Nat.sub_zero] at hu₁
  obtain ⟨u₁Reg, _, u₁P_lt, u₁C_lt, u₁P, u₁C, u₁Mod⟩ := hIu₁
  refine ⟨u₁, hu₁.mono (by omega), u₁Reg, ?_, ?_, u₁Mod⟩
  · intro k' hk' j' hj'
    by_cases hkeq : k' = k
    · rw [hkeq]; exact u₁C_lt j' hj'
    · exact u₁P_lt k' (by omega) j' hj'
  · intro k' hk' j' hj'
    by_cases hkeq : k' = k
    · rw [hkeq] at hj' ⊢; exact u₁C j' (by have := Nat.two_pow_pos k; omega) hj'
    · exact u₁P k' (by omega) j' hj'

theorem rmqSparseTableCode_spec (isMax : Bool) {n w aBase wb : ℕ} {A : ℕ → ℕ}
    (hn : 1 ≤ n) (hfit : Fits w (wb + rmqSpace n)) (hfitA : Fits w (aBase + n))
    (hA_disj : ∀ i < n, ¬ (Block.mk (rmqStAddr wb n) (rmqM n * rmqL n)).Owns (aBase + i))
    {x : Data 20} (hA : x.regs rA = aBase) (hN : x.regs rN = n) (hWb : x.regs rWb = wb)
    (hB : x.regs rB = rmqB n) (hTwoB : x.regs rTwoB = rmqTwoB n)
    (hM : x.regs rM = rmqM n) (hL : x.regs rL = rmqL n)
    (hmemA : ∀ i < n, x.mem (aBase + i) = A i)
    (hLvl0 : ∀ j < rmqM n,
      let idx := x.mem (rmqStAddr wb n + j)
      j * rmqB n ≤ idx ∧ idx < min n ((j + 1) * rmqB n) ∧
      ∀ t, j * rmqB n ≤ t → t < min n ((j + 1) * rmqB n) → rmqLe isMax (A idx) (A t)) :
    ∃ y, ExecWithin w (rmqSparseTableCode isMax) x y (152 * n + 14) ∧
      (∀ k < rmqL n, ∀ j, j + 2 ^ k ≤ rmqM n →
        let idx := y.mem (rmqStAddr wb n + k * rmqM n + j)
        j * rmqB n ≤ idx ∧ idx < min n ((j + 2 ^ k) * rmqB n) ∧
        ∀ t, j * rmqB n ≤ t → t < min n ((j + 2 ^ k) * rmqB n) → rmqLe isMax (A idx) (A t)) ∧
      Modifies (Block.mk (rmqStAddr wb n) (rmqM n * rmqL n)).footprint x.mem y.mem := by
  have hfit8 : Fits w (wb + 8 * n + 7) := by simpa only [Nat.add_assoc] using hfit
  have hm_le := rmqM_le hn
  have hmL_lt := rmqM_mul_L_lt hn
  have hL_pos := rmqL_pos n
  let initCode : Code .standard 20 := ram[ rOne ← #1; rK ← #1; rBlkE ← #1; rBlkS ← #0 ]
  obtain ⟨s₀, hs₀, hs₀_mem, hs₀_reg, hs₀_1, hs₀_K, hs₀_E, hs₀_S⟩ :
      ∃ z, ExecWithin w initCode x z 4 ∧ z.mem = x.mem ∧
        (∀ r : Fin 20, r ≠ rOne → r ≠ rK → r ≠ rBlkE → r ≠ rBlkS → z.regs r = x.regs r) ∧
        z.regs rOne = 1 ∧ z.regs rK = 1 ∧ z.regs rBlkE = 1 ∧ z.regs rBlkS = 0 := by
      refine WP.exists_execWithin (by
      dsimp only [initCode]
      wram_exec
      exact ⟨rfl, fun r h1 h2 h3 h4 ↦ by
        wram_simp [h1, h2, h3, h4],
        by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩)
  let OuterInv (k : ℕ) (s : Data 20) : Prop :=
    s.regs rA = aBase ∧ s.regs rN = n ∧ s.regs rWb = wb ∧ s.regs rB = rmqB n ∧
    s.regs rTwoB = rmqTwoB n ∧ s.regs rM = rmqM n ∧ s.regs rL = rmqL n ∧
    s.regs rOne = 1 ∧ 1 ≤ k ∧ k ≤ rmqL n ∧
    s.regs rBlkE = 2 ^ (k - 1) ∧ s.regs rBlkS = (k - 1) * rmqM n ∧
    (∀ k' < k, ∀ j' < rmqM n, s.mem (rmqStAddr wb n + k' * rmqM n + j') < n) ∧
    (∀ k' < k, ∀ j, j + 2 ^ k' ≤ rmqM n →
      let idx := s.mem (rmqStAddr wb n + k' * rmqM n + j)
      j * rmqB n ≤ idx ∧ idx < min n ((j + 2 ^ k') * rmqB n) ∧
      ∀ t, j * rmqB n ≤ t → t < min n ((j + 2 ^ k') * rmqB n) → rmqLe isMax (A idx) (A t)) ∧
    Modifies (Block.mk (rmqStAddr wb n) (rmqM n * rmqL n)).footprint x.mem s.mem
  let outerBody : Code .standard 20 :=
    (ram[ rJ ← #0; rTop ← rBlkS + rM ]).seq
      ((Code.loop (.lt rJ rM) (rmqSparseInnerCode isMax)).seq
      (ram[ rBlkS ← rTop; rBlkE ← rBlkE + rBlkE; rK ← rK + rOne ]))
  have hO0 : OuterInv (s₀.regs rK) s₀ := by
    rw [hs₀_K]
    refine ⟨(hs₀_reg rA (by decide) (by decide) (by decide) (by decide)).trans hA,
      (hs₀_reg rN (by decide) (by decide) (by decide) (by decide)).trans hN,
      (hs₀_reg rWb (by decide) (by decide) (by decide) (by decide)).trans hWb,
      (hs₀_reg rB (by decide) (by decide) (by decide) (by decide)).trans hB,
      (hs₀_reg rTwoB (by decide) (by decide) (by decide) (by decide)).trans hTwoB,
      (hs₀_reg rM (by decide) (by decide) (by decide) (by decide)).trans hM,
      (hs₀_reg rL (by decide) (by decide) (by decide) (by decide)).trans hL,
      hs₀_1, le_rfl, hL_pos, hs₀_E, by rw [hs₀_S]; simp, ?_, ?_,
      by rw [hs₀_mem]; exact fun _ _ ↦ rfl⟩
    · intro k' hk' j' hj'
      have hk0 : k' = 0 := by omega
      subst hk0
      have h := (hLvl0 j' hj').2.1
      rw [hs₀_mem, Nat.zero_mul, Nat.add_zero]
      exact lt_of_lt_of_le h (Nat.min_le_left _ _)
    · intro k' hk' j hj
      have hk0 : k' = 0 := by omega
      subst hk0
      simpa only [Nat.zero_mul, Nat.add_zero, pow_zero, hs₀_mem] using hLvl0 j (by lia)
  let T_outer := rmqM n * 36 + 7
  obtain ⟨y, hy, hOy, _⟩ := ExecWithin.loop_count (w := w) (index := rK) (limit := rL)
    (N := rmqL n) (T := T_outer) (body := outerBody) OuterInv (fun s hs ↦ hs.2.2.2.2.2.2.1) (by
    intro s hs hklt
    obtain ⟨hrA, hrN, hrWb, hrB, hrTwoB, hrM, hrL, hr1, hk1, hkle, hhalf, hprev,
      hst_lt, hst_prev, hmod⟩ := hs
    set k := s.regs rK with hk_reg
    have hcur_row : (k - 1) * rmqM n + rmqM n = k * rmqM n := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hk1]
    have hrow_lt : k * rmqM n + rmqM n ≤ rmqM n * rmqL n := by
      have : (k + 1) * rmqM n ≤ rmqL n * rmqM n := Nat.mul_le_mul_right _ (by lia)
      rw [Nat.add_mul, one_mul] at this
      simpa only [Nat.mul_comm] using this
    -- Level init: `rJ ← 0; rTop ← rBlkS + rM` (2 instrs)
    obtain ⟨u₀, hu₀, hu₀_mem, hu₀_reg, hu₀_Top, hu₀_J⟩ :
        ∃ z, ExecWithin w (ram[ rJ ← #0; rTop ← rBlkS + rM ]) s z 2 ∧ z.mem = s.mem ∧
          (∀ r : Fin 20, r ≠ rJ → r ≠ rTop → z.regs r = s.regs r) ∧
          z.regs rTop = k * rmqM n ∧ z.regs rJ = 0 := by
        refine WP.exists_execWithin (by
        wram_exec [hrM, hprev]
        exact ⟨rfl, fun r h1 h2 ↦ by wram_simp [h1, h2], by wram_simp [hcur_row], by wram_simp⟩)
    -- Inner loop over `j = 0 .. m - 1`
    obtain ⟨u₁, hu₁, hu₁_reg, hu₁_lt, hu₁_st, hu₁_mod⟩ :=
      rmqSparseLevel_spec isMax (A := A) hn hfit hfitA hA_disj hk1 hklt
        ((hu₀_reg rA (by decide) (by decide)).trans hrA)
        ((hu₀_reg rN (by decide) (by decide)).trans hrN)
        ((hu₀_reg rWb (by decide) (by decide)).trans hrWb)
        ((hu₀_reg rM (by decide) (by decide)).trans hrM)
        ((hu₀_reg rOne (by decide) (by decide)).trans hr1)
        ((hu₀_reg rBlkE (by decide) (by decide)).trans hhalf)
        ((hu₀_reg rBlkS (by decide) (by decide)).trans hprev)
        hu₀_Top hu₀_J
        (fun i hi ↦ by
          rw [hu₀_mem, hmod (aBase + i) (by rw [Block.mem_footprint]; exact hA_disj i hi)]
          exact hmemA i hi)
        (by simpa only [hu₀_mem] using hst_lt)
        (by simpa only [hu₀_mem] using hst_prev)
    have hu₁_eq_s : ∀ r : Fin 20, r ≠ rAddr → r ≠ rTmp → r ≠ rTmp2 → r ≠ rVal →
        r ≠ rMask → r ≠ rJ → r ≠ rTop → u₁.regs r = s.regs r :=
      fun r h1 h2 h3 h4 h5 h6 h7 ↦
        (hu₁_reg r h1 h2 h3 h4 h5 h6).trans (hu₀_reg r h6 h7)
    have hu₁_Top : u₁.regs rTop = k * rmqM n :=
      (hu₁_reg rTop (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hu₀_Top
    have hu₁_E : u₁.regs rBlkE = 2 ^ (k - 1) :=
      (hu₁_eq_s rBlkE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hhalf
    have hu₁_K : u₁.regs rK = k :=
      (hu₁_eq_s rK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hk_reg.symm
    have hu₁_1 : u₁.regs rOne = 1 :=
      (hu₁_eq_s rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hr1
    -- Outer step epilogue: `rBlkS ← rTop; rBlkE ← rBlkE + rBlkE; rK ← rK + rOne` (3 instrs)
    let epi : Code .standard 20 := ram[ rBlkS ← rTop; rBlkE ← rBlkE + rBlkE; rK ← rK + rOne ]
    have hpow_next : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
      have : k = (k - 1) + 1 := by omega
      conv_rhs => rw [this, Nat.pow_succ, Nat.mul_two]
    have hpow_le : 2 ^ (k - 1) ≤ rmqM n := by
      have : k - 1 ≤ Nat.log 2 (rmqM n) := by lia
      exact (Nat.pow_le_pow_right (by lia) this).trans
        (Nat.pow_log_le_self 2 (by have := rmqM_pos hn; lia))
    obtain ⟨s', hs', hs'_mem, hs'_reg, hs'_S, hs'_E, hs'_K⟩ :
        ∃ z, ExecWithin w epi u₁ z 3 ∧ z.mem = u₁.mem ∧
          (∀ r : Fin 20, r ≠ rBlkS → r ≠ rBlkE → r ≠ rK → z.regs r = u₁.regs r) ∧
          z.regs rBlkS = k * rmqM n ∧ z.regs rBlkE = 2 ^ k ∧ z.regs rK = k + 1 := by
        refine WP.exists_execWithin (by
        dsimp only [epi]
        wram_exec [hu₁_Top, hu₁_E, hu₁_K, hu₁_1]
        exact ⟨rfl, fun r h1 h2 h3 ↦ by
          wram_simp [h1, h2, h3],
          by wram_simp, by wram_simp [hpow_next], by wram_simp⟩)
    have hs'_eq_s : ∀ r : Fin 20, r ≠ rAddr → r ≠ rTmp → r ≠ rTmp2 → r ≠ rVal →
        r ≠ rMask → r ≠ rJ → r ≠ rTop → r ≠ rBlkS → r ≠ rBlkE → r ≠ rK → s'.regs r = s.regs r :=
      fun r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ↦
        (hs'_reg r h8 h9 h10).trans (hu₁_eq_s r h1 h2 h3 h4 h5 h6 h7)
    refine ⟨s', (hu₀.seq (hu₁.seq hs')).mono (by dsimp only [T_outer]; omega),
      ⟨(hs'_eq_s rA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans hrA,
       (hs'_eq_s rN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans hrN,
       (hs'_eq_s rWb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans hrWb,
       (hs'_eq_s rB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans hrB,
       (hs'_eq_s rTwoB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans hrTwoB,
       (hs'_eq_s rM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans hrM,
       (hs'_eq_s rL (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans hrL,
       (hs'_eq_s rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans hr1,
       by omega, by omega, by simpa only [Nat.add_sub_cancel] using hs'_E,
       by simpa only [Nat.add_sub_cancel] using hs'_S,
       by simpa only [hs'_mem] using hu₁_lt, by simpa only [hs'_mem] using hu₁_st,
       fun a ha ↦ by rw [hs'_mem, hu₁_mod a ha, hu₀_mem, hmod a ha]⟩, hs'_K⟩)
    (by rw [hs₀_K]; exact hL_pos) hO0
  have hchain : ExecWithin w (rmqSparseTableCode isMax) x y
      (4 + ((rmqL n - s₀.regs rK) * (T_outer + 2) + 2)) := hs₀.seq hy
  have hbound : 4 + ((rmqL n - s₀.regs rK) * (T_outer + 2) + 2) ≤ 152 * n + 14 := by
    rw [hs₀_K]
    dsimp only [T_outer]
    have h1 : (rmqL n - 1) * (rmqM n * 36 + 7 + 2) ≤
        rmqM n * rmqL n * 36 + (rmqL n - 1) * 9 := by
      have hmul : (rmqL n - 1) * (rmqM n * 36) ≤ rmqM n * rmqL n * 36 := by
        calc (rmqL n - 1) * (rmqM n * 36)
            ≤ rmqL n * (rmqM n * 36) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          _ = rmqM n * rmqL n * 36 := by ring
      have hdist : (rmqL n - 1) * (rmqM n * 36 + 7 + 2) =
          (rmqL n - 1) * (rmqM n * 36) + (rmqL n - 1) * 9 := by ring
      lia
    have h2pow : ∀ t : ℕ, 2 * t ≤ 2 ^ t := by
      intro t
      induction t with
      | zero => lia
      | succ k ih =>
        cases k with
        | zero => simp
        | succ m =>
          have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
          rw [Nat.pow_succ, Nat.mul_two]
          lia
    have hL_half : 2 * (rmqL n - 1) ≤ n := by
      have h1 : 2 * (rmqL n - 1) ≤ 2 ^ (rmqL n - 1) := h2pow _
      have h2 : 2 ^ (rmqL n - 1) ≤ rmqM n := by
        have : rmqL n - 1 = Nat.log 2 (rmqM n) := by lia
        rw [this]
        exact Nat.pow_log_le_self 2 (by have := rmqM_pos hn; lia)
      lia
    lia
  exact ⟨y, hchain.mono hbound, hOy.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hOy.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-! #### Complete `O(n)`-time, `O(n)`-space RMQ preprocessing -/

/-- Complete `O(n)`-time, `O(n)`-space Word-RAM RMQ preprocessing program (`isMax = false` for
range minimum, `isMax = true` for range maximum). -/
@[expose]
def rmqPreprocCode (isMax : Bool) : Code .standard 20 :=
  rmqParamsCode.seq
    (rmqLsbTableCode.seq
      (rmqLogTableCode.seq
        ((rmqMasksCode isMax).seq (rmqSparseTableCode isMax))))

/-- **Linear-time RMQ preprocessing**: builds `RMQRep isMax A n wb y.mem` in at most
`284 * n + 88` Word-RAM instructions and `8 * n + 7` words of memory, modifying only
`[wb, wb + rmqSpace n)`. -/
theorem rmqPreprocCode_spec (isMax : Bool) {n w aBase wb : ℕ} {A : ℕ → ℕ}
    (hn : 1 ≤ n) (hfit : Fits w (wb + rmqSpace n)) (hfitA : Fits w (aBase + n))
    (hA_disj : ∀ i < n, ¬ (Block.mk wb (rmqSpace n)).Owns (aBase + i))
    {x : Data 20} (hA : x.regs rA = aBase) (hN : x.regs rN = n) (hWb : x.regs rWb = wb)
    (hmemA : ∀ i < n, x.mem (aBase + i) = A i) :
    ∃ y, ExecWithin w (rmqPreprocCode isMax) x y (284 * n + 88) ∧
      RMQRep isMax A n wb y.mem ∧
      Modifies (Block.mk wb (rmqSpace n)).footprint x.mem y.mem := by
  have htwoB_le := rmqTwoB_le hn
  have hm_le := rmqM_le hn
  have hmL_lt := rmqM_mul_L_lt hn
  -- Phase 1: params & header
  obtain ⟨s₁, hs₁, s₁A, s₁N, s₁Wb, s₁B, s₁TwoB, s₁M, s₁L, hm0, hm1, hm2, hm3, hmod₁⟩ :=
    rmqParamsCode_spec hn hfit hA hN hWb
  -- Phase 2: lsbTable
  obtain ⟨s₂, hs₂, s₂A, s₂N, s₂Wb, s₂B, s₂TwoB, s₂M, s₂L, hlsb, hmod₂⟩ :=
    rmqLsbTableCode_spec hn hfit s₁A s₁N s₁Wb s₁B s₁TwoB s₁M s₁L
  -- Phase 3: logTable
  obtain ⟨s₃, hs₃, s₃A, s₃N, s₃Wb, s₃B, s₃TwoB, s₃M, s₃L, hlog, hmod₃⟩ :=
    rmqLogTableCode_spec hn hfit s₂A s₂N s₂Wb s₂B s₂TwoB s₂M s₂L
  -- Check `A` is untouched through phases 1–3
  have hA_sub₁ : ∀ i < n, ¬ (Block.mk wb 4).Owns (aBase + i) := fun i hi ho ↦
    hA_disj i hi (by simp only [Block.Owns] at ho ⊢; lia)
  have hA_sub₂ : ∀ i < n, ¬ (Block.mk (rmqLsbAddr wb) (rmqTwoB n)).Owns (aBase + i) :=
    fun i hi ho ↦ hA_disj i hi (by simp only [Block.Owns] at ho ⊢; lia)
  have hA_sub₃ : ∀ i < n, ¬ (Block.mk (rmqLogAddr wb n) (rmqM n + 1)).Owns (aBase + i) :=
    fun i hi ho ↦ hA_disj i hi (by simp only [Block.Owns] at ho ⊢; lia)
  have hA_sub₄ : ∀ i < n, ¬ (Block.mk (rmqMaskAddr wb n) (2 * n + rmqM n)).Owns (aBase + i) :=
    fun i hi ho ↦ hA_disj i hi (by simp only [Block.Owns] at ho ⊢; lia)
  have hA_sub₅ : ∀ i < n, ¬ (Block.mk (rmqStAddr wb n) (rmqM n * rmqL n)).Owns (aBase + i) :=
    fun i hi ho ↦ hA_disj i hi (by simp only [Block.Owns] at ho ⊢; lia)
  have hmemA₃ : ∀ i < n, s₃.mem (aBase + i) = A i := fun i hi ↦ by
    rw [hmod₃ _ (by rw [Block.mem_footprint]; exact hA_sub₃ i hi),
      hmod₂ _ (by rw [Block.mem_footprint]; exact hA_sub₂ i hi),
      hmod₁ _ (by rw [Block.mem_footprint]; exact hA_sub₁ i hi)]
    exact hmemA i hi
  -- Phase 4: masks & level-0 st
  obtain ⟨s₄, hs₄, s₄A, s₄N, s₄Wb, s₄B, s₄TwoB, s₄M, s₄L, hmasks, hlvl0, hmod₄⟩ :=
    rmqMasksCode_spec isMax hn hfit hfitA hA_sub₄ s₃A s₃N s₃Wb s₃B s₃TwoB s₃M s₃L hmemA₃
  have hmemA₄ : ∀ i < n, s₄.mem (aBase + i) = A i := fun i hi ↦ by
    rw [hmod₄ _ (by rw [Block.mem_footprint]; exact hA_sub₄ i hi)]
    exact hmemA₃ i hi
  -- Phase 5: sparse table levels `1 .. L - 1`
  obtain ⟨y, hs₅, hst, hmod₅⟩ :=
    rmqSparseTableCode_spec isMax hn hfit hfitA hA_sub₅
      s₄A s₄N s₄Wb s₄B s₄TwoB s₄M s₄L hmemA₄ hlvl0
  have htotal : ExecWithin w (rmqPreprocCode isMax) x y
      ((14 * n + 24) + ((14 * n + 24) + ((10 * n + 16) + ((94 * n + 10) + (152 * n + 14))))) :=
    hs₁.seq (hs₂.seq (hs₃.seq (hs₄.seq hs₅)))
  have h_out₅ : ∀ a < rmqStAddr wb n, y.mem a = s₄.mem a := fun a ha ↦
    hmod₅ a (by simp only [Block.mem_footprint, Block.Owns]; lia)
  have h_out₄ : ∀ a < rmqMaskAddr wb n, s₄.mem a = s₃.mem a := fun a ha ↦
    hmod₄ a (by simp only [Block.mem_footprint, Block.Owns]; lia)
  have h_out₃ : ∀ a < rmqLogAddr wb n, s₃.mem a = s₂.mem a := fun a ha ↦
    hmod₃ a (by simp only [Block.mem_footprint, Block.Owns]; lia)
  have h_out₂ : ∀ a < rmqLsbAddr wb, s₂.mem a = s₁.mem a := fun a ha ↦
    hmod₂ a (by simp only [Block.mem_footprint, Block.Owns]; lia)
  refine ⟨y, htotal.mono (by lia), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hst⟩, ?_⟩
  · rw [h_out₅ _ (by lia), h_out₄ _ (by lia),
      h_out₃ _ (by lia), h_out₂ _ (by lia)]; exact hm0
  · rw [h_out₅ _ (by lia), h_out₄ _ (by lia),
      h_out₃ _ (by lia), h_out₂ _ (by lia)]; exact hm1
  · rw [h_out₅ _ (by lia), h_out₄ _ (by lia),
      h_out₃ _ (by lia), h_out₂ _ (by lia)]; exact hm2
  · rw [h_out₅ _ (by lia), h_out₄ _ (by lia),
      h_out₃ _ (by lia), h_out₂ _ (by lia)]; exact hm3
  · intro v hv1 hv2
    rw [h_out₅ _ (by lia),
      h_out₄ _ (by lia),
      h_out₃ _ (by lia)]
    exact hlsb v hv1 hv2
  · intro k hk1 hk2
    rw [h_out₅ _ (by lia),
      h_out₄ _ (by lia)]
    exact hlog k hk1 hk2
  · intro r hr
    have hmeq : y.mem (rmqMaskAddr wb n + r) = s₄.mem (rmqMaskAddr wb n + r) :=
      h_out₅ _ (by lia)
    simpa only [hmeq] using hmasks r hr
  · intro a ha
    simp only [Block.mem_footprint, Block.Owns] at ha
    rw [hmod₅ a (by simp only [Block.mem_footprint, Block.Owns]; lia),
      hmod₄ a (by simp only [Block.mem_footprint, Block.Owns]; lia),
      hmod₃ a (by simp only [Block.mem_footprint, Block.Owns]; lia),
      hmod₂ a (by simp only [Block.mem_footprint, Block.Owns]; lia),
      hmod₁ a (by simp only [Block.mem_footprint, Block.Owns]; lia)]

end Papers.arxiv_2607_01007
