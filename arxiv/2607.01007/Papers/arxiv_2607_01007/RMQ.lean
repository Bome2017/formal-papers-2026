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

public import Papers.arxiv_2607_01007.RMQPreproc
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.IntervalCases

/-!
# Constant-Time Word-RAM Range Minimum and Maximum Queries

This module implements unconditional `O(1)` worst-case Word-RAM Range Minimum (`isMax = false`)
and Range Maximum (`isMax = true`) queries against the `RMQRep` structure built in `O(n)` time and
`8 * n + 7` words of space by `RMQPreproc.lean`.

## Main definitions

* `Papers.arxiv_2607_01007.RMQQueryReg`: 20-register bank keeping inputs `(qA, qN, qWb, qL, qR)`
  read-only and returning the optimal index in `qOut`.
* `Papers.arxiv_2607_01007.rmqQueryCode`: straight-line `O(1)` Word-RAM RMQ query program.

## Main results

* `Papers.arxiv_2607_01007.rmqQueryCode_spec`: answers any RMQ query `[l, r] ⊆ [0, n)` in at
  most `90` Word-RAM instructions without modifying memory or input registers.
* `Papers.arxiv_2607_01007.rmq_end_to_end_witness`: concrete non-vacuity witness preprocessing
  and querying both RMQ-min and RMQ-max on a non-trivial array.
-/

public section

namespace Papers.arxiv_2607_01007

open Cslib.WordRAM

/-! ### Register bank (`Fin 20`) for `O(1)` RMQ queries -/

namespace RMQQueryReg

/-- Base address of array `A` (read-only). -/
abbrev qA : Fin 20 := ⟨0, by decide⟩
/-- Length `n ≥ 1` (read-only). -/
abbrev qN : Fin 20 := ⟨1, by decide⟩
/-- Base address `wb` of RMQ workspace (read-only). -/
abbrev qWb : Fin 20 := ⟨2, by decide⟩
/-- Left query endpoint `l` (read-only). -/
abbrev qL : Fin 20 := ⟨3, by decide⟩
/-- Right query endpoint `r` (read-only). -/
abbrev qR : Fin 20 := ⟨4, by decide⟩
/-- Output optimal index in `[l, r]`. -/
abbrev qOut : Fin 20 := ⟨5, by decide⟩
/-- Block size `b`. -/
abbrev qB : Fin 20 := ⟨6, by decide⟩
/-- Block count `m`. -/
abbrev qM : Fin 20 := ⟨7, by decide⟩
/-- Left block index `bL = l / b`. -/
abbrev qBL : Fin 20 := ⟨8, by decide⟩
/-- Right block index `bR = r / b`. -/
abbrev qBR : Fin 20 := ⟨9, by decide⟩
/-- Left in-block offset `offL = l % b`. -/
abbrev qOffL : Fin 20 := ⟨10, by decide⟩
/-- Candidate index scratch. -/
abbrev qCand : Fin 20 := ⟨11, by decide⟩
/-- Memory address scratch. -/
abbrev qAddr : Fin 20 := ⟨12, by decide⟩
/-- General scratch 1. -/
abbrev qTmp : Fin 20 := ⟨13, by decide⟩
/-- General scratch 2. -/
abbrev qTmp2 : Fin 20 := ⟨14, by decide⟩
/-- Constant `1`. -/
abbrev qOne : Fin 20 := ⟨15, by decide⟩
/-- Block span / endpoint scratch. -/
abbrev qSpan : Fin 20 := ⟨16, by decide⟩
/-- Power `2^k`. -/
abbrev qPow : Fin 20 := ⟨17, by decide⟩
/-- Left block start `bL * b` / `bL + 1` / c4 address. -/
abbrev qBase : Fin 20 := ⟨18, by decide⟩
/-- Right block start `bR * b`. -/
abbrev qBaseR : Fin 20 := ⟨19, by decide⟩

end RMQQueryReg

open RMQQueryReg

/-! ### Modular `O(1)` query subroutines -/

/-- In-block query using precomputed monotone-stack mask at `rEnd` and lowest-set-bit table:
writes the optimal index in `[rBlkStart + rOff, rEnd]` to `rDst` in 13 instructions. -/
@[expose]
def rmqInBlockCode (rEnd rBlkStart rOff rDst : Fin 20) : Code .standard 20 :=
  ram[
    qAddr ← qWb + qN;
    qAddr ← qAddr + qN;
    qTmp ← #7;
    qAddr ← qAddr + qTmp;
    qAddr ← qAddr + rEnd;
    qTmp ← *qAddr;
    qTmp ← qTmp >>> rOff;
    qTmp2 ← #4;
    qAddr ← qWb + qTmp2;
    qAddr ← qAddr + qTmp;
    qTmp ← *qAddr;
    qTmp ← rOff + qTmp;
    rDst ← rBlkStart + qTmp
  ]

/-- Compare `A[qCand]` against `A[qOut]` and update `qOut ← qCand` when `A[qCand]` is strictly
better (`≤ 7` instructions, memory unchanged). -/
@[expose]
def rmqUpdateBestCode (isMax : Bool) : Code .standard 20 :=
  (ram[
    qAddr ← qA + qOut;
    qTmp ← *qAddr;
    qAddr ← qA + qCand;
    qTmp2 ← *qAddr
  ]).seq (Code.branch (rmqCondBetter isMax qTmp2 qTmp)
    (ram[ qOut ← qCand ])
    (ram[ qOut ← qOut ]))

/-- Inter-block sparse-table merge over full blocks `[qBase, qBR)` when `qBase < qBR`
(`≤ 34` instructions, memory unchanged). -/
@[expose]
def rmqMiddleCode (isMax : Bool) : Code .standard 20 :=
  (ram[
    qSpan ← qBR - qBase;
    qAddr ← qWb + qN;
    qTmp ← #6;
    qAddr ← qAddr + qTmp;
    qAddr ← qAddr + qSpan;
    qTmp2 ← *qAddr;
    qPow ← qOne <<< qTmp2;
    qTmp ← qTmp2 * qM;
    qAddr ← qWb + qN;
    qAddr ← qAddr + qN;
    qAddr ← qAddr + qN;
    qAddr ← qAddr + qN;
    qTmp2 ← #7;
    qAddr ← qAddr + qTmp2;
    qAddr ← qAddr + qTmp;
    qTmp2 ← qAddr + qBase;
    qCand ← *qTmp2;
    qSpan ← qBR - qPow;
    qBase ← qAddr + qSpan
  ]).seq ((rmqUpdateBestCode isMax).seq
  ((ram[
    qCand ← *qBase
  ]).seq (rmqUpdateBestCode isMax)))

/-- Complete `O(1)` worst-case Word-RAM RMQ query program (`isMax = false` for minimum,
`isMax = true` for maximum): reads `(qA, qN, qWb, qL, qR)` without modifying them or memory,
and stores an optimal index in `[l, r]` into `qOut`. -/
@[expose]
def rmqQueryCode (isMax : Bool) : Code .standard 20 :=
  (ram[
    qOne ← #1;
    qB ← *qWb;
    qTmp ← #2;
    qAddr ← qWb + qTmp;
    qM ← *qAddr;
    qBL ← qL / qB;
    qBR ← qR / qB;
    qOffL ← qL % qB;
    qBase ← qBL * qB
  ]).seq (Code.branch (.eq qBL qBR)
    (rmqInBlockCode qR qBase qOffL qOut)
    ((ram[
      qSpan ← qBase + qB;
      qSpan ← qSpan - qOne
    ]).seq ((rmqInBlockCode qSpan qBase qOffL qOut).seq
    ((ram[
      qBaseR ← qBR * qB;
      qSpan ← #0
    ]).seq ((rmqInBlockCode qR qBaseR qSpan qCand).seq
    ((rmqUpdateBestCode isMax).seq
    ((ram[
      qBase ← qBL + qOne
    ]).seq (Code.branch (.lt qBase qBR)
      (rmqMiddleCode isMax)
      (ram[ qOut ← qOut ])))))))))

/-! ### Correctness and `O(1)` worst-case instruction bound -/

private theorem rmqInBlockCode_spec (isMax : Bool) {n w wb rEndVal offVal : ℕ} {A : ℕ → ℕ}
    {rEnd rBlkStart rOff rDst : Fin 20}
    (hrEnd_ne : rEnd ≠ qAddr ∧ rEnd ≠ qTmp ∧ rEnd ≠ qTmp2)
    (hrBlk_ne : rBlkStart ≠ qAddr ∧ rBlkStart ≠ qTmp ∧ rBlkStart ≠ qTmp2)
    (hrOff_ne : rOff ≠ qAddr ∧ rOff ≠ qTmp ∧ rOff ≠ qTmp2)
    (hn : 1 ≤ n) (hfit : Fits w (wb + rmqSpace n))
    (hrEnd_lt : rEndVal < n) (hoff_le : offVal ≤ rEndVal % rmqB n)
    {x : Data 20} (hrep : RMQRep isMax A n wb x.mem)
    (hN : x.regs qN = n) (hWb : x.regs qWb = wb)
    (hEnd : x.regs rEnd = rEndVal)
    (hBlk : x.regs rBlkStart = (rEndVal / rmqB n) * rmqB n)
    (hOff : x.regs rOff = offVal) :
    ∃ y idx, ExecWithin w (rmqInBlockCode rEnd rBlkStart rOff rDst) x y 13 ∧
      y.mem = x.mem ∧
      (∀ r : Fin 20, r ≠ qAddr → r ≠ qTmp → r ≠ qTmp2 → r ≠ rDst → y.regs r = x.regs r) ∧
      y.regs rDst = idx ∧
      (rEndVal / rmqB n) * rmqB n + offVal ≤ idx ∧ idx ≤ rEndVal ∧
      (∀ t, (rEndVal / rmqB n) * rmqB n + offVal ≤ t → t ≤ rEndVal →
        rmqLe isMax (A idx) (A t)) := by
  have hfit8 : Fits w (wb + 8 * n + 7) := by simpa only [Nat.add_assoc] using hfit
  have htwoB_le := rmqTwoB_le hn
  have hb_pos := rmqB_pos n
  have hmask_addr : wb + n + n + 7 + rEndVal = rmqMaskAddr wb n + rEndVal := by lia
  have ⟨hmask_lt, hmask_q⟩ := hrep.mask_ok rEndVal hrEnd_lt
  have ⟨hsh_pos, hlsb_prop⟩ := hmask_q offVal hoff_le
  set mask := x.mem (rmqMaskAddr wb n + rEndVal)
  set shifted := mask >>> offVal
  have hsh_lt_twoB : shifted < rmqTwoB n := by
    have hle : shifted ≤ mask := by
      change mask >>> offVal ≤ mask
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_self _ _
    exact lt_of_le_of_lt hle hmask_lt
  have hlsb := hrep.lsb_ok shifted hsh_pos hsh_lt_twoB
  have ⟨hd_le, hd_opt⟩ := hlsb_prop (x.mem (rmqLsbAddr wb + shifted)) hlsb
  set d := x.mem (rmqLsbAddr wb + shifted)
  set idx := (rEndVal / rmqB n) * rmqB n + (offVal + d)
  have hdiv_mod : (rEndVal / rmqB n) * rmqB n + rEndVal % rmqB n = rEndVal := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod rEndVal (rmqB n)
  have hidx_le : idx ≤ rEndVal := by lia
  have hlsb_addr : wb + 4 + shifted = rmqLsbAddr wb + shifted := by lia
  have hfit_sh : Fits w shifted := hfit8.of_le (by lia)
  have hfit_lsb_a : Fits w (rmqLsbAddr wb + shifted) :=
    hfit8.of_le (by lia)
  have hfit_od : Fits w (offVal + d) := hfit8.of_le (by
    have := Nat.mod_lt rEndVal hb_pos; have := rmqB_le hn; lia)
  have hfit_idx : Fits w idx := hfit8.of_le (by lia)
  obtain ⟨y, hy, hy_mem, hy_reg, hy_dst⟩ :
      ∃ z, ExecWithin w (rmqInBlockCode rEnd rBlkStart rOff rDst) x z 13 ∧ z.mem = x.mem ∧
        (∀ r : Fin 20, r ≠ qAddr → r ≠ qTmp → r ≠ qTmp2 → r ≠ rDst → z.regs r = x.regs r) ∧
        z.regs rDst = idx := by
      refine WP.exists_execWithin (by
      dsimp only [rmqInBlockCode]
      wram_exec [hN, hWb, hEnd, hBlk, hOff,
        hrEnd_ne.1, hrEnd_ne.2.1, hrEnd_ne.2.2,
        hrBlk_ne.1, hrBlk_ne.2.1, hrBlk_ne.2.2,
        hrOff_ne.1, hrOff_ne.2.1, hrOff_ne.2.2]
      · refine ⟨rfl, fun r h1 h2 h3 h4 ↦ ?_, ?_⟩
        · wram_simp [h1, h2, h3, h4]
        · wram_simp [hmask_addr, hlsb_addr, mask, shifted, d, idx]
      all_goals first
        | simpa only [hmask_addr, mask, shifted] using hfit_sh
        | simpa only [hmask_addr, hlsb_addr, mask, shifted] using hfit_lsb_a
        | simpa only [hmask_addr, hlsb_addr, mask, shifted, d] using hfit_od
        | simpa only [hmask_addr, hlsb_addr, mask, shifted, d, idx] using hfit_idx)
  refine ⟨y, idx, hy, hy_mem, hy_reg, hy_dst, by omega, hidx_le, fun t ht1 ht2 ↦ ?_⟩
  simpa only [idx, Nat.add_assoc] using hd_opt t ht1 ht2

private theorem rmqUpdateBestCode_spec (isMax : Bool) {n w aBase curIdx candIdx : ℕ} {A : ℕ → ℕ}
    (hfitA : Fits w (aBase + n)) (hcur_lt : curIdx < n) (hcand_lt : candIdx < n)
    {x : Data 20} (hA : x.regs qA = aBase) (hOut : x.regs qOut = curIdx)
    (hCand : x.regs qCand = candIdx) (hmemA : ∀ i < n, x.mem (aBase + i) = A i) :
    ∃ y best, ExecWithin w (rmqUpdateBestCode isMax) x y 7 ∧
      y.mem = x.mem ∧
      (∀ r : Fin 20, r ≠ qAddr → r ≠ qTmp → r ≠ qTmp2 → r ≠ qOut → y.regs r = x.regs r) ∧
      y.regs qOut = best ∧ (best = curIdx ∨ best = candIdx) ∧
      rmqLe isMax (A best) (A curIdx) ∧ rmqLe isMax (A best) (A candIdx) := by
  let pLoad : Code .standard 20 :=
    ram[ qAddr ← qA + qOut; qTmp ← *qAddr; qAddr ← qA + qCand; qTmp2 ← *qAddr ]
  obtain ⟨s₁, hs₁, hs₁_mem, hs₁_reg, hs₁_t1, hs₁_t2⟩ :
      ∃ z, ExecWithin w pLoad x z 4 ∧ z.mem = x.mem ∧
        (∀ r : Fin 20, r ≠ qAddr → r ≠ qTmp → r ≠ qTmp2 → z.regs r = x.regs r) ∧
        z.regs qTmp = A curIdx ∧ z.regs qTmp2 = A candIdx := by
      refine WP.exists_execWithin (by
      dsimp only [pLoad]
      wram_exec [hA, hOut, hCand]
      · refine ⟨rfl, fun r h1 h2 h3 ↦ ?_, by
          wram_simp [hmemA curIdx hcur_lt],
          by wram_simp [hmemA candIdx hcand_lt]⟩
        wram_simp [h1, h2, h3])
  by_cases hbet : rmqBetter isMax (A candIdx) (A curIdx)
  · have hcb : (rmqCondBetter isMax qTmp2 qTmp).Holds s₁ := by
      rw [rmqCondBetter_holds, hs₁_t2, hs₁_t1]; exact hbet
    have hcp : ExecWithin (B := .standard) w (ram[ qOut ← qCand ]) s₁ (s₁.set qOut candIdx) 1 := by
      have hc := ExecWithin.copy (B := .standard) (w := w) (d := qOut) (s := qCand) (x := s₁)
      rwa [hs₁_reg qCand (by decide) (by decide) (by decide), hCand] at hc
    have hfull : ExecWithin w (rmqUpdateBestCode isMax) x (s₁.set qOut candIdx) (4 + 2) :=
      hs₁.seq (ExecWithin.branch_pos hcb hcp)
    refine ⟨s₁.set qOut candIdx, candIdx, hfull.mono (by omega), hs₁_mem,
      fun r h1 h2 h3 h4 ↦ (Data.set_regs_of_ne h4 _).trans (hs₁_reg r h1 h2 h3),
      by wram_simp, Or.inr rfl, rmqLe_of_better hbet, rmqLe_refl isMax _⟩
  · have hcb : ¬ (rmqCondBetter isMax qTmp2 qTmp).Holds s₁ := by
      rw [rmqCondBetter_holds, hs₁_t2, hs₁_t1]; exact hbet
    have hcp : ExecWithin (B := .standard) w (ram[ qOut ← qOut ]) s₁ (s₁.set qOut curIdx) 1 := by
      have hc := ExecWithin.copy (B := .standard) (w := w) (d := qOut) (s := qOut) (x := s₁)
      rwa [hs₁_reg qOut (by decide) (by decide) (by decide), hOut] at hc
    have hfull : ExecWithin w (rmqUpdateBestCode isMax) x (s₁.set qOut curIdx) (4 + 3) :=
      hs₁.seq (ExecWithin.branch_neg hcb hcp)
    refine ⟨s₁.set qOut curIdx, curIdx, hfull.mono (by omega), hs₁_mem,
      fun r h1 h2 h3 h4 ↦ (Data.set_regs_of_ne h4 _).trans (hs₁_reg r h1 h2 h3),
      by wram_simp, Or.inl rfl, rmqLe_refl isMax _, rmqLe_of_not_better hbet⟩

private theorem rmqMiddleCode_spec (isMax : Bool) {n w aBase wb bL bR curIdx : ℕ} {A : ℕ → ℕ}
    (hn : 1 ≤ n) (hfit : Fits w (wb + rmqSpace n)) (hfitA : Fits w (aBase + n))
    (hbL_lt : bL + 1 < bR) (hbR_lt : bR < rmqM n) (hcur_lt : curIdx < n)
    {x : Data 20} (hrep : RMQRep isMax A n wb x.mem)
    (hmemA : ∀ i < n, x.mem (aBase + i) = A i)
    (hA : x.regs qA = aBase) (hN : x.regs qN = n) (hWb : x.regs qWb = wb)
    (hM : x.regs qM = rmqM n) (hOne : x.regs qOne = 1)
    (hBase : x.regs qBase = bL + 1) (hBR : x.regs qBR = bR) (hOut : x.regs qOut = curIdx) :
    ∃ y best, ExecWithin w (rmqMiddleCode isMax) x y 34 ∧
      y.mem = x.mem ∧
      (∀ r : Fin 20, r = qA ∨ r = qN ∨ r = qWb ∨ r = qL ∨ r = qR → y.regs r = x.regs r) ∧
      y.regs qOut = best ∧
      (best = curIdx ∨ ((bL + 1) * rmqB n ≤ best ∧ best < min n (bR * rmqB n))) ∧
      rmqLe isMax (A best) (A curIdx) ∧
      (∀ t, (bL + 1) * rmqB n ≤ t → t < min n (bR * rmqB n) → rmqLe isMax (A best) (A t)) := by
  have hfit8 : Fits w (wb + 8 * n + 7) := by simpa only [Nat.add_assoc] using hfit
  have hm_le := rmqM_le hn
  have hmL_lt := rmqM_mul_L_lt hn
  set span := bR - (bL + 1)
  have hspan_pos : 1 ≤ span := by lia
  have hspan_le : span ≤ rmqM n := by lia
  have hlog_addr : wb + n + 6 + (bR - (bL + 1)) = rmqLogAddr wb n + span := by lia
  have hlog_val : x.mem (rmqLogAddr wb n + span) = Nat.log 2 span :=
    hrep.log_ok span hspan_pos hspan_le
  set k := Nat.log 2 span
  have hk_lt_L : k < rmqL n := by
    have : k ≤ Nat.log 2 (rmqM n) := Nat.log_mono_right hspan_le
    lia
  have hpow_le : 2 ^ k ≤ span := Nat.pow_log_le_self 2 (by lia)
  have hspan_lt_2pow : span < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by lia) span
  have hshl : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
  have hkm_lt : k * rmqM n + rmqM n ≤ rmqM n * rmqL n := by
    have h1 : (k + 1) * rmqM n ≤ rmqL n * rmqM n := Nat.mul_le_mul_right _ (by lia)
    rw [Nat.add_mul, one_mul] at h1
    simpa only [Nat.mul_comm] using h1
  have hst_row : wb + n + n + n + n + 7 + k * rmqM n = rmqStAddr wb n + k * rmqM n := by lia
  have hst1 := hrep.st_ok k hk_lt_L (bL + 1) (by lia)
  have hst2 := hrep.st_ok k hk_lt_L (bR - 2 ^ k) (by lia)
  set c3 := x.mem (rmqStAddr wb n + k * rmqM n + (bL + 1))
  set c4 := x.mem (rmqStAddr wb n + k * rmqM n + (bR - 2 ^ k))
  have hc3_lt : c3 < n := lt_of_lt_of_le hst1.2.1 (Nat.min_le_left _ _)
  have hc4_lt : c4 < n := lt_of_lt_of_le hst2.2.1 (Nat.min_le_left _ _)
  have hfit_pow : Fits w (1 <<< k) := hfit8.of_le (by rw [hshl]; lia)
  have hfit_km : Fits w (k * rmqM n) := hfit8.of_le (by lia)
  -- Step 1: compute c3 and address of c4 (19 instructions)
  let p1 : Code .standard 20 :=
    ram[
      qSpan ← qBR - qBase; qAddr ← qWb + qN; qTmp ← #6; qAddr ← qAddr + qTmp;
      qAddr ← qAddr + qSpan; qTmp2 ← *qAddr; qPow ← qOne <<< qTmp2; qTmp ← qTmp2 * qM;
      qAddr ← qWb + qN; qAddr ← qAddr + qN; qAddr ← qAddr + qN; qAddr ← qAddr + qN;
      qTmp2 ← #7; qAddr ← qAddr + qTmp2; qAddr ← qAddr + qTmp;
      qTmp2 ← qAddr + qBase; qCand ← *qTmp2; qSpan ← qBR - qPow; qBase ← qAddr + qSpan
    ]
  obtain ⟨s₁, hs₁, hs₁_mem, hs₁_ro, hs₁_out, hs₁_cand, hs₁_base⟩ :
      ∃ z, ExecWithin w p1 x z 19 ∧ z.mem = x.mem ∧
        (∀ r : Fin 20, r = qA ∨ r = qN ∨ r = qWb ∨ r = qL ∨ r = qR → z.regs r = x.regs r) ∧
        z.regs qOut = curIdx ∧ z.regs qCand = c3 ∧
        z.regs qBase = rmqStAddr wb n + k * rmqM n + (bR - 2 ^ k) := by
      refine WP.exists_execWithin (by
      dsimp only [p1]
      wram_exec [hN, hWb, hM, hOne, hBase, hBR]
      · refine ⟨rfl, fun r hr ↦ ?_, by
          wram_simp [hOut],
          by wram_simp [hlog_addr, hlog_val, k, hst_row, c3],
          by wram_simp [hlog_addr, hlog_val, k, hshl, hst_row]⟩
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> wram_simp
      all_goals first
        | simpa only [hlog_addr, hlog_val, k] using hfit_pow
        | simpa only [hlog_addr, hlog_val, k] using hfit_km
        | exact hfit8.of_le (by
            rw [hlog_addr, hlog_val]; (try rw [hshl]); (try rw [hst_row]); lia))
  -- Step 2: update best with c3 (7 instructions)
  obtain ⟨s₂, best₁, hs₂, hs₂_mem, hs₂_reg, hs₂_out, hbest₁_or, hbest₁_cur, hbest₁_c3⟩ :=
    rmqUpdateBestCode_spec isMax hfitA hcur_lt hc3_lt
      (by rw [hs₁_ro qA (by simp), hA]) hs₁_out hs₁_cand (by rw [hs₁_mem]; exact hmemA)
  have hbest₁_lt : best₁ < n := by rcases hbest₁_or with rfl | rfl <;> assumption
  -- Step 3: load c4 (1 instruction)
  have hs₂_base : s₂.regs qBase = rmqStAddr wb n + k * rmqM n + (bR - 2 ^ k) := by
    rw [hs₂_reg qBase (by decide) (by decide) (by decide) (by decide), hs₁_base]
  have hs₃_load : ExecWithin (B := .standard) w (ram[ qCand ← *qBase ]) s₂ (s₂.set qCand c4) 1 := by
    have hl := ExecWithin.load (B := .standard) (w := w) (d := qCand) (a := qBase) (x := s₂)
    rwa [hs₂_base, hs₂_mem, hs₁_mem] at hl
  -- Step 4: update best with c4 (7 instructions)
  obtain ⟨y, best, hs₄, hs₄_mem, hs₄_reg, hs₄_out, hbest_or, hbest_b1, hbest_c4⟩ :=
    rmqUpdateBestCode_spec isMax hfitA hbest₁_lt hc4_lt (x := s₂.set qCand c4)
      (by
            rw [Data.set_regs_of_ne (by decide), hs₂_reg qA (by decide) (by decide) (by decide)
            (by decide), hs₁_ro qA (by simp), hA])
      (by rw [Data.set_regs_of_ne (by decide), hs₂_out])
      (by wram_simp)
      (by rw [Data.set_mem, hs₂_mem, hs₁_mem]; exact hmemA)
  have hfull : ExecWithin w (rmqMiddleCode isMax) x y (19 + (7 + (1 + 7))) :=
    hs₁.seq (hs₂.seq (hs₃_load.seq hs₄))
  have hro : ∀ r : Fin 20, r = qA ∨ r = qN ∨ r = qWb ∨ r = qL ∨ r = qR → y.regs r = x.regs r := by
    intro r hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    · rw [hs₄_reg _ (by decide) (by decide) (by decide) (by decide),
        Data.set_regs_of_ne (by decide),
        hs₂_reg _ (by decide) (by decide) (by decide) (by decide),
        hs₁_ro _ (by simp)]
  have hbest_in : best = curIdx ∨ ((bL + 1) * rmqB n ≤ best ∧ best < min n (bR * rmqB n)) := by
    rcases hbest_or with rfl | rfl
    · rcases hbest₁_or with rfl | rfl
      · exact Or.inl rfl
      · refine Or.inr ⟨hst1.1, lt_of_lt_of_le hst1.2.1 (min_le_min_left n ?_)⟩
        exact Nat.mul_le_mul_right _ (by omega)
    · refine Or.inr ⟨le_trans (Nat.mul_le_mul_right _ (by omega)) hst2.1, ?_⟩
      simpa only [show bR - 2 ^ k + 2 ^ k = bR by omega] using hst2.2.1
  have hcover : ∀ t, (bL + 1) * rmqB n ≤ t → t < min n (bR * rmqB n) →
      rmqLe isMax (A best) (A t) := by
    intro t ht1 ht2
    have hoverlap : bR - 2 ^ k ≤ bL + 1 + 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_two] at hspan_lt_2pow; omega
    by_cases htsplit : t < (bL + 1 + 2 ^ k) * rmqB n
    · have ht_lt1 : t < min n ((bL + 1 + 2 ^ k) * rmqB n) :=
        lt_min (lt_of_lt_of_le ht2 (Nat.min_le_left _ _)) htsplit
      exact rmqLe_trans hbest_b1 (rmqLe_trans hbest₁_c3 (hst1.2.2 t ht1 ht_lt1))
    · have ht_ge2 : (bR - 2 ^ k) * rmqB n ≤ t :=
        le_trans (Nat.mul_le_mul_right _ hoverlap) (by omega)
      have ht_lt2 : t < min n ((bR - 2 ^ k + 2 ^ k) * rmqB n) := by
        simpa only [show bR - 2 ^ k + 2 ^ k = bR by omega] using ht2
      exact rmqLe_trans hbest_c4 (hst2.2.2 t ht_ge2 ht_lt2)
  exact ⟨y, best, hfull.mono (by omega), hs₄_mem.trans (hs₂_mem.trans hs₁_mem),
    hro, hs₄_out, hbest_in, rmqLe_trans hbest_b1 hbest₁_cur, hcover⟩

/-- **`O(1)` worst-case RMQ query specification**: given a valid `RMQRep isMax A n wb x.mem` and
query endpoints `l ≤ r < n`, `rmqQueryCode isMax` returns an optimal index `idx ∈ [l, r]` in at
most `90` Word-RAM instructions without modifying memory or input registers. -/
theorem rmqQueryCode_spec (isMax : Bool) {n w aBase wb l r : ℕ} {A : ℕ → ℕ}
    (hn : 1 ≤ n) (hfit : Fits w (wb + rmqSpace n)) (hfitA : Fits w (aBase + n))
    (hlr : l ≤ r) (hr : r < n)
    {x : Data 20} (hrep : RMQRep isMax A n wb x.mem)
    (hmemA : ∀ i < n, x.mem (aBase + i) = A i)
    (hA : x.regs qA = aBase) (hN : x.regs qN = n) (hWb : x.regs qWb = wb)
    (hL : x.regs qL = l) (hR : x.regs qR = r) :
    ∃ y idx, ExecWithin w (rmqQueryCode isMax) x y 90 ∧
      y.mem = x.mem ∧
      y.regs qA = aBase ∧ y.regs qN = n ∧ y.regs qWb = wb ∧
      y.regs qL = l ∧ y.regs qR = r ∧
      y.regs qOut = idx ∧
      l ≤ idx ∧ idx ≤ r ∧
      (∀ t, l ≤ t → t ≤ r → rmqLe isMax (A idx) (A t)) := by
  have hfit8 : Fits w (wb + 8 * n + 7) := by simpa only [Nat.add_assoc] using hfit
  have hb_pos := rmqB_pos n
  have hb_le := rmqB_le hn
  have hm_le := rmqM_le hn
  set bL := l / rmqB n
  set bR := r / rmqB n
  set offL := l % rmqB n
  have hbL_le_bR : bL ≤ bR := Nat.div_le_div_right hlr
  have hbR_lt_m : bR < rmqM n := by
    have hmb := rmqM_mul_b_ge hn
    exact (Nat.div_lt_iff_lt_mul hb_pos).2 (by lia)
  have hblkL_eq : bL * rmqB n + offL = l := by rw [Nat.mul_comm]; exact Nat.div_add_mod l (rmqB n)
  have hblkR_eq : bR * rmqB n + r % rmqB n = r := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod r (rmqB n)
  have hfit_bL_mul : Fits w (bL * rmqB n) := hfit8.of_le (by lia)
  have hfit_bR_mul : Fits w (bR * rmqB n) := hfit8.of_le (by lia)
  -- Prefix: load `b, m` and compute `bL, bR, offL, bL * b` (9 instructions)
  let initCode : Code .standard 20 :=
    ram[
      qOne ← #1; qB ← *qWb; qTmp ← #2; qAddr ← qWb + qTmp; qM ← *qAddr;
      qBL ← qL / qB; qBR ← qR / qB; qOffL ← qL % qB; qBase ← qBL * qB
    ]
  obtain ⟨s₁, hs₁, hs₁_mem, hs₁_A, hs₁_N, hs₁_Wb, hs₁_L, hs₁_R,
      hs₁_1, hs₁_B, hs₁_M, hs₁_bL, hs₁_bR, hs₁_offL, hs₁_base⟩ :
      ∃ z, ExecWithin w initCode x z 9 ∧ z.mem = x.mem ∧
        z.regs qA = aBase ∧ z.regs qN = n ∧ z.regs qWb = wb ∧ z.regs qL = l ∧ z.regs qR = r ∧
        z.regs qOne = 1 ∧ z.regs qB = rmqB n ∧ z.regs qM = rmqM n ∧
        z.regs qBL = bL ∧ z.regs qBR = bR ∧ z.regs qOffL = offL ∧ z.regs qBase = bL * rmqB n := by
      refine WP.exists_execWithin (by
      dsimp only [initCode]
      wram_exec [hWb, hL, hR]
      · exact ⟨rfl, by
          wram_simp [hA], by wram_simp [hN], by wram_simp [hWb],
          by wram_simp [hL], by wram_simp [hR], by wram_simp, by wram_simp [hrep.hdr_b],
          by wram_simp [hrep.hdr_m], by wram_simp [hrep.hdr_b, bL],
          by wram_simp [hrep.hdr_b, bR], by wram_simp [hrep.hdr_b, offL],
          by wram_simp [hrep.hdr_b, bL]⟩
      · simpa only [hrep.hdr_b] using hfit_bL_mul)
  by_cases hsame : bL = bR
  · -- Case 1: `l` and `r` lie in the same block
    have hcond : (Cond.eq qBL qBR).Holds s₁ := by
      change s₁.regs qBL = s₁.regs qBR; rw [hs₁_bL, hs₁_bR, hsame]
    have hoff_le : offL ≤ r % rmqB n := by rw [← hsame] at hblkR_eq; omega
    obtain ⟨y, idx, hy, hy_mem, hy_reg, hy_out, hidx_lo, hidx_hi, hidx_opt⟩ :=
      rmqInBlockCode_spec isMax (rEnd := qR) (rBlkStart := qBase) (rOff := qOffL) (rDst := qOut)
        ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
        ⟨by decide, by decide, by decide⟩
        hn hfit hr hoff_le (by rwa [hs₁_mem]) hs₁_N hs₁_Wb hs₁_R
        (by rw [hs₁_base, hsame]) hs₁_offL
    have hfull : ExecWithin w (rmqQueryCode isMax) x y (9 + (13 + 1)) :=
      hs₁.seq (ExecWithin.branch_pos hcond hy)
    have hsame' : l / rmqB n = r / rmqB n := hsame
    have hblkL_eq' : l / rmqB n * rmqB n + offL = l := hblkL_eq
    refine ⟨y, idx, hfull.mono (by omega), hy_mem.trans hs₁_mem,
      by rw [hy_reg qA (by decide) (by decide) (by decide) (by decide), hs₁_A],
      by rw [hy_reg qN (by decide) (by decide) (by decide) (by decide), hs₁_N],
      by rw [hy_reg qWb (by decide) (by decide) (by decide) (by decide), hs₁_Wb],
      by rw [hy_reg qL (by decide) (by decide) (by decide) (by decide), hs₁_L],
      by rw [hy_reg qR (by decide) (by decide) (by decide) (by decide), hs₁_R],
      hy_out, ?_, hidx_hi, ?_⟩
    · rw [← hsame', hblkL_eq'] at hidx_lo; exact hidx_lo
    · intro t ht1 ht2
      exact hidx_opt t (by rw [← hsame', hblkL_eq']; exact ht1) ht2
  · -- Case 2: `bL < bR`
    have hbL_lt : bL < bR := by omega
    have hmodL : offL < rmqB n := Nat.mod_lt l hb_pos
    have hbL1_le_bR : bL * rmqB n + rmqB n ≤ bR * rmqB n := by
      have h1 : (bL + 1) * rmqB n ≤ bR * rmqB n := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at h1; exact h1
    have hcond : ¬ (Cond.eq qBL qBR).Holds s₁ := by
      change ¬ s₁.regs qBL = s₁.regs qBR; rw [hs₁_bL, hs₁_bR]; exact hsame
    have hleftEnd_lt : bL * rmqB n + rmqB n - 1 < n := by omega
    have hleftEnd_div : (bL * rmqB n + rmqB n - 1) / rmqB n = bL := by
      have h1 : bL * rmqB n + rmqB n - 1 = (rmqB n - 1) + rmqB n * bL := by rw [Nat.mul_comm]; omega
      rw [h1, Nat.add_mul_div_left _ _ hb_pos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hleftEnd_mod : (bL * rmqB n + rmqB n - 1) % rmqB n = rmqB n - 1 := by
      have h1 : bL * rmqB n + rmqB n - 1 = (rmqB n - 1) + rmqB n * bL := by rw [Nat.mul_comm]; omega
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    -- Step 2a: left partial block `[l, bL*b + b - 1]` (2 + 13 = 15 instrs)
    obtain ⟨s₂, hs₂, hs₂_mem, hs₂_reg, hs₂_span⟩ :
        ∃ z, ExecWithin w (ram[ qSpan ← qBase + qB; qSpan ← qSpan - qOne ]) s₁ z 2 ∧
          z.mem = x.mem ∧
          (∀ r : Fin 20, r ≠ qSpan → z.regs r = s₁.regs r) ∧
          z.regs qSpan = bL * rmqB n + rmqB n - 1 := by
        refine WP.exists_execWithin (by
        wram_exec [hs₁_base, hs₁_B, hs₁_1]
        refine ⟨hs₁_mem, fun r hr ↦ ?_, by wram_simp⟩
        wram_simp [hr])
    obtain ⟨s₃, c1, hs₃, hs₃_mem, hs₃_reg, hs₃_out, hc1_lo, hc1_hi, hc1_opt⟩ :=
      rmqInBlockCode_spec isMax (rEnd := qSpan) (rBlkStart := qBase) (rOff := qOffL) (rDst := qOut)
        (rEndVal := bL * rmqB n + rmqB n - 1) (offVal := offL)
        ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
        ⟨by decide, by decide, by decide⟩
        hn hfit hleftEnd_lt (by rw [hleftEnd_mod]; lia)
        (by rwa [hs₂_mem]) (by rw [hs₂_reg qN (by decide), hs₁_N])
        (by rw [hs₂_reg qWb (by decide), hs₁_Wb]) hs₂_span
        (by rw [hs₂_reg qBase (by decide), hs₁_base, hleftEnd_div])
        (by rw [hs₂_reg qOffL (by decide), hs₁_offL])
    rw [hleftEnd_div] at hc1_lo hc1_opt
    have hc1_lt : c1 < n := by omega
    have hs₃_eq : ∀ r : Fin 20, r ≠ qSpan → r ≠ qAddr → r ≠ qTmp → r ≠ qTmp2 → r ≠ qOut →
        s₃.regs r = s₁.regs r := fun r h1 h2 h3 h4 h5 ↦
      (hs₃_reg r h2 h3 h4 h5).trans (hs₂_reg r h1)
    -- Step 2b: right partial block `[bR*b, r]` (2 + 13 = 15 instrs)
    obtain ⟨s₄, hs₄, hs₄_mem, hs₄_reg, hs₄_baseR, hs₄_span⟩ :
        ∃ z, ExecWithin w (ram[ qBaseR ← qBR * qB; qSpan ← #0 ]) s₃ z 2 ∧ z.mem = x.mem ∧
          (∀ r : Fin 20, r ≠ qBaseR → r ≠ qSpan → z.regs r = s₃.regs r) ∧
          z.regs qBaseR = bR * rmqB n ∧ z.regs qSpan = 0 := by
      refine WP.exists_execWithin (by
        wram_exec [hs₃_eq qBR (by decide) (by decide) (by decide) (by decide) (by decide), hs₁_bR,
          hs₃_eq qB (by decide) (by decide) (by decide) (by decide) (by decide), hs₁_B]
        · refine ⟨hs₃_mem.trans hs₂_mem, fun r h1 h2 ↦ ?_, by wram_simp, by wram_simp⟩
          wram_simp [h1, h2])
    obtain ⟨s₅, c2, hs₅, hs₅_mem, hs₅_reg, hs₅_cand, hc2_lo, hc2_hi, hc2_opt⟩ :=
      rmqInBlockCode_spec isMax (rEnd := qR) (rBlkStart := qBaseR) (rOff := qSpan) (rDst := qCand)
        ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
        ⟨by decide, by decide, by decide⟩
        hn hfit hr (Nat.zero_le _) (by rwa [hs₄_mem])
        (by
              rw [hs₄_reg qN (by decide) (by decide), hs₃_eq qN (by decide) (by decide) (by decide)
              (by decide) (by decide), hs₁_N])
        (by
              rw [hs₄_reg qWb (by
                decide) (by decide), hs₃_eq qWb (by decide) (by decide) (by decide)
              (by decide) (by decide), hs₁_Wb])
        (by
              rw [hs₄_reg qR (by decide) (by decide), hs₃_eq qR (by decide) (by decide) (by decide)
              (by decide) (by decide), hs₁_R])
        hs₄_baseR hs₄_span
    have hc2_lt : c2 < n := by omega
    -- Step 2c: merge c1 and c2 into qOut (7 instrs)
    obtain ⟨s₆, bestLR, hs₆, hs₆_mem, hs₆_reg, hs₆_out, hLR_or, hLR_c1, hLR_c2⟩ :=
      rmqUpdateBestCode_spec isMax hfitA hc1_lt hc2_lt
        (by
              rw [hs₅_reg qA (by decide) (by decide) (by decide) (by decide),
              hs₄_reg qA (by decide) (by decide),
              hs₃_eq qA (by decide) (by decide) (by decide) (by decide) (by decide), hs₁_A])
        (by
              rw [hs₅_reg qOut (by decide) (by decide) (by decide) (by decide),
              hs₄_reg qOut (by decide) (by decide), hs₃_out])
        hs₅_cand (by rw [hs₅_mem, hs₄_mem]; exact hmemA)
    have hc2_lo' : bR * rmqB n ≤ c2 := by simpa only [Nat.add_zero] using hc2_lo
    have hbestLR_range : l ≤ bestLR ∧ bestLR ≤ r := by rcases hLR_or with rfl | rfl <;> omega
    have hbestLR_lt : bestLR < n := by omega
    have hs₆_ro : ∀ r : Fin 20, r = qA ∨ r = qN ∨ r = qWb ∨ r = qL ∨ r = qR ∨
        r = qM ∨ r = qOne ∨ r = qBL ∨ r = qBR → s₆.regs r = s₁.regs r := by
      intro r hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · rw [hs₆_reg _ (by decide) (by decide) (by decide) (by decide),
          hs₅_reg _ (by decide) (by decide) (by decide) (by decide),
          hs₄_reg _ (by decide) (by decide),
          hs₃_eq _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    -- Step 2d: set `qBase ← qBL + qOne` (1 instr)
    obtain ⟨s₇, hs₇, hs₇_mem, hs₇_reg, hs₇_base⟩ :
        ∃ z, ExecWithin w (ram[ qBase ← qBL + qOne ]) s₆ z 1 ∧ z.mem = x.mem ∧
          (∀ r : Fin 20, r ≠ qBase → z.regs r = s₆.regs r) ∧
          z.regs qBase = bL + 1 := by
            refine WP.exists_execWithin (by
        wram_exec [hs₆_ro qBL (by simp), hs₁_bL, hs₆_ro qOne (by simp), hs₁_1]
        · refine ⟨hs₆_mem.trans (hs₅_mem.trans hs₄_mem), fun r hr ↦ ?_, by
          wram_simp⟩
          wram_simp [hr])
    -- Step 2e: branch on `bL + 1 < bR`
    by_cases hmid : bL + 1 < bR
    · have hcmid : (Cond.lt qBase qBR).Holds s₇ := by
        change s₇.regs qBase < s₇.regs qBR
        rw [hs₇_base, hs₇_reg qBR (by decide), hs₆_ro qBR (by simp), hs₁_bR]; exact hmid
      obtain ⟨y, best, hy, hy_mem, hy_ro, hy_out, hbest_in, hbest_LR, hbest_mid⟩ :=
        rmqMiddleCode_spec isMax hn hfit hfitA hmid hbR_lt_m hbestLR_lt
          (by rwa [hs₇_mem]) (by rw [hs₇_mem]; exact hmemA)
          (by rw [hs₇_reg qA (by decide), hs₆_ro qA (by simp), hs₁_A])
          (by rw [hs₇_reg qN (by decide), hs₆_ro qN (by simp), hs₁_N])
          (by rw [hs₇_reg qWb (by decide), hs₆_ro qWb (by simp), hs₁_Wb])
          (by rw [hs₇_reg qM (by decide), hs₆_ro qM (by simp), hs₁_M])
          (by rw [hs₇_reg qOne (by decide), hs₆_ro qOne (by simp), hs₁_1])
          hs₇_base (by rw [hs₇_reg qBR (by decide), hs₆_ro qBR (by simp), hs₁_bR])
          (by rw [hs₇_reg qOut (by decide), hs₆_out])
      have hmid_br : ExecWithin w (Code.branch (.lt qBase qBR) (rmqMiddleCode isMax)
          (ram[ qOut ← qOut ])) s₇ y (34 + 1) :=
        ExecWithin.branch_pos hcmid hy
      have hneg_body := hs₂.seq (hs₃.seq (hs₄.seq (hs₅.seq (hs₆.seq (hs₇.seq hmid_br)))))
      have hfull : ExecWithin w (rmqQueryCode isMax) x y
          (9 + ((2 + (13 + (2 + (13 + (7 + (1 + (34 + 1))))))) + 2)) :=
        hs₁.seq (ExecWithin.branch_neg hcond hneg_body)
      have hbest_range : l ≤ best ∧ best ≤ r := by
        rcases hbest_in with rfl | ⟨h1, h2⟩
        · exact hbestLR_range
        · have h2' : best < bR * rmqB n := lt_of_lt_of_le h2 (Nat.min_le_right _ _)
          have h1' : l < (bL + 1) * rmqB n := by rw [Nat.add_mul, one_mul]; omega
          omega
      refine ⟨y, best, hfull.mono (by omega), hy_mem.trans hs₇_mem,
        by rw [hy_ro qA (by simp), hs₇_reg qA (by decide), hs₆_ro qA (by simp), hs₁_A],
        by rw [hy_ro qN (by simp), hs₇_reg qN (by decide), hs₆_ro qN (by simp), hs₁_N],
        by rw [hy_ro qWb (by simp), hs₇_reg qWb (by decide), hs₆_ro qWb (by simp), hs₁_Wb],
        by rw [hy_ro qL (by simp), hs₇_reg qL (by decide), hs₆_ro qL (by simp), hs₁_L],
        by rw [hy_ro qR (by simp), hs₇_reg qR (by decide), hs₆_ro qR (by simp), hs₁_R],
        hy_out, hbest_range.1, hbest_range.2, fun t ht1 ht2 ↦ ?_⟩
      by_cases htL : t ≤ bL * rmqB n + rmqB n - 1
      · exact rmqLe_trans hbest_LR (rmqLe_trans hLR_c1 (hc1_opt t (by omega) htL))
      · by_cases htR : bR * rmqB n ≤ t
        · exact rmqLe_trans hbest_LR (rmqLe_trans hLR_c2 (hc2_opt t (by omega) ht2))
        · have h1 : (bL + 1) * rmqB n ≤ t := by
            rw [Nat.add_mul, one_mul]; omega
          have h2 : t < min n (bR * rmqB n) := lt_min (by omega) (by omega)
          exact hbest_mid t h1 h2
    · -- No middle full blocks (`bL + 1 = bR`)
      have hcmid : ¬ (Cond.lt qBase qBR).Holds s₇ := by
        change ¬ s₇.regs qBase < s₇.regs qBR
        rw [hs₇_base, hs₇_reg qBR (by decide), hs₆_ro qBR (by simp), hs₁_bR]; exact hmid
      have hcp : ExecWithin (B := .standard) w (ram[ qOut ← qOut ]) s₇ (s₇.set qOut bestLR) 1 := by
        have hc := ExecWithin.copy (B := .standard) (w := w) (d := qOut) (s := qOut) (x := s₇)
        rwa [hs₇_reg qOut (by decide), hs₆_out] at hc
      have hmid_br : ExecWithin w (Code.branch (.lt qBase qBR) (rmqMiddleCode isMax)
          (ram[ qOut ← qOut ])) s₇ (s₇.set qOut bestLR) 3 :=
        ExecWithin.branch_neg hcmid hcp
      have hneg_body := hs₂.seq (hs₃.seq (hs₄.seq (hs₅.seq (hs₆.seq (hs₇.seq hmid_br)))))
      have hfull : ExecWithin w (rmqQueryCode isMax) x (s₇.set qOut bestLR)
          (9 + ((2 + (13 + (2 + (13 + (7 + (1 + 3)))))) + 2)) :=
        hs₁.seq (ExecWithin.branch_neg hcond hneg_body)
      have hbR_eq : bR = bL + 1 := by omega
      refine ⟨s₇.set qOut bestLR, bestLR, hfull.mono (by omega), hs₇_mem,
        by rw [Data.set_regs_of_ne (by decide), hs₇_reg qA (by decide), hs₆_ro qA (by simp), hs₁_A],
        by rw [Data.set_regs_of_ne (by decide), hs₇_reg qN (by decide), hs₆_ro qN (by simp), hs₁_N],
        by
          rw [Data.set_regs_of_ne (by decide), hs₇_reg qWb (by decide), hs₆_ro qWb (by simp),
          hs₁_Wb],
        by rw [Data.set_regs_of_ne (by decide), hs₇_reg qL (by decide), hs₆_ro qL (by simp), hs₁_L],
        by rw [Data.set_regs_of_ne (by decide), hs₇_reg qR (by decide), hs₆_ro qR (by simp), hs₁_R],
        by wram_simp, hbestLR_range.1, hbestLR_range.2, fun t ht1 ht2 ↦ ?_⟩
      by_cases htL : t ≤ bL * rmqB n + rmqB n - 1
      · exact rmqLe_trans hLR_c1 (hc1_opt t (by omega) htL)
      · have htR : bR * rmqB n ≤ t := by
          rw [hbR_eq, Nat.add_mul, one_mul]; omega
        exact rmqLe_trans hLR_c2 (hc2_opt t (by omega) ht2)

/-! ### Joint non-vacuity witness for RMQ preprocessing + `O(1)` queries -/

/-- Joint non-vacuity witness: on the non-trivial 6-element array `[5, 2, 7, 1, 8, 3]` at word size
`w = 10`, preprocessing succeeds in `O(n)` instructions and `O(1)` queries return exact minimum
index `3` (value `1`) and maximum index `4` (value `8`) on `[1, 5]`. -/
theorem rmq_end_to_end_witness :
    let A : ℕ → ℕ := fun i ↦ match i with | 0 => 5 | 1 => 2 | 2 => 7 | 3 => 1 | 4 => 8 | _ => 3
    ∃ memMin memMax,
      RMQRep false A 6 10 memMin ∧ RMQRep true A 6 10 memMax ∧
      (∃ y idx, ExecWithin 10 (rmqQueryCode false)
          { regs := fun r ↦ if r = qA then 0 else if r = qN then 6 else if r = qWb then 10
              else if r = qL then 1 else if r = qR then 5 else 0
            mem := memMin } y 90 ∧
        idx = 3 ∧ y.regs qOut = idx) ∧
      (∃ y idx, ExecWithin 10 (rmqQueryCode true)
          { regs := fun r ↦ if r = qA then 0 else if r = qN then 6 else if r = qWb then 10
              else if r = qL then 1 else if r = qR then 5 else 0
            mem := memMax } y 90 ∧
        idx = 4 ∧ y.regs qOut = idx) := by
  intro A
  let x₀ : Data 20 :=
    { regs := fun r ↦ if r = RMQReg.rA then 0 else if r = RMQReg.rN then 6
        else if r = RMQReg.rWb then 10 else 0
      mem := fun a ↦ if a < 6 then A a else 0 }
  have hfit : Fits 10 (10 + rmqSpace 6) := by exact show 10 + (8 * 6 + 7) < 2 ^ 10 by decide
  have hfitA : Fits 10 (0 + 6) := show 0 + 6 < 2 ^ 10 by decide
  have hdisj : ∀ i < 6, ¬ (Block.mk 10 (rmqSpace 6)).Owns (0 + i) := fun i hi ho ↦ by
    have := ho.1; dsimp only at this; lia
  obtain ⟨yMin, _, hRepMin, hModMin⟩ := rmqPreprocCode_spec false (n := 6) (w := 10) (aBase := 0)
    (wb := 10) (A := A) (by lia) hfit hfitA hdisj
    (x := x₀) (by decide) (by decide) (by decide) (fun i hi ↦ by simp [x₀, hi])
  obtain ⟨yMax, _, hRepMax, hModMax⟩ := rmqPreprocCode_spec true (n := 6) (w := 10) (aBase := 0)
    (wb := 10) (A := A) (by lia) hfit hfitA hdisj
    (x := x₀) (by decide) (by decide) (by decide) (fun i hi ↦ by simp [x₀, hi])
  have hmemMinA : ∀ i < 6, yMin.mem (0 + i) = A i := fun i hi ↦ by
    rw [hModMin (0 + i) (by rw [Block.mem_footprint]; exact hdisj i hi)]; simp [x₀, hi]
  have hmemMaxA : ∀ i < 6, yMax.mem (0 + i) = A i := fun i hi ↦ by
    rw [hModMax (0 + i) (by rw [Block.mem_footprint]; exact hdisj i hi)]; simp [x₀, hi]
  let qInitMin : Data 20 :=
    { regs := fun r ↦ if r = qA then 0 else if r = qN then 6 else if r = qWb then 10
        else if r = qL then 1 else if r = qR then 5 else 0
      mem := yMin.mem }
  let qInitMax : Data 20 :=
    { regs := fun r ↦ if r = qA then 0 else if r = qN then 6 else if r = qWb then 10
        else if r = qL then 1 else if r = qR then 5 else 0
      mem := yMax.mem }
  obtain ⟨qMin, iMin, hqMin, _, _, _, _, _, _, hqMin_out, hMin1, hMin2, hMinOpt⟩ :=
    rmqQueryCode_spec false (n := 6) (w := 10) (aBase := 0) (wb := 10) (l := 1) (r := 5)
      (by lia) hfit hfitA (by lia) (by lia) (x := qInitMin) hRepMin hmemMinA
      (by simp [qInitMin]) (by simp [qInitMin]) (by simp [qInitMin])
      (by simp [qInitMin]) (by simp [qInitMin])
  obtain ⟨qMax, iMax, hqMax, _, _, _, _, _, _, hqMax_out, hMax1, hMax2, hMaxOpt⟩ :=
    rmqQueryCode_spec true (n := 6) (w := 10) (aBase := 0) (wb := 10) (l := 1) (r := 5)
      (by lia) hfit hfitA (by lia) (by lia) (x := qInitMax) hRepMax hmemMaxA
      (by simp [qInitMax]) (by simp [qInitMax]) (by simp [qInitMax])
      (by simp [qInitMax]) (by simp [qInitMax])
  have hiMin : iMin = 3 := by
    have h := hMinOpt 3 (by omega) (by omega)
    change A iMin ≤ A 3 at h
    interval_cases iMin <;> simp [A] at h ⊢
  have hiMax : iMax = 4 := by
    have h := hMaxOpt 4 (by omega) (by omega)
    change A 4 ≤ A iMax at h
    interval_cases iMax <;> simp [A] at h ⊢
  exact ⟨yMin.mem, yMax.mem, hRepMin, hRepMax,
    ⟨qMin, iMin, hqMin, hiMin, hqMin_out⟩,
    ⟨qMax, iMax, hqMax, hiMax, hqMax_out⟩⟩

end Papers.arxiv_2607_01007
