module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danny Hermelin, Dvir Shabtay, "Fast
   Makespan Minimization via Short ILPs", arXiv:2602.06514, https://arxiv.org/abs/2602.06514.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_06514/README.md.
-/

public import Papers.arxiv_2602_06514.R2WordRAMAdd
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Reverse `dpRem` and Full Decision Subroutine for `R2 || C_max`

This module completes Stage 4 (`decideCode`) of the unconditional `Cslib.WordRAM` solver for
Corollary 1 (`main.tex:510-512`) on top of `R2WordRAMAdd`:

* `dpRemRunCode` / `dpRemRun_exec`: computes `dpRemInf (2 P³ + 1) (remItems P ts C)` on
  `[remBase, remBase + 2 P²]` in `O((P + 1)^4)` instructions using sentinel arithmetic.
* `combineCode` / `combine_exec`: scans `w = 0..2 P²` in `O((P + 1)^2)` instructions, setting
  `rOk = 1` iff `dpDecide P ts (∑ p₂) zeroVal C` holds.
* `decideCode` / `decide_exec`: composes Stages 4a–4d to decide `optMakespanR2 inst.p₁ inst.p₂ ≤ C`
  in `≤ 220 * (P + 1)^4 + 300` Word-RAM instructions.
-/

public section

namespace Papers.arxiv_2602_06514

open Finset Cslib.WordRAM

/-! ## Stage 4c: Reverse Weight-Capped `dpRemInf` Table (`dpRemRunCode`) -/

/-- Single in-place reverse inner loop step of `dpRemInfStep` at `w = B - j`. -/
def dpRemPassBody : Code .standard 36 := ram[
  rW ← rB - rJ;
  rT1 ← rW - rA;
  rAddr ← rRemB + rT1; rT2 ← *rAddr;
  rT2 ← rT2 + rBv;
  rAddr ← rRemB + rW; rT3 ← *rAddr;
  if rT2 < rT3 then [ *rAddr ← rT2 ] else [ rT1 ← #0 ];
  rJ ← rJ + rOne
]

/-- Single full 0-1 min-knapsack pass updating `dpRem[0..B]` by `dpRemInfStep rA rBv`. -/
def dpRemPassCode : Code .standard 36 := ram[
  rJ ← #0;
  rT1 ← rB - rA;
  rStop ← rT1 + rOne;
  while rJ < rStop do [ ⟪dpRemPassBody⟫ ]
]

/-- Repeat `dpRemPassCode` `rCnt` times, decrementing `rCnt` down to `0`. -/
def dpRemRepeatCode : Code .standard 36 := ram[
  rOk ← #0;
  while rOk < rCnt do [
    ⟪dpRemPassCode⟫;
    rCnt ← rCnt - rOne
  ]
]

/-- Initialize `dpRem[0] = 0` and `dpRem[1..B] = INF`. -/
def initRemCode : Code .standard 36 := ram[
  rT1 ← #0;
  *rRemB ← rT1;
  rI ← #1;
  rStop ← rB + rOne;
  while rI < rStop do [
    rAddr ← rRemB + rI; *rAddr ← rINF;
    rI ← rI + rOne
  ]
]

/-- Setup prefix of `dpRemOuterBody`: scan `idx = K - 1 - i`, cap `g[idx]` by `2 P - used[a]`,
and update `used[a]`. -/
def dpRemSetupCode : Code .standard 36 := ram[
  rT1 ← rK - rOne;
  rW ← rT1 - rI;
  rAddr ← rAB + rW; rA ← *rAddr;
  rAddr ← rBB + rW; rBv ← *rAddr;
  rAddr ← rGB + rW; rCnt ← *rAddr;
  rAddr ← rUsedB + rA; rT2 ← *rAddr;
  rT3 ← rTwo * rP;
  rT3 ← rT3 - rT2;
  if rCnt < rT3 then [ rT1 ← #0 ] else [ rCnt ← rT3 ];
  rT2 ← rT2 + rCnt;
  *rAddr ← rT2
]

/-- Outer loop body of Stage 4c: scan `idx = K - 1 - i` in reverse, cap `g[idx]`, run `dpRem`. -/
def dpRemOuterBody : Code .standard 36 := ram[
  ⟪dpRemSetupCode⟫;
  ⟪dpRemRepeatCode⟫;
  rI ← rI + rOne
]

/-- Stage 4c: build `dpRem[0..B]` matching `dpRemInf (2 P³ + 1) (remItems P ts C)`. -/
def dpRemRunCode : Code .standard 36 := ram[
  ⟪zeroUsedCode⟫;
  ⟪initRemCode⟫;
  rI ← #0;
  while rI < rK do [ ⟪dpRemOuterBody⟫ ]
]

private lemma dpRemPass_exec {w a b : ℕ} (inst : R2Instance) (hw : logWidth 8 (sizeR2 inst) ≤ w)
    (hP : 1 ≤ pMaxR2 inst.p₁ inst.p₂)
    (ha1 : 1 ≤ a) (haP : a ≤ pMaxR2 inst.p₁ inst.p₂) (hbP : b ≤ pMaxR2 inst.p₁ inst.p₂)
    (f : ℕ → ℕ) (hf_le : ∀ u ≤ 2 * pMaxR2 inst.p₁ inst.p₂ * pMaxR2 inst.p₁ inst.p₂,
      f u ≤ 2 * pMaxR2 inst.p₁ inst.p₂ * pMaxR2 inst.p₁ inst.p₂ * pMaxR2 inst.p₁ inst.p₂ + 1)
    (x : Data 36) (hL : HasLayout inst x)
    (hA : x.regs rA = a) (hB : x.regs rBv = b)
    (hmem : ∀ u ≤ 2 * pMaxR2 inst.p₁ inst.p₂ * pMaxR2 inst.p₁ inst.p₂,
      x.mem (remBase inst.n (pMaxR2 inst.p₁ inst.p₂) + u) = f u) :
    let P := pMaxR2 inst.p₁ inst.p₂
    let B := 2 * P * P
    ∃ y, ExecWithin w dpRemPassCode x y (14 * B + 20) ∧
      PreservesLow x y ∧
      y.regs rOk = x.regs rOk ∧ y.regs rWg = x.regs rWg ∧ y.regs rVg = x.regs rVg ∧
      y.regs rI = x.regs rI ∧ y.regs rA = a ∧ y.regs rBv = b ∧ y.regs rCnt = x.regs rCnt ∧
      (∀ addr < remBase inst.n P, y.mem addr = x.mem addr) ∧
      (∀ u ≤ B, y.mem (remBase inst.n P + u) = dpRemInfStep a b f u) := by
  dsimp only
  set P := pMaxR2 inst.p₁ inst.p₂
  set B := 2 * P * P
  have ha_le_B : a ≤ B := by dsimp only [B]; nlinarith
  have hPP : B = 2 * (P * P) := by dsimp [B]; ring
  have hPPP : 2 * P * P * P = 2 * (P * (P * P)) := by ring
  rw [sizeR2_eq] at hw
  have hF := fits_valBound hw
  obtain ⟨_, _, _, _, _, _, _, hFrem⟩ := fits_blocks hw
  let Inv (k : ℕ) (d : Data 36) : Prop :=
    PreservesLow x d ∧
    d.regs rOk = x.regs rOk ∧ d.regs rWg = x.regs rWg ∧ d.regs rVg = x.regs rVg ∧
    d.regs rI = x.regs rI ∧ d.regs rA = a ∧ d.regs rBv = b ∧ d.regs rCnt = x.regs rCnt ∧
    d.regs rStop = B - a + 1 ∧
    (∀ addr < remBase inst.n P, d.mem addr = x.mem addr) ∧
    (∀ u, B - k < u → u ≤ B → d.mem (remBase inst.n P + u) = dpRemInfStep a b f u) ∧
    (∀ u, u ≤ B - k → d.mem (remBase inst.n P + u) = f u)
  have hbody : ∀ d, Inv (d.regs rJ) d → d.regs rJ < B - a + 1 →
      ∃ z, ExecWithin w dpRemPassBody d z 12 ∧ Inv (d.regs rJ + 1) z ∧
        z.regs rJ = d.regs rJ + 1 := by
    intro d hInv hk
    obtain ⟨hPL, hOk, hWg, hVg, hI, hAd, hBd, hCnt, hSt, hfr, hhi, hlo⟩ := hInv
    set j := d.regs rJ
    have hj_def : d.regs rJ = j := rfl
    have hdL : HasLayout inst d := hPL.hasLayout hL
    have hdB : d.regs rB = B := hdL.B_eq
    have hdRemB : d.regs rRemB = remBase inst.n P := hdL.remB_eq
    have hwa : a ≤ B - j := by omega
    have hwa_lt : B - j - a ≤ B - j := by omega
    have hread1 : d.mem (remBase inst.n P + (B - j - a)) = f (B - j - a) := hlo _ hwa_lt
    have hread2 : d.mem (remBase inst.n P + (B - j)) = f (B - j) := hlo _ le_rfl
    have hf1_le : f (B - j - a) ≤ 2 * (P * (P * P)) + 1 := hPPP ▸ hf_le _ (by omega)
    refine WP.exists_execWithin ?_
    unfold dpRemPassBody
    wram_exec * [hdL.one_eq, hdB, hdRemB, hAd, hBd, hj_def, hread1, hread2]
    · -- Branch 1: `f (B - j - a) + b < f (B - j)` (overwrite `dpRem[B - j]`)
      refine ⟨⟨?_, by wram_simp * [hOk], by wram_simp * [hWg], by wram_simp * [hVg],
        by wram_simp * [hI], by wram_simp * [hAd], by wram_simp * [hBd],
        by wram_simp * [hCnt], by wram_simp * [hSt], ?_, ?_, ?_⟩, by wram_simp *⟩
      · repeat (first | exact hPL | apply PreservesLow.write_mem_right |
          apply PreservesLow.set_gt_right _ (by decide))
      · intro addr haddr
        simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne (by omega)]
        exact hfr addr haddr
      · intro u hu_lo hu_hi
        simp only [Data.set_mem, Data.write_mem]
        by_cases hu_eq : u = B - j
        · subst hu_eq
          rw [Function.update_self, dpRemInfStep_eq]
          simp only [hwa, ↓reduceIte]; omega
        · rw [Function.update_of_ne (by omega)]
          exact hhi u (by omega) hu_hi
      · intro u hu
        simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne (by omega)]
        exact hlo u (by omega)
    · -- Branch 2: `f (B - j) ≤ f (B - j - a) + b` (no write)
      refine ⟨⟨?_, by wram_simp * [hOk], by wram_simp * [hWg], by wram_simp * [hVg],
        by wram_simp * [hI], by wram_simp * [hAd], by wram_simp * [hBd],
        by wram_simp * [hCnt], by wram_simp * [hSt], ?_, ?_, ?_⟩, by wram_simp *⟩
      · repeat (first | exact hPL | apply PreservesLow.set_gt_right _ (by decide))
      · exact hfr
      · intro u hu_lo hu_hi
        simp only [Data.set_mem]
        by_cases hu_eq : u = B - j
        · subst hu_eq
          rw [hlo _ le_rfl, dpRemInfStep_eq]
          simp only [hwa, ↓reduceIte]; omega
        · exact hhi u (by omega) hu_hi
      · intro u hu; exact hlo u (by omega)
  refine WP.exists_execWithin ?_
  unfold dpRemPassCode
  wram_exec * [hL.one_eq, show x.regs rB = B from hL.B_eq, hA]
  let d₀ := ((x.set rJ 0).set rT1 (B - a)).set rStop (B - a + 1)
  have hd0_J : d₀.regs rJ = 0 := by dsimp only [d₀]; wram_simp *
  have hPL₀ : PreservesLow x d₀ := by
    dsimp only [d₀]
    repeat (first | exact PreservesLow.refl _ | apply PreservesLow.set_gt_right _ (by decide))
  have hinit : Inv 0 d₀ :=
    ⟨hPL₀, by wram_simp *, by wram_simp *, by wram_simp *, by wram_simp *,
      by wram_simp * [hA], by wram_simp * [hB], by wram_simp *, by wram_simp *,
      fun _ _ => rfl, fun _ h1 h2 => by omega, fun u hu => hmem u (by omega)⟩
  obtain ⟨y, hyExec, hyInv, _⟩ :=
    ExecWithin.loop_count Inv (fun _ h => h.2.2.2.2.2.2.2.2.1) hbody
      (by rw [hd0_J]; omega) (by rw [hd0_J]; exact hinit)
  refine WP.of_execWithin hyExec ?_
  obtain ⟨hPL, hOk, hWg, hVg, hI, hAd, hBd, hCnt, _, hfr, hhi, hlo⟩ := hyInv
  rw [hd0_J, Nat.sub_zero] at *
  refine ⟨by omega, hPL, hOk, hWg, hVg, hI, hAd, hBd, hCnt, hfr, fun u hu => ?_⟩
  by_cases hua : a ≤ u
  · exact hhi u (by omega) hu
  · rw [dpRemInfStep_eq]; simp only [hua, ↓reduceIte]; exact hlo u (by omega)

private lemma dpRemRepeat_exec {w a b k : ℕ} (inst : R2Instance) (hw : logWidth 8 (sizeR2 inst) ≤ w)
    (hP : 1 ≤ pMaxR2 inst.p₁ inst.p₂)
    (ha1 : 1 ≤ a) (haP : a ≤ pMaxR2 inst.p₁ inst.p₂) (hbP : b ≤ pMaxR2 inst.p₁ inst.p₂)
    (hk_le : k ≤ 2 * pMaxR2 inst.p₁ inst.p₂)
    (items : List (ℕ × ℕ))
    (hsum_lt : ((items ++ List.replicate k (a, b)).map Prod.snd).sum <
      2 * pMaxR2 inst.p₁ inst.p₂ * pMaxR2 inst.p₁ inst.p₂ * pMaxR2 inst.p₁ inst.p₂ + 1)
    (x : Data 36) (hL : HasLayout inst x)
    (hA : x.regs rA = a) (hB : x.regs rBv = b) (hCnt : x.regs rCnt = k)
    (hmem : HoldsRemDP inst.n (pMaxR2 inst.p₁ inst.p₂) items x.mem) :
    let P := pMaxR2 inst.p₁ inst.p₂
    let B := 2 * P * P
    ∃ y, ExecWithin w dpRemRepeatCode x y (k * (14 * B + 23) + 4) ∧
      PreservesLow x y ∧
      y.regs rWg = x.regs rWg ∧ y.regs rVg = x.regs rVg ∧ y.regs rI = x.regs rI ∧
      (∀ addr < remBase inst.n P, y.mem addr = x.mem addr) ∧
      HoldsRemDP inst.n P (items ++ List.replicate k (a, b)) y.mem := by
  dsimp only
  set P := pMaxR2 inst.p₁ inst.p₂
  set B := 2 * P * P
  set INF := 2 * P * P * P + 1
  rw [sizeR2_eq] at hw
  have hF := fits_valBound hw
  let Inv (d : Data 36) : Prop :=
    PreservesLow x d ∧ d.regs rOk = 0 ∧ d.regs rCnt ≤ k ∧
    d.regs rWg = x.regs rWg ∧ d.regs rVg = x.regs rVg ∧
    d.regs rI = x.regs rI ∧ d.regs rA = a ∧ d.regs rBv = b ∧
    (∀ addr < remBase inst.n P, d.mem addr = x.mem addr) ∧
    HoldsRemDP inst.n P (items ++ List.replicate (k - d.regs rCnt) (a, b)) d.mem
  have hbody : ∀ d, Inv d → (Cond.lt rOk rCnt).Holds d →
      ∃ z, ExecWithin w (ram[ ⟪dpRemPassCode⟫; rCnt ← rCnt - rOne ]) d z (14 * B + 21) ∧
        Inv z ∧ z.regs rCnt < d.regs rCnt := by
    intro d hInv hc
    obtain ⟨hPL, hOk, hle, hWg, hVg, hI, hAd, hBd, hfr, hdp⟩ := hInv
    have hpos_c : 0 < d.regs rCnt := by simp only [Cond.holds_lt, hOk] at hc; exact hc
    set done := k - d.regs rCnt
    have hsum_cur : ((items ++ List.replicate done (a, b)).map Prod.snd).sum < INF := by
      dsimp only [INF, B] at hsum_lt ⊢
      simp only [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
        smul_eq_mul] at hsum_lt ⊢
      have : done * b ≤ k * b := Nat.mul_le_mul_right b (by omega)
      omega
    have hf_le : ∀ u ≤ B, dpRemInf INF (items ++ List.replicate done (a, b)) u ≤ INF :=
      fun u _ => (dpRemInf_spec INF _ hsum_cur).1 u
    refine WP.exists_execWithin ?_
    wram_call (dpRemPass_exec inst (by rwa [sizeR2_eq]) hP ha1 haP hbP
        (dpRemInf INF (items ++ List.replicate done (a, b))) hf_le d (hPL.hasLayout hL) hAd hBd hdp)
      with u ⟨huPL, huOk, huWg, huVg, huI, huA, huB, huCnt, hufr, hudp⟩
    wram_exec * [(huPL.hasLayout (hPL.hasLayout hL)).one_eq, huCnt]
    refine ⟨by dsimp only [B, P] at *; omega, ⟨hPL.trans (huPL.set_gt_right (by decide) _),
      by wram_simp * [huOk, hOk], by wram_simp *; omega,
      by wram_simp * [huWg, hWg], by wram_simp * [huVg, hVg],
      by wram_simp * [huI, hI], by wram_simp * [huA], by wram_simp * [huB],
      fun addr ha => (hufr addr ha).trans (hfr addr ha), ?_⟩,
      by wram_simp *; omega⟩
    intro u' hu'
    wram_simp *
    have hsub : k - (d.regs rCnt - 1) = done + 1 := by omega
    rw [hsub, List.replicate_succ', ← List.append_assoc, dpRemInf_append_singleton]
    exact hudp u' hu'
  refine WP.exists_execWithin ?_
  unfold dpRemRepeatCode
  wram_exec *
  let d₀ := x.set rOk 0
  have hd0_cnt : d₀.regs rCnt = k := by dsimp only [d₀]; wram_simp * [hCnt]
  have hinit : Inv d₀ :=
    ⟨PreservesLow.set_gt (by decide) 0, by simp [d₀], by rw [hd0_cnt],
      by wram_simp *, by wram_simp *, by wram_simp *, by wram_simp * [hA],
      by wram_simp * [hB], fun _ _ => rfl, by rw [hd0_cnt, Nat.sub_self]; simpa [d₀] using hmem⟩
  obtain ⟨y, hyExec, hyInv, hstop⟩ :=
    ExecWithin.loop_invariant Inv (fun d => d.regs rCnt) hbody hinit
  refine WP.of_execWithin hyExec ?_
  obtain ⟨hPL, hOk, _, hWg, hVg, hI, _, _, hfr, hdp⟩ := hyInv
  have hcnt0 : y.regs rCnt = 0 := by simp only [Cond.holds_lt, hOk] at hstop; omega
  rw [hd0_cnt] at *
  have h23 : 14 * B + 21 + 2 = 14 * B + 23 := by omega
  rw [h23]
  refine ⟨by omega, hPL, hWg, hVg, hI, hfr, ?_⟩
  simpa [hcnt0] using hdp

private lemma initRem_exec {w : ℕ} (inst : R2Instance) (hw : logWidth 8 (sizeR2 inst) ≤ w)
    (x : Data 36) (hL : HasLayout inst x) :
    let P := pMaxR2 inst.p₁ inst.p₂
    let B := 2 * P * P
    ∃ y, ExecWithin w initRemCode x y (7 * (B + 1) + 6) ∧
      PreservesLow x y ∧
      y.regs rWg = x.regs rWg ∧ y.regs rVg = x.regs rVg ∧
      (∀ addr < remBase inst.n P, y.mem addr = x.mem addr) ∧
      HoldsRemDP inst.n P [] y.mem := by
  dsimp only
  set P := pMaxR2 inst.p₁ inst.p₂
  set B := 2 * P * P
  set INF := 2 * P * P * P + 1
  have hPP : B = 2 * (P * P) := by dsimp [B]; ring
  rw [sizeR2_eq] at hw
  have hF := fits_valBound hw
  obtain ⟨_, _, _, _, _, _, _, hFrem⟩ := fits_blocks hw
  let Inv (k : ℕ) (d : Data 36) : Prop :=
    PreservesLow x d ∧ d.regs rWg = x.regs rWg ∧ d.regs rVg = x.regs rVg ∧
    d.regs rStop = B + 1 ∧ 1 ≤ k ∧
    (∀ addr < remBase inst.n P, d.mem addr = x.mem addr) ∧
    d.mem (remBase inst.n P) = 0 ∧
    (∀ u, 1 ≤ u → u < k → d.mem (remBase inst.n P + u) = INF)
  have hbody : ∀ d, Inv (d.regs rI) d → d.regs rI < B + 1 →
      ∃ z, ExecWithin w (ram[ rAddr ← rRemB + rI; *rAddr ← rINF; rI ← rI + rOne ]) d z 5 ∧
        Inv (d.regs rI + 1) z ∧ z.regs rI = d.regs rI + 1 := by
    intro d hInv hk
    obtain ⟨hPL, hWg, hVg, hSt, hk1, hfr, hz0, hinf⟩ := hInv
    have hdL := hPL.hasLayout hL
    have hdRB : d.regs rRemB = remBase inst.n P := hdL.remB_eq
    have hdINF : d.regs rINF = INF := hdL.INF_eq
    refine WP.exists_execWithin ?_
    wram_exec * [hdL.one_eq, hdRB, hdINF]
    refine ⟨⟨?_, by wram_simp * [hWg], by wram_simp * [hVg], by wram_simp * [hSt],
      by omega, ?_, ?_, ?_⟩, by wram_simp *⟩
    · repeat (first | exact hPL | apply PreservesLow.write_mem_right |
        apply PreservesLow.set_gt_right _ (by decide))
    · intro addr ha
      simp only [Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega)]
      exact hfr addr ha
    · simp only [Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega)]
      exact hz0
    · intro u hu1 hu
      simp only [Data.set_mem, Data.write_mem]
      by_cases hEq : u = d.regs rI
      · subst hEq; rw [Function.update_self]
      · rw [Function.update_of_ne (by omega)]; exact hinf u hu1 (by omega)
  refine WP.exists_execWithin ?_
  unfold initRemCode
  wram_exec * [hL.one_eq, show x.regs rB = B from hL.B_eq,
    show x.regs rRemB = remBase inst.n P from hL.remB_eq]
  let d₀ := (((x.set rT1 0).write (remBase inst.n P) 0).set rI 1).set rStop (B + 1)
  have hd0_I : d₀.regs rI = 1 := by dsimp only [d₀]; wram_simp *
  have hPL₀ : PreservesLow x d₀ := by
    dsimp only [d₀]
    repeat (first | exact PreservesLow.refl _ | apply PreservesLow.write_mem_right |
      apply PreservesLow.set_gt_right _ (by decide))
  have hinit : Inv 1 d₀ :=
    ⟨hPL₀, by wram_simp *, by wram_simp *, by wram_simp *, le_rfl,
      fun addr ha => by
        simp only [d₀, Data.set_mem, Data.write_mem]; rw [Function.update_of_ne (by omega)],
      by simp only [d₀, Data.set_mem, Data.write_mem, Function.update_self],
      fun _ h1 h2 => by omega⟩
  obtain ⟨y, hyExec, hyInv, _⟩ :=
    ExecWithin.loop_count Inv (fun _ h => h.2.2.2.1) hbody
      (by rw [hd0_I]; omega) (by rw [hd0_I]; exact hinit)
  refine WP.of_execWithin hyExec ?_
  obtain ⟨hPL, hWg, hVg, _, _, hfr, hz0, hinf⟩ := hyInv
  rw [hd0_I] at *
  refine ⟨by omega, hPL, hWg, hVg, hfr, fun u hu => ?_⟩
  rw [dpRemInf_nil]
  by_cases hu0 : u = 0
  · subst hu0; simpa using hz0
  · simp only [hu0, ↓reduceIte]; exact hinf u (by omega) (by omega)

private lemma dpRemSetup_exec {w i a b g used : ℕ} (inst : R2Instance)
    (hw : logWidth 8 (sizeR2 inst) ≤ w) (d : Data 36) (hdL : HasLayout inst d)
    (hi : i < pMaxR2 inst.p₁ inst.p₂ * (pMaxR2 inst.p₁ inst.p₂ + 1))
    (haP : a ≤ pMaxR2 inst.p₁ inst.p₂) (hused_le : used ≤ 2 * pMaxR2 inst.p₁ inst.p₂)
    (hi_reg : d.regs rI = i)
    (ha_m : d.mem (aBase inst.n (pMaxR2 inst.p₁ inst.p₂) +
      (pMaxR2 inst.p₁ inst.p₂ * (pMaxR2 inst.p₁ inst.p₂ + 1) - 1 - i)) = a)
    (hb_m : d.mem (bBase inst.n (pMaxR2 inst.p₁ inst.p₂) +
      (pMaxR2 inst.p₁ inst.p₂ * (pMaxR2 inst.p₁ inst.p₂ + 1) - 1 - i)) = b)
    (hg_m : d.mem (gBase inst.n (pMaxR2 inst.p₁ inst.p₂) +
      (pMaxR2 inst.p₁ inst.p₂ * (pMaxR2 inst.p₁ inst.p₂ + 1) - 1 - i)) = g)
    (hu_m : d.mem (usedBase inst.n (pMaxR2 inst.p₁ inst.p₂) + a) = used) :
    let P := pMaxR2 inst.p₁ inst.p₂
    let take := min g (2 * P - used)
    ∃ u, ExecWithin w dpRemSetupCode d u 20 ∧
      PreservesLow d u ∧
      u.regs rWg = d.regs rWg ∧ u.regs rVg = d.regs rVg ∧ u.regs rI = i ∧
      u.regs rA = a ∧ u.regs rBv = b ∧ u.regs rCnt = take ∧
      u.mem = Function.update d.mem (usedBase inst.n P + a) (used + take) := by
  dsimp only
  set P := pMaxR2 inst.p₁ inst.p₂
  set K := P * (P + 1)
  set take := min g (2 * P - used)
  rw [sizeR2_eq] at hw
  have hF := fits_valBound hw
  obtain ⟨_, hFa, hFb, _, hFg, hFu, _, _⟩ := fits_blocks hw
  have hK_exp : K = P * P + P := by dsimp [K]; ring
  have hdK : d.regs rK = K := hdL.K_eq
  have hdAB : d.regs rAB = aBase inst.n P := hdL.aB_eq
  have hdBB : d.regs rBB = bBase inst.n P := hdL.bB_eq
  have hdGB : d.regs rGB = gBase inst.n P := hdL.gB_eq
  have hdUB : d.regs rUsedB = usedBase inst.n P := hdL.usedB_eq
  have hdP : d.regs rP = P := hdL.P_eq
  refine WP.exists_execWithin ?_
  unfold dpRemSetupCode
  wram_exec * [hdL.one_eq, hdL.two_eq, hdK, hdP, hdAB, hdBB, hdGB, hdUB, hi_reg,
    ha_m, hb_m, hg_m, hu_m]
  · refine ⟨?_, by wram_simp *, by wram_simp *, by wram_simp * [hi_reg],
      by wram_simp *, by wram_simp *, by wram_simp *; dsimp only [take]; omega, ?_⟩
    · repeat (first | exact PreservesLow.refl _ | apply PreservesLow.write_mem_right |
        apply PreservesLow.set_gt_right _ (by decide))
    · simp only [Data.set_mem, Data.write_mem]
      congr 1; dsimp only [take]; omega
  · refine ⟨?_, by wram_simp *, by wram_simp *, by wram_simp * [hi_reg],
      by wram_simp *, by wram_simp *, by wram_simp *; dsimp only [take]; omega, ?_⟩
    · repeat (first | exact PreservesLow.refl _ | apply PreservesLow.write_mem_right |
        apply PreservesLow.set_gt_right _ (by decide))
    · simp only [Data.set_mem, Data.write_mem]
      congr 1; dsimp only [take]; omega

theorem dpRemRun_exec {w C : ℕ} (inst : R2Instance) (hw : logWidth 8 (sizeR2 inst) ≤ w)
    (hP : 1 ≤ pMaxR2 inst.p₁ inst.p₂)
    {ts : List JobType} (hvalid : ValidTypeList inst.p₁ inst.p₂ (pMaxR2 inst.p₁ inst.p₂) ts)
    (x : Data 36) (hL : HasLayout inst x)
    (hT : HoldsTypes inst.n (pMaxR2 inst.p₁ inst.p₂) ts x.mem)
    (hG : HoldsGreedy inst.n (pMaxR2 inst.p₁ inst.p₂) C ts x.mem)
    (hAdd : HoldsAddDP inst.n (pMaxR2 inst.p₁ inst.p₂)
      (addItems (pMaxR2 inst.p₁ inst.p₂) ts C) x.mem) :
    let P := pMaxR2 inst.p₁ inst.p₂
    ∃ y, ExecWithin w dpRemRunCode x y (70 * (P + 1) ^ 4 + 100) ∧
      PreservesLow x y ∧
      y.regs rWg = x.regs rWg ∧ y.regs rVg = x.regs rVg ∧
      (∀ addr < usedBase inst.n P, y.mem addr = x.mem addr) ∧
      HoldsAddDP inst.n P (addItems P ts C) y.mem ∧
      HoldsRemDP inst.n P (remItems P ts C) y.mem := by
  dsimp only
  set P := pMaxR2 inst.p₁ inst.p₂
  set K := P * (P + 1)
  set B := 2 * P * P
  set INF := 2 * P * P * P + 1
  set tsR := ts.reverse
  set gR := (greedyList ts C).reverse
  have hK : ts.length = K := hT.len_eq
  have hK_exp : K = P * P + P := by dsimp [K]; ring
  have hKR : tsR.length = K := by simp [tsR, hK]
  have hgR_len : gR.length = tsR.length := by simp [gR, tsR]
  have habR : ∀ t ∈ tsR, 1 ≤ t.a ∧ t.a ≤ P := fun t ht =>
    ⟨(hvalid.type_bounds t (List.mem_reverse.mp ht)).1,
      (hvalid.type_bounds t (List.mem_reverse.mp ht)).2.1⟩
  have htot_cap : (capForwardAux tsR gR (2 * P) (fun _ => 0)).sum ≤ B := by
    have h := sum_capForwardAux_le tsR gR (2 * P) habR; dsimp only [B]; nlinarith
  have htot_val : ((remItems P ts C).map Prod.snd).sum < INF :=
    remItems_val_sum_lt ts C hvalid.type_bounds
  rw [sizeR2_eq] at hw
  have hF := fits_valBound hw
  obtain ⟨_, hFa, hFb, _, hFg, hFu, _, _⟩ := fits_blocks hw
  refine WP.exists_execWithin ?_
  unfold dpRemRunCode
  wram_call (zeroUsed_exec inst (by rwa [sizeR2_eq]) x hL)
    with u₁ ⟨hu1PL, hu1Wg, hu1Vg, hu1fr, hu1z⟩
  wram_call (initRem_exec inst (by rwa [sizeR2_eq]) u₁ (hu1PL.hasLayout hL))
    with u₂ ⟨hu2PL, hu2Wg, hu2Vg, hu2fr, hu2dp⟩
  have hu2_lo : ∀ addr < usedBase inst.n P, u₂.mem addr = x.mem addr := fun addr ha => by
    have hlt_r : addr < remBase inst.n P := lt_of_lt_of_le ha (usedBase_le_remBase inst.n P)
    rw [hu2fr addr hlt_r, hu1fr addr (Or.inl ha)]
  have hu2_add : HoldsAddDP inst.n P (addItems P ts C) u₂.mem :=
    holdsAddDP_of_mem_eq_lt_remBase (holdsAddDP_of_mem_eq_lt_remBase hAdd
      fun a ha1 _ => hu1fr a (Or.inr ha1)) (fun a _ ha2 => hu2fr a ha2)
  have hu2_used : ∀ a ≤ P, u₂.mem (usedBase inst.n P + a) = 0 := fun a ha => by
    rw [hu2fr _ (usedBase_add_lt_remBase ha)]; exact hu1z a ha
  wram_exec *
  let prefUsed (i : ℕ) : ℕ → ℕ :=
    capStepUsed (tsR.take i) (gR.take i) (2 * P) (fun _ => 0)
  let prefCap (i : ℕ) : List ℕ :=
    capForwardAux (tsR.take i) (gR.take i) (2 * P) (fun _ => 0)
  let prefItems (i : ℕ) : List (ℕ × ℕ) := expandCap (tsR.take i) (prefCap i)
  let remSum (i : ℕ) : ℕ :=
    (capForwardAux (tsR.drop i) (gR.drop i) (2 * P) (prefUsed i)).sum
  let Inv (d : Data 36) : Prop :=
    PreservesLow x d ∧ d.regs rWg = x.regs rWg ∧ d.regs rVg = x.regs rVg ∧
    d.regs rI ≤ K ∧
    (∀ addr < usedBase inst.n P, d.mem addr = x.mem addr) ∧
    HoldsAddDP inst.n P (addItems P ts C) d.mem ∧
    (∀ a ≤ P, d.mem (usedBase inst.n P + a) = prefUsed (d.regs rI) a) ∧
    HoldsRemDP inst.n P (prefItems (d.regs rI)) d.mem
  let pot (d : Data 36) : ℕ :=
    (K - d.regs rI) * 32 + remSum (d.regs rI) * (14 * B + 23)
  have hbody : ∀ d, Inv d → (Cond.lt rI rK).Holds d →
      ∃ z T, ExecWithin w dpRemOuterBody d z T ∧ Inv z ∧ T + 2 + pot z ≤ pot d := by
    intro d hInv hc
    obtain ⟨hPL, hWg, hVg, hi_le, hfr, hAdd_d, hused_m, hdp⟩ := hInv
    have hdL := hPL.hasLayout hL
    have hi : d.regs rI < K := by simpa only [Cond.holds_lt, hdL.K_eq] using hc
    set i := d.regs rI
    have hi_def : d.regs rI = i := rfl
    have hi_lt : i < tsR.length := hKR.symm ▸ hi
    set revIdx := K - 1 - i
    have hrev_lt : revIdx < ts.length := by omega
    have htsR_i : tsR[i] = ts[revIdx] := by
      dsimp only [tsR]; rw [List.getElem_reverse]; congr 1; omega
    have hT_d : HoldsTypes inst.n P ts d.mem :=
      holdsTypes_of_mem_eq_lt_gBase hT fun a ha =>
        hfr a (lt_of_lt_of_le ha (gBase_le_usedBase inst.n P))
    have hG_d : HoldsGreedy inst.n P C ts d.mem :=
      holdsGreedy_of_mem_eq_lt_usedBase hK hG hfr
    have ha_m : d.mem (aBase inst.n P + revIdx) = tsR[i].a := by
      rw [htsR_i]; exact hT_d.a_eq revIdx hrev_lt
    have hb_m : d.mem (bBase inst.n P + revIdx) = tsR[i].b := by
      rw [htsR_i]; exact hT_d.b_eq revIdx hrev_lt
    have hg_m : d.mem (gBase inst.n P + revIdx) = greedyVec ts C ⟨revIdx, hrev_lt⟩ :=
      hG_d revIdx hrev_lt
    have htb : 1 ≤ tsR[i].a ∧ tsR[i].a ≤ P ∧ tsR[i].b ≤ P :=
      hvalid.type_bounds tsR[i] (List.mem_reverse.mp (List.getElem_mem hi_lt))
    have hu_m : d.mem (usedBase inst.n P + tsR[i].a) = prefUsed i tsR[i].a :=
      hused_m tsR[i].a htb.2.1
    have hused_le : prefUsed i tsR[i].a ≤ 2 * P :=
      capStepUsed_le _ _ (2 * P) (fun _ => 0) (fun _ => Nat.zero_le _) tsR[i].a
    have hgR_i : gR[i]'(by omega) = greedyVec ts C ⟨revIdx, hrev_lt⟩ := by
      dsimp only [gR]
      rw [List.getElem_reverse, greedyList_getElem]
      congr 1; ext; simp [hK, revIdx]
    set gval := greedyVec ts C ⟨revIdx, hrev_lt⟩
    set take := min gval (2 * P - prefUsed i tsR[i].a)
    have hlen_ti : (gR.take i).length = (tsR.take i).length := by
      simp [List.length_take, hgR_len]
    have hnext_used : prefUsed (i + 1) =
        Function.update (prefUsed i) tsR[i].a (prefUsed i tsR[i].a + take) := by
      dsimp only [prefUsed]
      rw [list_take_succ_eq tsR hi_lt, list_take_succ_eq gR (by omega),
        capStepUsed_append _ _ _ _ hlen_ti, hgR_i, capStepUsed_cons, capStepUsed_nil_left]
    have hnext_items :
        prefItems (i + 1) = prefItems i ++ List.replicate take (tsR[i].a, tsR[i].b) := by
      dsimp only [prefItems, prefCap]
      rw [list_take_succ_eq tsR hi_lt, list_take_succ_eq gR (by omega),
        capForwardAux_append _ _ _ _ hlen_ti, hgR_i]
      have hlen_c : (capForwardAux (tsR.take i) (gR.take i) (2 * P) (fun _ => 0)).length =
          (tsR.take i).length := length_capForwardAux _ _ _ _ hlen_ti
      rw [expandCap_append _ _ _ _ hlen_c, capForwardAux_cons, capForwardAux_nil_left,
        expandCap_cons, expandCap_nil_left, List.append_nil]
    have hrem_step : remSum i = take + remSum (i + 1) := by
      dsimp only [remSum]
      have hgR_lt : i < gR.length := by omega
      rw [List.drop_eq_getElem_cons hi_lt, List.drop_eq_getElem_cons hgR_lt, hgR_i,
        capForwardAux_cons, List.sum_cons, hnext_used]
    have hval_lt_next :
        ((prefItems i ++ List.replicate take (tsR[i].a, tsR[i].b)).map Prod.snd).sum < INF := by
      rw [← hnext_items]
      have hsub : List.Sublist (prefItems (i + 1)) (remItems P ts C) := by
        have hlen_ti1 : (gR.take (i + 1)).length = (tsR.take (i + 1)).length := by
          simp [List.length_take, hgR_len]
        have hlen_c1 : (prefCap (i + 1)).length = (tsR.take (i + 1)).length :=
          length_capForwardAux _ _ _ _ hlen_ti1
        have hfull : remItems P ts C =
            prefItems (i + 1) ++ expandCap (tsR.drop (i + 1))
              (capForwardAux (tsR.drop (i + 1)) (gR.drop (i + 1)) (2 * P) (prefUsed (i + 1))) := by
          rw [remItems_eq]
          change expandCap tsR (capForwardAux tsR gR (2 * P) (fun _ => 0)) = _
          conv_lhs =>
            rw [← List.take_append_drop (i + 1) tsR, ← List.take_append_drop (i + 1) gR]
          rw [capForwardAux_append _ _ _ _ hlen_ti1, expandCap_append _ _ _ _ hlen_c1]
        rw [hfull]; exact List.sublist_append_left _ _
      exact lt_of_le_of_lt (sublist_sum_le_nat (hsub.map Prod.snd)) htot_val
    rw [exists_comm]
    refine ⟨take * (14 * B + 23) + 29, WP.exists_execWithin ?_⟩
    unfold dpRemOuterBody
    have htake_le_2P : take ≤ 2 * P := by dsimp only [take]; omega
    wram_call (dpRemSetup_exec inst (by rwa [sizeR2_eq]) d hdL hi htb.2.1 hused_le hi_def
        ha_m hb_m hg_m hu_m) with u ⟨huPL, huWg, huVg, huI, huA, huB, huCnt, humem⟩
    change u.mem = Function.update d.mem (usedBase inst.n P + tsR[i].a)
      (prefUsed i tsR[i].a + take) at humem
    wram_call (dpRemRepeat_exec inst (by rwa [sizeR2_eq]) hP htb.1 htb.2.1 htb.2.2 htake_le_2P
        (prefItems i) hval_lt_next u (huPL.hasLayout hdL) huA huB huCnt (fun u' hu' => by
          rw [humem]
          have hlt_r : usedBase inst.n P + tsR[i].a < remBase inst.n P :=
            usedBase_add_lt_remBase htb.2.1
          dsimp only [P] at hlt_r ⊢
          rw [Function.update_of_ne (by omega)]
          exact hdp u' hu')) with v ⟨hvPL, hvWg, hvVg, hvI, hvfr, hvdp⟩
    have hvL : HasLayout inst v := hvPL.hasLayout (huPL.hasLayout hdL)
    wram_exec * [hvL.one_eq, hvI.trans huI]
    refine ⟨by dsimp only [B, P] at *; omega,
      ⟨hPL.trans (huPL.trans (hvPL.set_gt_right (by decide) _)),
        by wram_simp * [hvWg, huWg, hWg], by wram_simp * [hvVg, huVg, hVg],
        by wram_simp *; omega, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro addr ha
      simp only [Data.set_mem]
      have hlt_r : addr < remBase inst.n P := lt_of_lt_of_le ha (usedBase_le_remBase inst.n P)
      rw [hvfr addr hlt_r, humem, Function.update_of_ne (by omega)]
      exact hfr addr ha
    · intro u' hu'
      simp only [Data.set_mem]
      have hlt_r : addBase inst.n P + u' < remBase inst.n P := addBase_add_lt_remBase hu'
      have hlt_a : usedBase inst.n P + tsR[i].a < addBase inst.n P :=
        usedBase_add_lt_addBase htb.2.1
      rw [hvfr _ hlt_r, humem, Function.update_of_ne (by omega)]
      exact hAdd_d u' hu'
    · intro a haP
      wram_simp *
      have hlt_r : usedBase inst.n P + a < remBase inst.n P := usedBase_add_lt_remBase haP
      rw [hvfr _ hlt_r, humem, hnext_used]
      by_cases hEq : a = tsR[i].a
      · subst hEq; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne hEq]
        exact hused_m a haP
    · wram_simp * [hnext_items]; exact hvdp
    · dsimp only [pot]; wram_simp *
      have hsubK : K - i = (K - (i + 1)) + 1 := by omega
      rw [hrem_step, Nat.add_mul, hsubK, Nat.add_mul]
      omega
  let d₀ := u₂.set rI 0
  have hinit : Inv d₀ :=
    ⟨hu1PL.trans (hu2PL.set_gt_right (by decide) 0),
      by wram_simp * [hu2Wg, hu1Wg], by wram_simp * [hu2Vg, hu1Vg],
      by simp [d₀], hu2_lo, hu2_add,
      fun a ha => by simpa [d₀, prefUsed, capStepUsed_nil_left] using hu2_used a ha,
      by simpa [d₀, prefItems, prefCap, capForwardAux_nil_left, expandCap_nil_left] using hu2dp⟩
  obtain ⟨y, hyExec, hyInv, hstop⟩ :=
    ExecWithin.loop_potential Inv pot hbody hinit
  refine WP.of_execWithin hyExec ?_
  obtain ⟨hPL, hWg, hVg, hi_le, hfr, hAdd_y, _, hdp⟩ := hyInv
  have hiK : y.regs rI = K := by
    have hKeq : pMaxR2 inst.p₁ inst.p₂ * (pMaxR2 inst.p₁ inst.p₂ + 1) = K := rfl
    simp only [Cond.holds_lt, (hPL.hasLayout hL).K_eq, hKeq] at hstop; omega
  have hpot0 : pot d₀ ≤ 32 * K + B * (14 * B + 23) := by
    dsimp only [pot, remSum, prefUsed]
    simp only [d₀, Data.set_regs_self, Nat.sub_zero, List.drop_zero, List.take_zero,
      capStepUsed_nil_left]
    have h1 : (capForwardAux tsR gR (2 * P) (fun _ => 0)).sum * (14 * B + 23) ≤
        B * (14 * B + 23) := Nat.mul_le_mul_right _ htot_cap
    omega
  have htime_le : 7 * (P + 1) + 4 + (7 * (B + 1) + 6) + 3 + pot d₀ ≤
      70 * (P + 1) ^ 4 + 100 := by
    have hB_eq : B = 2 * P * P := rfl
    have hK_eq : K = P * (P + 1) := rfl
    have hpow : (P + 1) ^ 4 = (P + 1) * (P + 1) * ((P + 1) * (P + 1)) := by ring
    nlinarith
  refine ⟨by dsimp only [B, P] at htime_le ⊢; omega, hPL, hWg, hVg, hfr, hAdd_y, ?_⟩
  have hdp' : HoldsRemDP inst.n P (prefItems K) y.mem := hiK ▸ hdp
  have htsRK : tsR.take K = tsR := List.take_of_length_le (by omega)
  have hgRK : gR.take K = gR := List.take_of_length_le (by omega)
  rw [remItems_eq]
  simpa [prefItems, prefCap, htsRK, hgRK, tsR, gR] using hdp'

/-! ## Stage 4d: Combine Pass (`combineCode`) and Full Decision Procedure (`decideCode`) -/

/-- Loop body of Stage 4d: test whether weight `rW` witnesses `dpDecide`. -/
def combineBody : Code .standard 36 := ram[
  rAddr ← rRemB + rW; rT1 ← *rAddr;
  if rT1 < rINF then [
    rT2 ← rW + rStop;
    if rB < rT2 then [ rT2 ← rB ] else [ rT3 ← #0 ];
    rAddr ← rAddB + rT2; rT3 ← *rAddr;
    rA ← rSumP2 + rT1;
    rBv ← rC + rZeroV;
    rBv ← rBv + rVg;
    rBv ← rBv + rT3;
    if rBv < rA then [ rT3 ← #0 ] else [ rOk ← #1 ]
  ] else [ rT3 ← #0 ];
  rW ← rW + rOne
]

/-- Stage 4d: scan `w = 0..B`, setting `rOk = 1` iff `dpDecide` holds. -/
def combineCode : Code .standard 36 := ram[
  rOk ← #0;
  rStop ← rC - rWg;
  rW ← #0;
  rJ ← rB + rOne;
  while rW < rJ do [ ⟪combineBody⟫ ]
]

/-- Full Stage 4 decision subroutine deciding `optMakespanR2 ≤ C` in `O((P + 1)^4)` steps. -/
def decideCode : Code .standard 36 := ram[
  ⟪greedyCode⟫;
  ⟪dpAddRunCode⟫;
  ⟪dpRemRunCode⟫;
  ⟪combineCode⟫
]

theorem combine_exec {w C : ℕ} (inst : R2Instance) (hw : logWidth 8 (sizeR2 inst) ≤ w)
    {ts : List JobType} (hvalid : ValidTypeList inst.p₁ inst.p₂ (pMaxR2 inst.p₁ inst.p₂) ts)
    (x : Data 36) (hL : HasLayout inst x)
    (hC_reg : x.regs rC = C) (hC_le : C ≤ inst.n * pMaxR2 inst.p₁ inst.p₂)
    (hWg : x.regs rWg = typeWeight ts (greedyVec ts C))
    (hVg : x.regs rVg = typeValue ts (greedyVec ts C))
    (hAdd : HoldsAddDP inst.n (pMaxR2 inst.p₁ inst.p₂)
      (addItems (pMaxR2 inst.p₁ inst.p₂) ts C) x.mem)
    (hRem : HoldsRemDP inst.n (pMaxR2 inst.p₁ inst.p₂)
      (remItems (pMaxR2 inst.p₁ inst.p₂) ts C) x.mem) :
    let P := pMaxR2 inst.p₁ inst.p₂
    ∃ y, ExecWithin w combineCode x y (22 * (2 * P * P + 1) + 8) ∧
      PreservesLow x y ∧ y.mem = x.mem ∧ y.regs rOk ≤ 1 ∧
      (y.regs rOk = 1 ↔
        dpDecide P ts (∑ j : Fin inst.n, inst.p₂ j) (zeroWeightVal inst.p₁ inst.p₂) C) := by
  dsimp only
  set P := pMaxR2 inst.p₁ inst.p₂
  set B := 2 * P * P
  set INF := 2 * P * P * P + 1
  set sumP2 := ∑ j : Fin inst.n, inst.p₂ j
  set zeroV := zeroWeightVal inst.p₁ inst.p₂
  set Wg := typeWeight ts (greedyVec ts C)
  set Vg := typeValue ts (greedyVec ts C)
  have hPP : B = 2 * (P * P) := by dsimp [B]; ring
  have hPPP : 2 * P * P * P = 2 * (P * (P * P)) := by ring
  have hpos : ∀ t ∈ ts, 1 ≤ t.a := fun t ht => (hvalid.type_bounds t ht).1
  obtain ⟨hgB, hgW, _⟩ := greedyVec_spec ts C hpos
  have hsum2_le : sumP2 ≤ inst.n * P := sum_p2_le inst
  have hzv_le : zeroV ≤ inst.n * P := (zeroWeightVal_le_sum_p2 inst).trans hsum2_le
  have hVg_le : Vg ≤ inst.n * P := (typeValue_le_sum_p2_of_bounded hvalid _ hgB).trans hsum2_le
  have hadd_le : ∀ u, dpAdd (addItems P ts C) u ≤ 2 * (P * (P * P)) := fun u =>
    hPPP ▸ (dpAdd_le_sum_snd _ u).trans (addItems_val_sum_le ts C hvalid.type_bounds)
  rw [sizeR2_eq] at hw
  have hF := fits_valBound hw
  obtain ⟨_, _, _, _, _, _, hFadd, hFrem⟩ := fits_blocks hw
  let wit (u : ℕ) : Prop :=
    dpRemInf INF (remItems P ts C) u < INF ∧
    sumP2 + dpRemInf INF (remItems P ts C) u ≤
      C + zeroV + Vg + dpAdd (addItems P ts C) (min (u + (C - Wg)) B)
  let Inv (k : ℕ) (d : Data 36) : Prop :=
    PreservesLow x d ∧ d.mem = x.mem ∧
    d.regs rVg = Vg ∧ d.regs rStop = C - Wg ∧ d.regs rJ = B + 1 ∧
    d.regs rOk ≤ 1 ∧ (d.regs rOk = 1 ↔ ∃ u < k, wit u)
  have hbody : ∀ d, Inv (d.regs rW) d → d.regs rW < B + 1 →
      ∃ z, ExecWithin w combineBody d z 20 ∧ Inv (d.regs rW + 1) z ∧
        z.regs rW = d.regs rW + 1 := by
    intro d hInv hk
    obtain ⟨hPL, hmem, hdVg, hdSt, hdJ, hOk_le, hOk_iff⟩ := hInv
    set u := d.regs rW
    have hu_def : d.regs rW = u := rfl
    have hdL := hPL.hasLayout hL
    have hdC : d.regs rC = C := (hPL rC (by decide)).trans hC_reg
    have hdB : d.regs rB = B := hdL.B_eq
    have hdINF : d.regs rINF = INF := hdL.INF_eq
    have hdSumP2 : d.regs rSumP2 = sumP2 := hdL.sumP2_eq
    have hdZeroV : d.regs rZeroV = zeroV := hdL.zeroV_eq
    have hdAddB : d.regs rAddB = addBase inst.n P := hdL.addB_eq
    have hdRemB : d.regs rRemB = remBase inst.n P := hdL.remB_eq
    have hrem_u : d.mem (remBase inst.n P + u) = dpRemInf INF (remItems P ts C) u := by
      rw [hmem]; exact hRem u (by omega)
    by_cases hinf : dpRemInf INF (remItems P ts C) u < INF
    · by_cases hcap : B < u + (C - Wg)
      · -- Case 1: reachable & capped at `B`
        have hadd_u1 : d.mem (addBase inst.n P + B) = dpAdd (addItems P ts C) B := by
          rw [hmem]; exact hAdd B le_rfl
        have hdp_le := hadd_le B
        refine WP.exists_execWithin ?_
        unfold combineBody
        wram_exec * [hdL.one_eq, hdC, hdB, hdINF, hdSumP2, hdZeroV, hdAddB, hdRemB,
          hdVg, hdSt, hu_def, hrem_u, hadd_u1]
        · -- `rBv < rA` (not witnessed at `u`)
          refine ⟨⟨?_, hmem, by wram_simp * [hdVg], by wram_simp * [hdSt], by wram_simp * [hdJ],
            by wram_simp *; omega, ?_⟩, by wram_simp *⟩
          · repeat (first | exact hPL | apply PreservesLow.set_gt_right _ (by decide))
          · wram_simp *
            constructor
            · intro h1; obtain ⟨u', hu', hw'⟩ := hOk_iff.mp h1; exact ⟨u', by omega, hw'⟩
            · rintro ⟨u', hu', hw'⟩
              by_cases hEq : u' = u
              · subst hEq; dsimp only [wit] at hw'; rw [min_eq_right (by omega)] at hw'; omega
              · exact hOk_iff.mpr ⟨u', by omega, hw'⟩
        · -- `rA ≤ rBv` (witnessed at `u`: `rOk ← 1`)
          refine ⟨⟨?_, hmem, by wram_simp * [hdVg], by wram_simp * [hdSt], by wram_simp * [hdJ],
            by wram_simp *, ?_⟩, by wram_simp *⟩
          · repeat (first | exact hPL | apply PreservesLow.set_gt_right _ (by decide))
          · wram_simp *
            exact iff_of_true trivial ⟨u, by omega, hinf, by rw [min_eq_right (by omega)]; omega⟩
      · -- Case 2: reachable & uncapped (`u + (C - Wg) ≤ B`)
        have hadd_u2 : d.mem (addBase inst.n P + (u + (C - Wg))) =
            dpAdd (addItems P ts C) (u + (C - Wg)) := by
          rw [hmem]; exact hAdd _ (by omega)
        have hdp_le := hadd_le (u + (C - Wg))
        refine WP.exists_execWithin ?_
        unfold combineBody
        wram_exec * [hdL.one_eq, hdC, hdB, hdINF, hdSumP2, hdZeroV, hdAddB, hdRemB,
          hdVg, hdSt, hu_def, hrem_u, hadd_u2]
        · -- `rBv < rA` (not witnessed at `u`)
          refine ⟨⟨?_, hmem, by wram_simp * [hdVg], by wram_simp * [hdSt], by wram_simp * [hdJ],
            by wram_simp *; omega, ?_⟩, by wram_simp *⟩
          · repeat (first | exact hPL | apply PreservesLow.set_gt_right _ (by decide))
          · wram_simp *
            constructor
            · intro h1; obtain ⟨u', hu', hw'⟩ := hOk_iff.mp h1; exact ⟨u', by omega, hw'⟩
            · rintro ⟨u', hu', hw'⟩
              by_cases hEq : u' = u
              · subst hEq; dsimp only [wit] at hw'; rw [min_eq_left (by omega)] at hw'; omega
              · exact hOk_iff.mpr ⟨u', by omega, hw'⟩
        · -- `rA ≤ rBv` (witnessed at `u`: `rOk ← 1`)
          refine ⟨⟨?_, hmem, by wram_simp * [hdVg], by wram_simp * [hdSt], by wram_simp * [hdJ],
            by wram_simp *, ?_⟩, by wram_simp *⟩
          · repeat (first | exact hPL | apply PreservesLow.set_gt_right _ (by decide))
          · wram_simp *
            exact iff_of_true trivial ⟨u, by omega, hinf, by rw [min_eq_left (by omega)]; omega⟩
    · -- Case 3: unreachable (`INF ≤ dpRemInf ... u`)
      refine WP.exists_execWithin ?_
      unfold combineBody
      wram_exec * [hdL.one_eq, hdINF, hdRemB, hu_def, hrem_u]
      refine ⟨⟨?_, hmem, by wram_simp * [hdVg], by wram_simp * [hdSt], by wram_simp * [hdJ],
        by wram_simp *; omega, ?_⟩, by wram_simp *⟩
      · repeat (first | exact hPL | apply PreservesLow.set_gt_right _ (by decide))
      · wram_simp *
        constructor
        · intro h1; obtain ⟨u', hu', hw'⟩ := hOk_iff.mp h1; exact ⟨u', by omega, hw'⟩
        · rintro ⟨u', hu', hw'⟩
          by_cases hEq : u' = u
          · subst hEq; exact absurd hw'.1 hinf
          · exact hOk_iff.mpr ⟨u', by omega, hw'⟩
  refine WP.exists_execWithin ?_
  unfold combineCode
  wram_exec * [hL.one_eq, show x.regs rB = B from hL.B_eq, hC_reg, hWg]
  let d₀ := (((x.set rOk 0).set rStop (C - Wg)).set rW 0).set rJ (B + 1)
  have hd0_W : d₀.regs rW = 0 := by dsimp only [d₀]; wram_simp *
  have hPL₀ : PreservesLow x d₀ := by
    dsimp only [d₀]
    repeat (first | exact PreservesLow.refl _ | apply PreservesLow.set_gt_right _ (by decide))
  have hinit : Inv 0 d₀ :=
    ⟨hPL₀, rfl, by wram_simp * [hVg], by wram_simp *, by wram_simp *,
      by wram_simp *, by wram_simp *; simp⟩
  obtain ⟨y, hyExec, hyInv, _⟩ :=
    ExecWithin.loop_count Inv (fun _ h => h.2.2.2.2.1) hbody
      (by rw [hd0_W]; omega) (by rw [hd0_W]; exact hinit)
  refine WP.of_execWithin hyExec ?_
  obtain ⟨hPL, hmem, _, _, _, hOk_le, hOk_iff⟩ := hyInv
  rw [hd0_W, Nat.sub_zero] at *
  refine ⟨by omega, hPL, hmem, hOk_le, ?_⟩
  rw [hOk_iff, dpDecide_iff]
  constructor
  · rintro ⟨u, hu, h1, h2⟩; exact ⟨u, by omega, h1, h2⟩
  · rintro ⟨u, hu, h1, h2⟩; exact ⟨u, by omega, h1, h2⟩

theorem decide_exec {w C : ℕ} (inst : R2Instance) (hw : logWidth 8 (sizeR2 inst) ≤ w)
    (hP : 1 ≤ pMaxR2 inst.p₁ inst.p₂)
    {ts : List JobType} (hvalid : ValidTypeList inst.p₁ inst.p₂ (pMaxR2 inst.p₁ inst.p₂) ts)
    (x : Data 36) (hL : HasLayout inst x)
    (hT : HoldsTypes inst.n (pMaxR2 inst.p₁ inst.p₂) ts x.mem)
    (hC_reg : x.regs rC = C) (hC_le : C ≤ inst.n * pMaxR2 inst.p₁ inst.p₂) :
    let P := pMaxR2 inst.p₁ inst.p₂
    ∃ y, ExecWithin w decideCode x y (220 * (P + 1) ^ 4 + 300) ∧
      PreservesLow x y ∧
      HoldsTypes inst.n P ts y.mem ∧
      y.regs rOk ≤ 1 ∧
      (y.regs rOk = 1 ↔ optMakespanR2 inst.p₁ inst.p₂ ≤ C) := by
  dsimp only
  set P := pMaxR2 inst.p₁ inst.p₂
  refine WP.exists_execWithin ?_
  unfold decideCode
  wram_call (greedy_exec inst hw hvalid x hL hT hC_reg hC_le)
    with u₁ ⟨hu1PL, hu1lo, hu1G, hu1Wg, hu1Vg⟩
  have hT₁ : HoldsTypes inst.n P ts u₁.mem := holdsTypes_of_mem_eq_lt_gBase hT hu1lo
  wram_call (dpAddRun_exec inst hw hP hvalid u₁ (hu1PL.hasLayout hL) hT₁ hu1G)
    with u₂ ⟨hu2PL, hu2Wg, hu2Vg, hu2lo, hu2Add⟩
  have hT₂ : HoldsTypes inst.n P ts u₂.mem :=
    holdsTypes_of_mem_eq_lt_gBase hT₁ fun a ha =>
      hu2lo a (lt_of_lt_of_le ha (gBase_le_usedBase inst.n P))
  have hG₂ : HoldsGreedy inst.n P C ts u₂.mem :=
    holdsGreedy_of_mem_eq_lt_usedBase hT.len_eq hu1G hu2lo
  wram_call (dpRemRun_exec inst hw hP hvalid u₂ ((hu1PL.trans hu2PL).hasLayout hL) hT₂ hG₂ hu2Add)
    with u₃ ⟨hu3PL, hu3Wg, hu3Vg, hu3lo, hu3Add, hu3Rem⟩
  have hT₃ : HoldsTypes inst.n P ts u₃.mem :=
    holdsTypes_of_mem_eq_lt_gBase hT₂ fun a ha =>
      hu3lo a (lt_of_lt_of_le ha (gBase_le_usedBase inst.n P))
  have hPL₃ : PreservesLow x u₃ := hu1PL.trans (hu2PL.trans hu3PL)
  wram_call (combine_exec inst hw hvalid u₃ (hPL₃.hasLayout hL)
      ((hPL₃ rC (by decide)).trans hC_reg) hC_le (hu3Wg.trans (hu2Wg.trans hu1Wg))
      (hu3Vg.trans (hu2Vg.trans hu1Vg)) hu3Add hu3Rem)
    with y ⟨hyPL, hymem, hyOk_le, hyOk_iff⟩
  refine ⟨?_, hPL₃.trans hyPL, hymem.symm ▸ hT₃, hyOk_le, ?_⟩
  · have hpow : (P + 1) ^ 4 = (P + 1) * (P + 1) * ((P + 1) * (P + 1)) := by ring
    nlinarith
  · rw [hyOk_iff, dpDecide_iff_exists_schedule hP hvalid, ← optMakespanR2_le_iff]

end Papers.arxiv_2602_06514
