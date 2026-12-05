module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MD Nazmul Alam Shanto, Md. Tanzeem Rahat,
   Md. Manzurul Hasan, "Permutation Matching Under Parikh Budgets: Linear-Time Detection,
   Packing, and Disjoint Selection", arXiv:2601.09577, https://arxiv.org/abs/2601.09577.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09577.WordRAM.PermMatch

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Word-RAM Implementation and Complexity of Algorithm 3 (Theorem 6)

This module formalizes Theorem 6 (`thm:packing-time`, `main.tex:642-646`) of Shanto, Rahat, and
Hasan (`arXiv:2601.09577`) in both halves stated in the paper on the standard Word RAM
(`Cslib.WordRAM`):

1. **Given the match set `ℳ` as an array** (`greedyScanCode`, `greedyScanProgram`): Algorithm 3
   runs in `O(n)` Word-RAM instructions (`≤ 11 * |M| + 15`, where `|M| = n - m + 1`) and `0`
   words of auxiliary working memory outside the output list.
2. **End-to-end combined with Algorithm 1** (`packingCode`, `packingProgram`): streaming Algorithm
   1's Parikh-difference scan directly into greedy disjoint selection computes the exact same
   optimal packing `greedyPackingList` in `O(n + σ)` Word-RAM instructions
   (`≤ 72 * n + 5 * σ + 47` whenever `0 < m ≤ n`) and strictly `σ` words of working memory
   `[wsBase, wsBase + σ)` outside the output list (`O(σ)` space).

## Main definitions

* `Papers.arxiv_2601_09577.GreedyScanInput`, `greedyScanCode`, `greedyScanProgram`: standalone
  Word-RAM implementation of Algorithm 3 (`alg:packing`, `main.tex:593-611`) taking a 0/1 match
  indicator array.
* `Papers.arxiv_2601_09577.BudgetInstance.greedyPackingOutput`, `packingCode`, `packingProgram`:
  end-to-end streaming Word-RAM composition of Algorithms 1 and 3.

## Main results

* `greedyScanCode_exec` and `greedyScanProgram_computesListInTime` (Theorem 6, first claim):
  `O(n)` time given `ℳ`.
* `packingCode_exec` and `packingProgram_computesListInTime` (Theorem 6, second claim):
  `O(n + σ)` time and `σ` working-memory words (`O(σ)` space) end-to-end, agreeing identically
  with `greedyPackingList`.
* `greedyScan_time_isBigO`, `packing_time_isBigO`, and `packing_space_isBigO`: asymptotic
  `Asymptotics.IsBigO` forms of Theorem 6.
-/

public section

namespace Papers.arxiv_2601_09577

open Cslib.WordRAM

/-! ## Part 1: Standalone Algorithm 3 Given the Match Array (`O(n)` Time) -/

/-- Input to standalone Algorithm 3 (`thm:packing-time`, first claim): pattern length `m` and a
0/1 match-indicator array `matchBits` of length `L = n - m + 1` representing `ℳ`. -/
@[ext]
structure GreedyScanInput where
  /-- Interval / pattern length `m ≥ 1`. -/
  patLen : ℕ
  /-- Match-indicator array (`matchBits[i] ≠ 0` iff `i ∈ ℳ`). -/
  matchBits : List ℕ
  deriving DecidableEq, Repr

/-- Word-list encoding `[patLen, matchBits.length] ++ matchBits` for `Data.init`:
`mem[1] = patLen`, `mem[2] = L`, `matchBits` occupies `[3, 3 + L)`, and the output list starts
at `out = 3 + L` with `0` words of auxiliary working memory. -/
@[expose] def GreedyScanInput.encode (G : GreedyScanInput) : List ℕ :=
  G.patLen :: G.matchBits.length :: G.matchBits

/-- Match set `ℳ ⊆ {0, ..., L - 1}` represented by `G.matchBits`. -/
def GreedyScanInput.matchSet (G : GreedyScanInput) : Finset ℕ :=
  ((List.range G.matchBits.length).filter fun i ↦ decide (G.matchBits[i]?.getD 0 ≠ 0)).toFinset

/-- Exact Algorithm 3 output list on `G`. -/
def GreedyScanInput.output (G : GreedyScanInput) : List ℕ :=
  if G.matchBits.length = 0 then []
  else greedyScanAux G.patLen (G.matchBits.length - 1) G.matchSet 0

/-- Word-size admissibility predicate for `greedyScanProgram`. -/
@[expose] def GreedyScanFits (G : GreedyScanInput) (w : ℕ) : Prop :=
  0 < G.patLen ∧ Fits w (3 + 2 * G.matchBits.length + G.patLen + 2)

theorem GreedyScanInput.mem_matchSet_iff (G : GreedyScanInput) (i : ℕ) :
    i ∈ G.matchSet ↔ ∃ hi : i < G.matchBits.length, G.matchBits[i]'hi ≠ 0 := by
  simp only [GreedyScanInput.matchSet, List.mem_toFinset, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hi, hne⟩
    refine ⟨hi, ?_⟩
    simpa [List.getElem?_eq_getElem hi] using hne
  · rintro ⟨hi, hne⟩
    refine ⟨hi, ?_⟩
    simpa [List.getElem?_eq_getElem hi] using hne

namespace ScanReg

/-- Constant `0`. -/
abbrev zero : Fin 10 := 0
/-- Constant `1`. -/
abbrev one : Fin 10 := 1
/-- Interval length `m`. -/
abbrev patLen : Fin 10 := 2
/-- Match-array length `L`. -/
abbrev arrLen : Fin 10 := 3
/-- Base address `3` of `matchBits`. -/
abbrev arrBase : Fin 10 := 4
/-- Output list base address `3 + L`. -/
abbrev out : Fin 10 := 5
/-- Number of emitted indices. -/
abbrev outCnt : Fin 10 := 6
/-- Current scan index `i`. -/
abbrev idx : Fin 10 := 7
/-- Scratch address register. -/
abbrev addr : Fin 10 := 8
/-- Scratch value register. -/
abbrev val : Fin 10 := 9

end ScanReg

section StandaloneScan

open ScanReg

/-- Header setup subroutine for standalone Algorithm 3. -/
def scanHeaderCode : Code .standard 10 :=
  ram[
    zero ← #0; one ← #1;
    addr ← #1; patLen ← *addr;
    addr ← #2; arrLen ← *addr;
    arrBase ← #3; out ← arrBase + arrLen;
    outCnt ← #0; idx ← #0
  ]

/-- Single iteration body of Algorithm 3 (`main.tex:603-608`). -/
def scanStepCode : Code .standard 10 :=
  ram[
    addr ← arrBase + idx;
    val ← *addr;
    if val = zero then [
      idx ← idx + one
    ] else [
      outCnt ← outCnt + one;
      addr ← out + outCnt;
      *addr ← idx;
      idx ← idx + patLen
    ]
  ]

/-- Structured Word-RAM code for standalone Algorithm 3 (`alg:packing`, `main.tex:593-611`). -/
def greedyScanCode : Code .standard 10 :=
  ram[
    ⟪scanHeaderCode⟫;
    while idx < arrLen do [ ⟪scanStepCode⟫ ];
    *out ← outCnt
  ]

/-- Flat Word-RAM program for standalone Algorithm 3. -/
def greedyScanProgram : Program .standard 10 :=
  greedyScanCode.program out

private structure ScanFixedRegs (G : GreedyScanInput) (x : Data 10) : Prop where
  r_zero : x.regs zero = 0
  r_one : x.regs one = 1
  r_patLen : x.regs patLen = G.patLen
  r_arrLen : x.regs arrLen = G.matchBits.length
  r_arrBase : x.regs arrBase = 3
  r_out : x.regs out = 3 + G.matchBits.length

private theorem ScanFixedRegs.of_eq {G : GreedyScanInput} {x y : Data 10}
    (hx : ScanFixedRegs G x) (h : ∀ r : Fin 10, r.val ≤ 5 → y.regs r = x.regs r) :
    ScanFixedRegs G y where
  r_zero := (h zero (by decide)).trans hx.r_zero
  r_one := (h one (by decide)).trans hx.r_one
  r_patLen := (h patLen (by decide)).trans hx.r_patLen
  r_arrLen := (h arrLen (by decide)).trans hx.r_arrLen
  r_arrBase := (h arrBase (by decide)).trans hx.r_arrBase
  r_out := (h out (by decide)).trans hx.r_out

private theorem ScanFixedRegs.set_gt {G : GreedyScanInput} {x : Data 10} (hx : ScanFixedRegs G x)
    {r : Fin 10} (hr : 5 < r.val) (v : ℕ) : ScanFixedRegs G (x.set r v) :=
  hx.of_eq fun s hs ↦ by
    have hne : s ≠ r := fun h ↦ by subst h; omega
    simp [Data.set_regs, Function.update_of_ne hne]

private theorem ScanFixedRegs.write {G : GreedyScanInput} {x : Data 10} (hx : ScanFixedRegs G x)
    (a v : ℕ) : ScanFixedRegs G (x.write a v) :=
  hx.of_eq fun _ _ ↦ rfl

private theorem init_scan_mem_patLen (G : GreedyScanInput) :
    (Data.init G.encode : Data 10).mem 1 = G.patLen := by
  simp [GreedyScanInput.encode]

private theorem init_scan_mem_arrLen (G : GreedyScanInput) :
    (Data.init G.encode : Data 10).mem 2 = G.matchBits.length := by
  simp [GreedyScanInput.encode]

private theorem init_scan_holdsList (G : GreedyScanInput) :
    Block.HoldsList 3 G.matchBits (Data.init G.encode : Data 10).mem := by
  have h := Data.init_realizes_append (r := 10) [G.patLen, G.matchBits.length] G.matchBits []
  have hlen : ([G.patLen, G.matchBits.length] : List ℕ).length + 1 = 3 := rfl
  have henc : [G.patLen, G.matchBits.length] ++ (G.matchBits ++ []) = G.encode := by
    simp [GreedyScanInput.encode]
  rw [hlen, henc] at h
  intro i
  exact h i

/-- **Theorem 6 (first claim)** (`thm:packing-time`, `main.tex:642-643`):
Given `ℳ` as an array `matchBits` of length `L`, `greedyScanCode` computes `G.output` in at most
`11 * L + 13` Word-RAM instructions and uses `0` words of working memory outside the output list
at `out = 3 + L`. -/
theorem greedyScanCode_exec {w : ℕ} (G : GreedyScanInput) (hfit : GreedyScanFits G w) :
    ∃ y, ExecWithin w greedyScanCode (Data.init G.encode) y (11 * G.matchBits.length + 13) ∧
      outputList y.mem (y.regs out) = G.output ∧
      y.regs out = 3 + G.matchBits.length ∧
      Fits w (y.regs out + G.output.length) ∧
      (∀ a, ¬(3 + G.matchBits.length ≤ a ∧ a ≤ 3 + G.matchBits.length + G.output.length) →
        y.mem a = (Data.init G.encode : Data 10).mem a) := by
  obtain ⟨hm, hw⟩ := hfit
  unfold greedyScanCode
  have hm1 : (Data.init G.encode : Data 10).mem 1 = G.patLen := init_scan_mem_patLen G
  have hm2 : (Data.init G.encode : Data 10).mem 2 = G.matchBits.length := init_scan_mem_arrLen G
  obtain ⟨x₁, hx₁_exec, hx₁_fix, hx₁_cnt, hx₁_idx, hx₁_mem⟩ :
      ∃ x₁, ExecWithin w scanHeaderCode (Data.init G.encode) x₁ 10 ∧
        ScanFixedRegs G x₁ ∧ x₁.regs outCnt = 0 ∧ x₁.regs idx = 0 ∧
        x₁.mem = (Data.init G.encode : Data 10).mem := by
    apply WP.exists_execWithin
    unfold scanHeaderCode
    wram_exec [hm1, hm2, hw.of_le (by omega : 3 ≤ _),
      hw.of_le (by omega : 3 + G.matchBits.length ≤ _)]
    refine ⟨?_, by simp +decide, by simp +decide, by simp⟩
    exact ⟨by simp +decide, by simp +decide, by simp +decide, by simp +decide, by simp +decide,
      by simp +decide⟩
  set outBase := 3 + G.matchBits.length
  let rest (i : ℕ) : List ℕ :=
    if G.matchBits.length = 0 then []
    else greedyScanAux G.patLen (G.matchBits.length - 1) G.matchSet i
  have hrest_done : ∀ i, G.matchBits.length ≤ i → rest i = [] := by
    intro i hi
    simp only [rest]
    split_ifs with h0
    · rfl
    · exact greedyScanAux_eq_nil_of_gt (by omega)
  let Inv (s : Data 10) : Prop :=
    ∃ emitted : List ℕ,
      ScanFixedRegs G s ∧
      emitted ++ rest (s.regs idx) = G.output ∧
      emitted.length ≤ s.regs idx ∧
      s.regs outCnt = emitted.length ∧
      Block.HoldsList (outBase + 1) emitted s.mem ∧
      ∀ a, ¬(outBase + 1 ≤ a ∧ a < outBase + 1 + emitted.length) →
        s.mem a = (Data.init G.encode : Data 10).mem a
  let Φ (s : Data 10) : ℕ := 11 * (G.matchBits.length - s.regs idx)
  obtain ⟨x₂, hx₂_exec, hx₂_inv, hx₂_stop⟩ := ExecWithin.loop_potential (w := w)
    (cond := Cond.lt idx arrLen) (body := scanStepCode) Inv Φ
    (fun s hs hc ↦ by
      obtain ⟨emitted, hfix_s, hcat, hlen_le, hcnt_s, hlist_s, hfr_s⟩ := hs
      set i := s.regs idx with hi_eq
      have hi_lt : i < G.matchBits.length := by simpa [Cond.holds_lt, hfix_s.r_arrLen] using hc
      have hL_ne : G.matchBits.length ≠ 0 := by omega
      have harr_s : Block.HoldsList 3 G.matchBits s.mem :=
        (init_scan_holdsList G).frame fun a ha1 ha2 ↦ hfr_s a (by omega)
      have hread_i : s.mem (3 + i) = G.matchBits[i]'hi_lt := harr_s.get i hi_lt
      by_cases hbit : G.matchBits[i]'hi_lt = 0
      · have hnotM : i ∉ G.matchSet := by
          rw [G.mem_matchSet_iff]; rintro ⟨_, hne⟩; exact hne hbit
        have hrest_eq : rest i = rest (i + 1) := by
          simp only [rest, hL_ne, ↓reduceIte]
          exact greedyScanAux_step_notMem (by omega) hm hnotM
        obtain ⟨z, hz_exec, hz_fix, hz_cnt, hz_idx, hz_mem⟩ :
            ∃ z, ExecWithin w scanStepCode s z 6 ∧
              ScanFixedRegs G z ∧ z.regs outCnt = emitted.length ∧ z.regs idx = i + 1 ∧
              z.mem = s.mem := by
          apply WP.exists_execWithin
          unfold scanStepCode
          wram_exec [hfix_s.r_arrBase, hfix_s.r_zero, hfix_s.r_one, ← hi_eq, hread_i, hbit,
            hw.of_le (by omega : 3 + i ≤ _), hw.of_le (by omega : i + 1 ≤ _)]
          refine ⟨?_, by simp +decide [hcnt_s], by simp +decide, by simp⟩
          exact ((hfix_s.set_gt (by decide) _).set_gt (by decide) _).set_gt (by decide) _
        refine ⟨z, 6, hz_exec, ?_, ?_⟩
        · refine ⟨emitted, hz_fix, ?_, by omega, hz_cnt, by rw [hz_mem]; exact hlist_s,
            fun a ha ↦ by rw [hz_mem]; exact hfr_s a ha⟩
          rw [hz_idx, ← hrest_eq]; exact hcat
        · simp only [Φ, hz_idx, ← hi_eq]; omega
      · have hinM : i ∈ G.matchSet := (G.mem_matchSet_iff i).mpr ⟨hi_lt, hbit⟩
        have hrest_eq : rest i = i :: rest (i + G.patLen) := by
          simp only [rest, hL_ne, ↓reduceIte]
          exact greedyScanAux_step_mem (by omega) hm hinM
        have hf_oc : Fits w (emitted.length + 1) := hw.of_le (by omega)
        have hf_addr : Fits w (outBase + (emitted.length + 1)) := hw.of_le (by omega)
        have hf_ip : Fits w (i + G.patLen) := hw.of_le (by omega)
        obtain ⟨z, hz_exec, hz_fix, hz_cnt, hz_idx, hz_mem⟩ :
            ∃ z, ExecWithin w scanStepCode s z 9 ∧
              ScanFixedRegs G z ∧ z.regs outCnt = emitted.length + 1 ∧
              z.regs idx = i + G.patLen ∧
              z.mem = Function.update s.mem (outBase + (emitted.length + 1)) i := by
          apply WP.exists_execWithin
          unfold scanStepCode
          wram_exec [hfix_s.r_arrBase, hfix_s.r_zero, hfix_s.r_one, hfix_s.r_out, hfix_s.r_patLen,
            hcnt_s, ← hi_eq, hread_i, hbit, hw.of_le (by omega : 3 + i ≤ _), hf_oc, hf_addr, hf_ip]
          refine ⟨?_, by simp +decide, by simp +decide, by simp [outBase]⟩
          exact (((((hfix_s.set_gt (by decide) _).set_gt (by decide) _).set_gt (by decide) _).set_gt
            (by decide) _).write _ _).set_gt (by decide) _
        refine ⟨z, 9, hz_exec, ?_, ?_⟩
        · refine ⟨emitted ++ [i], hz_fix, ?_, by simp; omega, by simp [hz_cnt], ?_, ?_⟩
          · rw [hz_idx, List.append_assoc, List.singleton_append, ← hrest_eq]; exact hcat
          · have haddr_eq : outBase + (emitted.length + 1) = outBase + 1 + emitted.length := by
              omega
            simpa only [hz_mem, haddr_eq] using hlist_s.append_one i
          · intro a ha
            simp only [List.length_append, List.length_singleton] at ha
            rw [hz_mem, Function.update_of_ne (by omega)]
            exact hfr_s a (by omega)
        · simp only [Φ, hz_idx, ← hi_eq]; omega)
    ⟨[], hx₁_fix, by simp [hx₁_idx, rest, GreedyScanInput.output], by simp, hx₁_cnt,
      Block.holdsList_nil _ _, fun a _ ↦ by rw [hx₁_mem]⟩
  obtain ⟨emitted, hx₂_fix, hx₂_cat, hx₂_len, hx₂_cnt, hx₂_list, hx₂_fr⟩ := hx₂_inv
  have hx₂_ge : G.matchBits.length ≤ x₂.regs idx := by
    simp only [Cond.holds_lt, hx₂_fix.r_arrLen] at hx₂_stop; omega
  have hem_eq : emitted = G.output := by
    rw [← hx₂_cat, hrest_done _ hx₂_ge, List.append_nil]
  have hout_len_le : G.output.length ≤ G.matchBits.length := by
    rw [← hem_eq]
    have : (emitted.length) ≤ G.matchBits.length := by
      -- Since `G.output` only contains distinct elements `< G.matchBits.length`:
      rw [hem_eq]
      unfold GreedyScanInput.output
      split_ifs with h0
      · simp
      · have hnd := nodup_greedyScanAux hm (G.matchBits.length - 1) G.matchSet 0
        have hsub : (greedyScanAux G.patLen (G.matchBits.length - 1) G.matchSet 0).toFinset ⊆
            Finset.range G.matchBits.length := by
          intro a ha
          rw [List.mem_toFinset] at ha
          rw [Finset.mem_range]
          have := (mem_greedyScanAux_bounds ha).2.2
          omega
        calc (greedyScanAux G.patLen (G.matchBits.length - 1) G.matchSet 0).length
            = (greedyScanAux G.patLen (G.matchBits.length - 1) G.matchSet 0).toFinset.card :=
              (List.toFinset_card_of_nodup hnd).symm
          _ ≤ (Finset.range G.matchBits.length).card := Finset.card_le_card hsub
          _ = G.matchBits.length := Finset.card_range _
    exact this
  let y := x₂.write outBase emitted.length
  have hstore : ExecWithin (B := .standard) w (ram[ *out ← outCnt ]) x₂ y 1 := by
    simpa only [y, hx₂_fix.r_out, hx₂_cnt, outBase] using
      (ExecWithin.store (B := .standard) (w := w) (x := x₂) (a := out) (s := outCnt))
  have hΦ₀ : Φ x₁ = 11 * G.matchBits.length := by simp [Φ, hx₁_idx]
  rw [hΦ₀] at hx₂_exec
  refine ⟨y, (hx₁_exec.seq (hx₂_exec.seq hstore)).mono (by omega), ?_,
    by simp +decide [y, hx₂_fix.r_out, outBase],
    hw.of_le (by simp +decide [y, hx₂_fix.r_out, outBase]; omega), ?_⟩
  · rw [outputList_eq_iff, show y.regs out = outBase by simp +decide [y, hx₂_fix.r_out, outBase]]
    refine ⟨by simp [y, hem_eq], ?_⟩
    rw [← hem_eq]
    exact hx₂_list.frame fun a ha1 _ ↦ by
      simp only [y, Data.write_mem]
      rw [Function.update_of_ne (by omega)]
  · intro a ha
    simp only [y, Data.write_mem]
    rw [Function.update_of_ne (by intro h; exact ha ⟨by omega, by omega⟩)]
    exact hx₂_fr a (by rw [hem_eq]; omega)

/-- **Theorem 6 (first claim, `ComputesListInTime`)** (`thm:packing-time`, `main.tex:642-643`):
Given `ℳ` as an array, `greedyScanProgram` runs in `≤ 11 * |M| + 14` Word-RAM instructions. -/
theorem greedyScanProgram_computesListInTime :
    greedyScanProgram.ComputesListInTime
      (fun _ G ↦ G.encode)
      (fun G _ ↦ 11 * G.matchBits.length + 14)
      GreedyScanFits
      GreedyScanInput.output := by
  refine Code.computesListInTime_program greedyScanCode out fun G w hfit _ ↦ ?_
  obtain ⟨y, hex, hout, _, hfit_out, _⟩ := greedyScanCode_exec G hfit
  exact ⟨y, hex, hout, hfit_out⟩

/-- Asymptotic `O(n)` time bound for standalone Algorithm 3 (`thm:packing-time`, first claim). -/
theorem greedyScan_time_isBigO :
    (fun L : ℕ ↦ ((11 * L + 14 : ℕ) : ℝ))
      =O[Filter.principal {L : ℕ | 1 ≤ L}]
      (fun L : ℕ ↦ (L : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨25, Filter.eventually_principal.mpr fun L hL ↦ ?_⟩
  simp only [Real.norm_natCast]
  have h1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have h2 : ((11 * L + 14 : ℕ) : ℝ) = 11 * (L : ℝ) + 14 := by push_cast; ring
  rw [h2]
  linarith

end StandaloneScan

/-! ## Part 2: End-to-End Streaming Composition with Algorithm 1 (`O(n + σ)` Time, `O(σ)` Space) -/

section StreamingPacking

open PermReg

/-- End-to-end optimal non-overlapping match list for a `BudgetInstance` (matching
`greedyPackingList` via `greedyPackingList_eq_greedyStream`). -/
def BudgetInstance.greedyPackingOutput (I : BudgetInstance) : List ℕ :=
  if 0 < I.pat.length ∧ I.pat.length ≤ I.txt.length then
    greedyStreamAux I.pat.length 0 I.allMatches
  else
    []

theorem BudgetInstance.greedyPackingOutput_of_not {I : BudgetInstance}
    (h : ¬(0 < I.pat.length ∧ I.pat.length ≤ I.txt.length)) :
    I.greedyPackingOutput = [] := by
  unfold BudgetInstance.greedyPackingOutput
  rw [ite_eq_right h]

/-- Functional agreement between `BudgetInstance.greedyPackingOutput` and `greedyPackingList`. -/
theorem BudgetInstance.greedyPackingOutput_eq_greedyPackingList {I : BudgetInstance}
    (hval : I.Valid) (hm : 0 < I.pat.length) (hmn : I.pat.length ≤ I.txt.length) :
    I.greedyPackingOutput = greedyPackingList (I.txtFin hval) (I.patFin hval) := by
  have hm' : 0 < (I.patFin hval).length := by rwa [I.patFin_length]
  have hmn' : (I.patFin hval).length ≤ (I.txtFin hval).length := by
    rw [I.patFin_length, I.txtFin_length]; exact hmn
  rw [greedyPackingList_eq_greedyStream _ _ hm' hmn', I.patFin_length,
    ← I.allMatches_eq_permMatchAll hval]
  unfold BudgetInstance.greedyPackingOutput
  rw [ite_eq_left ⟨hm, hmn⟩]

/-- Structured Word-RAM code for end-to-end maximum non-overlapping permutation matching
(Theorem 6, `thm:packing-time`, `main.tex:643-646`): streams Algorithm 1's sliding-window matches
directly into greedy disjoint selection using strictly `σ` words of working memory outside the
output list. -/
def packingCode : Code .standard 18 :=
  ram[
    ⟪permHeaderCode⟫;
    out ← wsBase + sigma; outCnt ← #0; nextAllowed ← #0;
    if txtLen < patLen then [ *out ← outCnt ] else [
      if patLen = zero then [ *out ← outCnt ] else [
        ⟪permSetupCode⟫;
        if nz = zero then [
          outCnt ← outCnt + one; addr ← out + outCnt; *addr ← zero;
          nextAllowed ← patLen
        ] else [ zero ← zero ];
        lim ← txtLen - patLen; idx ← #0;
        while idx < lim do [
          ⟪permShiftCode⟫;
          if nz = zero then [
            if idx < nextAllowed then [ zero ← zero ] else [
              outCnt ← outCnt + one; addr ← out + outCnt; *addr ← idx;
              nextAllowed ← idx + patLen
            ]
          ] else [ zero ← zero ]
        ];
        *out ← outCnt
      ]
    ]
  ]

/-- Flat Word-RAM program for end-to-end maximum non-overlapping permutation matching. -/
def packingProgram : Program .standard 18 :=
  packingCode.program out

/-- Tail-recursive accumulator version of `greedyStreamAux` tracking `(emitted, nextAllowed)`. -/
private def streamFold (m : ℕ) : List ℕ × ℕ → List ℕ → List ℕ × ℕ
  | acc, [] => acc
  | (em, na), x :: xs =>
    if na ≤ x then streamFold m (em ++ [x], x + m) xs
    else streamFold m (em, na) xs

private theorem streamFold_fst_eq (m : ℕ) :
    ∀ (L : List ℕ) (em : List ℕ) (na : ℕ),
      (streamFold m (em, na) L).1 = em ++ greedyStreamAux m na L
  | [], em, na => by simp [streamFold]
  | x :: xs, em, na => by
    rw [streamFold, greedyStreamAux_cons]
    split_ifs with h
    · rw [streamFold_fst_eq m xs (em ++ [x]) (x + m), List.append_assoc, List.singleton_append]
    · exact streamFold_fst_eq m xs em na

private theorem streamFold_append (m : ℕ) (acc : List ℕ × ℕ) (L₁ L₂ : List ℕ) :
    streamFold m acc (L₁ ++ L₂) = streamFold m (streamFold m acc L₁) L₂ := by
  induction L₁ generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rcases acc with ⟨em, na⟩
    simp only [List.cons_append, streamFold]
    split_ifs <;> exact ih _

private theorem streamFold_len_le (m : ℕ) :
    ∀ (L : List ℕ) (em : List ℕ) (na : ℕ),
      (streamFold m (em, na) L).1.length ≤ em.length + L.length
  | [], em, na => by simp [streamFold]
  | x :: xs, em, na => by
    simp only [streamFold, List.length_cons]
    split_ifs
    · have := streamFold_len_le m xs (em ++ [x]) (x + m)
      simp only [List.length_append, List.length_singleton] at this
      omega
    · have := streamFold_len_le m xs em na
      omega

/-- **Theorem 6 (second claim)** (`thm:packing-time`, `main.tex:643-646`, structured certificate):
`packingCode` computes `I.greedyPackingOutput` (`= greedyPackingList`) in at most
`5 * σ + 42 * n + 30 * m + 46` instructions (at most `5 * σ + 72 * n + 46` when `m ≤ n`),
modifying strictly `σ` working-memory words `[wsBase, wsBase + σ)` outside the output list at
`out = wsBase + σ`. -/
theorem packingCode_exec {w : ℕ} (I : BudgetInstance) (hfit : PermFits I w) :
    ∃ y, ExecWithin w packingCode (Data.init I.encode) y
        (5 * I.sigma + 42 * I.txt.length + 30 * I.pat.length + 46) ∧
      outputList y.mem (y.regs out) = I.greedyPackingOutput ∧
      y.regs out = I.wsBase + I.sigma ∧
      Fits w (y.regs out + I.greedyPackingOutput.length) ∧
      (∀ a, ¬(I.wsBase ≤ a ∧ a < I.wsBase + I.sigma) →
        ¬(I.wsBase + I.sigma ≤ a ∧ a ≤ I.wsBase + I.sigma + I.greedyPackingOutput.length) →
        y.mem a = (Data.init I.encode : Data 18).mem a) := by
  obtain ⟨hval, hw⟩ := hfit
  unfold packingCode
  obtain ⟨x₁, hx₁_exec, hx₁_fix, hx₁_nz, hx₁_mem⟩ :=
    permHeaderCode_spec I (hw.of_le (by omega))
  set outBase := I.wsBase + I.sigma
  let x₁a := x₁.set out outBase
  have hx₁a_exec : ExecWithin w (ram[ out ← wsBase + sigma ]) x₁ x₁a 1 := by
    have hf : Fits w (I.wsBase + I.sigma) := hw.of_le (by simp [BudgetInstance.wsBase_eq]; omega)
    wram_exec [hx₁_fix.r_wsBase, hx₁_fix.r_sigma, hf]
  let x₁b := x₁a.set outCnt 0
  have hx₁b_exec : ExecWithin (B := .standard) w (ram[ outCnt ← #0 ]) x₁a x₁b 1 :=
    ExecWithin.const (hw.of_le (by omega))
  let x₂ := x₁b.set nextAllowed 0
  have hx₂_exec : ExecWithin (B := .standard) w (ram[ nextAllowed ← #0 ]) x₁b x₂ 1 :=
    ExecWithin.const (hw.of_le (by omega))
  have hx₂_fix : PermFixedRegs I x₂ :=
    ((hx₁_fix.set_of_gt (by decide) _).set_of_gt (by decide) _).set_of_gt (by decide) _
  by_cases hlt : I.txt.length < I.pat.length
  · have hcond : (Cond.lt txtLen patLen).Holds x₂ := by
      simp [Cond.holds_lt, hx₂_fix.r_txtLen, hx₂_fix.r_patLen, hlt]
    let y := x₂.write outBase 0
    have hbr : ExecWithin (B := .standard) w
        (ram[ if txtLen < patLen then [ *out ← outCnt ] else [
          if patLen = zero then [ *out ← outCnt ] else [
            ⟪permSetupCode⟫;
            if nz = zero then [
              outCnt ← outCnt + one; addr ← out + outCnt; *addr ← zero; nextAllowed ← patLen
            ] else [ zero ← zero ];
            lim ← txtLen - patLen; idx ← #0;
            while idx < lim do [
              ⟪permShiftCode⟫;
              if nz = zero then [
                if idx < nextAllowed then [ zero ← zero ] else [
                  outCnt ← outCnt + one; addr ← out + outCnt; *addr ← idx;
                  nextAllowed ← idx + patLen
                ]
              ] else [ zero ← zero ]
            ];
            *out ← outCnt ] ] ]) x₂ y 2 := by
      refine ExecWithin.branch_pos hcond ?_
      have ho : x₂.regs out = outBase := by simp +decide [x₂, x₁b, x₁a]
      have hc : x₂.regs outCnt = 0 := by simp +decide [x₂, x₁b]
      simpa only [y, ho, hc] using (ExecWithin.store (B := .standard) (w := w) (x := x₂)
        (a := out) (s := outCnt))
    have hnil : I.greedyPackingOutput = [] := I.greedyPackingOutput_of_not (by omega)
    refine ⟨y, (hx₁_exec.seq (hx₁a_exec.seq (hx₁b_exec.seq (hx₂_exec.seq hbr)))).mono (by omega),
      ?_, by simp +decide [y, x₂, x₁b, x₁a, outBase],
      hw.of_le (by
        simp +decide [y, x₂, x₁b, x₁a, outBase, hnil, BudgetInstance.wsBase_eq]; omega), ?_⟩
    · rw [hnil, outputList_eq_iff]
      exact ⟨by simp +decide [y, x₂, x₁b, x₁a], Block.holdsList_nil _ _⟩
    · intro a _ hnotout
      simp only [y, Data.write_mem, x₂, x₁b, x₁a, Data.set_mem, hx₁_mem]
      rw [Function.update_of_ne]
      intro ha_eq; exact hnotout ⟨by omega, by omega⟩
  · have hmn : I.pat.length ≤ I.txt.length := by omega
    have hcond : ¬(Cond.lt txtLen patLen).Holds x₂ := by
      simp [Cond.holds_lt, hx₂_fix.r_txtLen, hx₂_fix.r_patLen, hmn]
    by_cases hm0 : I.pat.length = 0
    · have hcond0 : (Cond.eq patLen zero).Holds x₂ := by
        simp [Cond.holds_eq, hx₂_fix.r_patLen, hx₂_fix.r_zero, hm0]
      let y := x₂.write outBase 0
      have hbr0 : ExecWithin (B := .standard) w
          (ram[ if patLen = zero then [ *out ← outCnt ] else [
            ⟪permSetupCode⟫;
            if nz = zero then [
              outCnt ← outCnt + one; addr ← out + outCnt; *addr ← zero; nextAllowed ← patLen
            ] else [ zero ← zero ];
            lim ← txtLen - patLen; idx ← #0;
            while idx < lim do [
              ⟪permShiftCode⟫;
              if nz = zero then [
                if idx < nextAllowed then [ zero ← zero ] else [
                  outCnt ← outCnt + one; addr ← out + outCnt; *addr ← idx;
                  nextAllowed ← idx + patLen
                ]
              ] else [ zero ← zero ]
            ];
            *out ← outCnt ] ]) x₂ y 2 := by
        refine ExecWithin.branch_pos hcond0 ?_
        have ho : x₂.regs out = outBase := by simp +decide [x₂, x₁b, x₁a]
        have hc : x₂.regs outCnt = 0 := by simp +decide [x₂, x₁b]
        simpa only [y, ho, hc] using (ExecWithin.store (B := .standard) (w := w) (x := x₂)
          (a := out) (s := outCnt))
      have hbr := ExecWithin.branch_neg (pos := ram[ *out ← outCnt ]) hcond hbr0
      have hnil : I.greedyPackingOutput = [] := I.greedyPackingOutput_of_not (by omega)
      refine ⟨y, (hx₁_exec.seq (hx₁a_exec.seq (hx₁b_exec.seq (hx₂_exec.seq hbr)))).mono (by omega),
        ?_, by simp +decide [y, x₂, x₁b, x₁a, outBase],
        hw.of_le (by
          simp +decide [y, x₂, x₁b, x₁a, outBase, hnil, BudgetInstance.wsBase_eq]; omega),
        ?_⟩
      · rw [hnil, outputList_eq_iff]
        exact ⟨by simp +decide [y, x₂, x₁b, x₁a], Block.holdsList_nil _ _⟩
      · intro a _ hnotout
        simp only [y, Data.write_mem, x₂, x₁b, x₁a, Data.set_mem, hx₁_mem]
        rw [Function.update_of_ne]
        intro ha_eq; exact hnotout ⟨by omega, by omega⟩
    · have hm_pos : 0 < I.pat.length := by omega
      have hcond0 : ¬(Cond.eq patLen zero).Holds x₂ := by
        simp [Cond.holds_eq, hx₂_fix.r_patLen, hx₂_fix.r_zero, hm0]
      obtain ⟨x₃, hx₃_exec, hx₃_fix, hx₃_dm, hx₃_nz, hx₃_out, hx₃_cnt, hx₃_na, hx₃_fr⟩ :=
        permSetupCode_spec hval hmn hw x₂ hx₂_fix (by simp +decide [x₂, x₁b, x₁a, hx₁_nz])
          (by rw [show x₂.mem = (Data.init I.encode : Data 18).mem from hx₁_mem];
              exact init_holdsList_pat I)
          (by rw [show x₂.mem = (Data.init I.encode : Data 18).mem from hx₁_mem];
              exact init_holdsList_txt I)
      let prefMatches (k : ℕ) : List ℕ :=
        (List.range (k + 1)).filter fun j ↦
          decide (freq (window (I.txtFin hval) j (I.patFin hval).length) = freq (I.patFin hval))
      let prefAcc (k : ℕ) : List ℕ × ℕ :=
        streamFold I.pat.length ([], 0) (prefMatches k)
      have hpref_len : ∀ k, (prefAcc k).1.length ≤ k + 1 := fun k ↦ by
        have h1 := streamFold_len_le I.pat.length (prefMatches k) [] 0
        have h2 : (prefMatches k).length ≤ k + 1 :=
          (List.length_filter_le _ _).trans (by simp)
        simp only [List.length_nil, zero_add] at h1
        change (streamFold I.pat.length ([], 0) (prefMatches k)).1.length ≤ k + 1
        omega
      have hpref0 : prefMatches 0 =
          if freq (window (I.txtFin hval) 0 (I.patFin hval).length) = freq (I.patFin hval) then
            [0]
          else [] := by
        simp only [prefMatches, List.range_succ, List.range_zero, List.nil_append, List.filter_cons,
          List.filter_nil, decide_eq_true_eq]
      have hmatch0_iff : x₃.regs nz = 0 ↔
          freq (window (I.txtFin hval) 0 (I.patFin hval).length) = freq (I.patFin hval) := by
        rw [hx₃_nz, ← freq_window_eq_iff_nonzeroCount_zero]
      have hx₃_out' : x₃.regs out = outBase := hx₃_out.trans (by simp +decide [x₂, x₁b, x₁a])
      have hx₃_cnt' : x₃.regs outCnt = 0 := hx₃_cnt.trans (by simp +decide [x₂, x₁b])
      have hx₃_na' : x₃.regs nextAllowed = 0 := hx₃_na.trans (by simp +decide [x₂])
      obtain ⟨x₄, hx₄_exec, hx₄_fix, hx₄_dm, hx₄_nz, hx₄_out, hx₄_cnt, hx₄_na, hx₄_list, hx₄_fr⟩ :
          ∃ x₄, ExecWithin (B := .standard) w
            (ram[ if nz = zero then [
                outCnt ← outCnt + one; addr ← out + outCnt; *addr ← zero; nextAllowed ← patLen
              ] else [ zero ← zero ] ]) x₃ x₄ 6 ∧
            PermFixedRegs I x₄ ∧
            DeltaMem I I.wsBase (parikhDiff (I.txtFin hval) (I.patFin hval) 0) x₄.mem ∧
            x₄.regs nz = x₃.regs nz ∧
            x₄.regs out = outBase ∧
            x₄.regs outCnt = (prefAcc 0).1.length ∧
            x₄.regs nextAllowed = (prefAcc 0).2 ∧
            Block.HoldsList (outBase + 1) (prefAcc 0).1 x₄.mem ∧
            ∀ a, ¬(I.wsBase ≤ a ∧ a < I.wsBase + I.sigma) →
              ¬(outBase + 1 ≤ a ∧ a < outBase + 1 + (prefAcc 0).1.length) →
              x₄.mem a = (Data.init I.encode : Data 18).mem a := by
        by_cases hz0 : x₃.regs nz = 0
        · have hp0 : prefAcc 0 = ([0], I.pat.length) := by
            simp only [prefAcc, hpref0, ite_eq_left (hmatch0_iff.mp hz0), streamFold, Nat.zero_le,
              ↓reduceIte, List.nil_append, zero_add]
          let x₄ := (((x₃.set outCnt 1).set addr (outBase + 1)).write (outBase + 1) 0).set
            nextAllowed I.pat.length
          have hstep : ExecWithin (B := .standard) w
              (ram[ if nz = zero then [
                  outCnt ← outCnt + one; addr ← out + outCnt; *addr ← zero; nextAllowed ← patLen
                ] else [ zero ← zero ] ]) x₃ x₄ 6 := by
            have hc : (Cond.eq nz zero).Holds x₃ := by simp [Cond.holds_eq, hz0, hx₃_fix.r_zero]
            have hbody : ExecWithin w
                (ram[ outCnt ← outCnt + one; addr ← out + outCnt; *addr ← zero;
                  nextAllowed ← patLen ]) x₃ x₄ 4 := by
              wram_exec [hx₃_cnt', hx₃_fix.r_one, hx₃_out', hx₃_fix.r_zero, hx₃_fix.r_patLen,
                hw.of_le (by omega : 1 ≤ _),
                hw.of_le (by simp [outBase, BudgetInstance.wsBase_eq]; omega : outBase + 1 ≤ _)]
            exact (ExecWithin.branch_pos hc hbody).mono (by omega)
          refine ⟨x₄, hstep,
            ((((hx₃_fix.set_of_gt (by decide) _).set_of_gt (by decide) _).write _ _).set_of_gt
              (by decide) _), ?_, by simp +decide [x₄], by simp +decide [x₄, hx₃_out'],
            by simp +decide [x₄, hp0], by simp +decide [x₄, hp0], ?_, ?_⟩
          · exact hx₃_dm.frame fun c ↦ by
              simp only [x₄, Data.set_mem, Data.write_mem]
              rw [Function.update_of_ne (by simp [outBase]; omega)]
          · rw [hp0]
            have hbl := (Block.holdsList_nil (outBase + 1) x₃.mem).append_one 0
            simpa only [x₄, Data.set_mem, Data.write_mem, List.nil_append, List.length_nil,
              add_zero] using hbl
          · intro a ha1 ha2
            rw [hp0] at ha2
            simp only [x₄, Data.set_mem, Data.write_mem]
            rw [Function.update_of_ne (by simp at ha2; omega), hx₃_fr a ha1,
              show x₂.mem = (Data.init I.encode : Data 18).mem from hx₁_mem]
        · have hp0 : prefAcc 0 = ([], 0) := by
            simp only [prefAcc, hpref0, ite_eq_right (fun h ↦ hz0 (hmatch0_iff.mpr h)), streamFold]
          let x₄ := x₃.set zero 0
          have hstep : ExecWithin (B := .standard) w
              (ram[ if nz = zero then [
                  outCnt ← outCnt + one; addr ← out + outCnt; *addr ← zero; nextAllowed ← patLen
                ] else [ zero ← zero ] ]) x₃ x₄ 6 := by
            have hc : ¬(Cond.eq nz zero).Holds x₃ := by simp [Cond.holds_eq, hz0, hx₃_fix.r_zero]
            have hcp : ExecWithin (B := .standard) w (ram[ zero ← zero ]) x₃ x₄ 1 := by
              simpa only [x₄, hx₃_fix.r_zero] using
                (ExecWithin.copy (B := .standard) (w := w) (x := x₃) (d := zero) (s := zero))
            exact (ExecWithin.branch_neg hc hcp).mono (by omega)
          refine ⟨x₄, hstep, hx₃_fix.set_zero, by simpa [x₄] using hx₃_dm, by simp +decide [x₄],
            by simp +decide [x₄, hx₃_out'], by simp +decide [x₄, hx₃_cnt', hp0],
            by simp +decide [x₄, hx₃_na', hp0], by rw [hp0]; exact Block.holdsList_nil _ _, ?_⟩
          intro a ha1 _
          change x₃.mem a = _
          rw [hx₃_fr a ha1, show x₂.mem = (Data.init I.encode : Data 18).mem from hx₁_mem]
      let x₄a := x₄.set lim (I.txt.length - I.pat.length)
      have hx₄a_exec : ExecWithin w (ram[ lim ← txtLen - patLen ]) x₄ x₄a 1 := by
        wram_exec [hx₄_fix.r_txtLen, hx₄_fix.r_patLen,
          hw.of_le (by omega : I.txt.length - I.pat.length ≤ _)]
      let x₅ := x₄a.set idx 0
      have hx₅_exec : ExecWithin (B := .standard) w (ram[ idx ← #0 ]) x₄a x₅ 1 :=
        ExecWithin.const (hw.of_le (by omega))
      let P4 (k : ℕ) (s : Data 18) : Prop :=
        k ≤ I.txt.length - I.pat.length ∧
        PermFixedRegs I s ∧
        s.regs lim = I.txt.length - I.pat.length ∧
        s.regs out = outBase ∧
        s.regs outCnt = (prefAcc k).1.length ∧
        s.regs nextAllowed = (prefAcc k).2 ∧
        DeltaMem I I.wsBase (parikhDiff (I.txtFin hval) (I.patFin hval) k) s.mem ∧
        s.regs nz = nonzeroCount (parikhDiff (I.txtFin hval) (I.patFin hval) k) ∧
        Block.HoldsList (outBase + 1) (prefAcc k).1 s.mem ∧
        ∀ a, ¬(I.wsBase ≤ a ∧ a < I.wsBase + I.sigma) →
          ¬(outBase + 1 ≤ a ∧ a < outBase + 1 + (prefAcc k).1.length) →
          s.mem a = (Data.init I.encode : Data 18).mem a
      obtain ⟨y1, hy1_exec, hy1_P, _⟩ := ExecWithin.loop_count
        (w := w) (N := I.txt.length - I.pat.length) (T := 39) (index := idx) (limit := lim) P4
        (fun s hs ↦ hs.2.2.1)
        (fun s hs hlt ↦ by
          obtain ⟨hk_le, hfix_s, hlim_s, hout_s, hcnt_s, hna_s, hdm_s, hnz_s, hlist_s, hfr_s⟩ := hs
          set i := s.regs idx
          have hi_lt : i + I.pat.length < I.txt.length := by omega
          have htxt_s : Block.HoldsList (4 + I.pat.length) I.txt s.mem :=
            (init_holdsList_txt I).frame fun a ha1 ha2 ↦
              hfr_s a (by simp [BudgetInstance.wsBase_eq]; omega)
                (by simp [outBase, BudgetInstance.wsBase_eq]; omega)
          obtain ⟨s₁, hs₁_exec, hs₁_fix, hs₁_idx, hs₁_dm, hs₁_nz, hs₁_lim, hs₁_out, hs₁_cnt,
            hs₁_na, hs₁_fr⟩ := permShiftCode_spec hval hi_lt hw s hfix_s rfl hdm_s hnz_s htxt_s
          have hs₁_list : Block.HoldsList (outBase + 1) (prefAcc i).1 s₁.mem :=
            hlist_s.frame fun a ha1 ha2 ↦ hs₁_fr a (by omega)
          have hmatch_next : s₁.regs nz = 0 ↔
              freq (window (I.txtFin hval) (i + 1) (I.patFin hval).length) =
                freq (I.patFin hval) := by
            rw [hs₁_nz, ← freq_window_eq_iff_nonzeroCount_zero]
          have hpref_succ : prefMatches (i + 1) =
              if freq (window (I.txtFin hval) (i + 1) (I.patFin hval).length) =
                  freq (I.patFin hval) then
                prefMatches i ++ [i + 1]
              else prefMatches i := by
            simp only [prefMatches, List.range_succ, List.filter_append, List.filter_cons,
              List.filter_nil, decide_eq_true_eq]
            split_ifs <;> simp
          by_cases hnz1 : s₁.regs nz = 0
          · have hpm_eq : prefMatches (i + 1) = prefMatches i ++ [i + 1] := by
              rw [hpref_succ, ite_eq_left (hmatch_next.mp hnz1)]
            have hacc_step : prefAcc (i + 1) =
                if (prefAcc i).2 ≤ i + 1 then ((prefAcc i).1 ++ [i + 1], i + 1 + I.pat.length)
                else prefAcc i := by
              simp only [prefAcc, hpm_eq, streamFold_append]
              rcases hpa : streamFold I.pat.length ([], 0) (prefMatches i) with ⟨em, na⟩
              simp [streamFold]
            by_cases hskip : i + 1 < (prefAcc i).2
            · have hacc_eq : prefAcc (i + 1) = prefAcc i := by
                rw [hacc_step, ite_eq_right (by omega)]
              let z := s₁.set zero 0
              have hchk : ExecWithin (B := .standard) w
                  (ram[ if nz = zero then [
                    if idx < nextAllowed then [ zero ← zero ] else [
                      outCnt ← outCnt + one; addr ← out + outCnt; *addr ← idx;
                      nextAllowed ← idx + patLen
                    ]
                  ] else [ zero ← zero ] ]) s₁ z 9 := by
                have hc1 : (Cond.eq nz zero).Holds s₁ := by
                  simp [Cond.holds_eq, hnz1, hs₁_fix.r_zero]
                have hc2 : (Cond.lt idx nextAllowed).Holds s₁ := by
                  simp [Cond.holds_lt, hs₁_idx, hs₁_na, hna_s, hskip]
                have hcp : ExecWithin (B := .standard) w (ram[ zero ← zero ]) s₁ z 1 := by
                  simpa only [z, hs₁_fix.r_zero] using
                    (ExecWithin.copy (B := .standard) (w := w) (x := s₁) (d := zero) (s := zero))
                exact (ExecWithin.branch_pos hc1 (ExecWithin.branch_pos hc2 hcp)).mono (by omega)
              refine ⟨z, (hs₁_exec.seq hchk).mono (by omega), ?_, by simp +decide [z, hs₁_idx]⟩
              refine ⟨by omega, hs₁_fix.set_zero, by simp +decide [z, hs₁_lim, hlim_s],
                by simp +decide [z, hs₁_out, hout_s], by simp +decide [z, hs₁_cnt, hcnt_s, hacc_eq],
                by simp +decide [z, hs₁_na, hna_s, hacc_eq], by simpa [z] using hs₁_dm,
                by simp +decide [z, hs₁_nz], by rw [hacc_eq]; simpa [z] using hs₁_list, ?_⟩
              intro a ha1 ha2
              rw [hacc_eq] at ha2
              exact (hs₁_fr a ha1).trans (hfr_s a ha1 ha2)
            · have hallow : (prefAcc i).2 ≤ i + 1 := by omega
              have hacc_eq :
                  prefAcc (i + 1) = ((prefAcc i).1 ++ [i + 1], i + 1 + I.pat.length) := by
                rw [hacc_step, ite_eq_left hallow]
              have hlen_le : (prefAcc i).1.length ≤ i + 1 := hpref_len i
              let c' := (prefAcc i).1.length + 1
              let z := (((s₁.set outCnt c').set addr (outBase + c')).write (outBase + c')
                (i + 1)).set nextAllowed (i + 1 + I.pat.length)
              have hchk : ExecWithin (B := .standard) w
                  (ram[ if nz = zero then [
                    if idx < nextAllowed then [ zero ← zero ] else [
                      outCnt ← outCnt + one; addr ← out + outCnt; *addr ← idx;
                      nextAllowed ← idx + patLen
                    ]
                  ] else [ zero ← zero ] ]) s₁ z 9 := by
                have hc1 : (Cond.eq nz zero).Holds s₁ := by
                  simp [Cond.holds_eq, hnz1, hs₁_fix.r_zero]
                have hc2 : ¬(Cond.lt idx nextAllowed).Holds s₁ := by
                  simp [Cond.holds_lt, hs₁_idx, hs₁_na, hna_s, hallow]
                have hbody : ExecWithin w
                    (ram[ outCnt ← outCnt + one; addr ← out + outCnt; *addr ← idx;
                      nextAllowed ← idx + patLen ]) s₁ z 4 := by
                  have hf_oc : Fits w ((prefAcc i).1.length + 1) := hw.of_le (by omega)
                  have hf_addr : Fits w (outBase + ((prefAcc i).1.length + 1)) :=
                    hw.of_le (by simp [outBase, BudgetInstance.wsBase_eq]; omega)
                  have hf_na : Fits w (i + 1 + I.pat.length) := hw.of_le (by omega)
                  wram_exec [hs₁_cnt, hcnt_s, hs₁_fix.r_one, hs₁_out, hout_s, hs₁_idx,
                    hs₁_fix.r_patLen, hf_oc, hf_addr, hf_na]
                exact (ExecWithin.branch_pos hc1 (ExecWithin.branch_neg hc2 hbody)).mono (by omega)
              refine ⟨z, (hs₁_exec.seq hchk).mono (by omega), ?_, by simp +decide [z, hs₁_idx]⟩
              refine ⟨by omega,
                ((((hs₁_fix.set_of_gt (by decide) _).set_of_gt (by decide) _).write _ _).set_of_gt
                  (by decide) _),
                by simp +decide [z, hs₁_lim, hlim_s], by simp +decide [z, hs₁_out, hout_s],
                by simp +decide [z, hacc_eq, c'], by simp +decide [z, hacc_eq], ?_,
                by simp +decide [z, hs₁_nz], ?_, ?_⟩
              · exact hs₁_dm.frame fun c ↦ by
                  simp only [z, Data.set_mem, Data.write_mem]
                  rw [Function.update_of_ne (by simp [outBase, c']; omega)]
              · rw [hacc_eq]
                have haddr_eq : outBase + c' = outBase + 1 + (prefAcc i).1.length := by omega
                simpa only [z, Data.set_mem, Data.write_mem, haddr_eq] using
                  hs₁_list.append_one (i + 1)
              · intro a ha1 ha2
                rw [hacc_eq] at ha2
                simp only [List.length_append, List.length_singleton] at ha2
                simp only [z, Data.set_mem, Data.write_mem]
                rw [Function.update_of_ne (by omega)]
                exact (hs₁_fr a ha1).trans (hfr_s a ha1 (by omega))
          · have hacc_eq : prefAcc (i + 1) = prefAcc i := by
              simp only [prefAcc, hpref_succ, ite_eq_right (fun h ↦ hnz1 (hmatch_next.mpr h))]
            let z := s₁.set zero 0
            have hchk : ExecWithin (B := .standard) w
                (ram[ if nz = zero then [
                  if idx < nextAllowed then [ zero ← zero ] else [
                    outCnt ← outCnt + one; addr ← out + outCnt; *addr ← idx;
                    nextAllowed ← idx + patLen
                  ]
                ] else [ zero ← zero ] ]) s₁ z 9 := by
              have hc : ¬(Cond.eq nz zero).Holds s₁ := by
                simp [Cond.holds_eq, hnz1, hs₁_fix.r_zero]
              have hcp : ExecWithin (B := .standard) w (ram[ zero ← zero ]) s₁ z 1 := by
                simpa only [z, hs₁_fix.r_zero] using
                  (ExecWithin.copy (B := .standard) (w := w) (x := s₁) (d := zero) (s := zero))
              exact (ExecWithin.branch_neg hc hcp).mono (by omega)
            refine ⟨z, (hs₁_exec.seq hchk).mono (by omega), ?_, by simp +decide [z, hs₁_idx]⟩
            refine ⟨by omega, hs₁_fix.set_zero, by simp +decide [z, hs₁_lim, hlim_s],
              by simp +decide [z, hs₁_out, hout_s], by simp +decide [z, hs₁_cnt, hcnt_s, hacc_eq],
              by simp +decide [z, hs₁_na, hna_s, hacc_eq], by simpa [z] using hs₁_dm,
              by simp +decide [z, hs₁_nz], by rw [hacc_eq]; simpa [z] using hs₁_list, ?_⟩
            intro a ha1 ha2
            rw [hacc_eq] at ha2
            exact (hs₁_fr a ha1).trans (hfr_s a ha1 ha2))
        (x := x₅) (by simp +decide [x₅])
        ⟨Nat.zero_le _, (hx₄_fix.set_of_gt (by decide) _).set_of_gt (by decide) _,
          by simp +decide [x₅, x₄a], by simp +decide [x₅, x₄a, hx₄_out],
          by simp +decide [x₅, x₄a, hx₄_cnt], by simp +decide [x₅, x₄a, hx₄_na],
          by simpa [x₅, x₄a] using hx₄_dm, by simp +decide [x₅, x₄a, hx₄_nz, hx₃_nz],
          by simpa [x₅, x₄a] using hx₄_list, fun a ha1 ha2 ↦ hx₄_fr a ha1 ha2⟩
      have hx₅_idx : x₅.regs idx = 0 := by simp +decide [x₅]
      rw [hx₅_idx, Nat.sub_zero] at hy1_exec
      let y := y1.write outBase (prefAcc (I.txt.length - I.pat.length)).1.length
      have hstore : ExecWithin (B := .standard) w (ram[ *out ← outCnt ]) y1 y 1 := by
        simpa only [y, hy1_P.2.2.2.1, hy1_P.2.2.2.2.1] using
          (ExecWithin.store (B := .standard) (w := w) (x := y1) (a := out) (s := outCnt))
      have hpref_all : prefMatches (I.txt.length - I.pat.length) = I.allMatches := by
        rw [I.allMatches_eq_permMatchAll hval]
        have h1 : (prefMatches (I.txt.length - I.pat.length)).Pairwise (· < ·) :=
          List.pairwise_lt_range.filter _
        have h2 : (permMatchAll (I.txtFin hval) (I.patFin hval)).Pairwise (· < ·) :=
          pairwise_lt_permMatchAll _ _
        have hplen := I.patFin_length hval
        have htlen := I.txtFin_length hval
        have hmem : ∀ j, j ∈ prefMatches (I.txt.length - I.pat.length) ↔
            j ∈ permMatchAll (I.txtFin hval) (I.patFin hval) := by
          intro j
          rw [mem_permMatchAll_iff]
          simp only [prefMatches, List.mem_filter, List.mem_range, decide_eq_true_eq]
          constructor
          · rintro ⟨hj, hfreq⟩; exact ⟨by omega, hfreq⟩
          · rintro ⟨hj, hfreq⟩; exact ⟨by omega, hfreq⟩
        have hperm := (List.perm_ext_iff_of_nodup (h1.imp ne_of_lt) (h2.imp ne_of_lt)).mpr hmem
        exact hperm.eq_of_pairwise' (h1.imp le_of_lt) (h2.imp le_of_lt)
      have hacc_final : (prefAcc (I.txt.length - I.pat.length)).1 = I.greedyPackingOutput := by
        simp only [prefAcc, hpref_all, streamFold_fst_eq, List.nil_append]
        unfold BudgetInstance.greedyPackingOutput
        rw [ite_eq_left ⟨hm_pos, hmn⟩]
      have hbr0 : ExecWithin (B := .standard) w
          (ram[ if patLen = zero then [ *out ← outCnt ] else [
            ⟪permSetupCode⟫;
            if nz = zero then [
              outCnt ← outCnt + one; addr ← out + outCnt; *addr ← zero; nextAllowed ← patLen
            ] else [ zero ← zero ];
            lim ← txtLen - patLen; idx ← #0;
            while idx < lim do [
              ⟪permShiftCode⟫;
              if nz = zero then [
                if idx < nextAllowed then [ zero ← zero ] else [
                  outCnt ← outCnt + one; addr ← out + outCnt; *addr ← idx;
                  nextAllowed ← idx + patLen
                ]
              ] else [ zero ← zero ]
            ];
            *out ← outCnt ] ]) x₂ y
          ((5 * I.sigma + 30 * I.pat.length + 9) + 6 + 1 + 1 +
            ((I.txt.length - I.pat.length) * 41 + 2) + 1 + 2) := by
        refine (ExecWithin.branch_neg hcond0
          (hx₃_exec.seq (hx₄_exec.seq (hx₄a_exec.seq (hx₅_exec.seq (hy1_exec.seq hstore)))))).mono
          (by omega)
      have hbr := ExecWithin.branch_neg (pos := ram[ *out ← outCnt ]) hcond hbr0
      have hout_len : I.greedyPackingOutput.length ≤ I.txt.length + 1 := by
        rw [← hacc_final]
        exact (hpref_len _).trans (by omega)
      refine ⟨y, (hx₁_exec.seq (hx₁a_exec.seq (hx₁b_exec.seq (hx₂_exec.seq hbr)))).mono (by omega),
        ?_, by simp +decide [y, hy1_P.2.2.2.1, outBase],
        hw.of_le (by simp +decide [y, hy1_P.2.2.2.1, outBase, BudgetInstance.wsBase_eq]; omega), ?_⟩
      · rw [outputList_eq_iff, show y.regs out = outBase by simp +decide [y, hy1_P.2.2.2.1]]
        refine ⟨by simp [y, hacc_final], ?_⟩
        rw [← hacc_final]
        exact hy1_P.2.2.2.2.2.2.2.2.1.frame fun a ha1 _ ↦ by
          simp only [y, Data.write_mem]
          rw [Function.update_of_ne (by omega)]
      · intro a ha1 ha2
        simp only [y, Data.write_mem]
        rw [Function.update_of_ne (by intro h; exact ha2 ⟨by omega, by omega⟩)]
        exact hy1_P.2.2.2.2.2.2.2.2.2 a ha1 (by rw [hacc_final]; omega)

/-- **Theorem 6 (second claim, `ComputesListInTime`)** (`thm:packing-time`, `main.tex:643-646`):
`packingProgram` computes `I.greedyPackingOutput` (`= greedyPackingList`) in `≤ 72 * n + 5 * σ + 47`
Word-RAM instructions whenever `m ≤ n`. -/
theorem packingProgram_computesListInTime :
    packingProgram.ComputesListInTime
      (fun _ I ↦ I.encode)
      (fun I _ ↦ 72 * I.txt.length + 5 * I.sigma + 47)
      (fun I w ↦ PermFits I w ∧ I.pat.length ≤ I.txt.length)
      BudgetInstance.greedyPackingOutput := by
  refine Code.computesListInTime_program packingCode out fun I w ⟨hfit, hmn⟩ _ ↦ ?_
  obtain ⟨y, hex, hout, _, hfit_out, _⟩ := packingCode_exec I hfit
  exact ⟨y, hex.mono (by omega), hout, hfit_out⟩

/-- Asymptotic `O(n + σ)` end-to-end time bound of Theorem 6 (`thm:packing-time`). -/
theorem packing_time_isBigO :
    (fun p : ℕ × ℕ ↦ ((72 * p.1 + 5 * p.2 + 47 : ℕ) : ℝ))
      =O[Filter.principal {p : ℕ × ℕ | 1 ≤ p.1 + p.2}]
      (fun p : ℕ × ℕ ↦ ((p.1 + p.2 : ℕ) : ℝ)) :=
  isBigO_linear_add fun _ ↦ le_rfl

/-- Asymptotic `O(σ)` working-space bound of Theorem 6 (`thm:packing-time`, `σ` words). -/
theorem packing_space_isBigO :
    (fun σ : ℕ ↦ ((σ : ℕ) : ℝ)) =O[⊤] (fun σ : ℕ ↦ (σ : ℝ)) :=
  isBigO_linear_mul (C := 1) fun σ ↦ by omega

end StreamingPacking

end Papers.arxiv_2601_09577
