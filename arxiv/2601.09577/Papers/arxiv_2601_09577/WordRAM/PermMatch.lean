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

public import Papers.arxiv_2601_09577.WordRAM.Common

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Word-RAM Implementation and Complexity of Algorithm 1 (Theorem 2)

This module implements Algorithm 1 (`alg:perm`, `main.tex:310-352`) and its all-matches enumeration
variant (Remark, `main.tex:393-396`) on the standard Word RAM (`Cslib.WordRAM`), proving
Theorem 2 (`thm:perm-time`, `main.tex:381-383`):

* **Time complexity**: `O(n + σ)` machine instructions (`≤ 62 * n + 5 * σ + 37` for decision,
  `≤ 68 * n + 5 * σ + 43` for all-matches enumeration whenever `m ≤ n`).
* **Space complexity**: strictly `σ` words of auxiliary working memory `[wsBase, wsBase + σ)`
  storing the shifted Parikh-difference array `Δ(c) + (m + 1)` (`O(σ)` space), leaving all other
  non-output memory addresses unchanged.

The shared sliding-window primitives (`permHeaderCode`, `permSetupCode`, `permShiftCode`) are also
reused directly by `WordRAM.Packing` for Theorem 6.

## Main definitions

* `Papers.arxiv_2601_09577.PermReg`: 18-register allocation (`Fin 18`) for Algorithm 1 and its
  enumeration / streaming packing extensions.
* `Papers.arxiv_2601_09577.decDeltaCode` and `incDeltaCode`: `O(1)` Word-RAM zero-crossing
  update primitives (`main.tex:295-302`).
* `Papers.arxiv_2601_09577.permMatchCode`, `permMatchProgram`: decision Word-RAM program for
  Algorithm 1.
* `Papers.arxiv_2601_09577.permMatchesCode`, `permMatchesProgram`: all-matches enumeration
  Word-RAM program (Remark, `main.tex:393-396`).

## Main results

* `permMatchCode_exec` and `permMatchProgram_computesInTime` (Theorem 2, `thm:perm-time`):
  exact linear `O(n + σ)` instruction count, functional equivalence with `permMatchDecide`, and
  exact `σ`-word auxiliary memory frame (`O(σ)` space).
* `permMatchesCode_exec` and `permMatchesProgram_computesListInTime`: all-matches enumeration in
  `O(n + σ)` time and `σ` words of working space outside the output array.
* `permMatch_time_isBigO` and `permMatch_space_isBigO`: asymptotic `Asymptotics.IsBigO` forms of
  Theorem 2.
-/

public section

namespace Papers.arxiv_2601_09577

open Cslib.WordRAM

namespace PermReg

/-- Constant `0`. -/
abbrev zero : Fin 18 := 0
/-- Constant `1`. -/
abbrev one : Fin 18 := 1
/-- Alphabet size `σ`. -/
abbrev sigma : Fin 18 := 2
/-- Pattern length `m = |P|`. -/
abbrev patLen : Fin 18 := 3
/-- Text length `n = |T|`. -/
abbrev txtLen : Fin 18 := 4
/-- Base address `4` of `pat` in input memory. -/
abbrev patBase : Fin 18 := 5
/-- Base address `4 + m` of `txt` in input memory. -/
abbrev txtBase : Fin 18 := 6
/-- Base address `4 + m + n` of the `σ`-word Parikh-difference workspace. -/
abbrev wsBase : Fin 18 := 7
/-- Zero-difference threshold `m + 1` (memory cell holds `Δ(c) + (m + 1)`). -/
abbrev thresh : Fin 18 := 8
/-- Current loop index. -/
abbrev idx : Fin 18 := 9
/-- Current loop upper limit. -/
abbrev lim : Fin 18 := 10
/-- Nonzero coordinate counter `nz`. -/
abbrev nz : Fin 18 := 11
/-- Currently loaded symbol `c`. -/
abbrev ch : Fin 18 := 12
/-- Scratch address register. -/
abbrev addr : Fin 18 := 13
/-- Scratch value register. -/
abbrev val : Fin 18 := 14
/-- Output register (`0/1` for decision, or output-list base address for enumeration/packing). -/
abbrev out : Fin 18 := 15
/-- Count of emitted output indices (used by enumeration and streaming packing). -/
abbrev outCnt : Fin 18 := 16
/-- Next allowed match start index (used by streaming packing in `WordRAM.Packing`). -/
abbrev nextAllowed : Fin 18 := 17

end PermReg

open PermReg

/-- Memory representation invariant: for every `c : Fin I.sigma`, working memory cell
`mem (ws + c)` stores the shifted Parikh difference `Δ(c) + (m + 1)`. -/
def DeltaMem (I : BudgetInstance) (ws : ℕ) (Δ : Fin I.sigma → ℤ) (mem : ℕ → ℕ) : Prop :=
  ∀ c : Fin I.sigma, (mem (ws + c.val) : ℤ) = Δ c + ((I.pat.length + 1 : ℕ) : ℤ)

/-- `DeltaMem` is preserved by any memory update that leaves `[ws, ws + σ)` unchanged. -/
theorem DeltaMem.frame {I : BudgetInstance} {ws : ℕ} {Δ : Fin I.sigma → ℤ} {m₁ m₂ : ℕ → ℕ}
    (h : DeltaMem I ws Δ m₁) (heq : ∀ c : Fin I.sigma, m₂ (ws + c.val) = m₁ (ws + c.val)) :
    DeltaMem I ws Δ m₂ := fun c ↦ by
  rw [heq c]; exact h c

/-- Constant-time decrement update primitive (`main.tex:295-302`): decrements `mem[wsBase + ch]`
by `1` and updates `nz` if the value crosses `thresh = m + 1`. -/
def decDeltaCode : Code .standard 18 :=
  ram[
    addr ← wsBase + ch;
    val ← *addr;
    if val = thresh then [ nz ← nz + one ] else [ zero ← zero ];
    val ← val - one;
    *addr ← val;
    if val = thresh then [ nz ← nz - one ] else [ zero ← zero ]
  ]

/-- Constant-time increment update primitive (`main.tex:295-302`): increments `mem[wsBase + ch]`
by `1` and updates `nz` if the value crosses `thresh = m + 1`. -/
def incDeltaCode : Code .standard 18 :=
  ram[
    addr ← wsBase + ch;
    val ← *addr;
    if val = thresh then [ nz ← nz + one ] else [ zero ← zero ];
    val ← val + one;
    *addr ← val;
    if val = thresh then [ nz ← nz - one ] else [ zero ← zero ]
  ]

/-- Header loading routine: populates `zero`, `one`, `sigma`, `patLen`, `txtLen`, `patBase`,
`txtBase`, `wsBase`, `thresh`, and `nz = 0` from `Data.init I.encode`. -/
def permHeaderCode : Code .standard 18 :=
  ram[
    zero ← #0; one ← #1;
    addr ← #1; sigma ← *addr;
    addr ← #2; patLen ← *addr;
    addr ← #3; txtLen ← *addr;
    patBase ← #4; txtBase ← patBase + patLen;
    wsBase ← txtBase + txtLen; thresh ← patLen + one; nz ← #0
  ]

/-- Initialization of the shifted Parikh-difference workspace for `W_0` (`main.tex:316-331`):
fills `mem[wsBase .. wsBase + σ)` with `m + 1`, subtracts `pat`, and adds `txt[0..m-1]`. -/
def permSetupCode : Code .standard 18 :=
  ram[
    idx ← #0;
    while idx < sigma do [ addr ← wsBase + idx; *addr ← thresh; idx ← idx + one ];
    idx ← #0;
    while idx < patLen do [
      addr ← patBase + idx; ch ← *addr; ⟪decDeltaCode⟫; idx ← idx + one
    ];
    idx ← #0;
    while idx < patLen do [
      addr ← txtBase + idx; ch ← *addr; ⟪incDeltaCode⟫; idx ← idx + one
    ]
  ]

/-- Single sliding-window shift from `W_{idx}` to `W_{idx+1}` (`main.tex:337-347`), advancing
`idx ← idx + 1`. -/
def permShiftCode : Code .standard 18 :=
  ram[
    addr ← txtBase + idx; ch ← *addr; ⟪decDeltaCode⟫;
    addr ← txtBase + idx; addr ← addr + patLen; ch ← *addr; ⟪incDeltaCode⟫;
    idx ← idx + one
  ]

/-- Structured Word-RAM code for Algorithm 1 (decision version, `alg:perm`, `main.tex:310-352`). -/
def permMatchCode : Code .standard 18 :=
  ram[
    ⟪permHeaderCode⟫;
    out ← #0;
    if txtLen < patLen then [ zero ← zero ] else [
      ⟪permSetupCode⟫;
      if nz = zero then [ out ← one ] else [ zero ← zero ];
      lim ← txtLen - patLen; idx ← #0;
      while idx < lim do [
        ⟪permShiftCode⟫;
        if nz = zero then [ out ← one ] else [ zero ← zero ]
      ]
    ]
  ]

/-- Flat Word-RAM program for Algorithm 1 (decision version), halting with `out ∈ {0, 1}`. -/
def permMatchProgram : Program .standard 18 :=
  permMatchCode.program out

/-- Structured Word-RAM code for Algorithm 1's all-matches enumeration variant
(Remark, `main.tex:393-396`), writing the length-prefixed match list at `wsBase + σ`. -/
def permMatchesCode : Code .standard 18 :=
  ram[
    ⟪permHeaderCode⟫;
    out ← wsBase + sigma; outCnt ← #0;
    if txtLen < patLen then [ *out ← outCnt ] else [
      ⟪permSetupCode⟫;
      if nz = zero then [ outCnt ← outCnt + one; addr ← out + outCnt; *addr ← zero ]
      else [ zero ← zero ];
      lim ← txtLen - patLen; idx ← #0;
      while idx < lim do [
        ⟪permShiftCode⟫;
        if nz = zero then [ outCnt ← outCnt + one; addr ← out + outCnt; *addr ← idx ]
        else [ zero ← zero ]
      ];
      *out ← outCnt
    ]
  ]

/-- Flat Word-RAM program for Algorithm 1's all-matches enumeration variant. -/
def permMatchesProgram : Program .standard 18 :=
  permMatchesCode.program out

/-- Word-size admissibility predicate for `permMatchProgram` and `permMatchesProgram`. -/
@[expose] def PermFits (I : BudgetInstance) (w : ℕ) : Prop :=
  I.Valid ∧ Fits w (4 + 2 * I.pat.length + 2 * I.txt.length + I.sigma + 2)

/-- Fixed-register invariant shared across all loops of Algorithm 1 and streaming packing. -/
structure PermFixedRegs (I : BudgetInstance) (x : Data 18) : Prop where
  /-- `regs zero = 0`. -/
  r_zero : x.regs zero = 0
  /-- `regs one = 1`. -/
  r_one : x.regs one = 1
  /-- `regs sigma = I.sigma`. -/
  r_sigma : x.regs sigma = I.sigma
  /-- `regs patLen = I.pat.length`. -/
  r_patLen : x.regs patLen = I.pat.length
  /-- `regs txtLen = I.txt.length`. -/
  r_txtLen : x.regs txtLen = I.txt.length
  /-- `regs patBase = 4`. -/
  r_patBase : x.regs patBase = 4
  /-- `regs txtBase = 4 + I.pat.length`. -/
  r_txtBase : x.regs txtBase = 4 + I.pat.length
  /-- `regs wsBase = I.wsBase`. -/
  r_wsBase : x.regs wsBase = I.wsBase
  /-- `regs thresh = I.pat.length + 1`. -/
  r_thresh : x.regs thresh = I.pat.length + 1

theorem PermFixedRegs.of_eq {I : BudgetInstance} {x y : Data 18}
    (hx : PermFixedRegs I x) (h : ∀ r : Fin 18, r.val ≤ 8 → y.regs r = x.regs r) :
    PermFixedRegs I y where
  r_zero := (h zero (by decide)).trans hx.r_zero
  r_one := (h one (by decide)).trans hx.r_one
  r_sigma := (h sigma (by decide)).trans hx.r_sigma
  r_patLen := (h patLen (by decide)).trans hx.r_patLen
  r_txtLen := (h txtLen (by decide)).trans hx.r_txtLen
  r_patBase := (h patBase (by decide)).trans hx.r_patBase
  r_txtBase := (h txtBase (by decide)).trans hx.r_txtBase
  r_wsBase := (h wsBase (by decide)).trans hx.r_wsBase
  r_thresh := (h thresh (by decide)).trans hx.r_thresh

theorem PermFixedRegs.set_of_gt {I : BudgetInstance} {x : Data 18} (hx : PermFixedRegs I x)
    {r : Fin 18} (hr : 8 < r.val) (v : ℕ) : PermFixedRegs I (x.set r v) :=
  hx.of_eq fun s hs ↦ by
    have hne : s ≠ r := fun h ↦ by subst h; omega
    simp [Data.set_regs, Function.update_of_ne hne]

theorem PermFixedRegs.write {I : BudgetInstance} {x : Data 18} (hx : PermFixedRegs I x)
    (a v : ℕ) : PermFixedRegs I (x.write a v) :=
  hx.of_eq fun _ _ ↦ rfl

theorem PermFixedRegs.set_zero {I : BudgetInstance} {x : Data 18} (hx : PermFixedRegs I x) :
    PermFixedRegs I (x.set zero 0) :=
  hx.of_eq fun s _ ↦ by
    by_cases hs : s = zero
    · subst hs; simp [hx.r_zero]
    · simp [Data.set_regs, Function.update_of_ne hs]

/-- Exact specification of `decDeltaCode`: executes in at most 10 instructions, decrements
`mem[ws + c]` by `1`, updates `nz` via `updateNz`, and preserves all other registers and memory. -/
theorem decDeltaCode_spec {w ws c th v nz₀ : ℕ} (x : Data 18)
    (h1 : x.regs one = 1) (hws : x.regs wsBase = ws) (hch : x.regs ch = c)
    (hth : x.regs thresh = th) (hnz : x.regs nz = nz₀) (hmem : x.mem (ws + c) = v)
    (hv1 : 1 ≤ v) (hfit_a : Fits w (ws + c)) (hfit_nz : Fits w (nz₀ + 1))
    (hfit_v : Fits w v) :
    ∃ y, ExecWithin w decDeltaCode x y 10 ∧
      y.mem = Function.update x.mem (ws + c) (v - 1) ∧
      y.regs nz = updateNz nz₀ ((v : ℤ) - (th : ℤ)) (((v - 1 : ℕ) : ℤ) - (th : ℤ)) ∧
      ∀ r : Fin 18, r ≠ addr → r ≠ val → r ≠ nz → y.regs r = x.regs r := by
  apply WP.exists_execWithin
  unfold decDeltaCode
  have hfit_vm : Fits w (v - 1) := hfit_v.of_le (by omega)
  have hfit_nzm : Fits w (nz₀ - 1) := hfit_nz.of_le (by omega)
  by_cases hveq : v = th
  · have hne : v - 1 ≠ th := by omega
    wram_exec [h1, hws, hch, hth, hnz, hmem, hveq, hne, hfit_a, hfit_nz, hfit_vm]
    refine ⟨by simp [hveq], ?_, ?_⟩
    · rw [updateNz_zero_ne nz₀ (by omega) (by omega)]
      simp +decide
    · intro r hr1 hr2 hr3
      by_cases hrz : r = zero
      · subst hrz; simp +decide
      · simp [Data.write_regs, Data.set_regs, Function.update_of_ne hrz,
          Function.update_of_ne hr2, Function.update_of_ne hr3, Function.update_of_ne hr1]
  · by_cases hv1eq : v - 1 = th
    · wram_exec [h1, hws, hch, hth, hnz, hmem, hveq, hv1eq, hfit_a, hfit_vm, hfit_nzm]
      refine ⟨by simp [hv1eq], ?_, ?_⟩
      · rw [updateNz_ne_zero nz₀ (by omega) (by omega)]
        simp +decide
      · intro r hr1 hr2 hr3
        by_cases hrz : r = zero
        · subst hrz; simp +decide
        · simp [Data.write_regs, Data.set_regs, Function.update_of_ne hr3,
            Function.update_of_ne hr2, Function.update_of_ne hrz, Function.update_of_ne hr1]
    · wram_exec [h1, hws, hch, hth, hnz, hmem, hveq, hv1eq, hfit_a, hfit_vm]
      refine ⟨by simp, ?_, ?_⟩
      · rw [updateNz_same_zero nz₀ (by constructor <;> intro h <;> omega)]
        simp +decide [hnz]
      · intro r hr1 hr2 hr3
        by_cases hrz : r = zero
        · subst hrz; simp +decide
        · simp [Data.write_regs, Data.set_regs, Function.update_of_ne hrz,
            Function.update_of_ne hr2, Function.update_of_ne hr1]

/-- Exact specification of `incDeltaCode`: executes in at most 10 instructions, increments
`mem[ws + c]` by `1`, updates `nz` via `updateNz`, and preserves all other registers and memory. -/
theorem incDeltaCode_spec {w ws c th v nz₀ : ℕ} (x : Data 18)
    (h1 : x.regs one = 1) (hws : x.regs wsBase = ws) (hch : x.regs ch = c)
    (hth : x.regs thresh = th) (hnz : x.regs nz = nz₀) (hmem : x.mem (ws + c) = v)
    (hfit_a : Fits w (ws + c)) (hfit_nz : Fits w (nz₀ + 1)) (hfit_v1 : Fits w (v + 1)) :
    ∃ y, ExecWithin w incDeltaCode x y 10 ∧
      y.mem = Function.update x.mem (ws + c) (v + 1) ∧
      y.regs nz = updateNz nz₀ ((v : ℤ) - (th : ℤ)) (((v + 1 : ℕ) : ℤ) - (th : ℤ)) ∧
      ∀ r : Fin 18, r ≠ addr → r ≠ val → r ≠ nz → y.regs r = x.regs r := by
  apply WP.exists_execWithin
  unfold incDeltaCode
  have hfit_nzm : Fits w (nz₀ - 1) := hfit_nz.of_le (by omega)
  by_cases hveq : v = th
  · have hne : v + 1 ≠ th := by omega
    wram_exec [h1, hws, hch, hth, hnz, hmem, hveq, hne, hfit_a, hfit_nz, hfit_v1]
    refine ⟨by simp [hveq], ?_, ?_⟩
    · rw [updateNz_zero_ne nz₀ (by omega) (by omega)]
      simp +decide
    · intro r hr1 hr2 hr3
      by_cases hrz : r = zero
      · subst hrz; simp +decide
      · simp [Data.write_regs, Data.set_regs, Function.update_of_ne hrz,
          Function.update_of_ne hr2, Function.update_of_ne hr3, Function.update_of_ne hr1]
  · by_cases hv1eq : v + 1 = th
    · wram_exec [h1, hws, hch, hth, hnz, hmem, hveq, hv1eq, hfit_a, hfit_v1, hfit_nzm]
      refine ⟨by simp [hv1eq], ?_, ?_⟩
      · rw [updateNz_ne_zero nz₀ (by omega) (by omega)]
        simp +decide
      · intro r hr1 hr2 hr3
        by_cases hrz : r = zero
        · subst hrz; simp +decide
        · simp [Data.write_regs, Data.set_regs, Function.update_of_ne hr3,
            Function.update_of_ne hr2, Function.update_of_ne hrz, Function.update_of_ne hr1]
    · wram_exec [h1, hws, hch, hth, hnz, hmem, hveq, hv1eq, hfit_a, hfit_v1]
      refine ⟨by simp, ?_, ?_⟩
      · rw [updateNz_same_zero nz₀ (by constructor <;> intro h <;> omega)]
        simp +decide [hnz]
      · intro r hr1 hr2 hr3
        by_cases hrz : r = zero
        · subst hrz; simp +decide
        · simp [Data.write_regs, Data.set_regs, Function.update_of_ne hrz,
            Function.update_of_ne hr2, Function.update_of_ne hr1]

/-- Exact specification of `permHeaderCode` starting from `Data.init I.encode`. -/
theorem permHeaderCode_spec {w : ℕ} (I : BudgetInstance)
    (hfit : Fits w (4 + I.pat.length + I.txt.length + 1)) :
    ∃ y, ExecWithin w permHeaderCode (Data.init I.encode) y 13 ∧
      PermFixedRegs I y ∧ y.regs nz = 0 ∧ y.mem = (Data.init I.encode : Data 18).mem := by
  apply WP.exists_execWithin
  unfold permHeaderCode
  have h1 : (Data.init I.encode : Data 18).mem 1 = I.sigma := init_mem_sigma I
  have h2 : (Data.init I.encode : Data 18).mem 2 = I.pat.length := init_mem_patLen I
  have h3 : (Data.init I.encode : Data 18).mem 3 = I.txt.length := init_mem_txtLen I
  have hf4 : Fits w 4 := hfit.of_le (by omega)
  have hf_tb : Fits w (4 + I.pat.length) := hfit.of_le (by omega)
  have hf_ws : Fits w (4 + I.pat.length + I.txt.length) := hfit.of_le (by omega)
  have hf_th : Fits w (I.pat.length + 1) := hfit.of_le (by omega)
  wram_exec [h1, h2, h3, hf4, hf_tb, hf_ws, hf_th]
  refine ⟨?_, by simp +decide, by simp⟩
  exact ⟨by simp +decide, by simp +decide, by simp +decide, by simp +decide, by simp +decide,
    by simp +decide, by simp +decide, by simp +decide [BudgetInstance.wsBase_eq], by simp +decide⟩

/-- Exact specification of `permSetupCode`: runs in `5 * σ + 30 * m + 9` instructions,
initializes `mem[wsBase .. wsBase + σ)` to `parikhDiff T P 0 + (m + 1)` with `nz = nz_0`,
preserves `PermFixedRegs`, `out`, `outCnt`, `nextAllowed`, and leaves all memory outside
`[wsBase, wsBase + σ)` untouched. -/
theorem permSetupCode_spec {w : ℕ} {I : BudgetInstance} (hval : I.Valid)
    (hmn : I.pat.length ≤ I.txt.length)
    (hfit : Fits w (4 + 2 * I.pat.length + 2 * I.txt.length + I.sigma + 2))
    (x : Data 18) (hfix : PermFixedRegs I x) (hnz0 : x.regs nz = 0)
    (hpat : Block.HoldsList 4 I.pat x.mem)
    (htxt : Block.HoldsList (4 + I.pat.length) I.txt x.mem) :
    ∃ y, ExecWithin w permSetupCode x y (5 * I.sigma + 30 * I.pat.length + 9) ∧
      PermFixedRegs I y ∧
      DeltaMem I I.wsBase (parikhDiff (I.txtFin hval) (I.patFin hval) 0) y.mem ∧
      y.regs nz = nonzeroCount (parikhDiff (I.txtFin hval) (I.patFin hval) 0) ∧
      y.regs out = x.regs out ∧ y.regs outCnt = x.regs outCnt ∧
      y.regs nextAllowed = x.regs nextAllowed ∧
      ∀ a, ¬(I.wsBase ≤ a ∧ a < I.wsBase + I.sigma) → y.mem a = x.mem a := by
  obtain ⟨hpat_v, htxt_v⟩ := I.valid_iff.mp hval
  unfold permSetupCode
  -- Phase 1: Fill `mem[wsBase .. wsBase + σ)` with `m + 1`.
  have h1_init : ExecWithin (B := .standard) w (ram[ idx ← #0 ]) x (x.set idx 0) 1 :=
    ExecWithin.const (hfit.of_le (by omega))
  let P1 (k : ℕ) (s : Data 18) : Prop :=
    PermFixedRegs I s ∧ s.regs nz = 0 ∧
    s.regs out = x.regs out ∧ s.regs outCnt = x.regs outCnt ∧
    s.regs nextAllowed = x.regs nextAllowed ∧
    (∀ c < k, s.mem (I.wsBase + c) = I.pat.length + 1) ∧
    (∀ a, ¬(I.wsBase ≤ a ∧ a < I.wsBase + k) → s.mem a = x.mem a)
  obtain ⟨y1, hy1_exec, hy1_P, _⟩ := ExecWithin.loop_count
    (w := w) (N := I.sigma) (T := 3) (index := idx) (limit := sigma) P1
    (fun s hs ↦ hs.1.r_sigma)
    (fun s hs hlt ↦ by
      set j := s.regs idx
      have hfit_a : Fits w (I.wsBase + j) := hfit.of_le (by simp [BudgetInstance.wsBase_eq]; omega)
      have hfit_j1 : Fits w (j + 1) := hfit.of_le (by omega)
      let z := ((s.set addr (I.wsBase + j)).write (I.wsBase + j) (I.pat.length + 1)).set idx (j + 1)
      have hstep : ExecWithin w (ram[ addr ← wsBase + idx; *addr ← thresh; idx ← idx + one ])
          s z 3 := by
        wram_exec [hs.1.r_wsBase, hs.1.r_thresh, hs.1.r_one, hfit_a, hfit_j1]
      refine ⟨z, hstep, ?_, by simp +decide [z]⟩
      obtain ⟨hfix_s, hnz_s, hout_s, hcnt_s, hna_s, hpref, hfr⟩ := hs
      have hmem_step := prefix_write_step (e := fun _ ↦ I.pat.length + 1) hpref hfr rfl
      refine ⟨((hfix_s.set_of_gt (by decide) _).write _ _).set_of_gt (by decide) _,
        by simp +decide [z, hnz_s], by simp +decide [z, hout_s],
        by simp +decide [z, hcnt_s], by simp +decide [z, hna_s],
        by simpa [z] using hmem_step.1, by simpa [z] using hmem_step.2⟩)
    (x := x.set idx 0) (by simp +decide)
    ⟨hfix.set_of_gt (by decide) _, by simp +decide [hnz0], by simp +decide, by simp +decide,
      by simp +decide, fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ ↦ rfl⟩
  -- Phase 2: Subtract `pat[0..m-1]`.
  have h2_init : ExecWithin (B := .standard) w (ram[ idx ← #0 ]) y1 (y1.set idx 0) 1 :=
    ExecWithin.const (hfit.of_le (by omega))
  let Δ2 (k : ℕ) (c : Fin I.sigma) : ℤ := -(freq ((I.patFin hval).take k) c : ℤ)
  let P2 (k : ℕ) (s : Data 18) : Prop :=
    k ≤ I.pat.length ∧
    PermFixedRegs I s ∧
    DeltaMem I I.wsBase (Δ2 k) s.mem ∧
    s.regs nz = nonzeroCount (Δ2 k) ∧
    s.regs out = x.regs out ∧ s.regs outCnt = x.regs outCnt ∧
    s.regs nextAllowed = x.regs nextAllowed ∧
    (∀ a, ¬(I.wsBase ≤ a ∧ a < I.wsBase + I.sigma) → s.mem a = x.mem a)
  obtain ⟨y2, hy2_exec, hy2_P, _⟩ := ExecWithin.loop_count
    (w := w) (N := I.pat.length) (T := 13) (index := idx) (limit := patLen) P2
    (fun s hs ↦ hs.2.1.r_patLen)
    (fun s hs hlt ↦ by
      obtain ⟨hk_le, hfix_s, hdm_s, hnz_s, hout_s, hcnt_s, hna_s, hfr_s⟩ := hs
      set j := s.regs idx
      have hj_lt : j < I.pat.length := hlt
      have hpat_s : Block.HoldsList 4 I.pat s.mem :=
        hpat.frame fun a ha1 ha2 ↦ hfr_s a (by simp [BudgetInstance.wsBase_eq]; omega)
      have hread_j : s.mem (4 + j) = I.pat[j]'hj_lt := hpat_s.get j hj_lt
      have hc_lt : I.pat[j]'hj_lt < I.sigma := hpat_v _ (List.getElem_mem _)
      let cFin : Fin I.sigma := ⟨I.pat[j]'hj_lt, hc_lt⟩
      have hfit_pj : Fits w (4 + j) := hfit.of_le (by omega)
      let s₀ := s.set addr (4 + j)
      have hstep0 : ExecWithin w (ram[ addr ← patBase + idx ]) s s₀ 1 := by
        wram_exec [hfix_s.r_patBase, hfit_pj]
      let s₁ := s₀.set ch cFin.val
      have hstep1 : ExecWithin (B := .standard) w (ram[ ch ← *addr ]) s₀ s₁ 1 := by
        have ha0 : s₀.regs addr = 4 + j := by simp +decide [s₀]
        have hm0 : s₀.mem (4 + j) = cFin.val := hread_j
        simpa only [s₁, ha0, hm0] using
          (ExecWithin.load (B := .standard) (w := w) (x := s₀) (d := ch) (a := addr))
      have hdm_c : (s.mem (I.wsBase + cFin.val) : ℤ) =
          Δ2 j cFin + ((I.pat.length + 1 : ℕ) : ℤ) := hdm_s cFin
      have hfreq_le : freq ((I.patFin hval).take j) cFin ≤ j :=
        (freq_le_length _ _).trans (by simp [BudgetInstance.patFin_length])
      have hv_ge : 1 ≤ s.mem (I.wsBase + cFin.val) := by
        simp only [Δ2] at hdm_c; omega
      have hv_le : s.mem (I.wsBase + cFin.val) ≤ I.pat.length + 1 := by
        simp only [Δ2] at hdm_c; omega
      have hnz_le : s.regs nz ≤ I.sigma := by
        rw [hnz_s, nonzeroCount_eq_card]
        exact (Finset.card_filter_le _ _).trans (by simp)
      obtain ⟨s₂, hs₂_exec, hs₂_mem, hs₂_nz, hs₂_fr⟩ := decDeltaCode_spec (w := w)
        (ws := I.wsBase) (c := cFin.val) (th := I.pat.length + 1)
        (v := s.mem (I.wsBase + cFin.val)) (nz₀ := s.regs nz) s₁
        (by simp +decide [s₁, s₀, hfix_s.r_one]) (by simp +decide [s₁, s₀, hfix_s.r_wsBase])
        (by simp +decide [s₁]) (by simp +decide [s₁, s₀, hfix_s.r_thresh])
        (by simp +decide [s₁, s₀]) (by simp [s₁, s₀])
        hv_ge (hfit.of_le (by simp [BudgetInstance.wsBase_eq]; omega))
        (hfit.of_le (by omega)) (hfit.of_le (by omega))
      have hs₂_idx : s₂.regs idx = j := (hs₂_fr idx (by decide) (by decide) (by decide)).trans
        (by simp +decide [s₁, s₀, j])
      have hs₂_one : s₂.regs one = 1 := (hs₂_fr one (by decide) (by decide) (by decide)).trans
        (by simp +decide [s₁, s₀, hfix_s.r_one])
      let z := s₂.set idx (j + 1)
      have hpost : ExecWithin w (ram[ idx ← idx + one ]) s₂ z 1 := by
        wram_exec [hs₂_idx, hs₂_one, hfit.of_le (by omega : j + 1 ≤ _)]
      have hΔ_step : Δ2 (j + 1) = updateDelta (Δ2 j) cFin (-1) := by
        funext a
        have hj_fin : j < (I.patFin hval).length := by rw [I.patFin_length]; exact hj_lt
        have htake : (I.patFin hval).take (j + 1) =
            (I.patFin hval).take j ++ [(I.patFin hval)[j]'hj_fin] :=
          List.take_succ_eq_append_getElem hj_fin
        have hget : (I.patFin hval)[j]'hj_fin = cFin := by
          ext; exact I.patFin_getElem hval j hj_lt
        simp only [Δ2, htake, hget, freq_append, freq_cons, freq_nil, zero_add]
        by_cases ha : a = cFin
        · subst ha; rw [updateDelta_self]; simp only [↓reduceIte]; omega
        · rw [updateDelta_of_ne _ ha]
          have hne : (cFin = a) ↔ False := ⟨fun h ↦ ha h.symm, False.elim⟩
          simp [hne]
      have hfix_z : PermFixedRegs I z :=
        (hfix_s.of_eq fun r hr ↦ by
          have hne : r ≠ addr ∧ r ≠ val ∧ r ≠ nz ∧ r ≠ ch :=
            ⟨fun h ↦ by subst h; exact absurd hr (by decide),
             fun h ↦ by subst h; exact absurd hr (by decide),
             fun h ↦ by subst h; exact absurd hr (by decide),
             fun h ↦ by subst h; exact absurd hr (by decide)⟩
          exact (hs₂_fr r hne.1 hne.2.1 hne.2.2.1).trans
            (by simp [s₁, s₀, Data.set_regs, Function.update_of_ne hne.2.2.2,
              Function.update_of_ne hne.1])).set_of_gt (by decide) _
      refine ⟨z, (hstep0.seq (hstep1.seq (hs₂_exec.seq hpost))).mono (by omega), ?_,
        by simp +decide [z]⟩
      refine ⟨by omega, hfix_z, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a
        simp only [z, Data.set_mem, hs₂_mem, s₁, s₀]
        rw [hΔ_step]
        by_cases ha : a = cFin
        · subst ha; rw [Function.update_self, updateDelta_self]; omega
        · have hne : I.wsBase + a.val ≠ I.wsBase + cFin.val := by
            intro heq; exact ha (Fin.ext (by omega))
          rw [Function.update_of_ne hne, updateDelta_of_ne _ ha]
          exact hdm_s a
      · simp only [z, Data.set_regs, Function.update_of_ne (by decide : nz ≠ idx), hs₂_nz,
          hΔ_step, nonzeroCount_updateDelta, ← hnz_s]
        congr 1 <;> omega
      · simp +decide [z, hs₂_fr out (by decide) (by decide) (by decide), s₁, s₀, hout_s]
      · simp +decide [z, hs₂_fr outCnt (by decide) (by decide) (by decide), s₁, s₀, hcnt_s]
      · simp +decide [z, hs₂_fr nextAllowed (by decide) (by decide) (by decide), s₁, s₀, hna_s]
      · intro a ha
        simp only [z, Data.set_mem, hs₂_mem, s₁, s₀]
        rw [Function.update_of_ne (by omega)]
        exact hfr_s a ha)
    (x := y1.set idx 0) (by simp +decide)
    ⟨Nat.zero_le _, hy1_P.1.set_of_gt (by decide) _,
      fun c ↦ by simp only [Data.set_mem, hy1_P.2.2.2.2.2.1 c.val c.isLt, Δ2]; simp,
      by
        simp only [Data.set_regs, Function.update_of_ne (by decide : nz ≠ idx), hy1_P.2.1]
        symm; rw [nonzeroCount_eq_zero_iff]; intro c; simp [Δ2],
      by simp +decide [hy1_P.2.2.1], by simp +decide [hy1_P.2.2.2.1],
      by simp +decide [hy1_P.2.2.2.2.1], fun a ha ↦ hy1_P.2.2.2.2.2.2 a ha⟩
  -- Phase 3: Add `txt[0..m-1]`.
  have h3_init : ExecWithin (B := .standard) w (ram[ idx ← #0 ]) y2 (y2.set idx 0) 1 :=
    ExecWithin.const (hfit.of_le (by omega))
  let Δ3 (k : ℕ) (c : Fin I.sigma) : ℤ :=
    (freq ((I.txtFin hval).take k) c : ℤ) - (freq (I.patFin hval) c : ℤ)
  let P3 (k : ℕ) (s : Data 18) : Prop :=
    k ≤ I.pat.length ∧
    PermFixedRegs I s ∧
    DeltaMem I I.wsBase (Δ3 k) s.mem ∧
    s.regs nz = nonzeroCount (Δ3 k) ∧
    s.regs out = x.regs out ∧ s.regs outCnt = x.regs outCnt ∧
    s.regs nextAllowed = x.regs nextAllowed ∧
    (∀ a, ¬(I.wsBase ≤ a ∧ a < I.wsBase + I.sigma) → s.mem a = x.mem a)
  obtain ⟨y3, hy3_exec, hy3_P, _⟩ := ExecWithin.loop_count
    (w := w) (N := I.pat.length) (T := 13) (index := idx) (limit := patLen) P3
    (fun s hs ↦ hs.2.1.r_patLen)
    (fun s hs hlt ↦ by
      obtain ⟨hk_le, hfix_s, hdm_s, hnz_s, hout_s, hcnt_s, hna_s, hfr_s⟩ := hs
      set j := s.regs idx
      have hj_lt : j < I.pat.length := hlt
      have hj_txt : j < I.txt.length := by omega
      have htxt_s : Block.HoldsList (4 + I.pat.length) I.txt s.mem :=
        htxt.frame fun a ha1 ha2 ↦ hfr_s a (by simp [BudgetInstance.wsBase_eq]; omega)
      have hread_j : s.mem (4 + I.pat.length + j) = I.txt[j]'hj_txt := htxt_s.get j hj_txt
      have hc_lt : I.txt[j]'hj_txt < I.sigma := htxt_v _ (List.getElem_mem _)
      let cFin : Fin I.sigma := ⟨I.txt[j]'hj_txt, hc_lt⟩
      have hfit_tj : Fits w (4 + I.pat.length + j) := hfit.of_le (by omega)
      let s₀ := s.set addr (4 + I.pat.length + j)
      have hstep0 : ExecWithin w (ram[ addr ← txtBase + idx ]) s s₀ 1 := by
        wram_exec [hfix_s.r_txtBase, hfit_tj]
      let s₁ := s₀.set ch cFin.val
      have hstep1 : ExecWithin (B := .standard) w (ram[ ch ← *addr ]) s₀ s₁ 1 := by
        have ha0 : s₀.regs addr = 4 + I.pat.length + j := by simp +decide [s₀]
        have hm0 : s₀.mem (4 + I.pat.length + j) = cFin.val := hread_j
        simpa only [s₁, ha0, hm0] using
          (ExecWithin.load (B := .standard) (w := w) (x := s₀) (d := ch) (a := addr))
      have hdm_c : (s.mem (I.wsBase + cFin.val) : ℤ) =
          Δ3 j cFin + ((I.pat.length + 1 : ℕ) : ℤ) := hdm_s cFin
      have hfreq_le : freq ((I.txtFin hval).take j) cFin ≤ j :=
        (freq_le_length _ _).trans (by simp [BudgetInstance.txtFin_length])
      have hv_le : s.mem (I.wsBase + cFin.val) ≤ 2 * I.pat.length + 1 := by
        simp only [Δ3] at hdm_c; omega
      have hnz_le : s.regs nz ≤ I.sigma := by
        rw [hnz_s, nonzeroCount_eq_card]
        exact (Finset.card_filter_le _ _).trans (by simp)
      obtain ⟨s₂, hs₂_exec, hs₂_mem, hs₂_nz, hs₂_fr⟩ := incDeltaCode_spec (w := w)
        (ws := I.wsBase) (c := cFin.val) (th := I.pat.length + 1)
        (v := s.mem (I.wsBase + cFin.val)) (nz₀ := s.regs nz) s₁
        (by simp +decide [s₁, s₀, hfix_s.r_one]) (by simp +decide [s₁, s₀, hfix_s.r_wsBase])
        (by simp +decide [s₁]) (by simp +decide [s₁, s₀, hfix_s.r_thresh])
        (by simp +decide [s₁, s₀]) (by simp [s₁, s₀])
        (hfit.of_le (by simp [BudgetInstance.wsBase_eq]; omega))
        (hfit.of_le (by omega)) (hfit.of_le (by omega))
      have hs₂_idx : s₂.regs idx = j := (hs₂_fr idx (by decide) (by decide) (by decide)).trans
        (by simp +decide [s₁, s₀, j])
      have hs₂_one : s₂.regs one = 1 := (hs₂_fr one (by decide) (by decide) (by decide)).trans
        (by simp +decide [s₁, s₀, hfix_s.r_one])
      let z := s₂.set idx (j + 1)
      have hpost : ExecWithin w (ram[ idx ← idx + one ]) s₂ z 1 := by
        wram_exec [hs₂_idx, hs₂_one, hfit.of_le (by omega : j + 1 ≤ _)]
      have hΔ_step : Δ3 (j + 1) = updateDelta (Δ3 j) cFin 1 := by
        funext a
        have hj_fin : j < (I.txtFin hval).length := by rw [I.txtFin_length]; exact hj_txt
        have htake : (I.txtFin hval).take (j + 1) =
            (I.txtFin hval).take j ++ [(I.txtFin hval)[j]'hj_fin] :=
          List.take_succ_eq_append_getElem hj_fin
        have hget : (I.txtFin hval)[j]'hj_fin = cFin := by
          ext; exact I.txtFin_getElem hval j hj_txt
        simp only [Δ3, htake, hget, freq_append, freq_cons, freq_nil, zero_add]
        by_cases ha : a = cFin
        · subst ha; rw [updateDelta_self]; simp only [↓reduceIte]; omega
        · rw [updateDelta_of_ne _ ha]
          have hne : (cFin = a) ↔ False := ⟨fun h ↦ ha h.symm, False.elim⟩
          simp [hne]
      have hfix_z : PermFixedRegs I z :=
        (hfix_s.of_eq fun r hr ↦ by
          have hne : r ≠ addr ∧ r ≠ val ∧ r ≠ nz ∧ r ≠ ch :=
            ⟨fun h ↦ by subst h; exact absurd hr (by decide),
             fun h ↦ by subst h; exact absurd hr (by decide),
             fun h ↦ by subst h; exact absurd hr (by decide),
             fun h ↦ by subst h; exact absurd hr (by decide)⟩
          exact (hs₂_fr r hne.1 hne.2.1 hne.2.2.1).trans
            (by simp [s₁, s₀, Data.set_regs, Function.update_of_ne hne.2.2.2,
              Function.update_of_ne hne.1])).set_of_gt (by decide) _
      refine ⟨z, (hstep0.seq (hstep1.seq (hs₂_exec.seq hpost))).mono (by omega), ?_,
        by simp +decide [z]⟩
      refine ⟨by omega, hfix_z, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a
        simp only [z, Data.set_mem, hs₂_mem, s₁, s₀]
        rw [hΔ_step]
        by_cases ha : a = cFin
        · subst ha; rw [Function.update_self, updateDelta_self]; omega
        · have hne : I.wsBase + a.val ≠ I.wsBase + cFin.val := by
            intro heq; exact ha (Fin.ext (by omega))
          rw [Function.update_of_ne hne, updateDelta_of_ne _ ha]
          exact hdm_s a
      · simp only [z, Data.set_regs, Function.update_of_ne (by decide : nz ≠ idx), hs₂_nz,
          hΔ_step, nonzeroCount_updateDelta, ← hnz_s]
        congr 1 <;> omega
      · simp +decide [z, hs₂_fr out (by decide) (by decide) (by decide), s₁, s₀, hout_s]
      · simp +decide [z, hs₂_fr outCnt (by decide) (by decide) (by decide), s₁, s₀, hcnt_s]
      · simp +decide [z, hs₂_fr nextAllowed (by decide) (by decide) (by decide), s₁, s₀, hna_s]
      · intro a ha
        simp only [z, Data.set_mem, hs₂_mem, s₁, s₀]
        rw [Function.update_of_ne (by omega)]
        exact hfr_s a ha)
    (x := y2.set idx 0) (by simp +decide)
    ⟨Nat.zero_le _, hy2_P.2.1.set_of_gt (by decide) _,
      fun c ↦ by
        have hdm := hy2_P.2.2.1 c
        have htake : (I.patFin hval).take I.pat.length = I.patFin hval := by
          rw [List.take_of_length_le (by rw [I.patFin_length])]
        simpa [Δ3, Δ2, htake] using hdm,
      by
        have htake : (I.patFin hval).take I.pat.length = I.patFin hval := by
          rw [List.take_of_length_le (by rw [I.patFin_length])]
        have hEq : Δ3 0 = Δ2 I.pat.length := by funext c; simp [Δ3, Δ2, htake]
        simpa +decide [hEq] using hy2_P.2.2.2.1,
      by simp +decide [hy2_P.2.2.2.2.1], by simp +decide [hy2_P.2.2.2.2.2.1],
      by simp +decide [hy2_P.2.2.2.2.2.2.1], fun a ha ↦ hy2_P.2.2.2.2.2.2.2 a ha⟩
  have hΔ_final : Δ3 I.pat.length = parikhDiff (I.txtFin hval) (I.patFin hval) 0 := by
    funext c
    rw [parikhDiff_apply, window_zero, I.patFin_length]
  have hi1 : (x.set idx 0).regs idx = 0 := by simp +decide
  have hi2 : (y1.set idx 0).regs idx = 0 := by simp +decide
  have hi3 : (y2.set idx 0).regs idx = 0 := by simp +decide
  rw [hi1, Nat.sub_zero] at hy1_exec
  rw [hi2, Nat.sub_zero] at hy2_exec
  rw [hi3, Nat.sub_zero] at hy3_exec
  refine ⟨y3,
    (h1_init.seq (hy1_exec.seq (h2_init.seq (hy2_exec.seq (h3_init.seq hy3_exec))))).mono
      (by omega),
    hy3_P.2.1, hΔ_final ▸ hy3_P.2.2.1, hΔ_final ▸ hy3_P.2.2.2.1,
    hy3_P.2.2.2.2.1, hy3_P.2.2.2.2.2.1, hy3_P.2.2.2.2.2.2.1, hy3_P.2.2.2.2.2.2.2⟩

/-- Exact specification of `permShiftCode`: executes in at most 26 instructions, shifts `W_i` to
`W_{i+1}` (updating `DeltaMem` and `nz`), increments `idx` to `i + 1`, and preserves all other
registers and all memory outside `[wsBase, wsBase + σ)`. -/
theorem permShiftCode_spec {w i : ℕ} {I : BudgetInstance} (hval : I.Valid)
    (hi : i + I.pat.length < I.txt.length)
    (hfit : Fits w (4 + 2 * I.pat.length + 2 * I.txt.length + I.sigma + 2))
    (x : Data 18) (hfix : PermFixedRegs I x) (hidx : x.regs idx = i)
    (hdm : DeltaMem I I.wsBase (parikhDiff (I.txtFin hval) (I.patFin hval) i) x.mem)
    (hnz : x.regs nz = nonzeroCount (parikhDiff (I.txtFin hval) (I.patFin hval) i))
    (htxt : Block.HoldsList (4 + I.pat.length) I.txt x.mem) :
    ∃ y, ExecWithin w permShiftCode x y 26 ∧
      PermFixedRegs I y ∧
      y.regs idx = i + 1 ∧
      DeltaMem I I.wsBase (parikhDiff (I.txtFin hval) (I.patFin hval) (i + 1)) y.mem ∧
      y.regs nz = nonzeroCount (parikhDiff (I.txtFin hval) (I.patFin hval) (i + 1)) ∧
      y.regs lim = x.regs lim ∧ y.regs out = x.regs out ∧
      y.regs outCnt = x.regs outCnt ∧ y.regs nextAllowed = x.regs nextAllowed ∧
      ∀ a, ¬(I.wsBase ≤ a ∧ a < I.wsBase + I.sigma) → y.mem a = x.mem a := by
  obtain ⟨_, htxt_v⟩ := I.valid_iff.mp hval
  unfold permShiftCode
  have hi_lt : i < I.txt.length := by omega
  have hc1_lt : I.txt[i]'hi_lt < I.sigma := htxt_v _ (List.getElem_mem _)
  let cOut : Fin I.sigma := ⟨I.txt[i]'hi_lt, hc1_lt⟩
  have hread1 : x.mem (4 + I.pat.length + i) = cOut.val := htxt.get i hi_lt
  let x₀ := x.set addr (4 + I.pat.length + i)
  have hs0 : ExecWithin w (ram[ addr ← txtBase + idx ]) x x₀ 1 := by
    wram_exec [hfix.r_txtBase, hidx, hfit.of_le (by omega : 4 + I.pat.length + i ≤ _)]
  let x₁ := x₀.set ch cOut.val
  have hs1 : ExecWithin (B := .standard) w (ram[ ch ← *addr ]) x₀ x₁ 1 := by
    have ha0 : x₀.regs addr = 4 + I.pat.length + i := by simp +decide [x₀]
    simpa only [x₁, ha0, show x₀.mem (4 + I.pat.length + i) = cOut.val from hread1] using
      (ExecWithin.load (B := .standard) (w := w) (x := x₀) (d := ch) (a := addr))
  have hdm_out : (x.mem (I.wsBase + cOut.val) : ℤ) =
      parikhDiff (I.txtFin hval) (I.patFin hval) i cOut + ((I.pat.length + 1 : ℕ) : ℤ) :=
    hdm cOut
  have hfreq_pat_le : freq (I.patFin hval) cOut ≤ I.pat.length := by
    simpa [I.patFin_length] using freq_le_length (I.patFin hval) cOut
  have hfreq_win_le :
      freq (window (I.txtFin hval) i (I.patFin hval).length) cOut ≤ I.pat.length := by
    have hwl : (window (I.txtFin hval) i (I.patFin hval).length).length = I.pat.length := by
      rw [window_length (by rw [I.patFin_length, I.txtFin_length]; omega), I.patFin_length]
    exact (freq_le_length _ _).trans (le_of_eq hwl)
  have hv1_ge : 1 ≤ x.mem (I.wsBase + cOut.val) := by rw [parikhDiff_apply] at hdm_out; omega
  have hv1_le : x.mem (I.wsBase + cOut.val) ≤ 2 * I.pat.length + 1 := by
    rw [parikhDiff_apply] at hdm_out; omega
  have hnz_le : x.regs nz ≤ I.sigma := by
    rw [hnz, nonzeroCount_eq_card]
    exact (Finset.card_filter_le _ _).trans (by simp)
  obtain ⟨x₂, hx₂_exec, hx₂_mem, hx₂_nz, hx₂_fr⟩ := decDeltaCode_spec (w := w)
    (ws := I.wsBase) (c := cOut.val) (th := I.pat.length + 1)
    (v := x.mem (I.wsBase + cOut.val)) (nz₀ := x.regs nz) x₁
    (by simp +decide [x₁, x₀, hfix.r_one]) (by simp +decide [x₁, x₀, hfix.r_wsBase])
    (by simp +decide [x₁]) (by simp +decide [x₁, x₀, hfix.r_thresh])
    (by simp +decide [x₁, x₀]) (by simp [x₁, x₀])
    hv1_ge (hfit.of_le (by simp [BudgetInstance.wsBase_eq]; omega))
    (hfit.of_le (by omega)) (hfit.of_le (by omega))
  let Δmid := updateDelta (parikhDiff (I.txtFin hval) (I.patFin hval) i) cOut (-1)
  have hx₂_dm : DeltaMem I I.wsBase Δmid x₂.mem := by
    intro a
    simp only [hx₂_mem, x₁, x₀, Data.set_mem, Δmid]
    by_cases ha : a = cOut
    · subst ha; rw [Function.update_self, updateDelta_self]; omega
    · have hne : I.wsBase + a.val ≠ I.wsBase + cOut.val := by
        intro heq; exact ha (Fin.ext (by omega))
      rw [Function.update_of_ne hne, updateDelta_of_ne _ ha]
      exact hdm a
  have hx₂_nz_eq : x₂.regs nz = nonzeroCount Δmid := by
    simp only [hx₂_nz, Δmid, nonzeroCount_updateDelta, ← hnz]
    congr 1 <;> omega
  have hc2_lt : I.txt[i + I.pat.length]'hi < I.sigma := htxt_v _ (List.getElem_mem _)
  let cIn : Fin I.sigma := ⟨I.txt[i + I.pat.length]'hi, hc2_lt⟩
  have hread2 : x₂.mem (4 + I.pat.length + i + I.pat.length) = cIn.val := by
    simp only [hx₂_mem, x₁, x₀, Data.set_mem]
    rw [Function.update_of_ne (by simp [BudgetInstance.wsBase_eq]; omega)]
    have hidx_eq : 4 + I.pat.length + i + I.pat.length =
        4 + I.pat.length + (i + I.pat.length) := by omega
    rw [hidx_eq]
    exact htxt.get (i + I.pat.length) hi
  have hx₂_tb : x₂.regs txtBase = 4 + I.pat.length :=
    (hx₂_fr txtBase (by decide) (by decide) (by decide)).trans
      (by simp +decide [x₁, x₀, hfix.r_txtBase])
  have hx₂_pl : x₂.regs patLen = I.pat.length :=
    (hx₂_fr patLen (by decide) (by decide) (by decide)).trans
      (by simp +decide [x₁, x₀, hfix.r_patLen])
  have hx₂_idx : x₂.regs idx = i :=
    (hx₂_fr idx (by decide) (by decide) (by decide)).trans (by simp +decide [x₁, x₀, hidx])
  let x₂a := x₂.set addr (4 + I.pat.length + i)
  have hs2a : ExecWithin w (ram[ addr ← txtBase + idx ]) x₂ x₂a 1 := by
    wram_exec [hx₂_tb, hx₂_idx, hfit.of_le (by omega : 4 + I.pat.length + i ≤ _)]
  let x₂b := x₂a.set addr (4 + I.pat.length + i + I.pat.length)
  have hs2b : ExecWithin w (ram[ addr ← addr + patLen ]) x₂a x₂b 1 := by
    have ha : x₂a.regs addr = 4 + I.pat.length + i := by simp +decide [x₂a]
    have hp : x₂a.regs patLen = I.pat.length := by simp +decide [x₂a, hx₂_pl]
    wram_exec [ha, hp, hfit.of_le (by omega : 4 + I.pat.length + i + I.pat.length ≤ _)]
  let x₃ := x₂b.set ch cIn.val
  have hs2c : ExecWithin (B := .standard) w (ram[ ch ← *addr ]) x₂b x₃ 1 := by
    have ha : x₂b.regs addr = 4 + I.pat.length + i + I.pat.length := by simp +decide [x₂b]
    simpa only [x₃, ha, show x₂b.mem (4 + I.pat.length + i + I.pat.length) = cIn.val from hread2]
      using (ExecWithin.load (B := .standard) (w := w) (x := x₂b) (d := ch) (a := addr))
  have hdm_in : (x₂.mem (I.wsBase + cIn.val) : ℤ) =
      Δmid cIn + ((I.pat.length + 1 : ℕ) : ℤ) := hx₂_dm cIn
  have hv2_le : x₂.mem (I.wsBase + cIn.val) ≤ 2 * I.pat.length + 1 := by
    have h1 : Δmid cIn ≤ (I.pat.length : ℤ) := by
      simp only [Δmid]
      by_cases hcc : cIn = cOut
      · rw [hcc, updateDelta_self, parikhDiff_apply]; omega
      · rw [updateDelta_of_ne _ hcc, parikhDiff_apply]
        have hwl : (window (I.txtFin hval) i (I.patFin hval).length).length = I.pat.length := by
          rw [window_length (by rw [I.patFin_length, I.txtFin_length]; omega), I.patFin_length]
        have hle := (freq_le_length (window (I.txtFin hval) i (I.patFin hval).length) cIn).trans
          (le_of_eq hwl)
        omega
    omega
  have hnz2_le : x₂.regs nz ≤ I.sigma := by
    rw [hx₂_nz_eq, nonzeroCount_eq_card]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hx₂_one : x₂.regs one = 1 :=
    (hx₂_fr one (by decide) (by decide) (by decide)).trans (by simp +decide [x₁, x₀, hfix.r_one])
  have hx₂_ws : x₂.regs wsBase = I.wsBase :=
    (hx₂_fr wsBase (by decide) (by decide) (by decide)).trans
      (by simp +decide [x₁, x₀, hfix.r_wsBase])
  have hx₂_th : x₂.regs thresh = I.pat.length + 1 :=
    (hx₂_fr thresh (by decide) (by decide) (by decide)).trans
      (by simp +decide [x₁, x₀, hfix.r_thresh])
  obtain ⟨x₄, hx₄_exec, hx₄_mem, hx₄_nz, hx₄_fr⟩ := incDeltaCode_spec (w := w)
    (ws := I.wsBase) (c := cIn.val) (th := I.pat.length + 1)
    (v := x₂.mem (I.wsBase + cIn.val)) (nz₀ := x₂.regs nz) x₃
    (by simp +decide [x₃, x₂b, x₂a, hx₂_one]) (by simp +decide [x₃, x₂b, x₂a, hx₂_ws])
    (by simp +decide [x₃]) (by simp +decide [x₃, x₂b, x₂a, hx₂_th])
    (by simp +decide [x₃, x₂b, x₂a]) (by simp [x₃, x₂b, x₂a])
    (hfit.of_le (by simp [BudgetInstance.wsBase_eq]; omega))
    (hfit.of_le (by omega)) (hfit.of_le (by omega))
  have hx₄_idx : x₄.regs idx = i :=
    (hx₄_fr idx (by decide) (by decide) (by decide)).trans (by simp +decide [x₃, x₂b, x₂a, hx₂_idx])
  have hx₄_one : x₄.regs one = 1 :=
    (hx₄_fr one (by decide) (by decide) (by decide)).trans (by simp +decide [x₃, x₂b, x₂a, hx₂_one])
  let y := x₄.set idx (i + 1)
  have hpost : ExecWithin w (ram[ idx ← idx + one ]) x₄ y 1 := by
    wram_exec [hx₄_idx, hx₄_one, hfit.of_le (by omega : i + 1 ≤ _)]
  have hΔ_next : updateDelta Δmid cIn 1 = parikhDiff (I.txtFin hval) (I.patFin hval) (i + 1) := by
    funext a
    have hfin_lt : i + (I.patFin hval).length < (I.txtFin hval).length := by
      rw [I.patFin_length, I.txtFin_length]; exact hi
    have hget_out : (I.txtFin hval)[i]'(by rw [I.txtFin_length]; exact hi_lt) = cOut := by
      ext; exact I.txtFin_getElem hval i hi_lt
    have hget_in : (I.txtFin hval)[i + (I.patFin hval).length]'hfin_lt = cIn := by
      ext
      have h1 := I.txtFin_getElem hval (i + I.pat.length) hi
      simpa only [BudgetInstance.patFin_length] using h1
    rw [parikhDiff_apply, freq_window_succ_int hfin_lt a, hget_out, hget_in]
    simp only [Δmid]
    by_cases h1 : a = cIn
    · rw [h1, updateDelta_self]
      by_cases h2 : cIn = cOut
      · rw [h2, updateDelta_self, parikhDiff_apply]; simp only [↓reduceIte]; omega
      · rw [updateDelta_of_ne _ h2, parikhDiff_apply]; simp only [h2, ↓reduceIte]; omega
    · rw [updateDelta_of_ne _ h1]
      by_cases h2 : a = cOut
      · have h1' : cOut ≠ cIn := h2 ▸ h1
        rw [h2, updateDelta_self, parikhDiff_apply]; simp only [h1', ↓reduceIte]; omega
      · rw [updateDelta_of_ne _ h2, parikhDiff_apply]; simp only [h1, h2, ↓reduceIte]; omega
  have hreg_pres : ∀ r : Fin 18,
      r ≠ idx → r ≠ addr → r ≠ val → r ≠ nz → r ≠ ch → y.regs r = x.regs r := by
    intro r hr_i hr_a hr_v hr_n hr_c
    calc y.regs r = x₄.regs r := by simp [y, Data.set_regs, Function.update_of_ne hr_i]
      _ = x₃.regs r := hx₄_fr r hr_a hr_v hr_n
      _ = x₂.regs r := by
        simp [x₃, x₂b, x₂a, Data.set_regs, Function.update_of_ne hr_c, Function.update_of_ne hr_a]
      _ = x₁.regs r := hx₂_fr r hr_a hr_v hr_n
      _ = x.regs r := by
        simp [x₁, x₀, Data.set_regs, Function.update_of_ne hr_c, Function.update_of_ne hr_a]
  refine ⟨y,
    (hs0.seq (hs1.seq (hx₂_exec.seq (hs2a.seq (hs2b.seq (hs2c.seq (hx₄_exec.seq hpost))))))).mono
      (by omega),
    hfix.of_eq fun r hr ↦ hreg_pres r
      (fun h ↦ by subst h; exact absurd hr (by decide))
      (fun h ↦ by subst h; exact absurd hr (by decide))
      (fun h ↦ by subst h; exact absurd hr (by decide))
      (fun h ↦ by subst h; exact absurd hr (by decide))
      (fun h ↦ by subst h; exact absurd hr (by decide)),
    by simp +decide [y], ?_, ?_,
    hreg_pres lim (by decide) (by decide) (by decide) (by decide) (by decide),
    hreg_pres out (by decide) (by decide) (by decide) (by decide) (by decide),
    hreg_pres outCnt (by decide) (by decide) (by decide) (by decide) (by decide),
    hreg_pres nextAllowed (by decide) (by decide) (by decide) (by decide) (by decide), ?_⟩
  · intro a
    rw [← hΔ_next]
    simp only [y, Data.set_mem, hx₄_mem, x₃, x₂b, x₂a]
    by_cases ha : a = cIn
    · subst ha; rw [Function.update_self, updateDelta_self]; omega
    · have hne : I.wsBase + a.val ≠ I.wsBase + cIn.val := by
        intro heq; exact ha (Fin.ext (by omega))
      rw [Function.update_of_ne hne, updateDelta_of_ne _ ha]
      exact hx₂_dm a
  · rw [← hΔ_next]
    simp only [y, Data.set_regs, Function.update_of_ne (by decide : nz ≠ idx), hx₄_nz,
      nonzeroCount_updateDelta, ← hx₂_nz_eq]
    congr 1 <;> omega
  · intro a ha
    simp only [y, Data.set_mem, hx₄_mem, x₃, x₂b, x₂a, hx₂_mem, x₁, x₀]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

/-- **Theorem 2** (`thm:perm-time`, `main.tex:381-383`, structured certificate):
`permMatchCode` decides permutation matching in at most `5 * σ + 32 * n + 30 * m + 36`
instructions (at most `5 * σ + 62 * n + 36` when `m ≤ n`), agrees exactly with `permMatchDecide`,
and modifies strictly `σ` working-memory words `[wsBase, wsBase + σ)`. -/
theorem permMatchCode_exec {w : ℕ} (I : BudgetInstance) (hfit : PermFits I w) :
    ∃ y, ExecWithin w permMatchCode (Data.init I.encode) y
        (5 * I.sigma + 32 * I.txt.length + 30 * I.pat.length + 36) ∧
      y.regs out = I.hasPermMatch ∧
      (∀ a, ¬(I.wsBase ≤ a ∧ a < I.wsBase + I.sigma) →
        y.mem a = (Data.init I.encode : Data 18).mem a) := by
  obtain ⟨hval, hw⟩ := hfit
  unfold permMatchCode
  obtain ⟨x₁, hx₁_exec, hx₁_fix, hx₁_nz, hx₁_mem⟩ :=
    permHeaderCode_spec I (hw.of_le (by omega))
  let x₂ := x₁.set out 0
  have hx₂_exec : ExecWithin (B := .standard) w (ram[ out ← #0 ]) x₁ x₂ 1 :=
    ExecWithin.const (hw.of_le (by omega))
  have hx₂_fix : PermFixedRegs I x₂ := hx₁_fix.set_of_gt (by decide) _
  by_cases hlt : I.txt.length < I.pat.length
  · have hcond : (Cond.lt txtLen patLen).Holds x₂ := by
      simp [Cond.holds_lt, hx₂_fix.r_txtLen, hx₂_fix.r_patLen, hlt]
    have hbr : ExecWithin (B := .standard) w
        (ram[ if txtLen < patLen then [ zero ← zero ] else [
          ⟪permSetupCode⟫;
          if nz = zero then [ out ← one ] else [ zero ← zero ];
          lim ← txtLen - patLen; idx ← #0;
          while idx < lim do [
            ⟪permShiftCode⟫;
            if nz = zero then [ out ← one ] else [ zero ← zero ]
          ] ] ]) x₂ (x₂.set zero 0) 2 := by
      refine ExecWithin.branch_pos hcond ?_
      simpa only [hx₂_fix.r_zero] using (ExecWithin.copy (B := .standard) (w := w) (x := x₂)
        (d := zero) (s := zero))
    refine ⟨x₂.set zero 0, (hx₁_exec.seq (hx₂_exec.seq hbr)).mono (by omega), ?_, ?_⟩
    · rw [I.hasPermMatch_eq_decide hval]
      have hfalse : permMatchDecide (I.txtFin hval) (I.patFin hval) = false := by
        cases h : permMatchDecide (I.txtFin hval) (I.patFin hval)
        · rfl
        · exfalso
          obtain ⟨i, hi, _⟩ := (permMatchDecide_eq_true_iff _ _).mp h
          rw [I.patFin_length, I.txtFin_length] at hi
          omega
      simp +decide [x₂, hfalse]
    · intro a _
      simp [x₂, hx₁_mem]
  · have hmn : I.pat.length ≤ I.txt.length := by omega
    have hcond : ¬(Cond.lt txtLen patLen).Holds x₂ := by
      simp [Cond.holds_lt, hx₂_fix.r_txtLen, hx₂_fix.r_patLen, hmn]
    obtain ⟨x₃, hx₃_exec, hx₃_fix, hx₃_dm, hx₃_nz, hx₃_out, _, _, hx₃_fr⟩ :=
      permSetupCode_spec hval hmn hw x₂ hx₂_fix (by simp +decide [x₂, hx₁_nz])
        (by rw [show x₂.mem = (Data.init I.encode : Data 18).mem from hx₁_mem]
            exact init_holdsList_pat I)
        (by rw [show x₂.mem = (Data.init I.encode : Data 18).mem from hx₁_mem]
            exact init_holdsList_txt I)
    have hmatch0_iff : x₃.regs nz = 0 ↔
        freq (window (I.txtFin hval) 0 (I.patFin hval).length) = freq (I.patFin hval) := by
      rw [hx₃_nz, ← freq_window_eq_iff_nonzeroCount_zero]
    obtain ⟨x₄, hx₄_exec, hx₄_fix, hx₄_dm, hx₄_nz, hx₄_out, hx₄_mem⟩ :
        ∃ x₄, ExecWithin (B := .standard) w
          (ram[ if nz = zero then [ out ← one ] else [ zero ← zero ] ]) x₃ x₄ 3 ∧
          PermFixedRegs I x₄ ∧
          DeltaMem I I.wsBase (parikhDiff (I.txtFin hval) (I.patFin hval) 0) x₄.mem ∧
          x₄.regs nz = x₃.regs nz ∧
          (x₄.regs out = if freq (window (I.txtFin hval) 0 (I.patFin hval).length) =
              freq (I.patFin hval) then 1 else 0) ∧
          x₄.mem = x₃.mem := by
      by_cases hz0 : x₃.regs nz = 0
      · let x₄ := x₃.set out 1
        refine ⟨x₄, ?_, hx₃_fix.set_of_gt (by decide) _,
          by simpa [x₄] using hx₃_dm, by simp +decide [x₄], ?_, rfl⟩
        · have hc : (Cond.eq nz zero).Holds x₃ := by simp [Cond.holds_eq, hz0, hx₃_fix.r_zero]
          have hcp : ExecWithin (B := .standard) w (ram[ out ← one ]) x₃ x₄ 1 := by
            simpa only [x₄, hx₃_fix.r_one] using
              (ExecWithin.copy (B := .standard) (w := w) (x := x₃) (d := out) (s := one))
          exact (ExecWithin.branch_pos hc hcp).mono (by omega)
        · rw [ite_eq_left (hmatch0_iff.mp hz0)]
          simp +decide [x₄]
      · let x₄ := x₃.set zero 0
        refine ⟨x₄, ?_, hx₃_fix.set_zero, by simpa [x₄] using hx₃_dm, by simp +decide [x₄], ?_, rfl⟩
        · have hc : ¬(Cond.eq nz zero).Holds x₃ := by simp [Cond.holds_eq, hz0, hx₃_fix.r_zero]
          have hcp : ExecWithin (B := .standard) w (ram[ zero ← zero ]) x₃ x₄ 1 := by
            simpa only [x₄, hx₃_fix.r_zero] using
              (ExecWithin.copy (B := .standard) (w := w) (x := x₃) (d := zero) (s := zero))
          exact ExecWithin.branch_neg hc hcp
        · have hnm : freq (window (I.txtFin hval) 0 (I.patFin hval).length) ≠
              freq (I.patFin hval) := fun h ↦ hz0 (hmatch0_iff.mpr h)
          rw [ite_eq_right hnm]
          simp +decide [x₄, hx₃_out, x₂]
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
      DeltaMem I I.wsBase (parikhDiff (I.txtFin hval) (I.patFin hval) k) s.mem ∧
      s.regs nz = nonzeroCount (parikhDiff (I.txtFin hval) (I.patFin hval) k) ∧
      (s.regs out = if ∃ j ≤ k, freq (window (I.txtFin hval) j (I.patFin hval).length) =
          freq (I.patFin hval) then 1 else 0) ∧
      (∀ a, ¬(I.wsBase ≤ a ∧ a < I.wsBase + I.sigma) →
        s.mem a = (Data.init I.encode : Data 18).mem a)
    obtain ⟨y, hy_exec, hy_P, _⟩ := ExecWithin.loop_count
      (w := w) (N := I.txt.length - I.pat.length) (T := 29) (index := idx) (limit := lim) P4
      (fun s hs ↦ hs.2.2.1)
      (fun s hs hlt ↦ by
        obtain ⟨hk_le, hfix_s, hlim_s, hdm_s, hnz_s, hout_s, hfr_s⟩ := hs
        set i := s.regs idx
        have hi_lt : i + I.pat.length < I.txt.length := by omega
        have htxt_s : Block.HoldsList (4 + I.pat.length) I.txt s.mem :=
          (init_holdsList_txt I).frame fun a ha1 ha2 ↦
            hfr_s a (by simp [BudgetInstance.wsBase_eq]; omega)
        obtain ⟨s₁, hs₁_exec, hs₁_fix, hs₁_idx, hs₁_dm, hs₁_nz, hs₁_lim, hs₁_out, _, _, hs₁_fr⟩ :=
          permShiftCode_spec hval hi_lt hw s hfix_s rfl hdm_s hnz_s htxt_s
        have hmatch_next : s₁.regs nz = 0 ↔
            freq (window (I.txtFin hval) (i + 1) (I.patFin hval).length) =
              freq (I.patFin hval) := by
          rw [hs₁_nz, ← freq_window_eq_iff_nonzeroCount_zero]
        by_cases hnz1 : s₁.regs nz = 0
        · let z := s₁.set out 1
          have hchk : ExecWithin (B := .standard) w
              (ram[ if nz = zero then [ out ← one ] else [ zero ← zero ] ]) s₁ z 3 := by
            have hc : (Cond.eq nz zero).Holds s₁ := by simp [Cond.holds_eq, hnz1, hs₁_fix.r_zero]
            have hcp : ExecWithin (B := .standard) w (ram[ out ← one ]) s₁ z 1 := by
              simpa only [z, hs₁_fix.r_one] using
                (ExecWithin.copy (B := .standard) (w := w) (x := s₁) (d := out) (s := one))
            exact (ExecWithin.branch_pos hc hcp).mono (by omega)
          refine ⟨z, (hs₁_exec.seq hchk).mono (by omega), ?_, by simp +decide [z, hs₁_idx]⟩
          refine ⟨by omega, hs₁_fix.set_of_gt (by decide) _, by simp +decide [z, hs₁_lim, hlim_s],
            by simpa [z] using hs₁_dm, by simp +decide [z, hs₁_nz], ?_,
            fun a ha ↦ (hs₁_fr a ha).trans (hfr_s a ha)⟩
          have hex : ∃ j ≤ i + 1, freq (window (I.txtFin hval) j (I.patFin hval).length) =
              freq (I.patFin hval) := ⟨i + 1, le_rfl, hmatch_next.mp hnz1⟩
          rw [ite_eq_left hex]
          simp +decide [z]
        · let z := s₁.set zero 0
          have hchk : ExecWithin (B := .standard) w
              (ram[ if nz = zero then [ out ← one ] else [ zero ← zero ] ]) s₁ z 3 := by
            have hc : ¬(Cond.eq nz zero).Holds s₁ := by simp [Cond.holds_eq, hnz1, hs₁_fix.r_zero]
            have hcp : ExecWithin (B := .standard) w (ram[ zero ← zero ]) s₁ z 1 := by
              simpa only [z, hs₁_fix.r_zero] using
                (ExecWithin.copy (B := .standard) (w := w) (x := s₁) (d := zero) (s := zero))
            exact ExecWithin.branch_neg hc hcp
          refine ⟨z, (hs₁_exec.seq hchk).mono (by omega), ?_, by simp +decide [z, hs₁_idx]⟩
          refine ⟨by omega, hs₁_fix.set_zero, by simp +decide [z, hs₁_lim, hlim_s],
            by simpa [z] using hs₁_dm, by simp +decide [z, hs₁_nz], ?_,
            fun a ha ↦ (hs₁_fr a ha).trans (hfr_s a ha)⟩
          have hiff : (∃ j ≤ i + 1, freq (window (I.txtFin hval) j (I.patFin hval).length) =
              freq (I.patFin hval)) ↔
              (∃ j ≤ i, freq (window (I.txtFin hval) j (I.patFin hval).length) =
              freq (I.patFin hval)) := by
            constructor
            · rintro ⟨j, hj, hfreq⟩
              by_cases hjeq : j = i + 1
              · subst hjeq; exact absurd (hmatch_next.mpr hfreq) hnz1
              · exact ⟨j, by omega, hfreq⟩
            · rintro ⟨j, hj, hfreq⟩
              exact ⟨j, by omega, hfreq⟩
          rw [show z.regs out = s.regs out by simp +decide [z, hs₁_out], hout_s]
          by_cases hq : ∃ j ≤ i, freq (window (I.txtFin hval) j (I.patFin hval).length) =
              freq (I.patFin hval)
          · rw [ite_eq_left hq, ite_eq_left (hiff.mpr hq)]
          · rw [ite_eq_right hq, ite_eq_right (fun h ↦ hq (hiff.mp h))])
      (x := x₅) (by simp +decide [x₅])
      ⟨Nat.zero_le _, (hx₄_fix.set_of_gt (by decide) _).set_of_gt (by decide) _,
        by simp +decide [x₅, x₄a], by simpa [x₅, x₄a] using hx₄_dm,
        by simp +decide [x₅, x₄a, hx₄_nz, hx₃_nz],
        by
          have hiff0 : (∃ j ≤ 0, freq (window (I.txtFin hval) j (I.patFin hval).length) =
              freq (I.patFin hval)) ↔
              freq (window (I.txtFin hval) 0 (I.patFin hval).length) = freq (I.patFin hval) := by
            constructor
            · rintro ⟨j, hj, hfreq⟩
              have hj0 : j = 0 := by omega
              subst hj0; exact hfreq
            · intro hfreq; exact ⟨0, le_rfl, hfreq⟩
          rw [show x₅.regs out = x₄.regs out by simp +decide [x₅, x₄a],
            show x₅.regs idx = 0 by simp +decide [x₅], hx₄_out]
          by_cases hq : freq (window (I.txtFin hval) 0 (I.patFin hval).length) =
              freq (I.patFin hval)
          · rw [ite_eq_left hq, ite_eq_left (hiff0.mpr hq)]
          · rw [ite_eq_right hq, ite_eq_right (fun h ↦ hq (hiff0.mp h))],
        fun a ha ↦ by
          change x₄.mem a = _
          rw [hx₄_mem, hx₃_fr a ha, show x₂.mem = (Data.init I.encode : Data 18).mem from hx₁_mem]⟩
    have hx₅_idx : x₅.regs idx = 0 := by simp +decide [x₅]
    rw [hx₅_idx, Nat.sub_zero] at hy_exec
    have hbr : ExecWithin (B := .standard) w
        (ram[ if txtLen < patLen then [ zero ← zero ] else [
          ⟪permSetupCode⟫;
          if nz = zero then [ out ← one ] else [ zero ← zero ];
          lim ← txtLen - patLen; idx ← #0;
          while idx < lim do [
            ⟪permShiftCode⟫;
            if nz = zero then [ out ← one ] else [ zero ← zero ]
          ] ] ]) x₂ y
        ((5 * I.sigma + 30 * I.pat.length + 9) + 3 + 1 + 1 +
          ((I.txt.length - I.pat.length) * 31 + 2) + 2) := by
      refine (ExecWithin.branch_neg hcond
        (hx₃_exec.seq (hx₄_exec.seq (hx₄a_exec.seq (hx₅_exec.seq hy_exec))))).mono (by omega)
    refine ⟨y, (hx₁_exec.seq (hx₂_exec.seq hbr)).mono (by omega), ?_, hy_P.2.2.2.2.2.2⟩
    rw [hy_P.2.2.2.2.2.1, I.hasPermMatch_eq_decide hval]
    have hiff :
        (∃ j ≤ I.txt.length - I.pat.length,
          freq (window (I.txtFin hval) j (I.patFin hval).length) = freq (I.patFin hval)) ↔
          permMatchDecide (I.txtFin hval) (I.patFin hval) = true := by
      rw [permMatchDecide_eq_true_iff]
      have hplen := I.patFin_length hval
      have htlen := I.txtFin_length hval
      constructor
      · rintro ⟨j, hj, hfreq⟩; exact ⟨j, by omega, hfreq⟩
      · rintro ⟨j, hj, hfreq⟩; exact ⟨j, by omega, hfreq⟩
    by_cases hp : permMatchDecide (I.txtFin hval) (I.patFin hval) = true
    · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp]
    · have hnp : ¬(∃ j ≤ I.txt.length - I.pat.length,
          freq (window (I.txtFin hval) j (I.patFin hval).length) = freq (I.patFin hval)) :=
        fun h ↦ hp (hiff.mp h)
      rw [ite_eq_right hnp, ite_eq_right hp]

/-- **Theorem 2** (`thm:perm-time`, `main.tex:381-383`, Word-RAM `ComputesInTime`):
`permMatchProgram` decides permutation matching in `≤ 62 * n + 5 * σ + 37` Word-RAM instructions
for every valid instance with `m ≤ n`. -/
theorem permMatchProgram_computesInTime :
    permMatchProgram.ComputesInTime
      (fun _ I ↦ I.encode)
      (fun I _ ↦ 62 * I.txt.length + 5 * I.sigma + 37)
      (fun I w ↦ PermFits I w ∧ I.pat.length ≤ I.txt.length)
      BudgetInstance.hasPermMatch := by
  refine Code.computesInTime_program permMatchCode out fun I w ⟨hfit, hmn⟩ _ ↦ ?_
  obtain ⟨y, hex, hout, _⟩ := permMatchCode_exec I hfit
  exact ⟨y, hex.mono (by omega), hout⟩

/-- All-matches enumeration Word-RAM certificate (Remark, `main.tex:393-396`):
`permMatchesCode` writes the exact length-prefixed match list `I.allMatches` at `out = wsBase + σ`
in at most `5 * σ + 38 * n + 30 * m + 42` instructions (at most `5 * σ + 68 * n + 42` for `m ≤ n`),
modifying strictly `σ` working-memory words `[wsBase, wsBase + σ)` outside the output list. -/
theorem permMatchesCode_exec {w : ℕ} (I : BudgetInstance) (hfit : PermFits I w) :
    ∃ y, ExecWithin w permMatchesCode (Data.init I.encode) y
        (5 * I.sigma + 38 * I.txt.length + 30 * I.pat.length + 42) ∧
      outputList y.mem (y.regs out) = I.allMatches ∧
      y.regs out = I.wsBase + I.sigma ∧
      Fits w (y.regs out + I.allMatches.length) ∧
      (∀ a, ¬(I.wsBase ≤ a ∧ a < I.wsBase + I.sigma) →
        ¬(I.wsBase + I.sigma ≤ a ∧ a ≤ I.wsBase + I.sigma + I.allMatches.length) →
        y.mem a = (Data.init I.encode : Data 18).mem a) := by
  obtain ⟨hval, hw⟩ := hfit
  unfold permMatchesCode
  obtain ⟨x₁, hx₁_exec, hx₁_fix, hx₁_nz, hx₁_mem⟩ :=
    permHeaderCode_spec I (hw.of_le (by omega))
  set outBase := I.wsBase + I.sigma
  let x₁a := x₁.set out outBase
  have hx₁a_exec : ExecWithin w (ram[ out ← wsBase + sigma ]) x₁ x₁a 1 := by
    have hf : Fits w (I.wsBase + I.sigma) := hw.of_le (by simp [BudgetInstance.wsBase_eq]; omega)
    wram_exec [hx₁_fix.r_wsBase, hx₁_fix.r_sigma, hf]
  let x₂ := x₁a.set outCnt 0
  have hx₂_exec : ExecWithin (B := .standard) w (ram[ outCnt ← #0 ]) x₁a x₂ 1 :=
    ExecWithin.const (hw.of_le (by omega))
  have hx₂_fix : PermFixedRegs I x₂ :=
    (hx₁_fix.set_of_gt (by decide) _).set_of_gt (by decide) _
  by_cases hlt : I.txt.length < I.pat.length
  · have hcond : (Cond.lt txtLen patLen).Holds x₂ := by
      simp [Cond.holds_lt, hx₂_fix.r_txtLen, hx₂_fix.r_patLen, hlt]
    let y := x₂.write outBase 0
    have hbr : ExecWithin (B := .standard) w
        (ram[ if txtLen < patLen then [ *out ← outCnt ] else [
          ⟪permSetupCode⟫;
          if nz = zero then [ outCnt ← outCnt + one; addr ← out + outCnt; *addr ← zero ]
          else [ zero ← zero ];
          lim ← txtLen - patLen; idx ← #0;
          while idx < lim do [
            ⟪permShiftCode⟫;
            if nz = zero then [ outCnt ← outCnt + one; addr ← out + outCnt; *addr ← idx ]
            else [ zero ← zero ]
          ];
          *out ← outCnt ] ]) x₂ y 2 := by
      refine ExecWithin.branch_pos hcond ?_
      have ho : x₂.regs out = outBase := by simp +decide [x₂, x₁a]
      have hc : x₂.regs outCnt = 0 := by simp +decide [x₂]
      simpa only [y, ho, hc] using (ExecWithin.store (B := .standard) (w := w) (x := x₂)
        (a := out) (s := outCnt))
    have hall_nil : I.allMatches = [] := I.allMatches_of_lt hlt
    refine ⟨y, (hx₁_exec.seq (hx₁a_exec.seq (hx₂_exec.seq hbr))).mono (by omega), ?_,
      by simp +decide [y, x₂, x₁a, outBase],
      hw.of_le (by
        simp +decide [y, x₂, x₁a, outBase, hall_nil, BudgetInstance.wsBase_eq]; omega), ?_⟩
    · rw [hall_nil, outputList_eq_iff]
      exact ⟨by simp +decide [y, x₂, x₁a], Block.holdsList_nil _ _⟩
    · intro a _ hnotout
      simp only [y, Data.write_mem, x₂, x₁a, Data.set_mem, hx₁_mem]
      rw [Function.update_of_ne]
      intro ha_eq
      exact hnotout ⟨by omega, by omega⟩
  · have hmn : I.pat.length ≤ I.txt.length := by omega
    have hcond : ¬(Cond.lt txtLen patLen).Holds x₂ := by
      simp [Cond.holds_lt, hx₂_fix.r_txtLen, hx₂_fix.r_patLen, hmn]
    obtain ⟨x₃, hx₃_exec, hx₃_fix, hx₃_dm, hx₃_nz, hx₃_out, hx₃_cnt, _, hx₃_fr⟩ :=
      permSetupCode_spec hval hmn hw x₂ hx₂_fix (by simp +decide [x₂, x₁a, hx₁_nz])
        (by rw [show x₂.mem = (Data.init I.encode : Data 18).mem from hx₁_mem]
            exact init_holdsList_pat I)
        (by rw [show x₂.mem = (Data.init I.encode : Data 18).mem from hx₁_mem]
            exact init_holdsList_txt I)
    let prefMatches (k : ℕ) : List ℕ :=
      (List.range (k + 1)).filter fun j ↦
        decide (freq (window (I.txtFin hval) j (I.patFin hval).length) = freq (I.patFin hval))
    have hpref_len : ∀ k, (prefMatches k).length ≤ k + 1 := fun k ↦
      (List.length_filter_le _ _).trans (by simp)
    have hpref0 : prefMatches 0 =
        if freq (window (I.txtFin hval) 0 (I.patFin hval).length) = freq (I.patFin hval) then
          [0]
        else [] := by
      simp only [prefMatches, List.range_succ, List.range_zero, List.nil_append, List.filter_cons,
        List.filter_nil, decide_eq_true_eq]
    have hmatch0_iff : x₃.regs nz = 0 ↔
        freq (window (I.txtFin hval) 0 (I.patFin hval).length) = freq (I.patFin hval) := by
      rw [hx₃_nz, ← freq_window_eq_iff_nonzeroCount_zero]
    obtain ⟨x₄, hx₄_exec, hx₄_fix, hx₄_dm, hx₄_nz, hx₄_out, hx₄_cnt, hx₄_list, hx₄_fr⟩ :
        ∃ x₄, ExecWithin (B := .standard) w
          (ram[ if nz = zero then [ outCnt ← outCnt + one; addr ← out + outCnt; *addr ← zero ]
            else [ zero ← zero ] ]) x₃ x₄ 5 ∧
          PermFixedRegs I x₄ ∧
          DeltaMem I I.wsBase (parikhDiff (I.txtFin hval) (I.patFin hval) 0) x₄.mem ∧
          x₄.regs nz = x₃.regs nz ∧
          x₄.regs out = outBase ∧
          x₄.regs outCnt = (prefMatches 0).length ∧
          Block.HoldsList (outBase + 1) (prefMatches 0) x₄.mem ∧
          ∀ a, ¬(I.wsBase ≤ a ∧ a < I.wsBase + I.sigma) →
            ¬(outBase + 1 ≤ a ∧ a < outBase + 1 + (prefMatches 0).length) →
            x₄.mem a = (Data.init I.encode : Data 18).mem a := by
      have hx₃_out' : x₃.regs out = outBase := hx₃_out.trans (by simp +decide [x₂, x₁a])
      have hx₃_cnt' : x₃.regs outCnt = 0 := hx₃_cnt.trans (by simp +decide [x₂])
      by_cases hz0 : x₃.regs nz = 0
      · let x₄ := ((x₃.set outCnt 1).set addr (outBase + 1)).write (outBase + 1) 0
        have hstep : ExecWithin (B := .standard) w
            (ram[ if nz = zero then [ outCnt ← outCnt + one; addr ← out + outCnt; *addr ← zero ]
              else [ zero ← zero ] ]) x₃ x₄ 5 := by
          have hc : (Cond.eq nz zero).Holds x₃ := by simp [Cond.holds_eq, hz0, hx₃_fix.r_zero]
          have hbody : ExecWithin w
              (ram[ outCnt ← outCnt + one; addr ← out + outCnt; *addr ← zero ]) x₃ x₄ 3 := by
            wram_exec [hx₃_cnt', hx₃_fix.r_one, hx₃_out', hx₃_fix.r_zero,
              hw.of_le (by omega : 1 ≤ _),
              hw.of_le (by simp [outBase, BudgetInstance.wsBase_eq]; omega : outBase + 1 ≤ _)]
          exact (ExecWithin.branch_pos hc hbody).mono (by omega)
        have hp0 : prefMatches 0 = [0] := by rw [hpref0, ite_eq_left (hmatch0_iff.mp hz0)]
        refine ⟨x₄, hstep,
          ((hx₃_fix.set_of_gt (by decide) _).set_of_gt (by decide) _).write _ _,
          fun c ↦ by
            simp only [x₄, Data.write_mem, Data.set_mem]
            rw [Function.update_of_ne (by simp [outBase]; omega)]
            exact hx₃_dm c,
          by simp +decide [x₄], by simp +decide [x₄, hx₃_out'], by simp +decide [x₄, hp0], ?_, ?_⟩
        · rw [hp0]
          simpa [x₄] using (Block.holdsList_nil (outBase + 1) x₃.mem).append_one 0
        · intro a ha1 ha2
          rw [hp0] at ha2
          simp only [List.length_singleton] at ha2
          simp only [x₄, Data.write_mem, Data.set_mem]
          rw [Function.update_of_ne (by omega), hx₃_fr a ha1,
            show x₂.mem = (Data.init I.encode : Data 18).mem from hx₁_mem]
      · let x₄ := x₃.set zero 0
        have hstep : ExecWithin (B := .standard) w
            (ram[ if nz = zero then [ outCnt ← outCnt + one; addr ← out + outCnt; *addr ← zero ]
              else [ zero ← zero ] ]) x₃ x₄ 5 := by
          have hc : ¬(Cond.eq nz zero).Holds x₃ := by simp [Cond.holds_eq, hz0, hx₃_fix.r_zero]
          have hcp : ExecWithin (B := .standard) w (ram[ zero ← zero ]) x₃ x₄ 1 := by
            simpa only [x₄, hx₃_fix.r_zero] using
              (ExecWithin.copy (B := .standard) (w := w) (x := x₃) (d := zero) (s := zero))
          exact (ExecWithin.branch_neg hc hcp).mono (by omega)
        have hp0 : prefMatches 0 = [] := by
          rw [hpref0, ite_eq_right (fun h ↦ hz0 (hmatch0_iff.mpr h))]
        refine ⟨x₄, hstep, hx₃_fix.set_zero, by simpa [x₄] using hx₃_dm, by simp +decide [x₄],
          by simp +decide [x₄, hx₃_out'], by simp +decide [x₄, hx₃_cnt', hp0],
          by rw [hp0]; exact Block.holdsList_nil _ _, ?_⟩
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
      s.regs outCnt = (prefMatches k).length ∧
      DeltaMem I I.wsBase (parikhDiff (I.txtFin hval) (I.patFin hval) k) s.mem ∧
      s.regs nz = nonzeroCount (parikhDiff (I.txtFin hval) (I.patFin hval) k) ∧
      Block.HoldsList (outBase + 1) (prefMatches k) s.mem ∧
      ∀ a, ¬(I.wsBase ≤ a ∧ a < I.wsBase + I.sigma) →
        ¬(outBase + 1 ≤ a ∧ a < outBase + 1 + (prefMatches k).length) →
        s.mem a = (Data.init I.encode : Data 18).mem a
    obtain ⟨y1, hy1_exec, hy1_P, _⟩ := ExecWithin.loop_count
      (w := w) (N := I.txt.length - I.pat.length) (T := 35) (index := idx) (limit := lim) P4
      (fun s hs ↦ hs.2.2.1)
      (fun s hs hlt ↦ by
        obtain ⟨hk_le, hfix_s, hlim_s, hout_s, hcnt_s, hdm_s, hnz_s, hlist_s, hfr_s⟩ := hs
        set i := s.regs idx
        have hi_lt : i + I.pat.length < I.txt.length := by omega
        have htxt_s : Block.HoldsList (4 + I.pat.length) I.txt s.mem :=
          (init_holdsList_txt I).frame fun a ha1 ha2 ↦
            hfr_s a (by simp [BudgetInstance.wsBase_eq]; omega)
              (by simp [outBase, BudgetInstance.wsBase_eq]; omega)
        obtain ⟨s₁, hs₁_exec, hs₁_fix, hs₁_idx, hs₁_dm, hs₁_nz, hs₁_lim, hs₁_out, hs₁_cnt, _,
          hs₁_fr⟩ := permShiftCode_spec hval hi_lt hw s hfix_s rfl hdm_s hnz_s htxt_s
        have hs₁_list : Block.HoldsList (outBase + 1) (prefMatches i) s₁.mem :=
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
        · have hlen_le : (prefMatches i).length ≤ i + 1 := hpref_len i
          let c' := (prefMatches i).length + 1
          let z := ((s₁.set outCnt c').set addr (outBase + c')).write (outBase + c') (i + 1)
          have hchk : ExecWithin (B := .standard) w
              (ram[ if nz = zero then [ outCnt ← outCnt + one; addr ← out + outCnt; *addr ← idx ]
                else [ zero ← zero ] ]) s₁ z 5 := by
            have hc : (Cond.eq nz zero).Holds s₁ := by simp [Cond.holds_eq, hnz1, hs₁_fix.r_zero]
            have hbody : ExecWithin w
                (ram[ outCnt ← outCnt + one; addr ← out + outCnt; *addr ← idx ]) s₁ z 3 := by
              have hf_oc : Fits w ((prefMatches i).length + 1) := hw.of_le (by omega)
              have hf_addr : Fits w (outBase + ((prefMatches i).length + 1)) :=
                hw.of_le (by simp [outBase, BudgetInstance.wsBase_eq]; omega)
              wram_exec [hs₁_cnt, hcnt_s, hs₁_fix.r_one, hs₁_out, hout_s, hs₁_idx, hf_oc, hf_addr]
            exact (ExecWithin.branch_pos hc hbody).mono (by omega)
          have hp_eq : prefMatches (i + 1) = prefMatches i ++ [i + 1] := by
            rw [hpref_succ, ite_eq_left (hmatch_next.mp hnz1)]
          refine ⟨z, (hs₁_exec.seq hchk).mono (by omega), ?_, by simp +decide [z, hs₁_idx]⟩
          refine ⟨by omega,
            ((hs₁_fix.set_of_gt (by decide) _).set_of_gt (by decide) _).write _ _,
            by simp +decide [z, hs₁_lim, hlim_s], by simp +decide [z, hs₁_out, hout_s],
            by simp +decide [z, hp_eq, c'], ?_, by simp +decide [z, hs₁_nz], ?_, ?_⟩
          · intro c
            simp only [z, Data.write_mem, Data.set_mem]
            rw [Function.update_of_ne (by simp [outBase, c']; omega)]
            exact hs₁_dm c
          · rw [hp_eq]
            have haddr_eq : outBase + c' = outBase + 1 + (prefMatches i).length := by omega
            simpa only [z, Data.write_mem, Data.set_mem, haddr_eq] using
              hs₁_list.append_one (i + 1)
          · intro a ha1 ha2
            rw [hp_eq] at ha2
            simp only [List.length_append, List.length_singleton] at ha2
            simp only [z, Data.write_mem, Data.set_mem]
            rw [Function.update_of_ne (by omega)]
            exact (hs₁_fr a ha1).trans (hfr_s a ha1 (by omega))
        · let z := s₁.set zero 0
          have hchk : ExecWithin (B := .standard) w
              (ram[ if nz = zero then [ outCnt ← outCnt + one; addr ← out + outCnt; *addr ← idx ]
                else [ zero ← zero ] ]) s₁ z 5 := by
            have hc : ¬(Cond.eq nz zero).Holds s₁ := by simp [Cond.holds_eq, hnz1, hs₁_fix.r_zero]
            have hcp : ExecWithin (B := .standard) w (ram[ zero ← zero ]) s₁ z 1 := by
              simpa only [z, hs₁_fix.r_zero] using
                (ExecWithin.copy (B := .standard) (w := w) (x := s₁) (d := zero) (s := zero))
            exact (ExecWithin.branch_neg hc hcp).mono (by omega)
          have hp_eq : prefMatches (i + 1) = prefMatches i := by
            rw [hpref_succ, ite_eq_right (fun h ↦ hnz1 (hmatch_next.mpr h))]
          refine ⟨z, (hs₁_exec.seq hchk).mono (by omega), ?_, by simp +decide [z, hs₁_idx]⟩
          refine ⟨by omega, hs₁_fix.set_zero, by simp +decide [z, hs₁_lim, hlim_s],
            by simp +decide [z, hs₁_out, hout_s], by simp +decide [z, hs₁_cnt, hcnt_s, hp_eq],
            by simpa [z] using hs₁_dm, by simp +decide [z, hs₁_nz],
            by rw [hp_eq]; simpa [z] using hs₁_list, ?_⟩
          intro a ha1 ha2
          rw [hp_eq] at ha2
          exact (hs₁_fr a ha1).trans (hfr_s a ha1 ha2))
      (x := x₅) (by simp +decide [x₅])
      ⟨Nat.zero_le _, (hx₄_fix.set_of_gt (by decide) _).set_of_gt (by decide) _,
        by simp +decide [x₅, x₄a], by simp +decide [x₅, x₄a, hx₄_out],
        by simp +decide [x₅, x₄a, hx₄_cnt], by simpa [x₅, x₄a] using hx₄_dm,
        by simp +decide [x₅, x₄a, hx₄_nz, hx₃_nz], by simpa [x₅, x₄a] using hx₄_list,
        fun a ha1 ha2 ↦ hx₄_fr a ha1 ha2⟩
    have hx₅_idx : x₅.regs idx = 0 := by simp +decide [x₅]
    rw [hx₅_idx, Nat.sub_zero] at hy1_exec
    let y := y1.write outBase (prefMatches (I.txt.length - I.pat.length)).length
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
    have hbr : ExecWithin (B := .standard) w
        (ram[ if txtLen < patLen then [ *out ← outCnt ] else [
          ⟪permSetupCode⟫;
          if nz = zero then [ outCnt ← outCnt + one; addr ← out + outCnt; *addr ← zero ]
          else [ zero ← zero ];
          lim ← txtLen - patLen; idx ← #0;
          while idx < lim do [
            ⟪permShiftCode⟫;
            if nz = zero then [ outCnt ← outCnt + one; addr ← out + outCnt; *addr ← idx ]
            else [ zero ← zero ]
          ];
          *out ← outCnt ] ]) x₂ y
        ((5 * I.sigma + 30 * I.pat.length + 9) + 5 + 1 + 1 +
          ((I.txt.length - I.pat.length) * 37 + 2) + 1 + 2) := by
      refine (ExecWithin.branch_neg hcond
        (hx₃_exec.seq (hx₄_exec.seq (hx₄a_exec.seq (hx₅_exec.seq (hy1_exec.seq hstore)))))).mono
        (by omega)
    have hall_len : I.allMatches.length ≤ I.txt.length + 1 := by
      rw [← hpref_all]
      exact (hpref_len _).trans (by omega)
    refine ⟨y, (hx₁_exec.seq (hx₁a_exec.seq (hx₂_exec.seq hbr))).mono (by omega), ?_,
      by simp +decide [y, hy1_P.2.2.2.1, outBase],
      hw.of_le (by simp +decide [y, hy1_P.2.2.2.1, outBase, BudgetInstance.wsBase_eq]; omega), ?_⟩
    · rw [outputList_eq_iff, show y.regs out = outBase by simp +decide [y, hy1_P.2.2.2.1]]
      refine ⟨by simp [y, hpref_all], ?_⟩
      rw [← hpref_all]
      exact hy1_P.2.2.2.2.2.2.2.1.frame fun a ha1 _ ↦ by
        simp only [y, Data.write_mem]
        rw [Function.update_of_ne (by omega)]
    · intro a ha1 ha2
      simp only [y, Data.write_mem]
      rw [Function.update_of_ne (by intro h; exact ha2 ⟨by omega, by omega⟩)]
      exact hy1_P.2.2.2.2.2.2.2.2 a ha1 (by rw [hpref_all]; omega)

/-- Word-RAM `ComputesListInTime` certificate for Algorithm 1's all-matches enumeration
(Remark, `main.tex:393-396`): `≤ 68 * n + 5 * σ + 43` instructions for `m ≤ n`. -/
theorem permMatchesProgram_computesListInTime :
    permMatchesProgram.ComputesListInTime
      (fun _ I ↦ I.encode)
      (fun I _ ↦ 68 * I.txt.length + 5 * I.sigma + 43)
      (fun I w ↦ PermFits I w ∧ I.pat.length ≤ I.txt.length)
      BudgetInstance.allMatches := by
  refine Code.computesListInTime_program permMatchesCode out fun I w ⟨hfit, hmn⟩ _ ↦ ?_
  obtain ⟨y, hex, hout, _, hfit_out, _⟩ := permMatchesCode_exec I hfit
  exact ⟨y, hex.mono (by omega), hout, hfit_out⟩

/-- Asymptotic `O(n + σ)` time bound of Theorem 2 (`thm:perm-time`). -/
theorem permMatch_time_isBigO :
    (fun p : ℕ × ℕ ↦ ((62 * p.1 + 5 * p.2 + 37 : ℕ) : ℝ))
      =O[Filter.principal {p : ℕ × ℕ | 1 ≤ p.1 + p.2}]
      (fun p : ℕ × ℕ ↦ ((p.1 + p.2 : ℕ) : ℝ)) :=
  isBigO_linear_add fun _ ↦ le_rfl

/-- Asymptotic `O(σ)` working-space bound of Theorem 2 (`thm:perm-time`, `σ` words). -/
theorem permMatch_space_isBigO :
    (fun σ : ℕ ↦ ((σ : ℕ) : ℝ)) =O[⊤] (fun σ : ℕ ↦ (σ : ℝ)) :=
  isBigO_linear_mul (C := 1) fun σ ↦ by omega

end Papers.arxiv_2601_09577
