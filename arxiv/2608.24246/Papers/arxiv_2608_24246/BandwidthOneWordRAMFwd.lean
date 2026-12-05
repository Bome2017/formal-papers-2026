module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Da-Jung Cho, Szilárd Zsolt Fazekas, Max
   Wiedenhöft, "Deterministic Bandwidth of Finite Languages", arXiv:2608.24246,
   https://arxiv.org/abs/2608.24246, DOI: https://doi.org/10.4204/EPTCS.451.7. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24246.BandwidthOneProgram
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.Linarith

/-! # Word RAM Verification of Phases 1–3 (Setup, Forward Layers, Maximum Length)

Shared state invariants (`Flag`, `ZeroOn`, `MemOnlyWrites`, `SetupRegs`, `InputMem`,
`FwdLayerOk`, `ILayerOk`, `BackLayerOk`, `LetterRowOk`) and step-counted correctness proofs for
Phases 1–3 (`codeSetup`, `codeFwd`, `codeMaxLen`) of `bandwidth1Decider`.

## Main definitions

* `Flag`, `ZeroOn`, `MemOnlyWrites`: Boolean cell encoding, zero-range, and disjoint-write frame
  predicates.
* `SetupRegs`, `InputMem`: immutable setup-register and read-only input-table invariants.
* `FwdLayerOk`, `ILayerOk`, `BackLayerOk`, `LetterRowOk`: array-realization predicates.

## Main results

* `codeSetup_spec`, `codeFwd_spec`, `codeMaxLen_spec`: step-counted correctness and
  frame-preservation theorems for Phases 1–3.
-/

public section

namespace Papers.arxiv_2608_24246

open Cslib.WordRAM BW1Reg

/-! ## Arithmetic, Flag, and Memory-Frame Helpers -/

/-- A memory cell or register value `v ∈ {0, 1}` realizes proposition `P`. -/
@[expose] def Flag (v : ℕ) (P : Prop) : Prop :=
  v ≤ 1 ∧ (v = 1 ↔ P)

theorem flag_zero_of_not {P : Prop} (h : ¬ P) : Flag 0 P :=
  ⟨Nat.zero_le 1, by simp [h]⟩

theorem flag_one_of {P : Prop} (h : P) : Flag 1 P :=
  ⟨le_rfl, by simp [h]⟩

theorem flag_eq_one {v : ℕ} {P : Prop} (h : Flag v P) (hP : P) : v = 1 :=
  h.2.mpr hP

theorem flag_eq_zero {v : ℕ} {P : Prop} (h : Flag v P) (hP : ¬ P) : v = 0 := by
  have h1 := h.1
  have hne : v ≠ 1 := fun hv ↦ hP (h.2.mp hv)
  omega

theorem flag_of_bool (b : Bool) : Flag (if b then 1 else 0) (b = true) := by
  cases b <;> simp [Flag]

theorem flag_congr {v : ℕ} {P Q : Prop} (h : Flag v P) (hiff : P ↔ Q) : Flag v Q :=
  ⟨h.1, h.2.trans hiff⟩

/-- Every address in `[lo, hi)` holds `0`. -/
@[expose] def ZeroOn (mem : ℕ → ℕ) (lo hi : ℕ) : Prop :=
  ∀ addr, lo ≤ addr → addr < hi → mem addr = 0

/-- Memory `mem₂` agrees with `mem₁` everywhere outside `[lo, hi)`. -/
@[expose] def MemOnlyWrites (mem₁ mem₂ : ℕ → ℕ) (lo hi : ℕ) : Prop :=
  ∀ addr, ¬ (lo ≤ addr ∧ addr < hi) → mem₂ addr = mem₁ addr

theorem MemOnlyWrites.refl (mem : ℕ → ℕ) (lo hi : ℕ) : MemOnlyWrites mem mem lo hi :=
  fun _ _ ↦ rfl

theorem MemOnlyWrites.trans {m₁ m₂ m₃ : ℕ → ℕ} {lo hi : ℕ}
    (h₁ : MemOnlyWrites m₁ m₂ lo hi) (h₂ : MemOnlyWrites m₂ m₃ lo hi) :
    MemOnlyWrites m₁ m₃ lo hi :=
  fun a ha ↦ (h₂ a ha).trans (h₁ a ha)

theorem MemOnlyWrites.mono {m₁ m₂ : ℕ → ℕ} {lo hi lo' hi' : ℕ}
    (h : MemOnlyWrites m₁ m₂ lo hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    MemOnlyWrites m₁ m₂ lo' hi' :=
  fun a ha ↦ h a (fun h' ↦ ha ⟨hlo.trans h'.1, h'.2.trans_le hhi⟩)

theorem MemOnlyWrites.update {m : ℕ → ℕ} {a v lo hi : ℕ} (ha : lo ≤ a ∧ a < hi) :
    MemOnlyWrites m (Function.update m a v) lo hi := by
  intro b hb
  refine Function.update_of_ne (fun hba ↦ hb ?_) v m
  rw [hba]
  exact ha

theorem MemOnlyWrites.preserves_zeroOn {m₁ m₂ : ℕ → ℕ} {lo hi lo' hi' : ℕ}
    (h : MemOnlyWrites m₁ m₂ lo hi) (hz : ZeroOn m₁ lo' hi')
    (hdisj : hi' ≤ lo ∨ hi ≤ lo') : ZeroOn m₂ lo' hi' := by
  intro a h1 h2
  rw [h a (by omega)]
  exact hz a h1 h2

/-- Row-major index bound: `i < A → j < B → i * B + j < A * B`. -/
theorem mul_add_lt_mul_of_lt {i A j B : ℕ} (hi : i < A) (hj : j < B) :
    i * B + j < A * B := by
  have h1 : (i + 1) * B ≤ A * B := Nat.mul_le_mul_right B hi
  have h2 : i * B + B = (i + 1) * B := by rw [Nat.add_mul, Nat.one_mul]
  omega

/-- For any `x : FiniteDFAInput`, `x.numSymbols ≤ x.numStates * x.numSymbols`. -/
theorem numSymbols_le_mul (x : FiniteDFAInput) :
    x.numSymbols ≤ x.numStates * x.numSymbols := by
  calc x.numSymbols = 1 * x.numSymbols := (Nat.one_mul _).symm
    _ ≤ x.numStates * x.numSymbols := Nat.mul_le_mul_right _ x.numStates_pos

/-! ## Shared State Invariants -/

/-- The 14 setup registers (`0..13`), fixed by `codeSetup` and preserved by all later phases. -/
structure SetupRegs (x : FiniteDFAInput) (y : Data 27) : Prop where
  zero : y.regs rZero = 0
  one : y.regs rOne = 1
  n : y.regs rN = x.numStates
  m : y.regs rM = x.numSymbols
  start : y.regs rStart = x.start
  acc : y.regs rBAcc = bAcc
  delta : y.regs rBDelta = bDelta x.numStates
  fwd : y.regs rBFwd = bFwd x.numStates x.numSymbols
  iBase : y.regs rBI = bI x.numStates x.numSymbols
  back : y.regs rBBack = bBack x.numStates x.numSymbols
  aBase : y.regs rBA = bA x.numStates x.numSymbols
  inBase : y.regs rBIn = bIn x.numStates x.numSymbols
  outBase : y.regs rBOut = bOut x.numStates x.numSymbols
  fallBase : y.regs rBFall = bFall x.numStates x.numSymbols

theorem SetupRegs.set_of_ge {x : FiniteDFAInput} {y : Data 27} (h : SetupRegs x y)
    {r : Fin 27} (hr : 14 ≤ r.val) (v : ℕ) : SetupRegs x (y.set r v) := by
  have hne : ∀ k : Fin 27, k.val < 14 → k ≠ r := fun k hk heq ↦ by
    have := congrArg Fin.val heq; omega
  exact ⟨by rw [Data.set_regs_of_ne (hne _ (by decide))]; exact h.zero,
    by rw [Data.set_regs_of_ne (hne _ (by decide))]; exact h.one,
    by rw [Data.set_regs_of_ne (hne _ (by decide))]; exact h.n,
    by rw [Data.set_regs_of_ne (hne _ (by decide))]; exact h.m,
    by rw [Data.set_regs_of_ne (hne _ (by decide))]; exact h.start,
    by rw [Data.set_regs_of_ne (hne _ (by decide))]; exact h.acc,
    by rw [Data.set_regs_of_ne (hne _ (by decide))]; exact h.delta,
    by rw [Data.set_regs_of_ne (hne _ (by decide))]; exact h.fwd,
    by rw [Data.set_regs_of_ne (hne _ (by decide))]; exact h.iBase,
    by rw [Data.set_regs_of_ne (hne _ (by decide))]; exact h.back,
    by rw [Data.set_regs_of_ne (hne _ (by decide))]; exact h.aBase,
    by rw [Data.set_regs_of_ne (hne _ (by decide))]; exact h.inBase,
    by rw [Data.set_regs_of_ne (hne _ (by decide))]; exact h.outBase,
    by rw [Data.set_regs_of_ne (hne _ (by decide))]; exact h.fallBase⟩

theorem SetupRegs.write {x : FiniteDFAInput} {y : Data 27} (h : SetupRegs x y)
    (a v : ℕ) : SetupRegs x (y.write a v) :=
  ⟨h.zero, h.one, h.n, h.m, h.start, h.acc, h.delta, h.fwd, h.iBase, h.back,
    h.aBase, h.inBase, h.outBase, h.fallBase⟩

/-- Read-only input tables (`Acc` and `Delta`) match `x`. -/
structure InputMem (x : FiniteDFAInput) (mem : ℕ → ℕ) : Prop where
  acc : ∀ q : Fin x.numStates, mem (bAcc + q.val) = if x.accept q then 1 else 0
  delta : ∀ (q : Fin x.numStates) (a : Fin x.numSymbols),
    mem (bDelta x.numStates + q.val * x.numSymbols + a.val) = x.encodedStep q a

theorem InputMem.of_memOnlyWrites {x : FiniteDFAInput} {m₁ m₂ : ℕ → ℕ} {lo hi : ℕ}
    (hin : InputMem x m₁) (hwr : MemOnlyWrites m₁ m₂ lo hi)
    (hlo : bFwd x.numStates x.numSymbols ≤ lo) : InputMem x m₂ where
  acc q := by
    have ha : bAcc + q.val < bFwd x.numStates x.numSymbols := by
      simp only [bAcc_eq, bFwd_eq]; omega
    rw [hwr _ (by omega)]
    exact hin.acc q
  delta q a := by
    have hqm : q.val * x.numSymbols + a.val < x.numStates * x.numSymbols :=
      mul_add_lt_mul_of_lt q.isLt a.isLt
    have ha : bDelta x.numStates + q.val * x.numSymbols + a.val <
        bFwd x.numStates x.numSymbols := by
      simp only [bDelta_eq, bFwd_eq]; omega
    rw [hwr _ (by omega)]
    exact hin.delta q a

/-- Layer `t` of the `Fwd` array realizes `fwdLayer x.toPartialDFA t`. -/
@[expose] def FwdLayerOk (x : FiniteDFAInput) (mem : ℕ → ℕ) (t : ℕ) : Prop :=
  ∀ q : Fin x.numStates,
    Flag (mem (bFwd x.numStates x.numSymbols + t * x.numStates + q.val))
      (q ∈ fwdLayer x.toPartialDFA t)

theorem FwdLayerOk.of_memOnlyWrites {x : FiniteDFAInput} {m₁ m₂ : ℕ → ℕ} {t lo hi : ℕ}
    (hf : FwdLayerOk x m₁ t) (ht : t < x.numStates) (hwr : MemOnlyWrites m₁ m₂ lo hi)
    (hdisj : bI x.numStates x.numSymbols ≤ lo ∨ hi ≤ bFwd x.numStates x.numSymbols) :
    FwdLayerOk x m₂ t := by
  intro q
  have hlt : t * x.numStates + q.val < x.numStates * x.numStates :=
    mul_add_lt_mul_of_lt ht q.isLt
  have haddr : bFwd x.numStates x.numSymbols ≤
        bFwd x.numStates x.numSymbols + t * x.numStates + q.val ∧
      bFwd x.numStates x.numSymbols + t * x.numStates + q.val <
        bI x.numStates x.numSymbols := by
    simp only [bI_eq]; omega
  rw [hwr _ (by omega)]
  exact hf q

/-- Entry `t` of the `I` array realizes `(fwdLayer x.toPartialDFA t ∩ accept).Nonempty`. -/
@[expose] def ILayerOk (x : FiniteDFAInput) (mem : ℕ → ℕ) (t : ℕ) : Prop :=
  Flag (mem (bI x.numStates x.numSymbols + t))
    ((fwdLayer x.toPartialDFA t ∩ x.toPartialDFA.accept).Nonempty)

theorem ILayerOk.of_memOnlyWrites {x : FiniteDFAInput} {m₁ m₂ : ℕ → ℕ} {t lo hi : ℕ}
    (hiok : ILayerOk x m₁ t) (ht : t < x.numStates) (hwr : MemOnlyWrites m₁ m₂ lo hi)
    (hdisj : bBack x.numStates x.numSymbols ≤ lo ∨ hi ≤ bI x.numStates x.numSymbols) :
    ILayerOk x m₂ t := by
  have haddr : bI x.numStates x.numSymbols ≤ bI x.numStates x.numSymbols + t ∧
      bI x.numStates x.numSymbols + t < bBack x.numStates x.numSymbols := by
    simp only [bBack_eq]; omega
  unfold ILayerOk
  rw [hwr _ (by omega)]
  exact hiok

/-- Layer `t` of the `Back` array realizes `backLayer x.toPartialDFA t`. -/
@[expose] def BackLayerOk (x : FiniteDFAInput) (mem : ℕ → ℕ) (t : ℕ) : Prop :=
  ∀ q : Fin x.numStates,
    Flag (mem (bBack x.numStates x.numSymbols + t * x.numStates + q.val))
      (q ∈ backLayer x.toPartialDFA t)

theorem BackLayerOk.of_memOnlyWrites {x : FiniteDFAInput} {m₁ m₂ : ℕ → ℕ} {t lo hi : ℕ}
    (hb : BackLayerOk x m₁ t) (ht : t < x.numStates) (hwr : MemOnlyWrites m₁ m₂ lo hi)
    (hdisj : bA x.numStates x.numSymbols ≤ lo ∨ hi ≤ bBack x.numStates x.numSymbols) :
    BackLayerOk x m₂ t := by
  intro q
  have hlt : t * x.numStates + q.val < x.numStates * x.numStates :=
    mul_add_lt_mul_of_lt ht q.isLt
  have haddr : bBack x.numStates x.numSymbols ≤
        bBack x.numStates x.numSymbols + t * x.numStates + q.val ∧
      bBack x.numStates x.numSymbols + t * x.numStates + q.val <
        bA x.numStates x.numSymbols := by
    simp only [bA_eq]; omega
  rw [hwr _ (by omega)]
  exact hb q

/-- Row `i` of the `A` array realizes `maxLenLetters x.toPartialDFA N i`. -/
@[expose] def LetterRowOk (x : FiniteDFAInput) (N : ℕ) (mem : ℕ → ℕ) (i : ℕ) : Prop :=
  ∀ a : Fin x.numSymbols,
    Flag (mem (bA x.numStates x.numSymbols + i * x.numSymbols + a.val))
      (a ∈ maxLenLetters x.toPartialDFA N i)

theorem LetterRowOk.of_memOnlyWrites {x : FiniteDFAInput} {N : ℕ} {m₁ m₂ : ℕ → ℕ} {i lo hi : ℕ}
    (hl : LetterRowOk x N m₁ i) (hi_lt : i < x.numStates) (hwr : MemOnlyWrites m₁ m₂ lo hi)
    (hdisj : bIn x.numStates x.numSymbols ≤ lo ∨ hi ≤ bA x.numStates x.numSymbols) :
    LetterRowOk x N m₂ i := by
  intro a
  have hlt : i * x.numSymbols + a.val < x.numStates * x.numSymbols :=
    mul_add_lt_mul_of_lt hi_lt a.isLt
  have haddr : bA x.numStates x.numSymbols ≤
        bA x.numStates x.numSymbols + i * x.numSymbols + a.val ∧
      bA x.numStates x.numSymbols + i * x.numSymbols + a.val <
        bIn x.numStates x.numSymbols := by
    simp only [bIn_eq]; omega
  rw [hwr _ (by omega)]
  exact hl a

/-! ## Structured Word RAM Code for Phases 1–3 -/

/-- Phase 1: Load `n, m, s`, compute all disjoint array base addresses, initialize
`Fwd[0, s] = 1` and `ReachIn[0, s] = 1`, and set `rHasWord = 0`, `rMaxLen = 0`, `rAns = 1`. -/
@[expose] def codeSetup : Code .standard 27 := ram[
  rOne ← #1;
  rN ← *rOne;
  rTmp ← #2;
  rM ← *rTmp;
  rTmp ← #3;
  rStart ← *rTmp;
  rBAcc ← #4;
  rBDelta ← rBAcc + rN;
  rTmp ← rN * rM;
  rBFwd ← rBDelta + rTmp;
  rVal ← rN * rN;
  rBI ← rBFwd + rVal;
  rBBack ← rBI + rN;
  rBA ← rBBack + rVal;
  rBIn ← rBA + rTmp;
  rBOut ← rBIn + rVal;
  rBFall ← rBOut + rVal;
  rAddr ← rBFwd + rStart;
  *rAddr ← rOne;
  rAddr ← rBIn + rStart;
  *rAddr ← rOne;
  rHasWord ← #0;
  rMaxLen ← #0;
  rAns ← #1
]

/-- Phase 2 inner symbol step: propagate `Fwd[t, q] = 1` along `δ(q, a)` into `Fwd[t + 1, q']`. -/
@[expose] def codeFwdA : Code .standard 27 := ram[
  rAddr ← rRow2 + rA;
  rNxt ← *rAddr;
  if rNxt < rN then [
    rAddr ← rRow1 + rNxt;
    *rAddr ← rOne
  ] else [
    rTmp ← rTmp
  ];
  rA ← rA + rOne
]

/-- Phase 2 state step: if `Fwd[t, q] = 1`, expand all symbols `a < m`. -/
@[expose] def codeFwdQ : Code .standard 27 := ram[
  rTmp ← rT * rN;
  rTmp ← rBFwd + rTmp;
  rAddr ← rTmp + rQ;
  rVal ← *rAddr;
  if rVal = rOne then [
    rTmp ← rQ * rM;
    rRow2 ← rBDelta + rTmp;
    rA ← #0;
    while rA < rM do [ ⟪codeFwdA⟫ ]
  ] else [
    rTmp ← rTmp
  ];
  rQ ← rQ + rOne
]

/-- Phase 2 layer step: compute `Fwd[t + 1, ·]` from `Fwd[t, ·]`. -/
@[expose] def codeFwdT : Code .standard 27 := ram[
  rTmp ← rT + rOne;
  rTmp ← rTmp * rN;
  rRow1 ← rBFwd + rTmp;
  rQ ← #0;
  while rQ < rN do [ ⟪codeFwdQ⟫ ];
  rT ← rT + rOne
]

/-- Phase 2: Compute all forward reachability layers `Fwd[t, q]` for `0 ≤ t < n`. -/
@[expose] def codeFwd : Code .standard 27 := ram[
  rLimit ← rN - rOne;
  rT ← #0;
  while rT < rLimit do [ ⟪codeFwdT⟫ ]
]

/-- Phase 3 state step: if `Fwd[t, q] = 1` and `Acc[q] = 1`, mark `I[t] = 1` and update
`rHasWord`, `rMaxLen`. -/
@[expose] def codeMaxLenQ : Code .standard 27 := ram[
  rAddr ← rRow1 + rQ;
  rVal ← *rAddr;
  if rVal = rOne then [
    rAddr ← rBAcc + rQ;
    rNxt ← *rAddr;
    if rNxt = rOne then [
      rAddr ← rBI + rT;
      *rAddr ← rOne;
      rHasWord ← rOne;
      rMaxLen ← rT
    ] else [
      rTmp ← rTmp
    ]
  ] else [
    rTmp ← rTmp
  ];
  rQ ← rQ + rOne
]

/-- Phase 3 layer step: scan all states `q < n` at length `t`. -/
@[expose] def codeMaxLenT : Code .standard 27 := ram[
  rTmp ← rT * rN;
  rRow1 ← rBFwd + rTmp;
  rQ ← #0;
  while rQ < rN do [ ⟪codeMaxLenQ⟫ ];
  rT ← rT + rOne
]

/-- Phase 3: Compute accepted length flags `I[t]`, `rHasWord`, and `N = rMaxLen`. -/
@[expose] def codeMaxLen : Code .standard 27 := ram[
  rT ← #0;
  while rT < rN do [ ⟪codeMaxLenT⟫ ]
]

/-! ## Phase 1: `codeSetup` -/

private theorem init_mem_of_lt (x : FiniteDFAInput) {j : ℕ} (hj : j < x.encode.length) :
    (Data.init (r := 27) x.encode).mem (j + 1) = x.encode[j] := by
  simp [Data.init, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

private theorem init_mem_of_ge_bFwd (x : FiniteDFAInput) {addr : ℕ}
    (ha : bFwd x.numStates x.numSymbols ≤ addr) :
    (Data.init (r := 27) x.encode).mem addr = 0 := by
  have hlen := x.encode_length
  have hgt : x.encode.length < addr := by
    simp only [bFwd_eq] at ha; omega
  have hnot : ¬ (addr - 1 < x.encode.length) := by omega
  simp [Data.init, show addr ≠ 0 by omega, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (Nat.le_of_not_lt hnot)]

/-- Phase 1 specification (`codeSetup`): executes in at most `24` instructions, loads all input
parameters and base addresses into `SetupRegs`, initializes `Fwd[0, s] = 1` and `ReachIn[0, s] = 1`,
and keeps all other cells past `bFwd` zeroed. -/
theorem codeSetup_spec (x : FiniteDFAInput) {w : ℕ}
    (hw : Fits w (memEnd x.numStates x.numSymbols)) :
    ∃ y, ExecWithin w codeSetup (.init x.encode) y 24 ∧
      SetupRegs x y ∧ InputMem x y.mem ∧
      y.regs rHasWord = 0 ∧ y.regs rMaxLen = 0 ∧ y.regs rAns = 1 ∧
      FwdLayerOk x y.mem 0 ∧
      ZeroOn y.mem (bFwd x.numStates x.numSymbols + x.numStates)
        (bIn x.numStates x.numSymbols) ∧
      (∀ q : Fin x.numStates,
        Flag (y.mem (bIn x.numStates x.numSymbols + q.val)) (q = x.toPartialDFA.start)) ∧
      ZeroOn y.mem (bIn x.numStates x.numSymbols + x.numStates)
        (memEnd x.numStates x.numSymbols) := by
  have hn : 1 ≤ x.numStates := x.numStates_pos
  have hs : x.start < x.numStates := x.start_lt
  have hlen := x.encode_length
  have hm1 : (Data.init (r := 27) x.encode).mem 1 = x.numStates := by
    simpa [x.encode_get_zero] using init_mem_of_lt x (j := 0) (by omega)
  have hm2 : (Data.init (r := 27) x.encode).mem 2 = x.numSymbols := by
    simpa [x.encode_get_one] using init_mem_of_lt x (j := 1) (by omega)
  have hm3 : (Data.init (r := 27) x.encode).mem 3 = x.start := by
    simpa [x.encode_get_two] using init_mem_of_lt x (j := 2) (by omega)
  have hmem_def := memEnd_eq x.numStates x.numSymbols
  have hnn : x.numStates ≤ x.numStates * x.numStates := Nat.le_mul_self x.numStates
  have hw_exp : Fits w (4 + 3 * x.numStates + 2 * (x.numStates * x.numSymbols) +
      4 * (x.numStates * x.numStates)) := hmem_def ▸ hw
  refine WP.exists_execWithin ?_
  unfold codeSetup
  wram_exec [Data.init_regs, hm1, hm2, hm3]
  refine ⟨?_, ?_, by wram_simp, by wram_simp, by wram_simp, ?_, ?_, ?_, ?_⟩
  · exact ⟨by wram_simp [Data.init_regs], by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [bAcc], by wram_simp [bDelta], by wram_simp [bFwd],
      by wram_simp [bI, bFwd], by wram_simp [bBack, bI, bFwd],
      by wram_simp [bA, bBack, bI, bFwd], by wram_simp [bIn, bA, bBack, bI, bFwd],
      by wram_simp [bOut, bIn, bA, bBack, bI, bFwd],
      by wram_simp [bFall, bOut, bIn, bA, bBack, bI, bFwd]⟩
  · refine ⟨fun q ↦ ?_, fun q a ↦ ?_⟩
    · have hneq1 : bAcc + q.val ≠ 4 + x.numStates + x.numStates * x.numSymbols + x.start := by
        simp only [bAcc_eq]; omega
      have hneq2 : bAcc + q.val ≠
          4 + x.numStates + x.numStates * x.numSymbols + x.numStates * x.numStates +
          x.numStates + x.numStates * x.numStates + x.numStates * x.numSymbols + x.start := by
        simp only [bAcc_eq]; omega
      wram_simp [Data.write_mem, Function.update_of_ne hneq2, Function.update_of_ne hneq1]
      have hidx : 3 + q.val < x.encode.length := by omega
      have h := init_mem_of_lt x hidx
      rw [x.encode_get_acc q] at h
      rw [show bAcc + q.val = 3 + q.val + 1 by simp only [bAcc_eq]; omega]
      exact h
    · have hqm : q.val * x.numSymbols + a.val < x.numStates * x.numSymbols :=
        mul_add_lt_mul_of_lt q.isLt a.isLt
      have hneq1 : bDelta x.numStates + q.val * x.numSymbols + a.val ≠
          4 + x.numStates + x.numStates * x.numSymbols + x.start := by
        simp only [bDelta_eq]; omega
      have hneq2 : bDelta x.numStates + q.val * x.numSymbols + a.val ≠
          4 + x.numStates + x.numStates * x.numSymbols + x.numStates * x.numStates +
          x.numStates + x.numStates * x.numStates + x.numStates * x.numSymbols + x.start := by
        simp only [bDelta_eq]; omega
      wram_simp [Data.write_mem, Function.update_of_ne hneq2, Function.update_of_ne hneq1]
      have hidx : 3 + x.numStates + (q.val * x.numSymbols + a.val) < x.encode.length := by omega
      have h := init_mem_of_lt x hidx
      rw [x.encode_get_delta q a] at h
      rw [show bDelta x.numStates + q.val * x.numSymbols + a.val =
          3 + x.numStates + (q.val * x.numSymbols + a.val) + 1 by simp only [bDelta_eq]; omega]
      exact h
  · intro q
    wram_simp [Data.write_mem]
    simp only [Nat.zero_mul, Nat.add_zero, fwdLayer_zero, Set.mem_singleton_iff,
      FiniteDFAInput.toPartialDFA_start]
    have hneq2 : bFwd x.numStates x.numSymbols + q.val ≠
        4 + x.numStates + x.numStates * x.numSymbols + x.numStates * x.numStates +
        x.numStates + x.numStates * x.numStates + x.numStates * x.numSymbols + x.start := by
      simp only [bFwd_eq]; omega
    rw [Function.update_of_ne hneq2]
    by_cases hqs : q.val = x.start
    · have haddr : bFwd x.numStates x.numSymbols + q.val =
          4 + x.numStates + x.numStates * x.numSymbols + x.start := by simp only [bFwd_eq]; omega
      rw [haddr, Function.update_self]
      exact flag_one_of (Fin.ext hqs)
    · have haddr : bFwd x.numStates x.numSymbols + q.val ≠
          4 + x.numStates + x.numStates * x.numSymbols + x.start := by simp only [bFwd_eq]; omega
      rw [Function.update_of_ne haddr, init_mem_of_ge_bFwd x (by omega)]
      exact flag_zero_of_not fun heq ↦ hqs (congrArg Fin.val heq)
  · intro addr hlo hhi
    wram_simp [Data.write_mem]
    have hneq1 : addr ≠ 4 + x.numStates + x.numStates * x.numSymbols + x.start := by
      simp only [bFwd_eq] at hlo; omega
    have hneq2 : addr ≠
        4 + x.numStates + x.numStates * x.numSymbols + x.numStates * x.numStates +
        x.numStates + x.numStates * x.numStates + x.numStates * x.numSymbols + x.start := by
      simp only [bIn_eq, bA_eq, bBack_eq, bI_eq, bFwd_eq] at hhi; omega
    rw [Function.update_of_ne hneq2, Function.update_of_ne hneq1]
    exact init_mem_of_ge_bFwd x (by omega)
  · intro q
    wram_simp [Data.write_mem]
    rw [FiniteDFAInput.toPartialDFA_start]
    by_cases hqs : q.val = x.start
    · have haddr : bIn x.numStates x.numSymbols + q.val =
          4 + x.numStates + x.numStates * x.numSymbols + x.numStates * x.numStates +
          x.numStates + x.numStates * x.numStates + x.numStates * x.numSymbols + x.start := by
        simp only [bIn_eq, bA_eq, bBack_eq, bI_eq, bFwd_eq]; omega
      rw [haddr, Function.update_self]
      exact flag_one_of (Fin.ext hqs)
    · have hneq2 : bIn x.numStates x.numSymbols + q.val ≠
          4 + x.numStates + x.numStates * x.numSymbols + x.numStates * x.numStates +
          x.numStates + x.numStates * x.numStates + x.numStates * x.numSymbols + x.start := by
        simp only [bIn_eq, bA_eq, bBack_eq, bI_eq, bFwd_eq]; omega
      have hneq1 : bIn x.numStates x.numSymbols + q.val ≠
          4 + x.numStates + x.numStates * x.numSymbols + x.start := by
        simp only [bIn_eq, bA_eq, bBack_eq, bI_eq, bFwd_eq]; omega
      rw [Function.update_of_ne hneq2, Function.update_of_ne hneq1,
        init_mem_of_ge_bFwd x (by simp only [bIn_eq, bA_eq, bBack_eq, bI_eq, bFwd_eq]; omega)]
      exact flag_zero_of_not fun heq ↦ hqs (congrArg Fin.val heq)
  · intro addr hlo hhi
    wram_simp [Data.write_mem]
    have hneq2 : addr ≠
        4 + x.numStates + x.numStates * x.numSymbols + x.numStates * x.numStates +
        x.numStates + x.numStates * x.numStates + x.numStates * x.numSymbols + x.start := by
      simp only [bIn_eq, bA_eq, bBack_eq, bI_eq, bFwd_eq] at hlo; omega
    have hneq1 : addr ≠ 4 + x.numStates + x.numStates * x.numSymbols + x.start := by
      simp only [bIn_eq, bA_eq, bBack_eq, bI_eq, bFwd_eq] at hlo; omega
    rw [Function.update_of_ne hneq2, Function.update_of_ne hneq1]
    exact init_mem_of_ge_bFwd x
      (by simp only [bIn_eq, bA_eq, bBack_eq, bI_eq, bFwd_eq] at hlo ⊢; omega)

/-! ## Phase 2: `codeFwd` -/

private theorem codeFwdA_loop_spec (x : FiniteDFAInput) {w t q : ℕ}
    (hw : Fits w (memEnd x.numStates x.numSymbols))
    (ht : t + 1 < x.numStates) (hq : q < x.numStates)
    (P0 : Fin x.numStates → Prop) {y₀ : Data 27}
    (hreg₀ : SetupRegs x y₀) (hin₀ : InputMem x y₀.mem)
    (hT₀ : y₀.regs rT = t) (hQ₀ : y₀.regs rQ = q) (hA₀ : y₀.regs rA = 0)
    (hR1₀ : y₀.regs rRow1 = bFwd x.numStates x.numSymbols + (t + 1) * x.numStates)
    (hR2₀ : y₀.regs rRow2 = bDelta x.numStates + q * x.numSymbols)
    (hLim₀ : y₀.regs rLimit = x.numStates - 1)
    (hHW₀ : y₀.regs rHasWord = 0) (hML₀ : y₀.regs rMaxLen = 0) (hAns₀ : y₀.regs rAns = 1)
    (hP0 : ∀ q' : Fin x.numStates,
      Flag (y₀.mem (bFwd x.numStates x.numSymbols + (t + 1) * x.numStates + q'.val)) (P0 q')) :
    ∃ y, ExecWithin w (.loop (.lt rA rM) codeFwdA) y₀ y (x.numSymbols * 10 + 2) ∧
      SetupRegs x y ∧
      MemOnlyWrites y₀.mem y.mem
        (bFwd x.numStates x.numSymbols + (t + 1) * x.numStates)
        (bFwd x.numStates x.numSymbols + (t + 2) * x.numStates) ∧
      y.regs rT = t ∧ y.regs rQ = q ∧
      y.regs rRow1 = bFwd x.numStates x.numSymbols + (t + 1) * x.numStates ∧
      y.regs rLimit = x.numStates - 1 ∧
      y.regs rHasWord = 0 ∧ y.regs rMaxLen = 0 ∧ y.regs rAns = 1 ∧
      (∀ q' : Fin x.numStates,
        Flag (y.mem (bFwd x.numStates x.numSymbols + (t + 1) * x.numStates + q'.val))
          (P0 q' ∨ ∃ a : Fin x.numSymbols, x.step ⟨q, hq⟩ a = some q')) := by
  have hmem_def := memEnd_eq x.numStates x.numSymbols
  have hw_exp : Fits w (4 + 3 * x.numStates + 2 * (x.numStates * x.numSymbols) +
      4 * (x.numStates * x.numStates)) := hmem_def ▸ hw
  have hmn : x.numSymbols ≤ x.numStates * x.numSymbols := numSymbols_le_mul x
  have hstep_row : (t + 1) * x.numStates + x.numStates = (t + 2) * x.numStates := by linarith
  have hhi_le : (t + 2) * x.numStates ≤ x.numStates * x.numStates :=
    Nat.mul_le_mul_right x.numStates (by omega)
  let Inv (a : ℕ) (y : Data 27) : Prop :=
    SetupRegs x y ∧
    MemOnlyWrites y₀.mem y.mem
      (bFwd x.numStates x.numSymbols + (t + 1) * x.numStates)
      (bFwd x.numStates x.numSymbols + (t + 2) * x.numStates) ∧
    y.regs rT = t ∧ y.regs rQ = q ∧
    y.regs rRow1 = bFwd x.numStates x.numSymbols + (t + 1) * x.numStates ∧
    y.regs rRow2 = bDelta x.numStates + q * x.numSymbols ∧
    y.regs rLimit = x.numStates - 1 ∧
    y.regs rHasWord = 0 ∧ y.regs rMaxLen = 0 ∧ y.regs rAns = 1 ∧
    (∀ q' : Fin x.numStates,
      Flag (y.mem (bFwd x.numStates x.numSymbols + (t + 1) * x.numStates + q'.val))
        (P0 q' ∨ ∃ (a' : Fin x.numSymbols), a'.val < a ∧ x.step ⟨q, hq⟩ a' = some q'))
  have hloop := ExecWithin.loop_count (w := w) (N := x.numSymbols) (T := 8)
    (index := rA) (limit := rM) (body := codeFwdA) Inv
    (fun y hy ↦ hy.1.m)
    (fun y hy ha ↦ by
      obtain ⟨hreg, hwr, hT, hQ, hR1, hR2, hLim, hHW, hML, hAns, hFl⟩ := hy
      have hin : InputMem x y.mem := hin₀.of_memOnlyWrites hwr (by omega)
      have hqm : q * x.numSymbols + y.regs rA < x.numStates * x.numSymbols :=
        mul_add_lt_mul_of_lt hq ha
      have hdel : y.mem (bDelta x.numStates + q * x.numSymbols + y.regs rA) =
          x.encodedStep ⟨q, hq⟩ ⟨y.regs rA, ha⟩ := hin.delta ⟨q, hq⟩ ⟨y.regs rA, ha⟩
      have hfit1 : Fits w (bDelta x.numStates + q * x.numSymbols + y.regs rA) :=
        hw_exp.of_le (by simp only [bDelta_eq]; omega)
      have hfitA : Fits w (y.regs rA + 1) := hw_exp.of_le (by omega)
      cases hs : x.step ⟨q, hq⟩ ⟨y.regs rA, ha⟩ with
      | some q' =>
        have hdel' : y.mem (bDelta x.numStates + q * x.numSymbols + y.regs rA) = q'.val := by
          simpa [FiniteDFAInput.encodedStep_some hs] using hdel
        have hq'lt : q'.val < x.numStates := q'.isLt
        have hfit2 : Fits w (bFwd x.numStates x.numSymbols + (t + 1) * x.numStates + q'.val) :=
          hw_exp.of_le (by simp only [bFwd_eq]; omega)
        refine WP.exists_execWithin ?_
        unfold codeFwdA
        wram_exec [hreg.one, hreg.n, hR1, hR2, hdel']
        refine ⟨⟨?_, ?_, by wram_simp [hT], by wram_simp [hQ], by wram_simp [hR1],
          by wram_simp [hR2], by wram_simp [hLim], by wram_simp [hHW], by wram_simp [hML],
          by wram_simp [hAns], ?_⟩, by wram_simp⟩
        · exact (((((hreg.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
            (by decide) _).write _ _).set_of_ge (by decide) _)
        · wram_simp [Data.write_mem]
          exact hwr.trans (MemOnlyWrites.update (by omega))
        · intro r
          wram_simp [Data.write_mem]
          by_cases hr : r = q'
          · subst hr
            rw [Function.update_self]
            exact flag_one_of (Or.inr ⟨⟨y.regs rA, ha⟩, Nat.lt_succ_self _, hs⟩)
          · have hne : bFwd x.numStates x.numSymbols + (t + 1) * x.numStates + r.val ≠
                bFwd x.numStates x.numSymbols + (t + 1) * x.numStates + q'.val :=
              fun h ↦ hr (Fin.ext (by omega))
            rw [Function.update_of_ne hne]
            refine flag_congr (hFl r) ⟨?_, ?_⟩
            · rintro (hp | ⟨a', ha', hs'⟩)
              · exact Or.inl hp
              · exact Or.inr ⟨a', by omega, hs'⟩
            · rintro (hp | ⟨a', ha', hs'⟩)
              · exact Or.inl hp
              · by_cases hae : a'.val = y.regs rA
                · have : a' = ⟨y.regs rA, ha⟩ := Fin.ext hae
                  rw [this, hs, Option.some.injEq] at hs'
                  exact absurd hs'.symm hr
                · exact Or.inr ⟨a', by omega, hs'⟩
      | none =>
        have hdel' : y.mem (bDelta x.numStates + q * x.numSymbols + y.regs rA) = x.numStates := by
          simpa [FiniteDFAInput.encodedStep_none hs] using hdel
        refine WP.exists_execWithin ?_
        unfold codeFwdA
        wram_exec [hreg.one, hreg.n, hR1, hR2, hdel']
        refine ⟨⟨?_, hwr, by wram_simp [hT], by wram_simp [hQ], by wram_simp [hR1],
          by wram_simp [hR2], by wram_simp [hLim], by wram_simp [hHW], by wram_simp [hML],
          by wram_simp [hAns], ?_⟩, by wram_simp⟩
        · exact ((((hreg.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
            (by decide) _).set_of_ge (by decide) _)
        · intro r
          refine flag_congr (hFl r) ⟨?_, ?_⟩
          · rintro (hp | ⟨a', ha', hs'⟩)
            · exact Or.inl hp
            · exact Or.inr ⟨a', by omega, hs'⟩
          · rintro (hp | ⟨a', ha', hs'⟩)
            · exact Or.inl hp
            · by_cases hae : a'.val = y.regs rA
              · have : a' = ⟨y.regs rA, ha⟩ := Fin.ext hae
                rw [this, hs] at hs'
                cases hs'
              · exact Or.inr ⟨a', by omega, hs'⟩)
    (x := y₀) (by omega)
    ⟨hreg₀, MemOnlyWrites.refl _ _ _, hT₀, hQ₀, hR1₀, hR2₀, hLim₀, hHW₀, hML₀, hAns₀,
      fun r ↦ flag_congr (hP0 r) ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, ha', _⟩ ↦ by omega⟩⟩
  obtain ⟨y, hexec, ⟨hreg, hwr, hT, hQ, hR1, _, hLim, hHW, hML, hAns, hFl⟩, _⟩ := hloop
  refine ⟨y, hexec.mono (by simp only [hA₀, Nat.sub_zero]; omega), hreg, hwr, hT, hQ, hR1, hLim,
    hHW, hML, hAns, fun r ↦ flag_congr (hFl r) ?_⟩
  constructor
  · rintro (hp | ⟨a', -, hs'⟩)
    · exact Or.inl hp
    · exact Or.inr ⟨a', hs'⟩
  · rintro (hp | ⟨a', hs'⟩)
    · exact Or.inl hp
    · exact Or.inr ⟨a', a'.isLt, hs'⟩

private theorem codeFwdQ_loop_spec (x : FiniteDFAInput) {w t : ℕ}
    (hw : Fits w (memEnd x.numStates x.numSymbols)) (ht : t + 1 < x.numStates)
    {y₀ : Data 27} (hreg₀ : SetupRegs x y₀) (hin₀ : InputMem x y₀.mem)
    (hfwd₀ : FwdLayerOk x y₀.mem t)
    (hzero₀ : ZeroOn y₀.mem (bFwd x.numStates x.numSymbols + (t + 1) * x.numStates)
      (bFwd x.numStates x.numSymbols + (t + 2) * x.numStates))
    (hT₀ : y₀.regs rT = t) (hQ₀ : y₀.regs rQ = 0)
    (hR1₀ : y₀.regs rRow1 = bFwd x.numStates x.numSymbols + (t + 1) * x.numStates)
    (hLim₀ : y₀.regs rLimit = x.numStates - 1)
    (hHW₀ : y₀.regs rHasWord = 0) (hML₀ : y₀.regs rMaxLen = 0) (hAns₀ : y₀.regs rAns = 1) :
    ∃ y, ExecWithin w (.loop (.lt rQ rN) codeFwdQ) y₀ y
        (x.numStates * (x.numSymbols * 10 + 16) + 2) ∧
      SetupRegs x y ∧
      MemOnlyWrites y₀.mem y.mem
        (bFwd x.numStates x.numSymbols + (t + 1) * x.numStates)
        (bFwd x.numStates x.numSymbols + (t + 2) * x.numStates) ∧
      y.regs rT = t ∧ y.regs rLimit = x.numStates - 1 ∧
      y.regs rHasWord = 0 ∧ y.regs rMaxLen = 0 ∧ y.regs rAns = 1 ∧
      FwdLayerOk x y.mem (t + 1) := by
  have hmem_def := memEnd_eq x.numStates x.numSymbols
  have hw_exp : Fits w (4 + 3 * x.numStates + 2 * (x.numStates * x.numSymbols) +
      4 * (x.numStates * x.numStates)) := hmem_def ▸ hw
  have hstep_row : (t + 1) * x.numStates + x.numStates = (t + 2) * x.numStates := by linarith
  let Inv (q : ℕ) (y : Data 27) : Prop :=
    SetupRegs x y ∧
    MemOnlyWrites y₀.mem y.mem
      (bFwd x.numStates x.numSymbols + (t + 1) * x.numStates)
      (bFwd x.numStates x.numSymbols + (t + 2) * x.numStates) ∧
    y.regs rT = t ∧
    y.regs rRow1 = bFwd x.numStates x.numSymbols + (t + 1) * x.numStates ∧
    y.regs rLimit = x.numStates - 1 ∧
    y.regs rHasWord = 0 ∧ y.regs rMaxLen = 0 ∧ y.regs rAns = 1 ∧
    (∀ r : Fin x.numStates,
      Flag (y.mem (bFwd x.numStates x.numSymbols + (t + 1) * x.numStates + r.val))
        (∃ p : Fin x.numStates, p.val < q ∧ p ∈ fwdLayer x.toPartialDFA t ∧
          ∃ a : Fin x.numSymbols, x.step p a = some r))
  have hloop := ExecWithin.loop_count (w := w) (N := x.numStates) (T := x.numSymbols * 10 + 14)
    (index := rQ) (limit := rN) (body := codeFwdQ) Inv
    (fun y hy ↦ hy.1.n)
    (fun y hy hq ↦ by
      obtain ⟨hreg, hwr, hT, hR1, hLim, hHW, hML, hAns, hFl⟩ := hy
      have hin : InputMem x y.mem := hin₀.of_memOnlyWrites hwr (by omega)
      have htn_lt : t * x.numStates + y.regs rQ < (t + 1) * x.numStates := by
        rw [Nat.add_one_mul]; omega
      have htn_le : t * x.numStates ≤ x.numStates * x.numStates :=
        Nat.mul_le_mul_right x.numStates (by omega)
      have htnq_lt : t * x.numStates + y.regs rQ < x.numStates * x.numStates :=
        mul_add_lt_mul_of_lt (by omega) hq
      have hqm_le : y.regs rQ * x.numSymbols ≤ x.numStates * x.numSymbols :=
        Nat.mul_le_mul_right x.numSymbols (by omega)
      have hmem_tq : y.mem (bFwd x.numStates x.numSymbols + t * x.numStates + y.regs rQ) =
          y₀.mem (bFwd x.numStates x.numSymbols + t * x.numStates + y.regs rQ) :=
        hwr _ (by omega)
      have hfwd_q : Flag (y.mem (bFwd x.numStates x.numSymbols + t * x.numStates + y.regs rQ))
          (⟨y.regs rQ, hq⟩ ∈ fwdLayer x.toPartialDFA t) := by
        rw [hmem_tq]; exact hfwd₀ ⟨y.regs rQ, hq⟩
      have hfit1 : Fits w (t * x.numStates) := hw_exp.of_le (by omega)
      have hfit2 : Fits w (bFwd x.numStates x.numSymbols + t * x.numStates) :=
        hw_exp.of_le (by simp only [bFwd_eq]; omega)
      have hfit3 : Fits w (bFwd x.numStates x.numSymbols + t * x.numStates + y.regs rQ) :=
        hw_exp.of_le (by simp only [bFwd_eq]; omega)
      have hfit4 : Fits w (y.regs rQ * x.numSymbols) := hw_exp.of_le (by omega)
      have hfit5 : Fits w (bDelta x.numStates + y.regs rQ * x.numSymbols) :=
        hw_exp.of_le (by simp only [bDelta_eq]; omega)
      have hfit6 : Fits w (y.regs rQ + 1) := hw_exp.of_le (by omega)
      by_cases hqin : ⟨y.regs rQ, hq⟩ ∈ fwdLayer x.toPartialDFA t
      · have hval1 : y.mem (bFwd x.numStates x.numSymbols + t * x.numStates + y.regs rQ) = 1 :=
          flag_eq_one hfwd_q hqin
        refine WP.exists_execWithin ?_
        unfold codeFwdQ
        wram_exec [hreg.one, hreg.n, hreg.m, hreg.fwd, hreg.delta, hT, hval1]
        have hspec := codeFwdA_loop_spec x hw ht hq
          (fun r ↦ ∃ p : Fin x.numStates, p.val < y.regs rQ ∧ p ∈ fwdLayer x.toPartialDFA t ∧
            ∃ a : Fin x.numSymbols, x.step p a = some r)
          (y₀ := ((((((y.set rTmp (t * x.numStates)).set rTmp
            (bFwd x.numStates x.numSymbols + t * x.numStates)).set rAddr
            (bFwd x.numStates x.numSymbols + t * x.numStates + y.regs rQ)).set rVal 1).set rTmp
            (y.regs rQ * x.numSymbols)).set rRow2
            (bDelta x.numStates + y.regs rQ * x.numSymbols)).set rA 0)
          (((((((hreg.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
            (by decide) _).set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
            (by decide) _).set_of_ge (by decide) _)
          hin (by wram_simp [hT]) (by wram_simp) (by wram_simp)
          (by wram_simp [hR1]) (by wram_simp) (by wram_simp [hLim])
          (by wram_simp [hHW]) (by wram_simp [hML]) (by wram_simp [hAns]) hFl
        obtain ⟨y₁, hy₁, hreg₁, hwr₁, hT₁, hQ₁, hR1₁, hLim₁, hHW₁, hML₁, hAns₁, hFl₁⟩ := hspec
        refine WP.of_execWithin hy₁ ?_
        wram_exec [hreg₁.one, hQ₁]
        refine ⟨⟨hreg₁.set_of_ge (by decide) _, hwr.trans hwr₁, by wram_simp [hT₁],
          by wram_simp [hR1₁], by wram_simp [hLim₁], by wram_simp [hHW₁], by wram_simp [hML₁],
          by wram_simp [hAns₁], fun r ↦ flag_congr (hFl₁ r) ?_⟩, by wram_simp⟩
        constructor
        · rintro (⟨p, hp, hpf, a, hs⟩ | ⟨a, hs⟩)
          · exact ⟨p, by omega, hpf, a, hs⟩
          · exact ⟨⟨y.regs rQ, hq⟩, Nat.lt_succ_self _, hqin, a, hs⟩
        · rintro ⟨p, hp, hpf, a, hs⟩
          by_cases hpq : p.val = y.regs rQ
          · have : p = ⟨y.regs rQ, hq⟩ := Fin.ext hpq
            exact Or.inr ⟨a, this ▸ hs⟩
          · exact Or.inl ⟨p, by omega, hpf, a, hs⟩
      · have hval0 : y.mem (bFwd x.numStates x.numSymbols + t * x.numStates + y.regs rQ) = 0 :=
          flag_eq_zero hfwd_q hqin
        refine WP.exists_execWithin ?_
        unfold codeFwdQ
        wram_exec [hreg.one, hreg.n, hreg.m, hreg.fwd, hreg.delta, hT, hval0]
        refine ⟨⟨((((((hreg.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
          (by decide) _).set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge (by decide) _),
          hwr, by wram_simp [hT], by wram_simp [hR1], by wram_simp [hLim], by wram_simp [hHW],
          by wram_simp [hML], by wram_simp [hAns], fun r ↦ flag_congr (hFl r) ?_⟩, by wram_simp⟩
        constructor
        · rintro ⟨p, hp, hpf, a, hs⟩; exact ⟨p, by omega, hpf, a, hs⟩
        · rintro ⟨p, hp, hpf, a, hs⟩
          by_cases hpq : p.val = y.regs rQ
          · have : p = ⟨y.regs rQ, hq⟩ := Fin.ext hpq
            exact absurd (this ▸ hpf) hqin
          · exact ⟨p, by omega, hpf, a, hs⟩)
    (x := y₀) (by omega)
    ⟨hreg₀, MemOnlyWrites.refl _ _ _, hT₀, hR1₀, hLim₀, hHW₀, hML₀, hAns₀,
      fun r ↦ by
        rw [hzero₀ _ (by omega) (by have := r.isLt; omega)]
        exact flag_zero_of_not fun ⟨p, hp, _⟩ ↦ by omega⟩
  obtain ⟨y, hexec, ⟨hreg, hwr, hT, _, hLim, hHW, hML, hAns, hFl⟩, _⟩ := hloop
  refine ⟨y, hexec.mono (by rw [hQ₀, Nat.sub_zero]), hreg, hwr, hT,
    hLim, hHW, hML, hAns, fun r ↦ flag_congr (hFl r) ?_⟩
  rw [fwdLayer_succ]
  constructor
  · rintro ⟨p, -, hpf, a, hs⟩; exact ⟨p, hpf, a, by rw [FiniteDFAInput.toPartialDFA_step]; exact hs⟩
  · rintro ⟨p, hpf, a, hs⟩
    exact ⟨p, p.isLt, hpf, a, by rw [← FiniteDFAInput.toPartialDFA_step]; exact hs⟩

/-- Phase 2 specification (`codeFwd`): computes all forward reachability layers `Fwd[t, q]` for
`0 ≤ t < n` within `n * (n * (m * 10 + 16) + 10) + 6` instructions, modifying only `[bFwd, bI)`. -/
theorem codeFwd_spec (x : FiniteDFAInput) {w : ℕ}
    (hw : Fits w (memEnd x.numStates x.numSymbols))
    {y₀ : Data 27} (hreg₀ : SetupRegs x y₀) (hin₀ : InputMem x y₀.mem)
    (hfwd₀ : FwdLayerOk x y₀.mem 0)
    (hzero₀ : ZeroOn y₀.mem (bFwd x.numStates x.numSymbols + x.numStates)
      (bI x.numStates x.numSymbols))
    (hHW₀ : y₀.regs rHasWord = 0) (hML₀ : y₀.regs rMaxLen = 0) (hAns₀ : y₀.regs rAns = 1) :
    ∃ y, ExecWithin w codeFwd y₀ y
        (x.numStates * (x.numStates * (x.numSymbols * 10 + 16) + 10) + 6) ∧
      SetupRegs x y ∧
      MemOnlyWrites y₀.mem y.mem (bFwd x.numStates x.numSymbols) (bI x.numStates x.numSymbols) ∧
      y.regs rHasWord = 0 ∧ y.regs rMaxLen = 0 ∧ y.regs rAns = 1 ∧
      (∀ t < x.numStates, FwdLayerOk x y.mem t) := by
  have hn : 1 ≤ x.numStates := x.numStates_pos
  have hmem_def := memEnd_eq x.numStates x.numSymbols
  have hw_exp : Fits w (4 + 3 * x.numStates + 2 * (x.numStates * x.numSymbols) +
      4 * (x.numStates * x.numStates)) := hmem_def ▸ hw
  have hfit_n1 : Fits w (x.numStates - 1) := hw_exp.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold codeFwd
  wram_exec [hreg₀.one, hreg₀.n]
  let Inv (t : ℕ) (y : Data 27) : Prop :=
    SetupRegs x y ∧
    MemOnlyWrites y₀.mem y.mem (bFwd x.numStates x.numSymbols) (bI x.numStates x.numSymbols) ∧
    y.regs rLimit = x.numStates - 1 ∧
    y.regs rHasWord = 0 ∧ y.regs rMaxLen = 0 ∧ y.regs rAns = 1 ∧
    (∀ t' ≤ t, FwdLayerOk x y.mem t') ∧
    ZeroOn y.mem (bFwd x.numStates x.numSymbols + (t + 1) * x.numStates)
      (bI x.numStates x.numSymbols)
  have hloop := ExecWithin.loop_count (w := w) (N := x.numStates - 1)
    (T := x.numStates * (x.numSymbols * 10 + 16) + 8)
    (index := rT) (limit := rLimit) (body := codeFwdT) Inv
    (fun y hy ↦ hy.2.2.1)
    (fun y hy ht ↦ by
      obtain ⟨hreg, hwr, hLim, hHW, hML, hAns, hFwds, hZero⟩ := hy
      have ht_lt : y.regs rT + 1 < x.numStates := by omega
      have hin : InputMem x y.mem := hin₀.of_memOnlyWrites hwr le_rfl
      have hmul_le : (y.regs rT + 1) * x.numStates ≤ x.numStates * x.numStates :=
        Nat.mul_le_mul_right x.numStates (by omega)
      have hmul2_le : (y.regs rT + 2) * x.numStates ≤ x.numStates * x.numStates :=
        Nat.mul_le_mul_right x.numStates (by omega)
      have hfit1 : Fits w (y.regs rT + 1) := hw_exp.of_le (by omega)
      have hfit2 : Fits w ((y.regs rT + 1) * x.numStates) := hw_exp.of_le (by omega)
      have hfit3 : Fits w (bFwd x.numStates x.numSymbols + (y.regs rT + 1) * x.numStates) :=
        hw_exp.of_le (by simp only [bFwd_eq]; omega)
      refine WP.exists_execWithin ?_
      unfold codeFwdT
      wram_exec [hreg.one, hreg.n, hreg.fwd]
      have hspec := codeFwdQ_loop_spec x hw ht_lt
        (y₀ := ((((y.set rTmp (y.regs rT + 1)).set rTmp ((y.regs rT + 1) * x.numStates)).set
          rRow1 (bFwd x.numStates x.numSymbols + (y.regs rT + 1) * x.numStates)).set rQ 0))
        ((((hreg.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
          (by decide) _).set_of_ge (by decide) _)
        hin (hFwds (y.regs rT) le_rfl)
        (fun a h1 h2 ↦ hZero a h1 (by simp only [bI_eq]; omega))
        (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp [hLim])
        (by wram_simp [hHW]) (by wram_simp [hML]) (by wram_simp [hAns])
      obtain ⟨y₂, hy₂, hreg₂, hwr₂, hT₂, hLim₂, hHW₂, hML₂, hAns₂, hFwd₂⟩ := hspec
      refine WP.of_execWithin hy₂ ?_
      wram_exec [hreg₂.one, hT₂]
      have hwr_wide : MemOnlyWrites y.mem y₂.mem
          (bFwd x.numStates x.numSymbols) (bI x.numStates x.numSymbols) :=
        hwr₂.mono (by omega) (by simp only [bI_eq]; omega)
      refine ⟨⟨hreg₂.set_of_ge (by decide) _, hwr.trans hwr_wide,
        by wram_simp [hLim₂], by wram_simp [hHW₂], by wram_simp [hML₂], by wram_simp [hAns₂],
        ?_, ?_⟩, by wram_simp⟩
      · intro t' ht'
        by_cases hteq : t' = y.regs rT + 1
        · subst hteq; exact hFwd₂
        · intro r
          have hlt : t' * x.numStates + r.val < (y.regs rT + 1) * x.numStates :=
            mul_add_lt_mul_of_lt (by omega) r.isLt
          rw [Data.set_mem_apply, hwr₂ _ (by omega)]
          exact hFwds t' (by omega) r
      · intro a ha1 ha2
        have hge : bFwd x.numStates x.numSymbols + (y.regs rT + 2) * x.numStates ≤ a := by
          simpa only [show y.regs rT + 1 + 1 = y.regs rT + 2 by omega] using ha1
        rw [Data.set_mem_apply, hwr₂ a (by omega)]
        exact hZero a (by
          have : (y.regs rT + 1) * x.numStates ≤ (y.regs rT + 2) * x.numStates :=
            Nat.mul_le_mul_right x.numStates (by omega)
          omega) ha2)
    (x := (y₀.set rLimit (x.numStates - 1)).set rT 0) (by wram_simp; exact Nat.zero_le _)
    ⟨(hreg₀.set_of_ge (by decide) _).set_of_ge (by decide) _,
      MemOnlyWrites.refl _ _ _, by wram_simp, by wram_simp [hHW₀], by wram_simp [hML₀],
      by wram_simp [hAns₀],
      fun t' ht' ↦ by
        have : t' = 0 := by wram_simp at ht'; omega
        subst this; exact hfwd₀,
      by
        have htr : ((y₀.set rLimit (x.numStates - 1)).set rT 0).regs rT = 0 := by wram_simp
        rw [htr, Nat.zero_add, Nat.one_mul]
        exact hzero₀⟩
  obtain ⟨y, hy, ⟨hreg, hwr, _, hHW, hML, hAns, hFwds, _⟩, _⟩ := hloop
  refine WP.of_execWithin hy ?_
  refine ⟨?_, hreg, hwr, hHW, hML, hAns, fun t ht ↦ hFwds t (by omega)⟩
  have htr : ((y₀.set rLimit (x.numStates - 1)).set rT 0).regs rT = 0 := by wram_simp
  rw [htr, Nat.sub_zero]
  have hmul : (x.numStates - 1) * (x.numStates * (x.numSymbols * 10 + 16) + 8 + 2) ≤
      x.numStates * (x.numStates * (x.numSymbols * 10 + 16) + 10) :=
    Nat.mul_le_mul_right _ (Nat.sub_le x.numStates 1)
  omega

/-! ## Phase 3: `codeMaxLen` -/

private theorem codeMaxLenQ_loop_spec (x : FiniteDFAInput) {w t : ℕ}
    (hw : Fits w (memEnd x.numStates x.numSymbols)) (ht : t < x.numStates)
    (hasPrev : Bool) (maxPrev : ℕ)
    {y₀ : Data 27} (hreg₀ : SetupRegs x y₀) (hin₀ : InputMem x y₀.mem)
    (hfwd₀ : FwdLayerOk x y₀.mem t)
    (hIzero₀ : y₀.mem (bI x.numStates x.numSymbols + t) = 0)
    (hT₀ : y₀.regs rT = t) (hQ₀ : y₀.regs rQ = 0)
    (hR1₀ : y₀.regs rRow1 = bFwd x.numStates x.numSymbols + t * x.numStates)
    (hHW₀ : y₀.regs rHasWord = if hasPrev then 1 else 0)
    (hML₀ : y₀.regs rMaxLen = maxPrev)
    (hAns₀ : y₀.regs rAns = 1) :
    ∃ y, ExecWithin w (.loop (.lt rQ rN) codeMaxLenQ) y₀ y (x.numStates * 16 + 2) ∧
      SetupRegs x y ∧
      MemOnlyWrites y₀.mem y.mem (bI x.numStates x.numSymbols + t)
        (bI x.numStates x.numSymbols + t + 1) ∧
      y.regs rT = t ∧ y.regs rAns = 1 ∧
      ILayerOk x y.mem t ∧
      Flag (y.regs rHasWord)
        (hasPrev = true ∨ (fwdLayer x.toPartialDFA t ∩ x.toPartialDFA.accept).Nonempty) ∧
      (((fwdLayer x.toPartialDFA t ∩ x.toPartialDFA.accept).Nonempty → y.regs rMaxLen = t) ∧
       (¬ (fwdLayer x.toPartialDFA t ∩ x.toPartialDFA.accept).Nonempty →
         y.regs rMaxLen = maxPrev)) := by
  have hmem_def := memEnd_eq x.numStates x.numSymbols
  have hw_exp : Fits w (4 + 3 * x.numStates + 2 * (x.numStates * x.numSymbols) +
      4 * (x.numStates * x.numStates)) := hmem_def ▸ hw
  let hasHit (q : ℕ) : Prop :=
    ∃ p : Fin x.numStates, p.val < q ∧ p ∈ fwdLayer x.toPartialDFA t ∧ p ∈ x.toPartialDFA.accept
  let Inv (q : ℕ) (y : Data 27) : Prop :=
    SetupRegs x y ∧
    MemOnlyWrites y₀.mem y.mem
      (bI x.numStates x.numSymbols + t) (bI x.numStates x.numSymbols + t + 1) ∧
    y.regs rT = t ∧ y.regs rRow1 = bFwd x.numStates x.numSymbols + t * x.numStates ∧
    y.regs rAns = 1 ∧
    Flag (y.mem (bI x.numStates x.numSymbols + t)) (hasHit q) ∧
    Flag (y.regs rHasWord) (hasPrev = true ∨ hasHit q) ∧
    ((hasHit q → y.regs rMaxLen = t) ∧ (¬ hasHit q → y.regs rMaxLen = maxPrev))
  have hloop := ExecWithin.loop_count (w := w) (N := x.numStates) (T := 14)
    (index := rQ) (limit := rN) (body := codeMaxLenQ) Inv
    (fun y hy ↦ hy.1.n)
    (fun y hy hq ↦ by
      obtain ⟨hreg, hwr, hT, hR1, hAns, hIf, hHWf, hML1, hML2⟩ := hy
      have htnq_lt : t * x.numStates + y.regs rQ < x.numStates * x.numStates :=
        mul_add_lt_mul_of_lt ht hq
      have hin : InputMem x y.mem := hin₀.of_memOnlyWrites hwr (by simp only [bI_eq]; omega)
      have hfwd_q : Flag (y.mem (bFwd x.numStates x.numSymbols + t * x.numStates + y.regs rQ))
          (⟨y.regs rQ, hq⟩ ∈ fwdLayer x.toPartialDFA t) := by
        rw [hwr _ (by simp only [bI_eq]; omega)]
        exact hfwd₀ ⟨y.regs rQ, hq⟩
      have hacc_q : y.mem (bAcc + y.regs rQ) = if x.accept ⟨y.regs rQ, hq⟩ then 1 else 0 :=
        hin.acc ⟨y.regs rQ, hq⟩
      have hfit1 : Fits w (bFwd x.numStates x.numSymbols + t * x.numStates + y.regs rQ) :=
        hw_exp.of_le (by simp only [bFwd_eq]; omega)
      have hfit2 : Fits w (bAcc + y.regs rQ) := hw_exp.of_le (by simp only [bAcc_eq]; omega)
      have hfit3 : Fits w (bI x.numStates x.numSymbols + t) :=
        hw_exp.of_le (by simp only [bI_eq, bFwd_eq]; omega)
      have hfit4 : Fits w (y.regs rQ + 1) := hw_exp.of_le (by omega)
      have hhit_no : ¬ (⟨y.regs rQ, hq⟩ ∈ fwdLayer x.toPartialDFA t ∧
          ⟨y.regs rQ, hq⟩ ∈ x.toPartialDFA.accept) →
          (hasHit (y.regs rQ) ↔ hasHit (y.regs rQ + 1)) := by
        intro hno
        constructor
        · rintro ⟨p, hp, hpf, hpa⟩; exact ⟨p, by omega, hpf, hpa⟩
        · rintro ⟨p, hp, hpf, hpa⟩
          by_cases hpq : p.val = y.regs rQ
          · have : p = ⟨y.regs rQ, hq⟩ := Fin.ext hpq
            exact absurd (this ▸ ⟨hpf, hpa⟩) hno
          · exact ⟨p, by omega, hpf, hpa⟩
      by_cases hqf : ⟨y.regs rQ, hq⟩ ∈ fwdLayer x.toPartialDFA t
      · have hval1 : y.mem (bFwd x.numStates x.numSymbols + t * x.numStates + y.regs rQ) = 1 :=
          flag_eq_one hfwd_q hqf
        cases ha : x.accept ⟨y.regs rQ, hq⟩
        · have hacc0 : y.mem (bAcc + y.regs rQ) = 0 := by simpa [ha] using hacc_q
          have hno : ¬ (⟨y.regs rQ, hq⟩ ∈ fwdLayer x.toPartialDFA t ∧
              ⟨y.regs rQ, hq⟩ ∈ x.toPartialDFA.accept) := by
            rintro ⟨-, hqa⟩; rw [FiniteDFAInput.toPartialDFA_accept, ha] at hqa; cases hqa
          have hiff := hhit_no hno
          refine WP.exists_execWithin ?_
          unfold codeMaxLenQ
          wram_exec [hreg.one, hreg.acc, hreg.iBase, hT, hR1, hval1, hacc0]
          refine ⟨⟨((((((hreg.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
            (by decide) _).set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
            (by decide) _), hwr, by wram_simp [hT], by wram_simp [hR1], by wram_simp [hAns],
            flag_congr hIf hiff,
            by wram_simp; exact flag_congr hHWf (or_congr_right hiff),
            fun h ↦ by wram_simp; exact hML1 (hiff.mpr h),
            fun h ↦ by wram_simp; exact hML2 (fun h' ↦ h (hiff.mp h'))⟩, by wram_simp⟩
        · have hacc1 : y.mem (bAcc + y.regs rQ) = 1 := by simpa [ha] using hacc_q
          have hhit1 : hasHit (y.regs rQ + 1) :=
            ⟨⟨y.regs rQ, hq⟩, Nat.lt_succ_self _, hqf,
              by rw [FiniteDFAInput.toPartialDFA_accept]; exact ha⟩
          refine WP.exists_execWithin ?_
          unfold codeMaxLenQ
          wram_exec [hreg.one, hreg.acc, hreg.iBase, hT, hR1, hval1, hacc1]
          refine ⟨⟨((((((((hreg.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
            (by decide) _).set_of_ge (by decide) _).set_of_ge (by decide) _).write _ _).set_of_ge
            (by decide) _).set_of_ge (by decide) _).set_of_ge (by decide) _, ?_,
            by wram_simp [hT], by wram_simp [hR1], by wram_simp [hAns], ?_, ?_,
            fun _ ↦ by wram_simp, fun hno ↦ absurd hhit1 hno⟩, by wram_simp⟩
          · wram_simp [Data.write_mem]
            exact hwr.trans (MemOnlyWrites.update (by omega))
          · wram_simp [Data.write_mem, Function.update_self]
            exact flag_one_of hhit1
          · wram_simp
            exact flag_one_of (Or.inr hhit1)
      · have hval0 : y.mem (bFwd x.numStates x.numSymbols + t * x.numStates + y.regs rQ) = 0 :=
          flag_eq_zero hfwd_q hqf
        have hno : ¬ (⟨y.regs rQ, hq⟩ ∈ fwdLayer x.toPartialDFA t ∧
            ⟨y.regs rQ, hq⟩ ∈ x.toPartialDFA.accept) := fun h ↦ hqf h.1
        have hiff := hhit_no hno
        refine WP.exists_execWithin ?_
        unfold codeMaxLenQ
        wram_exec [hreg.one, hreg.acc, hreg.iBase, hT, hR1, hval0]
        refine ⟨⟨((((hreg.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
          (by decide) _).set_of_ge (by decide) _), hwr, by wram_simp [hT], by wram_simp [hR1],
          by wram_simp [hAns], flag_congr hIf hiff,
          by wram_simp; exact flag_congr hHWf (or_congr_right hiff),
          fun h ↦ by wram_simp; exact hML1 (hiff.mpr h),
          fun h ↦ by wram_simp; exact hML2 (fun h' ↦ h (hiff.mp h'))⟩, by wram_simp⟩)
    (x := y₀) (by omega)
    ⟨hreg₀, MemOnlyWrites.refl _ _ _, hT₀, hR1₀, hAns₀,
      by rw [hIzero₀]; exact flag_zero_of_not fun ⟨_, hp, _⟩ ↦ by omega,
      by
        rw [hHW₀]
        exact flag_congr (flag_of_bool hasPrev)
          ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, hp, _⟩ ↦ by omega⟩,
      fun ⟨_, hp, _⟩ ↦ by omega, fun _ ↦ hML₀⟩
  obtain ⟨y, hexec, ⟨hreg, hwr, hT, _, hAns, hIf, hHWf, hML1, hML2⟩, _⟩ := hloop
  have hhit_iff : hasHit x.numStates ↔
      (fwdLayer x.toPartialDFA t ∩ x.toPartialDFA.accept).Nonempty := by
    constructor
    · rintro ⟨p, -, hpf, hpa⟩; exact ⟨p, hpf, hpa⟩
    · rintro ⟨p, hpf, hpa⟩; exact ⟨p, p.isLt, hpf, hpa⟩
  refine ⟨y, hexec.mono (by simp only [hQ₀, Nat.sub_zero]; omega), hreg, hwr, hT, hAns,
    flag_congr hIf hhit_iff, flag_congr hHWf (or_congr_right hhit_iff),
    fun h ↦ hML1 (hhit_iff.mpr h), fun h ↦ hML2 (fun h' ↦ h (hhit_iff.mp h'))⟩

/-- Phase 3 specification (`codeMaxLen`): computes `I[t]` (`0 ≤ t < n`), `rHasWord` (`1` iff
`L(M).Nonempty`), and `rMaxLen = maxWordLen L(M)` (when nonempty) within
`n * (n * 16 + 10) + 4` instructions, modifying only `[bI, bBack)`. -/
theorem codeMaxLen_spec (x : FiniteDFAInput) {w : ℕ}
    (hw : Fits w (memEnd x.numStates x.numSymbols))
    {y₀ : Data 27} (hreg₀ : SetupRegs x y₀) (hin₀ : InputMem x y₀.mem)
    (hfwd₀ : ∀ t < x.numStates, FwdLayerOk x y₀.mem t)
    (hzero₀ : ZeroOn y₀.mem (bI x.numStates x.numSymbols) (bBack x.numStates x.numSymbols))
    (hHW₀ : y₀.regs rHasWord = 0) (hAns₀ : y₀.regs rAns = 1) :
    ∃ y, ExecWithin w codeMaxLen y₀ y (x.numStates * (x.numStates * 16 + 10) + 4) ∧
      SetupRegs x y ∧
      MemOnlyWrites y₀.mem y.mem (bI x.numStates x.numSymbols) (bBack x.numStates x.numSymbols) ∧
      y.regs rAns = 1 ∧
      (∀ t < x.numStates, ILayerOk x y.mem t) ∧
      Flag (y.regs rHasWord) x.toPartialDFA.accepts.Nonempty ∧
      (x.toPartialDFA.accepts.Nonempty →
        y.regs rMaxLen = maxWordLen x.toPartialDFA.accepts ∧ y.regs rMaxLen < x.numStates) := by
  have hmem_def := memEnd_eq x.numStates x.numSymbols
  have hw_exp : Fits w (4 + 3 * x.numStates + 2 * (x.numStates * x.numSymbols) +
      4 * (x.numStates * x.numStates)) := hmem_def ▸ hw
  refine WP.exists_execWithin ?_
  unfold codeMaxLen
  wram_exec
  let anyHit (k : ℕ) : Prop :=
    ∃ t < k, (fwdLayer x.toPartialDFA t ∩ x.toPartialDFA.accept).Nonempty
  let Inv (t : ℕ) (y : Data 27) : Prop :=
    SetupRegs x y ∧
    MemOnlyWrites y₀.mem y.mem (bI x.numStates x.numSymbols) (bBack x.numStates x.numSymbols) ∧
    y.regs rAns = 1 ∧
    (∀ t' < t, ILayerOk x y.mem t') ∧
    ZeroOn y.mem (bI x.numStates x.numSymbols + t) (bBack x.numStates x.numSymbols) ∧
    Flag (y.regs rHasWord) (anyHit t) ∧
    (anyHit t →
      y.regs rMaxLen < t ∧
      (fwdLayer x.toPartialDFA (y.regs rMaxLen) ∩ x.toPartialDFA.accept).Nonempty ∧
      ∀ t' < t, (fwdLayer x.toPartialDFA t' ∩ x.toPartialDFA.accept).Nonempty →
        t' ≤ y.regs rMaxLen)
  have hloop := ExecWithin.loop_count (w := w) (N := x.numStates) (T := x.numStates * 16 + 8)
    (index := rT) (limit := rN) (body := codeMaxLenT) Inv
    (fun y hy ↦ hy.1.n)
    (fun y hy ht ↦ by
      obtain ⟨hreg, hwr, hAns, hIs, hZero, hHWf, hMax⟩ := hy
      have hin : InputMem x y.mem := hin₀.of_memOnlyWrites hwr (by simp only [bI_eq]; omega)
      have hfwd_t : FwdLayerOk x y.mem (y.regs rT) :=
        (hfwd₀ (y.regs rT) ht).of_memOnlyWrites ht hwr (Or.inl le_rfl)
      have hIt0 : y.mem (bI x.numStates x.numSymbols + y.regs rT) = 0 :=
        hZero _ (by omega) (by simp only [bBack_eq]; omega)
      let hasPrev : Bool := decide (y.regs rHasWord = 1)
      have hHW_eq : y.regs rHasWord = if hasPrev then 1 else 0 := by
        have h1 := hHWf.1
        by_cases hv : y.regs rHasWord = 1
        · simp [hasPrev, hv]
        · simp [hasPrev, hv]; omega
      have hhasPrev_iff : hasPrev = true ↔ anyHit (y.regs rT) := by
        simp only [hasPrev, decide_eq_true_eq]; exact hHWf.2
      have hmul_le : y.regs rT * x.numStates ≤ x.numStates * x.numStates :=
        Nat.mul_le_mul_right x.numStates (by omega)
      have hfit1 : Fits w (y.regs rT * x.numStates) := hw_exp.of_le (by omega)
      have hfit2 : Fits w (bFwd x.numStates x.numSymbols + y.regs rT * x.numStates) :=
        hw_exp.of_le (by simp only [bFwd_eq]; omega)
      have hfit3 : Fits w (y.regs rT + 1) := hw_exp.of_le (by omega)
      refine WP.exists_execWithin ?_
      unfold codeMaxLenT
      wram_exec [hreg.n, hreg.fwd]
      have hspec := codeMaxLenQ_loop_spec x hw ht hasPrev (y.regs rMaxLen)
        (y₀ := (((y.set rTmp (y.regs rT * x.numStates)).set rRow1
          (bFwd x.numStates x.numSymbols + y.regs rT * x.numStates)).set rQ 0))
        (((hreg.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge (by decide) _)
        hin hfwd_t hIt0 (by wram_simp) (by wram_simp) (by wram_simp)
        (by wram_simp [hHW_eq]) (by wram_simp) (by wram_simp [hAns])
      obtain ⟨y₂, hy₂, hreg₂, hwr₂, hT₂, hAns₂, hIt, hHW₂, hML_hit, hML_no⟩ := hspec
      refine WP.of_execWithin hy₂ ?_
      wram_exec [hreg₂.one, hT₂]
      have hwr_wide : MemOnlyWrites y.mem y₂.mem
          (bI x.numStates x.numSymbols) (bBack x.numStates x.numSymbols) :=
        hwr₂.mono (by omega) (by simp only [bBack_eq]; omega)
      have hany_iff : (hasPrev = true ∨
          (fwdLayer x.toPartialDFA (y.regs rT) ∩ x.toPartialDFA.accept).Nonempty) ↔
          anyHit (y.regs rT + 1) := by
        rw [hhasPrev_iff]
        constructor
        · rintro (⟨t', ht', hne⟩ | hne)
          · exact ⟨t', by omega, hne⟩
          · exact ⟨y.regs rT, Nat.lt_succ_self _, hne⟩
        · rintro ⟨t', ht', hne⟩
          by_cases hteq : t' = y.regs rT
          · exact Or.inr (hteq ▸ hne)
          · exact Or.inl ⟨t', by omega, hne⟩
      refine ⟨⟨hreg₂.set_of_ge (by decide) _, hwr.trans hwr_wide, by wram_simp [hAns₂],
        ?_, ?_, by wram_simp; exact flag_congr hHW₂ hany_iff, ?_⟩, by wram_simp⟩
      · intro t' ht'
        by_cases hteq : t' = y.regs rT
        · subst hteq; exact hIt
        · unfold ILayerOk
          rw [Data.set_mem_apply, hwr₂ _ (by omega)]
          exact hIs t' (by omega)
      · intro a ha1 ha2
        rw [Data.set_mem_apply, hwr₂ a (by omega)]
        exact hZero a (by omega) ha2
      · intro hany1
        wram_simp
        by_cases hne_t : (fwdLayer x.toPartialDFA (y.regs rT) ∩ x.toPartialDFA.accept).Nonempty
        · rw [hML_hit hne_t]
          exact ⟨Nat.lt_succ_self _, hne_t, fun t' ht' _ ↦ by omega⟩
        · rw [hML_no hne_t]
          have hany_prev : anyHit (y.regs rT) := by
            rcases hany_iff.mpr hany1 with hp | ht'
            · exact hhasPrev_iff.mp hp
            · exact absurd ht' hne_t
          obtain ⟨hml_lt, hml_ne, hml_max⟩ := hMax hany_prev
          refine ⟨by omega, hml_ne, fun t' ht' hne' ↦ ?_⟩
          by_cases hteq : t' = y.regs rT
          · exact absurd (hteq ▸ hne') hne_t
          · exact hml_max t' (by omega) hne')
    (x := y₀.set rT 0) (by wram_simp; exact Nat.zero_le _)
    ⟨hreg₀.set_of_ge (by decide) _, MemOnlyWrites.refl _ _ _, by wram_simp [hAns₀],
      fun _ ht' ↦ by wram_simp at ht',
      by
        have htr : (y₀.set rT 0).regs rT = 0 := by wram_simp
        rw [htr, Nat.add_zero]
        exact hzero₀,
      by wram_simp [hHW₀]; exact flag_zero_of_not fun ⟨_, ht', _⟩ ↦ by omega,
      fun ⟨_, ht', _⟩ ↦ by wram_simp at ht'⟩
  obtain ⟨y, hy, ⟨hreg, hwr, hAns, hIs, _, hHWf, hMax⟩, _⟩ := hloop
  have hany_n_iff : anyHit x.numStates ↔ x.toPartialDFA.accepts.Nonempty := by
    constructor
    · rintro ⟨t, -, q, hqf, hqa⟩
      obtain ⟨w, -, hwe⟩ := (mem_fwdLayer_iff x.toPartialDFA t q).mp hqf
      exact ⟨w, (x.toPartialDFA.mem_accepts w).mpr ⟨q, hqa, hwe⟩⟩
    · rintro ⟨w, hwM⟩
      have hwlt : w.length < x.numStates := by
        simpa [Fintype.card_fin] using
          x.toPartialDFA.length_lt_card_of_mem_accepts_finite x.toPartialDFA_finite hwM
      obtain ⟨q, hqa, hwe⟩ := (x.toPartialDFA.mem_accepts w).mp hwM
      exact ⟨w.length, hwlt, q, (mem_fwdLayer_iff x.toPartialDFA w.length q).mpr ⟨w, rfl, hwe⟩, hqa⟩
  refine WP.of_execWithin hy ?_
  refine ⟨?_, hreg, hwr, hAns, hIs, flag_congr hHWf hany_n_iff, fun hne ↦ ?_⟩
  · have htr : (y₀.set rT 0).regs rT = 0 := by wram_simp
    rw [htr, Nat.sub_zero]
    linarith
  · obtain ⟨hml_lt, ⟨q, hqf, hqa⟩, hml_max⟩ := hMax (hany_n_iff.mpr hne)
    refine ⟨le_antisymm ?_ ?_, hml_lt⟩
    · obtain ⟨w, hwlen, hwe⟩ := (mem_fwdLayer_iff x.toPartialDFA (y.regs rMaxLen) q).mp hqf
      rw [← hwlen]
      exact le_maxWordLen_of_mem x.toPartialDFA_finite
        ((x.toPartialDFA.mem_accepts w).mpr ⟨q, hqa, hwe⟩)
    · obtain ⟨w, hwM, hwlen⟩ := exists_mem_length_eq_maxWordLen x.toPartialDFA_finite hne
      have hwlt : w.length < x.numStates := by
        simpa [Fintype.card_fin] using
          x.toPartialDFA.length_lt_card_of_mem_accepts_finite x.toPartialDFA_finite hwM
      obtain ⟨r, hra, hre⟩ := (x.toPartialDFA.mem_accepts w).mp hwM
      rw [← hwlen]
      exact hml_max w.length hwlt
        ⟨r, (mem_fwdLayer_iff x.toPartialDFA w.length r).mpr ⟨w, rfl, hre⟩, hra⟩

end Papers.arxiv_2608_24246
