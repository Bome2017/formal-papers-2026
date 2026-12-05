module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kui-Wang Choi, "Verification of Stochastic
   Dominance Envy-Freeness in Time Proportional to Input Size", arXiv:2606.16816,
   https://arxiv.org/abs/2606.16816. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.Allocation
public import CslibFrontier.Computability.WordRAM.MapOp
public import Papers.arxiv_2606_16816.Algorithm
public import Papers.arxiv_2606_16816.Encoding
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.Linarith

/-!
# Word RAM $\mathcal{O}(nm)$ Verification of SD-EF and SD-EF1 (Theorem 1)

This module formalizes the complexity analysis and full statement of Theorem 1 (`main.tex:288-327`)
and Algorithm 1 (`alg:sdef1_verify`, `main.tex:362-412`) of `arXiv:2606.16816` on the formal
Word RAM model of `CslibFrontier.Computability.WordRAM`.

A single parameterized structured program `verifyCode (sdef : Bool)` (and its multiplication-free
counterpart `verifyCodeAdditive` over `Basis.additive`) implements Algorithm 1 line-for-line:
allocating zeroed `gets`, `dirty`, and `count` arrays, filling `gets` in `O(n + m)` time, and
performing a single pass over each agent's preference list using lazy initialization and the
running maximum pointer `ptr`.

## Main definitions

* `verifyCode`, `verifyCodeAdditive`: structured Word RAM implementations of Algorithm 1 over
  `Basis.standard` and `Basis.additive` (`sdef = true` for SD-EF, `sdef = false` for SD-EF1).

## Main results

* `verifyCodeAdditive_mapOp`: `verifyCodeAdditive` maps identically to `verifyCode` under
  `Basis.additiveHomStandard`.
* `verifyCode_answers`: exact `Code.Answers` instruction bound `31 * n * m + 42 * n + 12 * m + 36`
  deciding `verifyAllocation sdef I = true`.
-/

public section

namespace Papers.arxiv_2606_16816

open Cslib.WordRAM

/-! ### Word RAM program implementing Algorithm 1 (24 registers, multiplication-free) -/

namespace Reg

/-- Constant `0`. -/
abbrev zero : Fin 24 := 0
/-- Constant `1`. -/
abbrev one : Fin 24 := 1
/-- Number of agents `n`. -/
abbrev nReg : Fin 24 := 2
/-- Number of goods `m`. -/
abbrev mReg : Fin 24 := 3
/-- Bump-allocator frontier. -/
abbrev front : Fin 24 := 4
/-- Base address of `gets[0..m-1]`. -/
abbrev getsBase : Fin 24 := 5
/-- Base address of `dirty[0..n-1]`. -/
abbrev dirtyBase : Fin 24 := 6
/-- Base address of `count[0..n-1]`. -/
abbrev countBase : Fin 24 := 7
/-- Scratch cursor for `alloc`. -/
abbrev allocCur : Fin 24 := 8
/-- Streaming cursor into the flat input array. -/
abbrev inpCur : Fin 24 := 9
/-- Outer loop agent index `i ∈ [0..n]`. -/
abbrev iReg : Fin 24 := 10
/-- One-based lazy-initialization timestamp `tag = i + 1`. -/
abbrev tagReg : Fin 24 := 11
/-- Inner loop counter (`r` in `fillGets`, `k` in `innerLoop`). -/
abbrev kReg : Fin 24 := 12
/-- Inner loop limit (`|A_i|` in `fillGets`). -/
abbrev limReg : Fin 24 := 13
/-- Running maximum counter `ptr` among visited agents `j ≠ i`. -/
abbrev ptrReg : Fin 24 := 14
/-- Violation flag `violates` (`0` or `1`). -/
abbrev violReg : Fin 24 := 15
/-- Current good `g`. -/
abbrev goodReg : Fin 24 := 16
/-- Current strict-break bit (`0` or `1`). -/
abbrev brkReg : Fin 24 := 17
/-- Current good's owner `gets[g]`. -/
abbrev ownerReg : Fin 24 := 18
/-- Scratch address register for `readAt` / `writeAt`. -/
abbrev tmpAddr : Fin 24 := 19
/-- Scratch value register (`dirty[owner]`, `count[i]`). -/
abbrev tmpVal : Fin 24 := 20
/-- Updated `count[owner]` value. -/
abbrev cntVal : Fin 24 := 21
/-- Constant `initVal` (`1` for SD-EF, `0` for SD-EF1). -/
abbrev initReg : Fin 24 := 22
/-- Final answer register (`1` if valid, `0` otherwise). -/
abbrev ansReg : Fin 24 := 23

end Reg

open Reg

/-- First stage of setup: load constants, `n`, `m`, and initial allocator frontier `L + 1`. -/
def setupHead (sdef : Bool) : Code .standard 24 := ram[
  one ← #1;
  initReg ← #(if sdef then 1 else 0);
  ansReg ← #1;
  nReg ← *one;
  tmpAddr ← one + one;
  mReg ← *tmpAddr;
  front ← *zero;
  front ← front + one ]

/-- Final stage of setup: point `inpCur` at address `3` and set `iReg ← 0`. -/
def setupTail : Code .standard 24 := ram[
  inpCur ← tmpAddr + one;
  iReg ← #0 ]

/-- Setup phase: read `n` and `m`, allocate zeroed `gets`, `dirty`, and `count` arrays, and point
`inpCur` at address `3` (the start of the bundle lists). -/
def setup (sdef : Bool) : Code .standard 24 := ram[
  ⟪setupHead sdef⟫;
  ⟪alloc front mReg getsBase allocCur zero one⟫;
  ⟪alloc front nReg dirtyBase allocCur zero one⟫;
  ⟪alloc front nReg countBase allocCur zero one⟫;
  ⟪setupTail⟫ ]

/-- Preamble of `fillGetsBody`: read `|A_i|`, advance `inpCur`, and zero `kReg`. -/
def fillGetsPre : Code .standard 24 := ram[
  limReg ← *inpCur;
  inpCur ← inpCur + one;
  kReg ← #0 ]

/-- Inner body of `fillGets`: read good `g` from `inpCur` and set `gets[g] ← i`. -/
def fillBundleBody : Code .standard 24 := ram[
  goodReg ← *inpCur;
  ⟪writeAt tmpAddr getsBase goodReg iReg⟫;
  inpCur ← inpCur + one;
  kReg ← kReg + one ]

/-- Outer body of `fillGets`: read `|A_i|` and store `gets[g] ← i` for all `g ∈ A_i`. -/
def fillGetsBody : Code .standard 24 := ram[
  ⟪fillGetsPre⟫;
  while kReg < limReg do [ ⟪fillBundleBody⟫ ];
  iReg ← iReg + one ]

/-- Build the `gets` ownership array from the `n` bundle lists (Algorithm 1 lines 369-373). -/
def fillGets : Code .standard 24 := ram[
  while iReg < nReg do [ ⟪fillGetsBody⟫ ] ]

/-- Stage 1 of `innerBody`: read `(g_{i,k}, strictBreak_{i,k})`, advance `inpCur`, and check the
prefix-dominance condition at strict breaks (Algorithm 1 lines 383-387). -/
def innerCheckBreak : Code .standard 24 := ram[
  goodReg ← *inpCur;
  inpCur ← inpCur + one;
  brkReg ← *inpCur;
  inpCur ← inpCur + one;
  if brkReg = one then [
    ⟪readAt tmpAddr tmpVal countBase iReg⟫;
    if tmpVal < ptrReg then [ violReg ← #1 ] else [ violReg ← violReg ]
  ] else [ violReg ← violReg ] ]

/-- Stage 2 of `innerBody`: read `owner = gets[g]` and lazily initialize or increment
`count[owner]` (Algorithm 1 lines 388-398). -/
def innerUpdateCount : Code .standard 24 := ram[
  ⟪readAt tmpAddr ownerReg getsBase goodReg⟫;
  ⟪readAt tmpAddr tmpVal dirtyBase ownerReg⟫;
  if tmpVal = tagReg then [
    ⟪readAt tmpAddr cntVal countBase ownerReg⟫;
    cntVal ← cntVal + one;
    ⟪writeAt tmpAddr countBase ownerReg cntVal⟫
  ] else [
    ⟪writeAt tmpAddr dirtyBase ownerReg tagReg⟫;
    ⟪writeAt tmpAddr countBase ownerReg initReg⟫;
    cntVal ← initReg
  ] ]

/-- Stage 3 of `innerBody`: update `ptr` if `owner ≠ i`, and advance `k` (Algorithm 1 lines
399-401). -/
def innerUpdatePtr : Code .standard 24 := ram[
  if ownerReg = iReg then [
    ptrReg ← ptrReg
  ] else [
    if ptrReg < cntVal then [ ptrReg ← cntVal ] else [ ptrReg ← ptrReg ]
  ];
  kReg ← kReg + one ]

/-- Inner loop body processing one good `(g_{i,k}, strictBreak_{i,k})` of agent `i`'s preference
list (Algorithm 1 lines 383-401). -/
def innerBody : Code .standard 24 := ram[
  ⟪innerCheckBreak⟫;
  ⟪innerUpdateCount⟫;
  ⟪innerUpdatePtr⟫ ]

/-- Preamble of `outerBody`: initialize `violates`, `tag`, `dirty[i]`, `count[i]`, `ptr`, `k`. -/
def outerPre : Code .standard 24 := ram[
  violReg ← #0;
  tagReg ← iReg + one;
  ⟪writeAt tmpAddr dirtyBase iReg tagReg⟫;
  ⟪writeAt tmpAddr countBase iReg zero⟫;
  ptrReg ← #0;
  kReg ← #0 ]

/-- Postamble of `outerBody`: final tier check and early-exit / advance `i`. -/
def outerPost : Code .standard 24 := ram[
  ⟪readAt tmpAddr tmpVal countBase iReg⟫;
  if tmpVal < ptrReg then [ violReg ← #1 ] else [ violReg ← violReg ];
  if violReg = one then [
    ansReg ← #0;
    iReg ← nReg
  ] else [
    iReg ← iReg + one
  ] ]

/-- Outer loop body verifying one agent `i` (Algorithm 1 lines 376-409). -/
def outerBody : Code .standard 24 := ram[
  ⟪outerPre⟫;
  while kReg < mReg do [ ⟪innerBody⟫ ];
  ⟪outerPost⟫ ]

/-- Full structured Word RAM program implementing Algorithm 1 over `Basis.standard`
(`sdef = true` for SD-EF, `sdef = false` for SD-EF1). Answer is left in `Reg.ansReg`. -/
def verifyCode (sdef : Bool) : Code .standard 24 := ram[
  ⟪setup sdef⟫;
  ⟪fillGets⟫;
  iReg ← #0;
  while iReg < nReg do [ ⟪outerBody⟫ ] ]

/-- Additive-basis (`Basis.additive`) version of `setupHead`. -/
def setupHeadAdditive (sdef : Bool) : Code .additive 24 :=
  .seq (.op (.const one 1)) <|
  .seq (.op (.const initReg (if sdef then 1 else 0))) <|
  .seq (.op (.const ansReg 1)) <|
  .seq (.op (.load nReg one)) <|
  .seq (.op (.addAdditive tmpAddr one one)) <|
  .seq (.op (.load mReg tmpAddr)) <|
  .seq (.op (.load front zero)) <|
  .op (.addAdditive front front one)

/-- Additive-basis version of `setupTail`. -/
def setupTailAdditive : Code .additive 24 :=
  .seq (.op (.addAdditive inpCur tmpAddr one)) <|
  .op (.const iReg 0)

/-- Additive-basis version of `setup`. -/
def setupAdditive (sdef : Bool) : Code .additive 24 :=
  .seq (setupHeadAdditive sdef) <|
  .seq (allocAdditive front mReg getsBase allocCur zero one) <|
  .seq (allocAdditive front nReg dirtyBase allocCur zero one) <|
  .seq (allocAdditive front nReg countBase allocCur zero one) <|
  setupTailAdditive

/-- Additive-basis version of `fillGetsPre`. -/
def fillGetsPreAdditive : Code .additive 24 :=
  .seq (.op (.load limReg inpCur)) <|
  .seq (.op (.addAdditive inpCur inpCur one)) <|
  .op (.const kReg 0)

/-- Additive-basis version of `fillBundleBody`. -/
def fillBundleBodyAdditive : Code .additive 24 :=
  .seq (.op (.load goodReg inpCur)) <|
  .seq (writeAtAdditive tmpAddr getsBase goodReg iReg) <|
  .seq (.op (.addAdditive inpCur inpCur one)) <|
  .op (.addAdditive kReg kReg one)

/-- Additive-basis version of `fillGetsBody`. -/
def fillGetsBodyAdditive : Code .additive 24 :=
  .seq fillGetsPreAdditive <|
  .seq (.loop (.lt kReg limReg) fillBundleBodyAdditive) <|
  .op (.addAdditive iReg iReg one)

/-- Additive-basis version of `fillGets`. -/
def fillGetsAdditive : Code .additive 24 :=
  .loop (.lt iReg nReg) fillGetsBodyAdditive

/-- Additive-basis version of `innerCheckBreak`. -/
def innerCheckBreakAdditive : Code .additive 24 :=
  .seq (.op (.load goodReg inpCur)) <|
  .seq (.op (.addAdditive inpCur inpCur one)) <|
  .seq (.op (.load brkReg inpCur)) <|
  .seq (.op (.addAdditive inpCur inpCur one)) <|
  .branch (.eq brkReg one)
    (.seq (readAtAdditive tmpAddr tmpVal countBase iReg)
      (.branch (.lt tmpVal ptrReg) (.op (.const violReg 1)) (.op (.copy violReg violReg))))
    (.op (.copy violReg violReg))

/-- Additive-basis version of `innerUpdateCount`. -/
def innerUpdateCountAdditive : Code .additive 24 :=
  .seq (readAtAdditive tmpAddr ownerReg getsBase goodReg) <|
  .seq (readAtAdditive tmpAddr tmpVal dirtyBase ownerReg) <|
  .branch (.eq tmpVal tagReg)
    (.seq (readAtAdditive tmpAddr cntVal countBase ownerReg)
      (.seq (.op (.addAdditive cntVal cntVal one))
        (writeAtAdditive tmpAddr countBase ownerReg cntVal)))
    (.seq (writeAtAdditive tmpAddr dirtyBase ownerReg tagReg)
      (.seq (writeAtAdditive tmpAddr countBase ownerReg initReg)
        (.op (.copy cntVal initReg))))

/-- Additive-basis version of `innerUpdatePtr`. -/
def innerUpdatePtrAdditive : Code .additive 24 :=
  .seq (.branch (.eq ownerReg iReg)
    (.op (.copy ptrReg ptrReg))
    (.branch (.lt ptrReg cntVal) (.op (.copy ptrReg cntVal)) (.op (.copy ptrReg ptrReg)))) <|
  .op (.addAdditive kReg kReg one)

/-- Additive-basis version of `innerBody`. -/
def innerBodyAdditive : Code .additive 24 :=
  .seq innerCheckBreakAdditive <|
  .seq innerUpdateCountAdditive <|
  innerUpdatePtrAdditive

/-- Additive-basis version of `outerPre`. -/
def outerPreAdditive : Code .additive 24 :=
  .seq (.op (.const violReg 0)) <|
  .seq (.op (.addAdditive tagReg iReg one)) <|
  .seq (writeAtAdditive tmpAddr dirtyBase iReg tagReg) <|
  .seq (writeAtAdditive tmpAddr countBase iReg zero) <|
  .seq (.op (.const ptrReg 0)) <|
  .op (.const kReg 0)

/-- Additive-basis version of `outerPost`. -/
def outerPostAdditive : Code .additive 24 :=
  .seq (readAtAdditive tmpAddr tmpVal countBase iReg) <|
  .seq (.branch (.lt tmpVal ptrReg) (.op (.const violReg 1)) (.op (.copy violReg violReg))) <|
  .branch (.eq violReg one)
    (.seq (.op (.const ansReg 0)) (.op (.copy iReg nReg)))
    (.op (.addAdditive iReg iReg one))

/-- Additive-basis version of `outerBody`. -/
def outerBodyAdditive : Code .additive 24 :=
  .seq outerPreAdditive <|
  .seq (.loop (.lt kReg mReg) innerBodyAdditive) <|
  outerPostAdditive

/-- Full structured Word RAM program implementing Algorithm 1 over `Basis.additive`. -/
def verifyCodeAdditive (sdef : Bool) : Code .additive 24 :=
  .seq (setupAdditive sdef) <|
  .seq fillGetsAdditive <|
  .seq (.op (.const iReg 0)) <|
  .loop (.lt iReg nReg) outerBodyAdditive

theorem verifyCodeAdditive_mapOp (sdef : Bool) :
    (verifyCodeAdditive sdef).mapOp Basis.additiveHomStandard = verifyCode sdef := by
  cases sdef <;> rfl

/-! ### Memory layout predicates and symbolic execution proofs -/

private def inpLen (I : VerificationInstance) : ℕ := (encodeInstance I).length
private def getsAddr (I : VerificationInstance) : ℕ := inpLen I + 1
private def dirtyAddr (I : VerificationInstance) : ℕ := inpLen I + 1 + I.m
private def countAddr (I : VerificationInstance) : ℕ := inpLen I + 1 + I.m + I.n

/-- Common register & input-preservation invariant shared across all phases after `setup`. -/
private structure BaseState (sdef : Bool) (I : VerificationInstance) (y : Data 24) : Prop where
  zero_eq : y.regs zero = 0
  one_eq : y.regs one = 1
  init_eq : y.regs initReg = if sdef then 1 else 0
  n_eq : y.regs nReg = I.n
  m_eq : y.regs mReg = I.m
  getsBase_eq : y.regs getsBase = getsAddr I
  dirtyBase_eq : y.regs dirtyBase = dirtyAddr I
  countBase_eq : y.regs countBase = countAddr I
  input_ok : ∀ j (hj : j < (encodeInstance I).length), y.mem (j + 1) = (encodeInstance I)[j]

private theorem alloc_step {w : ℕ} {frontier count result cur zero one : Fin 24} {x : Data 24}
    (hd : [frontier, count, result, cur, zero, one].Nodup) (h1 : Fits w 1)
    (hw : Fits w (x.regs frontier + x.regs count)) :
    ∃ y, ExecWithin w (alloc frontier count result cur zero one) x y (4 * x.regs count + 7) ∧
      y.regs zero = 0 ∧ y.regs one = 1 ∧ y.regs result = x.regs frontier ∧
      y.regs frontier = x.regs frontier + x.regs count ∧
      (∀ r, r ≠ zero → r ≠ one → r ≠ result → r ≠ frontier → r ≠ cur → y.regs r = x.regs r) ∧
      y.mem = clear x.mem (x.regs frontier) (x.regs count) := by
  refine ⟨_, (alloc_exec hd h1 hw).within, ?_, ?_, ?_, ?_, ?_, rfl⟩
  all_goals
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hd
    obtain ⟨⟨_, hfr, hfu, hfz, hfo⟩, _, ⟨hru, hrz, hro⟩, ⟨huz, huo⟩, hzo, -⟩ := hd
  · simp [Ne.symm hfz, Ne.symm huz, Ne.symm hrz, hzo]
  · simp [Ne.symm hfo, Ne.symm huo, Ne.symm hro]
  · simp [Ne.symm hfr, hru]
  · simp [hfu]
  · intro r hrz' hro' hrr' hrf' hru'
    simp [hrz', hro', hrr', hrf', hru']

private theorem setup_spec (sdef : Bool) (I : VerificationInstance) {w : ℕ}
    (hw : Fits w (maxWorkWord I)) :
    ∃ y, ExecWithin w (setup sdef) (.init (encodeInstance I)) y (8 * I.n + 4 * I.m + 31) ∧
      BaseState sdef I y ∧
      y.regs ansReg = 1 ∧
      y.regs inpCur = 3 ∧
      y.regs iReg = 0 ∧
      (∀ r : Fin I.n, y.mem (dirtyAddr I + r.val) = 0) ∧
      (∀ r : Fin I.n, y.mem (countAddr I + r.val) = 0) := by
  have hL : inpLen I = 2 + I.n + I.m + 2 * (I.n * I.m) := encodeInstance_length I
  have hmax_val : maxWorkWord I = 4 * (I.n * I.m + I.n + I.m) + 10 := maxWorkWord_eq I
  have hfit (v : ℕ) (hv : v ≤ maxWorkWord I) : Fits w v := hw.of_le hv
  have h1 : Fits w 1 := hfit 1 (by rw [hmax_val]; omega)
  have hinit_fit : Fits w (if sdef then 1 else 0) := by
    cases sdef
    · exact hfit 0 (by rw [hmax_val]; omega)
    · exact hfit 1 (by rw [hmax_val]; omega)
  have h2_fit : Fits w 2 := hfit 2 (by rw [hmax_val]; omega)
  have h3_fit : Fits w 3 := hfit 3 (by rw [hmax_val]; omega)
  have h0_fit : Fits w 0 := hfit 0 (by rw [hmax_val]; omega)
  have hfront0_fit : Fits w (inpLen I + 1) := hfit _ (by rw [hL, hmax_val]; omega)
  have hfront1_fit : Fits w (inpLen I + 1 + I.m) := hfit _ (by rw [hL, hmax_val]; omega)
  have hfront2_fit : Fits w (inpLen I + 1 + I.m + I.n) := hfit _ (by rw [hL, hmax_val]; omega)
  have hfront3_fit : Fits w (inpLen I + 1 + I.m + I.n + I.n) := hfit _ (by rw [hL, hmax_val]; omega)
  have hmem0 : (Data.init (r := 24) (encodeInstance I)).mem 0 = inpLen I := by
    simp [Data.init_mem_zero, inpLen]
  have hmem1 : (Data.init (r := 24) (encodeInstance I)).mem 1 = I.n := by
    have h0 := encodeInstance_head_n I
    have hlt : 0 < (encodeInstance I).length := by rw [encodeInstance_length]; omega
    simp [Data.init, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, h0]
  have hmem2 : (Data.init (r := 24) (encodeInstance I)).mem 2 = I.m := by
    have h1' := encodeInstance_head_m I
    have hlt : 1 < (encodeInstance I).length := by rw [encodeInstance_length]; omega
    simp [Data.init, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, h1']
  -- Stage 1: setupHead (8 instructions)
  have hhead : ∃ y₀, ExecWithin w (setupHead sdef) (.init (encodeInstance I)) y₀ 8 ∧
      y₀.regs zero = 0 ∧ y₀.regs one = 1 ∧ y₀.regs initReg = (if sdef then 1 else 0) ∧
      y₀.regs ansReg = 1 ∧ y₀.regs nReg = I.n ∧ y₀.regs mReg = I.m ∧ y₀.regs tmpAddr = 2 ∧
      y₀.regs front = inpLen I + 1 ∧ y₀.mem = (Data.init (r := 24) (encodeInstance I)).mem := by
    refine WP.exists_execWithin ?_
    unfold setupHead
    wram_exec [Data.init_regs, hmem0, hmem1, hmem2, h1, hinit_fit, h2_fit, hfront0_fit]
    exact ⟨by wram_simp [Data.init_regs], by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, rfl⟩
  obtain ⟨y₀, hy₀, h0z, h0o, h0in, h0a, h0n, h0m, h0t, h0f, h0mem⟩ := hhead
  -- Stage 2: allocate gets (4 * m + 7 instructions)
  obtain ⟨y₁, ha1, -, -, h1gb, h1f, h1pres, h1mem⟩ := alloc_step (w := w) (x := y₀)
    (frontier := front) (count := mReg) (result := getsBase) (cur := allocCur)
    (zero := zero) (one := one) (by decide) h1 (by rw [h0f, h0m]; exact hfront1_fit)
  have h1in : y₁.regs initReg = (if sdef then 1 else 0) :=
    (h1pres initReg (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0in
  have h1a : y₁.regs ansReg = 1 :=
    (h1pres ansReg (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0a
  have h1n : y₁.regs nReg = I.n :=
    (h1pres nReg (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0n
  have h1m : y₁.regs mReg = I.m :=
    (h1pres mReg (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0m
  have h1t : y₁.regs tmpAddr = 2 :=
    (h1pres tmpAddr (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0t
  rw [h0f] at h1gb h1f h1mem
  rw [h0m] at h1f h1mem
  -- Stage 3: allocate dirty (4 * n + 7 instructions)
  obtain ⟨y₂, ha2, -, -, h2db, h2f, h2pres, h2mem⟩ := alloc_step (w := w) (x := y₁)
    (frontier := front) (count := nReg) (result := dirtyBase) (cur := allocCur)
    (zero := zero) (one := one) (by decide) h1 (by rw [h1f, h1n]; exact hfront2_fit)
  have h2in : y₂.regs initReg = (if sdef then 1 else 0) :=
    (h2pres initReg (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1in
  have h2a : y₂.regs ansReg = 1 :=
    (h2pres ansReg (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1a
  have h2n : y₂.regs nReg = I.n :=
    (h2pres nReg (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1n
  have h2m : y₂.regs mReg = I.m :=
    (h2pres mReg (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1m
  have h2gb : y₂.regs getsBase = inpLen I + 1 :=
    (h2pres getsBase (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1gb
  have h2t : y₂.regs tmpAddr = 2 :=
    (h2pres tmpAddr (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1t
  rw [h1f] at h2db h2f h2mem
  rw [h1n] at h2f h2mem
  -- Stage 4: allocate count (4 * n + 7 instructions)
  obtain ⟨y₃, ha3, h3z, h3o, h3cb, -, h3pres, h3mem⟩ := alloc_step (w := w) (x := y₂)
    (frontier := front) (count := nReg) (result := countBase) (cur := allocCur)
    (zero := zero) (one := one) (by decide) h1 (by rw [h2f, h2n]; exact hfront3_fit)
  have h3in : y₃.regs initReg = (if sdef then 1 else 0) :=
    (h3pres initReg (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2in
  have h3a : y₃.regs ansReg = 1 :=
    (h3pres ansReg (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2a
  have h3n : y₃.regs nReg = I.n :=
    (h3pres nReg (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2n
  have h3m : y₃.regs mReg = I.m :=
    (h3pres mReg (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2m
  have h3gb : y₃.regs getsBase = inpLen I + 1 :=
    (h3pres getsBase (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2gb
  have h3db : y₃.regs dirtyBase = inpLen I + 1 + I.m :=
    (h3pres dirtyBase (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2db
  have h3t : y₃.regs tmpAddr = 2 :=
    (h3pres tmpAddr (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2t
  rw [h2f] at h3cb h3mem
  rw [h2n] at h3mem
  -- Stage 5: setupTail (2 instructions)
  have htail : ∃ y₄, ExecWithin w setupTail y₃ y₄ 2 ∧
      BaseState sdef I y₄ ∧ y₄.regs ansReg = 1 ∧ y₄.regs inpCur = 3 ∧ y₄.regs iReg = 0 ∧
      (∀ r : Fin I.n, y₄.mem (dirtyAddr I + r.val) = 0) ∧
      (∀ r : Fin I.n, y₄.mem (countAddr I + r.val) = 0) := by
    refine WP.exists_execWithin ?_
    unfold setupTail
    wram_exec [h3o, h3t, h3_fit, h0_fit]
    refine ⟨⟨by wram_simp [h3z], by wram_simp [h3o], by wram_simp [h3in],
      by wram_simp [h3n], by wram_simp [h3m], by wram_simp [h3gb, getsAddr],
      by wram_simp [h3db, dirtyAddr], by wram_simp [h3cb, countAddr], ?_⟩,
      by wram_simp [h3a], by wram_simp, by wram_simp, ?_, ?_⟩
    · intro j hj
      have hj_len : j + 1 < inpLen I + 1 := Nat.succ_lt_succ hj
      have hnot1 : ¬ (inpLen I + 1 ≤ j + 1 ∧ j + 1 < inpLen I + 1 + I.m) :=
        fun h ↦ Nat.not_le_of_gt hj_len h.1
      have hnot2 : ¬ (inpLen I + 1 + I.m ≤ j + 1 ∧ j + 1 < inpLen I + 1 + I.m + I.n) :=
        fun h ↦ Nat.not_le_of_gt hj_len (le_trans (Nat.le_add_right _ _) h.1)
      have hnot3 : ¬ (inpLen I + 1 + I.m + I.n ≤ j + 1 ∧
          j + 1 < inpLen I + 1 + I.m + I.n + I.n) :=
        fun h ↦ Nat.not_le_of_gt hj_len
          (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) h.1))
      rw [Data.set_mem, Data.set_mem, h3mem, h2mem, h1mem, h0mem, clear, ite_eq_right hnot3,
        clear, ite_eq_right hnot2, clear, ite_eq_right hnot1, Data.init_mem_succ,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    · intro r
      have hnot3 : ¬ (inpLen I + 1 + I.m + I.n ≤ dirtyAddr I + r.val ∧
          dirtyAddr I + r.val < inpLen I + 1 + I.m + I.n + I.n) :=
        fun h ↦ Nat.not_le_of_gt (Nat.add_lt_add_left r.isLt (inpLen I + 1 + I.m)) h.1
      have hown2 : inpLen I + 1 + I.m ≤ dirtyAddr I + r.val ∧
          dirtyAddr I + r.val < inpLen I + 1 + I.m + I.n :=
        ⟨Nat.le_add_right _ _, Nat.add_lt_add_left r.isLt _⟩
      rw [Data.set_mem, Data.set_mem, h3mem, h2mem, clear, ite_eq_right hnot3,
        clear, ite_eq_left hown2]
    · intro r
      have hown3 : inpLen I + 1 + I.m + I.n ≤ countAddr I + r.val ∧
          countAddr I + r.val < inpLen I + 1 + I.m + I.n + I.n :=
        ⟨Nat.le_add_right _ _, Nat.add_lt_add_left r.isLt _⟩
      rw [Data.set_mem, Data.set_mem, h3mem, clear, ite_eq_left hown3]
  obtain ⟨y₄, hy₄, hrest⟩ := htail
  have hfull : ExecWithin w (setup sdef) (.init (encodeInstance I)) y₄
      (8 + ((4 * y₀.regs mReg + 7) + ((4 * y₁.regs nReg + 7) + ((4 * y₂.regs nReg + 7) + 2)))) :=
    hy₀.seq (ha1.seq (ha2.seq (ha3.seq hy₄)))
  refine ⟨y₄, hfull.mono ?_, hrest⟩
  rw [h0m, h1n, h2n]
  omega

/-- Invariant for the `fillGets` outer loop after filling bundles `0, ..., i - 1`. -/
private structure FillGetsInv (sdef : Bool) (I : VerificationInstance) (y : Data 24) : Prop where
  base : BaseState sdef I y
  ans_eq : y.regs ansReg = 1
  i_le : y.regs iReg ≤ I.n
  inp_eq : y.regs inpCur = 3 + bundleOffset I (y.regs iReg)
  gets_ok : ∀ j : Fin I.n, j.val < y.regs iReg → ∀ g ∈ I.alloc.bundle j,
    y.mem (getsAddr I + g.val) = j.val
  dirty_zero : ∀ r : Fin I.n, y.mem (dirtyAddr I + r.val) = 0
  count_zero : ∀ r : Fin I.n, y.mem (countAddr I + r.val) = 0

/-- Invariant for the inner loop of `fillGetsBody` processing bundle `i` at index `r`. -/
private structure FillBundleInv (sdef : Bool) (I : VerificationInstance) (i : Fin I.n)
    (r : ℕ) (y : Data 24) : Prop where
  base : BaseState sdef I y
  ans_eq : y.regs ansReg = 1
  i_eq : y.regs iReg = i.val
  lim_eq : y.regs limReg = (I.alloc.bundle i).card
  k_eq : y.regs kReg = r
  inp_eq : y.regs inpCur = 3 + bundleOffset I i.val + 1 + r
  gets_prev : ∀ j : Fin I.n, j.val < i.val → ∀ g ∈ I.alloc.bundle j,
    y.mem (getsAddr I + g.val) = j.val
  gets_cur : ∀ q (_ : q < r) (hqb : q < (I.alloc.bundle i).card),
    y.mem (getsAddr I + ((bundleElems I i)[q]'(by rw [bundleElems_length]; exact hqb)).val) = i.val
  dirty_zero : ∀ u : Fin I.n, y.mem (dirtyAddr I + u.val) = 0
  count_zero : ∀ u : Fin I.n, y.mem (countAddr I + u.val) = 0

private theorem fillGetsBody_spec (sdef : Bool) (I : VerificationInstance) {w : ℕ}
    (hw : Fits w (maxWorkWord I)) {y : Data 24} (hy : FillGetsInv sdef I y)
    (hc : (Cond.lt iReg nReg).Holds y) :
    let i : Fin I.n := ⟨y.regs iReg, by
      simp only [Cond.holds_lt, hy.base.n_eq] at hc; exact hc⟩
    ∃ z, ExecWithin w fillGetsBody y z (7 * (I.alloc.bundle i).card + 6) ∧
      FillGetsInv sdef I z ∧ z.regs iReg = i.val + 1 := by
  have hi_lt : y.regs iReg < I.n := by simp only [Cond.holds_lt, hy.base.n_eq] at hc; exact hc
  let i : Fin I.n := ⟨y.regs iReg, hi_lt⟩
  have hL : inpLen I = 2 + I.n + I.m + 2 * (I.n * I.m) := encodeInstance_length I
  have hmax_val : maxWorkWord I = 4 * (I.n * I.m + I.n + I.m) + 10 := maxWorkWord_eq I
  have hfit (v : ℕ) (hv : v ≤ maxWorkWord I) : Fits w v := hw.of_le hv
  have hbo_le : bundleOffset I (i.val + 1) ≤ I.n + I.m :=
    bundleOffset_le I (Nat.succ_le_of_lt i.isLt)
  have hbo_succ : bundleOffset I (i.val + 1) =
      bundleOffset I i.val + 1 + (I.alloc.bundle i).card := bundleOffset_succ I i.isLt
  have hlim_mem : y.mem (3 + bundleOffset I (y.regs iReg)) = (I.alloc.bundle i).card := by
    have hidx : 2 + bundleOffset I i.val < (encodeInstance I).length := by
      rw [encodeInstance_length]; omega
    have h1 := hy.base.input_ok (2 + bundleOffset I i.val) hidx
    rw [encodeInstance_get_bundleLen I i] at h1
    simpa [show 2 + bundleOffset I i.val + 1 = 3 + bundleOffset I (y.regs iReg) by
      change 2 + bundleOffset I (y.regs iReg) + 1 = _; omega] using h1
  have hfit_inp1 : Fits w (3 + bundleOffset I (y.regs iReg) + 1) :=
    hfit _ (by change 3 + bundleOffset I i.val + 1 ≤ _; rw [hmax_val]; omega)
  have hfit0 : Fits w 0 := hfit 0 (by rw [hmax_val]; omega)
  -- Step 1: preamble of fillGetsBody (3 instructions)
  have hpre : ∃ y₁, ExecWithin w fillGetsPre y y₁ 3 ∧ FillBundleInv sdef I i 0 y₁ := by
    refine WP.exists_execWithin ?_
    unfold fillGetsPre
    wram_exec [hy.base.one_eq, hy.inp_eq, hlim_mem, hfit_inp1, hfit0]
    exact ⟨⟨by wram_simp [hy.base.zero_eq], by wram_simp [hy.base.one_eq],
      by wram_simp [hy.base.init_eq], by wram_simp [hy.base.n_eq], by wram_simp [hy.base.m_eq],
      by wram_simp [hy.base.getsBase_eq], by wram_simp [hy.base.dirtyBase_eq],
      by wram_simp [hy.base.countBase_eq], fun j hj ↦ hy.base.input_ok j hj⟩,
      by wram_simp [hy.ans_eq], by wram_simp [i], by wram_simp, by wram_simp,
      by wram_simp [i], hy.gets_ok, fun q hq _ ↦ by omega, hy.dirty_zero, hy.count_zero⟩
  obtain ⟨y₁, hy₁_exec, hy₁_inv⟩ := hpre
  -- Step 2: inner counting loop over bundle elements (5 instructions per element)
  have hinner_body : ∀ s, FillBundleInv sdef I i (s.regs kReg) s →
      s.regs kReg < (I.alloc.bundle i).card →
      ∃ s', ExecWithin w fillBundleBody s s' 5 ∧
        FillBundleInv sdef I i (s.regs kReg + 1) s' ∧ s'.regs kReg = s.regs kReg + 1 := by
    intro s hs hr
    let g : Fin I.m := (bundleElems I i)[s.regs kReg]'(by rw [bundleElems_length]; exact hr)
    have hg_mem : g ∈ I.alloc.bundle i := (mem_bundleElems_iff I i g).1 (List.getElem_mem _)
    have hmem_g : s.mem (3 + bundleOffset I i.val + 1 + s.regs kReg) = g.val := by
      have hidx : 2 + bundleOffset I i.val + 1 + s.regs kReg < (encodeInstance I).length := by
        rw [encodeInstance_length]; omega
      have h1 := hs.base.input_ok (2 + bundleOffset I i.val + 1 + s.regs kReg) hidx
      rw [encodeInstance_get_bundleElem I i hr] at h1
      have haddr : 2 + bundleOffset I i.val + 1 + s.regs kReg + 1 =
          3 + bundleOffset I i.val + 1 + s.regs kReg := by omega
      rw [haddr] at h1
      exact h1
    have hfit_gets : Fits w (getsAddr I + g.val) :=
      hfit _ (by simp only [getsAddr, hL, hmax_val]; omega)
    have hfit_inp : Fits w (3 + bundleOffset I i.val + 1 + s.regs kReg + 1) :=
      hfit _ (by rw [hmax_val]; omega)
    have hfit_k : Fits w (s.regs kReg + 1) := hfit _ (by rw [hmax_val]; omega)
    refine WP.exists_execWithin ?_
    unfold fillBundleBody writeAt
    wram_exec [hs.base.one_eq, hs.base.getsBase_eq, hs.i_eq, hs.inp_eq, hmem_g,
      hfit_gets, hfit_inp, hfit_k]
    refine ⟨?_, by wram_simp⟩
    refine ⟨⟨by wram_simp [hs.base.zero_eq], by wram_simp [hs.base.one_eq],
      by wram_simp [hs.base.init_eq], by wram_simp [hs.base.n_eq], by wram_simp [hs.base.m_eq],
      by wram_simp [hs.base.getsBase_eq], by wram_simp [hs.base.dirtyBase_eq],
      by wram_simp [hs.base.countBase_eq], fun j hj ↦ by
        wram_simp [Data.write_mem]
        rw [Function.update_of_ne (by simp only [getsAddr, inpLen]; omega)]
        exact hs.base.input_ok j hj⟩,
      by wram_simp [hs.ans_eq], by wram_simp [hs.i_eq], by wram_simp [hs.lim_eq],
      by wram_simp, by wram_simp; omega, ?_, ?_, ?_, ?_⟩
    · intro j hj g' hg'
      wram_simp [Data.write_mem]
      have hne : g' ≠ g := by
        intro hEq; subst hEq
        have := I.alloc.eq_of_mem_bundle hg' hg_mem
        omega
      rw [Function.update_of_ne (by intro h; apply hne; exact Fin.ext (by omega))]
      exact hs.gets_prev j hj g' hg'
    · intro q hq hqb
      wram_simp [Data.write_mem]
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hq) with hEq | hlt
      · subst hEq
        exact Function.update_self _ _ _
      · have hnodup : (bundleElems I i).Nodup := bundleElems_nodup I i
        have hne : ((bundleElems I i)[q]'(by rw [bundleElems_length]; exact hqb)) ≠ g := by
          intro hEq
          have hqr := (List.Nodup.getElem_inj_iff hnodup).1 hEq
          omega
        rw [Function.update_of_ne (by intro h; apply hne; exact Fin.ext (by omega))]
        exact hs.gets_cur q hlt hqb
    · intro u
      wram_simp [Data.write_mem]
      rw [Function.update_of_ne (by simp only [getsAddr, dirtyAddr]; omega)]
      exact hs.dirty_zero u
    · intro u
      wram_simp [Data.write_mem]
      rw [Function.update_of_ne (by simp only [getsAddr, countAddr]; omega)]
      exact hs.count_zero u
  obtain ⟨y₂, hy₂_exec, hy₂_inv, hy₂_k⟩ := ExecWithin.loop_count
    (P := FillBundleInv sdef I i) (N := (I.alloc.bundle i).card) (T := 5)
    (fun s hs ↦ hs.lim_eq) hinner_body (by rw [hy₁_inv.k_eq]; exact Nat.zero_le _)
    (by rw [hy₁_inv.k_eq]; exact hy₁_inv)
  -- Step 3: increment iReg (1 instruction)
  have hfit_i1 : Fits w (i.val + 1) := hfit _ (by rw [hmax_val]; omega)
  have hpost : ∃ z, ExecWithin w (ram[iReg ← iReg + one]) y₂ z 1 ∧
      FillGetsInv sdef I z ∧ z.regs iReg = i.val + 1 := by
    refine WP.exists_execWithin ?_
    wram_exec [hy₂_inv.base.one_eq, hy₂_inv.i_eq, hfit_i1]
    refine ⟨?_, by wram_simp⟩
    refine ⟨⟨by wram_simp [hy₂_inv.base.zero_eq], by wram_simp [hy₂_inv.base.one_eq],
      by wram_simp [hy₂_inv.base.init_eq], by wram_simp [hy₂_inv.base.n_eq],
      by wram_simp [hy₂_inv.base.m_eq], by wram_simp [hy₂_inv.base.getsBase_eq],
      by wram_simp [hy₂_inv.base.dirtyBase_eq], by wram_simp [hy₂_inv.base.countBase_eq],
      fun j hj ↦ hy₂_inv.base.input_ok j hj⟩,
      by wram_simp [hy₂_inv.ans_eq], by wram_simp; omega,
      by wram_simp [hy₂_inv.inp_eq, hbo_succ]; omega, ?_, hy₂_inv.dirty_zero, hy₂_inv.count_zero⟩
    intro j hj g hg
    wram_simp at hj
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hj) with hEq | hlt
    · have hji : j = i := Fin.ext hEq
      rw [hji] at hg ⊢
      have hmem : g ∈ bundleElems I i := (mem_bundleElems_iff I i g).2 hg
      obtain ⟨q, hq, hqg⟩ := List.mem_iff_getElem.1 hmem
      have hqb : q < (I.alloc.bundle i).card := by rwa [← bundleElems_length I i]
      have h := hy₂_inv.gets_cur q hqb hqb
      simpa only [Data.set_mem, hqg] using h
    · exact hy₂_inv.gets_prev j hlt g hg
  obtain ⟨z, hz_exec, hz_inv, hz_i⟩ := hpost
  have hfull : ExecWithin w fillGetsBody y z
      (3 + (((I.alloc.bundle i).card - y₁.regs kReg) * (5 + 2) + 2 + 1)) :=
    hy₁_exec.seq (hy₂_exec.seq hz_exec)
  rw [hy₁_inv.k_eq] at hfull
  refine ⟨z, hfull.mono ?_, hz_inv, hz_i⟩
  change 3 + (((I.alloc.bundle i).card - 0) * (5 + 2) + 2 + 1) ≤ 7 * (I.alloc.bundle i).card + 6
  omega

private theorem fillGets_spec (sdef : Bool) (I : VerificationInstance) {w : ℕ}
    (hw : Fits w (maxWorkWord I)) {y : Data 24} (hy : FillGetsInv sdef I y)
    (hi0 : y.regs iReg = 0) :
    ∃ z, ExecWithin w fillGets y z (8 * (I.n + I.m) + 2) ∧
      BaseState sdef I z ∧
      z.regs ansReg = 1 ∧
      z.regs inpCur = 3 + I.n + I.m ∧
      (∀ g : Fin I.m, z.mem (getsAddr I + g.val) = (I.owner g).val) ∧
      (∀ r : Fin I.n, z.mem (dirtyAddr I + r.val) = 0) ∧
      (∀ r : Fin I.n, z.mem (countAddr I + r.val) = 0) := by
  let Φ : Data 24 → ℕ := fun s ↦ 8 * (3 + I.n + I.m - s.regs inpCur)
  obtain ⟨z, hz_exec, hz_inv, hz_stop⟩ := ExecWithin.loop_potential
    (cond := .lt iReg nReg) (body := fillGetsBody) (FillGetsInv sdef I) Φ (by
    intro s hs hc
    have hi_lt : s.regs iReg < I.n := by simp only [Cond.holds_lt, hs.base.n_eq] at hc; exact hc
    let i : Fin I.n := ⟨s.regs iReg, hi_lt⟩
    obtain ⟨t, ht_exec, ht_inv, ht_i⟩ := fillGetsBody_spec sdef I hw hs hc
    refine ⟨t, 7 * (I.alloc.bundle i).card + 6, ht_exec, ht_inv, ?_⟩
    have hbo_le : bundleOffset I (i.val + 1) ≤ I.n + I.m :=
      bundleOffset_le I (Nat.succ_le_of_lt i.isLt)
    have hbo_succ : bundleOffset I (i.val + 1) =
        bundleOffset I i.val + 1 + (I.alloc.bundle i).card := bundleOffset_succ I i.isLt
    have hs_inp : s.regs inpCur = 3 + bundleOffset I i.val := hs.inp_eq
    have ht_inp : t.regs inpCur = 3 + bundleOffset I (i.val + 1) := by
      rw [ht_inv.inp_eq, ht_i]
    dsimp only [Φ]
    omega) hy
  have hz_i : z.regs iReg = I.n := by
    have := hz_inv.i_le
    simp only [Cond.holds_lt, hz_inv.base.n_eq] at hz_stop
    omega
  have hΦy : Φ y = 8 * (I.n + I.m) := by
    have hy_inp : y.regs inpCur = 3 := by rw [hy.inp_eq, hi0, bundleOffset_zero, add_zero]
    dsimp only [Φ]
    omega
  refine ⟨z, hz_exec.mono (by omega), hz_inv.base, hz_inv.ans_eq, ?_, ?_, hz_inv.dirty_zero,
    hz_inv.count_zero⟩
  · rw [hz_inv.inp_eq, hz_i, bundleOffset_all]
    omega
  · intro g
    exact hz_inv.gets_ok (I.owner g) (by rw [hz_i]; exact (I.owner g).isLt) g (I.mem_bundle_owner g)

/-- Invariant for the inner loop of `outerBody` simulating `runInner sdef I i` at step `t`. -/
private structure InnerSimInv (sdef : Bool) (I : VerificationInstance) (i : Fin I.n)
    (dirty₀ count₀ : Fin I.n → ℕ) (t : ℕ) (y : Data 24) : Prop where
  base : BaseState sdef I y
  t_le : t ≤ I.m
  ans_eq : y.regs ansReg = 1
  i_eq : y.regs iReg = i.val
  tag_eq : y.regs tagReg = i.val + 1
  k_eq : y.regs kReg = t
  inp_eq : y.regs inpCur = 3 + I.n + I.m + 2 * (i.val * I.m + t)
  gets_ok : ∀ g : Fin I.m, y.mem (getsAddr I + g.val) = (I.owner g).val
  dirty_ok : ∀ r : Fin I.n,
    y.mem (dirtyAddr I + r.val) =
      (runInner sdef I i (initAgentState dirty₀ count₀ i) t t_le).dirty r
  count_ok : ∀ r : Fin I.n,
    y.mem (countAddr I + r.val) =
      (runInner sdef I i (initAgentState dirty₀ count₀ i) t t_le).count r
  ptr_eq : y.regs ptrReg =
    (runInner sdef I i (initAgentState dirty₀ count₀ i) t t_le).ptr
  viol_eq : y.regs violReg =
    if (runInner sdef I i (initAgentState dirty₀ count₀ i) t t_le).violates then 1 else 0

private theorem innerBody_spec (sdef : Bool) (I : VerificationInstance) (i : Fin I.n)
    {dirty₀ count₀ : Fin I.n → ℕ}
    (hdirty₀ : ∀ r : Fin I.n, dirty₀ r < i.val + 1)
    (hcnt₀ : ∀ r : Fin I.n, count₀ r ≤ I.m)
    {w : ℕ} (hw : Fits w (maxWorkWord I))
    {y : Data 24} (hy : InnerSimInv sdef I i dirty₀ count₀ (y.regs kReg) y)
    (ht : y.regs kReg < I.m) :
    ∃ z, ExecWithin w innerBody y z 29 ∧
      InnerSimInv sdef I i dirty₀ count₀ (y.regs kReg + 1) z ∧
      z.regs kReg = y.regs kReg + 1 := by
  let k : Fin I.m := ⟨y.regs kReg, ht⟩
  set st := runInner sdef I i (initAgentState dirty₀ count₀ i) (y.regs kReg) hy.t_le
  let g : Fin I.m := (I.prefs i).order k
  let ow : Fin I.n := I.owner g
  have hL : inpLen I = 2 + I.n + I.m + 2 * (I.n * I.m) := encodeInstance_length I
  have hmax_val : maxWorkWord I = 4 * (I.n * I.m + I.n + I.m) + 10 := maxWorkWord_eq I
  have hfit (v : ℕ) (hv : v ≤ maxWorkWord I) : Fits w v := hw.of_le hv
  have him_le : i.val * I.m + y.regs kReg + 1 ≤ I.n * I.m := by
    have h1 : (i.val + 1) * I.m ≤ I.n * I.m := Nat.mul_le_mul_right I.m (Nat.succ_le_of_lt i.isLt)
    nlinarith
  have hk_val : k.val = y.regs kReg := rfl
  have hmem_g : y.mem (3 + I.n + I.m + 2 * (i.val * I.m + y.regs kReg)) = g.val := by
    have hidx : 2 + I.n + I.m + 2 * (i.val * I.m + k.val) < (encodeInstance I).length := by
      rw [encodeInstance_length, hk_val]; omega
    have h1 := hy.base.input_ok _ hidx
    rw [encodeInstance_get_prefGood I i k] at h1
    have haddr : 2 + I.n + I.m + 2 * (i.val * I.m + k.val) + 1 =
        3 + I.n + I.m + 2 * (i.val * I.m + y.regs kReg) := by rw [hk_val]; omega
    rw [haddr] at h1
    exact h1
  have hmem_brk : y.mem (3 + I.n + I.m + 2 * (i.val * I.m + y.regs kReg) + 1) =
      if (I.prefs i).isStrictBreak k then 1 else 0 := by
    have hidx : 2 + I.n + I.m + 2 * (i.val * I.m + k.val) + 1 < (encodeInstance I).length := by
      rw [encodeInstance_length, hk_val]; omega
    have h1 := hy.base.input_ok _ hidx
    rw [encodeInstance_get_prefBrk I i k] at h1
    have haddr : 2 + I.n + I.m + 2 * (i.val * I.m + k.val) + 1 + 1 =
        3 + I.n + I.m + 2 * (i.val * I.m + y.regs kReg) + 1 := by rw [hk_val]; omega
    rw [haddr] at h1
    exact h1
  have hcnt_le : st.count ow ≤ I.m := runInner_count_le sdef I i hdirty₀ hcnt₀ _ hy.t_le ow
  have hgets_g : y.mem (getsAddr I + g.val) = ow.val := hy.gets_ok g
  have hdirty_ow : y.mem (dirtyAddr I + ow.val) = st.dirty ow := hy.dirty_ok ow
  have hcnt_i : y.mem (countAddr I + i.val) = st.count i := hy.count_ok i
  have hcnt_ow : y.mem (countAddr I + ow.val) = st.count ow := hy.count_ok ow
  have hst_next : runInner sdef I i (initAgentState dirty₀ count₀ i) (y.regs kReg + 1) (by omega) =
      innerStep sdef I i k st :=
    runInner_succ sdef I i (initAgentState dirty₀ count₀ i) (by omega)
  -- Precomputed word-fit certificates (keeps getsAddr/dirtyAddr/countAddr unexpanded!)
  have hf1 : Fits w 1 := hfit 1 (by rw [hmax_val]; omega)
  have hf_inp1 : Fits w (3 + I.n + I.m + 2 * (i.val * I.m + y.regs kReg) + 1) :=
    hfit _ (by rw [hmax_val]; omega)
  have hf_inp2 : Fits w (3 + I.n + I.m + 2 * (i.val * I.m + y.regs kReg) + 1 + 1) :=
    hfit _ (by rw [hmax_val]; omega)
  have hf_cnt_i : Fits w (countAddr I + i.val) :=
    hfit _ (by simp only [countAddr, hL, hmax_val]; omega)
  have hf_gets_g : Fits w (getsAddr I + g.val) :=
    hfit _ (by simp only [getsAddr, hL, hmax_val]; omega)
  have hf_dirty_ow : Fits w (dirtyAddr I + ow.val) :=
    hfit _ (by simp only [dirtyAddr, hL, hmax_val]; omega)
  have hf_cnt_ow : Fits w (countAddr I + ow.val) :=
    hfit _ (by simp only [countAddr, hL, hmax_val]; omega)
  have hf_cnt_succ : Fits w (st.count ow + 1) := hfit _ (by rw [hmax_val]; omega)
  have hf_k_succ : Fits w (y.regs kReg + 1) := hfit _ (by rw [hmax_val]; omega)
  let viol₁ : Bool := st.violates || ((I.prefs i).isStrictBreak k && decide (st.count i < st.ptr))
  let cNew : ℕ := if st.dirty ow ≠ i.val + 1 then (if sdef then 1 else 0) else st.count ow + 1
  have hptr_st : y.regs ptrReg = st.ptr := hy.ptr_eq
  have hviol_st : y.regs violReg = if st.violates then 1 else 0 := hy.viol_eq
  -- Stage 1: innerCheckBreak (≤ 10 instructions)
  have hs1 : ∃ y₁, ExecWithin w innerCheckBreak y y₁ 10 ∧
      BaseState sdef I y₁ ∧ y₁.regs ansReg = 1 ∧ y₁.regs iReg = i.val ∧
      y₁.regs tagReg = i.val + 1 ∧ y₁.regs kReg = y.regs kReg ∧
      y₁.regs inpCur = 3 + I.n + I.m + 2 * (i.val * I.m + (y.regs kReg + 1)) ∧
      y₁.regs goodReg = g.val ∧ y₁.regs ptrReg = st.ptr ∧
      y₁.regs violReg = (if viol₁ then 1 else 0) ∧ y₁.mem = y.mem := by
    refine WP.exists_execWithin ?_
    unfold innerCheckBreak readAt
    wram_exec [hy.base.one_eq, hy.base.countBase_eq, hy.i_eq, hy.inp_eq, hptr_st, hviol_st,
      hmem_g, hmem_brk, hcnt_i, hf1, hf_inp1, hf_inp2, hf_cnt_i]
    all_goals
      refine ⟨⟨by wram_simp [hy.base.zero_eq], by wram_simp [hy.base.one_eq],
        by wram_simp [hy.base.init_eq], by wram_simp [hy.base.n_eq], by wram_simp [hy.base.m_eq],
        by wram_simp [hy.base.getsBase_eq], by wram_simp [hy.base.dirtyBase_eq],
        by wram_simp [hy.base.countBase_eq], hy.base.input_ok⟩,
        by wram_simp [hy.ans_eq], by wram_simp [hy.i_eq], by wram_simp [hy.tag_eq],
        by wram_simp, by wram_simp; omega, by wram_simp, by wram_simp [hptr_st], ?_, rfl⟩
    · wram_simp [viol₁]
      rcases Bool.eq_false_or_eq_true ((I.prefs i).isStrictBreak k) with hbrk | hbrk <;> simp_all
    · wram_simp [viol₁]
      rcases Bool.eq_false_or_eq_true ((I.prefs i).isStrictBreak k) with hbrk | hbrk <;>
        rcases Bool.eq_false_or_eq_true st.violates with hvf | hvf <;> simp_all
    · wram_simp [viol₁]
      rcases Bool.eq_false_or_eq_true ((I.prefs i).isStrictBreak k) with hbrk | hbrk <;>
        rcases Bool.eq_false_or_eq_true st.violates with hvf | hvf <;> simp_all
  obtain ⟨y₁, hy₁_exec, h1base, h1ans, h1i, h1tag, h1k, h1inp, h1g, h1ptr, h1viol, h1mem⟩ := hs1
  -- Stage 2: innerUpdateCount (≤ 12 instructions)
  have h1gets_g : y₁.mem (getsAddr I + g.val) = ow.val := h1mem ▸ hgets_g
  have h1dirty_ow : y₁.mem (dirtyAddr I + ow.val) = st.dirty ow := h1mem ▸ hdirty_ow
  have h1cnt_ow : y₁.mem (countAddr I + ow.val) = st.count ow := h1mem ▸ hcnt_ow
  have hs2 : ∃ y₂, ExecWithin w innerUpdateCount y₁ y₂ 12 ∧
      BaseState sdef I y₂ ∧ y₂.regs ansReg = 1 ∧ y₂.regs iReg = i.val ∧
      y₂.regs tagReg = i.val + 1 ∧ y₂.regs kReg = y.regs kReg ∧
      y₂.regs inpCur = 3 + I.n + I.m + 2 * (i.val * I.m + (y.regs kReg + 1)) ∧
      y₂.regs ownerReg = ow.val ∧ y₂.regs cntVal = cNew ∧ y₂.regs ptrReg = st.ptr ∧
      y₂.regs violReg = (if viol₁ then 1 else 0) ∧
      (∀ g' : Fin I.m, y₂.mem (getsAddr I + g'.val) = (I.owner g').val) ∧
      (∀ r : Fin I.n, y₂.mem (dirtyAddr I + r.val) = (innerStep sdef I i k st).dirty r) ∧
      (∀ r : Fin I.n, y₂.mem (countAddr I + r.val) = (innerStep sdef I i k st).count r) := by
    refine WP.exists_execWithin ?_
    unfold innerUpdateCount readAt writeAt
    wram_exec [h1base.one_eq, h1base.init_eq, h1base.getsBase_eq, h1base.dirtyBase_eq,
      h1base.countBase_eq, h1tag, h1g, h1gets_g, h1dirty_ow, h1cnt_ow,
      hf_gets_g, hf_dirty_ow, hf_cnt_ow, hf_cnt_succ]
    all_goals
      refine ⟨⟨by wram_simp [h1base.zero_eq], by wram_simp [h1base.one_eq],
        by wram_simp [h1base.init_eq], by wram_simp [h1base.n_eq], by wram_simp [h1base.m_eq],
        by wram_simp [h1base.getsBase_eq], by wram_simp [h1base.dirtyBase_eq],
        by wram_simp [h1base.countBase_eq], fun j hj ↦ by
          wram_simp [Data.write_mem]
          repeat rw [Function.update_of_ne (by simp only [dirtyAddr, countAddr, inpLen]; omega)]
          exact h1base.input_ok j hj⟩,
        by wram_simp [h1ans], by wram_simp [h1i], by wram_simp [h1tag], by wram_simp [h1k],
        by wram_simp [h1inp], by wram_simp, ?_, by wram_simp [h1ptr], by wram_simp [h1viol],
        ?_, ?_, ?_⟩
    · wram_simp; simp [cNew, *]
    · intro g'
      wram_simp [Data.write_mem]
      rw [Function.update_of_ne (by simp only [getsAddr, countAddr]; omega)]
      exact h1mem ▸ hy.gets_ok g'
    · intro r
      rw [innerStep_dirty]
      wram_simp [Data.write_mem]
      rw [Function.update_of_ne (by simp only [dirtyAddr, countAddr]; omega)]
      by_cases hro : r = ow
      · rwa [hro, Function.update_self, h1dirty_ow]
      · rw [Function.update_of_ne hro]
        exact h1mem ▸ hy.dirty_ok r
    · intro r
      rw [innerStep_count]
      wram_simp [Data.write_mem]
      by_cases hro : r = ow
      · rw [hro, Function.update_self, Function.update_self]
        simp [ow, g, *]
      · rw [Function.update_of_ne (by intro h; apply hro; exact Fin.ext (by omega)),
          Function.update_of_ne hro]
        exact h1mem ▸ hy.count_ok r
    · wram_simp; simp [cNew, *]
    · intro g'
      wram_simp [Data.write_mem]
      rw [Function.update_of_ne (by simp only [getsAddr, countAddr]; omega),
        Function.update_of_ne (by simp only [getsAddr, dirtyAddr]; omega)]
      exact h1mem ▸ hy.gets_ok g'
    · intro r
      rw [innerStep_dirty]
      wram_simp [Data.write_mem]
      rw [Function.update_of_ne (by simp only [dirtyAddr, countAddr]; omega)]
      by_cases hro : r = ow
      · rw [hro, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne (by intro h; apply hro; exact Fin.ext (by omega)),
          Function.update_of_ne hro]
        exact h1mem ▸ hy.dirty_ok r
    · intro r
      rw [innerStep_count]
      wram_simp [Data.write_mem]
      by_cases hro : r = ow
      · rw [hro, Function.update_self, Function.update_self]
        simp [ow, g, *]
      · rw [Function.update_of_ne (by intro h; apply hro; exact Fin.ext (by omega)),
          Function.update_of_ne (by simp only [dirtyAddr, countAddr]; omega),
          Function.update_of_ne hro]
        exact h1mem ▸ hy.count_ok r
  obtain ⟨y₂, hy₂_exec, h2base, h2ans, h2i, h2tag, h2k, h2inp, h2ow, h2cnt, h2ptr, h2viol,
    h2gets, h2dirty, h2count⟩ := hs2
  -- Stage 3: innerUpdatePtr (≤ 7 instructions)
  have hs3 : ∃ z, ExecWithin w innerUpdatePtr y₂ z 7 ∧
      InnerSimInv sdef I i dirty₀ count₀ (y.regs kReg + 1) z ∧ z.regs kReg = y.regs kReg + 1 := by
    refine WP.exists_execWithin ?_
    unfold innerUpdatePtr
    wram_exec [h2base.one_eq, h2i, h2k, h2ow, h2cnt, h2ptr, hf_k_succ]
    all_goals
      refine ⟨⟨⟨by wram_simp [h2base.zero_eq], by wram_simp [h2base.one_eq],
        by wram_simp [h2base.init_eq], by wram_simp [h2base.n_eq], by wram_simp [h2base.m_eq],
        by wram_simp [h2base.getsBase_eq], by wram_simp [h2base.dirtyBase_eq],
        by wram_simp [h2base.countBase_eq], h2base.input_ok⟩,
        by omega, by wram_simp [h2ans], by wram_simp [h2i], by wram_simp [h2tag],
        by wram_simp, by wram_simp [h2inp], h2gets,
        fun r ↦ by rw [hst_next]; exact h2dirty r,
        fun r ↦ by rw [hst_next]; exact h2count r, ?_, ?_⟩, by wram_simp⟩
    · rw [hst_next, innerStep_ptr]
      wram_simp
      have hoi : ow = i := Fin.ext ‹ow.val = i.val›
      rw [ite_eq_right (not_not.2 hoi)]
    · rw [hst_next, innerStep_violates]
      wram_simp [h2viol, viol₁]
    · rw [hst_next, innerStep_ptr]
      wram_simp
      have hoi : ow ≠ i := fun h ↦ ‹ow.val ≠ i.val› (congrArg Fin.val h)
      rw [ite_eq_left hoi]
      change cNew = max st.ptr cNew
      exact (max_eq_right (Nat.le_of_lt ‹st.ptr < cNew›)).symm
    · rw [hst_next, innerStep_violates]
      wram_simp [h2viol, viol₁]
    · rw [hst_next, innerStep_ptr]
      wram_simp
      have hoi : ow ≠ i := fun h ↦ ‹ow.val ≠ i.val› (congrArg Fin.val h)
      rw [ite_eq_left hoi]
      change st.ptr = max st.ptr cNew
      exact (max_eq_left (not_lt.1 ‹¬ st.ptr < cNew›)).symm
    · rw [hst_next, innerStep_violates]
      wram_simp [h2viol, viol₁]
  obtain ⟨z, hz_exec, hz_inv, hz_k⟩ := hs3
  exact ⟨z, (hy₁_exec.seq (hy₂_exec.seq hz_exec)).mono (by omega), hz_inv, hz_k⟩

/-- Invariant for the outer loop of `verifyCode` simulating `runOuter sdef I`. -/
private structure OuterSimInv (sdef : Bool) (I : VerificationInstance) (y : Data 24) : Prop where
  base : BaseState sdef I y
  i_le : y.regs iReg ≤ I.n
  gets_ok : ∀ g : Fin I.m, y.mem (getsAddr I + g.val) = (I.owner g).val
  state :
    (y.regs ansReg = 1 ∧
      y.regs inpCur = 3 + I.n + I.m + 2 * (y.regs iReg * I.m) ∧
      (runOuter sdef I (y.regs iReg) i_le).ok = true ∧
      (∀ r : Fin I.n, y.mem (dirtyAddr I + r.val) =
        (runOuter sdef I (y.regs iReg) i_le).dirty r) ∧
      (∀ r : Fin I.n, y.mem (countAddr I + r.val) =
        (runOuter sdef I (y.regs iReg) i_le).count r)) ∨
    (y.regs ansReg = 0 ∧ y.regs iReg = I.n ∧ verifyAllocation sdef I = false)

private theorem runOuter_ok_false_propagates (sdef : Bool) (I : VerificationInstance)
    {t : ℕ} (ht : t ≤ I.n) (hfalse : (runOuter sdef I t ht).ok = false) :
    verifyAllocation sdef I = false := by
  rw [verifyAllocation_eq]
  have hprop : ∀ k (hk : k ≤ I.n), t ≤ k → (runOuter sdef I k hk).ok = false := by
    intro k hk htk
    induction htk with
    | refl => exact hfalse
    | @step j _ ih =>
      have hih := ih (by omega)
      rw [runOuter_succ]
      dsimp only
      simp [hih]
  exact hprop I.n le_rfl ht

private theorem outerBody_spec (sdef : Bool) (I : VerificationInstance) {w : ℕ}
    (hw : Fits w (maxWorkWord I)) {y : Data 24} (hy : OuterSimInv sdef I y)
    (hc : (Cond.lt iReg nReg).Holds y) :
    ∃ z, ExecWithin w outerBody y z (31 * I.m + 24) ∧
      OuterSimInv sdef I z ∧ I.n - z.regs iReg < I.n - y.regs iReg := by
  have hi_lt : y.regs iReg < I.n := by simp only [Cond.holds_lt, hy.base.n_eq] at hc; exact hc
  let i : Fin I.n := ⟨y.regs iReg, hi_lt⟩
  have hactive :
      y.regs ansReg = 1 ∧
      y.regs inpCur = 3 + I.n + I.m + 2 * (y.regs iReg * I.m) ∧
      (runOuter sdef I (y.regs iReg) hy.i_le).ok = true ∧
      (∀ r : Fin I.n, y.mem (dirtyAddr I + r.val) =
        (runOuter sdef I (y.regs iReg) hy.i_le).dirty r) ∧
      (∀ r : Fin I.n, y.mem (countAddr I + r.val) =
        (runOuter sdef I (y.regs iReg) hy.i_le).count r) := by
    rcases hy.state with h | ⟨_, hi_eq, _⟩
    · exact h
    · omega
  obtain ⟨hans, hinp, hok_prev, hdirty_mem, hcnt_mem⟩ := hactive
  let prev := runOuter sdef I i.val hy.i_le
  have hbounds := runOuter_bounds sdef I i.val hy.i_le
  have hdirty_lt : ∀ r : Fin I.n, prev.dirty r < i.val + 1 := fun r ↦
    Nat.lt_succ_of_le (hbounds.1 r)
  have hcnt_le : ∀ r : Fin I.n, prev.count r ≤ I.m := hbounds.2
  have hL : inpLen I = 2 + I.n + I.m + 2 * (I.n * I.m) := encodeInstance_length I
  have hmax_val : maxWorkWord I = 4 * (I.n * I.m + I.n + I.m) + 10 := maxWorkWord_eq I
  have hfit (v : ℕ) (hv : v ≤ maxWorkWord I) : Fits w v := hw.of_le hv
  have hf0 : Fits w 0 := hfit 0 (by rw [hmax_val]; omega)
  have hf1 : Fits w 1 := hfit 1 (by rw [hmax_val]; omega)
  have hf_tag : Fits w (y.regs iReg + 1) := hfit _ (by rw [hmax_val]; omega)
  have hf_dirty_i : Fits w (dirtyAddr I + y.regs iReg) :=
    hfit _ (by simp only [dirtyAddr, hL, hmax_val]; omega)
  have hf_cnt_i : Fits w (countAddr I + y.regs iReg) :=
    hfit _ (by simp only [countAddr, hL, hmax_val]; omega)
  have hf_cnt_i' : Fits w (countAddr I + i.val) := hf_cnt_i
  have hf_i1 : Fits w (i.val + 1) := hf_tag
  -- Step 1: preamble of outerBody (8 instructions)
  have hpre : ∃ y₁, ExecWithin w outerPre y y₁ 8 ∧
      InnerSimInv sdef I i prev.dirty prev.count 0 y₁ := by
    refine WP.exists_execWithin ?_
    unfold outerPre writeAt
    wram_exec [hy.base.zero_eq, hy.base.one_eq, hy.base.dirtyBase_eq, hy.base.countBase_eq,
      hf0, hf_tag, hf_dirty_i, hf_cnt_i]
    refine ⟨⟨by wram_simp [hy.base.zero_eq], by wram_simp [hy.base.one_eq],
      by wram_simp [hy.base.init_eq], by wram_simp [hy.base.n_eq], by wram_simp [hy.base.m_eq],
      by wram_simp [hy.base.getsBase_eq], by wram_simp [hy.base.dirtyBase_eq],
      by wram_simp [hy.base.countBase_eq], fun j hj ↦ by
        wram_simp [Data.write_mem]
        rw [Function.update_of_ne (by simp only [countAddr, inpLen]; omega),
          Function.update_of_ne (by simp only [dirtyAddr, inpLen]; omega)]
        exact hy.base.input_ok j hj⟩,
      Nat.zero_le I.m, by wram_simp [hans], by wram_simp [i], by wram_simp [i], by wram_simp,
      by wram_simp [hinp, i], ?_, ?_, ?_,
      by wram_simp [runInner_zero, initAgentState_ptr],
      by simp only [runInner_zero, initAgentState_violates]; wram_simp; rfl⟩
    · intro g
      wram_simp [Data.write_mem]
      rw [Function.update_of_ne (by simp only [getsAddr, countAddr]; omega),
        Function.update_of_ne (by simp only [getsAddr, dirtyAddr]; omega)]
      exact hy.gets_ok g
    · intro r
      rw [runInner_zero, initAgentState_dirty]
      wram_simp [Data.write_mem]
      rw [Function.update_of_ne (by simp only [dirtyAddr, countAddr]; omega)]
      by_cases hri : r = i
      · subst hri; simp [i]
      · rw [Function.update_of_ne (by intro h; apply hri; exact Fin.ext (by dsimp only [i]; omega)),
          Function.update_of_ne hri]
        exact hdirty_mem r
    · intro r
      rw [runInner_zero, initAgentState_count]
      wram_simp [Data.write_mem]
      by_cases hri : r = i
      · subst hri; simp [i]
      · rw [Function.update_of_ne (by intro h; apply hri; exact Fin.ext (by dsimp only [i]; omega)),
          Function.update_of_ne (by simp only [dirtyAddr, countAddr]; omega),
          Function.update_of_ne hri]
        exact hcnt_mem r
  obtain ⟨y₁, hy₁_exec, hy₁_inv⟩ := hpre
  -- Step 2: inner loop over k = 0..m-1 (31 * m + 2 instructions)
  obtain ⟨y₂, hy₂_exec, hy₂_inv, hy₂_k⟩ := ExecWithin.loop_count
    (P := InnerSimInv sdef I i prev.dirty prev.count) (N := I.m) (T := 29)
    (fun s hs ↦ hs.base.m_eq)
    (fun s hs hlt ↦ innerBody_spec sdef I i hdirty_lt hcnt_le hw hs hlt)
    (by rw [hy₁_inv.k_eq]; exact Nat.zero_le _)
    (by rw [hy₁_inv.k_eq]; exact hy₁_inv)
  -- Step 3: postamble (final prefix check + update ansReg/iReg, ≤ 14 instructions)
  set stFin := runInner sdef I i (initAgentState prev.dirty prev.count i) I.m le_rfl
  let stAgent := runAgent sdef I i prev.dirty prev.count
  have hstAgent_dirty : stAgent.dirty = stFin.dirty := by
    dsimp only [stAgent]; rw [runAgent_eq, finalizeAgent_dirty]
  have hstAgent_count : stAgent.count = stFin.count := by
    dsimp only [stAgent]; rw [runAgent_eq, finalizeAgent_count]
  have hstAgent_viol :
      stAgent.violates = (stFin.violates || decide (stFin.count i < stFin.ptr)) := by
    dsimp only [stAgent]; rw [runAgent_eq, finalizeAgent_violates]
  have houter_next : runOuter sdef I (i.val + 1) (Nat.succ_le_of_lt i.isLt) =
      { dirty := stAgent.dirty, count := stAgent.count, ok := !stAgent.violates } := by
    rw [runOuter_succ]
    dsimp only
    have hnot : (!(runOuter sdef I i.val hy.i_le).ok) = false := by
      change (!(runOuter sdef I (y.regs iReg) hy.i_le).ok) = false
      rw [hok_prev]
      rfl
    rw [hnot]
    rfl
  have hcnt_i_mem : y₂.mem (countAddr I + i.val) = stFin.count i := hy₂_inv.count_ok i
  have h2ptr : y₂.regs ptrReg = stFin.ptr := hy₂_inv.ptr_eq
  have h2viol : y₂.regs violReg = if stFin.violates then 1 else 0 := hy₂_inv.viol_eq
  have hpost : ∃ z, ExecWithin w outerPost y₂ z 14 ∧
      OuterSimInv sdef I z ∧ I.n - z.regs iReg < I.n - y.regs iReg := by
    refine WP.exists_execWithin ?_
    unfold outerPost readAt
    wram_exec [hy₂_inv.base.one_eq, hy₂_inv.base.n_eq, hy₂_inv.base.countBase_eq,
      hy₂_inv.i_eq, h2ptr, h2viol, hcnt_i_mem, hf0, hf1, hf_cnt_i', hf_i1]
    all_goals
      refine ⟨⟨⟨by wram_simp [hy₂_inv.base.zero_eq], by wram_simp [hy₂_inv.base.one_eq],
        by wram_simp [hy₂_inv.base.init_eq], by wram_simp [hy₂_inv.base.n_eq],
        by wram_simp [hy₂_inv.base.m_eq], by wram_simp [hy₂_inv.base.getsBase_eq],
        by wram_simp [hy₂_inv.base.dirtyBase_eq], by wram_simp [hy₂_inv.base.countBase_eq],
        hy₂_inv.base.input_ok⟩, ?_, hy₂_inv.gets_ok, ?_⟩, by wram_simp [i]; omega⟩
    · wram_simp; exact le_rfl
    · refine Or.inr ⟨by wram_simp, by wram_simp, ?_⟩
      refine runOuter_ok_false_propagates sdef I (Nat.succ_le_of_lt i.isLt) ?_
      rw [houter_next]
      dsimp only
      rw [hstAgent_viol, decide_eq_true ‹stFin.count i < stFin.ptr›]
      simp
    · wram_simp; exact le_rfl
    · refine Or.inr ⟨by wram_simp, by wram_simp, ?_⟩
      refine runOuter_ok_false_propagates sdef I (Nat.succ_le_of_lt i.isLt) ?_
      rw [houter_next]
      dsimp only
      rw [hstAgent_viol]
      have hvt : stFin.violates = true := by
        cases hv : stFin.violates
        · simp [hv] at *
        · rfl
      simp [hvt]
    · wram_simp; omega
    · refine Or.inl ⟨by wram_simp [hy₂_inv.ans_eq], by wram_simp [hy₂_inv.inp_eq]; ring, ?_, ?_, ?_⟩
      · have hvf : stFin.violates = false := by
          cases hv : stFin.violates
          · rfl
          · simp [hv] at *
        wram_simp [houter_next, hstAgent_viol, hvf, decide_eq_false ‹¬ stFin.count i < stFin.ptr›]
        rfl
      · intro r
        wram_simp [houter_next, hstAgent_dirty]
        exact hy₂_inv.dirty_ok r
      · intro r
        wram_simp [houter_next, hstAgent_count]
        exact hy₂_inv.count_ok r
  obtain ⟨z, hz_exec, hz_inv, hz_dec⟩ := hpost
  have hfull : ExecWithin w outerBody y z (8 + ((I.m - y₁.regs kReg) * (29 + 2) + 2 + 14)) :=
    hy₁_exec.seq (hy₂_exec.seq hz_exec)
  rw [hy₁_inv.k_eq] at hfull
  exact ⟨z, hfull.mono (by omega), hz_inv, hz_dec⟩

/-! ### Full Word RAM correctness and $\mathcal{O}(nm)$ instruction bounds (Theorem 1) -/

/-- **Exact Word RAM correctness and running time** for `verifyCode sdef`: on any complete
instance `I` with `n` agents and `m` goods, at any word size holding `maxWorkWord I`,
`verifyCode sdef` leaves the answer to `verifyAllocation sdef I = true` in `Reg.ansReg` within
`31 * n * m + 42 * n + 12 * m + 36` instructions. -/
theorem verifyCode_answers (sdef : Bool) (I : VerificationInstance) {w : ℕ}
    (hw : Fits w (maxWorkWord I)) :
    (verifyCode sdef).Answers ansReg w (encodeInstance I) (verifyAllocation sdef I = true)
      (31 * I.n * I.m + 42 * I.n + 12 * I.m + 36) := by
  obtain ⟨y₁, hy₁_exec, hy₁_base, hy₁_ans, hy₁_inp, hy₁_i, hy₁_dirty, hy₁_cnt⟩ :=
    setup_spec sdef I hw
  have hfill_inv : FillGetsInv sdef I y₁ :=
    ⟨hy₁_base, hy₁_ans, by rw [hy₁_i]; exact Nat.zero_le _,
      by rw [hy₁_inp, hy₁_i, bundleOffset_zero, add_zero],
      fun j hj ↦ by rw [hy₁_i] at hj; omega, hy₁_dirty, hy₁_cnt⟩
  obtain ⟨y₂, hy₂_exec, hy₂_base, hy₂_ans, hy₂_inp, hy₂_gets, hy₂_dirty, hy₂_cnt⟩ :=
    fillGets_spec sdef I hw hfill_inv hy₁_i
  have hfit0 : Fits w 0 := hw.of_le (Nat.zero_le _)
  have hy₃_exec : ExecWithin (B := .standard) w (ram[iReg ← #0]) y₂ (y₂.set iReg 0) 1 :=
    ExecWithin.const (B := .standard) hfit0
  let y₃ := y₂.set iReg 0
  have hy₃_inv : OuterSimInv sdef I y₃ :=
    ⟨⟨by wram_simp [y₃, hy₂_base.zero_eq], by wram_simp [y₃, hy₂_base.one_eq],
      by wram_simp [y₃, hy₂_base.init_eq], by wram_simp [y₃, hy₂_base.n_eq],
      by wram_simp [y₃, hy₂_base.m_eq], by wram_simp [y₃, hy₂_base.getsBase_eq],
      by wram_simp [y₃, hy₂_base.dirtyBase_eq], by wram_simp [y₃, hy₂_base.countBase_eq],
      fun j hj ↦ hy₂_base.input_ok j hj⟩,
      by wram_simp [y₃]; exact Nat.zero_le _, hy₂_gets,
      Or.inl ⟨by wram_simp [y₃, hy₂_ans], by wram_simp [y₃, hy₂_inp]; omega,
        by wram_simp [y₃, runOuter_zero],
        fun r ↦ by wram_simp [y₃, runOuter_zero, hy₂_dirty r],
        fun r ↦ by wram_simp [y₃, runOuter_zero, hy₂_cnt r]⟩⟩
  obtain ⟨z, hz_exec, hz_inv, hz_stop⟩ := ExecWithin.loop_invariant
    (cond := .lt iReg nReg) (body := outerBody) (OuterSimInv sdef I) (fun s ↦ I.n - s.regs iReg)
    (T := 31 * I.m + 24) (fun s hs hc ↦ outerBody_spec sdef I hw hs hc) hy₃_inv
  have hz_i : z.regs iReg = I.n := by
    have := hz_inv.i_le
    simp only [Cond.holds_lt, hz_inv.base.n_eq] at hz_stop
    omega
  have hfull : ExecWithin w (verifyCode sdef) (.init (encodeInstance I)) z
      ((8 * I.n + 4 * I.m + 31) + ((8 * (I.n + I.m) + 2) +
        (1 + ((I.n - y₃.regs iReg) * ((31 * I.m + 24) + 2) + 2)))) :=
    hy₁_exec.seq (hy₂_exec.seq (hy₃_exec.seq hz_exec))
  have hbound : (8 * I.n + 4 * I.m + 31) + ((8 * (I.n + I.m) + 2) +
      (1 + ((I.n - y₃.regs iReg) * ((31 * I.m + 24) + 2) + 2))) ≤
      31 * I.n * I.m + 42 * I.n + 12 * I.m + 36 := by
    have hy₃_i : y₃.regs iReg = 0 := by wram_simp [y₃]
    rw [hy₃_i, Nat.sub_zero]
    nlinarith
  refine ⟨z, hfull.mono hbound, ?_⟩
  rcases hz_inv.state with ⟨hans, _, hok, _, _⟩ | ⟨hans, _, hfalse⟩
  · have hv : verifyAllocation sdef I = true := by
      rw [verifyAllocation_eq]
      have hcongr : ∀ t (ht : t ≤ I.n), t = I.n →
          (runOuter sdef I t ht).ok = (runOuter sdef I I.n le_rfl).ok := by
        rintro _ _ rfl; rfl
      rw [← hcongr (z.regs iReg) hz_inv.i_le hz_i]
      exact hok
    simp [hans, hv]
  · simp [hans, hfalse]

end Papers.arxiv_2606_16816

end
