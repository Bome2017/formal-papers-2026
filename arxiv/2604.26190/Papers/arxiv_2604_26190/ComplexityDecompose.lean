module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Konstantinovsky, Gur Yaari,
   "Flashback: A Reversible Bilateral Run-Peeling Decomposition of Strings", arXiv:2604.26190,
   https://arxiv.org/abs/2604.26190. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Footprint
public import CslibFrontier.Computability.WordRAM.ListOutput
public import Papers.arxiv_2604_26190.Correctness
public import Papers.arxiv_2604_26190.RunPairing

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.OutputLowerBound
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Flashback: Word-RAM Linear Time and Space for Decomposition

This module formalizes the decomposition half of Theorem 5.1 (`thm:time_decompose`, `thm:space`)
and the iterative `O(1)`-auxiliary-space implementation of Algorithm 5 (`app:iterative_decompose`)
of Thomas Konstantinovsky and Gur Yaari, *Flashback: A Reversible Bilateral Run-Peeling
Decomposition of Strings* (`arXiv:2604.26190`), directly on the `Cslib.WordRAM` machine model.

## Main definitions

- `encodeSymbol`, `decodeSymbol`: bijective word encoding of `SentinelChar ℕ` (`@ ↦ 0`, `$ ↦ 1`,
  `a ↦ a + 2`).
- `encodeToken`, `encodeTokens`, `decodeTokens`: lossless self-delimiting flat word-RAM encoding
  of a sequence of bilateral tokens `List (BilateralToken (SentinelChar ℕ))`.
- `decomposeCode`, `decomposeProgram`: uniform 18-register iterative Word-RAM program implementing
  `Flashback-Decompose` (Algorithms 1 & 5) in `O(1)` auxiliary space beyond input and output.

## Main results

- `decodeTokens_encodeTokens`, `encodeTokens_injective`: the word-RAM token encoding is lossless.
- `length_encodeTokens_decompose_le`: `|encodeTokens (decompose s)| ≤ 3 n + 4`.
- `decomposeProgram_computesListInTime`: **Theorem 5.1 (`thm:time_decompose`, upper bound)** —
  `decomposeProgram` computes `encodeTokens (decompose s)` in at most `60 * s.length + 39`
  word-RAM instructions at every fitting word width.
- `decomposeProgram_linear_space`: **Theorem 5.1 (`thm:space`, decomposition)** — every run of
  `decomposeProgram` has read and write footprints of cardinality `≤ 60 * s.length + 38` and
  writes exclusively inside its output array `[s.length + 2, s.length + 3 + |out|)`.
- `decompose_lowerBound`: **Theorem 5.1 (`thm:time_decompose`, `Ω(n)` lower bound)** — any
  Word-RAM program over any basis computing `encodeTokens ∘ decompose` takes at least `n + 1`
  instructions on `List.replicate n 0`.
-/

public section

namespace Papers.arxiv_2604_26190

open Cslib.WordRAM

/-! ### Lossless Word-RAM encoding of sentinel symbols and bilateral tokens -/

/-- Bijective word encoding of `SentinelChar ℕ`: `@ ↦ 0`, `$ ↦ 1`, `sym a ↦ a + 2`. -/
@[expose] def encodeSymbol : SentinelChar ℕ → ℕ
  | .left => 0
  | .right => 1
  | .sym a => a + 2

/-- Inverse of `encodeSymbol`. -/
@[expose] def decodeSymbol : ℕ → SentinelChar ℕ
  | 0 => .left
  | 1 => .right
  | a + 2 => .sym a

@[simp]
theorem encodeSymbol_left : encodeSymbol SentinelChar.left = 0 := rfl

@[simp]
theorem encodeSymbol_right : encodeSymbol SentinelChar.right = 1 := rfl

@[simp]
theorem encodeSymbol_sym (a : ℕ) : encodeSymbol (.sym a) = a + 2 := rfl

@[simp]
theorem decodeSymbol_encodeSymbol (c : SentinelChar ℕ) : decodeSymbol (encodeSymbol c) = c := by
  cases c <;> rfl

@[simp]
theorem encodeSymbol_decodeSymbol (x : ℕ) : encodeSymbol (decodeSymbol x) = x := by
  match x with
  | 0 | 1 | _ + 2 => rfl

theorem encodeSymbol_injective : Function.Injective encodeSymbol :=
  Function.LeftInverse.injective decodeSymbol_encodeSymbol

/-- Flat word-RAM encoding of a single bilateral token `(σ, p)` as
`[|σ|, p] ++ σ.map encodeSymbol`. -/
@[expose] def encodeToken (τ : BilateralToken (SentinelChar ℕ)) : List ℕ :=
  τ.symbols.length :: τ.split :: τ.symbols.map encodeSymbol

/-- Flat word-RAM encoding of a token sequence `T` as the concatenation of `encodeToken τ`. -/
@[expose] def encodeTokens (T : List (BilateralToken (SentinelChar ℕ))) : List ℕ :=
  T.flatMap encodeToken

theorem encodeToken_eq_cons (τ : BilateralToken (SentinelChar ℕ)) :
    encodeToken τ = τ.symbols.length :: τ.split :: τ.symbols.map encodeSymbol := rfl

@[simp]
theorem encodeToken_sentinelNonTerminal :
    encodeToken BilateralToken.sentinelNonTerminal = [2, 1, 0, 1] := rfl

theorem mem_encodeTokens_iff {T : List (BilateralToken (SentinelChar ℕ))} {x : ℕ} :
    x ∈ encodeTokens T ↔ ∃ τ ∈ T, x ∈ encodeToken τ :=
  List.mem_flatMap

theorem mem_encodeToken_iff {τ : BilateralToken (SentinelChar ℕ)} {x : ℕ} :
    x ∈ encodeToken τ ↔
      x = τ.symbols.length ∨ x = τ.split ∨ ∃ c ∈ τ.symbols, encodeSymbol c = x := by
  simp [encodeToken]

@[simp]
theorem encodeTokens_nil : encodeTokens [] = [] := rfl

@[simp]
theorem encodeTokens_cons (τ : BilateralToken (SentinelChar ℕ))
    (T : List (BilateralToken (SentinelChar ℕ))) :
    encodeTokens (τ :: T) = encodeToken τ ++ encodeTokens T := rfl

@[simp]
theorem encodeTokens_append (T₁ T₂ : List (BilateralToken (SentinelChar ℕ))) :
    encodeTokens (T₁ ++ T₂) = encodeTokens T₁ ++ encodeTokens T₂ :=
  List.flatMap_append

@[simp]
theorem length_encodeToken (τ : BilateralToken (SentinelChar ℕ)) :
    (encodeToken τ).length = τ.symbols.length + 2 := by
  simp [encodeToken]

theorem encodeToken_getElem_zero (τ : BilateralToken (SentinelChar ℕ)) :
    (encodeToken τ)[0]'(by simp) = τ.symbols.length := rfl

theorem encodeToken_getElem_one (τ : BilateralToken (SentinelChar ℕ)) :
    (encodeToken τ)[1]'(by simp) = τ.split := rfl

theorem length_encodeTokens (T : List (BilateralToken (SentinelChar ℕ))) :
    (encodeTokens T).length = (T.map fun τ => τ.symbols.length).sum + 2 * T.length := by
  induction T with
  | nil => simp
  | cons τ rest ih =>
    simp only [encodeTokens_cons, List.length_append, length_encodeToken, ih, List.map_cons,
      List.sum_cons, List.length_cons]
    omega

/-- Upper bound on the flat word length of `encodeTokens (decompose s)`: at most `3 |s| + 4`. -/
theorem length_encodeTokens_decompose_le (s : List ℕ) :
    (encodeTokens (decompose s)).length ≤ 3 * s.length + 4 := by
  rw [length_encodeTokens, sum_length_symbols_decompose]
  by_cases hs : s = []
  · subst hs
    simp [decompose_nil]
  · have hk := length_decompose_le_ceil_half_length hs
    omega

/-- Total decoder for flat word-RAM token sequences. -/
@[expose] def decodeTokens : List ℕ → Option (List (BilateralToken (SentinelChar ℕ)))
  | [] => some []
  | len :: p :: rest =>
    if _ : len ≤ rest.length then
      let syms := (rest.take len).map decodeSymbol
      (decodeTokens (rest.drop len)).map fun tail => ⟨syms, p⟩ :: tail
    else
      none
  | [_] => none
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- `decodeTokens` is a left inverse to `encodeTokens`: the flat encoding is lossless. -/
theorem decodeTokens_encodeTokens (T : List (BilateralToken (SentinelChar ℕ))) :
    decodeTokens (encodeTokens T) = some T := by
  induction T with
  | nil =>
    rw [encodeTokens_nil, decodeTokens]
  | cons τ rest ih =>
    rw [encodeTokens_cons, encodeToken]
    change decodeTokens (τ.symbols.length :: τ.split ::
      (τ.symbols.map encodeSymbol ++ encodeTokens rest)) = some (τ :: rest)
    rw [decodeTokens]
    have hle : τ.symbols.length ≤ (τ.symbols.map encodeSymbol ++ encodeTokens rest).length := by
      simp
    simp only [hle, ↓reduceDIte]
    have htake : (τ.symbols.map encodeSymbol ++ encodeTokens rest).take τ.symbols.length =
        τ.symbols.map encodeSymbol := by
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    have hdrop : (τ.symbols.map encodeSymbol ++ encodeTokens rest).drop τ.symbols.length =
        encodeTokens rest := by
      rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp),
        List.nil_append]
    rw [htake, hdrop, ih, List.map_map]
    have hid : (decodeSymbol ∘ encodeSymbol) = id := funext decodeSymbol_encodeSymbol
    simp [hid]

/-- `encodeTokens` is injective. -/
theorem encodeTokens_injective : Function.Injective encodeTokens :=
  fun _ _ h => Option.some.inj <| by
    rw [← decodeTokens_encodeTokens, h, decodeTokens_encodeTokens]

/-! ### Helper lemmas connecting 1-indexed array slices and bilateral peeling -/

private theorem length_slice_one (s : List ℕ) (lo hi : ℕ) (hlo : 1 ≤ lo) (hhi : hi ≤ s.length + 1) :
    ((s.drop (lo - 1)).take (hi - lo)).length = hi - lo := by
  simp; omega

private theorem getElem_slice_one (s : List ℕ) (lo hi i : ℕ)
    (hlo : 1 ≤ lo) (hhi : hi ≤ s.length + 1) (hi_lt : i < hi - lo) :
    ((s.drop (lo - 1)).take (hi - lo))[i]'(by simp; omega) = s[lo - 1 + i]'(by omega) := by
  simp

private theorem slice_ne_nil (s : List ℕ) (lo hi : ℕ)
    (hlo : 1 ≤ lo) (hlohi : lo < hi) (hhi : hi ≤ s.length + 1) :
    (s.drop (lo - 1)).take (hi - lo) ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [length_slice_one s lo hi hlo hhi, List.length_nil] at this
  omega

private theorem getElem_sub_trailingRunLen_sub_one_ne_getLast {β : Type*} [DecidableEq β]
    {w : List β} (hw : w ≠ []) (hlt : trailingRunLen w < w.length) :
    w[w.length - trailingRunLen w - 1]'(by omega) ≠ w.getLast hw := by
  have hwrev : w.reverse ≠ [] := by simpa using hw
  have hlt_rev : leadingRunLen w.reverse < w.reverse.length := by
    simpa [leadingRunLen_reverse] using hlt
  have hne := getElem_leadingRunLen_ne_head hwrev hlt_rev
  have hhead : w.reverse.head hwrev = w.getLast hw := List.head_reverse hwrev
  have hget : w.reverse[leadingRunLen w.reverse]'hlt_rev =
      w[w.length - trailingRunLen w - 1]'(by omega) := by
    rw [List.getElem_reverse]
    congr 1
    simp only [leadingRunLen_reverse]
    omega
  rwa [hhead, hget] at hne

private theorem peel_map_sym (w : List ℕ) :
    peel (w.map SentinelChar.sym) = (peel w).map (BilateralToken.mapSymbols SentinelChar.sym) := by
  have hinj : Function.Injective (SentinelChar.sym : ℕ → SentinelChar ℕ) :=
    fun _ _ h => SentinelChar.sym.inj h
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind m ih =>
    subst hn
    by_cases hw : w = []
    · subst hw; simp
    · have hwm : w.map SentinelChar.sym ≠ [] := by simpa using hw
      have hℓ : leadingRunLen (w.map SentinelChar.sym) = leadingRunLen w :=
        leadingRunLen_map_injective hinj w
      have hb : trailingRunLen (w.map SentinelChar.sym) = trailingRunLen w :=
        trailingRunLen_map_injective hinj w
      by_cases h1 : leadingRunLen w = w.length
      · rw [peel_of_leadingRunLen_eq hw h1,
          peel_of_leadingRunLen_eq hwm (by simpa [hℓ] using h1)]
        rfl
      · have hlt : leadingRunLen w < w.length :=
          Nat.lt_of_le_of_ne (leadingRunLen_le_length w) h1
        have hsum_le := leadingRunLen_add_trailingRunLen_le hlt
        by_cases h2 : leadingRunLen w + trailingRunLen w = w.length
        · rw [peel_of_two_runs hlt h2,
            peel_of_two_runs (by simpa [hℓ] using hlt) (by simpa [hℓ, hb] using h2)]
          rfl
        · have h3 : leadingRunLen w + trailingRunLen w < w.length := by omega
          rw [peel_of_three_or_more_runs h3,
            peel_of_three_or_more_runs (by simpa [hℓ, hb] using h3)]
          simp only [List.length_map, hℓ, hb, List.map_cons, BilateralToken.mapSymbols_mk]
          congr 1
          · simp only [List.map_append, List.map_take, List.map_drop]
          · rw [← List.map_drop, ← List.map_take]
            have hpos := leadingRunLen_pos hw
            exact ih _ (by simp; omega) _ rfl

/-! ### Word-RAM program for iterative bilateral run-peeling decomposition (Algorithms 1 & 5) -/

/-- Output base address register (`4`) for `decomposeCode` and `decomposeProgram`. -/
abbrev DecomposeReg.out : Fin 18 := 4

private abbrev rZero : Fin 18 := 0
private abbrev rOne : Fin 18 := 1
private abbrev rTwo : Fin 18 := 2
private abbrev rN : Fin 18 := 3
private abbrev rOutBase : Fin 18 := DecomposeReg.out
private abbrev rOutPtr : Fin 18 := 5
private abbrev rLo : Fin 18 := 6
private abbrev rHi : Fin 18 := 7
private abbrev rFirst : Fin 18 := 8
private abbrev rLast : Fin 18 := 9
private abbrev rMidLo : Fin 18 := 10
private abbrev rMidHi : Fin 18 := 11
private abbrev rLenL : Fin 18 := 12
private abbrev rLenR : Fin 18 := 13
private abbrev rFlag : Fin 18 := 14
private abbrev rTmp : Fin 18 := 15
private abbrev rVal : Fin 18 := 16
private abbrev rCnt : Fin 18 := 17

private def emitCopiesCode (limitReg : Fin 18) : Code .standard 18 :=
  .seq (.op (.copy rCnt rZero))
    (.loop (.lt rCnt limitReg)
      ram[ *rOutPtr ← rVal; rOutPtr ← rOutPtr + rOne; rCnt ← rCnt + rOne ])

private def scanLeadingInit : Code .standard 18 :=
  ram[ rFirst ← *rLo; rMidLo ← rLo + rOne; rFlag ← rOne ]

private def scanLeadingBody : Code .standard 18 :=
  ram[
    if rMidLo < rHi then [
      rTmp ← *rMidLo;
      if rTmp = rFirst then [
        rMidLo ← rMidLo + rOne
      ] else [
        rFlag ← rZero
      ]
    ] else [
      rFlag ← rZero
    ]
  ]

private def scanLeadingCode : Code .standard 18 :=
  .seq scanLeadingInit (.loop (.eq rFlag rOne) scanLeadingBody)

private def scanTrailingInit : Code .standard 18 :=
  ram[ rMidHi ← rHi - rOne; rLast ← *rMidHi; rFlag ← rOne ]

private def scanTrailingBody : Code .standard 18 :=
  ram[
    if rLo < rMidHi then [
      rTmp ← rMidHi - rOne;
      rVal ← *rTmp;
      if rVal = rLast then [
        rMidHi ← rTmp
      ] else [
        rFlag ← rZero
      ]
    ] else [
      rFlag ← rZero
    ]
  ]

private def scanTrailingCode : Code .standard 18 :=
  .seq scanTrailingInit (.loop (.eq rFlag rOne) scanTrailingBody)

private def peelSingleHdr : Code .standard 18 :=
  ram[
    *rOutPtr ← rLenL;
    rOutPtr ← rOutPtr + rOne;
    *rOutPtr ← rZero;
    rOutPtr ← rOutPtr + rOne;
    rVal ← rFirst + rTwo
  ]

private def peelSingleBranch : Code .standard 18 :=
  .seq peelSingleHdr (.seq (emitCopiesCode rLenL) (.op (.copy rLo rHi)))

private def peelMultiHdr : Code .standard 18 :=
  ram[
    rLenR ← rHi - rMidHi;
    rTmp ← rLenL + rLenR;
    *rOutPtr ← rTmp;
    rOutPtr ← rOutPtr + rOne;
    if rMidLo < rMidHi then [
      *rOutPtr ← rLenL
    ] else [
      *rOutPtr ← rZero
    ];
    rOutPtr ← rOutPtr + rOne;
    rVal ← rFirst + rTwo
  ]

private def peelMultiUpdate : Code .standard 18 :=
  ram[ rLo ← rMidLo; rHi ← rMidHi ]

private def peelMultiBranch : Code .standard 18 :=
  .seq scanTrailingCode
    (.seq peelMultiHdr
      (.seq (emitCopiesCode rLenL)
        (.seq (.op (.bin .add rVal rLast rTwo))
          (.seq (emitCopiesCode rLenR) peelMultiUpdate))))

private def peelStepCode : Code .standard 18 :=
  .seq scanLeadingCode
    (.seq (.op (.bin .sub rLenL rMidLo rLo))
      (.branch (.eq rMidLo rHi) peelSingleBranch peelMultiBranch))

private def decomposeSetup : Code .standard 18 :=
  ram[
    rZero ← #0;
    rOne ← #1;
    rTwo ← #2;
    rN ← *rZero;
    rOutBase ← rN + rTwo;
    rOutPtr ← rOutBase + rOne
  ]

private def emitEmptySentinel : Code .standard 18 :=
  ram[
    *rOutPtr ← rTwo;
    rOutPtr ← rOutPtr + rOne;
    *rOutPtr ← rZero;
    rOutPtr ← rOutPtr + rOne;
    *rOutPtr ← rZero;
    rOutPtr ← rOutPtr + rOne;
    *rOutPtr ← rOne;
    rOutPtr ← rOutPtr + rOne
  ]

private def emitNonEmptySentinel : Code .standard 18 :=
  ram[
    *rOutPtr ← rTwo;
    rOutPtr ← rOutPtr + rOne;
    *rOutPtr ← rOne;
    rOutPtr ← rOutPtr + rOne;
    *rOutPtr ← rZero;
    rOutPtr ← rOutPtr + rOne;
    *rOutPtr ← rOne;
    rOutPtr ← rOutPtr + rOne;
    rLo ← rOne;
    rHi ← rN + rOne
  ]

private def decomposeFinish : Code .standard 18 :=
  ram[
    rTmp ← rOutPtr - rOutBase;
    rTmp ← rTmp - rOne;
    *rOutBase ← rTmp
  ]

/-- Structured 18-register iterative Word-RAM program implementing `Flashback-Decompose`
(Algorithms 1 & 5), writing `encodeTokens (decompose s)` as a length-prefixed array at
`DecomposeReg.out = |s| + 2`. -/
def decomposeCode : Code .standard 18 :=
  .seq decomposeSetup
    (.seq
      (.branch (.eq rN rZero) emitEmptySentinel
        (.seq emitNonEmptySentinel (.loop (.lt rLo rHi) peelStepCode)))
      decomposeFinish)

/-- Uniform `Basis.standard` Word-RAM program computing `encodeTokens ∘ decompose`. -/
def decomposeProgram : Program .standard 18 :=
  decomposeCode.program DecomposeReg.out

/-! ### Correctness, linear time, and linear space proofs for `decomposeProgram` -/

private structure DecompInv (s : List ℕ) (acc : List ℕ) (x : Data 18) : Prop where
  zero_eq : x.regs rZero = 0
  one_eq : x.regs rOne = 1
  two_eq : x.regs rTwo = 2
  n_eq : x.regs rN = s.length
  outBase_eq : x.regs rOutBase = s.length + 2
  outPtr_eq : x.regs rOutPtr = s.length + 3 + acc.length
  input_holds : Block.HoldsList 1 s x.mem
  out_holds : Block.HoldsList (s.length + 3) acc x.mem
  frame : ∀ a, (a < s.length + 3 ∨ s.length + 3 + acc.length ≤ a) →
    x.mem a = (Data.init s : Data 18).mem a

private theorem DecompInv.set_scratch {s acc : List ℕ} {x : Data 18} (h : DecompInv s acc x)
    (d : Fin 18) (v : ℕ)
    (h0 : rZero ≠ d := by decide) (h1 : rOne ≠ d := by decide)
    (h2 : rTwo ≠ d := by decide) (hn : rN ≠ d := by decide)
    (hb : rOutBase ≠ d := by decide) (hp : rOutPtr ≠ d := by decide) :
    DecompInv s acc (x.set d v) :=
  ⟨(Data.set_regs_of_ne h0 v).trans h.zero_eq,
   (Data.set_regs_of_ne h1 v).trans h.one_eq,
   (Data.set_regs_of_ne h2 v).trans h.two_eq,
   (Data.set_regs_of_ne hn v).trans h.n_eq,
   (Data.set_regs_of_ne hb v).trans h.outBase_eq,
   (Data.set_regs_of_ne hp v).trans h.outPtr_eq,
   h.input_holds, h.out_holds, h.frame⟩

private theorem emitCopiesCode_spec {w : ℕ} (s acc : List ℕ)
    (limitReg : Fin 18) (hlim_ne : limitReg ≠ rCnt) (hlim_ne_ptr : limitReg ≠ rOutPtr)
    (m v : ℕ) (x : Data 18) (hx : DecompInv s acc x)
    (hlim : x.regs limitReg = m) (hval : x.regs rVal = v)
    (hfit : Fits w (s.length + 3 + acc.length + m)) :
    ∃ y, ExecWithin w (emitCopiesCode limitReg) x y (5 * m + 3) ∧
      DecompInv s (acc ++ List.replicate m v) y ∧
      (∀ r : Fin 18, r ≠ rOutPtr → r ≠ rCnt → y.regs r = x.regs r) := by
  let x₀ := x.set rCnt 0
  have e₀ : ExecWithin (B := .standard) w (.op (.copy rCnt rZero)) x x₀ 1 := by
    simpa [x₀, hx.zero_eq] using
      (ExecWithin.copy (B := .standard) (w := w) (d := rCnt) (s := rZero) (x := x))
  let P : ℕ → Data 18 → Prop := fun k d =>
    k ≤ m ∧
    DecompInv s (acc ++ List.replicate k v) d ∧
    d.regs limitReg = m ∧
    d.regs rVal = v ∧
    ∀ r : Fin 18, r ≠ rOutPtr → r ≠ rCnt → d.regs r = x.regs r
  have hP0 : P (x₀.regs rCnt) x₀ := by
    have hcnt0 : x₀.regs rCnt = 0 := Data.set_regs_self x rCnt 0
    rw [hcnt0]
    refine ⟨Nat.zero_le _, by simpa using hx.set_scratch rCnt 0,
      (Data.set_regs_of_ne hlim_ne _).trans hlim,
      (Data.set_regs_of_ne (by decide) _).trans hval,
      fun r _ hrc => Data.set_regs_of_ne hrc _⟩
  have hloop := ExecWithin.loop_count (w := w) (N := m) (T := 3) (index := rCnt)
    (limit := limitReg)
    (body := ram[ *rOutPtr ← rVal; rOutPtr ← rOutPtr + rOne; rCnt ← rCnt + rOne ])
    P (fun d hd => hd.2.2.1) (by
      intro d hd hlt
      rcases hd with ⟨hk, hinv, hlimd, hvald, hregs⟩
      set k := d.regs rCnt
      have hptr : d.regs rOutPtr = s.length + 3 + (acc ++ List.replicate k v).length :=
        hinv.outPtr_eq
      have hlen_acc : (acc ++ List.replicate k v).length = acc.length + k := by simp
      have hf_ptr : Fits w (d.regs rOutPtr + 1) := hfit.of_le (by omega)
      have hf_cnt : Fits w (k + 1) := hfit.of_le (by omega)
      have hbody : ∃ z, ExecWithin w
          (ram[ *rOutPtr ← rVal; rOutPtr ← rOutPtr + rOne; rCnt ← rCnt + rOne ]) d z 3 ∧
          P (k + 1) z ∧ z.regs rCnt = k + 1 := by
        refine WP.exists_execWithin ?_
        wram_exec [hinv.one_eq, hvald, hptr, hf_ptr, hf_cnt]
        refine ⟨⟨by omega, ?_, ?_, ?_, ?_⟩, ?_⟩
        · refine ⟨by wram_simp [hinv.zero_eq], by wram_simp [hinv.one_eq],
            by wram_simp [hinv.two_eq], by wram_simp [hinv.n_eq],
            by wram_simp [hinv.outBase_eq], ?_, ?_, ?_, ?_⟩
          · wram_simp [List.length_append, List.length_replicate]
            omega
          · exact hinv.input_holds.frame fun a ha1 ha2 => by wram_simp
          · have hrep : acc ++ List.replicate (k + 1) v = (acc ++ List.replicate k v) ++ [v] := by
              rw [List.replicate_succ', List.append_assoc]
            rw [hrep]
            exact (hinv.out_holds.append_one v).frame fun _ _ _ => rfl
          · intro a ha
            simp only [List.length_append, List.length_replicate] at ha
            have hne : a ≠ s.length + 3 + (acc ++ List.replicate k v).length := by omega
            wram_simp [hne]
            exact hinv.frame a (by omega)
        · wram_simp [hlim_ne_ptr, hlim_ne, hlimd]
        · wram_simp [hvald]
        · intro r hrp hrc
          wram_simp [hrp, hrc, hregs r hrp hrc]
        · wram_simp [k]
      exact hbody) (by simp [x₀]) hP0
  obtain ⟨y, hy, hPm, _⟩ := hloop
  have hx0_cnt : x₀.regs rCnt = 0 := Data.set_regs_self x rCnt 0
  rw [hx0_cnt, Nat.sub_zero] at hy
  unfold emitCopiesCode
  exact ⟨y, (e₀.seq hy).mono (by omega), hPm.2.1, hPm.2.2.2.2⟩

private theorem scanLeadingCode_spec {w : ℕ} (s acc : List ℕ) (lo hi : ℕ)
    (hlo : 1 ≤ lo) (hlohi : lo < hi) (hhi : hi ≤ s.length + 1)
    (x : Data 18) (hx : DecompInv s acc x)
    (hx_lo : x.regs rLo = lo) (hx_hi : x.regs rHi = hi)
    (hfit : Fits w (s.length + 1)) :
    let ℓ := leadingRunLen ((s.drop (lo - 1)).take (hi - lo))
    ∃ y, ExecWithin w scanLeadingCode x y (10 * ℓ + 6) ∧
      DecompInv s acc y ∧
      y.regs rLo = lo ∧ y.regs rHi = hi ∧
      y.regs rFirst = s[lo - 1]'(by omega) ∧
      y.regs rMidLo = lo + ℓ ∧
      y.mem = x.mem := by
  intro ℓ
  set w' := (s.drop (lo - 1)).take (hi - lo)
  have hwlen : w'.length = hi - lo := length_slice_one s lo hi hlo hhi
  have hwne : w' ≠ [] := slice_ne_nil s lo hi hlo hlohi hhi
  set c := s[lo - 1]'(by omega)
  have hhead : w'.head hwne = c := by
    rw [List.head_eq_getElem_zero hwne]
    simp [w', c]
  have hmem_lo : x.mem lo = c := by
    simpa [Nat.add_sub_cancel' hlo] using hx.input_holds.get (lo - 1) (by omega)
  have hf_lo1 : Fits w (lo + 1) := hfit.of_le (by omega)
  have hinit : ∃ x₁, ExecWithin w scanLeadingInit x x₁ 3 ∧
      DecompInv s acc x₁ ∧
      x₁.regs rLo = lo ∧ x₁.regs rHi = hi ∧
      x₁.regs rFirst = c ∧ x₁.regs rMidLo = lo + 1 ∧ x₁.regs rFlag = 1 ∧
      x₁.mem = x.mem := by
    refine WP.exists_execWithin ?_
    unfold scanLeadingInit
    wram_exec [hx_lo, hmem_lo, hx.one_eq, hf_lo1]
    exact ⟨⟨by wram_simp [hx.zero_eq], by wram_simp [hx.one_eq], by wram_simp [hx.two_eq],
      by wram_simp [hx.n_eq], by wram_simp [hx.outBase_eq], by wram_simp [hx.outPtr_eq],
      hx.input_holds, hx.out_holds, hx.frame⟩,
      by wram_simp [hx_lo], by wram_simp [hx_hi], by wram_simp, by wram_simp, by wram_simp, rfl⟩
  obtain ⟨x₁, e₁, hx₁_inv, hx₁_lo, hx₁_hi, hx₁_first, hx₁_mid, hx₁_flag, hx₁_mem⟩ := hinit
  have hℓ_pos : 1 ≤ ℓ := leadingRunLen_pos hwne
  have hℓ_le : ℓ ≤ hi - lo := by rw [← hwlen]; exact leadingRunLen_le_length w'
  suffices hstep : ∀ (d : ℕ) (st : Data 18),
      lo + ℓ - st.regs rMidLo = d →
      st.regs rFlag = 1 →
      lo < st.regs rMidLo →
      st.regs rMidLo ≤ lo + ℓ →
      DecompInv s acc st →
      st.regs rLo = lo → st.regs rHi = hi → st.regs rFirst = c → st.mem = x.mem →
      ∃ y, ExecWithin w (.loop (.eq rFlag rOne) scanLeadingBody) st y (10 * d + 10) ∧
        DecompInv s acc y ∧
        y.regs rLo = lo ∧ y.regs rHi = hi ∧ y.regs rFirst = c ∧
        y.regs rMidLo = lo + ℓ ∧ y.mem = x.mem by
    obtain ⟨y, hy, hy_inv, hy_lo, hy_hi, hy_first, hy_mid, hy_mem⟩ :=
      hstep (ℓ - 1) x₁ (by rw [hx₁_mid]; omega) hx₁_flag (by omega) (by omega)
        hx₁_inv hx₁_lo hx₁_hi hx₁_first hx₁_mem
    unfold scanLeadingCode
    exact ⟨y, (e₁.seq hy).mono (by omega), hy_inv, hy_lo, hy_hi, hy_first, hy_mid, hy_mem⟩
  intro d
  induction d with
  | zero =>
    intro st hd hflag hgt hle hinv hslo hshi hsfirst hsmem
    have hmid_eq : st.regs rMidLo = lo + ℓ := by omega
    have hc_loop : (Cond.eq rFlag rOne).Holds st := by
      simp [Cond.holds_eq, hflag, hinv.one_eq]
    by_cases hlt : lo + ℓ < hi
    · have hneq : s[lo + ℓ - 1]'(by omega) ≠ c := by
        have hlt_w : ℓ < w'.length := by omega
        have hne := getElem_leadingRunLen_ne_head hwne hlt_w
        rw [hhead] at hne
        have hidx : lo - 1 + ℓ = lo + ℓ - 1 := by omega
        have h1 : w'[ℓ]'hlt_w = s[lo + ℓ - 1]'(by omega) := by simp [w', hidx]
        rwa [← h1]
      have hmem_mid : st.mem (lo + ℓ) = s[lo + ℓ - 1]'(by omega) := by
        simpa [Nat.add_sub_cancel' (by omega : 1 ≤ lo + ℓ)] using
          hinv.input_holds.get (lo + ℓ - 1) (by omega)
      have hb : ∃ st', ExecWithin w scanLeadingBody st st' 6 ∧
          DecompInv s acc st' ∧ st'.regs rLo = lo ∧ st'.regs rHi = hi ∧
          st'.regs rFirst = c ∧ st'.regs rMidLo = lo + ℓ ∧ st'.regs rFlag = 0 ∧
          st'.mem = x.mem := by
        refine WP.exists_execWithin ?_
        unfold scanLeadingBody
        wram_exec [hmid_eq, hshi, hlt, hmem_mid, hsfirst, hneq, hinv.zero_eq]
        exact ⟨⟨by wram_simp [hinv.zero_eq], by wram_simp [hinv.one_eq],
          by wram_simp [hinv.two_eq], by wram_simp [hinv.n_eq], by wram_simp [hinv.outBase_eq],
          by wram_simp [hinv.outPtr_eq], hinv.input_holds, hinv.out_holds, hinv.frame⟩,
          by wram_simp [hslo], by wram_simp [hshi], by wram_simp [hsfirst],
          by wram_simp [hmid_eq], by wram_simp, hsmem⟩
      obtain ⟨st', eb, hst'_inv, hst'_lo, hst'_hi, hst'_f, hst'_m, hst'_fl, hst'_mem⟩ := hb
      have hstop : ¬(Cond.eq rFlag rOne).Holds st' := by
        simp [Cond.holds_eq, hst'_fl, hst'_inv.one_eq]
      exact ⟨st', (ExecWithin.loop_iter hc_loop eb (ExecWithin.loop_exit hstop)).mono (by omega),
        hst'_inv, hst'_lo, hst'_hi, hst'_f, hst'_m, hst'_mem⟩
    · have hge : ¬(lo + ℓ < hi) := hlt
      have hb : ∃ st', ExecWithin w scanLeadingBody st st' 4 ∧
          DecompInv s acc st' ∧ st'.regs rLo = lo ∧ st'.regs rHi = hi ∧
          st'.regs rFirst = c ∧ st'.regs rMidLo = lo + ℓ ∧ st'.regs rFlag = 0 ∧
          st'.mem = x.mem := by
        refine WP.exists_execWithin ?_
        unfold scanLeadingBody
        wram_exec [hmid_eq, hshi, hge, hinv.zero_eq]
        exact ⟨⟨by wram_simp [hinv.zero_eq], by wram_simp [hinv.one_eq],
          by wram_simp [hinv.two_eq], by wram_simp [hinv.n_eq], by wram_simp [hinv.outBase_eq],
          by wram_simp [hinv.outPtr_eq], hinv.input_holds, hinv.out_holds, hinv.frame⟩,
          by wram_simp [hslo], by wram_simp [hshi], by wram_simp [hsfirst],
          by wram_simp [hmid_eq], by wram_simp, hsmem⟩
      obtain ⟨st', eb, hst'_inv, hst'_lo, hst'_hi, hst'_f, hst'_m, hst'_fl, hst'_mem⟩ := hb
      have hstop : ¬(Cond.eq rFlag rOne).Holds st' := by
        simp [Cond.holds_eq, hst'_fl, hst'_inv.one_eq]
      exact ⟨st', (ExecWithin.loop_iter hc_loop eb (ExecWithin.loop_exit hstop)).mono (by omega),
        hst'_inv, hst'_lo, hst'_hi, hst'_f, hst'_m, hst'_mem⟩
  | succ d' ih =>
    intro st hd hflag hgt hle hinv hslo hshi hsfirst hsmem
    set k := st.regs rMidLo
    have hk_lt_hi : k < hi := by omega
    have hkeq : s[k - 1]'(by omega) = c := by
      have hidx : k - lo < ℓ := by omega
      have h1 := getElem_eq_head_of_lt_leadingRunLen hwne hidx
      rw [hhead] at h1
      have hadd : lo - 1 + (k - lo) = k - 1 := by omega
      have h2 : w'[k - lo]'(by omega) = s[k - 1]'(by omega) := by simp [w', hadd]
      rwa [← h2]
    have hmem_k : st.mem k = c := by
      rw [← hkeq]
      simpa [Nat.add_sub_cancel' (by omega : 1 ≤ k)] using
        hinv.input_holds.get (k - 1) (by omega)
    have hf_k1 : Fits w (k + 1) := hfit.of_le (by omega)
    have hc_loop : (Cond.eq rFlag rOne).Holds st := by
      simp [Cond.holds_eq, hflag, hinv.one_eq]
    have hb : ∃ st', ExecWithin w scanLeadingBody st st' 6 ∧
        DecompInv s acc st' ∧ st'.regs rLo = lo ∧ st'.regs rHi = hi ∧
        st'.regs rFirst = c ∧ st'.regs rMidLo = k + 1 ∧ st'.regs rFlag = 1 ∧
        st'.mem = x.mem := by
      refine WP.exists_execWithin ?_
      unfold scanLeadingBody
      wram_exec [hshi, hk_lt_hi, hmem_k, hsfirst, hinv.one_eq, hf_k1]
      exact ⟨⟨by wram_simp [hinv.zero_eq], by wram_simp [hinv.one_eq],
        by wram_simp [hinv.two_eq], by wram_simp [hinv.n_eq], by wram_simp [hinv.outBase_eq],
        by wram_simp [hinv.outPtr_eq], hinv.input_holds, hinv.out_holds, hinv.frame⟩,
        by wram_simp [hslo], by wram_simp [hshi], by wram_simp [hsfirst],
        by wram_simp; omega, by wram_simp [hflag], hsmem⟩
    obtain ⟨st', eb, hst'_inv, hst'_lo, hst'_hi, hst'_f, hst'_m, hst'_fl, hst'_mem⟩ := hb
    obtain ⟨y, hy, hy_inv, hy_lo, hy_hi, hy_f, hy_m, hy_mem⟩ :=
      ih st' (by omega) hst'_fl (by omega) (by omega) hst'_inv hst'_lo hst'_hi hst'_f hst'_mem
    exact ⟨y, (ExecWithin.loop_iter hc_loop eb hy).mono (by omega),
      hy_inv, hy_lo, hy_hi, hy_f, hy_m, hy_mem⟩

private theorem scanTrailingCode_spec {w : ℕ} (s acc : List ℕ) (lo hi : ℕ)
    (hlo : 1 ≤ lo) (hlohi : lo < hi) (hhi : hi ≤ s.length + 1)
    (x : Data 18) (hx : DecompInv s acc x)
    (hx_lo : x.regs rLo = lo) (hx_hi : x.regs rHi = hi)
    (hfit : Fits w (s.length + 1)) :
    let b := trailingRunLen ((s.drop (lo - 1)).take (hi - lo))
    ∃ y, ExecWithin w scanTrailingCode x y (12 * b + 6) ∧
      DecompInv s acc y ∧
      y.regs rLo = lo ∧ y.regs rHi = hi ∧
      y.regs rFirst = x.regs rFirst ∧ y.regs rMidLo = x.regs rMidLo ∧
      y.regs rLenL = x.regs rLenL ∧
      y.regs rLast = s[hi - 2]'(by omega) ∧
      y.regs rMidHi = hi - b ∧
      y.mem = x.mem := by
  intro b
  set w' := (s.drop (lo - 1)).take (hi - lo)
  have hwlen : w'.length = hi - lo := length_slice_one s lo hi hlo hhi
  have hwne : w' ≠ [] := slice_ne_nil s lo hi hlo hlohi hhi
  set c := s[hi - 2]'(by omega)
  have hlast : w'.getLast hwne = c := by
    rw [List.getLast_eq_getElem]
    have hidx : lo - 1 + (hi - lo - 1) = hi - 2 := by omega
    simp [w', hwlen, hidx, c]
  have hmem_hi : x.mem (hi - 1) = c := by
    simpa [show 1 + (hi - 2) = hi - 1 by omega] using hx.input_holds.get (hi - 2) (by omega)
  have hf_hi1 : Fits w (hi - 1) := hfit.of_le (by omega)
  have hinit : ∃ x₁, ExecWithin w scanTrailingInit x x₁ 3 ∧
      DecompInv s acc x₁ ∧
      x₁.regs rLo = lo ∧ x₁.regs rHi = hi ∧
      x₁.regs rFirst = x.regs rFirst ∧ x₁.regs rMidLo = x.regs rMidLo ∧
      x₁.regs rLenL = x.regs rLenL ∧
      x₁.regs rLast = c ∧ x₁.regs rMidHi = hi - 1 ∧ x₁.regs rFlag = 1 ∧
      x₁.mem = x.mem := by
    refine WP.exists_execWithin ?_
    unfold scanTrailingInit
    wram_exec [hx_hi, hx.one_eq, hf_hi1, hmem_hi]
    exact ⟨⟨by wram_simp [hx.zero_eq], by wram_simp [hx.one_eq], by wram_simp [hx.two_eq],
      by wram_simp [hx.n_eq], by wram_simp [hx.outBase_eq], by wram_simp [hx.outPtr_eq],
      hx.input_holds, hx.out_holds, hx.frame⟩,
      by wram_simp [hx_lo], by wram_simp [hx_hi], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, rfl⟩
  obtain ⟨x₁, e₁, hx₁_inv, hx₁_lo, hx₁_hi, hx₁_f, hx₁_ml, hx₁_ll, hx₁_last, hx₁_mh, hx₁_fl,
    hx₁_mem⟩ := hinit
  have hb_pos : 1 ≤ b := trailingRunLen_pos hwne
  have hbw : trailingRunLen w' = b := rfl
  have hb_le : b ≤ hi - lo := by rw [← hwlen]; exact trailingRunLen_le_length w'
  suffices hstep : ∀ (d : ℕ) (st : Data 18),
      st.regs rMidHi - (hi - b) = d →
      st.regs rFlag = 1 →
      hi - b ≤ st.regs rMidHi →
      st.regs rMidHi < hi →
      DecompInv s acc st →
      st.regs rLo = lo → st.regs rHi = hi →
      st.regs rFirst = x.regs rFirst → st.regs rMidLo = x.regs rMidLo →
      st.regs rLenL = x.regs rLenL → st.regs rLast = c → st.mem = x.mem →
      ∃ y, ExecWithin w (.loop (.eq rFlag rOne) scanTrailingBody) st y (12 * d + 12) ∧
        DecompInv s acc y ∧
        y.regs rLo = lo ∧ y.regs rHi = hi ∧
        y.regs rFirst = x.regs rFirst ∧ y.regs rMidLo = x.regs rMidLo ∧
        y.regs rLenL = x.regs rLenL ∧
        y.regs rLast = c ∧ y.regs rMidHi = hi - b ∧ y.mem = x.mem by
    obtain ⟨y, hy, hy_inv, hy_lo, hy_hi, hy_f, hy_ml, hy_ll, hy_last, hy_mh, hy_mem⟩ :=
      hstep (b - 1) x₁ (by rw [hx₁_mh]; omega) hx₁_fl (by omega) (by omega)
        hx₁_inv hx₁_lo hx₁_hi hx₁_f hx₁_ml hx₁_ll hx₁_last hx₁_mem
    unfold scanTrailingCode
    exact ⟨y, (e₁.seq hy).mono (by omega), hy_inv, hy_lo, hy_hi, hy_f, hy_ml, hy_ll,
      hy_last, hy_mh, hy_mem⟩
  intro d
  induction d with
  | zero =>
    intro st hd hflag hge hlt_hi hinv hslo hshi hsf hsml hsll hslast hsmem
    have hmh_eq : st.regs rMidHi = hi - b := by omega
    have hc_loop : (Cond.eq rFlag rOne).Holds st := by
      simp [Cond.holds_eq, hflag, hinv.one_eq]
    by_cases hlt : lo < hi - b
    · have hneq : s[hi - b - 2]'(by omega) ≠ c := by
        have hne := getElem_sub_trailingRunLen_sub_one_ne_getLast hwne (by omega)
        rw [hlast] at hne
        have hidx1 : w'.length - trailingRunLen w' - 1 = hi - lo - b - 1 := by omega
        have hidx2 : lo - 1 + (hi - lo - b - 1) = hi - b - 2 := by omega
        have h1 : w'[w'.length - trailingRunLen w' - 1]'(by omega) = s[hi - b - 2]'(by omega) := by
          simp only [hidx1]
          simp [w', hidx2]
        rwa [← h1]
      have hf_prev : Fits w (hi - b - 1) := hfit.of_le (by omega)
      have hmem_prev : st.mem (hi - b - 1) = s[hi - b - 2]'(by omega) := by
        simpa [show 1 + (hi - b - 2) = hi - b - 1 by omega] using
          hinv.input_holds.get (hi - b - 2) (by omega)
      have hb' : ∃ st', ExecWithin w scanTrailingBody st st' 7 ∧
          DecompInv s acc st' ∧ st'.regs rLo = lo ∧ st'.regs rHi = hi ∧
          st'.regs rFirst = x.regs rFirst ∧ st'.regs rMidLo = x.regs rMidLo ∧
          st'.regs rLenL = x.regs rLenL ∧
          st'.regs rLast = c ∧ st'.regs rMidHi = hi - b ∧ st'.regs rFlag = 0 ∧
          st'.mem = x.mem := by
        refine WP.exists_execWithin ?_
        unfold scanTrailingBody
        wram_exec [hslo, hmh_eq, hlt, hinv.one_eq, hf_prev, hmem_prev, hslast, hneq, hinv.zero_eq]
        exact ⟨⟨by wram_simp [hinv.zero_eq], by wram_simp [hinv.one_eq],
          by wram_simp [hinv.two_eq], by wram_simp [hinv.n_eq], by wram_simp [hinv.outBase_eq],
          by wram_simp [hinv.outPtr_eq], hinv.input_holds, hinv.out_holds, hinv.frame⟩,
          by wram_simp [hslo], by wram_simp [hshi], by wram_simp [hsf], by wram_simp [hsml],
          by wram_simp [hsll], by wram_simp [hslast], by wram_simp [hmh_eq], by wram_simp, hsmem⟩
      obtain ⟨st', eb, hst'_inv, h1, h2, h3, h4, h5, h6, h7, hfl, hmem'⟩ := hb'
      have hstop : ¬(Cond.eq rFlag rOne).Holds st' := by
        simp [Cond.holds_eq, hfl, hst'_inv.one_eq]
      exact ⟨st', (ExecWithin.loop_iter hc_loop eb (ExecWithin.loop_exit hstop)).mono (by omega),
        hst'_inv, h1, h2, h3, h4, h5, h6, h7, hmem'⟩
    · have hge' : ¬(lo < hi - b) := hlt
      have hb' : ∃ st', ExecWithin w scanTrailingBody st st' 4 ∧
          DecompInv s acc st' ∧ st'.regs rLo = lo ∧ st'.regs rHi = hi ∧
          st'.regs rFirst = x.regs rFirst ∧ st'.regs rMidLo = x.regs rMidLo ∧
          st'.regs rLenL = x.regs rLenL ∧
          st'.regs rLast = c ∧ st'.regs rMidHi = hi - b ∧ st'.regs rFlag = 0 ∧
          st'.mem = x.mem := by
        refine WP.exists_execWithin ?_
        unfold scanTrailingBody
        wram_exec [hslo, hmh_eq, hge', hinv.zero_eq]
        exact ⟨⟨by wram_simp [hinv.zero_eq], by wram_simp [hinv.one_eq],
          by wram_simp [hinv.two_eq], by wram_simp [hinv.n_eq], by wram_simp [hinv.outBase_eq],
          by wram_simp [hinv.outPtr_eq], hinv.input_holds, hinv.out_holds, hinv.frame⟩,
          by wram_simp [hslo], by wram_simp [hshi], by wram_simp [hsf], by wram_simp [hsml],
          by wram_simp [hsll], by wram_simp [hslast], by wram_simp [hmh_eq], by wram_simp, hsmem⟩
      obtain ⟨st', eb, hst'_inv, h1, h2, h3, h4, h5, h6, h7, hfl, hmem'⟩ := hb'
      have hstop : ¬(Cond.eq rFlag rOne).Holds st' := by
        simp [Cond.holds_eq, hfl, hst'_inv.one_eq]
      exact ⟨st', (ExecWithin.loop_iter hc_loop eb (ExecWithin.loop_exit hstop)).mono (by omega),
        hst'_inv, h1, h2, h3, h4, h5, h6, h7, hmem'⟩
  | succ d' ih =>
    intro st hd hflag hge hlt_hi hinv hslo hshi hsf hsml hsll hslast hsmem
    set k := st.regs rMidHi
    have hlo_lt_k : lo < k := by omega
    have hkeq : s[k - 2]'(by omega) = c := by
      have h1 := getElem_eq_getLast_of_ge_sub_trailingRunLen hwne
        (i := k - 1 - lo) (by omega) (by omega)
      rw [hlast] at h1
      have hadd : lo - 1 + (k - 1 - lo) = k - 2 := by omega
      have h2 : w'[k - 1 - lo]'(by omega) = s[k - 2]'(by omega) := by simp [w', hadd]
      rwa [← h2]
    have hf_prev : Fits w (k - 1) := hfit.of_le (by omega)
    have hmem_prev : st.mem (k - 1) = c := by
      rw [← hkeq]
      simpa [show 1 + (k - 2) = k - 1 by omega] using hinv.input_holds.get (k - 2) (by omega)
    have hc_loop : (Cond.eq rFlag rOne).Holds st := by
      simp [Cond.holds_eq, hflag, hinv.one_eq]
    have hb' : ∃ st', ExecWithin w scanTrailingBody st st' 7 ∧
        DecompInv s acc st' ∧ st'.regs rLo = lo ∧ st'.regs rHi = hi ∧
        st'.regs rFirst = x.regs rFirst ∧ st'.regs rMidLo = x.regs rMidLo ∧
        st'.regs rLenL = x.regs rLenL ∧
        st'.regs rLast = c ∧ st'.regs rMidHi = k - 1 ∧ st'.regs rFlag = 1 ∧
        st'.mem = x.mem := by
      refine WP.exists_execWithin ?_
      unfold scanTrailingBody
      wram_exec [hslo, hlo_lt_k, hinv.one_eq, hf_prev, hmem_prev, hslast]
      exact ⟨⟨by wram_simp [hinv.zero_eq], by wram_simp [hinv.one_eq],
        by wram_simp [hinv.two_eq], by wram_simp [hinv.n_eq], by wram_simp [hinv.outBase_eq],
        by wram_simp [hinv.outPtr_eq], hinv.input_holds, hinv.out_holds, hinv.frame⟩,
        by wram_simp [hslo], by wram_simp [hshi], by wram_simp [hsf], by wram_simp [hsml],
        by wram_simp [hsll], by wram_simp [hslast], by wram_simp; omega,
        by wram_simp [hflag], hsmem⟩
    obtain ⟨st', eb, hst'_inv, h1, h2, h3, h4, h5, h6, h7, hfl, hmem'⟩ := hb'
    obtain ⟨y, hy, hy_inv, y1, y2, y3, y4, y5, y6, y7, ymem⟩ :=
      ih st' (by omega) hfl (by omega) (by omega) hst'_inv h1 h2 h3 h4 h5 h6 hmem'
    exact ⟨y, (ExecWithin.loop_iter hc_loop eb hy).mono (by omega),
      hy_inv, y1, y2, y3, y4, y5, y6, y7, ymem⟩

private theorem peelSingleBranch_spec {w : ℕ} (s acc : List ℕ) (lo hi ℓ : ℕ)
    (hlo : 1 ≤ lo) (hlohi : lo < hi) (hhi : hi ≤ s.length + 1) (hℓ : ℓ = hi - lo)
    (hacc : acc.length + 3 * (hi - lo) ≤ 3 * s.length + 4)
    (x : Data 18) (hx : DecompInv s acc x)
    (hx_hi : x.regs rHi = hi) (hx_first : x.regs rFirst = s[lo - 1]'(by omega))
    (hx_ll : x.regs rLenL = ℓ)
    (hfit_addr : Fits w (4 * s.length + 8)) (hfirst_fit : Fits w (s[lo - 1]'(by omega) + 2)) :
    ∃ y, ExecWithin w peelSingleBranch x y (5 * ℓ + 9) ∧
      DecompInv s (acc ++ [ℓ, 0] ++ List.replicate ℓ (s[lo - 1]'(by omega) + 2)) y ∧
      y.regs rLo = hi ∧ y.regs rHi = hi := by
  have hf_p1 : Fits w (s.length + 3 + acc.length + 1) := hfit_addr.of_le (by omega)
  have hf_p2 : Fits w (s.length + 3 + acc.length + 2) := hfit_addr.of_le (by omega)
  have hhdr : ∃ x₁, ExecWithin w peelSingleHdr x x₁ 5 ∧
      DecompInv s (acc ++ [ℓ, 0]) x₁ ∧
      x₁.regs rLenL = ℓ ∧ x₁.regs rVal = s[lo - 1]'(by omega) + 2 ∧ x₁.regs rHi = hi := by
    refine WP.exists_execWithin ?_
    unfold peelSingleHdr
    wram_exec [hx_ll, hx.outPtr_eq, hx.one_eq, hx.zero_eq, hx_first, hx.two_eq,
      hf_p1, hf_p2, hfirst_fit]
    refine ⟨⟨by wram_simp [hx.zero_eq], by wram_simp [hx.one_eq], by wram_simp [hx.two_eq],
      by wram_simp [hx.n_eq], by wram_simp [hx.outBase_eq],
      by wram_simp [List.length_append, List.length_cons, List.length_nil]; omega,
      hx.input_holds.frame fun a ha1 ha2 => by wram_simp, ?_, ?_⟩,
      by wram_simp [hx_ll], by wram_simp, by wram_simp [hx_hi]⟩
    · have hrep2 : acc ++ [ℓ, 0] = (acc ++ [ℓ]) ++ [0] := by simp
      rw [hrep2]
      have h2 := (hx.out_holds.append_one ℓ).append_one 0
      exact h2.frame fun a ha1 ha2 => by
        simp only [List.length_append, List.length_singleton]
        rfl
    · intro a ha
      simp only [List.length_append, List.length_cons, List.length_nil] at ha
      have hne1 : a ≠ s.length + 3 + acc.length := by omega
      have hne2 : a ≠ s.length + 3 + acc.length + 1 := by omega
      wram_simp [hne1, hne2]
      exact hx.frame a (by omega)
  obtain ⟨x₁, e₁, hx₁_inv, hx₁_ll, hx₁_val, hx₁_hi⟩ := hhdr
  obtain ⟨x₂, e₂, hx₂_inv, hx₂_regs⟩ :=
    emitCopiesCode_spec s (acc ++ [ℓ, 0]) rLenL (by decide) (by decide)
      ℓ (s[lo - 1]'(by omega) + 2) x₁ hx₁_inv hx₁_ll hx₁_val (hfit_addr.of_le (by simp; omega))
  have hx₂_hi : x₂.regs rHi = hi := (hx₂_regs rHi (by decide) (by decide)).trans hx₁_hi
  let x₃ := x₂.set rLo hi
  have e₃ : ExecWithin (B := .standard) w (.op (.copy rLo rHi)) x₂ x₃ 1 := by
    simpa [x₃, hx₂_hi] using
      (ExecWithin.copy (B := .standard) (w := w) (d := rLo) (s := rHi) (x := x₂))
  unfold peelSingleBranch
  exact ⟨x₃, (e₁.seq (e₂.seq e₃)).mono (by omega), hx₂_inv.set_scratch rLo hi,
    Data.set_regs_self x₂ rLo hi, (Data.set_regs_of_ne (by decide) _).trans hx₂_hi⟩

private theorem peelMultiHdr_spec {w : ℕ} (s acc : List ℕ) (lo hi ℓ b : ℕ)
    (hlo : 1 ≤ lo) (hhi : hi ≤ s.length + 1) (hℓ_pos : 1 ≤ ℓ) (hb_pos : 1 ≤ b)
    (hsum : ℓ + b ≤ hi - lo)
    (hacc : acc.length + 3 * (hi - lo) ≤ 3 * s.length + 4)
    (x : Data 18) (hx : DecompInv s acc x)
    (hx_hi : x.regs rHi = hi) (hx_first : x.regs rFirst = s[lo - 1]'(by omega))
    (hx_last : x.regs rLast = s[hi - 2]'(by omega))
    (hx_ml : x.regs rMidLo = lo + ℓ) (hx_mh : x.regs rMidHi = hi - b)
    (hx_ll : x.regs rLenL = ℓ)
    (hfit_addr : Fits w (4 * s.length + 8)) (hfirst_fit : Fits w (s[lo - 1]'(by omega) + 2)) :
    let sp := if lo + ℓ < hi - b then ℓ else 0
    ∃ y, ExecWithin w peelMultiHdr x y 9 ∧
      DecompInv s (acc ++ [ℓ + b, sp]) y ∧
      y.regs rLenL = ℓ ∧ y.regs rLenR = b ∧
      y.regs rMidLo = lo + ℓ ∧ y.regs rMidHi = hi - b ∧
      y.regs rLast = s[hi - 2]'(by omega) ∧ y.regs rVal = s[lo - 1]'(by omega) + 2 := by
  intro sp
  have hf_b : Fits w b := hfit_addr.of_le (by omega)
  have hf_tot : Fits w (ℓ + b) := hfit_addr.of_le (by omega)
  have hf_p1 : Fits w (s.length + 3 + acc.length + 1) := hfit_addr.of_le (by omega)
  have hf_p2 : Fits w (s.length + 3 + acc.length + 2) := hfit_addr.of_le (by omega)
  have hsub_b : hi - (hi - b) = b := by omega
  refine WP.exists_execWithin ?_
  unfold peelMultiHdr
  wram_exec [hx_hi, hx_mh, hsub_b, hx_ll, hx.outPtr_eq, hx.one_eq, hx.zero_eq,
    hx_ml, hx_first, hx.two_eq, hf_b, hf_tot, hf_p1, hf_p2, hfirst_fit]
  · have hsp : sp = ℓ := by simp [sp, hc]
    rw [hsp]
    refine ⟨⟨by wram_simp [hx.zero_eq], by wram_simp [hx.one_eq], by wram_simp [hx.two_eq],
      by wram_simp [hx.n_eq], by wram_simp [hx.outBase_eq],
      by wram_simp [List.length_append, List.length_cons, List.length_nil]; omega,
      hx.input_holds.frame fun a ha1 ha2 => by wram_simp, ?_, ?_⟩,
      by wram_simp [hx_ll], by wram_simp, by wram_simp [hx_ml], by wram_simp [hx_mh],
      by wram_simp [hx_last], by wram_simp⟩
    · have hrep2 : acc ++ [ℓ + b, ℓ] = (acc ++ [ℓ + b]) ++ [ℓ] := by simp
      rw [hrep2]
      exact ((hx.out_holds.append_one (ℓ + b)).append_one ℓ).frame fun _ _ _ => by
        simp only [List.length_append, List.length_singleton]
        rfl
    · intro a ha
      simp only [List.length_append, List.length_cons, List.length_nil] at ha
      have hne1 : a ≠ s.length + 3 + acc.length := by omega
      have hne2 : a ≠ s.length + 3 + acc.length + 1 := by omega
      wram_simp [hne1, hne2]
      exact hx.frame a (by omega)
  · have hsp : sp = 0 := by simp [sp, hc]
    rw [hsp]
    refine ⟨⟨by wram_simp [hx.zero_eq], by wram_simp [hx.one_eq], by wram_simp [hx.two_eq],
      by wram_simp [hx.n_eq], by wram_simp [hx.outBase_eq],
      by wram_simp [List.length_append, List.length_cons, List.length_nil]; omega,
      hx.input_holds.frame fun a ha1 ha2 => by wram_simp, ?_, ?_⟩,
      by wram_simp [hx_ll], by wram_simp, by wram_simp [hx_ml], by wram_simp [hx_mh],
      by wram_simp [hx_last], by wram_simp⟩
    · have hrep2 : acc ++ [ℓ + b, 0] = (acc ++ [ℓ + b]) ++ [0] := by simp
      rw [hrep2]
      exact ((hx.out_holds.append_one (ℓ + b)).append_one 0).frame fun _ _ _ => by
        simp only [List.length_append, List.length_singleton]
        rfl
    · intro a ha
      simp only [List.length_append, List.length_cons, List.length_nil] at ha
      have hne1 : a ≠ s.length + 3 + acc.length := by omega
      have hne2 : a ≠ s.length + 3 + acc.length + 1 := by omega
      wram_simp [hne1, hne2]
      exact hx.frame a (by omega)

private theorem peelMultiBranch_spec {w : ℕ} (s acc : List ℕ) (lo hi ℓ : ℕ)
    (hlo : 1 ≤ lo) (hlohi : lo < hi) (hhi : hi ≤ s.length + 1)
    (hℓ_pos : 1 ≤ ℓ) (hℓ_lt : lo + ℓ < hi)
    (hacc : acc.length + 3 * (hi - lo) ≤ 3 * s.length + 4)
    (x : Data 18) (hx : DecompInv s acc x)
    (hx_lo : x.regs rLo = lo) (hx_hi : x.regs rHi = hi)
    (hx_first : x.regs rFirst = s[lo - 1]'(by omega))
    (hx_ml : x.regs rMidLo = lo + ℓ) (hx_ll : x.regs rLenL = ℓ)
    (hℓ_eq : ℓ = leadingRunLen ((s.drop (lo - 1)).take (hi - lo)))
    (hfit_addr : Fits w (4 * s.length + 8)) (hfit_sym : ∀ a ∈ s, Fits w (a + 2)) :
    let b := trailingRunLen ((s.drop (lo - 1)).take (hi - lo))
    let sp := if lo + ℓ < hi - b then ℓ else 0
    ∃ y, ExecWithin w peelMultiBranch x y (5 * ℓ + 17 * b + 24) ∧
      DecompInv s (((acc ++ [ℓ + b, sp]) ++ List.replicate ℓ (s[lo - 1]'(by omega) + 2)) ++
        List.replicate b (s[hi - 2]'(by omega) + 2)) y ∧
      y.regs rLo = lo + ℓ ∧ y.regs rHi = hi - b := by
  intro b sp
  set slice := (s.drop (lo - 1)).take (hi - lo)
  have hslice_len : slice.length = hi - lo := length_slice_one s lo hi hlo hhi
  have hslice_ne : slice ≠ [] := slice_ne_nil s lo hi hlo hlohi hhi
  have hb_pos : 1 ≤ b := trailingRunLen_pos hslice_ne
  have hsum_le : ℓ + b ≤ hi - lo := by
    rw [← hslice_len, hℓ_eq]
    exact leadingRunLen_add_trailingRunLen_le (by rw [hslice_len, ← hℓ_eq]; omega)
  have hfirst_fit : Fits w (s[lo - 1]'(by omega) + 2) := hfit_sym _ (List.getElem_mem _)
  have hlast_fit : Fits w (s[hi - 2]'(by omega) + 2) := hfit_sym _ (List.getElem_mem _)
  obtain ⟨x₁, e₁, hx₁_inv, hx₁_lo, hx₁_hi, hx₁_f, hx₁_ml, hx₁_ll, hx₁_last, hx₁_mh, _⟩ :=
    scanTrailingCode_spec s acc lo hi hlo hlohi hhi x hx hx_lo hx_hi (hfit_addr.of_le (by omega))
  rw [hx_first] at hx₁_f
  rw [hx_ml] at hx₁_ml
  rw [hx_ll] at hx₁_ll
  obtain ⟨x₂, e₂, hx₂_inv, hx₂_ll, hx₂_lr, hx₂_ml, hx₂_mh, hx₂_last, hx₂_val⟩ :=
    peelMultiHdr_spec s acc lo hi ℓ b hlo hhi hℓ_pos hb_pos hsum_le hacc x₁ hx₁_inv
      hx₁_hi hx₁_f hx₁_last hx₁_ml hx₁_mh hx₁_ll hfit_addr hfirst_fit
  obtain ⟨x₃, e₃, hx₃_inv, hx₃_regs⟩ :=
    emitCopiesCode_spec s (acc ++ [ℓ + b, sp]) rLenL (by decide) (by decide)
      ℓ (s[lo - 1]'(by omega) + 2) x₂ hx₂_inv hx₂_ll hx₂_val (hfit_addr.of_le (by simp; omega))
  have hx₃_lr : x₃.regs rLenR = b := (hx₃_regs rLenR (by decide) (by decide)).trans hx₂_lr
  have hx₃_ml : x₃.regs rMidLo = lo + ℓ := (hx₃_regs rMidLo (by decide) (by decide)).trans hx₂_ml
  have hx₃_mh : x₃.regs rMidHi = hi - b := (hx₃_regs rMidHi (by decide) (by decide)).trans hx₂_mh
  have hx₃_last : x₃.regs rLast = s[hi - 2]'(by omega) :=
    (hx₃_regs rLast (by decide) (by decide)).trans hx₂_last
  let x₃' := x₃.set rVal (s[hi - 2]'(by omega) + 2)
  have e₃' : ExecWithin (B := .standard) w (.op (.bin .add rVal rLast rTwo)) x₃ x₃' 1 := by
    simpa [x₃', BinOp.eval, hx₃_last, hx₃_inv.two_eq] using
      (ExecWithin.bin (w := w) (f := .add) (d := rVal) (i := rLast) (j := rTwo) (x := x₃)
        (by simpa [BinOp.eval, hx₃_last, hx₃_inv.two_eq] using hlast_fit))
  obtain ⟨x₄, e₄, hx₄_inv, hx₄_regs⟩ :=
    emitCopiesCode_spec s _ rLenR (by decide) (by decide)
      b (s[hi - 2]'(by omega) + 2) x₃' (hx₃_inv.set_scratch rVal _)
      ((Data.set_regs_of_ne (by decide) _).trans hx₃_lr) (Data.set_regs_self x₃ rVal _)
      (hfit_addr.of_le (by simp; omega))
  have hx₄_ml : x₄.regs rMidLo = lo + ℓ :=
    (hx₄_regs rMidLo (by decide) (by decide)).trans
      ((Data.set_regs_of_ne (by decide) _).trans hx₃_ml)
  have hx₄_mh : x₄.regs rMidHi = hi - b :=
    (hx₄_regs rMidHi (by decide) (by decide)).trans
      ((Data.set_regs_of_ne (by decide) _).trans hx₃_mh)
  have hupd : ∃ x₅, ExecWithin w peelMultiUpdate x₄ x₅ 2 ∧
      DecompInv s (((acc ++ [ℓ + b, sp]) ++ List.replicate ℓ (s[lo - 1]'(by omega) + 2)) ++
        List.replicate b (s[hi - 2]'(by omega) + 2)) x₅ ∧
      x₅.regs rLo = lo + ℓ ∧ x₅.regs rHi = hi - b := by
    refine WP.exists_execWithin ?_
    unfold peelMultiUpdate
    wram_exec [hx₄_ml, hx₄_mh]
    exact ⟨⟨by wram_simp [hx₄_inv.zero_eq], by wram_simp [hx₄_inv.one_eq],
      by wram_simp [hx₄_inv.two_eq], by wram_simp [hx₄_inv.n_eq],
      by wram_simp [hx₄_inv.outBase_eq], by wram_simp [hx₄_inv.outPtr_eq],
      hx₄_inv.input_holds, hx₄_inv.out_holds, hx₄_inv.frame⟩,
      by wram_simp, by wram_simp⟩
  obtain ⟨x₅, e₅, hx₅_inv, hx₅_lo, hx₅_hi⟩ := hupd
  unfold peelMultiBranch
  exact ⟨x₅, (e₁.seq (e₂.seq (e₃.seq (e₃'.seq (e₄.seq e₅))))).mono (by omega),
    hx₅_inv, hx₅_lo, hx₅_hi⟩

private theorem peelLoop_spec {w : ℕ} (s : List ℕ)
    (hfit_addr : Fits w (4 * s.length + 8)) (hfit_sym : ∀ a ∈ s, Fits w (a + 2)) :
    ∀ (span : ℕ) (lo hi : ℕ) (acc : List ℕ) (x : Data 18),
      hi - lo = span →
      1 ≤ lo → lo ≤ hi → hi ≤ s.length + 1 →
      acc.length + 3 * span ≤ 3 * s.length + 4 →
      DecompInv s acc x →
      x.regs rLo = lo → x.regs rHi = hi →
      ∃ y, ExecWithin w (.loop (.lt rLo rHi) peelStepCode) x y (60 * span + 2) ∧
        DecompInv s
          (acc ++ encodeTokens (peel (((s.drop (lo - 1)).take span).map SentinelChar.sym))) y := by
  have hinj : Function.Injective (SentinelChar.sym : ℕ → SentinelChar ℕ) :=
    fun _ _ h => SentinelChar.sym.inj h
  intro span
  induction span using Nat.strong_induction_on with
  | ind span ih =>
    intro lo hi acc x hspan hlo hlohi hhi hacc hinv hx_lo hx_hi
    by_cases hlt : lo < hi
    · set seg := (s.drop (lo - 1)).take span
      have hseg_eq : (s.drop (lo - 1)).take (hi - lo) = seg := by rw [hspan]
      have hseg_len : seg.length = span := by
        rw [← hseg_eq, length_slice_one s lo hi hlo hhi, hspan]
      have hseg_ne : seg ≠ [] := by
        rw [← hseg_eq]; exact slice_ne_nil s lo hi hlo hlt hhi
      have hseg_m_ne : seg.map SentinelChar.sym ≠ [] := by simpa using hseg_ne
      set ℓ := leadingRunLen seg
      have hℓ_pos : 1 ≤ ℓ := leadingRunLen_pos hseg_ne
      have hℓ_le : ℓ ≤ span := by rw [← hseg_len]; exact leadingRunLen_le_length seg
      have hℓ_map : leadingRunLen (seg.map SentinelChar.sym) = ℓ :=
        leadingRunLen_map_injective hinj seg
      obtain ⟨x₁, e₁, hx₁_inv, hx₁_lo, hx₁_hi, hx₁_first, hx₁_ml, _⟩ :=
        scanLeadingCode_spec s acc lo hi hlo hlt hhi x hinv hx_lo hx_hi (hfit_addr.of_le (by omega))
      rw [hseg_eq] at hx₁_ml e₁
      have hf_ℓ : Fits w ℓ := hfit_addr.of_le (by omega)
      let x₁' := x₁.set rLenL ℓ
      have e_len : ExecWithin (B := .standard) w (.op (.bin .sub rLenL rMidLo rLo)) x₁ x₁' 1 := by
        simpa [x₁', BinOp.eval, hx₁_ml, hx₁_lo] using
          (ExecWithin.bin (w := w) (f := .sub) (d := rLenL) (i := rMidLo) (j := rLo) (x := x₁)
            (by simpa [BinOp.eval, hx₁_ml, hx₁_lo] using hf_ℓ))
      have hx₁'_inv : DecompInv s acc x₁' := hx₁_inv.set_scratch rLenL ℓ
      have hx₁'_lo : x₁'.regs rLo = lo := (Data.set_regs_of_ne (by decide) _).trans hx₁_lo
      have hx₁'_hi : x₁'.regs rHi = hi := (Data.set_regs_of_ne (by decide) _).trans hx₁_hi
      have hx₁'_first : x₁'.regs rFirst = s[lo - 1]'(by omega) :=
        (Data.set_regs_of_ne (by decide) _).trans hx₁_first
      have hx₁'_ml : x₁'.regs rMidLo = lo + ℓ := (Data.set_regs_of_ne (by decide) _).trans hx₁_ml
      have hx₁'_ll : x₁'.regs rLenL = ℓ := Data.set_regs_self x₁ rLenL ℓ
      have hc_loop : (Cond.lt rLo rHi).Holds x := by simp [Cond.holds_lt, hx_lo, hx_hi, hlt]
      have hhead_seg : seg.head hseg_ne = s[lo - 1]'(by omega) := by
        rw [List.head_eq_getElem_zero hseg_ne]
        simp [← hseg_eq]
      by_cases hsingle : lo + ℓ = hi
      · obtain ⟨x₂, e₂, hx₂_inv, hx₂_lo, hx₂_hi⟩ :=
          peelSingleBranch_spec s acc lo hi ℓ hlo hlt hhi (by omega) (by omega) x₁' hx₁'_inv
            hx₁'_hi hx₁'_first hx₁'_ll hfit_addr (hfit_sym _ (List.getElem_mem _))
        have hcond : (Cond.eq rMidLo rHi).Holds x₁' := by
          simp [Cond.holds_eq, hx₁'_ml, hx₁'_hi, hsingle]
        have hstep : ExecWithin w peelStepCode x x₂ (15 * ℓ + 17) := by
          unfold peelStepCode
          exact (e₁.seq (e_len.seq (ExecWithin.branch_pos hcond e₂))).mono (by omega)
        have hstop : ¬(Cond.lt rLo rHi).Holds x₂ := by simp [Cond.holds_lt, hx₂_lo, hx₂_hi]
        have hℓ_eq : ℓ = seg.length := by omega
        have hrep : seg = List.replicate ℓ (s[lo - 1]'(by omega)) := by
          rw [← hhead_seg, show ℓ = seg.length from hℓ_eq]
          exact eq_replicate_of_leadingRunLen_eq_length hseg_ne hℓ_eq
        have henc : encodeTokens (peel (seg.map SentinelChar.sym)) =
            [ℓ, 0] ++ List.replicate ℓ (s[lo - 1]'(by omega) + 2) := by
          rw [peel_of_leadingRunLen_eq hseg_m_ne (by simp [hℓ_map, hℓ_eq]),
            encodeTokens_cons, encodeTokens_nil, List.append_nil, encodeToken, hrep]
          simp [encodeSymbol]
        rw [List.append_assoc, ← henc] at hx₂_inv
        exact ⟨x₂, (ExecWithin.loop_iter hc_loop hstep (ExecWithin.loop_exit hstop)).mono
          (by omega), hx₂_inv⟩
      · have hℓ_lt_hi : lo + ℓ < hi := by omega
        set b := trailingRunLen seg
        have hb_pos : 1 ≤ b := trailingRunLen_pos hseg_ne
        have hb_map : trailingRunLen (seg.map SentinelChar.sym) = b :=
          trailingRunLen_map_injective hinj seg
        have hℓ_lt_len : ℓ < seg.length := by omega
        have hsum_le : ℓ + b ≤ span := by
          rw [← hseg_len]; exact leadingRunLen_add_trailingRunLen_le hℓ_lt_len
        obtain ⟨x₂, e₂, hx₂_inv, hx₂_lo, hx₂_hi⟩ :=
          peelMultiBranch_spec s acc lo hi ℓ hlo hlt hhi hℓ_pos hℓ_lt_hi (by omega)
            x₁' hx₁'_inv hx₁'_lo hx₁'_hi hx₁'_first hx₁'_ml hx₁'_ll (by rw [hseg_eq])
            hfit_addr hfit_sym
        simp only [hseg_eq] at e₂ hx₂_inv hx₂_hi
        have hcond : ¬(Cond.eq rMidLo rHi).Holds x₁' := by
          simp [Cond.holds_eq, hx₁'_ml, hx₁'_hi, hsingle]
        have hstep : ExecWithin w peelStepCode x x₂ (15 * ℓ + 17 * b + 33) := by
          unfold peelStepCode
          exact (e₁.seq (e_len.seq (ExecWithin.branch_neg hcond e₂))).mono (by omega)
        set sp := if lo + ℓ < hi - b then ℓ else 0
        set acc' := ((acc ++ [ℓ + b, sp]) ++ List.replicate ℓ (s[lo - 1]'(by omega) + 2)) ++
          List.replicate b (s[hi - 2]'(by omega) + 2)
        have hacc'_len : acc'.length = acc.length + 2 + ℓ + b := by
          simp only [acc', List.length_append, List.length_cons, List.length_nil,
            List.length_replicate]
        obtain ⟨y, hy, hy_inv⟩ :=
          ih (span - ℓ - b) (by omega) (lo + ℓ) (hi - b) acc' x₂ (by omega)
            (by omega) (by omega) (by omega) (by omega) hx₂_inv hx₂_lo hx₂_hi
        have hlast_seg : seg.getLast hseg_ne = s[hi - 2]'(by omega) := by
          rw [List.getLast_eq_getElem]
          simp only [seg, List.getElem_take, List.getElem_drop, List.length_take,
            List.length_drop]
          congr 1
          omega
        have htok_eq : encodeToken ⟨(seg.take ℓ ++ seg.drop (seg.length - b)).map
            SentinelChar.sym, sp⟩ =
            [ℓ + b, sp] ++ List.replicate ℓ (s[lo - 1]'(by omega) + 2) ++
              List.replicate b (s[hi - 2]'(by omega) + 2) := by
          have htake : seg.take ℓ = List.replicate ℓ (s[lo - 1]'(by omega)) := by
            rw [← hhead_seg]; exact leadingRun_eq_replicate hseg_ne
          have hdrop : seg.drop (seg.length - b) = List.replicate b (s[hi - 2]'(by omega)) := by
            rw [← hlast_seg]; exact trailingRun_eq_replicate hseg_ne
          rw [encodeToken, htake, hdrop]
          simp [encodeSymbol]
        have hpeel_eq : encodeTokens (peel (seg.map SentinelChar.sym)) =
            encodeToken ⟨(seg.take ℓ ++ seg.drop (seg.length - b)).map SentinelChar.sym,
              sp⟩ ++
            encodeTokens (peel (((s.drop (lo + ℓ - 1)).take (span - ℓ - b)).map
              SentinelChar.sym)) := by
          by_cases hmid_pos : lo + ℓ < hi - b
          · have h3 : ℓ + b < seg.length := by omega
            have hsp : sp = ℓ := by simp [sp, hmid_pos]
            rw [hsp, peel_of_three_or_more_runs (by simpa [hℓ_map, hb_map] using h3),
              encodeTokens_cons]
            congr 1
            · simp only [List.length_map, hℓ_map, hb_map, List.map_append, List.map_take,
                List.map_drop]
            · congr 2
              simp only [List.length_map, hℓ_map, hb_map, ← List.map_drop, ← List.map_take,
                hseg_len]
              congr 1
              simp only [seg, List.drop_take, List.drop_drop, List.take_take]
              congr 1
              · omega
              · congr 1; omega
          · have h2 : ℓ + b = seg.length := by omega
            have hsp : sp = 0 := by simp [sp, hmid_pos]
            have hspan0 : span - ℓ - b = 0 := by omega
            rw [hsp, hspan0, List.take_zero, List.map_nil, peel_nil, encodeTokens_nil,
              List.append_nil, peel_of_two_runs (by simpa [hℓ_map] using hℓ_lt_len)
              (by simpa [hℓ_map, hb_map] using h2), encodeTokens_cons, encodeTokens_nil,
              List.append_nil]
            have hfull : seg.take ℓ ++ seg.drop (seg.length - b) = seg := by
              rw [show seg.length - b = ℓ by omega, List.take_append_drop]
            rw [hfull]
        have hfinal : acc' ++ encodeTokens (peel (((s.drop (lo + ℓ - 1)).take
              (span - ℓ - b)).map SentinelChar.sym)) =
            acc ++ encodeTokens (peel (seg.map SentinelChar.sym)) := by
          rw [hpeel_eq, htok_eq]
          simp only [acc', List.append_assoc]
        rw [hfinal] at hy_inv
        exact ⟨y, (ExecWithin.loop_iter hc_loop hstep hy).mono (by omega), hy_inv⟩
    · have hspan0 : span = 0 := by omega
      subst hspan0
      have hstop : ¬(Cond.lt rLo rHi).Holds x := by simp [Cond.holds_lt, hx_lo, hx_hi, hlt]
      refine ⟨x, (ExecWithin.loop_exit hstop).mono (by omega), ?_⟩
      simpa using hinv

/-- Full execution specification for `decomposeCode`: executes within `60 * |s| + 38`
instructions, outputs `encodeTokens (decompose s)` at `|s| + 2`, and modifies memory exclusively
within `[|s| + 2, |s| + 3 + |encodeTokens (decompose s)|)`. -/
theorem decomposeCode_exec (s : List ℕ) {w : ℕ}
    (hfit_addr : Fits w (4 * s.length + 8)) (hfit_sym : ∀ a ∈ s, Fits w (a + 2)) :
    ∃ y, ExecWithin w decomposeCode (Data.init s) y (60 * s.length + 38) ∧
      outputList y.mem (y.regs DecomposeReg.out) = encodeTokens (decompose s) ∧
      y.regs DecomposeReg.out = s.length + 2 ∧
      Fits w (y.regs DecomposeReg.out + (encodeTokens (decompose s)).length) ∧
      (∀ a, (a < s.length + 2 ∨ s.length + 3 + (encodeTokens (decompose s)).length ≤ a) →
        y.mem a = (Data.init s : Data 18).mem a) := by
  let x : Data 18 := Data.init s
  have hm0 : x.mem 0 = s.length := Data.init_mem_zero s
  have hinput : Block.HoldsList 1 s x.mem := Block.holdsList_init s
  have hf_0 : Fits w 0 := hfit_addr.of_le (by omega)
  have hf_1 : Fits w 1 := hfit_addr.of_le (by omega)
  have hf_2 : Fits w 2 := hfit_addr.of_le (by omega)
  have hf_b : Fits w (s.length + 2) := hfit_addr.of_le (by omega)
  have hf_p0 : Fits w (s.length + 3) := hfit_addr.of_le (by omega)
  have hsetup : ∃ x₁, ExecWithin w decomposeSetup x x₁ 6 ∧ DecompInv s [] x₁ := by
    refine WP.exists_execWithin ?_
    unfold decomposeSetup
    wram_exec [x, Data.init_regs, hm0, hf_0, hf_1, hf_2, hf_b, hf_p0]
    exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [List.length_nil], hinput, Block.holdsList_nil _ _, fun _ _ => rfl⟩
  obtain ⟨x₁, es, hx₁_inv⟩ := hsetup
  have hbody : ∃ x₂, ExecWithin w
      (.branch (.eq rN rZero) emitEmptySentinel
        (.seq emitNonEmptySentinel (.loop (.lt rLo rHi) peelStepCode)))
      x₁ x₂ (60 * s.length + 28) ∧
      DecompInv s (encodeTokens (decompose s)) x₂ := by
    by_cases hs : s = []
    · subst hs
      have hcond : (Cond.eq rN rZero).Holds x₁ := by
        simp [Cond.holds_eq, hx₁_inv.n_eq, hx₁_inv.zero_eq]
      have hf_4 : Fits w 4 := hfit_addr.of_le (by omega)
      have hf_5 : Fits w 5 := hfit_addr.of_le (by omega)
      have hf_6 : Fits w 6 := hfit_addr.of_le (by omega)
      have hf_7 : Fits w 7 := hfit_addr.of_le (by omega)
      have he : ∃ x₂, ExecWithin w emitEmptySentinel x₁ x₂ 8 ∧
          DecompInv [] [2, 0, 0, 1] x₂ := by
        refine WP.exists_execWithin ?_
        unfold emitEmptySentinel
        wram_exec [hx₁_inv.outPtr_eq, hx₁_inv.two_eq, hx₁_inv.one_eq, hx₁_inv.zero_eq,
          hf_4, hf_5, hf_6, hf_7]
        refine ⟨by wram_simp [hx₁_inv.zero_eq], by wram_simp [hx₁_inv.one_eq],
          by wram_simp [hx₁_inv.two_eq], by wram_simp [hx₁_inv.n_eq],
          by wram_simp [hx₁_inv.outBase_eq], by wram_simp [List.length_nil, List.length_cons],
          Block.holdsList_nil _ _, ?_, ?_⟩
        · have h4 := (((Block.holdsList_nil 3 x₁.mem).append_one 2).append_one 0).append_one 0
          exact (h4.append_one 1).frame fun _ _ _ => rfl
        · intro a ha
          simp only [List.length_nil, Nat.zero_add, List.length_cons] at ha
          have hne3 : a ≠ 3 := by omega
          have hne4 : a ≠ 4 := by omega
          have hne5 : a ≠ 5 := by omega
          have hne6 : a ≠ 6 := by omega
          wram_simp [hne3, hne4, hne5, hne6]
          exact hx₁_inv.frame a (by simp; omega)
      obtain ⟨x₂, e₂, hx₂_inv⟩ := he
      have henc0 : encodeTokens (decompose ([] : List ℕ)) = [2, 0, 0, 1] := by
        rw [decompose_nil]; rfl
      rw [henc0]
      exact ⟨x₂, (ExecWithin.branch_pos hcond e₂).mono (by omega), hx₂_inv⟩
    · have hnpos : 0 < s.length := List.length_pos_of_ne_nil hs
      have hcond : ¬(Cond.eq rN rZero).Holds x₁ := by
        simp [Cond.holds_eq, hx₁_inv.n_eq, hx₁_inv.zero_eq]; omega
      have hf_p1 : Fits w (s.length + 4) := hfit_addr.of_le (by omega)
      have hf_p2 : Fits w (s.length + 5) := hfit_addr.of_le (by omega)
      have hf_p3 : Fits w (s.length + 6) := hfit_addr.of_le (by omega)
      have hf_p4 : Fits w (s.length + 7) := hfit_addr.of_le (by omega)
      have hf_n1 : Fits w (s.length + 1) := hfit_addr.of_le (by omega)
      have hsent : ∃ x₁', ExecWithin w emitNonEmptySentinel x₁ x₁' 10 ∧
          DecompInv s [2, 1, 0, 1] x₁' ∧ x₁'.regs rLo = 1 ∧ x₁'.regs rHi = s.length + 1 := by
        refine WP.exists_execWithin ?_
        unfold emitNonEmptySentinel
        wram_exec [hx₁_inv.outPtr_eq, hx₁_inv.two_eq, hx₁_inv.one_eq, hx₁_inv.zero_eq,
          hx₁_inv.n_eq, hf_p1, hf_p2, hf_p3, hf_p4, hf_n1]
        refine ⟨⟨by wram_simp [hx₁_inv.zero_eq], by wram_simp [hx₁_inv.one_eq],
          by wram_simp [hx₁_inv.two_eq], by wram_simp [hx₁_inv.n_eq],
          by wram_simp [hx₁_inv.outBase_eq], by wram_simp [List.length_cons]; omega,
          hx₁_inv.input_holds.frame fun a ha1 ha2 => by wram_simp, ?_, ?_⟩,
          by wram_simp, by wram_simp⟩
        · have h4 :=
            (((Block.holdsList_nil (s.length + 3) x₁.mem).append_one 2).append_one 1).append_one 0
          exact (h4.append_one 1).frame fun _ _ _ => rfl
        · intro a ha
          simp only [List.length_cons, List.length_nil] at ha
          have hne0 : a ≠ s.length + 3 := by omega
          have hne1 : a ≠ s.length + 4 := by omega
          have hne2 : a ≠ s.length + 5 := by omega
          have hne3 : a ≠ s.length + 6 := by omega
          wram_simp [hne0, hne1, hne2, hne3]
          exact hx₁_inv.frame a (by simp; omega)
      obtain ⟨x₁', esent, hx₁'_inv, hx₁'_lo, hx₁'_hi⟩ := hsent
      obtain ⟨x₂, eloop, hx₂_inv⟩ :=
        peelLoop_spec s hfit_addr hfit_sym s.length 1 (s.length + 1) [2, 1, 0, 1] x₁'
          (by omega) (Nat.le_refl 1) (by omega) (Nat.le_refl _) (by simp; omega)
          hx₁'_inv hx₁'_lo hx₁'_hi
      have hdecomp_eq : [2, 1, 0, 1] ++
          encodeTokens (peel (((s.drop 0).take s.length).map SentinelChar.sym)) =
          encodeTokens (decompose s) := by
        rw [List.drop_zero, List.take_length, peel_map_sym, decompose_of_ne_nil hs,
          encodeTokens_cons]
        rfl
      rw [show (1 - 1 : ℕ) = 0 from rfl, hdecomp_eq] at hx₂_inv
      exact ⟨x₂, (ExecWithin.branch_neg hcond (esent.seq eloop)).mono (by omega), hx₂_inv⟩
  obtain ⟨x₂, ebody, hx₂_inv⟩ := hbody
  have hlen_le := length_encodeTokens_decompose_le s
  have hf_len1 : Fits w ((encodeTokens (decompose s)).length + 1) := hfit_addr.of_le (by omega)
  have hf_len : Fits w (encodeTokens (decompose s)).length := hfit_addr.of_le (by omega)
  have hfin : ∃ y, ExecWithin w decomposeFinish x₂ y 3 ∧
      y.regs DecomposeReg.out = s.length + 2 ∧
      y.mem (s.length + 2) = (encodeTokens (decompose s)).length ∧
      Block.HoldsList (s.length + 3) (encodeTokens (decompose s)) y.mem ∧
      (∀ a, (a < s.length + 2 ∨ s.length + 3 + (encodeTokens (decompose s)).length ≤ a) →
        y.mem a = x.mem a) := by
    refine WP.exists_execWithin ?_
    unfold decomposeFinish
    wram_exec [hx₂_inv.outPtr_eq, hx₂_inv.outBase_eq, hx₂_inv.one_eq, hf_len1, hf_len]
    refine ⟨by wram_simp [hx₂_inv.outBase_eq], by wram_simp; omega,
      hx₂_inv.out_holds.frame fun a ha1 ha2 => by wram_simp, ?_⟩
    intro a ha
    have hne : a ≠ s.length + 2 := by omega
    wram_simp [hne]
    exact hx₂_inv.frame a (by omega)
  obtain ⟨y, efin, hy_out, hy_hdr, hy_blk, hy_frame⟩ := hfin
  have hout : outputList y.mem (y.regs DecomposeReg.out) = encodeTokens (decompose s) :=
    outputList_eq_iff.mpr ⟨by rw [hy_out]; exact hy_hdr, by rw [hy_out]; exact hy_blk⟩
  unfold decomposeCode
  exact ⟨y, (es.seq (ebody.seq efin)).mono (by omega), hout, hy_out,
    hfit_addr.of_le (by omega), hy_frame⟩

/-- **Theorem 5.1 (`thm:time_decompose`, linear upper bound)**:
`decomposeProgram` computes `encodeTokens (decompose s)` in at most `60 * |s| + 39` word-RAM
instructions at every word width `w` satisfying `Fits w (4 * |s| + 8)` and
`∀ a ∈ s, Fits w (a + 2)`. -/
theorem decomposeProgram_computesListInTime :
    decomposeProgram.ComputesListInTime (fun _ (s : List ℕ) => s)
      (fun s _ => 60 * s.length + 39)
      (fun s w => Fits w (4 * s.length + 8) ∧ ∀ a ∈ s, Fits w (a + 2))
      (fun s => encodeTokens (decompose s)) :=
  decomposeCode.computesListInTime_program DecomposeReg.out fun s _ hw _ => by
    obtain ⟨y, hexec, hout, _, hfit, _⟩ := decomposeCode_exec s hw.1 hw.2
    exact ⟨y, hexec, hout, hfit⟩

/-- **Theorem 5.1 (`thm:space`, decomposition)**:
every execution of `decomposeProgram` on `s` halts within `60 * |s| + 39` instructions with
read and write footprints of cardinality at most `60 * |s| + 38`, modifying memory exclusively
within its output array `[|s| + 2, |s| + 3 + |encodeTokens (decompose s)|)` (`O(1)` auxiliary
registers, zero scratch memory). -/
theorem decomposeProgram_linear_space (s : List ℕ) {w : ℕ}
    (hfit_addr : Fits w (4 * s.length + 8)) (hfit_sym : ∀ a ∈ s, Fits w (a + 2)) :
    ∃ (t : State 18) (m v : ℕ) (R W : Finset ℕ),
      Runs w decomposeProgram (.init s) t m ∧
      step w decomposeProgram t = .halt v ∧
      outputList t.data.mem v = encodeTokens (decompose s) ∧
      m ≤ 60 * s.length + 38 ∧
      R.card ≤ 60 * s.length + 38 ∧
      W.card ≤ 60 * s.length + 38 ∧
      Modifies W (Data.init s : Data 18).mem t.data.mem ∧
      (∀ a, (a < s.length + 2 ∨ s.length + 3 + (encodeTokens (decompose s)).length ≤ a) →
        t.data.mem a = (Data.init s : Data 18).mem a) := by
  obtain ⟨y, ⟨m, hm, he⟩, hout, _, _, hframe⟩ := decomposeCode_exec s hfit_addr hfit_sym
  let t : State 18 := ⟨decomposeCode.size, y⟩
  have hruns : Runs w decomposeProgram (.init s) t m :=
    he.runs (pc := 0) (p := decomposeProgram) (Program.Contains.self _).append_left
  have hhalt : step w decomposeProgram t = .halt (y.regs DecomposeReg.out) :=
    step_halt (by simp [decomposeProgram, Code.program, t])
  obtain ⟨R, W, hR, hW, hmod, _⟩ := hruns.exists_footprints
  exact ⟨t, m, y.regs DecomposeReg.out, R, W, hruns, hhalt, hout, hm, hR.trans hm, hW.trans hm,
    hmod, hframe⟩

/-- **Theorem 5.1 (`thm:time_decompose`, `Ω(n)` model-independent lower bound)**:
any Word-RAM program `p` over any basis `B` computing
`encodeTokens (decompose (List.replicate n 0))` from the all-zero input `List.replicate n 0`
(`n ≥ 1`) must execute at least `n + 1` instructions. -/
theorem decompose_lowerBound {B : Basis} {r w n steps : ℕ} {p : Program B r} (hn : 1 ≤ n)
    (h : ExecutesList w p (.init (List.replicate n 0))
      (encodeTokens (decompose (List.replicate n 0))) steps) :
    n + 1 ≤ steps := by
  have hne : List.replicate n 0 ≠ [] := by simp; omega
  have henc : encodeTokens (decompose (List.replicate n 0)) =
      [2, 1, 0, 1, n, 0] ++ List.replicate n 2 := by
    rw [decompose_of_ne_nil hne, peel_of_leadingRunLen_eq hne (by simp)]
    simp [encodeToken_eq_cons]
  rw [henc] at h
  obtain ⟨t, m, base, hr, _, hout, _, rfl⟩ := h
  have hblk := (outputList_eq_iff.mp hout).2
  have hseg : n ≤ m := hr.block_lowerBound ⟨base + 7, n⟩ fun i => by
    have hi : i.val < n := i.isLt
    change t.data.mem (base + 7 + i.val) ≠ (State.init (List.replicate n 0) : State r).data.mem
      (base + 7 + i.val)
    have hg := hblk.get (6 + i.val) (by simp; omega)
    have hval : ([2, 1, 0, 1, n, 0] ++ List.replicate n 2)[6 + i.val]'(by simp; omega) = 2 := by
      rw [List.getElem_append_right (by simp)]
      simp
    rw [hval] at hg
    have haddr : base + 1 + (6 + i.val) = base + 7 + i.val := by omega
    rw [haddr] at hg
    rw [hg, State.init, Data.init_replicate_zero_mem (by omega)]
    decide
  omega

end Papers.arxiv_2604_26190

end
