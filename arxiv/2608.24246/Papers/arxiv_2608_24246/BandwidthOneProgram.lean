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

public import Papers.arxiv_2608_24246.BandwidthOne
public import CslibFrontier.Computability.WordRAM.Compile
public import CslibFrontier.Computability.WordRAM.Notation
public import CslibFrontier.Computability.WordRAM.Time
import Mathlib.Tactic.Linarith

/-! # Word RAM Input Encoding, Memory Layout, and Registers for Bandwidth 1

Input encoding, disjoint memory layout, and register file (`Fin 27`) for the Word RAM decision
procedure for Theorem `bandwidth1DFA` (`main.tex:403-407`) of `arXiv:2608.24246`.

All workspace arrays occupy disjoint zero-initialized regions past the encoded input so no explicit
clearing loop is required. The structured phases (`codeSetup`, `codeFwd`, `codeMaxLen`, `codeBack`,
`codeLetters`, `codeEquivStep`, `codeEquivCheck`, `bandwidth1Decider`), correctness proofs, and the
`O(|Q|^2 |\Sigma| + |Q|^2 + 1) ⊆ O(|Q|^3 |\Sigma|)` instruction-count bound are developed in
`BandwidthOneWordRAMFwd`, `BandwidthOneWordRAMBack`, `BandwidthOneWordRAMEquiv`, and
`BandwidthOneWordRAM`.

## Main definitions

* `FiniteDFAInput`: finite-state partial DFA accepting a finite language, with bridges
  `FiniteDFAInput.ofDFA` (from `Mathlib.DFA`) and `FiniteDFAInput.ofDAFinAcc` (from
  `Cslib.Automata.DA.FinAcc`).
* `FiniteDFAInput.encode`: flat natural-number word encoding of length `3 + |Q| + |Q|·|Σ|`.
* `bAcc`, `bDelta`, `bFwd`, `bI`, `bBack`, `bA`, `bIn`, `bOut`, `bFall`, `memEnd`: disjoint
  memory-segment base addresses and high-water mark.
* `BW1Reg`: 27 named Word RAM registers (`Fin 27`).

## Main results

* `FiniteDFAInput.encode_length`, `FiniteDFAInput.encode_get_acc`,
  `FiniteDFAInput.encode_get_delta`: random-access decoding lemmas for the flat input table.
* `FiniteDFAInput.fits_memEnd`, `FiniteDFAInput.inputFits`: every word and address up to `memEnd`
  fits in `logWidth 3 x.encode.length` bits.
-/

public section

namespace Papers.arxiv_2608_24246

open Cslib.WordRAM

/-! ## Finite-Language DFA Input Representation and Flat Encoding -/

/-- A finite-state partial DFA on `Fin numStates` over alphabet `Fin numSymbols` whose accepted
language is finite (`main.tex:403-407`). -/
@[ext]
structure FiniteDFAInput where
  /-- Number of states `|Q|`. -/
  numStates : ℕ
  /-- Alphabet size `|Σ|`. -/
  numSymbols : ℕ
  /-- Index of the start state `q₀`. -/
  start : ℕ
  /-- Accepting-state table (`true` iff accepting). -/
  accept : Fin numStates → Bool
  /-- Partial transition table (`none` for undefined transitions). -/
  step : Fin numStates → Fin numSymbols → Option (Fin numStates)
  /-- The start state is a valid state index (hence `0 < numStates`). -/
  start_lt : start < numStates
  /-- Standing hypothesis: the accepted language is finite. -/
  finite_accepts :
    ({ step := step, start := ⟨start, start_lt⟩, accept := {q | accept q = true} } :
      PartialDFA (Fin numStates) (Fin numSymbols)).accepts.Finite

namespace FiniteDFAInput

/-- Underlying `PartialDFA` of a `FiniteDFAInput`. -/
def toPartialDFA (x : FiniteDFAInput) : PartialDFA (Fin x.numStates) (Fin x.numSymbols) where
  step := x.step
  start := ⟨x.start, x.start_lt⟩
  accept := {q | x.accept q = true}

theorem toPartialDFA_start (x : FiniteDFAInput) :
    x.toPartialDFA.start = ⟨x.start, x.start_lt⟩ := by rfl

theorem toPartialDFA_accept (x : FiniteDFAInput) (q : Fin x.numStates) :
    q ∈ x.toPartialDFA.accept ↔ x.accept q = true := by rfl

theorem toPartialDFA_step (x : FiniteDFAInput) (q : Fin x.numStates) (a : Fin x.numSymbols) :
    x.toPartialDFA.step q a = x.step q a := by rfl

theorem toPartialDFA_finite (x : FiniteDFAInput) : x.toPartialDFA.accepts.Finite :=
  x.finite_accepts

theorem numStates_pos (x : FiniteDFAInput) : 0 < x.numStates :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) x.start_lt

private theorem total_evalFrom_eq_dfa {n m : ℕ} (M : DFA (Fin m) (Fin n))
    (P : PartialDFA (Fin n) (Fin m)) (hstep : ∀ q a, P.step q a = some (M.step q a))
    (q : Fin n) (w : List (Fin m)) :
    P.evalFrom q w = some (M.evalFrom q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    rw [PartialDFA.evalFrom_cons, hstep, Option.bind_some]
    exact ih (M.step q a)

/-- Embed a total `Mathlib.DFA` with finite accepted language as a `FiniteDFAInput`. -/
@[expose] noncomputable def ofDFA {n m : ℕ} (M : DFA (Fin m) (Fin n)) (hfin : M.accepts.Finite) :
    FiniteDFAInput where
  numStates := n
  numSymbols := m
  start := M.start.val
  accept q := by
    classical
    exact decide (q ∈ M.accept)
  step q a := some (M.step q a)
  start_lt := M.start.isLt
  finite_accepts := by
    let P : PartialDFA (Fin n) (Fin m) :=
      { step := fun q a ↦ some (M.step q a)
        start := ⟨M.start.val, M.start.isLt⟩
        accept := {q | @decide (q ∈ M.accept) (Classical.propDecidable _) = true} }
    have heq : P.accepts = M.accepts := by
      ext w
      rw [P.mem_accepts, PartialDFA.eval_eq_evalFrom, total_evalFrom_eq_dfa M P (fun _ _ ↦ rfl)]
      have hst : (⟨M.start.val, M.start.isLt⟩ : Fin n) = M.start := Fin.ext rfl
      simp [P, hst, DFA.mem_accepts, DFA.eval]
    simpa only [P, heq] using hfin

theorem ofDFA_toPartialDFA_accepts {n m : ℕ} (M : DFA (Fin m) (Fin n))
    (hfin : M.accepts.Finite) : (ofDFA M hfin).toPartialDFA.accepts = M.accepts := by
  let P : PartialDFA (Fin n) (Fin m) := (ofDFA M hfin).toPartialDFA
  change P.accepts = M.accepts
  ext w
  rw [P.mem_accepts, PartialDFA.eval_eq_evalFrom, total_evalFrom_eq_dfa M P (fun _ _ ↦ rfl)]
  have hst : P.start = M.start := Fin.ext rfl
  rw [hst]
  simp only [Option.some.injEq, P, DFA.mem_accepts, DFA.eval]
  constructor
  · rintro ⟨r, hr, hreq⟩
    rw [hreq]
    simpa [toPartialDFA, ofDFA] using hr
  · intro hmem
    exact ⟨M.evalFrom M.start w, by simpa [toPartialDFA, ofDFA] using hmem, rfl⟩

private theorem total_evalFrom_eq_da {n m : ℕ} (M : Cslib.Automata.DA.FinAcc (Fin n) (Fin m))
    (P : PartialDFA (Fin n) (Fin m)) (hstep : ∀ q a, P.step q a = some (M.tr q a))
    (q : Fin n) (w : List (Fin m)) :
    P.evalFrom q w = some (M.mtr q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    rw [PartialDFA.evalFrom_cons, hstep, Option.bind_some]
    exact ih (M.tr q a)

/-- Embed a total `Cslib.Automata.DA.FinAcc` with finite accepted language as a
`FiniteDFAInput`. -/
@[expose] noncomputable def ofDAFinAcc {n m : ℕ} (M : Cslib.Automata.DA.FinAcc (Fin n) (Fin m))
    (hfin : (Cslib.Automata.Acceptor.language M).Finite) : FiniteDFAInput where
  numStates := n
  numSymbols := m
  start := M.start.val
  accept q := by
    classical
    exact decide (q ∈ M.accept)
  step q a := some (M.tr q a)
  start_lt := M.start.isLt
  finite_accepts := by
    let P : PartialDFA (Fin n) (Fin m) :=
      { step := fun q a ↦ some (M.tr q a)
        start := ⟨M.start.val, M.start.isLt⟩
        accept := {q | @decide (q ∈ M.accept) (Classical.propDecidable _) = true} }
    have heq : P.accepts = Cslib.Automata.Acceptor.language M := by
      ext w
      rw [P.mem_accepts, PartialDFA.eval_eq_evalFrom, total_evalFrom_eq_da M P (fun _ _ ↦ rfl)]
      have hst : (⟨M.start.val, M.start.isLt⟩ : Fin n) = M.start := Fin.ext rfl
      simp [P, hst, Cslib.Automata.Acceptor.mem_language, Cslib.Automata.Acceptor.Accepts]
    simpa only [P, heq] using hfin

theorem ofDAFinAcc_toPartialDFA_accepts {n m : ℕ}
    (M : Cslib.Automata.DA.FinAcc (Fin n) (Fin m))
    (hfin : (Cslib.Automata.Acceptor.language M).Finite) :
    (ofDAFinAcc M hfin).toPartialDFA.accepts = Cslib.Automata.Acceptor.language M := by
  let P : PartialDFA (Fin n) (Fin m) := (ofDAFinAcc M hfin).toPartialDFA
  change P.accepts = Cslib.Automata.Acceptor.language M
  ext w
  rw [P.mem_accepts, PartialDFA.eval_eq_evalFrom, total_evalFrom_eq_da M P (fun _ _ ↦ rfl)]
  have hst : P.start = M.start := Fin.ext rfl
  rw [hst]
  simp only [Option.some.injEq, P,
    Cslib.Automata.Acceptor.mem_language, Cslib.Automata.Acceptor.Accepts]
  constructor
  · rintro ⟨r, hr, hreq⟩
    rw [hreq]
    simpa [toPartialDFA, ofDAFinAcc] using hr
  · intro hmem
    exact ⟨M.mtr M.start w, by simpa [toPartialDFA, ofDAFinAcc] using hmem, rfl⟩

/-- Individual word at index `idx` of the flat Word RAM encoding of `x`:
- `0 ↦ |Q|`, `1 ↦ |Σ|`, `2 ↦ q₀`;
- `3 + q ↦ (if q ∈ F then 1 else 0)`;
- `3 + |Q| + q · |Σ| + a ↦ q'` if `δ(q, a) = some q'`, or `|Q|` if `δ(q, a) = none`. -/
def encodeWord (x : FiniteDFAInput)
    (idx : Fin (3 + x.numStates + x.numStates * x.numSymbols)) : ℕ :=
  if h0 : idx.val = 0 then x.numStates
  else if h1 : idx.val = 1 then x.numSymbols
  else if h2 : idx.val = 2 then x.start
  else if hq : idx.val < 3 + x.numStates then
    if x.accept ⟨idx.val - 3, by omega⟩ then 1 else 0
  else
    let off := idx.val - (3 + x.numStates)
    if hm : x.numSymbols = 0 then 0
    else
      have hpos : 0 < x.numSymbols := Nat.pos_of_ne_zero hm
      have hq' : off / x.numSymbols < x.numStates := by
        rw [Nat.div_lt_iff_lt_mul hpos]
        have := idx.isLt
        omega
      match x.step ⟨off / x.numSymbols, hq'⟩ ⟨off % x.numSymbols, Nat.mod_lt _ hpos⟩ with
      | none => x.numStates
      | some q' => q'.val

/-- Flat Word RAM input encoding of `x` as a `List ℕ` of length `3 + |Q| + |Q| · |Σ|`. -/
def encode (x : FiniteDFAInput) : List ℕ :=
  List.ofFn x.encodeWord

theorem encode_length (x : FiniteDFAInput) :
    x.encode.length = 3 + x.numStates + x.numStates * x.numSymbols := by
  simp [encode]

theorem encode_get_zero (x : FiniteDFAInput) :
    x.encode[0]'(by rw [encode_length]; omega) = x.numStates := by
  simp [encode, encodeWord]

theorem encode_get_one (x : FiniteDFAInput) :
    x.encode[1]'(by rw [encode_length]; omega) = x.numSymbols := by
  simp [encode, encodeWord]

theorem encode_get_two (x : FiniteDFAInput) :
    x.encode[2]'(by rw [encode_length]; omega) = x.start := by
  simp [encode, encodeWord]

theorem encode_get_acc (x : FiniteDFAInput) (q : Fin x.numStates) :
    x.encode[3 + q.val]'(by rw [encode_length]; omega) =
      if x.accept q then 1 else 0 := by
  simp only [encode, List.getElem_ofFn, encodeWord]
  have h0 : ¬ 3 + q.val = 0 := by omega
  have h1 : ¬ 3 + q.val = 1 := by omega
  have h2 : ¬ 3 + q.val = 2 := by omega
  have h3 : 3 + q.val < 3 + x.numStates := by omega
  simp only [h0, h1, h2, h3, ↓reduceDIte]
  have hfin : (⟨3 + q.val - 3, by omega⟩ : Fin x.numStates) = q := Fin.ext (by simp)
  rw [hfin]

/-- Encoded transition entry: `q'.val` if `x.step q a = some q'`, else `x.numStates`. -/
@[expose] def encodedStep (x : FiniteDFAInput) (q : Fin x.numStates) (a : Fin x.numSymbols) : ℕ :=
  match x.step q a with
  | none => x.numStates
  | some q' => q'.val

theorem encodedStep_some {x : FiniteDFAInput} {q q' : Fin x.numStates} {a : Fin x.numSymbols}
    (h : x.step q a = some q') : x.encodedStep q a = q'.val := by
  simp [encodedStep, h]

theorem encodedStep_none {x : FiniteDFAInput} {q : Fin x.numStates} {a : Fin x.numSymbols}
    (h : x.step q a = none) : x.encodedStep q a = x.numStates := by
  simp [encodedStep, h]

theorem encodedStep_le (x : FiniteDFAInput) (q : Fin x.numStates) (a : Fin x.numSymbols) :
    x.encodedStep q a ≤ x.numStates := by
  unfold encodedStep
  cases x.step q a with
  | none => exact le_rfl
  | some q' => exact q'.isLt.le

theorem encode_get_delta (x : FiniteDFAInput) (q : Fin x.numStates) (a : Fin x.numSymbols) :
    x.encode[3 + x.numStates + (q.val * x.numSymbols + a.val)]'(by
      rw [encode_length]
      have hqm : q.val * x.numSymbols + a.val < x.numStates * x.numSymbols := by
        have h1 : (q.val + 1) * x.numSymbols ≤ x.numStates * x.numSymbols :=
          Nat.mul_le_mul_right _ q.isLt
        have h2 : q.val * x.numSymbols + x.numSymbols = (q.val + 1) * x.numSymbols := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      omega) = x.encodedStep q a := by
  simp only [encode, List.getElem_ofFn, encodeWord, encodedStep]
  have hpos : 0 < x.numSymbols := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have h0 : ¬ 3 + x.numStates + (q.val * x.numSymbols + a.val) = 0 := by omega
  have h1 : ¬ 3 + x.numStates + (q.val * x.numSymbols + a.val) = 1 := by omega
  have h2 : ¬ 3 + x.numStates + (q.val * x.numSymbols + a.val) = 2 := by omega
  have h3 : ¬ 3 + x.numStates + (q.val * x.numSymbols + a.val) < 3 + x.numStates := by omega
  have hm : ¬ x.numSymbols = 0 := by omega
  simp only [h0, h1, h2, h3, hm, ↓reduceDIte]
  have hoff : 3 + x.numStates + (q.val * x.numSymbols + a.val) - (3 + x.numStates) =
      q.val * x.numSymbols + a.val := by omega
  have hdiv : (3 + x.numStates + (q.val * x.numSymbols + a.val) - (3 + x.numStates)) /
      x.numSymbols = q.val := by
    rw [hoff, Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt a.isLt, Nat.add_zero]
  have hmod : (3 + x.numStates + (q.val * x.numSymbols + a.val) - (3 + x.numStates)) %
      x.numSymbols = a.val := by
    rw [hoff, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
  have hfq : (⟨(3 + x.numStates + (q.val * x.numSymbols + a.val) - (3 + x.numStates)) /
      x.numSymbols, by omega⟩ : Fin x.numStates) = q := Fin.ext (by simpa using hdiv)
  have hfa : (⟨(3 + x.numStates + (q.val * x.numSymbols + a.val) - (3 + x.numStates)) %
      x.numSymbols, Nat.mod_lt _ hpos⟩ : Fin x.numSymbols) = a := Fin.ext (by simpa using hmod)
  rw [hfq, hfa]
  rfl

theorem encodeWord_lt_length (x : FiniteDFAInput)
    (idx : Fin (3 + x.numStates + x.numStates * x.numSymbols)) :
    x.encodeWord idx < x.encode.length := by
  rw [encode_length]
  have hn : 1 ≤ x.numStates := x.numStates_pos
  have hstart : x.start < x.numStates := x.start_lt
  have hmn : x.numSymbols ≤ x.numStates * x.numSymbols := by
    calc x.numSymbols = 1 * x.numSymbols := (Nat.one_mul _).symm
      _ ≤ x.numStates * x.numSymbols := Nat.mul_le_mul_right _ hn
  unfold encodeWord
  dsimp only
  split_ifs with h0 h1 h2 h3 h4 h5
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · split
    · omega
    · rename_i q' _; have := q'.isLt; omega

theorem encode_mem_lt_length (x : FiniteDFAInput) {v : ℕ} (hv : v ∈ x.encode) :
    v < x.encode.length := by
  rw [encode, List.mem_ofFn] at hv
  obtain ⟨idx, rfl⟩ := hv
  exact x.encodeWord_lt_length idx

end FiniteDFAInput

/-! ## Disjoint Memory Layout and Word-Size Fit -/

/-- Base address of the acceptance array `Acc[0 .. n-1]` inside the initial input segment. -/
@[expose] def bAcc : ℕ := 4
/-- Base address of the transition array `Delta[0 .. n·m-1]` inside the initial input segment. -/
@[expose] def bDelta (n : ℕ) : ℕ := 4 + n
/-- Base address of forward-layer array `Fwd[0 .. n²-1]` (first cell past the input). -/
@[expose] def bFwd (n m : ℕ) : ℕ := 4 + n + n * m
/-- Base address of accepted-length flag array `I[0 .. n-1]`. -/
@[expose] def bI (n m : ℕ) : ℕ := bFwd n m + n * n
/-- Base address of backward-layer array `Back[0 .. n²-1]`. -/
@[expose] def bBack (n m : ℕ) : ℕ := bI n m + n
/-- Base address of canonical letter-set array `A[0 .. n·m-1]`. -/
@[expose] def bA (n m : ℕ) : ℕ := bBack n m + n * n
/-- Base address of `ReachIn[0 .. n²-1]`. -/
@[expose] def bIn (n m : ℕ) : ℕ := bA n m + n * m
/-- Base address of `ReachOut[0 .. n²-1]`. -/
@[expose] def bOut (n m : ℕ) : ℕ := bIn n m + n * n
/-- Base address of `FallOff[0 .. n-1]`. -/
@[expose] def bFall (n m : ℕ) : ℕ := bOut n m + n * n
/-- Exclusive high-water mark of all memory cells accessed by `bandwidth1Decider`. -/
@[expose] def memEnd (n m : ℕ) : ℕ := bFall n m + n

theorem bAcc_eq : bAcc = 4 := rfl
theorem bDelta_eq (n : ℕ) : bDelta n = 4 + n := rfl
theorem bFwd_eq (n m : ℕ) : bFwd n m = 4 + n + n * m := rfl
theorem bI_eq (n m : ℕ) : bI n m = bFwd n m + n * n := rfl
theorem bBack_eq (n m : ℕ) : bBack n m = bI n m + n := rfl
theorem bA_eq (n m : ℕ) : bA n m = bBack n m + n * n := rfl
theorem bIn_eq (n m : ℕ) : bIn n m = bA n m + n * m := rfl
theorem bOut_eq (n m : ℕ) : bOut n m = bIn n m + n * n := rfl
theorem bFall_eq (n m : ℕ) : bFall n m = bOut n m + n * n := rfl
theorem memEnd_eq_bFall (n m : ℕ) : memEnd n m = bFall n m + n := rfl

/-- Expanded formula for `memEnd n m`. -/
theorem memEnd_eq (n m : ℕ) :
    memEnd n m = 4 + 3 * n + 2 * (n * m) + 4 * (n * n) := by
  simp only [memEnd, bFall, bOut, bIn, bA, bBack, bI, bFwd]
  omega

theorem memEnd_lt_cube_length (x : FiniteDFAInput) :
    memEnd x.numStates x.numSymbols < (x.encode.length + 1) ^ 3 := by
  rw [FiniteDFAInput.encode_length]
  set n := x.numStates
  set m := x.numSymbols
  set K := 4 + n + n * m
  have hn : 1 ≤ n := x.numStates_pos
  have hK5 : 5 ≤ K := by omega
  have hKeq : 3 + n + n * m + 1 = K := by omega
  rw [hKeq]
  have hmem : memEnd n m = 4 + 3 * n + 2 * (n * m) + 4 * (n * n) := by
    simp only [memEnd, bFall, bOut, bIn, bA, bBack, bI, bFwd]
    omega
  rw [hmem]
  have h1 : 4 + 3 * n + 2 * (n * m) ≤ 3 * K := by omega
  have h2 : 4 * (n * n) ≤ 4 * (K * K) := by
    have hnK : n ≤ K := by omega
    exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul hnK hnK)
  have h3 : 3 * K < K * K := by nlinarith
  have h4 : 5 * (K * K) ≤ K ^ 3 := by
    rw [pow_succ, pow_two]
    nlinarith
  omega

/-- Every value and address up to `memEnd` fits in `logWidth 3 x.encode.length` bits. -/
theorem FiniteDFAInput.fits_memEnd (x : FiniteDFAInput) {w : ℕ}
    (hw : logWidth 3 x.encode.length ≤ w) : Fits w (memEnd x.numStates x.numSymbols) :=
  (fits_of_lt_pow (memEnd_lt_cube_length x)).mono hw

/-- Every `FiniteDFAInput` encoding fits in `logWidth 3 x.encode.length` bits. -/
theorem FiniteDFAInput.inputFits (x : FiniteDFAInput) {w : ℕ}
    (hw : logWidth 3 x.encode.length ≤ w) : InputFits w x.encode := by
  have hmem : Fits w (memEnd x.numStates x.numSymbols) := x.fits_memEnd hw
  have hlen_le : x.encode.length ≤ memEnd x.numStates x.numSymbols := by
    rw [FiniteDFAInput.encode_length]
    simp only [memEnd, bFall, bOut, bIn, bA, bBack, bI, bFwd]
    omega
  have hlen : Fits w x.encode.length := hmem.of_le hlen_le
  exact ⟨hlen, fun v hv ↦ hlen.of_le (x.encode_mem_lt_length hv).le⟩

/-! ## Named Registers (`Fin 27`)

Named register file for `bandwidth1Decider` (`27` registers). Registers `0..13` are immutable
after `codeSetup`; registers `14..15` are immutable after `codeMaxLen`. -/

namespace BW1Reg

/-- Constant `0` (never written). -/
abbrev rZero : Fin 27 := 0
/-- Constant `1`. -/
abbrev rOne : Fin 27 := 1
/-- Number of states `n = |Q|`. -/
abbrev rN : Fin 27 := 2
/-- Alphabet size `m = |Σ|`. -/
abbrev rM : Fin 27 := 3
/-- Start state index `q₀`. -/
abbrev rStart : Fin 27 := 4
/-- Base address `bAcc = 4`. -/
abbrev rBAcc : Fin 27 := 5
/-- Base address `bDelta n = 4 + n`. -/
abbrev rBDelta : Fin 27 := 6
/-- Base address `bFwd n m`. -/
abbrev rBFwd : Fin 27 := 7
/-- Base address `bI n m`. -/
abbrev rBI : Fin 27 := 8
/-- Base address `bBack n m`. -/
abbrev rBBack : Fin 27 := 9
/-- Base address `bA n m`. -/
abbrev rBA : Fin 27 := 10
/-- Base address `bIn n m`. -/
abbrev rBIn : Fin 27 := 11
/-- Base address `bOut n m`. -/
abbrev rBOut : Fin 27 := 12
/-- Base address `bFall n m`. -/
abbrev rBFall : Fin 27 := 13
/-- Flag `1` iff `L(M)` is nonempty, else `0`. -/
abbrev rHasWord : Fin 27 := 14
/-- Maximum accepted word length `N` (when `rHasWord = 1`). -/
abbrev rMaxLen : Fin 27 := 15
/-- Reusable loop bound register (`n - 1` or `N + 1`). -/
abbrev rLimit : Fin 27 := 16
/-- Outer layer / position loop counter `t` (or `i`). -/
abbrev rT : Fin 27 := 17
/-- State loop counter `q`. -/
abbrev rQ : Fin 27 := 18
/-- Symbol loop counter `a`. -/
abbrev rA : Fin 27 := 19
/-- Scratch row pointer / cached flag 1. -/
abbrev rRow1 : Fin 27 := 20
/-- Scratch row pointer / cached flag 2. -/
abbrev rRow2 : Fin 27 := 21
/-- Scratch memory address register. -/
abbrev rAddr : Fin 27 := 22
/-- Scratch loaded value register. -/
abbrev rVal : Fin 27 := 23
/-- Scratch transition target / loaded value register. -/
abbrev rNxt : Fin 27 := 24
/-- General temporary scratch register. -/
abbrev rTmp : Fin 27 := 25
/-- Output register: `1` iff `L(M)` is accepted by a 1-BW-DFA, else `0`. -/
abbrev rAns : Fin 27 := 26

end BW1Reg

end Papers.arxiv_2608_24246
