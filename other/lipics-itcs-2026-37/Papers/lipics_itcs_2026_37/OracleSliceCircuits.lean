module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijie Chen, Yang Hu, and Hanlin Ren, "New
   Algebrization Barriers to Circuit Lower Bounds via Communication Complexity of Missing-String",
   lipics-itcs-2026-37, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.37. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Operations
public import CslibFrontier.Foundations.Data.BitString.List
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Papers.lipics_itcs_2026_37.Defs

import CslibFrontier.Computability.Circuit.Boolean.Formula
import CslibFrontier.Computability.Circuit.Boolean.Oracle.Selection
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Simulation
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oracle Slice Encodings, Linear-Size Non-Solution Circuits, and Machine Helpers

This module provides shared constructions used across the algebrization barrier proofs
(Theorems 3, 5, and 7):

- **Exponential bound** (`exp_neg_le_two_rpow_neg`): `Real.exp (-x) ≤ 2 ^ (-x)` for `0 ≤ x`.
- **State relabelling invariance** (`runWithCoins_relabel`, `machineProb_relabel`): relabelling
  finite control states of a `MultiTapePTM` preserves its clocked coin-tape execution and output
  probabilities.
- **Bit-length oracle slice encodings** (`encodeXorHalfBit`, `encodeXorSliceBit`,
  `patchOracleSlice`, `patchHalfLen`, `halfOracleOf`, `fullOracleOf`): embed
  `XOR-Missing-String(2 ^ ℓ, 2 ^ bitM)` instances into oracle slices of arity `bitM + ℓ + 1` with
  clean first-bit Alice/Bob half-oracle decomposition.
- **Linear-size oracle circuits for non-solutions** (`xor2Circuit`, `xorNonSolCircuitBit`,
  `wireSize_xorNonSolCircuitBit`, `eval_xorNonSolCircuitBit`): every non-solution
  `α = (X a) ⊕ (Y b)` is computed on `{0, 1}^ℓ` by an `A`-oracle circuit of wire size
  `2 * (bitM + ℓ + 1) + 6`.
-/

public section

namespace Papers.lipics_itcs_2026_37

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM
  Turing.MultiTapePTM

/-! ### Exponential Comparison & Machine State Relabelling -/

/-- Comparison `Real.exp (-x) ≤ 2 ^ (-x)` for `0 ≤ x`. -/
theorem exp_neg_le_two_rpow_neg {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ (2 : ℝ) ^ (-x) := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hpow : (2 : ℝ) ^ x ≤ (Real.exp 1) ^ x := Real.rpow_le_rpow (by norm_num) h2e hx
  rw [← Real.exp_mul, one_mul] at hpow
  rw [Real.exp_neg, Real.rpow_neg (by norm_num)]
  exact inv_anti₀ (by positivity) hpow

/-- Relabel the control state type of a `MultiTapePTM` along an equivalence `e`. -/
@[expose]
def relabelPTM {k : ℕ} {Control Control' : Type}
    (M : MultiTapePTM k Bool Control Unit) (e : Control ≃ Control') :
    MultiTapePTM k Bool Control' Unit where
  initial := e M.initial
  tr st inp work ans bit := (M.tr (e.symm st) inp work ans bit).mapState e

/-- Relabelling the control state type of a `MultiTapePTM` preserves `runConfigWithCoins`. -/
theorem runConfigWithCoins_relabel {k : ℕ} {Control Control' : Type}
    (M : MultiTapePTM k Bool Control Unit) (e : Control ≃ Control')
    (O : List Bool → List Bool) {input : List Bool} :
    ∀ (fuel : ℕ) (cfg : MultiTapeMachine.Config k Bool Control Unit input) (coins : BitString fuel),
      runConfigWithCoins (relabelPTM M e) O fuel (cfg.mapState e) coins =
        runConfigWithCoins M O fuel cfg coins
  | 0, _, _ => rfl
  | fuel + 1, cfg, coins => by
    unfold runConfigWithCoins
    cases hs : cfg.tapes.state with
    | none =>
      simp [MultiTapeMachine.Config.mapState_tapes_state, hs]
    | some st =>
      have hst : (cfg.mapState e).tapes.state = some (e st) := by
        simp [MultiTapeMachine.Config.mapState_tapes_state, hs]
      rw [hst]
      dsimp only
      have htr : (relabelPTM M e).tr (e st) (cfg.mapState e).tapes.inputSymbol
          (cfg.mapState e).tapes.workTapeSymbols (cfg.mapState e).answerSymbols (coins 0) =
          (M.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols
            (coins 0)).mapState e := by
        simp [relabelPTM, MultiTapeMachine.Config.mapState]
        rfl
      rw [htr]
      cases hact : M.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols
          (coins 0) with
      | step action symbol move =>
        exact runConfigWithCoins_relabel M e O fuel (cfg.step action symbol move) (Fin.tail coins)
      | query op next =>
        exact runConfigWithCoins_relabel M e O fuel
          (cfg.receive op next (O (cfg.channels op).queryBuffer)) (Fin.tail coins)

/-- Relabelling control states preserves `runWithCoins`. -/
theorem runWithCoins_relabel {k : ℕ} {Control Control' : Type}
    (M : MultiTapePTM k Bool Control Unit) (e : Control ≃ Control')
    (O : List Bool → List Bool) (fuel : ℕ) (input : List Bool) (coins : BitString fuel) :
    runWithCoins (relabelPTM M e) O fuel input coins = runWithCoins M O fuel input coins :=
  runConfigWithCoins_relabel M e O fuel (M.initialConfig input) coins

/-- Relabelling control states preserves `machineProb`. -/
theorem machineProb_relabel {k : ℕ} {Control Control' : Type}
    (M : MultiTapePTM k Bool Control Unit) (e : Control ≃ Control')
    (O : List Bool → List Bool) (fuel : ℕ) (input : List Bool) (P : List Bool → Prop) :
    machineProb (relabelPTM M e) O fuel input P = machineProb M O fuel input P := by
  classical
  rw [machineProb_eq_card_div, machineProb_eq_card_div]
  have hset : (Finset.univ.filter fun coins : BitString fuel =>
      P (runWithCoins (relabelPTM M e) O fuel input coins)) =
      (Finset.univ.filter fun coins : BitString fuel =>
        P (runWithCoins M O fuel input coins)) := by
    ext coins
    simp [runWithCoins_relabel]
  rw [hset]

/-! ### Oracle Slice Encoding for `XOR-Missing-String(2 ^ ℓ, 2 ^ bitM)` -/

/-- Encode one half `Z : XorList (2 ^ ℓ) (2 ^ bitM)` into suffix strings of length `bitM + ℓ`:
the first `bitM` bits specify the list index `a : Fin (2 ^ bitM)` and the last `ℓ` bits specify
the input `x : BitString ℓ`. -/
@[expose]
def encodeXorHalfBit (ℓ bitM : ℕ) (Z : XorList (2 ^ ℓ) (2 ^ bitM))
    (v : BitString (bitM + ℓ)) : Bool :=
  let idxBits : BitString bitM := fun j => v ⟨j.val, by omega⟩
  let xBits : BitString ℓ := fun j => v ⟨bitM + j.val, by omega⟩
  Z (BitString.equivFin bitM idxBits) (BitString.equivFin ℓ xBits)

/-- Encode a pair `(X, Y)` of `XOR-Missing-String(2 ^ ℓ, 2 ^ bitM)` lists into a Boolean truth
table of arity `bitM + ℓ + 1`, where bit `0` selects `X` (`false`) vs `Y` (`true`). -/
@[expose]
def encodeXorSliceBit (ℓ bitM : ℕ) (X Y : XorList (2 ^ ℓ) (2 ^ bitM))
    (u : BitString (bitM + ℓ + 1)) : Bool :=
  if u 0 then encodeXorHalfBit ℓ bitM Y (Fin.tail u)
  else encodeXorHalfBit ℓ bitM X (Fin.tail u)

theorem encodeXorSliceBit_apply (ℓ bitM : ℕ) (X Y : XorList (2 ^ ℓ) (2 ^ bitM))
    (u : BitString (bitM + ℓ + 1)) :
    encodeXorSliceBit ℓ bitM X Y u =
      if u 0 then encodeXorHalfBit ℓ bitM Y (Fin.tail u)
      else encodeXorHalfBit ℓ bitM X (Fin.tail u) := rfl

/-- Patch an oracle `A` on all words of length `q` with a Boolean truth table `g`. -/
@[expose]
def patchOracleSlice (A : Language Bool) (q : ℕ) (g : BitString q → Bool) : Language Bool :=
  {w : List Bool | if w.length = q then g (BitString.ofList q w) = true else w ∈ A}

theorem patchOracleSlice_slice_self (A : Language Bool) (q : ℕ) (g : BitString q → Bool) :
    (patchOracleSlice A q g).slice q = g := by
  funext x
  rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
  change (if (List.ofFn x).length = q then g (BitString.ofList q (List.ofFn x)) = true
    else List.ofFn x ∈ A) ↔ g x = true
  simp [BitString.ofList_ofFn]

theorem patchOracleSlice_mem_of_ne (A : Language Bool) (q : ℕ) (g : BitString q → Bool)
    {w : List Bool} (hw : w.length ≠ q) :
    w ∈ patchOracleSlice A q g ↔ w ∈ A := by
  change (if w.length = q then _ else w ∈ A) ↔ w ∈ A
  simp [hw]

/-- Patch a half-oracle `H` on words of exact length `len` with `g : BitString len → Bool`. -/
@[expose]
def patchHalfLen (H : Language Bool) (len : ℕ) (g : BitString len → Bool) : Language Bool :=
  {w : List Bool | if w.length = len then g (BitString.ofList len w) = true else w ∈ H}

theorem oracleHalf_patchOracleSliceBit_false (A : Language Bool) (ℓ bitM : ℕ)
    (X Y : XorList (2 ^ ℓ) (2 ^ bitM)) :
    oracleHalf (patchOracleSlice A (bitM + ℓ + 1) (encodeXorSliceBit ℓ bitM X Y)) false =
      patchHalfLen (oracleHalf A false) (bitM + ℓ) (encodeXorHalfBit ℓ bitM X) := by
  ext w
  change (if (false :: w).length = bitM + ℓ + 1 then
      encodeXorSliceBit ℓ bitM X Y (BitString.ofList (bitM + ℓ + 1) (false :: w)) = true
    else (false :: w) ∈ A) ↔
    (if w.length = bitM + ℓ then
      encodeXorHalfBit ℓ bitM X (BitString.ofList (bitM + ℓ) w) = true
    else w ∈ oracleHalf A false)
  have hlen_iff : (false :: w).length = bitM + ℓ + 1 ↔ w.length = bitM + ℓ := by
    simp only [List.length_cons]
    omega
  by_cases hw : w.length = bitM + ℓ
  · have hw' : (false :: w).length = bitM + ℓ + 1 := hlen_iff.mpr hw
    simp only [hw, hw', ite_true]
    unfold encodeXorSliceBit
    have h0 : BitString.ofList (bitM + ℓ + 1) (false :: w) 0 = false := by
      simp [BitString.ofList]
    have htail : Fin.tail (BitString.ofList (bitM + ℓ + 1) (false :: w)) =
        BitString.ofList (bitM + ℓ) w := by
      funext k
      simp [BitString.ofList, Fin.tail]
    simp [h0, htail]
  · have hw' : (false :: w).length ≠ bitM + ℓ + 1 := fun h => hw (hlen_iff.mp h)
    simp only [hw, hw', ite_false]
    exact Iff.rfl

theorem oracleHalf_patchOracleSliceBit_true (A : Language Bool) (ℓ bitM : ℕ)
    (X Y : XorList (2 ^ ℓ) (2 ^ bitM)) :
    oracleHalf (patchOracleSlice A (bitM + ℓ + 1) (encodeXorSliceBit ℓ bitM X Y)) true =
      patchHalfLen (oracleHalf A true) (bitM + ℓ) (encodeXorHalfBit ℓ bitM Y) := by
  ext w
  change (if (true :: w).length = bitM + ℓ + 1 then
      encodeXorSliceBit ℓ bitM X Y (BitString.ofList (bitM + ℓ + 1) (true :: w)) = true
    else (true :: w) ∈ A) ↔
    (if w.length = bitM + ℓ then
      encodeXorHalfBit ℓ bitM Y (BitString.ofList (bitM + ℓ) w) = true
    else w ∈ oracleHalf A true)
  have hlen_iff : (true :: w).length = bitM + ℓ + 1 ↔ w.length = bitM + ℓ := by
    simp only [List.length_cons]
    omega
  by_cases hw : w.length = bitM + ℓ
  · have hw' : (true :: w).length = bitM + ℓ + 1 := hlen_iff.mpr hw
    simp only [hw, hw', ite_true]
    unfold encodeXorSliceBit
    have h0 : BitString.ofList (bitM + ℓ + 1) (true :: w) 0 = true := by
      simp [BitString.ofList]
    have htail : Fin.tail (BitString.ofList (bitM + ℓ + 1) (true :: w)) =
        BitString.ofList (bitM + ℓ) w := by
      funext k
      simp [BitString.ofList, Fin.tail]
    simp [h0, htail]
  · have hw' : (true :: w).length ≠ bitM + ℓ + 1 := fun h => hw (hlen_iff.mp h)
    simp only [hw, hw', ite_false]
    exact Iff.rfl

/-! ### Multi-Slice Oracle Constructor for Simultaneous Diagonalization (Theorems 5 & 7) -/

/-- Build a half-oracle from a family of suffix slices at lengths `halfLen i` (for an injective
schedule `halfLen : ℕ → ℕ`). -/
@[expose]
def halfOracleOf (halfLen : ℕ → ℕ) (half : ∀ i : ℕ, BitString (halfLen i) → Bool) :
    Language Bool :=
  {w : List Bool | ∃ i : ℕ, halfLen i = w.length ∧ half i (BitString.ofList (halfLen i) w) = true}

/-- Combine Alice's and Bob's multi-slice half-oracles into a single full oracle `A` (with
`[] ∉ A`). -/
@[expose]
def fullOracleOf (halfLen : ℕ → ℕ) (half0 half1 : ∀ i : ℕ, BitString (halfLen i) → Bool) :
    Language Bool :=
  combineOracleHalves false (halfOracleOf halfLen half0) (halfOracleOf halfLen half1)

theorem oracleHalf_fullOracleOf_false (halfLen : ℕ → ℕ)
    (half0 half1 : ∀ i : ℕ, BitString (halfLen i) → Bool) :
    oracleHalf (fullOracleOf halfLen half0 half1) false = halfOracleOf halfLen half0 :=
  oracleHalf_combineOracleHalves_false false _ _

theorem oracleHalf_fullOracleOf_true (halfLen : ℕ → ℕ)
    (half0 half1 : ∀ i : ℕ, BitString (halfLen i) → Bool) :
    oracleHalf (fullOracleOf halfLen half0 half1) true = halfOracleOf halfLen half1 :=
  oracleHalf_combineOracleHalves_true false _ _

/-- When `halfLen` is injective, the slice of `fullOracleOf` at arity `halfLen i + 1` matches
`half0 i` on first bit `false` and `half1 i` on first bit `true`. -/
theorem slice_fullOracleOf {halfLen : ℕ → ℕ} (hinj : Function.Injective halfLen)
    (half0 half1 : ∀ i : ℕ, BitString (halfLen i) → Bool) (i : ℕ) :
    (fullOracleOf halfLen half0 half1).slice (halfLen i + 1) =
      fun u => if u 0 then half1 i (Fin.tail u) else half0 i (Fin.tail u) := by
  funext u
  rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
  have hofFn : List.ofFn u = u 0 :: List.ofFn (Fin.tail u) := List.ofFn_succ
  rw [hofFn]
  unfold fullOracleOf
  cases hb : u 0 with
  | false =>
    rw [mem_combineOracleHalves_cons_false]
    simp only [Bool.false_eq_true, ite_false]
    change (∃ j : ℕ, halfLen j = (List.ofFn (Fin.tail u)).length ∧
      half0 j (BitString.ofList (halfLen j) (List.ofFn (Fin.tail u))) = true) ↔
      half0 i (Fin.tail u) = true
    constructor
    · rintro ⟨j, hjlen, hj⟩
      have hjeq : j = i := hinj (hjlen.trans (List.length_ofFn))
      subst hjeq
      simpa [BitString.ofList_ofFn] using hj
    · intro h
      refine ⟨i, (List.length_ofFn).symm, ?_⟩
      simpa [BitString.ofList_ofFn] using h
  | true =>
    rw [mem_combineOracleHalves_cons_true]
    simp only [ite_true]
    change (∃ j : ℕ, halfLen j = (List.ofFn (Fin.tail u)).length ∧
      half1 j (BitString.ofList (halfLen j) (List.ofFn (Fin.tail u))) = true) ↔
      half1 i (Fin.tail u) = true
    constructor
    · rintro ⟨j, hjlen, hj⟩
      have hjeq : j = i := hinj (hjlen.trans (List.length_ofFn))
      subst hjeq
      simpa [BitString.ofList_ofFn] using hj
    · intro h
      refine ⟨i, (List.length_ofFn).symm, ?_⟩
      simpa [BitString.ofList_ofFn] using h

/-- If two families `(half0, half1)` and `(half0', half1')` agree on all indices `i` with
`halfLen i + 1 ≤ L`, then their `fullOracleOf` oracles agree on all words of length `≤ L`. -/
theorem fullOracleOf_agree_le {halfLen : ℕ → ℕ}
    {half0 half1 half0' half1' : ∀ i : ℕ, BitString (halfLen i) → Bool} {L : ℕ}
    (h0 : ∀ i, halfLen i + 1 ≤ L → half0 i = half0' i)
    (h1 : ∀ i, halfLen i + 1 ≤ L → half1 i = half1' i)
    {w : List Bool} (hw : w.length ≤ L) :
    w ∈ fullOracleOf halfLen half0 half1 ↔ w ∈ fullOracleOf halfLen half0' half1' := by
  cases w with
  | nil => rfl
  | cons b rest =>
    cases b with
    | false =>
      change (∃ i, halfLen i = rest.length ∧ half0 i (BitString.ofList (halfLen i) rest) = true) ↔
        (∃ i, halfLen i = rest.length ∧ half0' i (BitString.ofList (halfLen i) rest) = true)
      constructor
      · rintro ⟨i, hlen, hi⟩
        have hle : halfLen i + 1 ≤ L := by simp only [List.length_cons] at hw; omega
        exact ⟨i, hlen, h0 i hle ▸ hi⟩
      · rintro ⟨i, hlen, hi⟩
        have hle : halfLen i + 1 ≤ L := by simp only [List.length_cons] at hw; omega
        exact ⟨i, hlen, (h0 i hle).symm ▸ hi⟩
    | true =>
      change (∃ i, halfLen i = rest.length ∧ half1 i (BitString.ofList (halfLen i) rest) = true) ↔
        (∃ i, halfLen i = rest.length ∧ half1' i (BitString.ofList (halfLen i) rest) = true)
      constructor
      · rintro ⟨i, hlen, hi⟩
        have hle : halfLen i + 1 ≤ L := by simp only [List.length_cons] at hw; omega
        exact ⟨i, hlen, h1 i hle ▸ hi⟩
      · rintro ⟨i, hlen, hi⟩
        have hle : halfLen i + 1 ≤ L := by simp only [List.length_cons] at hw; omega
        exact ⟨i, hlen, (h1 i hle).symm ▸ hi⟩

/-! ### Linear-Size Oracle Circuits for `XOR-Missing-String` Non-Solutions -/

/-- A 4-gate De Morgan circuit computing 2-bit XOR: `(u ∨ v) ∧ ¬(u ∧ v)`. -/
def xor2Circuit : Circuit signature 2 1 :=
  (((Formula.input (0 : Fin 2)).or (Formula.input 1)).and
    (((Formula.input 0).and (Formula.input 1)).not)).toCircuit

theorem eval_xor2Circuit (u v : Bool) :
    xor2Circuit.eval interpretation ![u, v] 0 = xor u v := by
  simp only [xor2Circuit, Formula.eval_toCircuit, Formula.eval_and, Formula.eval_or,
    Formula.eval_not, Formula.eval_input, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  cases u <;> cases v <;> decide

theorem wireSize_xor2Circuit_mapOp :
    oracleCircuitWireSize (xor2Circuit.mapOp toOracle) = 4 := by
  rw [oracleCircuitWireSize_eq_cost]
  have h1 : xor2Circuit.size = 4 := by
    simp [xor2Circuit, Formula.size_toCircuit]
  have hcost : (xor2Circuit.mapOp toOracle).program.cost oracleGateWeight =
      xor2Circuit.size := by
    change (xor2Circuit.program.mapOp toOracle).cost oracleGateWeight = xor2Circuit.size
    rw [Program.cost_mapOp]
    have hw : (oracleGateWeight ∘ toOracle) = fun _ => 1 := by
      funext op
      rfl
    rw [hw, Program.cost_const, one_mul]
  rw [hcost]
  exact h1

private theorem cost_constLayer_oracleGateWeight (ℓ : ℕ) :
    (constLayer ℓ).program.cost oracleGateWeight = 2 := by
  have h0 : (constLayer ℓ).program.cost OracleOp.queryWeight = 0 := cost_program_constLayer ℓ
  rw [Program.cost_eq_sum] at h0 ⊢
  have hline : ∀ k : Fin (constLayer ℓ).size,
      oracleGateWeight ((constLayer ℓ).program.lines k).op = 1 := by
    intro k
    have hk0 : OracleOp.queryWeight ((constLayer ℓ).program.lines k).op = 0 :=
      Finset.sum_eq_zero_iff.mp h0 k (Finset.mem_univ k)
    cases h : ((constLayer ℓ).program.lines k).op with
    | base _ => rfl
    | query q => rw [h] at hk0; simp at hk0
  simp [hline, size_constLayer]

private def queryLayer2 {ℓ q : ℕ} (src : Fin 2 → Fin q → Source ℓ) :
    Circuit oracleSignature (ℓ + 2) 2 :=
  Circuit.pi fun side => Circuit.oneGate (σ := oracleSignature) (OracleOp.query q)
    fun k => (src side k).idx

private theorem cost_queryLayer2 {ℓ q : ℕ} (hq : 1 ≤ q) (src : Fin 2 → Fin q → Source ℓ) :
    (queryLayer2 src).program.cost oracleGateWeight = 2 * q := by
  unfold queryLayer2
  rw [Circuit.cost_program_pi, Fin.sum_univ_two]
  simp only [Circuit.cost_program_oneGate, oracleGateWeight_query, max_eq_right hq]
  ring

private theorem eval_queryLayer2 {ℓ q : ℕ} (src : Fin 2 → Fin q → Source ℓ)
    (A : Language Bool) (x : BitString ℓ) (side : Fin 2) :
    (queryLayer2 src).eval (oracleInterpretation A)
      ((constLayer ℓ).eval (oracleInterpretation A) x) side =
      A.slice q (substitute (src side) x) := by
  unfold queryLayer2
  simp only [Circuit.eval_pi, Circuit.eval_oneGate, eval_constLayer_idx]
  rfl

private def xorNonSolSrcBit (ℓ bitM : ℕ) (a b : Fin (2 ^ bitM)) :
    Fin 2 → Fin (bitM + ℓ + 1) → Source ℓ :=
  let aBits := (BitString.equivFin bitM).symm a
  let bBits := (BitString.equivFin bitM).symm b
  fun side k =>
    if h0 : k.val = 0 then
      .inr (decide (side = 1))
    else if h1 : k.val < 1 + bitM then
      .inr (if side = 0 then aBits ⟨k.val - 1, by omega⟩ else bBits ⟨k.val - 1, by omega⟩)
    else
      .inl ⟨k.val - (1 + bitM), by omega⟩

/-- Oracle circuit computing `x ↦ (X a x) ⊕ (Y b x)` on `{0, 1}^ℓ` when `A` encodes `(X, Y)` via
`encodeXorSliceBit ℓ bitM` at arity `bitM + ℓ + 1`. -/
def xorNonSolCircuitBit (ℓ bitM : ℕ) (a b : Fin (2 ^ bitM)) : Circuit oracleSignature ℓ 1 :=
  (xor2Circuit.mapOp toOracle).comp ((queryLayer2 (xorNonSolSrcBit ℓ bitM a b)).comp (constLayer ℓ))

/-- Wire size of `xorNonSolCircuitBit ℓ bitM a b` is `2 * (bitM + ℓ + 1) + 6`. -/
theorem wireSize_xorNonSolCircuitBit (ℓ bitM : ℕ) (a b : Fin (2 ^ bitM)) :
    oracleCircuitWireSize (xorNonSolCircuitBit ℓ bitM a b) = 2 * (bitM + ℓ + 1) + 6 := by
  have hpos : 1 ≤ bitM + ℓ + 1 := by omega
  have hxor : (xor2Circuit.mapOp toOracle).program.cost oracleGateWeight = 4 :=
    wireSize_xor2Circuit_mapOp
  unfold xorNonSolCircuitBit
  rw [oracleCircuitWireSize_eq_cost, Circuit.cost_program_comp, Circuit.cost_program_comp,
    cost_constLayer_oracleGateWeight, cost_queryLayer2 hpos, hxor]
  ring

/-- `xorNonSolCircuitBit` evaluates to `(X a (equivFin x)) ⊕ (Y b (equivFin x))` under any oracle
`A` whose slice at arity `bitM + ℓ + 1` equals `encodeXorSliceBit ℓ bitM X Y`. -/
theorem eval_xorNonSolCircuitBit (ℓ bitM : ℕ) (A : Language Bool)
    (X Y : XorList (2 ^ ℓ) (2 ^ bitM))
    (hslice : A.slice (bitM + ℓ + 1) = encodeXorSliceBit ℓ bitM X Y)
    (a b : Fin (2 ^ bitM)) (x : BitString ℓ) :
    (xorNonSolCircuitBit ℓ bitM a b).eval (oracleInterpretation A) x 0 =
      xor (X a (BitString.equivFin ℓ x)) (Y b (BitString.equivFin ℓ x)) := by
  unfold xorNonSolCircuitBit
  simp only [Circuit.eval_comp, Circuit.eval_mapOp (I := interpretation)]
  have hq0 : (queryLayer2 (xorNonSolSrcBit ℓ bitM a b)).eval (oracleInterpretation A)
      ((constLayer ℓ).eval (oracleInterpretation A) x) (0 : Fin 2) =
      X a (BitString.equivFin ℓ x) := by
    rw [eval_queryLayer2, hslice]
    unfold encodeXorSliceBit encodeXorHalfBit
    have hside : substitute (xorNonSolSrcBit ℓ bitM a b 0) x (0 : Fin (bitM + ℓ + 1)) = false := by
      simp [substitute, xorNonSolSrcBit]
    have hidx : (fun j : Fin bitM =>
        Fin.tail (substitute (xorNonSolSrcBit ℓ bitM a b 0) x) ⟨j.val, by omega⟩) =
        (BitString.equivFin bitM).symm a := by
      funext j
      have hlt1 : j.val + 1 < 1 + bitM := by omega
      simp [Fin.tail, substitute, xorNonSolSrcBit, hlt1]
    have hx : (fun j : Fin ℓ =>
        Fin.tail (substitute (xorNonSolSrcBit ℓ bitM a b 0) x) ⟨bitM + j.val, by omega⟩) = x := by
      funext j
      have hne1 : ¬(bitM + j.val + 1 < 1 + bitM) := by omega
      have hsub : bitM + j.val + 1 - (1 + bitM) = j.val := by omega
      simp [Fin.tail, substitute, xorNonSolSrcBit, hne1, hsub]
    simp [hside, hidx, hx]
  have hq1 : (queryLayer2 (xorNonSolSrcBit ℓ bitM a b)).eval (oracleInterpretation A)
      ((constLayer ℓ).eval (oracleInterpretation A) x) (1 : Fin 2) =
      Y b (BitString.equivFin ℓ x) := by
    rw [eval_queryLayer2, hslice]
    unfold encodeXorSliceBit encodeXorHalfBit
    have hside : substitute (xorNonSolSrcBit ℓ bitM a b 1) x (0 : Fin (bitM + ℓ + 1)) = true := by
      simp [substitute, xorNonSolSrcBit]
    have hidx : (fun j : Fin bitM =>
        Fin.tail (substitute (xorNonSolSrcBit ℓ bitM a b 1) x) ⟨j.val, by omega⟩) =
        (BitString.equivFin bitM).symm b := by
      funext j
      have hlt1 : j.val + 1 < 1 + bitM := by omega
      simp [Fin.tail, substitute, xorNonSolSrcBit, hlt1]
    have hx : (fun j : Fin ℓ =>
        Fin.tail (substitute (xorNonSolSrcBit ℓ bitM a b 1) x) ⟨bitM + j.val, by omega⟩) = x := by
      funext j
      have hne1 : ¬(bitM + j.val + 1 < 1 + bitM) := by omega
      have hsub : bitM + j.val + 1 - (1 + bitM) = j.val := by omega
      simp [Fin.tail, substitute, xorNonSolSrcBit, hne1, hsub]
    simp [hside, hidx, hx]
  have hvec : (queryLayer2 (xorNonSolSrcBit ℓ bitM a b)).eval (oracleInterpretation A)
      ((constLayer ℓ).eval (oracleInterpretation A) x) =
      ![X a (BitString.equivFin ℓ x), Y b (BitString.equivFin ℓ x)] := by
    funext i
    fin_cases i
    · exact hq0
    · exact hq1
  rw [hvec]
  exact eval_xor2Circuit _ _

/-! ### Padded Non-Solution Circuits, Sequential Protocol Depth, and König's Lemma -/

/-- Pad a length-`ℓ` bitstring to length `ℓ'` (`ℓ ≤ ℓ'`) by appending `false` bits. -/
@[expose]
def padBitString (ℓ ℓ' : ℕ) (_hℓ : ℓ ≤ ℓ') (x : BitString ℓ) : BitString ℓ' :=
  fun i => if h : i.val < ℓ then x ⟨i.val, h⟩ else false

/-- Lift a Boolean truth table `f : BitString ℓ → Bool` to `BitString (2 ^ ℓ')` (`ℓ ≤ ℓ'`) by
evaluating `f` on the first `ℓ` bits of each `ℓ'`-bit input. -/
@[expose]
def padTruthTable (ℓ ℓ' : ℕ) (hℓ : ℓ ≤ ℓ') (f : BitString ℓ → Bool) : BitString (2 ^ ℓ') :=
  fun ix =>
    let u := (BitString.equivFin ℓ').symm ix
    f fun j => u ⟨j.val, lt_of_lt_of_le j.isLt hℓ⟩

theorem padTruthTable_padBitString (ℓ ℓ' : ℕ) (hℓ : ℓ ≤ ℓ') (f : BitString ℓ → Bool)
    (x : BitString ℓ) :
    padTruthTable ℓ ℓ' hℓ f (BitString.equivFin ℓ' (padBitString ℓ ℓ' hℓ x)) = f x := by
  dsimp only [padTruthTable]
  rw [(BitString.equivFin ℓ').symm_apply_apply]
  congr 1
  funext j
  simp [padBitString, j.isLt]

private def xorNonSolSrcPad (ℓ ℓ' : ℕ) (bitM : ℕ) (a b : Fin (2 ^ bitM)) :
    Fin 2 → Fin (bitM + ℓ' + 1) → Source ℓ :=
  let aBits := (BitString.equivFin bitM).symm a
  let bBits := (BitString.equivFin bitM).symm b
  fun side k =>
    if h0 : k.val = 0 then
      .inr (decide (side = 1))
    else if h1 : k.val < 1 + bitM then
      .inr (if side = 0 then aBits ⟨k.val - 1, by omega⟩ else bBits ⟨k.val - 1, by omega⟩)
    else if h2 : k.val < 1 + bitM + ℓ then
      .inl ⟨k.val - (1 + bitM), by omega⟩
    else
      .inr false

/-- Padded `A`-oracle circuit on `ℓ` inputs computing `x ↦ (X a (pad x)) ⊕ (Y b (pad x))` when `A`
encodes `(X, Y)` via `encodeXorSliceBit ℓ' bitM` at arity `bitM + ℓ' + 1` (`ℓ ≤ ℓ'`). -/
def xorNonSolCircuitPad (ℓ ℓ' : ℕ) (_hℓ : ℓ ≤ ℓ') (bitM : ℕ) (a b : Fin (2 ^ bitM)) :
    Circuit oracleSignature ℓ 1 :=
  (xor2Circuit.mapOp toOracle).comp
    ((queryLayer2 (xorNonSolSrcPad ℓ ℓ' bitM a b)).comp (constLayer ℓ))

/-- Wire size of `xorNonSolCircuitPad ℓ ℓ' hℓ bitM a b` is `2 * (bitM + ℓ' + 1) + 6`. -/
theorem wireSize_xorNonSolCircuitPad (ℓ ℓ' : ℕ) (hℓ : ℓ ≤ ℓ') (bitM : ℕ) (a b : Fin (2 ^ bitM)) :
    oracleCircuitWireSize (xorNonSolCircuitPad ℓ ℓ' hℓ bitM a b) = 2 * (bitM + ℓ' + 1) + 6 := by
  have hpos : 1 ≤ bitM + ℓ' + 1 := by omega
  have hxor : (xor2Circuit.mapOp toOracle).program.cost oracleGateWeight = 4 :=
    wireSize_xor2Circuit_mapOp
  unfold xorNonSolCircuitPad
  rw [oracleCircuitWireSize_eq_cost, Circuit.cost_program_comp, Circuit.cost_program_comp,
    cost_constLayer_oracleGateWeight, cost_queryLayer2 hpos, hxor]
  ring

/-- `xorNonSolCircuitPad` evaluates to `(X a (equivFin (pad x))) ⊕ (Y b (equivFin (pad x)))`. -/
theorem eval_xorNonSolCircuitPad (ℓ ℓ' : ℕ) (hℓ : ℓ ≤ ℓ') (bitM : ℕ) (A : Language Bool)
    (X Y : XorList (2 ^ ℓ') (2 ^ bitM))
    (hslice : A.slice (bitM + ℓ' + 1) = encodeXorSliceBit ℓ' bitM X Y)
    (a b : Fin (2 ^ bitM)) (x : BitString ℓ) :
    (xorNonSolCircuitPad ℓ ℓ' hℓ bitM a b).eval (oracleInterpretation A) x 0 =
      xor (X a (BitString.equivFin ℓ' (padBitString ℓ ℓ' hℓ x)))
        (Y b (BitString.equivFin ℓ' (padBitString ℓ ℓ' hℓ x))) := by
  unfold xorNonSolCircuitPad
  simp only [Circuit.eval_comp, Circuit.eval_mapOp (I := interpretation)]
  have hq0 : (queryLayer2 (xorNonSolSrcPad ℓ ℓ' bitM a b)).eval (oracleInterpretation A)
      ((constLayer ℓ).eval (oracleInterpretation A) x) (0 : Fin 2) =
      X a (BitString.equivFin ℓ' (padBitString ℓ ℓ' hℓ x)) := by
    rw [eval_queryLayer2, hslice]
    unfold encodeXorSliceBit encodeXorHalfBit
    have hside : substitute (xorNonSolSrcPad ℓ ℓ' bitM a b 0) x (0 : Fin (bitM + ℓ' + 1)) =
        false := by simp [substitute, xorNonSolSrcPad]
    have hidx : (fun j : Fin bitM =>
        Fin.tail (substitute (xorNonSolSrcPad ℓ ℓ' bitM a b 0) x) ⟨j.val, by omega⟩) =
        (BitString.equivFin bitM).symm a := by
      funext j
      have hlt1 : j.val + 1 < 1 + bitM := by omega
      simp [Fin.tail, substitute, xorNonSolSrcPad, hlt1]
    have hx : (fun j : Fin ℓ' =>
        Fin.tail (substitute (xorNonSolSrcPad ℓ ℓ' bitM a b 0) x) ⟨bitM + j.val, by omega⟩) =
        padBitString ℓ ℓ' hℓ x := by
      funext j
      have hne1 : ¬(bitM + j.val + 1 < 1 + bitM) := by omega
      by_cases hj : j.val < ℓ
      · have hlt2 : bitM + j.val + 1 < 1 + bitM + ℓ := by omega
        have hsub : bitM + j.val + 1 - (1 + bitM) = j.val := by omega
        simp [Fin.tail, substitute, xorNonSolSrcPad, padBitString, hne1, hj, hlt2, hsub]
      · have hge2 : ¬(bitM + j.val + 1 < 1 + bitM + ℓ) := by omega
        simp [Fin.tail, substitute, xorNonSolSrcPad, padBitString, hne1, hj, hge2]
    simp [hside, hidx, hx]
  have hq1 : (queryLayer2 (xorNonSolSrcPad ℓ ℓ' bitM a b)).eval (oracleInterpretation A)
      ((constLayer ℓ).eval (oracleInterpretation A) x) (1 : Fin 2) =
      Y b (BitString.equivFin ℓ' (padBitString ℓ ℓ' hℓ x)) := by
    rw [eval_queryLayer2, hslice]
    unfold encodeXorSliceBit encodeXorHalfBit
    have hside : substitute (xorNonSolSrcPad ℓ ℓ' bitM a b 1) x (0 : Fin (bitM + ℓ' + 1)) =
        true := by simp [substitute, xorNonSolSrcPad]
    have hidx : (fun j : Fin bitM =>
        Fin.tail (substitute (xorNonSolSrcPad ℓ ℓ' bitM a b 1) x) ⟨j.val, by omega⟩) =
        (BitString.equivFin bitM).symm b := by
      funext j
      have hlt1 : j.val + 1 < 1 + bitM := by omega
      simp [Fin.tail, substitute, xorNonSolSrcPad, hlt1]
    have hx : (fun j : Fin ℓ' =>
        Fin.tail (substitute (xorNonSolSrcPad ℓ ℓ' bitM a b 1) x) ⟨bitM + j.val, by omega⟩) =
        padBitString ℓ ℓ' hℓ x := by
      funext j
      have hne1 : ¬(bitM + j.val + 1 < 1 + bitM) := by omega
      by_cases hj : j.val < ℓ
      · have hlt2 : bitM + j.val + 1 < 1 + bitM + ℓ := by omega
        have hsub : bitM + j.val + 1 - (1 + bitM) = j.val := by omega
        simp [Fin.tail, substitute, xorNonSolSrcPad, padBitString, hne1, hj, hlt2, hsub]
      · have hge2 : ¬(bitM + j.val + 1 < 1 + bitM + ℓ) := by omega
        simp [Fin.tail, substitute, xorNonSolSrcPad, padBitString, hne1, hj, hge2]
    simp [hside, hidx, hx]
  have hvec : (queryLayer2 (xorNonSolSrcPad ℓ ℓ' bitM a b)).eval (oracleInterpretation A)
      ((constLayer ℓ).eval (oracleInterpretation A) x) =
      ![X a (BitString.equivFin ℓ' (padBitString ℓ ℓ' hℓ x)),
        Y b (BitString.equivFin ℓ' (padBitString ℓ ℓ' hℓ x))] := by
    funext i
    fin_cases i
    · exact hq0
    · exact hq1
  rw [hvec]
  exact eval_xor2Circuit _ _

/-- Depth of `Protocol.runAll ps g` is at most the sum of the depths of `ps i`. -/
theorem depth_runAll_sum_le {X Y Z Z' : Type*} :
    ∀ {k : ℕ} (ps : Fin k → Cslib.Communication.Protocol X Y Z) (g : (Fin k → Z) → Z'),
      (Cslib.Communication.Protocol.runAll ps g).depth ≤ ∑ i : Fin k, (ps i).depth
  | 0, _, _ => by simp [Cslib.Communication.Protocol.runAll]
  | _ + 1, ps, g => by
    change ((ps 0).bind fun z =>
      Cslib.Communication.Protocol.runAll (Fin.tail ps) fun v => g (Fin.cons z v)).depth ≤ _
    rw [Fin.sum_univ_succ]
    exact Cslib.Communication.Protocol.depth_bind_le fun _ =>
      depth_runAll_sum_le (Fin.tail ps) _

/-- **König's lemma for finite-branching prefix families**: given finite spaces `S : ℕ → Type*`
and a downward-closed predicate `Good` on finite prefixes that is inhabited at every horizon `N`,
there exists an infinite sequence `f : ∀ i : ℕ, S i` every finite prefix of which satisfies
`Good`. -/
theorem koenig_infinite_branch {S : ℕ → Type*} [∀ i, Finite (S i)]
    (Good : ∀ N : ℕ, (∀ i : Fin N, S i) → Prop)
    (hdown : ∀ {N : ℕ} (p : ∀ i : Fin (N + 1), S i),
      Good (N + 1) p → Good N (fun i => p i.castSucc))
    (hnonempty : ∀ N : ℕ, ∃ p : ∀ i : Fin N, S i, Good N p) :
    ∃ f : ∀ i : ℕ, S i, ∀ N : ℕ, Good N (fun i => f i.val) := by
  classical
  have _ : ∀ i, Fintype (S i) := fun i => Fintype.ofFinite (S i)
  have hdown_le : ∀ {N M : ℕ} (hNM : N ≤ M) (q : ∀ i : Fin M, S i),
      Good M q → Good N (fun i => q ⟨i.val, lt_of_lt_of_le i.isLt hNM⟩) := by
    intro N M hNM
    induction M with
    | zero =>
      intro q hq
      have hN0 : N = 0 := Nat.eq_zero_of_le_zero hNM
      subst hN0
      exact hq
    | succ M ih =>
      intro q hq
      rcases eq_or_lt_of_le hNM with rfl | hlt
      · exact hq
      · exact ih (Nat.le_of_lt_succ hlt) (fun i => q i.castSucc) (hdown q hq)
  let HasAllExt {N : ℕ} (p : ∀ i : Fin N, S i) : Prop :=
    ∀ M (hNM : N ≤ M), ∃ q : ∀ i : Fin M, S i,
      Good M q ∧ ∀ i : Fin N, q ⟨i.val, lt_of_lt_of_le i.isLt hNM⟩ = p i
  have hbase : HasAllExt (N := 0) (fun i => i.elim0) := fun M _ =>
    let ⟨q, hq⟩ := hnonempty M
    ⟨q, hq, fun i => i.elim0⟩
  have hstep : ∀ {N : ℕ} (p : ∀ i : Fin N, S i),
      HasAllExt p → ∃ x : S N, HasAllExt (Fin.lastCases x p) := by
    intro N p hp
    by_contra hall
    push Not at hall
    have hfail : ∀ x : S N, ∃ M, ∃ hM : N + 1 ≤ M, ∀ q : ∀ i : Fin M, S i,
        Good M q → ¬∀ i : Fin (N + 1),
          q ⟨i.val, lt_of_lt_of_le i.isLt hM⟩ = Fin.lastCases x p i := by
      intro x
      have hx := hall x
      dsimp only [HasAllExt] at hx
      push Not at hx
      obtain ⟨M, hM, hno⟩ := hx
      exact ⟨M, hM, fun q hq hall => by obtain ⟨i, hi⟩ := hno q hq; exact hi (hall i)⟩
    let badM (x : S N) : ℕ := (hfail x).choose
    have hbadM_ge : ∀ x : S N, N + 1 ≤ badM x := fun x => (hfail x).choose_spec.choose
    have hbadM_no : ∀ x : S N, ∀ q : ∀ i : Fin (badM x), S i, Good (badM x) q →
        ¬∀ i : Fin (N + 1),
          q ⟨i.val, lt_of_lt_of_le i.isLt (hbadM_ge x)⟩ = Fin.lastCases x p i :=
      fun x => (hfail x).choose_spec.choose_spec
    let Mmax : ℕ := (Finset.univ : Finset (S N)).sup badM + (N + 1)
    obtain ⟨q, hqGood, hqExt⟩ := hp Mmax (by omega)
    let xStar : S N := q ⟨N, by omega⟩
    have hle_Mmax : badM xStar ≤ Mmax :=
      le_trans (Finset.le_sup (Finset.mem_univ xStar)) (Nat.le_add_right _ _)
    let q' : ∀ i : Fin (badM xStar), S i :=
      fun i => q ⟨i.val, lt_of_lt_of_le i.isLt hle_Mmax⟩
    have hq'_good : Good (badM xStar) q' := hdown_le hle_Mmax q hqGood
    apply hbadM_no xStar q' hq'_good
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.lastCases_last, Fin.val_last, q', xStar]
    · intro j
      simp only [Fin.lastCases_castSucc, Fin.val_castSucc, q']
      exact hqExt j
  let build : ∀ N : ℕ, {p : ∀ i : Fin N, S i // HasAllExt p} := fun N =>
    Nat.rec (motive := fun N => {p : ∀ i : Fin N, S i // HasAllExt p})
      ⟨fun i => i.elim0, hbase⟩
      (fun _ ih => ⟨Fin.lastCases (hstep ih.1 ih.2).choose ih.1, (hstep ih.1 ih.2).choose_spec⟩) N
  have hbuild_agree : ∀ {N M : ℕ} (hNM : N ≤ M) (i : Fin N),
      (build M).1 ⟨i.val, lt_of_lt_of_le i.isLt hNM⟩ = (build N).1 i := by
    intro N M hNM
    induction M with
    | zero =>
      intro i
      have hN0 : N = 0 := Nat.eq_zero_of_le_zero hNM
      subst hN0
      exact i.elim0
    | succ M ih =>
      intro i
      rcases eq_or_lt_of_le hNM with rfl | hlt
      · rfl
      · have hle : N ≤ M := Nat.le_of_lt_succ hlt
        have hstep_eq : (build (M + 1)).1 =
            Fin.lastCases (motive := fun i : Fin (M + 1) => S i.val)
              (hstep (build M).1 (build M).2).choose (build M).1 := rfl
        rw [hstep_eq]
        exact (Fin.lastCases_castSucc (⟨i.val, lt_of_lt_of_le i.isLt hle⟩ : Fin M)).trans
          (ih hle i)
  let f : ∀ i : ℕ, S i := fun i => (build (i + 1)).1 (Fin.last i)
  refine ⟨f, fun N => ?_⟩
  have hpref_eq : (fun i : Fin N => f i.val) = (build N).1 := by
    funext i
    have h := hbuild_agree (Nat.succ_le_of_lt i.isLt) (Fin.last i.val)
    simpa [f] using h.symm
  rw [hpref_eq]
  obtain ⟨q, hqGood, hqEq⟩ := (build N).2 N le_rfl
  have hq_self : q = (build N).1 := by
    funext i
    exact hqEq i
  exact hq_self ▸ hqGood

/-! ### Finiteness of Fixed-State `MultiTapePTM`s -/

private def signToFin3 : SignType → Fin 3
  | .neg => 0
  | .zero => 1
  | .pos => 2

private theorem signToFin3_inj : Function.Injective signToFin3 := by
  intro a b h
  cases a <;> cases b <;> simp_all [signToFin3]

private def machActionEnc (k m : ℕ) :
    MultiTapeMachine.Action k Bool (Fin m) Unit →
      (Fin 3 × (Fin k → Option (Option Bool) × Fin 3) × Option Bool × Option (Fin m) ×
        Option Bool × Fin 3) ⊕ Fin m
  | .step a qs am =>
    Sum.inl (signToFin3 a.inputTape, fun i => ((a.workTapes i).1, signToFin3 (a.workTapes i).2),
      a.output, a.state, qs (), signToFin3 (am ()))
  | .query _ q => Sum.inr q

private theorem machActionEnc_inj (k m : ℕ) : Function.Injective (machActionEnc k m) := by
  intro x y h
  cases x with
  | step a₁ qs₁ am₁ =>
    cases y with
    | query _ _ => cases h
    | step a₂ qs₂ am₂ =>
      simp only [machActionEnc, Sum.inl.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      have ha : a₁ = a₂ := by
        cases a₁; cases a₂
        congr 1
        · exact signToFin3_inj h1
        · funext i
          have hi := congrFun h2 i
          simp only [Prod.mk.injEq] at hi
          exact Prod.ext hi.1 (signToFin3_inj hi.2)
      have hqs : qs₁ = qs₂ := funext fun u => by cases u; exact h5
      have ham : am₁ = am₂ := funext fun u => by cases u; exact signToFin3_inj h6
      subst ha hqs ham
      rfl
  | query o₁ q₁ =>
    cases y with
    | step _ _ _ => cases h
    | query o₂ q₂ =>
      cases o₁; cases o₂
      simp only [machActionEnc, Sum.inr.injEq] at h
      subst h
      rfl

/-- Every finite-control `MultiTapePTM k Bool (Fin m) Unit` belongs to a finite (hence countable)
type. -/
theorem finite_multiTapePTM (k m : ℕ) : Finite (MultiTapePTM k Bool (Fin m) Unit) := by
  classical
  have hdom : Fintype (Fin m × Option Bool × (Fin k → Option Bool) × Option Bool × Bool) :=
    inferInstance
  have hcod : Fintype ((Fin 3 × (Fin k → Option (Option Bool) × Fin 3) × Option Bool ×
      Option (Fin m) × Option Bool × Fin 3) ⊕ Fin m) :=
    inferInstance
  have htot : Fintype (Fin m ×
      ((Fin m × Option Bool × (Fin k → Option Bool) × Option Bool × Bool) →
        (Fin 3 × (Fin k → Option (Option Bool) × Fin 3) × Option Bool ×
          Option (Fin m) × Option Bool × Fin 3) ⊕ Fin m)) :=
    @instFintypeProd _ _ inferInstance
      (@Pi.instFintype _ _ (Classical.decEq _) hdom (fun _ => hcod))
  have hfin : Finite (Fin m ×
      ((Fin m × Option Bool × (Fin k → Option Bool) × Option Bool × Bool) →
        (Fin 3 × (Fin k → Option (Option Bool) × Fin 3) × Option Bool ×
          Option (Fin m) × Option Bool × Fin 3) ⊕ Fin m)) :=
    @Finite.of_fintype _ htot
  let enc : MultiTapePTM k Bool (Fin m) Unit →
      Fin m × ((Fin m × Option Bool × (Fin k → Option Bool) × Option Bool × Bool) →
        (Fin 3 × (Fin k → Option (Option Bool) × Fin 3) × Option Bool × Option (Fin m) ×
          Option Bool × Fin 3) ⊕ Fin m) :=
    fun M => (M.initial, fun ⟨st, inp, work, ans, b⟩ =>
      machActionEnc k m (M.tr st inp work (fun _ => ans) b))
  refine @Finite.of_injective _ _ hfin enc ?_
  intro M₁ M₂ h
  have hinit : M₁.initial = M₂.initial := congrArg Prod.fst h
  have htr : (fun x : Fin m × Option Bool × (Fin k → Option Bool) × Option Bool × Bool =>
      machActionEnc k m (M₁.tr x.1 x.2.1 x.2.2.1 (fun _ => x.2.2.2.1) x.2.2.2.2)) =
      (fun x : Fin m × Option Bool × (Fin k → Option Bool) × Option Bool × Bool =>
      machActionEnc k m (M₂.tr x.1 x.2.1 x.2.2.1 (fun _ => x.2.2.2.1) x.2.2.2.2)) :=
    congrArg Prod.snd h
  refine MultiTapeMachine.ext hinit ?_
  funext st inp work ans b
  have hfun : (fun _ : Unit => ans ()) = ans := funext fun u => by cases u; rfl
  have heq := congrFun htr (st, inp, work, ans (), b)
  dsimp only at heq
  rw [hfun] at heq
  exact machActionEnc_inj k m heq

end Papers.lipics_itcs_2026_37
