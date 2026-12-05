module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyi Yang, Wenji Fang, Chen Chen, Zhiyao
   Xie, Hongce Zhang, "CircuitProver: Agentic Lean 4 Theorem Proving with Reusable Circuit Proof
   Library for Hardware Verification", arXiv:2607.27259, https://arxiv.org/abs/2607.27259.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27259.BlockArithmetic
public import Papers.arxiv_2607_27259.TransitionSystem

/-!
# Carry-Skip Adder Case Study and Reusable Blocked-Adder Verification

This module formalizes the complete four-phase Carry-Skip Adder correctness proof and its
reusable blocked-adder proof pattern from `arXiv:2607.27259` (`Section: Case Study: Proving
Carry-Skip Adder`, `main.tex:533-588`, and `Section: Phase III`, `main.tex:522-530`).

## Main definitions

- `Papers.arxiv_2607_27259.AdderOutput`, `AdderInput`, `BlockAdderGeometry`: typed bit-vector
  adder interfaces and well-formed blocked-adder geometry (`0 < b`, `b ∣ w`).
- `Papers.arxiv_2607_27259.adderSpec`: widened `(w + 1)`-bit specification returning the low
  `w` bits and bit `w` of `A + B + cin` (`main.tex:549-550`).
- `Papers.arxiv_2607_27259.blockedAdderImpl`, `IsBlockAdderCorrect`: generic low-to-high
  `List.foldl` blocked-adder skeleton and one-block arithmetic correctness obligation
  (`main.tex:550-552, 586-587`).
- `Papers.arxiv_2607_27259.csaBlock`, `csaImpl`, `csaHardware`: the parameterized Carry-Skip
  Adder implementation with skip multiplexer (`main.tex:537, 555-562`).
- `Papers.arxiv_2607_27259.rippleBlock`, `rippleBlockedImpl`: a second blocked adder reusing
  the exact same library lifting theorem (`main.tex:586-587`).

## Main results

- `Papers.arxiv_2607_27259.blockedAdder_impl_eq_spec`: reusable module-independent theorem
  lifting any one-block correctness proof to full-width `impl = spec` (`main.tex:523, 564-576,
  586-587`).
- `Papers.arxiv_2607_27259.csaBlock_correct`: Phase 2 block correctness covering both skip and
  non-skip multiplexer paths (`main.tex:555-562`).
- `Papers.arxiv_2607_27259.csa_impl_eq_spec`: Phase 1–4 main case-study theorem proving
  `csaImpl w b a b_in cin = adderSpec a b_in cin` for all `b ∣ w` (`main.tex:549-576`).
- `Papers.arxiv_2607_27259.rippleBlocked_impl_eq_spec` and `csaImpl_eq_rippleBlockedImpl`:
  demonstration of cross-design library reuse (`main.tex:586-587`).
-/

public section

namespace Papers.arxiv_2607_27259

/-! ### Adder Interfaces and Specification -/

section Interfaces

/-- Output record of a `w`-bit adder containing the `w`-bit sum and 1-bit carry-out
(`main.tex:549-550, 572-575`). -/
@[ext]
structure AdderOutput (w : ℕ) where
  /-- Low `w` sum bits. -/
  sum : BitVec w
  /-- Carry-out bit (bit `w` of the widened sum). -/
  cout : Bool

/-- Input bundle of a `w`-bit adder (`main.tex:537, 549-550`). -/
@[ext]
structure AdderInput (w : ℕ) where
  /-- First `w`-bit operand `A`. -/
  lhs : BitVec w
  /-- Second `w`-bit operand `B`. -/
  rhs : BitVec w
  /-- Incoming carry bit `cin`. -/
  cin : Bool

/-- Well-formed blocked-adder geometry specifying total width `w`, positive block size `b`, and
divisibility `b ∣ w` so operands split cleanly into `n = w / b` blocks (`main.tex:537`). -/
@[ext]
structure BlockAdderGeometry where
  /-- Total operand bit-width `w`. -/
  width : ℕ
  /-- Per-block bit-width `b`. -/
  blockWidth : ℕ
  /-- Positivity of block width `b` guarding `n = w / b`. -/
  blockWidth_pos : 0 < blockWidth
  /-- Exact divisibility `b ∣ w` so `n * b = w`. -/
  blockWidth_dvd : blockWidth ∣ width

/-- Number of blocks `n = w / b` of a `BlockAdderGeometry`. -/
def BlockAdderGeometry.numBlocks (g : BlockAdderGeometry) : ℕ :=
  g.width / g.blockWidth

/-- Product of block count and block width recovers the total width `w`. -/
theorem BlockAdderGeometry.numBlocks_mul_blockWidth (g : BlockAdderGeometry) :
    g.numBlocks * g.blockWidth = g.width :=
  Nat.div_mul_cancel g.blockWidth_dvd

/-- Specification of a `w`-bit adder (`main.tex:549-550, 568-575`): returns the low `w` bits and
bit `w` of the widened `(w + 1)`-bit sum `A + B + cin`. -/
def adderSpec {w : ℕ} (a b : BitVec w) (cin : Bool) : AdderOutput w where
  sum := (widenedSum a b cin).setWidth w
  cout := (widenedSum a b cin).getLsbD w

/-- Natural-number value of the specification sum field. -/
theorem adderSpec_sum_toNat {w : ℕ} (a b : BitVec w) (cin : Bool) :
    (adderSpec a b cin).sum.toNat = (a.toNat + b.toNat + cin.toNat) % 2 ^ w :=
  widenedSum_setWidth_toNat a b cin

/-- Natural-number value of the specification carry-out field. -/
theorem adderSpec_cout_toNat {w : ℕ} (a b : BitVec w) (cin : Bool) :
    (adderSpec a b cin).cout.toNat = (a.toNat + b.toNat + cin.toNat) / 2 ^ w :=
  widenedSum_getLsbD_top_toNat a b cin

end Interfaces

/-! ### Generic Blocked-Adder Skeleton and Reusable Library Closure -/

section GenericBlockedAdder

private theorem bool_eq_of_toNat_eq {x y : Bool} (h : x.toNat = y.toNat) : x = y := by
  cases x <;> cases y <;> simp_all

/-- One-block arithmetic correctness obligation (`main.tex:558-560, 586-587`): a `b`-bit block
operator computes `(A_k + B_k + C_k) mod 2^b` as its sum and `(A_k + B_k + C_k) / 2^b` as its
outgoing carry. -/
def IsBlockAdderCorrect {b : ℕ} (blockOp : BitVec b → BitVec b → Bool → BitVec b × Bool) : Prop :=
  ∀ (x y : BitVec b) (c : Bool),
    (blockOp x y c).1.toNat = (x.toNat + y.toNat + c.toNat) % 2 ^ b ∧
    (blockOp x y c).2.toNat = (x.toNat + y.toNat + c.toNat) / 2 ^ b

/-- Characterization of `IsBlockAdderCorrect`. -/
theorem isBlockAdderCorrect_iff {b : ℕ}
    (blockOp : BitVec b → BitVec b → Bool → BitVec b × Bool) :
    IsBlockAdderCorrect blockOp ↔
      ∀ (x y : BitVec b) (c : Bool),
        (blockOp x y c).1.toNat = (x.toNat + y.toNat + c.toNat) % 2 ^ b ∧
        (blockOp x y c).2.toNat = (x.toNat + y.toNat + c.toNat) / 2 ^ b := by
  rfl

/-- Per-block step binding operand slices `A_k`, `B_k` into a `BlockFoldAcc` step function. -/
def blockedAdderStep {w b : ℕ} (blockOp : BitVec b → BitVec b → Bool → BitVec b × Bool)
    (a b_in : BitVec w) (c : Bool) (k : ℕ) : BitVec b × Bool :=
  blockOp (a.extractLsb' (k * b) b) (b_in.extractLsb' (k * b) b) c

/-- Evaluation equation for `blockedAdderStep`. -/
theorem blockedAdderStep_eq_blockOp {w b : ℕ}
    (blockOp : BitVec b → BitVec b → Bool → BitVec b × Bool)
    (a b_in : BitVec w) (c : Bool) (k : ℕ) :
    blockedAdderStep blockOp a b_in c k =
      blockOp (a.extractLsb' (k * b) b) (b_in.extractLsb' (k * b) b) c := by
  rfl

/-- Low-to-high `List.foldl` execution of a blocked adder over `w / b` blocks (`main.tex:550-552`),
recording the running carry, carry sequence `C_0, ..., C_n`, and block sums `s_0, ..., s_{n-1}`. -/
def blockedAdderRun (w b : ℕ) (blockOp : BitVec b → BitVec b → Bool → BitVec b × Bool)
    (a b_in : BitVec w) (cin : Bool) : BlockFoldAcc Bool (BitVec b) :=
  (List.range (w / b)).foldl (blockFoldStep (blockedAdderStep blockOp a b_in))
    (BlockFoldAcc.init cin)

/-- Full blocked-adder circuit output (`main.tex:550-552, 572-575`): packs the fold's block sums
via `packBlocksFold` and outputs the final carry. -/
def blockedAdderImpl (w b : ℕ) (blockOp : BitVec b → BitVec b → Bool → BitVec b × Bool)
    (a b_in : BitVec w) (cin : Bool) : AdderOutput w :=
  let st := blockedAdderRun w b blockOp a b_in cin
  { sum := packBlocksFold w b st.sumBlocks
    cout := st.carry }

/-- Sum-field projection of `blockedAdderImpl`. -/
theorem blockedAdderImpl_sum (w b : ℕ)
    (blockOp : BitVec b → BitVec b → Bool → BitVec b × Bool)
    (a b_in : BitVec w) (cin : Bool) :
    (blockedAdderImpl w b blockOp a b_in cin).sum =
      packBlocksFold w b (blockedAdderRun w b blockOp a b_in cin).sumBlocks := by
  rfl

/-- Carry-out projection of `blockedAdderImpl`. -/
theorem blockedAdderImpl_cout (w b : ℕ)
    (blockOp : BitVec b → BitVec b → Bool → BitVec b × Bool)
    (a b_in : BitVec w) (cin : Bool) :
    (blockedAdderImpl w b blockOp a b_in cin).cout =
      (blockedAdderRun w b blockOp a b_in cin).carry := by
  rfl

/-- Phase 3a fold read-back for any blocked adder (`main.tex:564-566, 583-584`). -/
theorem blockedAdder_fold_readback (w b : ℕ)
    (blockOp : BitVec b → BitVec b → Bool → BitVec b × Bool)
    (a b_in : BitVec w) (cin : Bool) :
    blockedAdderRun w b blockOp a b_in cin =
      { carry := carryRec (blockedAdderStep blockOp a b_in) cin (w / b)
        carries := List.ofFn (fun k : Fin (w / b + 1) ↦
          carryRec (blockedAdderStep blockOp a b_in) cin k.val)
        sumBlocks := List.ofFn (fun k : Fin (w / b) ↦
          blockSumRec (blockedAdderStep blockOp a b_in) cin k.val) } :=
  foldl_range_readback (blockedAdderStep blockOp a b_in) cin (w / b)

/-- Phase 3b full-width arithmetic lifting for any correct blocked adder
(`main.tex:566-569, 584-586`). -/
theorem blockedAdder_full_width_lift {w b : ℕ} (hdvd : b ∣ w)
    {blockOp : BitVec b → BitVec b → Bool → BitVec b × Bool}
    (hBlock : IsBlockAdderCorrect blockOp)
    (a b_in : BitVec w) (cin : Bool) :
    (blockedAdderImpl w b blockOp a b_in cin).sum.toNat =
        (a.toNat + b_in.toNat + cin.toNat) % 2 ^ w ∧
      (blockedAdderImpl w b blockOp a b_in cin).cout.toNat =
        (a.toNat + b_in.toNat + cin.toNat) / 2 ^ w := by
  have hMul : (w / b) * b = w := Nat.div_mul_cancel hdvd
  let stepFn := blockedAdderStep blockOp a b_in
  let C := carryRec stepFn cin
  let s := blockSumRec stepFn cin
  have hRead : blockedAdderRun w b blockOp a b_in cin =
      { carry := C (w / b)
        carries := List.ofFn (fun k : Fin (w / b + 1) ↦ C k.val)
        sumBlocks := List.ofFn (fun k : Fin (w / b) ↦ s k.val) } :=
    blockedAdder_fold_readback w b blockOp a b_in cin
  have hSumRec : ∀ k < w / b, (s k).toNat =
      ((a.extractLsb' (k * b) b).toNat + (b_in.extractLsb' (k * b) b).toNat +
        (C k).toNat) % 2 ^ b := by
    intro k _
    change (blockSumRec stepFn cin k).toNat = _
    rw [blockSumRec_eq]
    exact (hBlock (a.extractLsb' (k * b) b) (b_in.extractLsb' (k * b) b) (C k)).1
  have hCarryRec : ∀ k < w / b, (C (k + 1)).toNat =
      ((a.extractLsb' (k * b) b).toNat + (b_in.extractLsb' (k * b) b).toNat +
        (C k).toNat) / 2 ^ b := by
    intro k _
    change (carryRec stepFn cin (k + 1)).toNat = _
    rw [carryRec_succ]
    exact (hBlock (a.extractLsb' (k * b) b) (b_in.extractLsb' (k * b) b) (C k)).2
  have hClos := radix_two_pow_closure hMul a b_in cin (s := s) (C := C)
    (carryRec_zero stepFn cin) hSumRec hCarryRec
  have hPack :
      (packBlocksFold w b (List.ofFn (fun k : Fin (w / b) ↦ s k.val))).toNat =
        Nat.ofDigits (2 ^ b) (List.ofFn (fun k : Fin (w / b) ↦ (s k.val).toNat)) :=
    packBlocksFold_ofFn_toNat (le_of_eq hMul) s
  constructor
  · change (packBlocksFold w b (blockedAdderRun w b blockOp a b_in cin).sumBlocks).toNat = _
    rw [hRead, hPack, hClos.1]
  · change (blockedAdderRun w b blockOp a b_in cin).carry.toNat = _
    rw [hRead, hClos.2]

/-- Reusable module-independent blocked-adder closure theorem (`main.tex:523, 564-576, 586-587`):
for any block width `b ∣ w` and any block operator satisfying `IsBlockAdderCorrect`, the folded
and reverse-Horner packed circuit equals `adderSpec`. -/
theorem blockedAdder_impl_eq_spec {w b : ℕ} (hdvd : b ∣ w)
    {blockOp : BitVec b → BitVec b → Bool → BitVec b × Bool}
    (hBlock : IsBlockAdderCorrect blockOp)
    (a b_in : BitVec w) (cin : Bool) :
    blockedAdderImpl w b blockOp a b_in cin = adderSpec a b_in cin := by
  have hLift := blockedAdder_full_width_lift hdvd hBlock a b_in cin
  apply AdderOutput.ext
  · apply BitVec.eq_of_toNat_eq
    rw [hLift.1, adderSpec_sum_toNat]
  · exact bool_eq_of_toNat_eq (hLift.2.trans (adderSpec_cout_toNat a b_in cin).symm)

end GenericBlockedAdder

/-! ### Carry-Skip Adder Implementation and Four-Phase Proof -/

section CarrySkipAdder

/-- Single `b`-bit Carry-Skip Adder block (`main.tex:537, 555-562`): computes the `(b + 1)`-bit
widened sum of slices `x`, `y` and incoming carry `c`, outputs the low `b` bits as the block sum,
and uses a skip multiplexer that forwards `c` whenever `x ^^^ y = BitVec.allOnes b` and otherwise
selects bit `b` of the widened sum. -/
def csaBlock {b : ℕ} (x y : BitVec b) (c : Bool) : BitVec b × Bool :=
  let full : BitVec (b + 1) := widenedSum x y c
  let sumLow : BitVec b := full.setWidth b
  let propagate : Bool := (x ^^^ y) == BitVec.allOnes b
  let cout : Bool := if propagate then c else full.getLsbD b
  (sumLow, cout)

/-- Parameterized Carry-Skip Adder circuit implementation (`main.tex:537, 549-552, 572-575`). -/
def csaImpl (w b : ℕ) (a b_in : BitVec w) (cin : Bool) : AdderOutput w :=
  blockedAdderImpl w b csaBlock a b_in cin

/-- Semantic characterization of `csaImpl` as `blockedAdderImpl` instantiated with `csaBlock`. -/
theorem csaImpl_eq_blockedAdderImpl (w b : ℕ) (a b_in : BitVec w) (cin : Bool) :
    csaImpl w b a b_in cin = blockedAdderImpl w b csaBlock a b_in cin := by
  rfl

/-- Phase 2 (sum equation, `main.tex:559`): the low `b`-bit sum of `csaBlock` equals
`(x.toNat + y.toNat + c.toNat) % 2 ^ b`. -/
theorem csaBlock_sum_toNat {b : ℕ} (x y : BitVec b) (c : Bool) :
    (csaBlock x y c).1.toNat = (x.toNat + y.toNat + c.toNat) % 2 ^ b :=
  widenedSum_setWidth_toNat x y c

/-- Phase 2 (skip path, `main.tex:561-562, 580-583`): when `x ^^^ y = BitVec.allOnes b`, the skip
multiplexer forwards the incoming carry `c`. -/
theorem csaBlock_carry_skip {b : ℕ} {x y : BitVec b} (c : Bool)
    (hProp : x ^^^ y = BitVec.allOnes b) :
    (csaBlock x y c).2 = c := by
  simp only [csaBlock, hProp, beq_self_eq_true, ↓reduceIte]

/-- Phase 2 (non-skip path, `main.tex:560-561`): when `x ^^^ y ≠ BitVec.allOnes b`, the
multiplexer selects bit `b` of the widened sum. -/
theorem csaBlock_carry_nonskip {b : ℕ} {x y : BitVec b} (c : Bool)
    (hNoProp : x ^^^ y ≠ BitVec.allOnes b) :
    (csaBlock x y c).2 = (widenedSum x y c).getLsbD b := by
  have hBeq : ((x ^^^ y) == BitVec.allOnes b) = false := beq_false_of_ne hNoProp
  simp only [csaBlock, hBeq, Bool.false_eq_true, ↓reduceIte]

/-- Phase 2 (carry equation, `main.tex:560-562`): on both paths of the skip multiplexer,
`(csaBlock x y c).2.toNat = (x.toNat + y.toNat + c.toNat) / 2 ^ b`. -/
theorem csaBlock_carry_toNat {b : ℕ} (x y : BitVec b) (c : Bool) :
    (csaBlock x y c).2.toNat = (x.toNat + y.toNat + c.toNat) / 2 ^ b := by
  by_cases hProp : x ^^^ y = BitVec.allOnes b
  · rw [csaBlock_carry_skip c hProp, carry_skip_quotient_eq_cin c hProp]
  · rw [csaBlock_carry_nonskip c hProp, widenedSum_getLsbD_top_toNat]

/-- Phase 2 block correctness (`main.tex:555-562`): `csaBlock` satisfies `IsBlockAdderCorrect`. -/
theorem csaBlock_correct (b : ℕ) : IsBlockAdderCorrect (@csaBlock b) :=
  fun x y c ↦ ⟨csaBlock_sum_toNat x y c, csaBlock_carry_toNat x y c⟩

/-- Main Case-Study Theorem `impl_eq_spec` (`Section: Case Study: Proving Carry-Skip Adder`,
`main.tex:533-576`): for every bit-width `w` and block size `b` with `b ∣ w`, and all operands
`a, b_in : BitVec w` and carry-in `cin : Bool`, the Carry-Skip Adder matches the widened
specification `adderSpec a b_in cin`. -/
theorem csa_impl_eq_spec {w b : ℕ} (hdvd : b ∣ w) (a b_in : BitVec w) (cin : Bool) :
    csaImpl w b a b_in cin = adderSpec a b_in cin :=
  blockedAdder_impl_eq_spec hdvd (csaBlock_correct b) a b_in cin

/-- Geometry-indexed form of `csa_impl_eq_spec` for a well-formed `BlockAdderGeometry`. -/
theorem csa_impl_eq_spec_geom (g : BlockAdderGeometry) (inp : AdderInput g.width) :
    csaImpl g.width g.blockWidth inp.lhs inp.rhs inp.cin =
      adderSpec inp.lhs inp.rhs inp.cin :=
  csa_impl_eq_spec g.blockWidth_dvd inp.lhs inp.rhs inp.cin

/-- Parameterized hardware transition-system view of the Carry-Skip Adder family (`main.tex:374,
478-479`). -/
def csaHardware :
    ParameterizedHardware (P := BlockAdderGeometry)
      (fun g ↦ AdderInput g.width) (fun g ↦ AdderOutput g.width) (fun _ ↦ PUnit.{1}) :=
  ParameterizedHardware.combinational
    (fun g : BlockAdderGeometry ↦ AdderInput g.width)
    (fun g : BlockAdderGeometry ↦ AdderOutput g.width)
    (fun g inp ↦ csaImpl g.width g.blockWidth inp.lhs inp.rhs inp.cin)

/-- Every cycle output of `csaHardware` equals `adderSpec` for any valid `BlockAdderGeometry`. -/
theorem csaHardware_outputAt_eq_spec (g : BlockAdderGeometry)
    (inputs : ℕ → AdderInput g.width) (t : ℕ) :
    csaHardware.outputAt g inputs t =
      adderSpec (inputs t).lhs (inputs t).rhs (inputs t).cin := by
  rw [csaHardware, ParameterizedHardware.combinational_outputAt]
  exact csa_impl_eq_spec_geom g (inputs t)

end CarrySkipAdder

/-! ### Library Reuse Across Blocked Adders -/

section BlockedAdderReuse

/-- Standard ripple-carry `b`-bit block without skip logic (`main.tex:586-587`). -/
def rippleBlock {b : ℕ} (x y : BitVec b) (c : Bool) : BitVec b × Bool :=
  let full : BitVec (b + 1) := widenedSum x y c
  (full.setWidth b, full.getLsbD b)

/-- Blocked ripple-carry adder sharing the identical `blockedAdderImpl` skeleton. -/
def rippleBlockedImpl (w b : ℕ) (a b_in : BitVec w) (cin : Bool) : AdderOutput w :=
  blockedAdderImpl w b rippleBlock a b_in cin

/-- One-block correctness of `rippleBlock`. -/
theorem rippleBlock_correct (b : ℕ) : IsBlockAdderCorrect (@rippleBlock b) :=
  fun x y c ↦ ⟨widenedSum_setWidth_toNat x y c, widenedSum_getLsbD_top_toNat x y c⟩

/-- Cross-design library reuse (`main.tex:586-587`): proving `rippleBlockedImpl = adderSpec`
reuses `blockedAdder_impl_eq_spec` directly after establishing only one-block correctness. -/
theorem rippleBlocked_impl_eq_spec {w b : ℕ} (hdvd : b ∣ w) (a b_in : BitVec w) (cin : Bool) :
    rippleBlockedImpl w b a b_in cin = adderSpec a b_in cin :=
  blockedAdder_impl_eq_spec hdvd (rippleBlock_correct b) a b_in cin

/-- Functional equivalence between the parameterized Carry-Skip Adder and the blocked
ripple-carry adder for all `b ∣ w`. -/
theorem csaImpl_eq_rippleBlockedImpl {w b : ℕ} (hdvd : b ∣ w) (a b_in : BitVec w) (cin : Bool) :
    csaImpl w b a b_in cin = rippleBlockedImpl w b a b_in cin :=
  (csa_impl_eq_spec hdvd a b_in cin).trans (rippleBlocked_impl_eq_spec hdvd a b_in cin).symm

end BlockedAdderReuse

/-! ### Non-Degenerate Intended-Domain Witnesses -/

section NonVacuity

/-- Concrete 16-bit, 4-block geometry (`w = 16`, `b = 4`, `n = 4`). -/
def geom16x4 : BlockAdderGeometry where
  width := 16
  blockWidth := 4
  blockWidth_pos := by decide
  blockWidth_dvd := ⟨4, rfl⟩

/-- Non-vacuity witness exercising both skip and non-skip multiplexer branches in a single 16-bit
4-block addition (`0x1A59 + 0x25A8 + 1 = 0x4002`, `cout = false`): block 0 generates a carry on
the non-skip path, blocks 1 and 2 propagate it along the skip path (`x ^^^ y = 0xF#4`), and
block 3 absorbs it on the non-skip path. -/
theorem nonvacuity_csa_16x4_skip_and_nonskip :
    let a : BitVec 16 := 0x1A59#16
    let b : BitVec 16 := 0x25A8#16
    ((a.extractLsb' 0 4 ^^^ b.extractLsb' 0 4) ≠ BitVec.allOnes 4) ∧
    ((a.extractLsb' 4 4 ^^^ b.extractLsb' 4 4) = BitVec.allOnes 4) ∧
    ((a.extractLsb' 8 4 ^^^ b.extractLsb' 8 4) = BitVec.allOnes 4) ∧
    ((a.extractLsb' 12 4 ^^^ b.extractLsb' 12 4) ≠ BitVec.allOnes 4) ∧
    csaImpl 16 4 a b true = adderSpec a b true ∧
    csaImpl 16 4 a b true = { sum := 0x4002#16, cout := false } := by
  have hdvd : (4 : ℕ) ∣ 16 := ⟨4, rfl⟩
  refine ⟨by decide, by decide, by decide, by decide,
    csa_impl_eq_spec hdvd 0x1A59#16 0x25A8#16 true, ?_⟩
  rw [csa_impl_eq_spec hdvd 0x1A59#16 0x25A8#16 true]
  apply AdderOutput.ext
  · apply BitVec.eq_of_toNat_eq
    rw [adderSpec_sum_toNat]
    decide
  · apply bool_eq_of_toNat_eq
    rw [adderSpec_cout_toNat]
    decide

/-- Non-vacuity witness with overflow (`cout = true`) across 16-bit 4-block skip propagation
(`0xF5A9 + 0x1A58 + 0 = 0x11001`, i.e., `sum = 0x1001#16`, `cout = true`). -/
theorem nonvacuity_csa_16x4_overflow :
    csaImpl 16 4 0xF5A9#16 0x1A58#16 false = { sum := 0x1001#16, cout := true } := by
  have hdvd : (4 : ℕ) ∣ 16 := ⟨4, rfl⟩
  rw [csa_impl_eq_spec hdvd 0xF5A9#16 0x1A58#16 false]
  apply AdderOutput.ext
  · apply BitVec.eq_of_toNat_eq
    rw [adderSpec_sum_toNat]
    decide
  · apply bool_eq_of_toNat_eq
    rw [adderSpec_cout_toNat]
    decide

end NonVacuity

end Papers.arxiv_2607_27259
