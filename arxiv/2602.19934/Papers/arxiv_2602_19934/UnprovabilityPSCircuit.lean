module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Ježil, Dimitrios Tsintsilidas,
   "Parallelism and Adaptivity in Student-Teacher Witnessing", arXiv:2602.19934,
   https://arxiv.org/abs/2602.19934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19934.UnprovabilityPSNW
import CslibFrontier.Computability.Circuit.Boolean.Lookup
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.PPoly
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Search Problem and Approximator-Circuit Builders for Pich--Santhanam Unprovability (Section 5.2)

This module provides the two main technical bridges used by `UnprovabilityPS.lean` to prove
`Theorem \ref{theorempsllind}` (`unprovability.tex:107-178`):

* `pv1LLINDTheory` and `pv1BBSigmaLogTheory`, plus `pvNatStructure_models_pv1LLINDTheory`.
* `lbSearchProblem` and `lbSearchProblem_mem_ST`: translates `pv1LLINDTheory ⊨ᵇ lbSentence`
  into a `TFΣ^p_2` search problem in `ST[poly(|m|), 1]` via `lbSentence_implies_one` and
  `thm_llind_witness`.
* De Morgan circuit synthesis helpers (`complexity_const_le`, `complexity_ite_const_le`,
  `complexity_all_list_le`, `complexity_finAppend_le`, `complexity_concat_list_le`,
  `complexity_design_overlap_le`, `complexity_polyTime_of_bits_le`) used to assemble the
  deterministic approximator circuit `𝒟` of size `2^{O(n)} ≤ 2^{⌊N^{p/q}⌋}`.
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Cslib.Crypto.PRG.NisanWigderson
open Turing Turing.MultiTapeTM
open FirstOrder FirstOrder.Language

/-! ### Theories `PV_1 + LLIND(sΣ^b_1)` and `PV_1 + BB(sΣ^b_1, log)` -/

/-- The theory `PV_1 + LLIND(sΣ^b_1)` over `PVLang 0`. -/
abbrev pv1LLINDTheory : (PVLang 0).Theory :=
  TPV 0 ∪ lindBScheme pvId (pvBitLen 0) (fun {_} χ => IsStrictSigmaB 1 χ)

/-- The theory `PV_1 + BB(sΣ^b_1, log)` over `PVLang 0`. -/
abbrev pv1BBSigmaLogTheory : (PVLang 0).Theory :=
  TPV 0 ∪ bbBScheme pvId (pvBitLen 0) (fun {_} χ => IsStrictSigmaB 1 χ)

private theorem lhom_id_onSentence_ps {L : Language} (σ : L.Sentence) :
    (Language.LHom.id L).onSentence σ = σ :=
  congrFun (Language.LHom.id_onBoundedFormula (L := L) (α := Empty) (n := 0)) σ

private theorem pvLangHom_zero_eq_id_ps : pvLangHom (Nat.zero_le 0) = pvId := by
  have hfn : ∀ (n : ℕ) (f : PVFunc 0 n), pvFuncLift (Nat.zero_le 0) f = f := by
    intro n f; ext v; exact pvFuncLift_fn (Nat.zero_le 0) f v
  cases h : pvLangHom (Nat.zero_le 0) with
  | mk onF onR =>
    change Language.LHom.mk onF onR = Language.LHom.mk (fun _ f => f) (fun _ r => r)
    congr 1
    · funext n f
      have h1 := congrArg (fun φ : PVLang 0 →ᴸ PVLang 0 => φ.onFunction f) h
      have h2 : (pvLangHom (Nat.zero_le 0)).onFunction f = f :=
        (pvLangHom_onFunction (Nat.zero_le 0) (f : PVFunc 0 n)).trans (hfn n f)
      exact h1.symm.trans h2
    · funext n r
      have h1 := congrArg (fun φ : PVLang 0 →ᴸ PVLang 0 => φ.onRelation r) h
      have h2 : (pvLangHom (Nat.zero_le 0)).onRelation r = r := pvLangHom_onRelation _ _
      exact h1.symm.trans h2

theorem pv1LLINDTheory_eq_onTheory :
    pv1LLINDTheory =
      TPV 0 ∪ (pvLangHom (Nat.zero_le 0)).onTheory
        (lindBScheme pvId (pvBitLen 0) (fun {_} χ => IsStrictSigmaB 1 χ)) := by
  rw [pvLangHom_zero_eq_id_ps, pv1LLINDTheory, pvId_onTheory]

/-- The standard model `ℕ` satisfies `PV_1 + LLIND(sΣ^b_1)`. -/
theorem pvNatStructure_models_pv1LLINDTheory :
    @Theory.Model (PVLang 0) ℕ (pvNatStructure 0) pv1LLINDTheory := by
  let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
  have hrel0 : ∀ a b : ℕ, Structure.RelMap (pvId.onRelation PVRel.le) ![a, b] ↔ a ≤ b :=
    fun a b => pvNatStructure_relMap_le (i := 0) ![a, b]
  have hfun0 : ∀ {k : ℕ} (f : PVFunc 0 k) (w : Fin k → ℕ),
      Structure.funMap (pvId.onFunction f) w = f.fn w := fun f w => pvNatStructure_funMap f w
  refine ⟨fun σ hσ => ?_⟩
  rcases hσ with htpv | ⟨m, φ, _, rfl⟩
  · exact (nat_models_TPV 0).realize_of_mem _ htpv
  · rw [realize_lindBAxiom]
    intro p x
    dsimp only
    rintro ⟨h0, hstep⟩
    have h0' : φ.Realize p ![0] := by simpa only [hfun0, pvZero_fn] using h0
    set bx : ℕ := Structure.funMap (pvId.onFunction (pvBitLen 0))
      ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ]
    have hind : ∀ k : ℕ, k ≤ bx → φ.Realize p ![k] := by
      intro k hk
      induction k with
      | zero => exact h0'
      | succ k ih =>
        have hlt : Structure.RelMap (pvId.onRelation PVRel.le) ![k, bx] ∧ k ≠ bx :=
          ⟨(hrel0 k bx).mpr (by omega), by omega⟩
        have hs := hstep k hlt (ih (by omega))
        simpa only [hfun0, pvSucc_fn, Matrix.cons_val_zero] using hs
    exact hind bx le_rfl

/-! ### `PV_1` Trimming Symbols and `lbSearchProblem : TFSigmaPProblem 0` -/

/-- `PV_1` symbol extracting `bitsToCode0 (unframe (codeToBits0 x))`. -/
def pvUnframeCode : PVFunc 0 1 :=
  pvFuncOfPlain (fun v => bitsToCode0 (unframe (codeToBits0 (v 0))))
    (computableInPolyTime_bitsToCode0.comp
      (ComputableInPolyTime.unframe.comp
        (computableInPolyTime_codeToBits0.comp
          (computableInPolyTime_finVec_apply (enc := encNat) (k := 1) 0 0))))

/-- `PV_1` symbol extracting `bitsToCode0 (dropFrame (codeToBits0 x))`. -/
def pvDropFrameCode : PVFunc 0 1 :=
  pvFuncOfPlain (fun v => bitsToCode0 (dropFrame (codeToBits0 (v 0))))
    (computableInPolyTime_bitsToCode0.comp
      (ComputableInPolyTime.dropFrame.comp
        (computableInPolyTime_codeToBits0.comp
          (computableInPolyTime_finVec_apply (enc := encNat) (k := 1) 0 0))))

theorem pvUnframeCode_fn (x : ℕ) :
    pvUnframeCode.fn ![x] = bitsToCode0 (unframe (codeToBits0 x)) := pvFuncOfPlain_fn _ _ ![x]

theorem pvDropFrameCode_fn (x : ℕ) :
    pvDropFrameCode.fn ![x] = bitsToCode0 (dropFrame (codeToBits0 x)) := pvFuncOfPlain_fn _ _ ![x]

/-- Trim a witness triple `w3` to components of length `≤ u.size + 1`. -/
@[expose] def trimW3Bits (u : ℕ) (w3 : List Bool) : List Bool :=
  let k := u.size + 1
  pair3Bits ((unpair3_1 w3).take k) ((unpair3_2 w3).take k) ((unpair3_3 w3).take k)

/-- Trim a counterexample pair `c2` to components of length `≤ u.size + 1`. -/
@[expose] def trimC2Bits (u : ℕ) (c2 : List Bool) : List Bool :=
  let k := u.size + 1
  frame ((unframe c2).take k) ++ frame ((unframe (dropFrame c2)).take k)

theorem unframe_trimC2Bits (u : ℕ) (c2 : List Bool) :
    unframe (trimC2Bits u c2) = (unframe c2).take (u.size + 1) :=
  unframe_frame_append _ _

theorem unframe_dropFrame_trimC2Bits (u : ℕ) (c2 : List Bool) :
    unframe (dropFrame (trimC2Bits u c2)) = (unframe (dropFrame c2)).take (u.size + 1) := by
  rw [trimC2Bits, dropFrame_frame_append, unframe_frame]

/-- `PV_1` symbol trimming a witness triple `w3` relative to `u`. -/
def pvTrimW3 : PVFunc 0 2 :=
  pvFuncOfPlain (fun v => bitsToCode0 (trimW3Bits (v 0) (codeToBits0 (v 1)))) (by
    have hu := computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 0
    have hw := computableInPolyTime_codeToBits0.comp
      (computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 1)
    have hk := ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.binary_size.comp hu).prod (.const (encOut := encUnary) 1))
    have hx := ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.unframe.comp hw) hk
    have hy := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.unframe.comp (ComputableInPolyTime.dropFrame.comp hw)) hk
    have hz := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.dropFrame.comp (ComputableInPolyTime.dropFrame.comp hw)) hk
    have hp := ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp hx)
      (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp hy) hz)
    exact (computableInPolyTime_bitsToCode0.comp hp).of_enc_eq fun _ => rfl)

/-- `PV_1` symbol trimming a counterexample pair `c2` relative to `u`. -/
def pvTrimC2 : PVFunc 0 2 :=
  pvFuncOfPlain (fun v => bitsToCode0 (trimC2Bits (v 0) (codeToBits0 (v 1)))) (by
    have hu := computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 0
    have hc := computableInPolyTime_codeToBits0.comp
      (computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 1)
    have hk := ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.binary_size.comp hu).prod (.const (encOut := encUnary) 1))
    have hy := ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.unframe.comp hc) hk
    have hz := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.unframe.comp (ComputableInPolyTime.dropFrame.comp hc)) hk
    have hp := ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp hy)
      (ComputableInPolyTime.frame.comp hz)
    exact (computableInPolyTime_bitsToCode0.comp hp).of_enc_eq fun _ => rfl)

theorem pvTrimW3_fn (u w3 : ℕ) :
    pvTrimW3.fn ![u, w3] = bitsToCode0 (trimW3Bits u (codeToBits0 w3)) :=
  pvFuncOfPlain_fn _ _ ![u, w3]

theorem pvTrimC2_fn (u c2 : ℕ) :
    pvTrimC2.fn ![u, c2] = bitsToCode0 (trimC2Bits u (codeToBits0 c2)) :=
  pvFuncOfPlain_fn _ _ ![u, c2]

/-- `PV_1` counterexample bound `(x, y) ↦ 2 ^ (4 * |x| + 18)` for `thm_llind_witness`. -/
def pvLBSearchBound2 : PVFunc 0 2 :=
  pvFuncOfPlain (fun v => 2 ^ (4 * (v 0).size + 18)) (by
    have hsz := ComputableInPolyTime.binary_size.comp
      (computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 0)
    have h4 := ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const (encOut := encUnary) 4).prod hsz)).prod
        (ComputableInPolyTime.const (encOut := encUnary) 18))
    exact (ComputableInPolyTime.binary_two_pow.comp h4).of_enc_eq fun _ => rfl)

theorem pvLBSearchBound2_fn (x y : ℕ) : pvLBSearchBound2.fn ![x, y] = 2 ^ (4 * x.size + 18) :=
  pvFuncOfPlain_fn _ _ ![x, y]

theorem length_trimW3Bits_le (u : ℕ) (w3 : List Bool) :
    (trimW3Bits u w3).length ≤ 5 * u.size + 7 := by
  simp only [trimW3Bits, length_pair3Bits]
  have h1 := List.length_take_le (u.size + 1) (unpair3_1 w3)
  have h2 := List.length_take_le (u.size + 1) (unpair3_2 w3)
  have h3 := List.length_take_le (u.size + 1) (unpair3_3 w3)
  omega

theorem pvTrimC2_le_counterexBound (u c2 : ℕ) :
    pvTrimC2.fn ![u, c2] ≤ pvCounterexBound.fn ![u] := by
  rw [pvTrimC2_fn, pvCounterexBound_fn]
  have h1 : bitsToCode0 (trimC2Bits u (codeToBits0 c2)) <
      2 ^ (bitsToCode0 (trimC2Bits u (codeToBits0 c2))).size := Nat.lt_size_self _
  have h2 : (bitsToCode0 (trimC2Bits u (codeToBits0 c2))).size ≤ 4 * u.size + 8 := by
    have hs := bitsToCode0_size_le (trimC2Bits u (codeToBits0 c2))
    have hl : (trimC2Bits u (codeToBits0 c2)).length ≤ 4 * u.size + 6 := by
      simp only [trimC2Bits, List.length_append, length_frame]
      have ha := List.length_take_le (u.size + 1) (unframe (codeToBits0 c2))
      have hb := List.length_take_le (u.size + 1) (unframe (dropFrame (codeToBits0 c2)))
      omega
    omega
  exact le_of_lt (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2))

/-- Boolean version of the `lbSearchProblem` verification matrix on bitstrings `(X, Y, Z)`. -/
@[expose] def lbSearchMatrixBool (V : List Bool × List Bool → Bool) (p q n₁ : ℕ)
    (t : List Bool × List Bool × List Bool) : Bool :=
  let X := t.1
  let Y := t.2.1
  let Z := t.2.2
  let u := bitsToCode0 (unframe X)
  let dBits := dropFrame X
  let n := nOfU u
  let s := deltaSizeCap p q u
  let L := coNondetWitLen n dBits
  let x := unpair3_1 Y
  let y := unpair3_2 Y
  let z := unpair3_3 Y
  let c2 := trimC2Bits u Z
  let y' := unframe c2
  let z' := unframe (dropFrame c2)
  decide (Y.length ≤ 5 * X.length + 12) &&
    if isPowTwoLen u && decide (n₁ ≤ n) && isCoNondetCode n s dBits then
      decide (x.length = n) &&
        ((decide (y.length = s) && decide (z.length = L) &&
            V (x, y) && !evalCoNondetCode dBits x z) ||
         ((!decide (y'.length = s) || !V (x, y')) &&
          (!decide (z'.length = L) || evalCoNondetCode dBits x z')))
    else true

theorem lbSearchMatrixBool_of_valid {V : List Bool × List Bool → Bool} {p q n₁ : ℕ}
    {X Y Z : List Bool}
    (hpow : isPowTwoLen (bitsToCode0 (unframe X)) = true)
    (hge : n₁ ≤ nOfU (bitsToCode0 (unframe X)))
    (hco : isCoNondetCode (nOfU (bitsToCode0 (unframe X)))
      (deltaSizeCap p q (bitsToCode0 (unframe X))) (dropFrame X) = true) :
    let u := bitsToCode0 (unframe X)
    let dBits := dropFrame X
    let n := nOfU u
    let s := deltaSizeCap p q u
    let L := coNondetWitLen n dBits
    let x := unpair3_1 Y
    let y := unpair3_2 Y
    let z := unpair3_3 Y
    let c2 := trimC2Bits u Z
    let y' := unframe c2
    let z' := unframe (dropFrame c2)
    lbSearchMatrixBool V p q n₁ (X, Y, Z) =
      (decide (Y.length ≤ 5 * X.length + 12) &&
        (decide (x.length = n) &&
          ((decide (y.length = s) && decide (z.length = L) &&
              V (x, y) && !evalCoNondetCode dBits x z) ||
           ((!decide (y'.length = s) || !V (x, y')) &&
            (!decide (z'.length = L) || evalCoNondetCode dBits x z'))))) := by
  have hcond : (isPowTwoLen (bitsToCode0 (unframe X)) &&
      decide (n₁ ≤ nOfU (bitsToCode0 (unframe X))) &&
      isCoNondetCode (nOfU (bitsToCode0 (unframe X)))
        (deltaSizeCap p q (bitsToCode0 (unframe X))) (dropFrame X)) = true := by
    simp [hpow, hge, hco]
  dsimp only [lbSearchMatrixBool]
  rw [hcond]
  rfl

private theorem computableInPolyTime_lbSearchMatrixBool
    {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V (encPair encBits encBits) encBool)
    (p q n₁ : ℕ) (hq : 1 ≤ q) :
    ComputableInPolyTime (lbSearchMatrixBool V p q n₁)
      (encPair encBits (encPair encBits encBits)) encBool := by
  let enc3 := encPair encBits (encPair encBits encBits)
  have hX : ComputableInPolyTime (fun t : List Bool × List Bool × List Bool => t.1) enc3 encBits :=
    ComputableInPolyTime.fst _ _
  have hY : ComputableInPolyTime (fun t : List Bool × List Bool × List Bool => t.2.1)
      enc3 encBits := (ComputableInPolyTime.snd _ _).fst'
  have hZ : ComputableInPolyTime (fun t : List Bool × List Bool × List Bool => t.2.2)
      enc3 encBits := (ComputableInPolyTime.snd _ _).snd'
  have hu : ComputableInPolyTime
      (fun t : List Bool × List Bool × List Bool => bitsToCode0 (unframe t.1)) enc3 encNat :=
    computableInPolyTime_bitsToCode0.comp (ComputableInPolyTime.unframe.comp hX)
  have hd : ComputableInPolyTime
      (fun t : List Bool × List Bool × List Bool => dropFrame t.1) enc3 encBits :=
    ComputableInPolyTime.dropFrame.comp hX
  have husz := ComputableInPolyTime.binary_size.comp hu
  have husz1 := ComputableInPolyTime.unary_add.comp (husz.prod (.const (encOut := encUnary) 1))
  have hn : ComputableInPolyTime
      (fun t : List Bool × List Bool × List Bool => nOfU (bitsToCode0 (unframe t.1)))
      enc3 encUnary :=
    ComputableInPolyTime.unary_sub.comp
      ((ComputableInPolyTime.binary_size.comp
        (ComputableInPolyTime.unary_to_binary.comp husz)).prod (.const (encOut := encUnary) 1))
  have hs : ComputableInPolyTime
      (fun t : List Bool × List Bool × List Bool => deltaSizeCap p q (bitsToCode0 (unframe t.1)))
      enc3 encUnary :=
    (computableInPolyTime_deltaSizeCap_unary (p := p) hq).comp hu
  have hL : ComputableInPolyTime
      (fun t : List Bool × List Bool × List Bool =>
        coNondetWitLen (nOfU (bitsToCode0 (unframe t.1))) (dropFrame t.1))
      enc3 encUnary :=
    (ComputableInPolyTime.unary_sub.comp
      ((ComputableInPolyTime.length_bits.comp
        (ComputableInPolyTime.unframe.comp hd)).prod hn)).of_enc_eq
      fun _ => rfl
  have hx := ComputableInPolyTime.unframe.comp hY
  have hy := ComputableInPolyTime.unframe.comp (ComputableInPolyTime.dropFrame.comp hY)
  have hz := ComputableInPolyTime.dropFrame.comp (ComputableInPolyTime.dropFrame.comp hY)
  have hc2 : ComputableInPolyTime
      (fun t : List Bool × List Bool × List Bool => trimC2Bits (bitsToCode0 (unframe t.1)) t.2.2)
      enc3 encBits := by
    have hy' := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.unframe.comp hZ) husz1
    have hz' := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.unframe.comp (ComputableInPolyTime.dropFrame.comp hZ)) husz1
    exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp hy')
      (ComputableInPolyTime.frame.comp hz')
  have hy' := ComputableInPolyTime.unframe.comp hc2
  have hz' := ComputableInPolyTime.unframe.comp (ComputableInPolyTime.dropFrame.comp hc2)
  have hYlen := ComputableInPolyTime.unary_le.comp
    ((ComputableInPolyTime.length_bits.comp hY).prod
      (ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp
          ((ComputableInPolyTime.const (encOut := encUnary) 5).prod
            (ComputableInPolyTime.length_bits.comp hX))).prod
          (ComputableInPolyTime.const (encOut := encUnary) 12))))
  have hpow2 : ComputableInPolyTime
      (fun t : List Bool × List Bool × List Bool => isPowTwoLen (bitsToCode0 (unframe t.1)))
      enc3 encBool :=
    (ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.unary_to_binary.comp husz)
      (ComputableInPolyTime.binary_two_pow.comp hn)).of_enc_eq fun _ => rfl
  have hge := ComputableInPolyTime.unary_le.comp
    ((ComputableInPolyTime.const (encOut := encUnary) n₁).prod hn)
  have hco : ComputableInPolyTime
      (fun t : List Bool × List Bool × List Bool =>
        isCoNondetCode (nOfU (bitsToCode0 (unframe t.1)))
          (deltaSizeCap p q (bitsToCode0 (unframe t.1))) (dropFrame t.1))
      enc3 encBool := by
    have hmU := ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.unframe.comp hd)
    have hc1 := ComputableInPolyTime.unary_le.comp (hn.prod hmU)
    have hc2' := ComputableInPolyTime.unary_le.comp
      ((ComputableInPolyTime.unary_sub.comp (hmU.prod hn)).prod hs)
    have hc3 := computableInPolyTime_isCircuitCodeOfSize.comp ((hmU.prod hs).prod hd)
    exact (ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hc1.prod hc2')).prod hc3)).of_enc_eq fun _ => rfl
  have hprem := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (hpow2.prod hge)).prod hco)
  have hxOk := ComputableInPolyTime.decide_eq' (ComputableInPolyTime.length_bits.comp hx) hn
  have hyOk := ComputableInPolyTime.decide_eq' (ComputableInPolyTime.length_bits.comp hy) hs
  have hzOk := ComputableInPolyTime.decide_eq' (ComputableInPolyTime.length_bits.comp hz) hL
  have hVy := hV.comp (hx.prod hy)
  have hDz := ComputableInPolyTime.bool_not.comp
    (computableInPolyTime_evalCircuitBits.comp (hd.prod (ComputableInPolyTime.bitsAppend hx hz)))
  have hd1 := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hyOk.prod hzOk)).prod hVy)).prod hDz)
  have hy'Ok := ComputableInPolyTime.decide_eq' (ComputableInPolyTime.length_bits.comp hy') hs
  have hz'Ok := ComputableInPolyTime.decide_eq' (ComputableInPolyTime.length_bits.comp hz') hL
  have hVy' := hV.comp (hx.prod hy')
  have hDz' := computableInPolyTime_evalCircuitBits.comp
    (hd.prod (ComputableInPolyTime.bitsAppend hx hz'))
  have hd2a := ComputableInPolyTime.bool_or.comp
    ((ComputableInPolyTime.bool_not.comp hy'Ok).prod (ComputableInPolyTime.bool_not.comp hVy'))
  have hd2b := ComputableInPolyTime.bool_or.comp
    ((ComputableInPolyTime.bool_not.comp hz'Ok).prod hDz')
  have hd2 := ComputableInPolyTime.bool_and.comp (hd2a.prod hd2b)
  have hbody := ComputableInPolyTime.bool_and.comp
    (hxOk.prod (ComputableInPolyTime.bool_or.comp (hd1.prod hd2)))
  have hite := ComputableInPolyTime.ite' hprem hbody (.const true)
  exact (ComputableInPolyTime.bool_and.comp (hYlen.prod hite)).of_enc_eq fun _ => rfl

/-- The `TFΣ^p_2` search problem associated to `lbSentenceOne` (requires soundness in `ℕ` for
totality, which holds under `pv1LLINDTheory ⊨ᵇ lbSentence`). -/
noncomputable def lbSearchProblem {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V (encPair encBits encBits) encBool)
    {p q : ℕ} (hp : 1 ≤ p) (hpq : p < q) (n₀ : ℕ)
    (hNatOne : @Sentence.Realize (PVLang 0) ℕ (pvNatStructure 0)
      (lbSentenceOne V hV p q (by omega) (max n₀ (max 2 (2 ^ q))))) :
    TFSigmaPProblem 0 where
  pY := Polynomial.C 12 + Polynomial.C 5 * Polynomial.X
  pZ := Polynomial.C 12 + Polynomial.C 4 * Polynomial.X
  φ := lbSearchMatrixBool V p q (max n₀ (max 2 (2 ^ q)))
  hφ := (computableInPolyTime_lbSearchMatrixBool hV p q _ (by omega)).computableInPolyTimeWithOracle
    _
  hbound := by
    intro X Y hall
    have h0 := hall (List.replicate (12 + 4 * X.length) false) (by
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X])
    simp only [lbSearchMatrixBool, Bool.and_eq_true, decide_eq_true_eq] at h0
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  htotal := by
    intro X
    set u := bitsToCode0 (unframe X)
    set dBits := dropFrame X
    set D := bitsToCode0 dBits
    set n₁ := max n₀ (max 2 (2 ^ q))
    by_cases hprem : isPowTwoLen u = true ∧ n₁ ≤ nOfU u ∧
        isCoNondetCode (nOfU u) (deltaSizeCap p q u) dBits = true
    · obtain ⟨hpow, hge, hD⟩ := hprem
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      have hrel0 : ∀ a b : ℕ, Structure.RelMap (pvId.onRelation PVRel.le) ![a, b] ↔ a ≤ b :=
        fun a b => pvNatStructure_relMap_le (i := 0) ![a, b]
      have hfun0 : ∀ {k : ℕ} (f : PVFunc 0 k) (w : Fin k → ℕ),
          Structure.funMap (pvId.onFunction f) w = f.fn w := fun f w => pvNatStructure_funMap f w
      have hOne := (realize_lbSentenceOne hV (by omega) n₁ (M := ℕ)).mp hNatOne
      obtain ⟨w3, hw3⟩ := hOne u D ⟨⟨by simp [hfun0, pvIsPowTwoLen_fn, pvOne_fn, hpow],
        by simp [hrel0, hfun0, pvConstNat_fn, pvNOfU_fn, hge]⟩,
        by simp [hfun0, pvIsCoNondetCode_fn, pvOne_fn, D, codeToBits0_bitsToCode0, hD]⟩
      refine ⟨trimW3Bits u (codeToBits0 w3), fun Z _ => ?_⟩
      have hlenY : (trimW3Bits u (codeToBits0 w3)).length ≤ 5 * X.length + 12 := by
        have h1 := length_trimW3Bits_le u (codeToBits0 w3)
        have h2 : u.size ≤ X.length + 1 :=
          (bitsToCode0_size_le (unframe X)).trans (Nat.add_le_add_right (length_unframe_le X) 1)
        omega
      have hc2_le : bitsToCode0 (trimC2Bits u Z) ≤ 2 ^ (4 * u.size + 8) := by
        simpa only [pvTrimC2_fn, pvCounterexBound_fn, codeToBits0_bitsToCode0] using
          pvTrimC2_le_counterexBound u (bitsToCode0 Z)
      have hmat := hw3 (bitsToCode0 (trimC2Bits u Z))
        (by simp [hrel0, hfun0, pvCounterexBound_fn, hc2_le])
      have hiff := realize_nat_lbErrorMatrix (p := p) (q := q) (m := 4) hV (by omega)
        (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))
        (Term.var (Sum.inr 2)) (Term.var (Sum.inr 3))
        (@default (Empty → ℕ) Unique.instInhabited)
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → ℕ) u) D) w3)
          (bitsToCode0 (trimC2Bits u Z)))
      have hsem := hiff.mp hmat
      have hs0 : (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ)
          (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) (default : Fin 0 → ℕ) u) D) w3)
          (bitsToCode0 (trimC2Bits u Z))) 0 = u := rfl
      have hs1 : (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ)
          (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) (default : Fin 0 → ℕ) u) D) w3)
          (bitsToCode0 (trimC2Bits u Z))) 1 = D := rfl
      have hs2 : (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ)
          (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) (default : Fin 0 → ℕ) u) D) w3)
          (bitsToCode0 (trimC2Bits u Z))) 2 = w3 := rfl
      have hs3 : (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ)
          (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) (default : Fin 0 → ℕ) u) D) w3)
          (bitsToCode0 (trimC2Bits u Z))) 3 = bitsToCode0 (trimC2Bits u Z) := rfl
      simp only [Term.realize, Sum.elim_inr, hs0, hs1, hs2, hs3, D, codeToBits0_bitsToCode0] at hsem
      obtain ⟨hx_len, hdisj⟩ := hsem
      have hn_le_u : nOfU u ≤ u.size := by
        have h2 : u.size = 2 ^ nOfU u := (isPowTwoLen_eq_true_iff u).mp hpow
        rw [h2]; exact Nat.lt_two_pow_self.le
      have hs_le_u : deltaSizeCap p q u ≤ u.size := Nat.min_le_right _ _
      have hL_le_s : coNondetWitLen (nOfU u) dBits ≤ deltaSizeCap p q u := by
        obtain ⟨L, hLle, C, _, hCeq⟩ := isCoNondetCode_eq_true_iff.mp hD
        rw [hCeq, coNondetWitLen_encCircuit]; exact hLle
      have htake_eq : ∀ (l : List Bool) (k : ℕ), l.length = k → k ≤ u.size →
          l.take (u.size + 1) = l := fun l k hlk hku => List.take_of_length_le (by omega)
      have hup1 : unpair3_1 (trimW3Bits u (codeToBits0 w3)) = unpair3_1 (codeToBits0 w3) := by
        simp only [trimW3Bits, unpair3_1_pair3]
        exact htake_eq _ _ hx_len hn_le_u
      have hcond_t : (isPowTwoLen (bitsToCode0 (unframe X)) &&
          decide (n₁ ≤ nOfU (bitsToCode0 (unframe X))) &&
          isCoNondetCode (nOfU (bitsToCode0 (unframe X)))
            (deltaSizeCap p q (bitsToCode0 (unframe X))) (dropFrame X)) = true := by
        simp [u, dBits, hpow, hge, hD]
      dsimp only [lbSearchMatrixBool]
      rw [show decide ((trimW3Bits u (codeToBits0 w3)).length ≤ 5 * X.length + 12) = true from
        decide_eq_true hlenY, Bool.true_and, hcond_t]
      simp only [↓reduceIte]
      change (decide ((unpair3_1 (trimW3Bits u (codeToBits0 w3))).length = nOfU u) && _) = true
      rw [hup1, decide_eq_true hx_len, Bool.true_and]
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not, trimW3Bits, unpair3_2_pair3,
        unpair3_3_pair3]
      rcases hdisj with ⟨hy_len, hz_len, hVy, hDz⟩ | ⟨hVy', hDz'⟩
      · left
        rw [htake_eq _ _ hy_len hs_le_u, htake_eq _ _ hz_len (hL_le_s.trans hs_le_u)]
        exact ⟨⟨⟨hy_len, hz_len⟩, hVy⟩, hDz⟩
      · right
        refine ⟨?_, ?_⟩
        · by_cases hyl : (unframe (trimC2Bits u Z)).length = deltaSizeCap p q u
          · exact Or.inr (hVy' hyl)
          · exact Or.inl hyl
        · by_cases hzl : (unframe (dropFrame (trimC2Bits u Z))).length =
              coNondetWitLen (nOfU u) dBits
          · exact Or.inr (hDz' hzl)
          · exact Or.inl hzl
    · refine ⟨[], fun Z _ => ?_⟩
      have hcond : (isPowTwoLen u && decide (n₁ ≤ nOfU u) &&
          isCoNondetCode (nOfU u) (deltaSizeCap p q u) dBits) = false := by
        cases h1 : isPowTwoLen u <;> cases h2 : decide (n₁ ≤ nOfU u) <;>
          cases h3 : isCoNondetCode (nOfU u) (deltaSizeCap p q u) dBits <;> simp_all
        omega
      dsimp only [lbSearchMatrixBool]
      rw [show decide (([] : List Bool).length ≤ 5 * X.length + 12) = true from
        decide_eq_true (Nat.zero_le _), Bool.true_and,
        show (isPowTwoLen (bitsToCode0 (unframe X)) &&
          decide (n₁ ≤ nOfU (bitsToCode0 (unframe X))) &&
          isCoNondetCode (nOfU (bitsToCode0 (unframe X)))
            (deltaSizeCap p q (bitsToCode0 (unframe X))) (dropFrame X)) = false from hcond]
      rfl

/-- `lbSearchProblem` has witness-length polynomial `12 + 4 * X`. -/
theorem lbSearchProblem_pZ {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V (encPair encBits encBits) encBool)
    {p q : ℕ} (hp : 1 ≤ p) (hpq : p < q) (n₀ : ℕ)
    (hNatOne : @Sentence.Realize (PVLang 0) ℕ (pvNatStructure 0)
      (lbSentenceOne V hV p q (by omega) (max n₀ (max 2 (2 ^ q))))) :
    (lbSearchProblem hV hp hpq n₀ hNatOne).pZ =
      Polynomial.C 12 + Polynomial.C 4 * Polynomial.X := by rfl

/-- `lbSearchProblem` uses `lbSearchMatrixBool` as its verification predicate. -/
theorem lbSearchProblem_φ {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V (encPair encBits encBits) encBool)
    {p q : ℕ} (hp : 1 ≤ p) (hpq : p < q) (n₀ : ℕ)
    (hNatOne : @Sentence.Realize (PVLang 0) ℕ (pvNatStructure 0)
      (lbSentenceOne V hV p q (by omega) (max n₀ (max 2 (2 ^ q))))) :
    (lbSearchProblem hV hp hpq n₀ hNatOne).φ =
      lbSearchMatrixBool V p q (max n₀ (max 2 (2 ^ q))) := by rfl

/-- **Witnessing step (`unprovability.tex:122`)**: If `PV_1 + LLIND(sΣ^b_1) ⊢ lbSentence`, then
`lbSearchProblem ∈ ST[poly(|m|), 1]` via `lbSentence_implies_one` and `thm_llind_witness`. -/
theorem lbSearchProblem_mem_ST {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V (encPair encBits encBits) encBool)
    {p q : ℕ} (hp : 1 ≤ p) (hpq : p < q) (n₀ : ℕ)
    (hProv : pv1LLINDTheory ⊨ᵇ lbSentence V hV p q (by omega) n₀) :
    let hNatOne : @Sentence.Realize (PVLang 0) ℕ (pvNatStructure 0)
        (lbSentenceOne V hV p q (by omega) (max n₀ (max 2 (2 ^ q)))) := by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      have : ℕ ⊨ pv1LLINDTheory := pvNatStructure_models_pv1LLINDTheory
      have : ℕ ⊨ TPV 0 := nat_models_TPV 0
      exact lbSentence_implies_one hV hp hpq n₀
        (Theory.models_sentence_iff.mp hProv (Theory.ModelType.of pv1LLINDTheory ℕ))
    ∃ M E : ℕ, lbSearchProblem hV hp hpq n₀ hNatOne ∈
      StudentTeacherClass 0 (fun m => M * (m.size + 1) ^ E + 1) (fun _ => 1) := by
  intro hNatOne
  have hq : 1 ≤ q := by omega
  set n₁ := max n₀ (max 2 (2 ^ q))
  let P := lbSearchProblem hV hp hpq n₀ hNatOne
  -- Build QF formula `ψ(x, y, z)` matching `lbSearchMatrixBool` on `(x, y, z)`.
  let xT : (PVLang 0).Term (Fin 2 ⊕ Fin 1) := Term.var (Sum.inl 0)
  let yT : (PVLang 0).Term (Fin 2 ⊕ Fin 1) := Term.var (Sum.inl 1)
  let zT : (PVLang 0).Term (Fin 2 ⊕ Fin 1) := Term.var (Sum.inr 0)
  let uT := pvFuncT pvId pvUnframeCode ![xT]
  let dT := pvFuncT pvId pvDropFrameCode ![xT]
  let c2T := pvFuncT pvId pvTrimC2 ![uT, zT]
  let prem : (PVLang 0).BoundedFormula (Fin 2) 1 :=
    (pvFuncT pvId pvIsPowTwoLen ![uT] =' pvOneT pvId) ⊓
    pvLe pvId (pvFuncT pvId (pvConstNat n₁) ![]) (pvFuncT pvId pvNOfU ![uT]) ⊓
    (pvFuncT pvId (pvIsCoNondetCode p q hq) ![uT, dT] =' pvOneT pvId)
  -- `|codeToBits0 y| ≤ 5 * |codeToBits0 x| + 12` encoded via a `PV_1` predicate symbol.
  let pvYLenOk : PVFunc 0 2 := pvFuncOfPlain
    (fun v => if (codeToBits0 (v 1)).length ≤ 5 * (codeToBits0 (v 0)).length + 12 then 1 else 0)
    (by
      have h0 := ComputableInPolyTime.length_bits.comp (computableInPolyTime_codeToBits0.comp
        (computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 0))
      have h1 := ComputableInPolyTime.length_bits.comp (computableInPolyTime_codeToBits0.comp
        (computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 1))
      have hle := ComputableInPolyTime.unary_le.comp
        (h1.prod (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_mul.comp
            ((ComputableInPolyTime.const (encOut := encUnary) 5).prod h0)).prod
            (ComputableInPolyTime.const (encOut := encUnary) 12))))
      exact (ComputableInPolyTime.ite' hle (.const (encOut := encNat) 1)
        (.const (encOut := encNat) 0)).of_enc_eq fun v => by
          simp only [Function.comp_apply, decide_eq_true_eq])
  let ψ : (PVLang 0).BoundedFormula (Fin 2) 1 :=
    (pvFuncT pvId pvYLenOk ![xT, yT] =' pvOneT pvId) ⊓
    (prem ⟹ lbErrorMatrix V hV p q hq uT dT yT c2T)
  have hψ : ψ.IsQF := by
    have hpQF : prem.IsQF :=
      ((BoundedFormula.IsAtomic.equal _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF).inf
        (BoundedFormula.IsAtomic.equal _ _).isQF
    exact (BoundedFormula.IsAtomic.equal _ _).isQF.inf
      (hpQF.imp (isQF_lbErrorMatrix V hV p q hq _ _ _ _))
  have htBound : ∀ X Y Z : List Bool, Z.length = P.pZ.eval X.length →
      bitsToCode0 Z ≤ pvLBSearchBound2.fn ![bitsToCode0 X, bitsToCode0 Y] := by
    intro X Y Z hZlen
    rw [pvLBSearchBound2_fn]
    have hZeq : Z.length = 12 + 4 * X.length := by
      simpa [P, lbSearchProblem, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X] using hZlen
    have h1 : bitsToCode0 Z < 2 ^ (bitsToCode0 Z).size := Nat.lt_size_self _
    have h2 : (bitsToCode0 Z).size ≤ 4 * (bitsToCode0 X).size + 18 := by
      have hsZ := bitsToCode0_size_le Z
      have hsX : X.length ≤ (bitsToCode0 X).size + 1 := by
        have h := length_codeToBits0_le (bitsToCode0 X)
        rwa [codeToBits0_bitsToCode0] at h
      omega
    exact le_of_lt (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2))
  have hSound : ∀ X Y Z : List Bool, Z.length = P.pZ.eval X.length →
      @BoundedFormula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin 2) 1 ψ
        ![bitsToCode0 X, bitsToCode0 Y] ![bitsToCode0 Z] →
      P.φ (X, Y, Z) = true := by
    intro X Y Z _ hR
    let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
    have hrel0 : ∀ a b : ℕ, Structure.RelMap (pvId.onRelation PVRel.le) ![a, b] ↔ a ≤ b :=
      fun a b => pvNatStructure_relMap_le (i := 0) ![a, b]
    have hfun0 : ∀ {k : ℕ} (f : PVFunc 0 k) (w : Fin k → ℕ),
        Structure.funMap (pvId.onFunction f) w = f.fn w := fun f w => pvNatStructure_funMap f w
    have hmat := (realize_nat_lbErrorMatrix (p := p) hV hq uT dT yT c2T
      ![bitsToCode0 X, bitsToCode0 Y] ![bitsToCode0 Z]).mp
    simp only [ψ, prem, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
      BoundedFormula.realize_bdEqual, realize_pvLe, realize_pvOneT, realize_pvFuncT0,
      realize_pvFuncT1, realize_pvFuncT2, Term.realize, Sum.elim_inl, hrel0, hfun0,
      uT, dT, xT, yT, zT, c2T, Matrix.cons_val_zero, Matrix.cons_val_one, pvOne_fn,
      pvUnframeCode_fn, pvDropFrameCode_fn, pvConstNat_fn, pvNOfU_fn, pvIsPowTwoLen_fn,
      pvIsCoNondetCode_fn, codeToBits0_bitsToCode0] at hR
    obtain ⟨hY_ok, hImp⟩ := hR
    have hYlen : Y.length ≤ 5 * X.length + 12 := by
      simp only [pvYLenOk, pvFuncOfPlain_fn, Matrix.cons_val_zero, Matrix.cons_val_one,
        codeToBits0_bitsToCode0] at hY_ok
      by_contra hlt; simp [hlt] at hY_ok
    simp only [P, lbSearchProblem, lbSearchMatrixBool, hYlen, decide_true, Bool.true_and]
    change (if (isPowTwoLen (bitsToCode0 (unframe X)) &&
        decide (n₁ ≤ nOfU (bitsToCode0 (unframe X))) &&
        isCoNondetCode (nOfU (bitsToCode0 (unframe X)))
          (deltaSizeCap p q (bitsToCode0 (unframe X))) (dropFrame X)) = true then _ else true) =
      true
    by_cases hpcond : (isPowTwoLen (bitsToCode0 (unframe X)) &&
        decide (n₁ ≤ nOfU (bitsToCode0 (unframe X))) &&
        isCoNondetCode (nOfU (bitsToCode0 (unframe X)))
          (deltaSizeCap p q (bitsToCode0 (unframe X))) (dropFrame X)) = true
    · simp only [hpcond, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpcond
      obtain ⟨⟨hpow, hge⟩, hco⟩ := hpcond
      have hsem := hmat (hImp ⟨⟨by simp [hpow], hge⟩, by simp [hco]⟩)
      simp only [uT, dT, xT, yT, zT, c2T, realize_pvFuncT1, realize_pvFuncT2, Term.realize,
        Sum.elim_inl, Sum.elim_inr, hfun0, Matrix.cons_val_zero, Matrix.cons_val_one,
        pvUnframeCode_fn, pvDropFrameCode_fn, pvTrimC2_fn, codeToBits0_bitsToCode0] at hsem
      obtain ⟨hx_len, hdisj⟩ := hsem
      simp only [hx_len, decide_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
      rcases hdisj with ⟨hy_l, hz_l, hVy, hDz⟩ | ⟨hVy', hDz'⟩
      · exact Or.inl ⟨⟨⟨hy_l, hz_l⟩, hVy⟩, hDz⟩
      · refine Or.inr ⟨?_, ?_⟩
        · by_cases h : (unframe (trimC2Bits (bitsToCode0 (unframe X)) Z)).length =
              deltaSizeCap p q (bitsToCode0 (unframe X))
          · exact Or.inr (hVy' h)
          · exact Or.inl h
        · by_cases h : (unframe (dropFrame (trimC2Bits (bitsToCode0 (unframe X)) Z))).length =
              coNondetWitLen (nOfU (bitsToCode0 (unframe X))) (dropFrame X)
          · exact Or.inr (hDz' h)
          · exact Or.inl h
    · simp only [Bool.eq_false_iff.mpr hpcond]; rfl
  have hProvM : ∀ (M : Type) [(PVLang 0).Structure M]
      [M ⊨ (TPV 0 ∪ (pvLangHom (Nat.zero_le 0)).onTheory
        (lindBScheme pvId (pvBitLen 0) (fun {_} χ => IsStrictSigmaB 1 χ)))]
      [Nonempty M] (x : M),
      ∃ y : M, ∀ z : M,
        Structure.RelMap (L := PVLang 0) PVRel.le
          ![z, Structure.funMap (L := PVLang 0) pvLBSearchBound2 ![x, y] ] →
        ψ.Realize ![x, y] ![z] := by
    intro M _ hM _ x
    have hML : M ⊨ pv1LLINDTheory := by rw [pv1LLINDTheory_eq_onTheory]; exact hM
    have hM0 : M ⊨ TPV 0 := Theory.Model.mono hML Set.subset_union_left
    have : M ⊨ TPV 0 := hM0
    have hOne := lbSentence_implies_one (M := M) hV hp hpq n₀
      (Theory.models_sentence_iff.mp hProv (Theory.ModelType.of pv1LLINDTheory M))
    let uM : M := Structure.funMap (pvId.onFunction pvUnframeCode) ![x]
    let dM : M := Structure.funMap (pvId.onFunction pvDropFrameCode) ![x]
    -- Universal QF facts lifted from `ℕ` to `M` via `pv0_fact`.
    let fv0 : (PVLang 0).Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 0)
    let fv1 : (PVLang 0).Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 1)
    let fv2 : (PVLang 0).Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 2)
    let uF := pvFuncT pvId pvUnframeCode ![fv0]
    let dF := pvFuncT pvId pvDropFrameCode ![fv0]
    let wF := pvFuncT pvId pvTrimW3 ![uF, fv1]
    let cF := pvFuncT pvId pvTrimC2 ![uF, fv2]
    let premF : (PVLang 0).Formula (Fin 3) :=
      (pvFuncT pvId pvIsPowTwoLen ![uF] =' pvOneT pvId) ⊓
      pvLe pvId (pvFuncT pvId (pvConstNat n₁) ![]) (pvFuncT pvId pvNOfU ![uF]) ⊓
      (pvFuncT pvId (pvIsCoNondetCode p q hq) ![uF, dF] =' pvOneT pvId)
    have hrel0 : ∀ a b : ℕ, @Structure.RelMap (PVLang 0) ℕ (pvNatStructure 0) 2
        (pvId.onRelation PVRel.le) ![a, b] ↔ a ≤ b :=
      fun a b => pvNatStructure_relMap_le (i := 0) ![a, b]
    have hfun0 : ∀ {k : ℕ} (f : PVFunc 0 k) (w : Fin k → ℕ),
        @Structure.funMap (PVLang 0) ℕ (pvNatStructure 0) k (pvId.onFunction f) w = f.fn w :=
      fun f w => pvNatStructure_funMap f w
    have hfact_c2 := pv0_fact (M := M)
      (pvLe pvId cF (pvFuncT pvId pvCounterexBound ![uF]))
      (BoundedFormula.IsAtomic.rel _ _).isQF (fun v => by
        let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
        simp only [Formula.Realize, realize_pvLe, realize_pvFuncT1, realize_pvFuncT2, cF, uF,
          fv0, fv2, Term.realize, Sum.elim_inl, hrel0, hfun0]
        exact pvTrimC2_le_counterexBound _ _)
    have hfact_ylen := pv0_fact (M := M)
      (pvFuncT pvId pvYLenOk ![fv0, wF] =' pvOneT pvId)
      (BoundedFormula.IsAtomic.equal _ _).isQF (fun v => by
        let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
        simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvOneT,
          realize_pvFuncT1, realize_pvFuncT2, wF, uF, fv0, fv1, Term.realize, Sum.elim_inl,
          hfun0, pvOne_fn, pvYLenOk, pvFuncOfPlain_fn, pvTrimW3_fn, pvUnframeCode_fn,
          codeToBits0_bitsToCode0, Matrix.cons_val_zero, Matrix.cons_val_one]
        have h1 := length_trimW3Bits_le (bitsToCode0 (unframe (codeToBits0 (v 0))))
          (codeToBits0 (v 1))
        have h2 : (bitsToCode0 (unframe (codeToBits0 (v 0)))).size ≤
            (codeToBits0 (v 0)).length + 1 :=
          (bitsToCode0_size_le _).trans (Nat.add_le_add_right (length_unframe_le _) 1)
        have hle : (trimW3Bits (bitsToCode0 (unframe (codeToBits0 (v 0))))
            (codeToBits0 (v 1))).length ≤ 5 * (codeToBits0 (v 0)).length + 12 := by omega
        simp [hle])
    have hfact_pres := pv0_fact (M := M)
      ((premF ⊓ lbErrorMatrix V hV p q hq uF dF fv1 cF) ⟹
        lbErrorMatrix V hV p q hq uF dF wF cF)
      (((BoundedFormula.IsAtomic.equal _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF).inf
        (BoundedFormula.IsAtomic.equal _ _).isQF |>.inf
        (isQF_lbErrorMatrix V hV p q hq _ _ _ _) |>.imp
        (isQF_lbErrorMatrix V hV p q hq _ _ _ _))
      (fun v => by
        let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
        intro hpre
        simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
          realize_pvLe, realize_pvOneT, realize_pvFuncT0, realize_pvFuncT1, realize_pvFuncT2,
          premF, uF, dF, fv0, Term.realize, Sum.elim_inl, hrel0, hfun0,
          pvOne_fn, pvConstNat_fn, pvNOfU_fn, pvIsPowTwoLen_fn,
          pvIsCoNondetCode_fn, pvUnframeCode_fn, pvDropFrameCode_fn,
          codeToBits0_bitsToCode0] at hpre
        obtain ⟨⟨⟨hpow, _⟩, hco⟩, hmat1⟩ := hpre
        have hpow' : isPowTwoLen (bitsToCode0 (unframe (codeToBits0 (v 0)))) = true := by
          cases h : isPowTwoLen (bitsToCode0 (unframe (codeToBits0 (v 0)))) <;> simp_all
        have hco' : isCoNondetCode (nOfU (bitsToCode0 (unframe (codeToBits0 (v 0)))))
            (deltaSizeCap p q (bitsToCode0 (unframe (codeToBits0 (v 0)))))
            (dropFrame (codeToBits0 (v 0))) = true := by
          cases h : isCoNondetCode (nOfU (bitsToCode0 (unframe (codeToBits0 (v 0)))))
              (deltaSizeCap p q (bitsToCode0 (unframe (codeToBits0 (v 0)))))
              (dropFrame (codeToBits0 (v 0))) <;> simp_all
        have h1 := (realize_nat_lbErrorMatrix (p := p) (q := q) hV hq uF dF fv1 cF v Fin.elim0).mp
          hmat1
        refine (realize_nat_lbErrorMatrix (p := p) (q := q) hV hq uF dF wF cF v Fin.elim0).mpr ?_
        simp only [uF, dF, wF, cF, fv0, fv1, fv2, realize_pvFuncT1, realize_pvFuncT2, Term.realize,
          Sum.elim_inl, hfun0, pvUnframeCode_fn, pvDropFrameCode_fn, pvTrimW3_fn,
          pvTrimC2_fn, codeToBits0_bitsToCode0] at h1 ⊢
        set u0 := bitsToCode0 (unframe (codeToBits0 (v 0)))
        have hn_le : nOfU u0 ≤ u0.size := by
          have h2 : u0.size = 2 ^ nOfU u0 := (isPowTwoLen_eq_true_iff u0).mp hpow'
          rw [h2]; exact Nat.lt_two_pow_self.le
        have hs_le : deltaSizeCap p q u0 ≤ u0.size := Nat.min_le_right _ _
        have hL_le : coNondetWitLen (nOfU u0) (dropFrame (codeToBits0 (v 0))) ≤ u0.size := by
          obtain ⟨L, hLle, C, _, hCeq⟩ := isCoNondetCode_eq_true_iff.mp hco'
          rw [hCeq, coNondetWitLen_encCircuit]; exact hLle.trans hs_le
        obtain ⟨hx_l, hdisj⟩ := h1
        have hx_eq : unpair3_1 (trimW3Bits u0 (codeToBits0 (v 1))) =
            unpair3_1 (codeToBits0 (v 1)) := by
          simp only [trimW3Bits, unpair3_1_pair3]
          exact List.take_of_length_le (by omega)
        rw [hx_eq]
        refine ⟨hx_l, hdisj.imp ?_ ?_⟩
        · rintro ⟨hy_l, hz_l, hVy, hDz⟩
          have hy_eq : unpair3_2 (trimW3Bits u0 (codeToBits0 (v 1))) =
              unpair3_2 (codeToBits0 (v 1)) := by
            simp only [trimW3Bits, unpair3_2_pair3]
            exact List.take_of_length_le (by omega)
          have hz_eq : unpair3_3 (trimW3Bits u0 (codeToBits0 (v 1))) =
              unpair3_3 (codeToBits0 (v 1)) := by
            simp only [trimW3Bits, unpair3_3_pair3]
            exact List.take_of_length_le (by omega)
          rw [hy_eq, hz_eq]; exact ⟨hy_l, hz_l, hVy, hDz⟩
        · exact id)
    -- Extract `w3` from `hOne` when `prem(uM, dM)` holds; otherwise use `0`.
    have hOne' := (realize_lbSentenceOne hV hq n₁ (M := M)).mp hOne
    by_cases hpr :
        (Structure.funMap (pvId.onFunction pvIsPowTwoLen) ![uM] =
          Structure.funMap (pvId.onFunction (pvOne 0)) ![] ∧
         Structure.RelMap (pvId.onRelation PVRel.le)
          ![Structure.funMap (pvId.onFunction (pvConstNat n₁)) ![],
            Structure.funMap (pvId.onFunction pvNOfU) ![uM] ]) ∧
        Structure.funMap (pvId.onFunction (pvIsCoNondetCode p q hq)) ![uM, dM] =
          Structure.funMap (pvId.onFunction (pvOne 0)) ![]
    · obtain ⟨w3, hw3⟩ := hOne' uM dM hpr
      let yM : M := Structure.funMap (pvId.onFunction pvTrimW3) ![uM, w3]
      refine ⟨yM, fun z _ => ?_⟩
      have hyl := hfact_ylen ![x, w3, z]
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvOneT,
        realize_pvFuncT1, realize_pvFuncT2, wF, uF, fv0, fv1, Term.realize, Sum.elim_inl,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hyl
      have hc2 := hfact_c2 ![x, w3, z]
      simp only [Formula.Realize, realize_pvLe, realize_pvFuncT1, realize_pvFuncT2, cF, uF,
        fv0, fv2, Term.realize, Sum.elim_inl, Matrix.cons_val_zero] at hc2
      have hinst := hw3 (Structure.funMap (pvId.onFunction pvTrimC2) ![uM, z]) hc2
      have hpres := hfact_pres ![x, w3, z]
      simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        BoundedFormula.realize_bdEqual, realize_pvLe, realize_pvOneT, realize_pvFuncT0,
        realize_pvFuncT1, realize_pvFuncT2, premF, uF, dF, fv0, Term.realize, Sum.elim_inl,
        Matrix.cons_val_zero] at hpres
      have hmat_w3 : (lbErrorMatrix V hV p q hq uF dF fv1 cF).Realize ![x, w3, z] Fin.elim0 :=
        (realize_lbErrorMatrix_eq_iff V hV p q hq _ _ _ _ _ _ _ _ _ _ _ _
          (by simp [uF, fv0, realize_pvFuncT1, Fin.snoc, uM])
          (by simp [dF, fv0, realize_pvFuncT1, Fin.snoc, dM])
          (by simp [fv1, Fin.snoc])
          (by simp [cF, uF, fv0, fv2, realize_pvFuncT1, realize_pvFuncT2, Fin.snoc, uM])).mp hinst
      have hmat_yM := hpres ⟨hpr, hmat_w3⟩
      simp only [ψ, prem, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
        BoundedFormula.realize_bdEqual, realize_pvLe, realize_pvOneT, realize_pvFuncT0,
        realize_pvFuncT1, realize_pvFuncT2, Term.realize, Sum.elim_inl,
        uT, dT, xT, yT, zT, c2T, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨hyl, fun _ => ?_⟩
      exact (realize_lbErrorMatrix_eq_iff V hV p q hq _ _ _ _ _ _ _ _ _ _ _ _
        (by simp [realize_pvFuncT1])
        (by simp [realize_pvFuncT1])
        (by simp [wF, uF, fv0, fv1, realize_pvFuncT1, realize_pvFuncT2, yM, uM])
        (by simp [cF, uF, fv0, fv2, realize_pvFuncT1, realize_pvFuncT2])).mp
        hmat_yM
    · let y0 : M := Structure.funMap (pvId.onFunction pvTrimW3)
        ![uM, Structure.funMap (pvId.onFunction (pvZero 0)) ![] ]
      refine ⟨y0, fun z _ => ?_⟩
      have hyl := hfact_ylen ![x, Structure.funMap (pvId.onFunction (pvZero 0)) ![], z]
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvOneT,
        realize_pvFuncT1, realize_pvFuncT2, wF, uF, fv0, fv1, Term.realize, Sum.elim_inl,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hyl
      simp only [ψ, prem, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
        BoundedFormula.realize_bdEqual, realize_pvLe, realize_pvOneT, realize_pvFuncT0,
        realize_pvFuncT1, realize_pvFuncT2, Term.realize, Sum.elim_inl,
        uT, dT, xT, yT, zT, c2T, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨hyl, fun h => absurd h hpr⟩
  exact thm_llind_witness P pvLBSearchBound2 htBound ψ hψ hSound hProvM

/-! ### De Morgan Circuit Synthesis Helpers for the Approximator `𝒟` -/

/-- A constant Boolean function on `N` inputs has De Morgan complexity at most `1`. -/
theorem complexity_const_le (N : ℕ) (b : Bool) :
    complexity interpretation (single (fun _ : Fin N → Bool => b)) ≤ 1 := by
  have hc : ((Formula.const b : Formula Boolean.signature N).toCircuit).Computes
      interpretation (single fun _ : Fin N → Bool => b) := by
    intro x; funext i; fin_cases i; simp [Formula.const, interpretation]
  exact (complexity_le_of_computes _ hc).trans (by simp [Formula.const])

/-- Selecting between two fixed constant bits `b₁, b₀` based on a Boolean predicate `p` costs at
most `complexity p + 1` De Morgan gates. -/
theorem complexity_ite_const_le {N : ℕ} (p : BooleanFunction N) (b₁ b₀ : Bool) :
    complexity interpretation (single fun y => if p y then b₁ else b₀) ≤
      complexity interpretation (single p) + 1 := by
  cases b₁ <;> cases b₀
  · have h : (fun y => if p y then false else false) = fun _ => false := by
      funext y; cases p y <;> rfl
    rw [h]; exact (complexity_const_le N false).trans (Nat.le_add_left 1 _)
  · have h : (fun y => if p y then false else true) = fun y => !p y := by
      funext y; cases p y <;> rfl
    rw [h]; exact complexity_not_le p
  · have h : (fun y => if p y then true else false) = p := by
      funext y; cases p y <;> rfl
    rw [h]; exact Nat.le_succ _
  · have h : (fun y => if p y then true else true) = fun _ => true := by
      funext y; cases p y <;> rfl
    rw [h]; exact (complexity_const_le N true).trans (Nat.le_add_left 1 _)

/-- Conjoining a list of `k` Boolean predicates of complexity `≤ B` costs `≤ k * (B + 1) + 1`. -/
theorem complexity_all_list_le {N : ℕ} (fs : List (BooleanFunction N)) (B : ℕ)
    (hfs : ∀ f ∈ fs, complexity interpretation (single f) ≤ B) :
    complexity interpretation (single fun y => fs.all fun f => f y) ≤
      fs.length * (B + 1) + 1 := by
  induction fs with
  | nil => simpa using complexity_const_le N true
  | cons f tl ih =>
    have hf := hfs f (List.mem_cons_self ..)
    have htl := ih fun g hg => hfs g (List.mem_cons_of_mem _ hg)
    have heq : (fun y => (f :: tl).all fun g => g y) =
        fun y => f y && tl.all fun g => g y := by
      funext y; simp
    rw [heq]
    have h1 := complexity_and_le f (fun y => tl.all fun g => g y)
    simp only [List.length_cons]
    nlinarith

/-- Pairing two multi-output circuits on the same `N` inputs (`Fin.append`) costs at most the sum
of their complexities. -/
theorem complexity_finAppend_le {N M₁ M₂ : ℕ}
    (f₁ : (Fin N → Bool) → Fin M₁ → Bool) (f₂ : (Fin N → Bool) → Fin M₂ → Bool) :
    complexity interpretation (fun y => Fin.append (f₁ y) (f₂ y)) ≤
      complexity interpretation f₁ + complexity interpretation f₂ := by
  obtain ⟨c₁, hc₁, hs₁⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := f₁)
  obtain ⟨c₂, hc₂, hs₂⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := f₂)
  exact (complexity_le_of_computes (c₁.append c₂) (hc₁.append hc₂)).trans
    (by rw [Circuit.size_append, hs₁, hs₂])

/-- Concatenating a list of fixed-length bitstring functions `g_j : (Fin N → Bool) → List Bool`
(each of length `L` and circuit complexity `≤ S`) has circuit complexity `≤ k * S`. -/
theorem complexity_flatten_fixed_le {N L : ℕ}
    (gs : List ((Fin N → Bool) → Fin L → Bool)) (S : ℕ)
    (hgs : ∀ g ∈ gs, complexity interpretation g ≤ S) :
    complexity interpretation
        (fun (y : Fin N → Bool) (j : Fin (gs.length * L)) =>
          ((gs.map fun g => List.ofFn (g y)).flatten).getD j.1 false) ≤
      gs.length * S := by
  induction gs with
  | nil =>
    simp only [List.length_nil]
    have h0 : (fun (y : Fin N → Bool) (j : Fin (0 * L)) =>
        ((([] : List ((Fin N → Bool) → Fin L → Bool)).map fun g => List.ofFn (g y)).flatten).getD
          j.1 false) =
        (Circuit.wiring Boolean.signature
          (fun j : Fin (0 * L) => Fin.elim0 (by simpa using j))).eval interpretation := by
      funext y j; exact Fin.elim0 (by simpa using j)
    rw [h0]
    exact (complexity_le_of_computes _ fun _ => rfl).trans (by simp)
  | cons g tl ih =>
    have hg := hgs g (List.mem_cons_self ..)
    have htl := ih fun h hh => hgs h (List.mem_cons_of_mem _ hh)
    have hpair := complexity_finAppend_le g
      (fun (y : Fin N → Bool) (j : Fin (tl.length * L)) =>
        ((tl.map fun h => List.ofFn (h y)).flatten).getD j.1 false)
    have heq_len : L + tl.length * L = (g :: tl).length * L := by
      simp [List.length_cons, Nat.add_mul, Nat.add_comm]
    let wire : Circuit Boolean.signature (L + tl.length * L) ((g :: tl).length * L) :=
      Circuit.wiring Boolean.signature (fun j => Fin.cast heq_len.symm j)
    have hrew : (fun (y : Fin N → Bool) (j : Fin ((g :: tl).length * L)) =>
          (((g :: tl).map fun h => List.ofFn (h y)).flatten).getD j.1 false) =
        wire.eval interpretation ∘ fun y => Fin.append (g y)
          (fun j : Fin (tl.length * L) =>
            ((tl.map fun h => List.ofFn (h y)).flatten).getD j.1 false) := by
      funext y j
      simp only [Function.comp_apply, wire, Circuit.eval_wiring, List.map_cons, List.flatten_cons]
      have hlt_all : j.1 < L + ((tl.map fun h => List.ofFn (h y)).flatten).length := by
        have htl_len : ((tl.map fun h => List.ofFn (h y)).flatten).length = tl.length * L := by
          simp [List.length_flatten, List.map_map, Function.comp_def, List.sum_replicate]
        rw [htl_len]; have := j.2; omega
      by_cases hj : j.1 < L
      · have hcast : Fin.cast heq_len.symm j = Fin.castAdd (tl.length * L) ⟨j.1, hj⟩ := by
          ext; rfl
        rw [hcast, Fin.append_left, List.getD_eq_getElem _ _ (by simp [List.length_ofFn]; omega),
          List.getElem_append_left (by simp [hj]), List.getElem_ofFn]
      · have hj2 : j.1 - L < tl.length * L := by have := j.2; omega
        have hcast : Fin.cast heq_len.symm j = Fin.natAdd L ⟨j.1 - L, hj2⟩ := by
          ext; simp [Fin.natAdd]; omega
        have htl_len : ((tl.map fun h => List.ofFn (h y)).flatten).length = tl.length * L := by
          simp [List.length_flatten, List.map_map, Function.comp_def, List.sum_replicate]
        rw [hcast, Fin.append_right,
          List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_ofFn]; exact hlt_all),
          List.getElem_append_right (by rw [List.length_ofFn]; omega),
          List.getD_eq_getElem _ _ (by rw [htl_len]; exact hj2)]
        simp only [List.length_ofFn]
    rw [hrew]
    have hcomp := complexity_comp_le (I := interpretation)
      (fun y => Fin.append (g y)
        (fun j : Fin (tl.length * L) =>
          ((tl.map fun h => List.ofFn (h y)).flatten).getD j.1 false))
      (wire.eval interpretation)
    have hw0 : complexity interpretation (wire.eval interpretation) = 0 :=
      Nat.eq_zero_of_le_zero ((complexity_le_of_computes wire fun _ => rfl).trans (by simp [wire]))
    rw [hw0, add_zero] at hcomp
    calc _ ≤ _ := hcomp
      _ ≤ _ := hpair
      _ ≤ S + tl.length * S := Nat.add_le_add hg htl
      _ = (g :: tl).length * S := by simp [List.length_cons, Nat.add_mul, Nat.add_comm]

/-- Framing a fixed-length bitstring output costs at most `2` extra gates (it is a substitution of
the output wires with constant `true` and `false`). -/
theorem complexity_frame_bits_le {N M : ℕ} (f : (Fin N → Bool) → Fin M → Bool) :
    complexity interpretation
        (fun (y : Fin N → Bool) (j : Fin (2 * M + 1)) =>
          (frame (List.ofFn (f y))).getD j.1 false) ≤
      complexity interpretation f + 2 := by
  let ρ : Fin (2 * M + 1) → Fin M ⊕ Bool := fun j =>
    if h1 : j.1 < 2 * M then
      if j.1 % 2 = 0 then .inr true else .inl ⟨j.1 / 2, by omega⟩
    else .inr false
  have hrew : (fun (y : Fin N → Bool) (j : Fin (2 * M + 1)) =>
        (frame (List.ofFn (f y))).getD j.1 false) =
      substitute ρ ∘ f := by
    funext y j
    have hlen : (frame (List.ofFn (f y))).length = 2 * M + 1 := by simp [length_frame]
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact j.2), getElem_frame]
    simp only [Function.comp_apply, List.length_ofFn, List.getElem_ofFn, substitute, ρ]
    by_cases hj : j.1 < 2 * M
    · simp only [hj, ↓reduceDIte]
      split_ifs <;> simp
    · have hjeq : j.1 = 2 * M := by have := j.2; omega
      simp [hjeq]
  rw [hrew]
  have hcomp := complexity_comp_le (I := interpretation) f (substitute ρ)
  have hsub := complexity_substitute_le_two ρ
  omega

/-- **Design-overlap lookup bound (`unprovability.tex:145`)**: for any design
`D : Design m' N (n - 1) (2 ^ n)`, distinct blocks `x ≠ xLast`, fixed background `a`, and
arbitrary `R`-bit function `G` of `D.restrict x (D.extend xLast y a)`, the map `y ↦ G (...)` has
De Morgan circuit complexity at most `2 ^ n * (2 * n + 1) + R * (2 ^ n + 1) + 2`. -/
theorem complexity_design_overlap_le {n N m' R : ℕ}
    (D : Design m' N (n - 1) (2 ^ n)) {xLast x : Fin (2 ^ n)} (hx : x ≠ xLast)
    (a : Fin m' → Bool) (G : (Fin N → Bool) → Fin R → Bool) :
    complexity interpretation (fun y : Fin N → Bool => G (D.restrict x (D.extend xLast y a))) ≤
      2 ^ n * (2 * n + 1) + R * (2 ^ n + 1) + 2 := by
  classical
  let embLast := (D.block xLast).orderEmbOfFin (D.card_block xLast)
  let S : Finset (Fin N) := Finset.univ.filter fun j => embLast j ∈ D.block x
  have hScard : S.card ≤ n := by
    have hsub : S.image embLast ⊆ D.block x ∩ D.block xLast := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_inter.mpr ⟨hj, Finset.orderEmbOfFin_mem _ _ _⟩
    have hinj : (S.image embLast).card = S.card :=
      Finset.card_image_of_injective _ embLast.injective
    have hinter := D.card_inter_le hx
    have hle := Finset.card_le_card hsub
    omega
  set k := S.card
  let embS := S.orderEmbOfFin rfl
  let proj : Fin k → Fin N ⊕ Bool := fun i => .inl (embS i)
  let padY (z : Fin k → Bool) : Fin N → Bool := fun j =>
    if h : j ∈ S then z ((S.orderIsoOfFin rfl).symm ⟨j, h⟩) else false
  let tbl : (Fin k → Bool) → Fin R → Bool := fun z => G (D.restrict x (D.extend xLast (padY z) a))
  have hrew : (fun y : Fin N → Bool => G (D.restrict x (D.extend xLast y a))) =
      tbl ∘ substitute proj := by
    funext y
    dsimp only [Function.comp_apply, tbl]
    congr 1
    funext i
    simp only [Design.restrict_apply]
    set p := (D.block x).orderEmbOfFin (D.card_block x) i
    have hp_x : p ∈ D.block x := Finset.orderEmbOfFin_mem _ _ _
    by_cases hp_last : p ∈ D.block xLast
    · let j : Fin N := ((D.block xLast).orderIsoOfFin (D.card_block xLast)).symm ⟨p, hp_last⟩
      have hj_eq : embLast j = p := by
        dsimp only [embLast, j]
        rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
      have hjS : j ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hj_eq]; exact hp_x
      have h1 := D.extend_apply_orderEmbOfFin xLast y a j
      have h2 := D.extend_apply_orderEmbOfFin xLast (padY (substitute proj y)) a j
      rw [hj_eq] at h1 h2
      rw [h1, h2]
      simp only [padY, hjS, ↓reduceDIte, substitute, proj, embS]
      have h3 : S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨j, hjS⟩) = j := by
        rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
      rw [h3]; rfl
    · rw [D.extend_apply_of_notMem xLast _ _ hp_last, D.extend_apply_of_notMem xLast _ _ hp_last]
  rw [hrew]
  have hcomp := complexity_comp_le (I := interpretation) (substitute proj) tbl
  have htbl := complexity_le_lookup tbl
  have hsub := complexity_substitute_le_two proj
  have h2k : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hScard
  have hmul1 : 2 ^ k * (2 * k + 1) ≤ 2 ^ n * (2 * n + 1) :=
    Nat.mul_le_mul h2k (by omega)
  have hmul2 : R * (2 ^ k + 1) ≤ R * (2 ^ n + 1) :=
    Nat.mul_le_mul_left R (Nat.add_le_add_right h2k 1)
  omega

/-- Composing a `PPoly` language `L` (with size bound `c * (m + 1) ^ c`) with a fixed-length
bitstring circuit of length `M` and complexity `≤ S` yields a 1-output predicate of complexity
`≤ c * (M + 1) ^ c + S`. -/
theorem complexity_mem_PPoly_comp_bits_le {N M c S : ℕ} {L : Language Bool}
    (hL : L ∈ SIZE fun m => c * (m + 1) ^ c)
    (g : (Fin N → Bool) → Fin M → Bool) (hg : complexity interpretation g ≤ S) :
    complexity interpretation (single fun y => L.slice M (g y)) ≤
      c * (M + 1) ^ c + S := by
  have h1 := complexity_comp_le (I := interpretation) g (single (L.slice M))
  have h2 : complexity interpretation (single (L.slice M)) ≤ c * (M + 1) ^ c := hL M
  have heq : (single fun y => L.slice M (g y)) = single (L.slice M) ∘ g := rfl
  rw [heq]
  exact h1.trans ((Nat.add_le_add hg h2).trans (by omega))

end Papers.arxiv_2602_19934
