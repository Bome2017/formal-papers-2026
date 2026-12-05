module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Li, Andi Han, Dai Shi, Jiaojiao
   Jiang, Junbin Gao, "On Computational Hardness of Mistake-Bounded Language Generation: A
   Random-Oracle Query Separation", arXiv:2608.05029, https://arxiv.org/abs/2608.05029. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Probabilistic.Oracle.Composition
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.QueriesWith
public import Papers.arxiv_2608_05029.InteractiveExec

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.Finset.Card
import Mathlib.Probability.BorelCantelli

/-!
# Construction Properties `(S1)` and `(S2)` (`arXiv:2608.05029`)

This module proves properties `(S1)` and `(S2)` of `C* = collection H` from `lem:construction`:

- `(S1)`: Uniqueness at `(λ, i)`, 1-query membership test `s1MemberProg`, and 1-query enumerator
  `s1EnumProg` with `Cslib.Probability.IsOraclePPTOn` certificates.
- `(S2)`: Infinite agreement indices `agreementEvent` of `oracleMeasure = 1`, implying
  `closureDim (collection H) = 0` almost surely (as well as cold-start agreement over all
  `{0, 1}^λ`).
-/

public section

namespace Papers.arxiv_2608_05029

open MeasureTheory ProbabilityTheory Cslib Cslib.Probability
open Turing Turing.MultiTapeTM
open scoped ENNReal

/-! ### `(S1)`: Canonical graph, uniqueness, membership, and polynomial-time enumerator -/

/-- For each `(len, i, b)`, `pointOf H len b i` is the unique string with index `i` and tag
`len` in `langOf H len b` (`lem:construction` `(S1)`). -/
theorem pointOf_unique_idx (H : Oracle) (len : ℕ+) (b : Cslib.BitString len) (i : ℕ+)
    (w : Cslib.BitString len) :
    encodeTaggedPoint ⟨len, i, w⟩ ∈ langOf H len b ↔ w = H ⟨len, b, i⟩ := by
  constructor
  · rintro ⟨j, hj⟩
    have hp := encodeTaggedPoint_injective hj
    have hidx : j = i := (TaggedPoint.mk.inj hp).2.1
    subst hidx
    exact eq_of_heq (TaggedPoint.mk.inj hp).2.2.symm
  · rintro rfl
    exact ⟨i, rfl⟩

/-- Decoded membership characterization: `x ∈ langOf H len b` iff `decodeTaggedPoint? x` yields a
point with length `len` matching `H ⟨len, b, idx⟩` (`lem:construction` `(S1)`). -/
theorem mem_langOf_iff_decodeTaggedPoint (H : Oracle) (len : ℕ+) (b : Cslib.BitString len)
    (x : List Bool) :
    x ∈ langOf H len b ↔
      ∃ p : TaggedPoint, decodeTaggedPoint? x = some p ∧
        ∃ h : p.len = len, (h ▸ p.val) = H ⟨len, b, p.idx⟩ := by
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨⟨len, i, H ⟨len, b, i⟩⟩, decodeTaggedPoint?_encode _, rfl, rfl⟩
  · rintro ⟨⟨l, i, v⟩, hdec, hlen, hval⟩
    dsimp only at hlen hval
    subst hlen
    dsimp only at hval
    rw [decodeTaggedPoint?_eq_some_iff] at hdec
    rw [← hdec, hval]
    exact ⟨i, rfl⟩

/-- Boolean check that decoded triple `(l, i, bits)` is a valid tag matching `bBits.length`
and `x`. -/
@[expose] def s1ValidTriple (bBits x : List Bool) (t : ℕ × ℕ × List Bool) : Bool :=
  decide (0 < t.1) && decide (0 < t.2.1) && decide (t.2.2.length = t.1) &&
    decide (t.1 = bBits.length) && decide (encPointFields t = x)

/-- Request word sent to the oracle by `s1MemberProg`. -/
@[expose] def s1MemberReq (input : List Bool × List Bool) : List Bool :=
  encPointFields (input.1.length, (pointFieldsDecoder.decode input.2).2.1, input.1)

/-- Single-query word-oracle membership decider `s1MemberProg` for `x ∈ L_b` (`(S1)`). -/
@[expose] def s1MemberProg (input : List Bool × List Bool) : WordOracleComp Unit Bool :=
  if s1ValidTriple input.1 input.2 (pointFieldsDecoder.decode input.2) then
    (fun reply => decide (reply = (pointFieldsDecoder.decode input.2).2.2)) <$>
      (List.take input.1.length <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), s1MemberReq input))
  else
    pure false

private theorem computableInPolyTime_encPointFields :
    ComputableInPolyTime (fun t : ℕ × ℕ × List Bool => encPointFields t)
      (encPair encNat (encPair encNat encBits)) encBits :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_bitsLength :
    ComputableInPolyTime (fun w : List Bool => w.length) encBits encNat :=
  ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.encoding_length encBits)

private theorem computableInPolyTime_s1Decode :
    ComputableInPolyTime (fun input : List Bool × List Bool =>
      pointFieldsDecoder.decode input.2)
      (encPair encBits encBits) (encPair encNat (encPair encNat encBits)) :=
  pointFieldsDecoder.computableInPolyTime.comp (ComputableInPolyTime.snd encBits encBits)

private theorem computableInPolyTime_s1Cond :
    ComputableInPolyTime (fun input : List Bool × List Bool =>
      s1ValidTriple input.1 input.2 (pointFieldsDecoder.decode input.2))
      (encPair encBits encBits) encBool := by
  let encIn := encPair encBits encBits
  have hbBits : ComputableInPolyTime (fun input : List Bool × List Bool => input.1)
      encIn encBits := ComputableInPolyTime.fst encBits encBits
  have hx : ComputableInPolyTime (fun input : List Bool × List Bool => input.2)
      encIn encBits := ComputableInPolyTime.snd encBits encBits
  have hdec := computableInPolyTime_s1Decode
  have hl := (ComputableInPolyTime.fst encNat (encPair encNat encBits)).comp hdec
  have hrest := (ComputableInPolyTime.snd encNat (encPair encNat encBits)).comp hdec
  have hi := (ComputableInPolyTime.fst encNat encBits).comp hrest
  have hbits := (ComputableInPolyTime.snd encNat encBits).comp hrest
  have h0ltl := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) hl
  have h0lti := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) hi
  have hblen := computableInPolyTime_bitsLength.comp hbits
  have heqLen := ComputableInPolyTime.decide_eq' hblen hl
  have hbBitsLen := computableInPolyTime_bitsLength.comp hbBits
  have heqBLen := ComputableInPolyTime.decide_eq' hl hbBitsLen
  have henc := computableInPolyTime_encPointFields.comp hdec
  have heqEnc := ComputableInPolyTime.decide_eq' henc hx
  exact (((h0ltl.bool_and' h0lti).bool_and' heqLen).bool_and' heqBLen).bool_and' heqEnc

private theorem computableInPolyTime_s1Req :
    ComputableInPolyTime s1MemberReq (encPair encBits encBits) encBits := by
  have hbBits := ComputableInPolyTime.fst encBits encBits
  have hlenNat := computableInPolyTime_bitsLength.comp hbBits
  have hi := (ComputableInPolyTime.fst encNat encBits).comp
    ((ComputableInPolyTime.snd encNat (encPair encNat encBits)).comp computableInPolyTime_s1Decode)
  exact computableInPolyTime_encPointFields.comp (hlenNat.prod (hi.prod hbBits))

private theorem isOraclePPTOn_s1MemberYes :
    IsOraclePPTOn (encPair encBits encBits) encBool (fun input : List Bool × List Bool =>
      (fun reply => decide (reply = (pointFieldsDecoder.decode input.2).2.2)) <$>
        (List.take input.1.length <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), s1MemberReq input))) := by
  have hbBits := ComputableInPolyTime.fst encBits encBits
  have hlim : ComputableInPolyTime (fun input : List Bool × List Bool => input.1.length)
      (encPair encBits encBits) encUnary :=
    (ComputableInPolyTime.encoding_length encBits).comp hbBits
  have hquery := IsOraclePPTOn.query_take () computableInPolyTime_s1Req hlim
  have hbits := (ComputableInPolyTime.snd encNat encBits).comp
    ((ComputableInPolyTime.snd encNat (encPair encNat encBits)).comp computableInPolyTime_s1Decode)
  have hpost := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.snd (encPair encBits encBits) encBits)
    (hbits.comp (ComputableInPolyTime.fst (encPair encBits encBits) encBits))
  exact hquery.map_with hpost

/-- `s1MemberProg` is uniform oracle polynomial-time (`IsOraclePPTOn`). -/
theorem isOraclePPTOn_s1MemberProg :
    IsOraclePPTOn (encPair encBits encBits) encBool s1MemberProg := by
  have hno : IsOraclePPTOn (Operation := Unit) (encPair encBits encBits) encBool
      (fun _ : List Bool × List Bool => pure false) :=
    (ComputableInPolyTime.const false).isOraclePPTOn
  exact IsOraclePPTOn.ite computableInPolyTime_s1Cond isOraclePPTOn_s1MemberYes hno

/-- Against `taggedBoolOracle H`, `s1MemberProg` decides `x ∈ langOf H len b` using at most
one query (`lem:construction` `(S1)`). -/
theorem s1MemberProg_spec (H : Oracle) (len : ℕ+) (b : Cslib.BitString len) (x : List Bool) :
    let handler : Unit × List Bool → StateT Unit PMF (List Bool) :=
      fun p s => PMF.pure (taggedBoolOracle H p.2, s)
    let _ := Classical.propDecidable (x ∈ langOf H len b)
    ProbOracleComp.runWith handler (s1MemberProg (List.ofFn b, x)) () =
      PMF.pure (decide (x ∈ langOf H len b), ()) ∧
    ProbOracleComp.IsQueryBounded (s1MemberProg (List.ofFn b, x)) 1 := by
  classical
  dsimp only
  unfold s1MemberProg s1MemberReq
  rcases hdec : pointFieldsDecoder.decode x with ⟨l, i, bits⟩
  dsimp only
  have hlenb : (List.ofFn b).length = len.val := List.length_ofFn
  by_cases hv : s1ValidTriple (List.ofFn b) x (l, i, bits) = true
  · simp only [hv, ↓reduceIte]
    have hvalid : 0 < l ∧ 0 < i ∧ bits.length = l ∧ l = len.val ∧
        encPointFields (l, i, bits) = x := by
      unfold s1ValidTriple at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, hlenb] at hv
      exact ⟨hv.1.1.1.1, hv.1.1.1.2, hv.1.1.2, hv.1.2, hv.2⟩
    rcases hvalid with ⟨hlpos, hipos, hbitsLen, hlEq, hencEq⟩
    subst hlEq
    let oq : OracleQuery := ⟨len, b, ⟨i, hipos⟩⟩
    have hencQ : encPointFields (len.val, i, List.ofFn b) = encodeOracleQueryBits oq := rfl
    have htag : taggedBoolOracle H (encPointFields ((List.ofFn b).length, i, List.ofFn b)) =
        List.ofFn (H oq) := by
      rw [hlenb, hencQ]
      exact taggedBoolOracle_encodeOracleQueryBits H oq
    have htake : List.take (List.ofFn b).length (List.ofFn (H oq)) = List.ofFn (H oq) :=
      List.take_of_length_le (by simp [oq, hlenb])
    have hdecEq : (List.ofFn (H oq) = bits) ↔ (x ∈ langOf H len b) := by
      constructor
      · intro hbitsEq
        let w : Cslib.BitString len := fun k => bits[k.val]'(by rw [hbitsLen]; exact k.isLt)
        have hw : List.ofFn w = bits :=
          List.ext_getElem (by simp [hbitsLen]) (fun _ _ _ => by simp [w])
        have hwH : w = H oq := by
          funext k
          have hk := congrArg (fun ll : List Bool => ll[k.val]?) (hw.trans hbitsEq.symm)
          simpa [oq, List.getElem?_ofFn, k.isLt] using hk
        rw [← hencEq, ← hw, hwH]
        exact ⟨⟨i, hipos⟩, rfl⟩
      · rintro ⟨j, hj⟩
        have hpt : encodeTaggedPoint ⟨len, j, H ⟨len, b, j⟩⟩ =
            encPointFields (len.val, i, bits) := hj.trans hencEq.symm
        have htri := encPointFields.injective hpt
        have hjEq : j.val = i := (Prod.mk.inj (Prod.mk.inj htri).2).1
        have hjpn : j = ⟨i, hipos⟩ := PNat.coe_injective hjEq
        subst hjpn
        exact (Prod.mk.inj (Prod.mk.inj htri).2).2
    refine ⟨?_, ?_⟩
    · simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, htag,
        Prod.map_apply, id_eq, htake, PMF.pure_map]
      exact congrArg (fun bb => PMF.pure (bb, ())) (decide_eq_decide.mpr hdecEq)
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
  · simp only [hv]
    have hnotmem : x ∉ langOf H len b := by
      rintro ⟨j, hj⟩
      rw [pointOf_eq_encPointFields] at hj
      have hdecx := congrArg pointFieldsDecoder.decode hj.symm
      rw [pointFieldsDecoder.decode_enc] at hdecx
      rw [hdecx] at hdec
      cases hdec
      have hbad : s1ValidTriple (List.ofFn b) x
          (len.val, j.val, List.ofFn (H ⟨len, b, j⟩)) = true := by
        unfold s1ValidTriple
        simp [len.pos, j.pos, hlenb, List.length_ofFn, hj]
      exact hv hbad
    refine ⟨?_, ?_⟩
    · simp [ProbOracleComp.runWith_pure, hnotmem]
    · exact OracleComp.IsCostBounded.pure false 1

/-- Single-query word-oracle enumerator `s1EnumProg` computing `E(b, i)` given `(b, i)`
(`thm:main` `(i)`). -/
@[expose] def s1EnumProg (input : List Bool × ℕ) : WordOracleComp Unit (List Bool) :=
  let bBits := input.1
  let i := input.2
  (fun reply => encPointFields (bBits.length, i, reply)) <$>
    (List.take bBits.length <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), encPointFields (bBits.length, i, bBits)))

/-- `s1EnumProg` is uniform oracle polynomial-time (`IsOraclePPTOn`). -/
theorem isOraclePPTOn_s1EnumProg :
    IsOraclePPTOn (encPair encBits encNat) encBits s1EnumProg := by
  have hbBits : ComputableInPolyTime (fun p : List Bool × ℕ => p.1)
      (encPair encBits encNat) encBits := ComputableInPolyTime.fst encBits encNat
  have hi : ComputableInPolyTime (fun p : List Bool × ℕ => p.2)
      (encPair encBits encNat) encNat := ComputableInPolyTime.snd encBits encNat
  have hlenNat := computableInPolyTime_bitsLength.comp hbBits
  have hreq : ComputableInPolyTime
      (fun p : List Bool × ℕ => encPointFields (p.1.length, p.2, p.1))
      (encPair encBits encNat) encBits :=
    computableInPolyTime_encPointFields.comp (hlenNat.prod (hi.prod hbBits))
  have hlim : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.length)
      (encPair encBits encNat) encUnary :=
    (ComputableInPolyTime.encoding_length encBits).comp hbBits
  have hquery := IsOraclePPTOn.query_take () hreq hlim
  have hq1 : ComputableInPolyTime (fun q : (List Bool × ℕ) × List Bool => q.1)
      (encPair (encPair encBits encNat) encBits) (encPair encBits encNat) :=
    ComputableInPolyTime.fst (encPair encBits encNat) encBits
  have hq2 : ComputableInPolyTime (fun q : (List Bool × ℕ) × List Bool => q.2)
      (encPair (encPair encBits encNat) encBits) encBits :=
    ComputableInPolyTime.snd (encPair encBits encNat) encBits
  have hpost : ComputableInPolyTime (fun q : (List Bool × ℕ) × List Bool =>
      encPointFields (q.1.1.length, q.1.2, q.2))
      (encPair (encPair encBits encNat) encBits) encBits :=
    computableInPolyTime_encPointFields.comp ((hlenNat.comp hq1).prod ((hi.comp hq1).prod hq2))
  exact hquery.map_with hpost

/-- Against `taggedBoolOracle H`, `s1EnumProg (List.ofFn b, i.val)` outputs `pointOf H len b i`
using one query (`thm:main` `(i)`). -/
theorem s1EnumProg_spec (H : Oracle) (len : ℕ+) (b : Cslib.BitString len) (i : ℕ+) :
    ProbOracleComp.runWith (fun (p : Unit × List Bool) s => PMF.pure (taggedBoolOracle H p.2, s))
        (s1EnumProg (List.ofFn b, i.val)) () =
      PMF.pure (pointOf H len b i, ()) := by
  unfold s1EnumProg
  have hlenb : (List.ofFn b).length = len.val := List.length_ofFn
  let oq : OracleQuery := ⟨len, b, i⟩
  have htag : taggedBoolOracle H (encPointFields ((List.ofFn b).length, i.val, List.ofFn b)) =
      List.ofFn (H oq) := by
    rw [hlenb]
    change taggedBoolOracle H (encodeOracleQueryBits oq) = _
    exact taggedBoolOracle_encodeOracleQueryBits H oq
  have htake : List.take (List.ofFn b).length (List.ofFn (H oq)) = List.ofFn (H oq) :=
    List.take_of_length_le (by simp [oq, hlenb])
  simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, htag, Prod.map_apply,
    id_eq, htake, PMF.pure_map]
  rw [hlenb]
  rfl

/-! ### `(S2)`: Infinite agreement sets, zero closure dimension, and cold-start agreement -/

/-- Set of positive indices `i ≥ 1` on which `H ⟨len, b, i⟩` takes a common value across all
`b ∈ B₀` (`lem:construction` `(S2)`). -/
@[expose] def agreementIndices (H : Oracle) (len : ℕ+) (B₀ : Finset (Cslib.BitString len)) :
    Set ℕ+ :=
  { i : ℕ+ | ∀ b₁ ∈ B₀, ∀ b₂ ∈ B₀, H ⟨len, b₁, i⟩ = H ⟨len, b₂, i⟩ }

/-- Event that a deterministic seed subset `B₀ ⊆ {0, 1}^len` has infinitely many agreement
indices (`lem:construction` `(S2)`). -/
@[expose] def agreementEventAt (len : ℕ+) (B₀ : Finset (Cslib.BitString len)) : Set Oracle :=
  { H : Oracle | (agreementIndices H len B₀).Infinite }

/-- Full probability-one event covering every nonempty finite seed subset `B₀ ⊆ {0, 1}^len`
simultaneously across all `len : ℕ+` (including both `|B₀| ≥ 2` and `B₀ = Finset.univ`)
(`lem:construction` `(S2)`, `lem:easy`). -/
@[expose] def agreementEvent : Set Oracle :=
  ⋂ len : ℕ+, ⋂ B₀ : Finset (Cslib.BitString len), ⋂ (_ : B₀.Nonempty),
    agreementEventAt len B₀

private def agreeSlice (len : ℕ+) (B₀ : Finset (Cslib.BitString len)) (n : ℕ) : Set Oracle :=
  { H : Oracle | ⟨n + 1, Nat.succ_pos n⟩ ∈ agreementIndices H len B₀ }

private theorem agreeSlice_eq_iUnion (len : ℕ+) (B₀ : Finset (Cslib.BitString len))
    (hB₀ : B₀.Nonempty) (n : ℕ) :
    agreeSlice len B₀ n =
      ⋃ y : Cslib.BitString len,
        { H : Oracle | ∀ b ∈ B₀, H ⟨len, b, ⟨n + 1, Nat.succ_pos n⟩⟩ = y } := by
  ext H
  simp only [agreeSlice, agreementIndices, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro h
    obtain ⟨b₀, hb₀⟩ := hB₀
    exact ⟨H ⟨len, b₀, ⟨n + 1, Nat.succ_pos n⟩⟩, fun b hb => h b hb b₀ hb₀⟩
  · rintro ⟨y, hy⟩ b₁ hb₁ b₂ hb₂
    rw [hy b₁ hb₁, hy b₂ hb₂]

private theorem measurableSet_agreeSlice (len : ℕ+) (B₀ : Finset (Cslib.BitString len))
    (hB₀ : B₀.Nonempty) (n : ℕ) : MeasurableSet (agreeSlice len B₀ n) := by
  rw [agreeSlice_eq_iUnion len B₀ hB₀ n]
  refine MeasurableSet.iUnion fun y => ?_
  have heq : { H : Oracle | ∀ b ∈ B₀, H ⟨len, b, ⟨n + 1, Nat.succ_pos n⟩⟩ = y } =
      ⋂ b ∈ B₀, { H : Oracle | H ⟨len, b, ⟨n + 1, Nat.succ_pos n⟩⟩ = y } := by
    ext
    simp
  rw [heq]
  refine B₀.measurableSet_biInter fun b _ => ?_
  exact (measurableSet_singleton y).preimage (measurable_pi_apply _)

private theorem agreeSlice_limsup_eq (len : ℕ+) (B₀ : Finset (Cslib.BitString len)) :
    Filter.atTop.limsup (agreeSlice len B₀) = agreementEventAt len B₀ := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion]
  ext H
  simp only [Set.mem_iInter, Set.mem_iUnion, agreeSlice, agreementEventAt, Set.mem_ofPred_eq]
  constructor
  · intro hfreq
    have hNat : ((fun j : ℕ+ => j.val) '' agreementIndices H len B₀).Infinite := by
      rw [Set.infinite_iff_exists_gt]
      intro m
      obtain ⟨n, hn, hmem⟩ := hfreq (m + 1)
      exact ⟨n + 1, ⟨⟨n + 1, Nat.succ_pos n⟩, hmem, rfl⟩, by omega⟩
    exact hNat.of_image PNat.val
  · intro hinf N
    have hNat : ((fun j : ℕ+ => j.val) '' agreementIndices H len B₀).Infinite :=
      hinf.image PNat.coe_injective.injOn
    obtain ⟨m, ⟨j, hjmem, rfl⟩, hm⟩ := Set.infinite_iff_exists_gt.mp hNat (N + 1)
    dsimp only at hm
    refine ⟨j.val - 1, by omega, ?_⟩
    have hjEq : (⟨j.val - 1 + 1, Nat.succ_pos (j.val - 1)⟩ : ℕ+) = j := by
      apply PNat.eq
      dsimp
      have := j.pos
      omega
    simpa [hjEq] using hjmem

private theorem oracleMeasure_agreeSlice (len : ℕ+) (B₀ : Finset (Cslib.BitString len))
    (hB₀ : B₀.Nonempty) (n : ℕ) :
    oracleMeasure (agreeSlice len B₀ n) =
      (Fintype.card (Cslib.BitString len) : ENNReal) *
        ((2 : ENNReal)⁻¹ ^ (len : ℕ)) ^ B₀.card := by
  rw [agreeSlice_eq_iUnion len B₀ hB₀ n]
  have hdisj : Pairwise fun y₁ y₂ : Cslib.BitString len => Disjoint
      { H : Oracle | ∀ b ∈ B₀, H ⟨len, b, ⟨n + 1, Nat.succ_pos n⟩⟩ = y₁ }
      { H : Oracle | ∀ b ∈ B₀, H ⟨len, b, ⟨n + 1, Nat.succ_pos n⟩⟩ = y₂ } := by
    intro y₁ y₂ hne
    rw [Set.disjoint_left]
    intro H h1 h2
    obtain ⟨b₀, hb₀⟩ := hB₀
    exact hne ((h1 b₀ hb₀).symm.trans (h2 b₀ hb₀))
  have hm : ∀ y : Cslib.BitString len,
      MeasurableSet { H : Oracle | ∀ b ∈ B₀, H ⟨len, b, ⟨n + 1, Nat.succ_pos n⟩⟩ = y } := by
    intro y
    have heq : { H : Oracle | ∀ b ∈ B₀, H ⟨len, b, ⟨n + 1, Nat.succ_pos n⟩⟩ = y } =
        ⋂ b ∈ B₀, { H : Oracle | H ⟨len, b, ⟨n + 1, Nat.succ_pos n⟩⟩ = y } := by
      ext
      simp
    rw [heq]
    refine B₀.measurableSet_biInter fun b _ => ?_
    exact (measurableSet_singleton y).preimage (measurable_pi_apply _)
  rw [measure_iUnion (ι := Cslib.BitString len) hdisj hm]
  have hterm : ∀ y : Cslib.BitString len,
      oracleMeasure { H : Oracle | ∀ b ∈ B₀, H ⟨len, b, ⟨n + 1, Nat.succ_pos n⟩⟩ = y } =
        ((2 : ENNReal)⁻¹ ^ (len : ℕ)) ^ B₀.card := by
    intro y
    let idx : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
    let Q : Finset OracleQuery := B₀.image (fun b => ⟨len, b, idx⟩)
    have hinj : Function.Injective (fun b : Cslib.BitString len =>
        (⟨len, b, idx⟩ : OracleQuery)) := fun b₁ b₂ h => eq_of_heq (OracleQuery.mk.inj h).2.1
    let yy : (q : OracleQuery) → Cslib.BitString q.len := fun q =>
      if h : q.len = len then
        cast (congrArg (fun l : ℕ+ => Cslib.BitString l.val) h.symm) y
      else fun _ => false
    have hset' : { H : Oracle | ∀ b ∈ B₀, H ⟨len, b, idx⟩ = y } =
        { H : Oracle | ∀ q ∈ Q, H q = yy q } := by
      ext H
      simp only [Set.mem_ofPred_eq, Q, Finset.mem_image]
      constructor
      · rintro h q ⟨b, hb, rfl⟩
        simpa [yy] using h b hb
      · intro h b hb
        simpa [yy] using h ⟨len, b, idx⟩ ⟨b, hb, rfl⟩
    rw [hset', oracleMeasure_eval_finset]
    have hprod : (∏ q ∈ Q, (2 : ENNReal)⁻¹ ^ (q.len : ℕ)) =
        ∏ _b ∈ B₀, (2 : ENNReal)⁻¹ ^ (len : ℕ) := by
      rw [Finset.prod_image (fun b₁ _ b₂ _ h => hinj h)]
    rw [hprod, Finset.prod_const]
  simp_rw [hterm]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem iIndepSet_agreeSlice (len : ℕ+) (B₀ : Finset (Cslib.BitString len))
    (hB₀ : B₀.Nonempty) :
    iIndepSet (agreeSlice len B₀) oracleMeasure := by
  classical
  rw [iIndepSet_iff_meas_biInter (measurableSet_agreeSlice len B₀ hB₀)]
  intro K
  have hEq : (⋂ n ∈ K, agreeSlice len B₀ n) =
      ⋃ (y : K → Cslib.BitString len),
        { H : Oracle | ∀ n : K, ∀ b ∈ B₀, H ⟨len, b, ⟨n.1 + 1, Nat.succ_pos n.1⟩⟩ = y n } := by
    ext H
    simp only [Set.mem_iInter, Set.mem_iUnion, agreeSlice, agreementIndices, Set.mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨b₀, hb₀⟩ := hB₀
      exact ⟨fun n => H ⟨len, b₀, ⟨n.1 + 1, Nat.succ_pos n.1⟩⟩,
        fun n b hb => h n.1 n.2 b hb b₀ hb₀⟩
    · rintro ⟨y, hy⟩ n hn b₁ hb₁ b₂ hb₂
      rw [hy ⟨n, hn⟩ b₁ hb₁, hy ⟨n, hn⟩ b₂ hb₂]
  have hdisj : Pairwise fun y₁ y₂ : K → Cslib.BitString len => Disjoint
      { H : Oracle | ∀ n : K, ∀ b ∈ B₀, H ⟨len, b, ⟨n.1 + 1, Nat.succ_pos n.1⟩⟩ = y₁ n }
      { H : Oracle | ∀ n : K, ∀ b ∈ B₀, H ⟨len, b, ⟨n.1 + 1, Nat.succ_pos n.1⟩⟩ = y₂ n } := by
    intro y₁ y₂ hne
    rw [Set.disjoint_left]
    intro H h1 h2
    obtain ⟨b₀, hb₀⟩ := hB₀
    apply hne
    funext n
    exact (h1 n b₀ hb₀).symm.trans (h2 n b₀ hb₀)
  have hm : ∀ y : K → Cslib.BitString len, MeasurableSet
      { H : Oracle | ∀ n : K, ∀ b ∈ B₀, H ⟨len, b, ⟨n.1 + 1, Nat.succ_pos n.1⟩⟩ = y n } := by
    intro y
    have heq : { H : Oracle | ∀ n : K, ∀ b ∈ B₀,
          H ⟨len, b, ⟨n.1 + 1, Nat.succ_pos n.1⟩⟩ = y n } =
        ⋂ n : K, ⋂ b ∈ B₀, { H : Oracle | H ⟨len, b, ⟨n.1 + 1, Nat.succ_pos n.1⟩⟩ = y n } := by
      ext
      simp
    rw [heq]
    refine MeasurableSet.iInter fun n => B₀.measurableSet_biInter fun b _ => ?_
    exact (measurableSet_singleton (y n)).preimage (measurable_pi_apply _)
  rw [hEq, measure_iUnion (ι := K → Cslib.BitString len) hdisj hm]
  have hterm : ∀ y : K → Cslib.BitString len,
      oracleMeasure { H : Oracle | ∀ n : K, ∀ b ∈ B₀,
          H ⟨len, b, ⟨n.1 + 1, Nat.succ_pos n.1⟩⟩ = y n } =
        ((2 : ENNReal)⁻¹ ^ (len : ℕ)) ^ (K.card * B₀.card) := by
    intro y
    let emb : K × Cslib.BitString len → OracleQuery :=
      fun p => ⟨len, p.2, ⟨p.1.1 + 1, Nat.succ_pos p.1.1⟩⟩
    have hemb : Function.Injective emb := by
      rintro ⟨⟨n₁, hn₁⟩, b₁⟩ ⟨⟨n₂, hn₂⟩, b₂⟩ h
      have h1 : b₁ = b₂ := eq_of_heq (OracleQuery.mk.inj h).2.1
      have h2 := congrArg PNat.val (OracleQuery.mk.inj h).2.2
      simp only [PNat.mk_coe] at h2
      subst h1
      have hn : n₁ = n₂ := by omega
      subst hn
      rfl
    let P : Finset (K × Cslib.BitString len) := Finset.univ ×ˢ B₀
    let Q : Finset OracleQuery := P.image emb
    let yy : (q : OracleQuery) → Cslib.BitString q.len := fun q =>
      if h : q.len = len then
        if hidx : q.idx.val - 1 ∈ K then
          cast (congrArg (fun l : ℕ+ => Cslib.BitString l.val) h.symm) (y ⟨q.idx.val - 1, hidx⟩)
        else fun _ => false
      else fun _ => false
    have hset : { H : Oracle | ∀ n : K, ∀ b ∈ B₀,
          H ⟨len, b, ⟨n.1 + 1, Nat.succ_pos n.1⟩⟩ = y n } =
        { H : Oracle | ∀ q ∈ Q, H q = yy q } := by
      ext H
      simp only [Set.mem_ofPred_eq, Q, P, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
        true_and, emb]
      constructor
      · rintro h q ⟨⟨n, b⟩, hb, rfl⟩
        have hnK : (n.1 + 1) - 1 ∈ K := by simp
        simpa [yy, hnK] using h n b hb
      · intro h n b hb
        have hnK : (n.1 + 1) - 1 ∈ K := by simp
        simpa [yy, hnK] using h ⟨len, b, ⟨n.1 + 1, Nat.succ_pos n.1⟩⟩ ⟨(n, b), hb, rfl⟩
    rw [hset, oracleMeasure_eval_finset]
    have hprod : (∏ q ∈ Q, (2 : ENNReal)⁻¹ ^ (q.len : ℕ)) =
        ∏ _p ∈ P, (2 : ENNReal)⁻¹ ^ (len : ℕ) := by
      rw [Finset.prod_image (fun p₁ _ p₂ _ h => hemb h)]
    rw [hprod, Finset.prod_const, show P.card = K.card * B₀.card by
      simp [P, Finset.card_product]]
  simp_rw [hterm]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
    nsmul_eq_mul]
  have hRHS : (∏ n ∈ K, oracleMeasure (agreeSlice len B₀ n)) =
      ((Fintype.card (Cslib.BitString len) : ENNReal) *
        ((2 : ENNReal)⁻¹ ^ (len : ℕ)) ^ B₀.card) ^ K.card := by
    simp [oracleMeasure_agreeSlice len B₀ hB₀]
  rw [hRHS]
  simp only [mul_pow, ← pow_mul, Nat.cast_pow]
  congr 2
  ring

/-- Measurability of `agreementEventAt len B₀` when `B₀` is nonempty. -/
theorem measurableSet_agreementEventAt (len : ℕ+) (B₀ : Finset (Cslib.BitString len))
    (hB₀ : B₀.Nonempty) : MeasurableSet (agreementEventAt len B₀) := by
  rw [← agreeSlice_limsup_eq len B₀, Filter.limsup_eq_iInf_iSup_of_nat]
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion]
  refine MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n =>
    MeasurableSet.iUnion fun _ => measurableSet_agreeSlice len B₀ hB₀ n

/-- Every fixed nonempty finite seed subset `B₀ ⊆ {0, 1}^len` has infinitely many agreement
indices almost surely (`lem:construction` `(S2)`). -/
theorem oracleMeasure_agreementEventAt_eq_one (len : ℕ+) (B₀ : Finset (Cslib.BitString len))
    (hB₀ : B₀.Nonempty) :
    oracleMeasure (agreementEventAt len B₀) = 1 := by
  rw [← agreeSlice_limsup_eq len B₀]
  refine ProbabilityTheory.measure_limsup_eq_one (measurableSet_agreeSlice len B₀ hB₀)
    (iIndepSet_agreeSlice len B₀ hB₀) ?_
  have hpos : (Fintype.card (Cslib.BitString len) : ENNReal) *
      ((2 : ENNReal)⁻¹ ^ (len : ℕ)) ^ B₀.card ≠ 0 := by
    apply mul_ne_zero
    · exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    · exact pow_ne_zero _ (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by simp)))
  simp_rw [oracleMeasure_agreeSlice len B₀ hB₀]
  exact ENNReal.tsum_const_eq_top_of_ne_zero hpos

/-- Measurability of `agreementEvent`. -/
theorem measurableSet_agreementEvent : MeasurableSet agreementEvent :=
  MeasurableSet.iInter fun len => MeasurableSet.iInter fun B₀ =>
    MeasurableSet.iInter fun hB₀ => measurableSet_agreementEventAt len B₀ hB₀

/-- The simultaneous agreement event `agreementEvent` has `oracleMeasure = 1`
(`lem:construction` `(S2)`, `lem:easy`). -/
theorem oracleMeasure_agreementEvent_eq_one :
    oracleMeasure agreementEvent = 1 := by
  rw [← prob_compl_eq_zero_iff measurableSet_agreementEvent]
  have hcompl : agreementEventᶜ =
      ⋃ len : ℕ+, ⋃ B₀ : Finset (Cslib.BitString len), ⋃ (_ : B₀.Nonempty),
        (agreementEventAt len B₀)ᶜ := by
    ext H
    simp [agreementEvent]
  rw [hcompl]
  refine measure_iUnion_null fun len => measure_iUnion_null fun B₀ =>
    measure_iUnion_null fun hB₀ => ?_
  rw [prob_compl_eq_zero_iff (measurableSet_agreementEventAt len B₀ hB₀)]
  exact oracleMeasure_agreementEventAt_eq_one len B₀ hB₀

/-- On `agreementEvent`, every nonempty finite set `F` either has empty version space
(`closure = none`) or has an infinite closure, so `Cdim(𝒞*) = 0` (`lem:construction` `(S2)`). -/
theorem closureDim_eq_zero_on_agreementEvent {H : Oracle} (hH : H ∈ agreementEvent) :
    closureDim (collection H) = 0 := by
  classical
  refine closureDim_eq_zero_of_forall_not (collection H) fun F hFne C hcl => ?_
  rw [closure_eq_some_iff] at hcl
  rcases hcl with ⟨hvs, rfl⟩
  rcases hvs with ⟨L₀, hL₀mem, hFL₀⟩
  rw [mem_collection_iff] at hL₀mem
  rcases hL₀mem with ⟨len, b₀, rfl⟩
  let B : Finset (Cslib.BitString len) :=
    Finset.univ.filter fun b => (F : Set (List Bool)) ⊆ langOf H len b
  have hb₀ : b₀ ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFL₀⟩
  have hBne : B.Nonempty := ⟨b₀, hb₀⟩
  have hagrInf : (agreementIndices H len B).Infinite :=
    Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hH len) B) hBne
  have hsub : Set.image (pointOf H len b₀) (agreementIndices H len B) ⊆
      ⋂ L ∈ versionSpace (collection H) F, L := by
    rintro _ ⟨i, hi, rfl⟩
    rw [Set.mem_iInter₂]
    intro L hL
    rcases hL with ⟨hLcol, hFL⟩
    rw [mem_collection_iff] at hLcol
    rcases hLcol with ⟨len', b', rfl⟩
    have hlenEq : len' = len := by
      obtain ⟨x, hxF⟩ := hFne
      have h1 : x ∈ universeAt len := langOf_subset_universeAt H len b₀ (hFL₀ hxF)
      have h2 : x ∈ universeAt len' := langOf_subset_universeAt H len' b' (hFL hxF)
      by_contra hne
      exact (universeAt_disjoint hne).notMem_of_mem_left h2 h1
    subst hlenEq
    have hb' : b' ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFL⟩
    have hval : H ⟨len', b₀, i⟩ = H ⟨len', b', i⟩ := hi b₀ hb₀ b' hb'
    exact ⟨i, by rw [pointOf_eq_encodeTaggedPoint, pointOf_eq_encodeTaggedPoint, hval]⟩
  exact (hagrInf.image (pointOf_injective H len b₀).injOn).mono hsub

/-- `Cdim(C*) = 0` almost surely under `oracleMeasure` (`lem:construction` `(S2)`). -/
theorem oracleMeasure_closureDim_eq_zero :
    oracleMeasure { H : Oracle | closureDim (collection H) = 0 } = 1 := by
  have hsub : agreementEvent ⊆ { H : Oracle | closureDim (collection H) = 0 } :=
    fun _ hH => closureDim_eq_zero_on_agreementEvent hH
  exact le_antisymm prob_le_one (oracleMeasure_agreementEvent_eq_one ▸ measure_mono hsub)

end Papers.arxiv_2608_05029
