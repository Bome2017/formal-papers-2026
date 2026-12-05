module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ouns El Harzli, Yudong Cao, "Autoregressive
   Differentiable Method for Integer Programming", arXiv:2610.02528 (v1),
   https://arxiv.org/abs/2610.02528. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02528.ComplexityHelpers

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Reductions and Unconditional NP-Hardness

This module completes the multi-stack Turing-machine polynomial-time reductions for Theorem 1
and Corollary 1 of Ouns El Harzli
and Yudong Cao, *Autoregressive Differentiable Method for Integer Programming*
(`arXiv:2610.02528v1`), under standard Lean axioms:

1. **Polynomial-time reduction for Theorem 1**:
   - `computableInPolyTime_posPartitionToQKPImprovement`: explicit multi-stack Turing-machine
     compilation of `posPartitionToQKPImprovement` in polynomial time.
   - `polyTimeManyOneReducible_posPartition_qkpImprovement`: Karp reduction from
     `Computability.posPartitionLanguage` to `qkpImprovementRawLanguage`.
   - `qkpImprovementRawLanguage_isNPHard`: unconditional $\mathrm{NP}$-hardness of QKP incumbent
     improvement.
2. **Unconditional NP-hardness for Corollary 1**:
   - `transformerBQIPRawLanguageWith`, `transformerBQIPRawLanguage`: decision languages asking
     whether there exists a causal `SequenceTransformer 1 1 1 1 1 1 1 n n` whose hard-decoded
     autoregressive rollout satisfies linear constraints $A\hat{x}_T \le b$ and achieves
     $\hat{x}_T^\top Q \hat{x}_T > M$.
   - `encodeTransformerBQIPRaw`: prefix-free finite-alphabet encoding of BQIP instances.
   - `transformerBQIPRawLanguageWith_isNPHard`, `transformerBQIPRawLanguage_isNPHard`:
     unconditional $\mathrm{NP}$-hardness of globally optimizing the BQIP objective over
     hard-decoded transformer parameters.

## Main declarations

- `computableInPolyTime_posPartitionToQKPImprovement`: polynomial-time computability of the
  reduction `posPartitionToQKPImprovement`.
- `polyTimeManyOneReducible_posPartition_qkpImprovement`: polynomial-time many-one reduction
  from positive `Partition` to `qkpImprovementRawLanguage`.
- `qkpImprovementRawLanguage_isNPHard`: unconditional $\mathrm{NP}$-hardness of
  `qkpImprovementRawLanguage`.
- `encodeTransformerBQIPRaw`, `transformerBQIPRawLanguageWith`, `transformerBQIPRawLanguage`,
  `transformerBQIPRawLanguageWith_isNPHard`, `transformerBQIPRawLanguage_isNPHard`:
  unconditional $\mathrm{NP}$-hardness of `transformerBQIPRawLanguage`.

## Source correspondence

- `iclr2027_conference.tex`:
  `computableInPolyTime_posPartitionToQKPImprovement`,
  `polyTimeManyOneReducible_posPartition_qkpImprovement`, `qkpImprovementRawLanguage_isNPHard`.
- `iclr2027_conference.tex`:
  `transformerBQIPRawLanguageWith`, `transformerBQIPRawLanguage`,
  `transformerBQIPRawLanguageWith_isNPHard`, `transformerBQIPRawLanguage_isNPHard`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_02528

open Matrix Optimization PaperLib.Optimization Real Set Computability NeuralNetwork
open scoped BigOperators

section BitListArith

private def predRaw (bs : List Bool) : List Bool :=
  (List.range bs.length).map fun k ↦
    bs.getD k false ^^ decide (((List.range k).filter fun j ↦ bs.getD j false).length = 0)

private lemma predRaw_true_cons (rest : List Bool) :
    predRaw (true :: rest) = false :: rest := by
  rw [predRaw, List.length_cons, list_range_succ_eq, List.map_cons, List.map_map]
  simp only [List.range_zero, List.filter_nil, List.length_nil, decide_true, List.getD_cons_zero,
    Bool.xor_true, Bool.not_true]
  congr 1
  have hrb : rest = (List.range rest.length).map fun j ↦ rest.getD j false :=
    List.ext_getElem (by simp) fun j hj _ ↦ by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj)]
  conv_rhs => rw [hrb]
  refine List.map_congr_left fun j _ ↦ ?_
  dsimp only [Function.comp_def]
  rw [List.getD_cons_succ, list_range_succ_eq j, List.filter_cons]
  simp

private lemma predRaw_false_cons (rest : List Bool) :
    predRaw (false :: rest) = true :: predRaw rest := by
  rw [predRaw, List.length_cons, list_range_succ_eq, List.map_cons, List.map_map]
  simp only [List.range_zero, List.filter_nil, List.length_nil, decide_true, List.getD_cons_zero,
    Bool.xor_true, Bool.not_false]
  congr 1
  rw [predRaw]
  refine List.map_congr_left fun j _ ↦ ?_
  dsimp only [Function.comp_def]
  rw [List.getD_cons_succ, list_range_succ_eq j, List.filter_cons]
  simp only [List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte, List.filter_map,
    List.length_map]
  congr 2

private lemma natOfBits_predRaw : ∀ (bs : List Bool),
    1 ≤ natOfBits bs → natOfBits (predRaw bs) = natOfBits bs - 1
  | [], h => by simp [natOfBits_zero] at h
  | true :: rest, _ => by
    rw [predRaw_true_cons, natOfBits_cons, natOfBits_cons]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    omega
  | false :: rest, h => by
    simp only [natOfBits_cons, Bool.false_eq_true, ↓reduceIte, zero_add] at h
    have ih := natOfBits_predRaw rest (by omega)
    rw [predRaw_false_cons, natOfBits_cons, natOfBits_cons, ih]
    simp only [↓reduceIte, Bool.false_eq_true, zero_add]
    omega

private lemma computableInPolyTime_predBits :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun bs ↦ stripTrailingFalse (predRaw bs)) := by
  let eid := (id : List Bool → List Bool)
  let encQ := encodeProdList eid unaryUnit
  let hcnt : ComputableInPolyTime encQ unaryUnit (fun q : List Bool × ℕ ↦
      ((List.range q.2).filter fun j ↦ q.1.getD j false).length) :=
    (psnd (ea := eid) (eb := unaryUnit)).count_lt
      (pgetD (pfst.comp (pfst (ea := eid) (eb := unaryUnit))) psnd)
  have hbit : ComputableInPolyTime encQ encodeBool (fun q : List Bool × ℕ ↦
      q.1.getD q.2 false ^^
        decide (((List.range q.2).filter fun j ↦ q.1.getD j false).length = 0)) :=
    pxor (pgetD pfst psnd) (peq hcnt (pconst 0))
  exact (((computableInPolyTime_length eid).build_bool_list hbit).comp
    computableInPolyTime_stripTrailingFalse).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_doubleBits :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun bs ↦ encodeBinaryNat (2 * natOfBits bs)) :=
  ((pcons (pconst false) (computableInPolyTime_id (id : List Bool → List Bool))).comp
    computableInPolyTime_stripTrailingFalse).of_eq fun bs ↦ by
    dsimp only [Function.comp_apply]
    rw [stripTrailingFalse_eq_encodeBinaryNat, natOfBits_cons]
    simp

private lemma computableInPolyTime_wrapToken :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun bs : List Bool ↦ bs.flatMap (fun b ↦ [true, b]) ++ [false, false]) := by
  let eid := (id : List Bool → List Bool)
  let encQ := encodeProdList eid unaryUnit
  have hpair : ComputableInPolyTime encQ eid (fun q : List Bool × ℕ ↦ [true, q.1.getD q.2 false]) :=
    pcons (pconst true) (pcons (pgetD pfst psnd) (pconst []))
  have hbody := papp ((computableInPolyTime_length eid).build_flatMap_bool hpair)
    (pconst [false, false])
  refine hbody.of_eq fun bs ↦ ?_
  dsimp only [eid, id_eq]
  congr 1
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, list_range_succ_eq, List.flatMap_cons, List.flatMap_map,
      List.flatMap_cons]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [ih]

private lemma computableInPolyTime_sumBits :
    ComputableInPolyTime encodeBinaryNatList (id : List Bool → List Bool)
      (fun ds ↦ encodeBinaryNat ds.sum) := by
  let eid := (id : List Bool → List Bool)
  let encQ := encodeProdList encodeBinaryNatList unaryUnit
  let encS := encodeProdList encQ eid
  have hds : ComputableInPolyTime encS encodeBinaryNatList (fun r ↦ r.1.1) :=
    (pfst (ea := encQ) (eb := eid)).comp pfst
  have hi : ComputableInPolyTime encS unaryUnit (fun r ↦ r.1.2) :=
    (pfst (ea := encQ) (eb := eid)).comp psnd
  have hacc : ComputableInPolyTime encS eid (fun r ↦ r.2) := psnd
  let step : (List ℕ × ℕ) × List Bool → List Bool := fun r ↦
    encodeBinaryNat (natOfBits r.2 + natOfBits (extractBitsAt (encodeBinaryNatList r.1.1) r.1.2))
  have hstep : ComputableInPolyTime encS eid step :=
    (hacc.prodMk ((hds.prodMk hi).comp computableInPolyTime_extractBitsAt)).comp
      computableInPolyTime_addBits
  have hinv : ∀ (ds : List ℕ) (k : ℕ),
      iterUnary step (fun _ ↦ []) ds k =
        encodeBinaryNat ((List.range k).map (fun j ↦ ds.getD j 0)).sum := by
    intro ds k
    induction k with
    | zero => rw [iterUnary_zero, List.range_zero, List.map_nil, List.sum_nil, encodeBinaryNat_zero]
    | succ k ih =>
      rw [iterUnary_succ]
      dsimp only [step]
      rw [ih, extractBitsAt_encodeBinaryNatList, natOfBits_encodeBinaryNat,
        natOfBits_encodeBinaryNat, List.range_succ, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton]
  refine (computableInPolyTime_length_bin.iterate_unary (pconst []) hstep Polynomial.X
    fun ds j hj ↦ ?_).of_eq fun ds ↦ ?_
  · rw [hinv, Polynomial.eval_X]
    have hle1 : ((List.range j).map (fun r ↦ ds.getD r 0)).sum ≤ ds.sum := by
      have hsub : ∀ (l : List ℕ) (m : ℕ), m ≤ l.length →
          ((List.range m).map (fun r ↦ l.getD r 0)).sum ≤ l.sum := by
        intro l
        induction l with
        | nil =>
          intro m hm
          obtain rfl : m = 0 := by simp only [List.length_nil] at hm; omega
          simp
        | cons x xs ihl =>
          intro m hm
          cases m with
          | zero => simp
          | succ m' =>
            rw [list_range_succ_eq, List.map_cons, List.map_map, List.sum_cons, List.sum_cons]
            have := ihl m' (by simpa using hm)
            simp only [Function.comp_def, List.getD_cons_zero, List.getD_cons_succ]
            omega
      exact hsub ds j hj
    have hlt := hle1.trans_lt (sum_lt_two_pow_half_length ds)
    exact (encodeBinaryNat_length_le_of_lt hlt).trans (Nat.div_le_self _ 2)
  · rw [hinv]
    have hmap : (List.range ds.length).map (fun j ↦ ds.getD j 0) = ds :=
      List.ext_getElem (by simp) fun j hj _ ↦ by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj)]
    rw [hmap]

private lemma computableInPolyTime_sumPredBits :
    ComputableInPolyTime encodeBinaryNatList (id : List Bool → List Bool)
      (fun ds ↦ encodeBinaryNat (encodeZigZagInt ((ds.sum : ℤ) - 1))) := by
  let eid := (id : List Bool → List Bool)
  have hzero := peq (computableInPolyTime_sumBits.comp (computableInPolyTime_length eid)) (pconst 0)
  have hnonzero := ((computableInPolyTime_sumBits.comp computableInPolyTime_predBits).comp
    computableInPolyTime_doubleBits)
  refine (ComputableInPolyTime.ite hzero (pconst [true]) hnonzero).of_eq fun ds ↦ ?_
  rcases eq_or_ne ds.sum 0 with hs0 | hspos
  · have hzz : encodeZigZagInt (-1) = 1 := by
      rw [encodeZigZagInt_def]
      simp only [show ¬((0 : ℤ) ≤ -1) by omega, ↓reduceIte]
      decide
    dsimp only [eid, id_eq, Function.comp_apply]
    simp only [hs0, CharP.cast_eq_zero, zero_sub, hzz, encodeBinaryNat_zero, List.length_nil,
      decide_true, ↓reduceIte]
    rw [encodeBinaryNat_def, Nat.one_bits]
  · have hne : encodeBinaryNat ds.sum ≠ [] := encodeBinaryNat_ne_nil ds.sum hspos
    have hlen0 : (encodeBinaryNat ds.sum).length ≠ 0 := List.length_pos_iff.mpr hne |>.ne'
    dsimp only [eid, id_eq, Function.comp_apply]
    simp only [decide_eq_false hlen0, Bool.false_eq_true, ↓reduceIte]
    rw [stripTrailingFalse_eq_encodeBinaryNat,
      natOfBits_predRaw _ (by rw [natOfBits_encodeBinaryNat]; exact Nat.pos_of_ne_zero hspos),
      natOfBits_encodeBinaryNat, natOfBits_encodeBinaryNat,
      show (ds.sum : ℤ) - 1 = ((ds.sum - 1 : ℕ) : ℤ) by omega, encodeZigZagInt_natCast]

private lemma computableInPolyTime_unaryToBinary :
    ComputableInPolyTime unaryUnit encodeBinaryNat (id : ℕ → ℕ) := by
  let eid := (id : List Bool → List Bool)
  let encQ := encodeProdList unaryUnit unaryUnit
  let encS := encodeProdList encQ eid
  let step : (ℕ × ℕ) × List Bool → List Bool := fun q ↦
    encodeBinaryNat (natOfBits q.2 + natOfBits [true])
  have hstep : ComputableInPolyTime encS eid step :=
    ((psnd (ea := encQ) (eb := eid)).prodMk (pconst [true])).comp computableInPolyTime_addBits
  have hinv : ∀ n k, iterUnary step (fun _ ↦ []) n k = encodeBinaryNat k := fun n k ↦ by
    induction k with
    | zero => rw [iterUnary_zero, encodeBinaryNat_zero]
    | succ k ih =>
      rw [iterUnary_succ]; dsimp only [step]
      rw [ih, natOfBits_encodeBinaryNat, show natOfBits [true] = 1 by simp]
  have hpow : ∀ k : ℕ, k < 2 ^ k := fun k ↦ by
    induction k with | zero => decide | succ k ih => rw [pow_succ']; omega
  have hiter := (computableInPolyTime_id unaryUnit).iterate_unary (pconst []) hstep
    Polynomial.X fun n j hj ↦ by
      rw [hinv n j, Polynomial.eval_X, length_unaryUnit]
      exact (encodeBinaryNat_length_le_of_lt (hpow j)).trans hj
  exact reencode_target hiter fun n ↦ (hinv n n).symm

end BitListArith

private lemma computableInPolyTime_mapDouble_bin :
    ComputableInPolyTime encodeBinaryNatList (id : List Bool → List Bool)
      (fun ws : List ℕ ↦ encodeBinaryNatList (ws.map (2 * ·))) := by
  let eid := (id : List Bool → List Bool)
  let encQ := encodeProdList encodeBinaryNatList unaryUnit
  have hitem : ComputableInPolyTime encQ eid
      (fun q : List ℕ × ℕ ↦
        (encodeBinaryNat (2 * natOfBits (extractBitsAt (encodeBinaryNatList q.1) q.2))).flatMap
          (fun b ↦ [true, b]) ++ [false, false]) :=
    (computableInPolyTime_extractBitsAt.comp computableInPolyTime_doubleBits).comp
      computableInPolyTime_wrapToken
  refine (computableInPolyTime_length_bin.build_flatMap_bool hitem).of_eq fun ws ↦ ?_
  dsimp only [eid, id_eq]
  conv_rhs => rw [encodeBinaryNatList_def, List.flatMap_map]
  have hrb : ws = (List.range ws.length).map fun i ↦ ws.getD i 0 :=
    List.ext_getElem (by simp) fun i hi _ ↦ by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)]
  conv_rhs => rw [hrb, List.flatMap_map]
  refine List.flatMap_congr fun i _ ↦ ?_
  rw [extractBitsAt_encodeBinaryNatList, natOfBits_encodeBinaryNat]

/-- **Theorem 1 polynomial-time compilation**:
`posPartitionToQKPImprovement` is computable in polynomial time on a multi-stack Turing machine. -/
theorem computableInPolyTime_posPartitionToQKPImprovement :
    ComputableInPolyTime encodeBinaryNatList encodeQKPImprovementRaw
      posPartitionToQKPImprovement := by
  let eid := (id : List Bool → List Bool)
  let encQ := encodeProdList encodeBinaryNatList unaryUnit
  have hw2Tok := computableInPolyTime_mapDouble_bin
  have hcapTok : ComputableInPolyTime encodeBinaryNatList eid
      (fun ds ↦ encodeBinaryNatList [ds.sum]) :=
    (computableInPolyTime_sumBits.comp computableInPolyTime_wrapToken).of_eq fun ds ↦ by
      simp [encodeBinaryNatList_cons, encodeBinaryNatList_nil]
  have hw' : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList
      (fun ds ↦ (posPartitionToQKPImprovement ds).1.1) :=
    reencode_target (papp hw2Tok hcapTok) fun ds ↦ by
      rw [posPartitionToQKPImprovement_def]; dsimp only
      rw [encodeBinaryNatList_def, encodeBinaryNatList_def, encodeBinaryNatList_def,
        List.flatMap_append]
  have hcap : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat
      (fun ds ↦ (posPartitionToQKPImprovement ds).1.2) :=
    reencode_target computableInPolyTime_sumBits fun ds ↦ by rw [posPartitionToQKPImprovement_def]
  have hqFlat : ComputableInPolyTime encodeBinaryNatList encodeIntList
      (fun ds ↦ (posPartitionToQKPImprovement ds).2.1) := by
    let hn' := computableInPolyTime_length_bin.comp computableInPolyTime_succ_unary
    let hn'2 := pmul hn' hn'
    let hr : ComputableInPolyTime encQ unaryUnit (fun q : List ℕ × ℕ ↦ q.2 / (q.1.length + 1)) :=
      pdiv psnd (pfst.comp hn')
    let hc : ComputableInPolyTime encQ unaryUnit (fun q : List ℕ × ℕ ↦ q.2 % (q.1.length + 1)) :=
      pmod psnd (pfst.comp hn')
    let hdiagVal := ComputableInPolyTime.ite
      (plt hr (pfst.comp computableInPolyTime_length_bin))
      (((pfst.prodMk hr).comp computableInPolyTime_extractBitsAt).comp
        (computableInPolyTime_doubleBits.comp computableInPolyTime_doubleBits))
      (pfst.comp computableInPolyTime_sumPredBits)
    let hcellBits := ComputableInPolyTime.ite (peq hr hc) hdiagVal (pconst [])
    refine reencode_target (hn'2.build_flatMap_bool (hcellBits.comp computableInPolyTime_wrapToken))
      fun ds ↦ ?_
    dsimp only [eid, id_eq, Function.comp_apply]
    conv_lhs =>
      rw [encodeIntList_def, posPartitionToQKPImprovement_def]
      dsimp only
      rw [encodeBinaryNatList_def, List.flatMap_map, List.flatMap_map]
    simp only [Nat.succ_eq_add_one]
    refine List.flatMap_congr fun idx _ ↦ ?_
    simp only [decide_eq_true_eq]
    congr 2
    by_cases hrc : idx / (ds.length + 1) = idx % (ds.length + 1)
    · simp only [hrc, ↓reduceIte]
      by_cases hlt : idx % (ds.length + 1) < ds.length
      · simp only [hlt, ↓reduceIte]
        rw [extractBitsAt_encodeBinaryNatList, natOfBits_encodeBinaryNat,
          natOfBits_encodeBinaryNat, show 2 * (ds.getD (idx % (ds.length + 1)) 0 : ℤ) =
            ((2 * ds.getD (idx % (ds.length + 1)) 0 : ℕ) : ℤ) by push_cast; rfl,
          encodeZigZagInt_natCast]
      · simp only [hlt, ↓reduceIte]
    · simp only [hrc, ↓reduceIte]
      rw [← Int.ofNat_zero, encodeZigZagInt_natCast, mul_zero, encodeBinaryNat_zero]
  have hxInc : ComputableInPolyTime encodeBinaryNatList eid
      (fun ds ↦ (posPartitionToQKPImprovement ds).2.2) :=
    (papp ((computableInPolyTime_length_bin.prodMk (pconst false)).comp
      computableInPolyTime_list_replicate) (pconst [true])).of_eq fun ds ↦ by
      dsimp only [Function.comp_apply]; rw [posPartitionToQKPImprovement_def]
  have hcomb := (hw'.prodMk hcap).prodMk (hqFlat.prodMk hxInc)
  rcases computableInPolyTime_iff.mp hcomb with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with
    outputsFun := fun ds ↦ by rw [encodeQKPImprovementRaw_def]; exact M.outputsFun ds }⟩

/-- **Theorem 1 Karp reduction**:
polynomial-time many-one reduction from `Computability.posPartitionLanguage` to
`qkpImprovementRawLanguage`. -/
theorem polyTimeManyOneReducible_posPartition_qkpImprovement :
    PolyTimeManyOneReducible encodeBinaryNatList encodeQKPImprovementRaw
      posPartitionLanguage qkpImprovementRawLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨posPartitionToQKPImprovement, computableInPolyTime_posPartitionToQKPImprovement,
      fun ds ↦ (posPartitionToQKPImprovement_mem_iff ds).symm⟩

/-- **Theorem 1**:
QKP incumbent improvement with integer objective coefficients and strictly positive integer weights
is unconditionally $\mathrm{NP}$-hard. -/
theorem qkpImprovementRawLanguage_isNPHard :
    IsNPHard encodeQKPImprovementRaw qkpImprovementRawLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_posPartition.trans
      polyTimeManyOneReducible_posPartition_qkpImprovement)

/-- Prefix-free encoding of raw BQIP/transformer decision instances
`(((n, m), (Q_flat, A_flat)), (b_vec, M))` into a finite product alphabet. -/
def encodeTransformerBQIPRaw :
    ((ℕ × ℕ) × (List ℤ × List ℤ)) × (List ℤ × ℤ) →
      List (((Bool ⊕ Bool) ⊕ (Bool ⊕ Bool)) ⊕ (Bool ⊕ Bool)) :=
  encodeProdList
    (encodeProdList
      (encodeProdList encodeBinaryNat encodeBinaryNat)
      (encodeProdList encodeIntList encodeIntList))
    (encodeProdList encodeIntList (encodeBinaryNat ∘ encodeZigZagInt))

/-- Definitional unfolding of `encodeTransformerBQIPRaw`. -/
lemma encodeTransformerBQIPRaw_def :
    encodeTransformerBQIPRaw =
      encodeProdList
        (encodeProdList
          (encodeProdList encodeBinaryNat encodeBinaryNat)
          (encodeProdList encodeIntList encodeIntList))
        (encodeProdList encodeIntList (encodeBinaryNat ∘ encodeZigZagInt)) := by
  rfl

/-- Parameterized decision language for Corollary 1:
given `(((n, m), (Q_flat, A_flat)), (b_vec, M))`, asks whether there exists a causal
`SequenceTransformer 1 1 1 1 1 1 1 n n` whose hard-decoded rollout satisfies $A \hat{x}_T \le b$
and $\hat{x}_T^\top Q \hat{x}_T > M$. -/
def transformerBQIPRawLanguageWith (act : ℝ → ℝ) (eps : ℝ) :
    Set (((ℕ × ℕ) × (List ℤ × List ℤ)) × (List ℤ × ℤ)) :=
  {p | p.1.2.1.length = p.1.1.1 * p.1.1.1 ∧
    p.1.2.2.length = p.1.1.2 * p.1.1.1 ∧
    p.2.1.length = p.1.1.2 ∧
    let Q : Matrix (Fin p.1.1.1) (Fin p.1.1.1) ℝ :=
      Matrix.of fun i j ↦ (p.1.2.1.getD (i.1 * p.1.1.1 + j.1) 0 : ℝ)
    let A : Matrix (Fin p.1.1.2) (Fin p.1.1.1) ℝ :=
      Matrix.of fun j i ↦ (p.1.2.2.getD (j.1 * p.1.1.1 + i.1) 0 : ℝ)
    let b : Fin p.1.1.2 → ℝ := fun j ↦ (p.2.1.getD j.1 0 : ℝ)
    ∃ T : SequenceTransformer 1 1 1 1 1 1 1 p.1.1.1 p.1.1.1,
      IsBQIPFeasible A b (hardDecodeVec (sequenceTransformerRollout act eps T 0)) ∧
        (p.2.2 : ℝ) < bqipObj Q (hardDecodeVec (sequenceTransformerRollout act eps T 0))}

/-- Definitional unfolding of `transformerBQIPRawLanguageWith`. -/
lemma transformerBQIPRawLanguageWith_def (act : ℝ → ℝ) (eps : ℝ) :
    transformerBQIPRawLanguageWith act eps =
      {p : ((ℕ × ℕ) × (List ℤ × List ℤ)) × (List ℤ × ℤ) |
        p.1.2.1.length = p.1.1.1 * p.1.1.1 ∧
        p.1.2.2.length = p.1.1.2 * p.1.1.1 ∧
        p.2.1.length = p.1.1.2 ∧
        let Q : Matrix (Fin p.1.1.1) (Fin p.1.1.1) ℝ :=
          Matrix.of fun i j ↦ (p.1.2.1.getD (i.1 * p.1.1.1 + j.1) 0 : ℝ)
        let A : Matrix (Fin p.1.1.2) (Fin p.1.1.1) ℝ :=
          Matrix.of fun j i ↦ (p.1.2.2.getD (j.1 * p.1.1.1 + i.1) 0 : ℝ)
        let b : Fin p.1.1.2 → ℝ := fun j ↦ (p.2.1.getD j.1 0 : ℝ)
        ∃ T : SequenceTransformer 1 1 1 1 1 1 1 p.1.1.1 p.1.1.1,
          IsBQIPFeasible A b (hardDecodeVec (sequenceTransformerRollout act eps T 0)) ∧
            (p.2.2 : ℝ) < bqipObj Q (hardDecodeVec (sequenceTransformerRollout act eps T 0))} := by
  rfl

/-- Canonical decision language for Corollary 1 with sigmoid
nonlinearity and temperature `eps = 1`. -/
noncomputable def transformerBQIPRawLanguage :
    Set (((ℕ × ℕ) × (List ℤ × List ℤ)) × (List ℤ × ℤ)) :=
  transformerBQIPRawLanguageWith Real.sigmoid 1

/-- Definitional unfolding of `transformerBQIPRawLanguage`. -/
lemma transformerBQIPRawLanguage_def :
    transformerBQIPRawLanguage = transformerBQIPRawLanguageWith Real.sigmoid 1 := by
  rfl

private def posPartitionToTransformerBQIP (ds : List ℕ) :
    ((ℕ × ℕ) × (List ℤ × List ℤ)) × (List ℤ × ℤ) :=
  if decide (2 ≤ ds.length) && decide (∀ d ∈ ds, 1 ≤ d) then
    let qkp := posPartitionToQKPImprovement ds
    (((ds.length + 1, 1), (qkp.2.1, qkp.1.1.map Int.ofNat)),
      ([(ds.sum : ℤ)], (ds.sum : ℤ) - 1))
  else
    (((1, 1), ([0], [1])), ([0], 0))

private lemma computableInPolyTime_posPartitionToTransformerBQIP :
    ComputableInPolyTime encodeBinaryNatList encodeTransformerBQIPRaw
      posPartitionToTransformerBQIP := by
  let eid := (id : List Bool → List Bool)
  have hvalid : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun ds : List ℕ ↦ decide (2 ≤ ds.length) && decide (∀ d ∈ ds, 1 ≤ d)) :=
    (ple (pconst 2) computableInPolyTime_length_bin).and computableInPolyTime_allPos
  have hQKP_raw : ComputableInPolyTime encodeBinaryNatList
      (encodeProdList (encodeProdList encodeBinaryNatList encodeBinaryNat)
        (encodeProdList encodeIntList eid)) posPartitionToQKPImprovement := by
    rcases computableInPolyTime_iff.mp computableInPolyTime_posPartitionToQKPImprovement with ⟨M⟩
    exact computableInPolyTime_iff.mpr ⟨{ M with
      outputsFun := fun ds ↦ by rw [← encodeQKPImprovementRaw_def]; exact M.outputsFun ds }⟩
  have hw'_bin : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList
      (fun ds ↦ (posPartitionToQKPImprovement ds).1.1) :=
    hQKP_raw.comp (pfst.comp pfst)
  have hqFlat_int : ComputableInPolyTime encodeBinaryNatList encodeIntList
      (fun ds ↦ (posPartitionToQKPImprovement ds).2.1) :=
    hQKP_raw.comp (psnd.comp pfst)
  have haFlat_int : ComputableInPolyTime encodeBinaryNatList encodeIntList
      (fun ds ↦ (posPartitionToQKPImprovement ds).1.1.map Int.ofNat) :=
    reencode_target (hw'_bin.comp computableInPolyTime_mapDouble_bin) fun ds ↦ by
      rw [encodeIntList_def, List.map_map]
      congr 1
      refine List.map_congr_left fun w _ ↦ ?_
      simp [Int.ofNat_eq_natCast]
  have hbVec_int : ComputableInPolyTime encodeBinaryNatList encodeIntList
      (fun ds : List ℕ ↦ [(ds.sum : ℤ)]) := by
    refine reencode_target ((computableInPolyTime_sumBits.comp computableInPolyTime_doubleBits).comp
      computableInPolyTime_wrapToken) fun ds ↦ ?_
    rw [encodeIntList_def, List.map_singleton, encodeZigZagInt_natCast, encodeBinaryNatList_cons,
      encodeBinaryNatList_nil, List.append_nil, Function.comp_apply, Function.comp_apply,
      natOfBits_encodeBinaryNat]
  have hM_enc : ComputableInPolyTime encodeBinaryNatList (encodeBinaryNat ∘ encodeZigZagInt)
      (fun ds : List ℕ ↦ (ds.sum : ℤ) - 1) :=
    reencode_target computableInPolyTime_sumPredBits fun _ ↦ rfl
  have hn' : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat
      (fun ds : List ℕ ↦ ds.length + 1) :=
    (computableInPolyTime_length_bin.comp computableInPolyTime_succ_unary).comp
      computableInPolyTime_unaryToBinary
  have hgood : ComputableInPolyTime encodeBinaryNatList
      (encodeProdList
        (encodeProdList
          (encodeProdList encodeBinaryNat encodeBinaryNat)
          (encodeProdList encodeIntList encodeIntList))
        (encodeProdList encodeIntList (encodeBinaryNat ∘ encodeZigZagInt)))
      (fun ds ↦
        (((ds.length + 1, 1),
          ((posPartitionToQKPImprovement ds).2.1,
            (posPartitionToQKPImprovement ds).1.1.map Int.ofNat)),
          ([(ds.sum : ℤ)], (ds.sum : ℤ) - 1))) :=
    ((hn'.prodMk (pconst 1)).prodMk (hqFlat_int.prodMk haFlat_int)).prodMk (hbVec_int.prodMk hM_enc)
  have hite := ComputableInPolyTime.ite hvalid hgood
    (pconst (((1, 1), ([0], [1])), ([0], 0)))
  rcases computableInPolyTime_iff.mp hite with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with
    outputsFun := fun ds ↦ by
      rw [encodeTransformerBQIPRaw_def]
      exact M.outputsFun ds }⟩

private lemma mem_transformerBQIPRawLanguageWith_mk (act : ℝ → ℝ) (eps : ℝ)
    (n m : ℕ) (qFlat aFlat bVec : List ℤ) (M : ℤ) :
    (((n, m), (qFlat, aFlat)), (bVec, M)) ∈ transformerBQIPRawLanguageWith act eps ↔
      qFlat.length = n * n ∧ aFlat.length = m * n ∧ bVec.length = m ∧
        ∃ x : Fin n → ℝ,
          IsBQIPFeasible
            (Matrix.of fun (j : Fin m) (i : Fin n) ↦ (aFlat.getD (j.1 * n + i.1) 0 : ℝ))
            (fun j : Fin m ↦ (bVec.getD j.1 0 : ℝ)) x ∧
          (M : ℝ) <
            bqipObj (Matrix.of fun (i j : Fin n) ↦ (qFlat.getD (i.1 * n + j.1) 0 : ℝ)) x := by
  rw [transformerBQIPRawLanguageWith_def, Set.mem_ofPred_eq]
  dsimp only
  rw [exists_sequenceTransformer_bqip_gt_iff]

private lemma posPartitionToTransformerBQIP_mem_iff (act : ℝ → ℝ) (eps : ℝ) (ds : List ℕ) :
    posPartitionToTransformerBQIP ds ∈ transformerBQIPRawLanguageWith act eps ↔
      ds ∈ posPartitionLanguage := by
  by_cases hv : 2 ≤ ds.length ∧ ∀ d ∈ ds, 1 ≤ d
  · have hcond : (decide (2 ≤ ds.length) && decide (∀ d ∈ ds, 1 ≤ d)) = true :=
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true hv.1, decide_eq_true hv.2⟩
    set n := ds.length; set cap := ds.sum; set qkp := posPartitionToQKPImprovement ds
    have hp : posPartitionToTransformerBQIP ds =
        (((n + 1, 1), (qkp.2.1, qkp.1.1.map Int.ofNat)), ([(cap : ℤ)], (cap : ℤ) - 1)) := by
      dsimp only [n] at hcond; simp only [posPartitionToTransformerBQIP, hcond, ↓reduceIte]; rfl
    rw [hp, mem_transformerBQIPRawLanguageWith_mk]
    have hw'len : qkp.1.1.length = n + 1 := by simp [qkp, posPartitionToQKPImprovement_def, n]
    have hqlen : qkp.2.1.length = (n + 1) * (n + 1) := by
      simp [qkp, posPartitionToQKPImprovement_def, n]
    have halib : (qkp.1.1.map Int.ofNat).length = 1 * (n + 1) := by
      rw [List.length_map, hw'len, one_mul]
    have hblen : ([(cap : ℤ)]).length = 1 := rfl
    have hcap_eq : qkp.1.2 = cap := by simp [qkp, posPartitionToQKPImprovement_def, cap]
    let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun i j ↦ (qkp.2.1.getD (i.1 * (n + 1) + j.1) 0 : ℝ)
    let A : Matrix (Fin 1) (Fin (n + 1)) ℝ :=
      Matrix.of fun j i ↦ ((qkp.1.1.map Int.ofNat).getD (j.1 * (n + 1) + i.1) 0 : ℝ)
    let bVec : Fin 1 → ℝ := fun j ↦ (([(cap : ℤ)] : List ℤ).getD j.1 0 : ℝ)
    rw [and_iff_right hqlen, and_iff_right halib, and_iff_right hblen]
    have hxget : ∀ k ≤ n, qkp.2.2.getD k false = decide (k = n) := fun k hk ↦ by
      simp only [qkp, posPartitionToQKPImprovement_def, List.getD_eq_getElem?_getD]
      by_cases hkn : k = n
      · subst hkn
        rw [List.getElem?_append_right (by rw [List.length_replicate])]
        simp [n]
      · rw [List.getElem?_append_left (by rw [List.length_replicate]; exact lt_of_le_of_ne hk hkn)]
        simp [hkn]
    have hmap_get : ∀ i : Fin (n + 1), ((qkp.1.1.map Int.ofNat).getD i.1 0 : ℝ) =
        (qkp.1.1[i.1]'(by rw [hw'len]; exact i.2) : ℝ) := fun i ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by rw [hw'len]; exact i.2), Option.map_some, Option.getD_some]
      rfl
    have hxinc_obj :
        (∑ i : Fin qkp.1.1.length, ∑ j : Fin qkp.1.1.length,
          qkp.2.1.getD (i.1 * qkp.1.1.length + j.1) 0 *
            ((if qkp.2.2.getD i.1 false then (1 : ℤ) else 0) *
              (if qkp.2.2.getD j.1 false then (1 : ℤ) else 0))) = (cap : ℤ) - 1 := by
      have hcongr :
          (∑ i : Fin qkp.1.1.length, ∑ j : Fin qkp.1.1.length,
            qkp.2.1.getD (i.1 * qkp.1.1.length + j.1) 0 *
              ((if qkp.2.2.getD i.1 false then (1 : ℤ) else 0) *
                (if qkp.2.2.getD j.1 false then (1 : ℤ) else 0))) =
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            qkp.2.1.getD (i.1 * (n + 1) + j.1) 0 *
              ((if qkp.2.2.getD i.1 false then (1 : ℤ) else 0) *
                (if qkp.2.2.getD j.1 false then (1 : ℤ) else 0)) := by
        refine Finset.sum_equiv (finCongr hw'len) (fun _ ↦ by simp) fun i _ ↦ ?_
        refine Finset.sum_equiv (finCongr hw'len) (fun _ ↦ by simp) fun j _ ↦ ?_
        simp [hw'len]
      rw [hcongr, Finset.sum_eq_single (Fin.last n), Finset.sum_eq_single (Fin.last n)]
      · simp only [Fin.val_last, hxget n le_rfl, decide_true, ↓reduceIte, mul_one]
        have hidx : n * (n + 1) + n < (n + 1) * (n + 1) := by nlinarith
        have hdiv : (n * (n + 1) + n) / (n + 1) = n := by
          rw [mul_comm n (n + 1), Nat.mul_add_div (by omega),
            Nat.div_eq_of_lt (Nat.lt_succ_self n), add_zero]
        have hmod : (n * (n + 1) + n) % (n + 1) = n := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
        simp [qkp, posPartitionToQKPImprovement_def, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_range hidx, hdiv, hmod, n, cap]
      · intro j _ hj; have hj' : j.1 ≠ n := fun h ↦ hj (Fin.ext h)
        rw [hxget j.1 (Nat.le_of_lt_succ j.2)]; simp [hj']
      · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro i _ hi; refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hi' : i.1 ≠ n := fun h ↦ hi (Fin.ext h)
        rw [hxget i.1 (Nat.le_of_lt_succ i.2)]; simp [hi']
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hfeas_iff : ∀ bools : Fin (n + 1) → Bool,
        IsBQIPFeasible A bVec (boolToBinaryVec bools) ↔
          (∑ i : Fin qkp.1.1.length,
            if bools (finCongr hw'len i) then qkp.1.1[i] else 0) ≤ cap := by
      intro bools
      rw [isBQIPFeasible_iff, and_iff_right (isBinaryVec_boolToBinaryVec bools), Fin.forall_fin_one]
      have hdot : (A *ᵥ boolToBinaryVec bools) 0 =
          ((∑ i : Fin qkp.1.1.length,
            if bools (finCongr hw'len i) then qkp.1.1[i] else 0 : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        have hsum_eq : (A *ᵥ boolToBinaryVec bools) 0 =
            ∑ i : Fin (n + 1), if bools i then (qkp.1.1[i.1]'(by omega) : ℝ) else 0 := by
          simp only [A, mulVec, dotProduct, Matrix.of_apply, Fin.val_zero, zero_mul, zero_add,
            boolToBinaryVec_def]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hmap_get i]; cases bools i <;> simp
        rw [hsum_eq]
        refine Finset.sum_equiv (finCongr hw'len).symm (fun _ ↦ by simp) fun i _ ↦ ?_
        simp only [Equiv.apply_symm_apply]; cases bools i <;> simp
      rw [hdot, show bVec 0 = (cap : ℝ) by rfl, Nat.cast_le]
    have hobj_iff : ∀ bools : Fin (n + 1) → Bool,
        (((cap : ℤ) - 1 : ℤ) : ℝ) < bqipObj Q (boolToBinaryVec bools) ↔
          (cap : ℤ) - 1 < ∑ i : Fin qkp.1.1.length, ∑ j : Fin qkp.1.1.length,
            qkp.2.1.getD (i.1 * qkp.1.1.length + j.1) 0 *
              ((if bools (finCongr hw'len i) then (1 : ℤ) else 0) *
                (if bools (finCongr hw'len j) then (1 : ℤ) else 0)) := by
      intro bools
      have hcast : bqipObj Q (boolToBinaryVec bools) =
          ((∑ i : Fin qkp.1.1.length, ∑ j : Fin qkp.1.1.length,
            qkp.2.1.getD (i.1 * qkp.1.1.length + j.1) 0 *
              ((if bools (finCongr hw'len i) then (1 : ℤ) else 0) *
                (if bools (finCongr hw'len j) then (1 : ℤ) else 0)) : ℤ) : ℝ) := by
        rw [bqipObj_eq_sum]; push_cast
        refine Finset.sum_equiv (finCongr hw'len).symm (fun _ ↦ by simp) fun i _ ↦ ?_
        refine Finset.sum_equiv (finCongr hw'len).symm (fun _ ↦ by simp) fun j _ ↦ ?_
        simp only [Q, Matrix.of_apply, boolToBinaryVec_def]
        simp only [Equiv.apply_symm_apply]
        simp only [finCongr_symm, finCongr_apply, Fin.val_cast, hw'len]
      rw [hcast, Int.cast_lt]
    constructor
    · rintro ⟨x, hxfeas, hxobj⟩
      obtain ⟨bools, rfl⟩ := IntQKPInstance.exists_boolToBinaryVec_of_isBinaryVec
        (isBQIPFeasible_iff.mp hxfeas).1
      have hfeas_qkp := (hfeas_iff bools).mp hxfeas
      have hobj_qkp := (hobj_iff bools).mp hxobj
      have hbase : posPartitionToQKPImprovement ds ∈ qkpImprovementRawLanguage := by
        rw [qkpImprovementRawLanguage_def, Set.mem_ofPred_eq]
        have hxpos : 1 ≤ cap := by
          cases ds with
          | nil => simp [n] at hv
          | cons d ds' =>
            have := hv.2 d List.mem_cons_self; dsimp only [cap]; rw [List.sum_cons]; omega
        have hwpos : ∀ w ∈ qkp.1.1, 1 ≤ w := fun w hw ↦ by
          simp only [qkp, posPartitionToQKPImprovement_def, List.mem_append, List.mem_map,
            List.mem_singleton] at hw
          rcases hw with ⟨d, hd, rfl⟩ | rfl
          · have := hv.2 d hd; omega
          · exact hxpos
        have hxwt : (∑ i : Fin qkp.1.1.length,
            if qkp.2.2.getD i.1 false then qkp.1.1[i] else 0) ≤ qkp.1.2 := by
          rw [hcap_eq]
          refine (hfeas_iff (fun j ↦ qkp.2.2.getD j.1 false)).mp ?_
          rw [isBQIPFeasible_iff]
          refine ⟨isBinaryVec_boolToBinaryVec _, Fin.forall_fin_one.mpr ?_⟩
          have hwn : qkp.1.1[n]'(by omega) = cap := by
            have h : qkp.1.1.getD n 0 = cap := by
              simp [qkp, posPartitionToQKPImprovement_def, n, cap]
            rwa [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [hw'len]; omega), Option.getD_some] at h
          simp only [A, mulVec, dotProduct, Matrix.of_apply, Fin.val_zero, zero_mul, zero_add,
            boolToBinaryVec_def]
          have hsum1 : (∑ i : Fin (n + 1), ((qkp.1.1.map Int.ofNat).getD i.1 0 : ℝ) *
              if qkp.2.2.getD i.1 false = true then (1 : ℝ) else 0) = (cap : ℝ) := by
            rw [Finset.sum_eq_single (Fin.last n)]
            · simp only [Fin.val_last, hxget n le_rfl, decide_true, ↓reduceIte, mul_one]
              rw [← Fin.val_last n, hmap_get (Fin.last n)]; exact congrArg Nat.cast hwn
            · intro i _ hi; have hi' : i.1 ≠ n := fun h ↦ hi (Fin.ext h)
              rw [hxget i.1 (Nat.le_of_lt_succ i.2)]; simp [hi']
            · intro h; exact False.elim (h (Finset.mem_univ _))
          rw [hsum1]; rfl
        have hofFn : ∀ i : Fin qkp.1.1.length,
            (List.ofFn bools).getD i.1 false = bools (finCongr hw'len i) := fun i ↦ by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [List.length_ofFn, ← hw'len]; exact i.2),
            List.getElem_ofFn, Option.getD_some]; rfl
        refine ⟨hwpos, by rw [hcap_eq]; exact hxpos,
          by rw [hw'len]; exact hqlen, by simp [posPartitionToQKPImprovement_def], hxwt,
          List.ofFn bools, by rw [List.length_ofFn]; exact hw'len.symm, ?_, ?_⟩
        · have hwt : (∑ i : Fin qkp.1.1.length,
              if (List.ofFn bools).getD i.1 false then qkp.1.1[i] else 0) ≤ qkp.1.2 := by
            rw [hcap_eq]; simp_rw [hofFn]; exact hfeas_qkp
          exact hwt
        · have hobj : (∑ i : Fin qkp.1.1.length, ∑ j : Fin qkp.1.1.length,
              qkp.2.1.getD (i.1 * qkp.1.1.length + j.1) 0 *
                ((if qkp.2.2.getD i.1 false then (1 : ℤ) else 0) *
                  (if qkp.2.2.getD j.1 false then (1 : ℤ) else 0))) <
              (∑ i : Fin qkp.1.1.length, ∑ j : Fin qkp.1.1.length,
                qkp.2.1.getD (i.1 * qkp.1.1.length + j.1) 0 *
                  ((if (List.ofFn bools).getD i.1 false then (1 : ℤ) else 0) *
                    (if (List.ofFn bools).getD j.1 false then (1 : ℤ) else 0))) := by
            rw [hxinc_obj]; simp_rw [hofFn]; exact hobj_qkp
          exact hobj
      exact (posPartitionToQKPImprovement_mem_iff ds).mp hbase
    · intro hds
      have hqkp := (posPartitionToQKPImprovement_mem_iff ds).mpr hds
      rw [qkpImprovementRawLanguage_def, Set.mem_ofPred_eq] at hqkp
      obtain ⟨_, _, _, _, _, b, hblen, hbwt, hbobj⟩ := hqkp
      let bools : Fin (n + 1) → Bool := fun i ↦ b.getD i.1 false
      refine ⟨boolToBinaryVec bools, (hfeas_iff bools).mpr ?_, (hobj_iff bools).mpr ?_⟩
      · rw [← hcap_eq]; exact hbwt
      · rw [← hxinc_obj]; exact hbobj
  · have hcond : (decide (2 ≤ ds.length) && decide (∀ d ∈ ds, 1 ≤ d)) = false :=
      Bool.eq_false_iff.mpr fun ht ↦ hv (by simpa using ht)
    have hp : posPartitionToTransformerBQIP ds = (((1, 1), ([0], [1])), ([0], 0)) := by
      simp only [posPartitionToTransformerBQIP, hcond, Bool.false_eq_true, ↓reduceIte]
    have hnot : ds ∉ posPartitionLanguage := fun h ↦ by
      rw [mem_posPartitionLanguage_iff] at h; exact hv ⟨h.1, h.2.1⟩
    rw [hp, mem_transformerBQIPRawLanguageWith_mk, iff_false_right hnot]
    rintro ⟨_, _, _, x, _, hxobj⟩
    simp [bqipObj_eq_sum] at hxobj

/-- **Corollary 1**:
for every activation `act` and temperature `eps`, deciding whether there exist causal
`SequenceTransformer 1 1 1 1 1 1 1 n n` parameters achieving $A \hat{x}_T \le b$ and
$\hat{x}_T^\top Q \hat{x}_T > M$ is unconditionally $\mathrm{NP}$-hard. -/
theorem transformerBQIPRawLanguageWith_isNPHard (act : ℝ → ℝ) (eps : ℝ) :
    IsNPHard encodeTransformerBQIPRaw (transformerBQIPRawLanguageWith act eps) := by
  refine IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_posPartition.trans ?_)
  exact polyTimeManyOneReducible_iff.mpr
    ⟨posPartitionToTransformerBQIP, computableInPolyTime_posPartitionToTransformerBQIP,
      fun ds ↦ (posPartitionToTransformerBQIP_mem_iff act eps ds).symm⟩

/-- **Corollary 1**:
unconditional $\mathrm{NP}$-hardness of `transformerBQIPRawLanguage`. -/
theorem transformerBQIPRawLanguage_isNPHard :
    IsNPHard encodeTransformerBQIPRaw transformerBQIPRawLanguage :=
  transformerBQIPRawLanguageWith_isNPHard Real.sigmoid 1

end Papers.arxiv_2610_02528
