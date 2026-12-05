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
public import Papers.arxiv_2610_02528.ComplexityPolyTime

import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Unconditional NP-Membership and NP-Completeness for QKP Incumbent Improvement

This module completes Theorem 1 (Section 4.2, Appendix A.3) of Ouns El Harzli and Yudong
Cao, *Autoregressive Differentiable Method for Integer Programming* (`arXiv:2610.02528v1`), by
establishing unconditional $\mathrm{NP}$-membership and $\mathrm{NP}$-completeness of
`qkpImprovementRawLanguage` under standard Lean axioms:

1. **Unconditional NP-membership (`qkpImprovementRawLanguage_inNP`)**:
   - Constructive multi-stack Turing-machine verifier (`qkpVerifier`) checking all structural
     invariants, linear knapsack feasibility of both the incumbent and candidate binary vector
     via LSB-first binary addition and comparison, and strict quadratic improvement via signed
     integer decomposition into natural-number parts under witness bound `Polynomial.X`.
2. **Unconditional NP-completeness (`qkpImprovementRawLanguage_isNPComplete`)**:
   - Combines `qkpImprovementRawLanguage_inNP` with `qkpImprovementRawLanguage_isNPHard`.

## Main declarations

- `qkpImprovementRawLanguage_inNP`: unconditional $\mathrm{NP}$-membership of
  `qkpImprovementRawLanguage` (Theorem 1).
- `qkpImprovementRawLanguage_isNPComplete`: unconditional $\mathrm{NP}$-completeness of
  `qkpImprovementRawLanguage` (Theorem 1).

## Source correspondence

- `iclr2027_conference.tex` (Theorem 1, Section 4.2 and Appendix A.3):
  `qkpImprovementRawLanguage_inNP`, `qkpImprovementRawLanguage_isNPComplete`.
-/

public section

namespace Papers.arxiv_2610_02528

open Computability
open scoped BigOperators

section BitListArith

private lemma computableInPolyTime_length_int :
    ComputableInPolyTime encodeIntList unaryUnit List.length :=
  reencode_intList computableInPolyTime_length_bin fun zs ↦ by simp

private lemma extractBitsAt_encodeIntList (zs : List ℤ) (i : ℕ) :
    extractBitsAt (encodeIntList zs) i = encodeBinaryNat (encodeZigZagInt (zs.getD i 0)) := by
  rw [encodeIntList_def, extractBitsAt_encodeBinaryNatList]
  congr 1
  by_cases hi : i < zs.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · have h0 : encodeZigZagInt 0 = 0 := by simp [encodeZigZagInt_def]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hi), h0]

private lemma computableInPolyTime_extractBitsAt_int :
    ComputableInPolyTime (encodeProdList encodeIntList unaryUnit) (id : List Bool → List Bool)
      (fun q : List ℤ × ℕ ↦ extractBitsAt (encodeIntList q.1) q.2) :=
  reencode_intList_nat computableInPolyTime_extractBitsAt fun zs k ↦ by
    rw [encodeIntList_def]

end BitListArith

section BitListCompare

private def bitFunVal (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => bitFunVal f k + if f k then 2 ^ k else 0

private lemma bitFunVal_lt_two_pow (f : ℕ → Bool) (N : ℕ) : bitFunVal f N < 2 ^ N := by
  induction N with
  | zero => simp [bitFunVal]
  | succ N ih =>
    rw [bitFunVal, pow_succ']
    cases f N <;> simp <;> omega

private lemma bitFunVal_eq_natOfBits_bitPrefix (L : List Bool) (N : ℕ) :
    bitFunVal (fun k ↦ L.getD k false) N = natOfBits (bitPrefix L N) := by
  induction N with
  | zero => simp [bitFunVal, bitPrefix_def, natOfBits_zero]
  | succ N ih => rw [bitFunVal, natOfBits_bitPrefix_succ, ih]

private lemma bitFunVal_lt_iff (f g : ℕ → Bool) (N : ℕ) :
    bitFunVal f N < bitFunVal g N ↔
      ∃ k < N, f k = false ∧ g k = true ∧ ∀ j < N, k < j → f j = g j := by
  induction N with
  | zero => simp [bitFunVal]
  | succ N ih =>
    have hf := bitFunVal_lt_two_pow f N
    have hg := bitFunVal_lt_two_pow g N
    rw [bitFunVal, bitFunVal]
    cases hfn : f N <;> cases hgn : g N
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, ih]
      constructor
      · rintro ⟨k, hk, hfk, hgk, hall⟩
        refine ⟨k, Nat.lt_succ_of_lt hk, hfk, hgk, fun j hj hkj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact hall j hlt hkj
        · rw [hfn, hgn]
      · rintro ⟨k, hk, hfk, hgk, hall⟩
        have hkn : k < N := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · exact hlt
          · rw [hgn] at hgk; cases hgk
        exact ⟨k, hkn, hfk, hgk, fun j hj hkj ↦ hall j (Nat.lt_succ_of_lt hj) hkj⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      refine iff_of_true (by omega) ?_
      exact ⟨N, Nat.lt_succ_self N, hfn, hgn, fun j _ hNj ↦ by omega⟩
    · simp only [↓reduceIte, Bool.false_eq_true, add_zero]
      refine iff_of_false (by omega) ?_
      rintro ⟨k, hk, hfk, _, hall⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · have heq := hall N (Nat.lt_succ_self N) hlt
        rw [hfn, hgn] at heq; cases heq
      · rw [hfn] at hfk; cases hfk
    · simp only [↓reduceIte, Nat.add_lt_add_iff_right, ih]
      constructor
      · rintro ⟨k, hk, hfk, hgk, hall⟩
        refine ⟨k, Nat.lt_succ_of_lt hk, hfk, hgk, fun j hj hkj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact hall j hlt hkj
        · rw [hfn, hgn]
      · rintro ⟨k, hk, hfk, hgk, hall⟩
        have hkn : k < N := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · exact hlt
          · rw [hfn] at hfk; cases hfk
        exact ⟨k, hkn, hfk, hgk, fun j hj hkj ↦ hall j (Nat.lt_succ_of_lt hj) hkj⟩

private def bitsLt (A B : List Bool) : Bool :=
  let N := A.length + B.length
  (List.range N).any fun k ↦
    B.getD k false && !(A.getD k false) &&
      (List.range N).all fun j ↦ !(decide (k < j)) || (A.getD j false == B.getD j false)

private lemma bitsLt_eq_decide (A B : List Bool) :
    bitsLt A B = decide (natOfBits A < natOfBits B) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  set N := A.length + B.length
  rw [← natOfBits_bitPrefix_of_length_le A N (by omega),
    ← natOfBits_bitPrefix_of_length_le B N (by omega),
    ← bitFunVal_eq_natOfBits_bitPrefix, ← bitFunVal_eq_natOfBits_bitPrefix,
    bitFunVal_lt_iff]
  simp only [bitsLt, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨k, hk, ⟨⟨hBk, hAk⟩, hall⟩⟩
    exact ⟨k, hk, hAk, hBk, fun j hj hkj ↦ by
      rcases hall j hj with hnot | heq
      · simp [hkj] at hnot
      · exact heq⟩
  · rintro ⟨k, hk, hAk, hBk, hall⟩
    refine ⟨k, hk, ⟨⟨hBk, hAk⟩, fun j hj ↦ ?_⟩⟩
    by_cases hkj : k < j
    · exact Or.inr (hall j hj hkj)
    · exact Or.inl (by simp [hkj])

private def bitsLe (A B : List Bool) : Bool := !(bitsLt B A)

private lemma bitsLe_eq_decide (A B : List Bool) :
    bitsLe A B = decide (natOfBits A ≤ natOfBits B) := by
  rw [bitsLe, bitsLt_eq_decide]
  by_cases h : natOfBits A ≤ natOfBits B
  · simp [h, show ¬ natOfBits B < natOfBits A by omega]
  · simp [h, show natOfBits B < natOfBits A by omega]

private lemma computableInPolyTime_bitsLt :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool (fun p : List Bool × List Bool ↦ bitsLt p.1 p.2) := by
  let eid := (id : List Bool → List Bool)
  let enc := encodeProdList eid eid
  let encK := encodeProdList enc unaryUnit
  let encJ := encodeProdList encK unaryUnit
  have hN : ComputableInPolyTime enc unaryUnit
      (fun p : List Bool × List Bool ↦ p.1.length + p.2.length) :=
    (computableInPolyTime_length enc).of_eq fun p ↦ by rw [length_encodeProdList]; rfl
  have hA_j : ComputableInPolyTime encJ eid (fun q ↦ q.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hB_j : ComputableInPolyTime encJ eid (fun q ↦ q.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hk_j : ComputableInPolyTime encJ unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hj_j : ComputableInPolyTime encJ unaryUnit (fun q ↦ q.2) := psnd
  have hInner : ComputableInPolyTime encJ encodeBool (fun q : ((List Bool × List Bool) × ℕ) × ℕ ↦
      !(decide (q.1.2 < q.2)) || (q.1.1.1.getD q.2 false == q.1.1.2.getD q.2 false)) :=
    (plt hk_j hj_j).not.or ((pgetD hA_j hj_j).beq_bool (pgetD hB_j hj_j))
  have hAll : ComputableInPolyTime encK encodeBool (fun q : (List Bool × List Bool) × ℕ ↦
      (List.range (q.1.1.length + q.1.2.length)).all
        (fun j ↦ !(decide (q.2 < j)) || (q.1.1.getD j false == q.1.2.getD j false))) :=
    (pfst.comp hN).forall_lt hInner
  have hA_k : ComputableInPolyTime encK eid (fun q ↦ q.1.1) := pfst.comp pfst
  have hB_k : ComputableInPolyTime encK eid (fun q ↦ q.1.2) := pfst.comp psnd
  have hOuter : ComputableInPolyTime encK encodeBool (fun q : (List Bool × List Bool) × ℕ ↦
      q.1.2.getD q.2 false && !(q.1.1.getD q.2 false) &&
        (List.range (q.1.1.length + q.1.2.length)).all
          (fun j ↦ !(decide (q.2 < j)) || (q.1.1.getD j false == q.1.2.getD j false))) :=
    ((pgetD hB_k psnd).and (pgetD hA_k psnd).not).and hAll
  exact (hN.exists_lt hOuter).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_bitsLe :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool (fun p : List Bool × List Bool ↦ bitsLe p.1 p.2) :=
  ((psnd.prodMk pfst).comp computableInPolyTime_bitsLt).not.of_eq fun _ ↦ rfl

end BitListCompare

section WeightAndQuadSums

private lemma sum_range_getD_le_sum : ∀ (l : List ℕ) (m : ℕ),
    ((List.range m).map fun i ↦ l.getD i 0).sum ≤ l.sum
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | a :: as, m + 1 => by
    rw [list_range_succ_eq, List.map_cons, List.map_map, List.sum_cons, List.sum_cons]
    simp only [Function.comp_def, List.getD_cons_zero, List.getD_cons_succ]
    have := sum_range_getD_le_sum as m
    omega

private def sumWt (ws : List ℕ) (v : List Bool) : ℕ :=
  ((List.range ws.length).map fun i ↦ if v.getD i false then ws.getD i 0 else 0).sum

private lemma computableInPolyTime_sumWtBits :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun p : List ℕ × List Bool ↦ encodeBinaryNat (sumWt p.1 p.2)) := by
  let eid := (id : List Bool → List Bool)
  let enc := encodeProdList encodeBinaryNatList eid
  let encQ := encodeProdList enc unaryUnit
  let encS := encodeProdList encQ eid
  have hws : ComputableInPolyTime encS encodeBinaryNatList (fun r ↦ r.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hv : ComputableInPolyTime encS eid (fun r ↦ r.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hi : ComputableInPolyTime encS unaryUnit (fun r ↦ r.1.2) := pfst.comp psnd
  have hacc : ComputableInPolyTime encS eid (fun r ↦ r.2) := psnd
  let step : ((List ℕ × List Bool) × ℕ) × List Bool → List Bool := fun r ↦
    if r.1.1.2.getD r.1.2 false then
      encodeBinaryNat
        (natOfBits r.2 + natOfBits (extractBitsAt (encodeBinaryNatList r.1.1.1) r.1.2))
    else r.2
  have hstep : ComputableInPolyTime encS eid step :=
    ComputableInPolyTime.ite (pgetD hv hi)
      ((hacc.prodMk ((hws.prodMk hi).comp computableInPolyTime_extractBitsAt)).comp
        computableInPolyTime_addBits)
      hacc
  have hbound : ComputableInPolyTime enc unaryUnit (fun p : List ℕ × List Bool ↦ p.1.length) :=
    pfst.comp computableInPolyTime_length_bin
  have hinv : ∀ (ws : List ℕ) (v : List Bool) (k : ℕ),
      iterUnary step (fun _ ↦ []) (ws, v) k =
        encodeBinaryNat ((List.range k).map fun i ↦
          if v.getD i false then ws.getD i 0 else 0).sum := by
    intro ws v k
    induction k with
    | zero =>
      rw [iterUnary_zero, List.range_zero, List.map_nil, List.sum_nil, encodeBinaryNat_zero]
    | succ k ih =>
      rw [iterUnary_succ]; dsimp only [step]; rw [ih]
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton]
      cases hv : v.getD k false
      · simp
      · simp [extractBitsAt_encodeBinaryNatList, natOfBits_encodeBinaryNat]
  refine (hbound.iterate_unary (pconst []) hstep Polynomial.X fun p j _ ↦ ?_).of_eq fun p ↦ ?_
  · rw [hinv, Polynomial.eval_X]
    have hle : ((List.range j).map fun i ↦ if p.2.getD i false then p.1.getD i 0 else 0).sum ≤
        p.1.sum := by
      have hsub : ∀ m, ((List.range m).map fun i ↦
          if p.2.getD i false then p.1.getD i 0 else 0).sum ≤
          ((List.range m).map fun i ↦ p.1.getD i 0).sum := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ihm =>
          simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton]
          cases p.2.getD m false
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega
          · simp only [↓reduceIte]; omega
      exact (hsub j).trans (sum_range_getD_le_sum p.1 j)
    have hlt := hle.trans_lt (sum_lt_two_pow_half_length p.1)
    have hlen := (encodeBinaryNat_length_le_of_lt hlt).trans (Nat.div_le_self _ 2)
    rw [length_encodeProdList]
    omega
  · rw [hinv]; rfl

private def extractPosPartBits (qFlat : List ℤ) (idx : ℕ) : List Bool :=
  let raw := extractBitsAt (encodeIntList qFlat) idx
  if raw.headD false then [] else raw.tail

private def extractNegPartBits (qFlat : List ℤ) (idx : ℕ) : List Bool :=
  let raw := extractBitsAt (encodeIntList qFlat) idx
  if raw.headD false then encodeBinaryNat (natOfBits raw.tail + 1) else []

private lemma extractPosPartBits_eq (qFlat : List ℤ) (idx : ℕ) :
    extractPosPartBits qFlat idx = encodeBinaryNat (qFlat.getD idx 0).toNat := by
  dsimp only [extractPosPartBits]
  rw [extractBitsAt_encodeIntList]
  set z := qFlat.getD idx 0
  by_cases hz : 0 ≤ z
  · rw [encodeZigZagInt_def]; simp only [hz, ↓reduceIte]
    rcases eq_or_ne z.toNat 0 with h0 | hpos
    · rw [h0, mul_zero, encodeBinaryNat_zero]; rfl
    · have h2 : 2 * z.toNat ≠ 0 := by omega
      rw [encodeBinaryNat_eq_cons _ h2,
        show (2 * z.toNat) % 2 = 0 by omega, show (2 * z.toNat) / 2 = z.toNat by omega]
      rfl
  · rw [encodeZigZagInt_def]; simp only [hz, ↓reduceIte]
    have hk : 1 ≤ (-z).toNat := by omega
    have h2 : 2 * (-z).toNat - 1 ≠ 0 := by omega
    rw [encodeBinaryNat_eq_cons _ h2, show (2 * (-z).toNat - 1) % 2 = 1 by omega]
    simp only [decide_true, List.headD_cons, ↓reduceIte]
    rw [show z.toNat = 0 by omega, encodeBinaryNat_zero]

private lemma extractNegPartBits_eq (qFlat : List ℤ) (idx : ℕ) :
    extractNegPartBits qFlat idx = encodeBinaryNat (-qFlat.getD idx 0).toNat := by
  dsimp only [extractNegPartBits]
  rw [extractBitsAt_encodeIntList]
  set z := qFlat.getD idx 0
  by_cases hz : 0 ≤ z
  · rw [encodeZigZagInt_def]; simp only [hz, ↓reduceIte]
    rw [show (-z).toNat = 0 by omega, encodeBinaryNat_zero]
    rcases eq_or_ne z.toNat 0 with h0 | hpos
    · rw [h0, mul_zero, encodeBinaryNat_zero]; rfl
    · have h2 : 2 * z.toNat ≠ 0 := by omega
      rw [encodeBinaryNat_eq_cons _ h2, show (2 * z.toNat) % 2 = 0 by omega]
      rfl
  · rw [encodeZigZagInt_def]; simp only [hz, ↓reduceIte]
    have hk : 1 ≤ (-z).toNat := by omega
    have h2 : 2 * (-z).toNat - 1 ≠ 0 := by omega
    rw [encodeBinaryNat_eq_cons _ h2, show (2 * (-z).toNat - 1) % 2 = 1 by omega,
      show (2 * (-z).toNat - 1) / 2 = (-z).toNat - 1 by omega]
    simp only [decide_true, List.headD_cons, List.tail_cons, ↓reduceIte,
      natOfBits_encodeBinaryNat]
    congr 1
    omega

private lemma computableInPolyTime_extractPosPartBits :
    ComputableInPolyTime (encodeProdList encodeIntList unaryUnit) (id : List Bool → List Bool)
      (fun q : List ℤ × ℕ ↦ extractPosPartBits q.1 q.2) :=
  (ComputableInPolyTime.ite (pheadD computableInPolyTime_extractBitsAt_int)
    (pconst []) (ptail computableInPolyTime_extractBitsAt_int)).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_extractNegPartBits :
    ComputableInPolyTime (encodeProdList encodeIntList unaryUnit) (id : List Bool → List Bool)
      (fun q : List ℤ × ℕ ↦ extractNegPartBits q.1 q.2) :=
  (ComputableInPolyTime.ite (pheadD computableInPolyTime_extractBitsAt_int)
    (((ptail computableInPolyTime_extractBitsAt_int).prodMk (pconst [true])).comp
      computableInPolyTime_addBits)
    (pconst [])).of_eq fun q ↦ by
    dsimp only [extractNegPartBits]
    simp [show natOfBits [true] = 1 by simp]

private def quadPartSum (qFlat : List ℤ) (n : ℕ) (v : List Bool) (f : ℤ → ℕ) : ℕ :=
  ((List.range (n * n)).map fun idx ↦
    if v.getD (idx / n) false && v.getD (idx % n) false then f (qFlat.getD idx 0) else 0).sum

private lemma computableInPolyTime_quadPartSumBits (f : ℤ → ℕ)
    (extractBits : List ℤ → ℕ → List Bool)
    (hExt : ComputableInPolyTime (encodeProdList encodeIntList unaryUnit)
      (id : List Bool → List Bool) (fun q : List ℤ × ℕ ↦ extractBits q.1 q.2))
    (hExt_eq : ∀ qFlat idx, extractBits qFlat idx = encodeBinaryNat (f (qFlat.getD idx 0)))
    (hf_le : ∀ z : ℤ, f z ≤ encodeZigZagInt z) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinaryNatList encodeIntList)
        (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun p : (List ℕ × List ℤ) × List Bool ↦
        encodeBinaryNat (quadPartSum p.1.2 p.1.1.length p.2 f)) := by
  let eid := (id : List Bool → List Bool)
  let enc0 := encodeProdList encodeBinaryNatList encodeIntList
  let enc := encodeProdList enc0 eid
  let encQ := encodeProdList enc unaryUnit
  let encS := encodeProdList encQ eid
  have hn_q : ComputableInPolyTime encQ unaryUnit
      (fun q : ((List ℕ × List ℤ) × List Bool) × ℕ ↦ q.1.1.1.length) :=
    (pfst.comp (pfst.comp pfst)).comp computableInPolyTime_length_bin
  have hn_s : ComputableInPolyTime encS unaryUnit (fun r ↦ r.1.1.1.1.length) := pfst.comp hn_q
  have hq_s : ComputableInPolyTime encS encodeIntList (fun r ↦ r.1.1.1.2) :=
    ((pfst.comp pfst).comp pfst).comp psnd
  have hv_s : ComputableInPolyTime encS eid (fun r ↦ r.1.1.2) := (pfst.comp pfst).comp psnd
  have hidx_s : ComputableInPolyTime encS unaryUnit (fun r ↦ r.1.2) := pfst.comp psnd
  have hacc_s : ComputableInPolyTime encS eid (fun r ↦ r.2) := psnd
  have hcond_s : ComputableInPolyTime encS encodeBool (fun r ↦
      r.1.1.2.getD (r.1.2 / r.1.1.1.1.length) false &&
        r.1.1.2.getD (r.1.2 % r.1.1.1.1.length) false) :=
    (pgetD hv_s (pdiv hidx_s hn_s)).and (pgetD hv_s (pmod hidx_s hn_s))
  let step : (((List ℕ × List ℤ) × List Bool) × ℕ) × List Bool → List Bool := fun r ↦
    if r.1.1.2.getD (r.1.2 / r.1.1.1.1.length) false &&
        r.1.1.2.getD (r.1.2 % r.1.1.1.1.length) false then
      encodeBinaryNat (natOfBits r.2 + natOfBits (extractBits r.1.1.1.2 r.1.2))
    else r.2
  have hstep : ComputableInPolyTime encS eid step :=
    ComputableInPolyTime.ite hcond_s
      ((hacc_s.prodMk ((hq_s.prodMk hidx_s).comp hExt)).comp computableInPolyTime_addBits)
      hacc_s
  have hbound : ComputableInPolyTime enc unaryUnit
      (fun p : (List ℕ × List ℤ) × List Bool ↦ p.1.1.length * p.1.1.length) :=
    pmul ((pfst.comp pfst).comp computableInPolyTime_length_bin)
      ((pfst.comp pfst).comp computableInPolyTime_length_bin)
  have hinv : ∀ (p : (List ℕ × List ℤ) × List Bool) (k : ℕ),
      iterUnary step (fun _ ↦ []) p k =
        encodeBinaryNat ((List.range k).map fun idx ↦
          if p.2.getD (idx / p.1.1.length) false && p.2.getD (idx % p.1.1.length) false then
            f (p.1.2.getD idx 0) else 0).sum := by
    intro p k
    induction k with
    | zero =>
      rw [iterUnary_zero, List.range_zero, List.map_nil, List.sum_nil, encodeBinaryNat_zero]
    | succ k ih =>
      rw [iterUnary_succ]; dsimp only [step]; rw [ih]
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton]
      cases hc : p.2.getD (k / p.1.1.length) false && p.2.getD (k % p.1.1.length) false
      · simp
      · simp [hExt_eq, natOfBits_encodeBinaryNat]
  refine (hbound.iterate_unary (pconst []) hstep Polynomial.X fun p j _ ↦ ?_).of_eq fun p ↦ ?_
  · rw [hinv, Polynomial.eval_X]
    have hle : ((List.range j).map fun idx ↦
        if p.2.getD (idx / p.1.1.length) false && p.2.getD (idx % p.1.1.length) false then
          f (p.1.2.getD idx 0) else 0).sum ≤ (p.1.2.map encodeZigZagInt).sum := by
      have hsub : ∀ m, ((List.range m).map fun idx ↦
          if p.2.getD (idx / p.1.1.length) false && p.2.getD (idx % p.1.1.length) false then
            f (p.1.2.getD idx 0) else 0).sum ≤
          ((List.range m).map fun idx ↦ (p.1.2.map encodeZigZagInt).getD idx 0).sum := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ihm =>
          simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton]
          have hget : f (p.1.2.getD m 0) ≤ (p.1.2.map encodeZigZagInt).getD m 0 := by
            by_cases hm : m < p.1.2.length
            · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm] using
                hf_le p.1.2[m]
            · have hz : encodeZigZagInt 0 = 0 := by simp [encodeZigZagInt_def]
              have hfz : f 0 ≤ 0 := by simpa [hz] using hf_le 0
              have hm1 : p.1.2.length ≤ m := by omega
              have hm2 : (p.1.2.map encodeZigZagInt).length ≤ m := by simpa using hm1
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_eq_none hm1, List.getElem?_eq_none hm2]
              simpa using hfz
          cases p.2.getD (m / p.1.1.length) false && p.2.getD (m % p.1.1.length) false
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega
          · simp only [↓reduceIte]; omega
      exact (hsub j).trans (sum_range_getD_le_sum (p.1.2.map encodeZigZagInt) j)
    have hlt := hle.trans_lt (sum_lt_two_pow_half_length (p.1.2.map encodeZigZagInt))
    rw [← encodeIntList_def] at hlt
    have hlen := (encodeBinaryNat_length_le_of_lt hlt).trans (Nat.div_le_self _ 2)
    rw [length_encodeProdList, length_encodeProdList]
    omega
  · rw [hinv]; rfl

private lemma sum_range_map_eq_sum_fin {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

private lemma sum_range_mul_eq_sum_fin (m n : ℕ) (g : ℕ → ℤ) :
    ((List.range (m * n)).map g).sum = ∑ i : Fin m, ∑ j : Fin n, g (i.1 * n + j.1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, list_range_add (m * n) n, List.map_append, List.sum_append, List.map_map,
      ih, Fin.sum_univ_castSucc]
    congr 1
    exact sum_range_map_eq_sum_fin n (fun j ↦ g (m * n + j))

private lemma sumWt_eq_sum_fin (ws : List ℕ) (v : List Bool) :
    sumWt ws v = ∑ i : Fin ws.length, if v.getD i.1 false then ws[i] else 0 := by
  rw [sumWt, sum_range_map_eq_sum_fin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2, Option.getD_some]
  rfl

private lemma quadPartSum_diff_eq (qFlat : List ℤ) (n : ℕ) (v : List Bool) :
    (quadPartSum qFlat n v Int.toNat : ℤ) -
        (quadPartSum qFlat n v (fun z ↦ (-z).toNat) : ℤ) =
      ∑ i : Fin n, ∑ j : Fin n,
        qFlat.getD (i.1 * n + j.1) 0 *
          ((if v.getD i.1 false then (1 : ℤ) else 0) *
            (if v.getD j.1 false then (1 : ℤ) else 0)) := by
  let a : ℕ → ℤ := fun idx ↦
    if v.getD (idx / n) false && v.getD (idx % n) false then qFlat.getD idx 0 else 0
  have hsplit : ∀ m,
      (((List.range m).map fun idx ↦ (a idx).toNat).sum : ℤ) -
        (((List.range m).map fun idx ↦ (-a idx).toNat).sum : ℤ) =
      ((List.range m).map a).sum := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, Nat.cast_add]
      omega
  have hpos_eq : quadPartSum qFlat n v Int.toNat =
      ((List.range (n * n)).map fun idx ↦ (a idx).toNat).sum := by
    refine congrArg List.sum (List.map_congr_left fun idx _ ↦ ?_)
    dsimp only [a]
    split_ifs <;> simp
  have hneg_eq : quadPartSum qFlat n v (fun z ↦ (-z).toNat) =
      ((List.range (n * n)).map fun idx ↦ (-a idx).toNat).sum := by
    refine congrArg List.sum (List.map_congr_left fun idx _ ↦ ?_)
    dsimp only [a]
    split_ifs <;> simp
  rw [hpos_eq, hneg_eq, hsplit (n * n), sum_range_mul_eq_sum_fin]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.2
  have hdiv : (i.1 * n + j.1) / n = i.1 := by
    rw [mul_comm i.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.2, add_zero]
  have hmod : (i.1 * n + j.1) % n = j.1 := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
  dsimp only [a]
  rw [hdiv, hmod]
  cases v.getD i.1 false <;> cases v.getD j.1 false <;> simp

end WeightAndQuadSums

section NPCompleteness

private def qkpVerifier (p : (List ℕ × ℕ) × (List ℤ × List Bool)) (b : List Bool) : Bool :=
  let ws := p.1.1
  let cap := p.1.2
  let qFlat := p.2.1
  let xInc := p.2.2
  let n := ws.length
  decide (∀ w ∈ ws, 1 ≤ w) &&
  decide (1 ≤ cap) &&
  decide (qFlat.length = n * n) &&
  decide (xInc.length = n) &&
  decide (b.length = n) &&
  decide (sumWt ws xInc ≤ cap) &&
  decide (sumWt ws b ≤ cap) &&
  decide (quadPartSum qFlat n xInc Int.toNat + quadPartSum qFlat n b (fun z ↦ (-z).toNat) <
    quadPartSum qFlat n b Int.toNat + quadPartSum qFlat n xInc (fun z ↦ (-z).toNat))

private lemma computableInPolyTime_qkpVerifier :
    ComputableInPolyTime (encodeProdList encodeQKPImprovementRaw id) encodeBool
      (fun q : ((List ℕ × ℕ) × (List ℤ × List Bool)) × List Bool ↦ qkpVerifier q.1 q.2) := by
  let eid := (id : List Bool → List Bool)
  let encInst := encodeProdList (encodeProdList encodeBinaryNatList encodeBinaryNat)
    (encodeProdList encodeIntList eid)
  let enc := encodeProdList encInst eid
  have hws : ComputableInPolyTime enc encodeBinaryNatList (fun q ↦ q.1.1.1) :=
    pfst.comp (pfst.comp pfst)
  have hcap : ComputableInPolyTime enc encodeBinaryNat (fun q ↦ q.1.1.2) :=
    pfst.comp (pfst.comp psnd)
  have hqFlat : ComputableInPolyTime enc encodeIntList (fun q ↦ q.1.2.1) :=
    pfst.comp (psnd.comp pfst)
  have hxInc : ComputableInPolyTime enc eid (fun q ↦ q.1.2.2) :=
    pfst.comp (psnd.comp psnd)
  have hb : ComputableInPolyTime enc eid (fun q ↦ q.2) := psnd
  have hn : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1.1.length) :=
    hws.comp computableInPolyTime_length_bin
  have hcapBits : ComputableInPolyTime enc eid (fun q ↦ encodeBinaryNat q.1.1.2) := by
    rcases computableInPolyTime_iff.mp hcap with ⟨M⟩
    exact computableInPolyTime_iff.mpr
      ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
         time := M.time, outputsFun := fun q ↦ M.outputsFun q }⟩
  have h2 : ComputableInPolyTime enc encodeBool (fun q ↦ decide (∀ w ∈ q.1.1.1, 1 ≤ w)) :=
    hws.comp computableInPolyTime_allPos
  have h3 : ComputableInPolyTime enc encodeBool (fun q ↦ decide (1 ≤ q.1.1.2)) :=
    (plt (pconst 0) (hcapBits.comp (computableInPolyTime_length eid))).of_eq fun q ↦ by
      simp only [Function.comp_apply, decide_eq_decide, eid, id_eq]
      rcases eq_or_ne q.1.1.2 0 with h0 | hpos
      · simp [h0, encodeBinaryNat_zero]
      · exact ⟨fun _ ↦ Nat.pos_of_ne_zero hpos,
          fun _ ↦ List.length_pos_iff.mpr (encodeBinaryNat_ne_nil _ hpos)⟩
  have h4 : ComputableInPolyTime enc encodeBool
      (fun q ↦ decide (q.1.2.1.length = q.1.1.1.length * q.1.1.1.length)) :=
    peq (hqFlat.comp computableInPolyTime_length_int) (pmul hn hn)
  have h5 : ComputableInPolyTime enc encodeBool
      (fun q ↦ decide (q.1.2.2.length = q.1.1.1.length)) :=
    peq (hxInc.comp (computableInPolyTime_length eid)) hn
  have h6 : ComputableInPolyTime enc encodeBool
      (fun q ↦ decide (q.2.length = q.1.1.1.length)) :=
    peq (hb.comp (computableInPolyTime_length eid)) hn
  have h7 : ComputableInPolyTime enc encodeBool
      (fun q ↦ decide (sumWt q.1.1.1 q.1.2.2 ≤ q.1.1.2)) :=
    ((((hws.prodMk hxInc).comp computableInPolyTime_sumWtBits).prodMk hcapBits).comp
      computableInPolyTime_bitsLe).of_eq fun q ↦ by
      dsimp only [Function.comp_apply]
      rw [bitsLe_eq_decide, natOfBits_encodeBinaryNat, natOfBits_encodeBinaryNat]
  have h8 : ComputableInPolyTime enc encodeBool (fun q ↦ decide (sumWt q.1.1.1 q.2 ≤ q.1.1.2)) :=
    ((((hws.prodMk hb).comp computableInPolyTime_sumWtBits).prodMk hcapBits).comp
      computableInPolyTime_bitsLe).of_eq fun q ↦ by
      dsimp only [Function.comp_apply]
      rw [bitsLe_eq_decide, natOfBits_encodeBinaryNat, natOfBits_encodeBinaryNat]
  have hPosSum := computableInPolyTime_quadPartSumBits Int.toNat extractPosPartBits
    computableInPolyTime_extractPosPartBits extractPosPartBits_eq
    fun z ↦ by rw [encodeZigZagInt_def]; split_ifs <;> omega
  have hNegSum := computableInPolyTime_quadPartSumBits (fun z ↦ (-z).toNat) extractNegPartBits
    computableInPolyTime_extractNegPartBits extractNegPartBits_eq
    fun z ↦ by rw [encodeZigZagInt_def]; split_ifs <;> omega
  have hPosInc := ((hws.prodMk hqFlat).prodMk hxInc).comp hPosSum
  have hNegInc := ((hws.prodMk hqFlat).prodMk hxInc).comp hNegSum
  have hPosB := ((hws.prodMk hqFlat).prodMk hb).comp hPosSum
  have hNegB := ((hws.prodMk hqFlat).prodMk hb).comp hNegSum
  have hLHS := (hPosInc.prodMk hNegB).comp computableInPolyTime_addBits
  have hRHS := (hPosB.prodMk hNegInc).comp computableInPolyTime_addBits
  have h9 : ComputableInPolyTime enc encodeBool (fun q ↦
      decide (quadPartSum q.1.2.1 q.1.1.1.length q.1.2.2 Int.toNat +
        quadPartSum q.1.2.1 q.1.1.1.length q.2 (fun z ↦ (-z).toNat) <
        quadPartSum q.1.2.1 q.1.1.1.length q.2 Int.toNat +
        quadPartSum q.1.2.1 q.1.1.1.length q.1.2.2 (fun z ↦ (-z).toNat))) :=
    ((hLHS.prodMk hRHS).comp computableInPolyTime_bitsLt).of_eq fun q ↦ by
      dsimp only [Function.comp_apply]
      simp only [natOfBits_encodeBinaryNat, bitsLt_eq_decide]
  have hAll := ((((((h2.and h3).and h4).and h5).and h6).and h7).and h8).and h9
  refine reencode_in hAll fun q ↦ ?_
  dsimp only [enc, encInst, eid]
  simp only [encodeProdList_def, encodeQKPImprovementRaw_def, id_eq]

private lemma qkpImprovementRawLanguage_mem_iff_verifier
    (p : (List ℕ × ℕ) × (List ℤ × List Bool)) :
    p ∈ qkpImprovementRawLanguage ↔
      ∃ b : List Bool,
        b.length ≤ (encodeQKPImprovementRaw p).length ∧ qkpVerifier p b = true := by
  rw [qkpImprovementRawLanguage_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hwpos, hcap, hqlen, hxlen, hxwt, b, hblen, hbwt, hbobj⟩
    have hlen : b.length ≤ (encodeQKPImprovementRaw p).length := by
      rw [hblen, encodeQKPImprovementRaw_def, length_encodeProdList, length_encodeProdList]
      exact (length_le_length_encodeBinaryNatList p.1.1).trans (by omega)
    refine ⟨b, hlen, ?_⟩
    simp only [qkpVerifier, Bool.and_eq_true, decide_eq_true_eq]
    have hxwt' : sumWt p.1.1 p.2.2 ≤ p.1.2 := by rw [sumWt_eq_sum_fin]; exact hxwt
    have hbwt' : sumWt p.1.1 b ≤ p.1.2 := by rw [sumWt_eq_sum_fin]; exact hbwt
    have hq1 := quadPartSum_diff_eq p.2.1 p.1.1.length p.2.2
    have hq2 := quadPartSum_diff_eq p.2.1 p.1.1.length b
    exact ⟨⟨⟨⟨⟨⟨⟨hwpos, hcap⟩, hqlen⟩, hxlen⟩, hblen⟩, hxwt'⟩, hbwt'⟩, by omega⟩
  · rintro ⟨b, _, hV⟩
    simp only [qkpVerifier, Bool.and_eq_true, decide_eq_true_eq] at hV
    rcases hV with ⟨⟨⟨⟨⟨⟨⟨hwpos, hcap⟩, hqlen⟩, hxlen⟩, hblen⟩, hxwt'⟩, hbwt'⟩, hobj'⟩
    have hxwt :
        (∑ i : Fin p.1.1.length, if p.2.2.getD i.1 false then p.1.1[i] else 0) ≤ p.1.2 := by
      rw [← sumWt_eq_sum_fin]; exact hxwt'
    have hbwt :
        (∑ i : Fin p.1.1.length, if b.getD i.1 false then p.1.1[i] else 0) ≤ p.1.2 := by
      rw [← sumWt_eq_sum_fin]; exact hbwt'
    have hq1 := quadPartSum_diff_eq p.2.1 p.1.1.length p.2.2
    have hq2 := quadPartSum_diff_eq p.2.1 p.1.1.length b
    exact ⟨hwpos, hcap, hqlen, hxlen, hxwt, b, hblen, hbwt, by omega⟩

/-- **Theorem 1 (Section 4.2, Appendix A.3)**:
QKP incumbent improvement with integer objective coefficients and strictly positive integer
weights belongs unconditionally to $\mathrm{NP}$
(`InNP encodeQKPImprovementRaw qkpImprovementRawLanguage`). -/
theorem qkpImprovementRawLanguage_inNP :
    InNP encodeQKPImprovementRaw qkpImprovementRawLanguage := by
  refine inNP_iff.mpr ⟨Polynomial.X, fun q ↦ qkpVerifier q.1 q.2,
    computableInPolyTime_qkpVerifier, fun p ↦ ?_⟩
  simpa only [Polynomial.eval_X] using qkpImprovementRawLanguage_mem_iff_verifier p

/-- **Theorem 1 (Section 4.2, Appendix A.3)**:
QKP incumbent improvement with integer objective coefficients and strictly positive integer
weights is unconditionally $\mathrm{NP}$-complete
(`IsNPComplete encodeQKPImprovementRaw qkpImprovementRawLanguage`). -/
theorem qkpImprovementRawLanguage_isNPComplete :
    IsNPComplete encodeQKPImprovementRaw qkpImprovementRawLanguage :=
  isNPComplete_iff.mpr ⟨qkpImprovementRawLanguage_inNP, qkpImprovementRawLanguage_isNPHard⟩

end NPCompleteness

end Papers.arxiv_2610_02528
