module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riley Brown, Istvan Miklos,
   "Fixed-Parameter Tractability of $t$-Uniform Hypergraphicality", arXiv:2606.08523 (v1),
   https://arxiv.org/abs/2606.08523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.BoxEqualityILP.Defs
public import PaperLib.Optimization.IntegerProgramming.HalfspaceSystem
public import Papers.arxiv_2606_08523.IntegerProgram

import PaperLib.Computability.Complexity.BinaryArith.Basic
import PaperLib.Computability.Complexity.BinaryArith.PolyTime
import PaperLib.Computability.Complexity.BinaryArithmeticExt
import PaperLib.Computability.Complexity.BinaryNat
import PaperLib.Computability.Complexity.DelimitedList
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Computability.Primrec.Basic
import Papers.arxiv_2606_08523.CapacityBounds

/-!
# Parameterized Turing Machine Reduction to Fixed-Dimension Integer Programming

This module constructs explicit multi-stack Turing machines (`Turing.FinTM2`) proving that both
`hypergraphIP` and `hypergraphBoxILP` from compressed $t$-uniform hypergraphicality instances to
integer linear feasibility systems are fixed-parameter tractable parameterized by
`hypergraphicalityParam q = Nat.pair k t`:

1. **Stage 1 (`stage1`, `computableInFPTTime_stage1`)**: decodes the uniformity `t` and class count
   `k` into unary and expands the base-`(t + 1)` search bound `(t + 1) ^ k` in FPT time under
   standard Lean axioms.
2. **Stage 2 (`stage2ToIntListBits`, `stage2ToBoxILPBits`)**: computes valid type codes
   `validTypeCodes k t`, coordinates `typeCodeDigit t c i`, and type capacities
   `hypergraphCodeCapacity t classes c` in polynomial time on the Stage-1 output, producing
   `Optimization.encodeIntHalfspaceProblem (hypergraphIP q)` and
   `Optimization.encodeBoxEqualityILP (hypergraphBoxILP q)`.
3. **FPT many-one reductions**: proves `computableInFPTTime_hypergraphIP`,
   `fptReducible_compressedHypergraphicality`, `computableInFPTTime_hypergraphBoxILP`, and
   `fptReducible_compressedHypergraphicality_boxILP` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_08523.computableInFPTTime_hypergraphIP`
- `Papers.arxiv_2606_08523.fptReducible_compressedHypergraphicality`
- `Papers.arxiv_2606_08523.computableInFPTTime_hypergraphBoxILP`
- `Papers.arxiv_2606_08523.fptReducible_compressedHypergraphicality_boxILP`

## Source correspondence

- `sn-article.tex` (`arXiv:2606.08523v1`, Section 3,
  lines 492–506): algorithmic construction of the fixed-dimension integer linear feasibility system
  from the compressed input `(t, [(δ₁, n₁), ..., (δₖ, nₖ)])`.
-/

public section

namespace Papers.arxiv_2606_08523

open Computability Finset Turing

/-! ### Stage 1: FPT Parameter Expansion -/

private abbrev StageMid := List ℕ × (ℕ × ℕ)

private def encMid : StageMid → List (Bool ⊕ (Unit ⊕ Unit)) :=
  encodeProdList encodeBinaryNatList (encodeProdList unaryUnit unaryUnit)

private def stage1 (q : ℕ × List (ℕ × ℕ)) : StageMid :=
  (q.1 :: flattenCompressedPairs q.2, (q.1, (q.1 + 1) ^ q.2.length))

private lemma computableInFPTTime_stage1 :
    ComputableInFPTTime encodeHypergraphicalityInst encMid hypergraphicalityParam stage1 := by
  have hdsP : ComputableInPolyTime encodeHypergraphicalityInst encodeBinaryNatList
      (fun q : ℕ × List (ℕ × ℕ) ↦ q.1 :: flattenCompressedPairs q.2) :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun q ↦
      (encodeHypergraphicalityInst_def q).symm
  have hds : ComputableInFPTTime encodeHypergraphicalityInst encodeBinaryNatList
      hypergraphicalityParam (fun q ↦ q.1 :: flattenCompressedPairs q.2) :=
    hdsP.computableInFPTTime
  have htBin : ComputableInPolyTime encodeHypergraphicalityInst encodeBinaryNat Prod.fst :=
    ((hdsP.prodMk (computableInPolyTime_const _ unaryUnit 0)).comp
      computableInPolyTime_getD_binaryNatList).of_eq fun _ ↦ rfl
  have htUnary : ComputableInFPTTime encodeHypergraphicalityInst unaryUnit
      hypergraphicalityParam Prod.fst :=
    htBin.computableInFPTTime.comp computableInFPTTime_unary_of_binaryNat
      ⟨fun z ↦ (Nat.unpair z).2, Computable.snd.comp Primrec.unpair.to_comp,
        fun q ↦ by simp [hypergraphicalityParam_apply, Nat.unpair_pair]⟩
  have hkP : ComputableInPolyTime encodeHypergraphicalityInst unaryUnit
      (fun q : ℕ × List (ℕ × ℕ) ↦ q.2.length) :=
    (((hdsP.comp computableInPolyTime_length_binaryNatList).prodMk
      (computableInPolyTime_const _ unaryUnit 2)).comp computableInPolyTime_div_unary).of_eq
      fun q ↦ by
        dsimp only [Function.comp_apply]
        rw [List.length_cons, length_flattenCompressedPairs]
        omega
  have hkUnary : ComputableInFPTTime encodeHypergraphicalityInst unaryUnit
      hypergraphicalityParam (fun q ↦ q.2.length) :=
    hkP.computableInFPTTime
  have hpow : ComputableInFPTTime encodeHypergraphicalityInst unaryUnit
      hypergraphicalityParam (fun q ↦ (q.1 + 1) ^ q.2.length) :=
    (hkUnary.prodMk htUnary).comp computableInFPTTime_pow_unary
      ⟨id, Computable.id,
        fun q ↦ by rw [hypergraphicalityParam_apply, numDegreeClasses_apply]; exact le_rfl⟩
  exact hds.prodMk (htUnary.prodMk hpow)

/-! ### Stage 2: Polynomial-Time Construction of `encodeBinaryIntList (hypergraphIP q).toIntList` -/

private lemma getD_flattenCompressedPairs_even (classes : List (ℕ × ℕ)) (r : ℕ)
    (hr : r < classes.length) :
    (flattenCompressedPairs classes).getD (2 * r) 0 = (classes[r]).1 := by
  induction classes generalizing r with
  | nil => cases hr
  | cons p cs ih =>
    cases r with
    | zero => rw [flattenCompressedPairs_cons]; rfl
    | succ r' =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hr
      rw [flattenCompressedPairs_cons, show 2 * (r' + 1) = (2 * r') + 2 by omega]
      exact ih r' hr

private lemma getD_flattenCompressedPairs_odd (classes : List (ℕ × ℕ)) (r : ℕ)
    (hr : r < classes.length) :
    (flattenCompressedPairs classes).getD (2 * r + 1) 0 = (classes[r]).2 := by
  induction classes generalizing r with
  | nil => cases hr
  | cons p cs ih =>
    cases r with
    | zero => rw [flattenCompressedPairs_cons]; rfl
    | succ r' =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hr
      rw [flattenCompressedPairs_cons, show 2 * (r' + 1) + 1 = (2 * r' + 1) + 2 by omega]
      exact ih r' hr

private lemma length_flatMap_replicate_true {α : Type*} (xs : List α) (f : α → ℕ) :
    (xs.flatMap fun x ↦ List.replicate (f x) true).length = (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih]

private lemma filter_range_index_formula (B : ℕ) (P : ℕ → Bool) (j : ℕ)
    (hj : j < ((List.range B).filter P).length) :
    ((List.range B).filter fun p ↦
      (List.range B).any fun c ↦
        P c && decide (((List.range c).filter P).length = j) && decide (p < c)).length =
      ((List.range B).filter P)[j] := by
  let L := (List.range B).filter P
  let cj := L[j]
  have hcj_mem : cj ∈ L := List.getElem_mem hj
  have hcj_lt : cj < B := List.mem_range.mp (List.mem_of_mem_filter hcj_mem)
  have hcj_P : P cj = true := List.of_mem_filter hcj_mem
  have hsplit : ∀ c ≤ B, (List.range B).filter P =
      (List.range c).filter P ++ ((List.range (B - c)).map (c + ·)).filter P := by
    intro c hc
    have hr : List.range B = List.range c ++ (List.range (B - c)).map (c + ·) := by
      have hB : c + (B - c) = B := by omega
      simpa [hB] using (List.range_add (n := c) (m := B - c))
    rw [hr, List.filter_append]
  have hbefore_unique : ∀ c < B, P c = true →
      (((List.range c).filter P).length = j ↔ c = cj) := by
    intro c hcB hPc
    have hc_mem : c ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr hcB, hPc⟩
    rcases List.getElem_of_mem hc_mem with ⟨idx, _, hc_eq⟩
    have hnodup : L.Nodup := List.Nodup.filter _ List.nodup_range
    have hlen_c : ((List.range c).filter P).length = idx := by
      have hsp := hsplit c hcB.le
      have hpos : B - c = (B - c - 1) + 1 := by omega
      have hhead : ∃ as, ((List.range (B - c)).map (c + ·)).filter P = c :: as := by
        rw [hpos, List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.filter_cons_of_pos hPc]
        exact ⟨_, rfl⟩
      rcases hhead with ⟨as, has⟩
      have hidx_lt : ((List.range c).filter P).length < L.length := by
        change ((List.range c).filter P).length < ((List.range B).filter P).length
        rw [hsp, has, List.length_append, List.length_cons]
        omega
      have hget : L[((List.range c).filter P).length]'hidx_lt = c := by
        change ((List.range B).filter P)[((List.range c).filter P).length]'_ = c
        simp only [hsp, has, List.getElem_append_right le_rfl, Nat.sub_self,
          List.getElem_cons_zero]
      have heq_elem : L[((List.range c).filter P).length]'hidx_lt = L[idx] :=
        hget.trans hc_eq.symm
      exact (hnodup.getElem_inj_iff).mp heq_elem
    rw [hlen_c]
    constructor
    · rintro rfl
      exact hc_eq.symm
    · intro hce
      have h1 : L[idx] = L[j] := hc_eq.trans hce
      exact (hnodup.getElem_inj_iff).mp h1
  have hpred : (fun p ↦ (List.range B).any fun c ↦
      P c && decide (((List.range c).filter P).length = j) && decide (p < c)) =
      (fun p ↦ decide (p < cj)) := by
    funext p
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨c, hcB, ⟨hPc, hlen⟩, hpc⟩
      obtain rfl := (hbefore_unique c hcB hPc).mp hlen
      exact hpc
    · intro hpc
      exact ⟨cj, hcj_lt, ⟨hcj_P, (hbefore_unique cj hcj_lt hcj_P).mpr rfl⟩, hpc⟩
  rw [hpred]
  have hcount : ∀ n m, m ≤ n → ((List.range n).filter (fun p ↦ decide (p < m))).length = m := by
    intro n
    induction n with
    | zero =>
      intro m hm
      simp [show m = 0 by omega]
    | succ n ih =>
      intro m hm
      by_cases hmn : m ≤ n
      · rw [List.range_succ, List.filter_append, List.length_append, ih m hmn]
        simp [show ¬ n < m by omega]
      · obtain rfl : m = n + 1 := by omega
        rw [List.filter_eq_self.mpr fun p hp ↦ by simp [List.mem_range.mp hp], List.length_range]
  exact hcount B cj hcj_lt.le

private lemma lt_two_pow_length_encodeBinaryNat' (n : ℕ) :
    n < 2 ^ (encodeBinaryNat n).length := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hlog : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have hpos : 0 < (encodeBinaryNat n).length := by
      rw [List.length_pos_iff_ne_nil]
      intro hnil
      exact hn0 (encodeBinaryNat_injective (hnil.trans encodeBinaryNat_zero.symm))
    by_contra hge
    push Not at hge
    have hlog_ge : (encodeBinaryNat n).length ≤ Nat.log 2 n :=
      Nat.le_log_of_pow_le (by decide : 1 < 2) hge
    have hlen_le : (encodeBinaryNat n).length ≤ Nat.log 2 n + 1 := length_encodeBinaryNat_le n
    -- Wait: encodeBinaryNat n = Nat.bits n has exact length Nat.log 2 n + 1 for n > 0!
    have hbits_len : (encodeBinaryNat n).length = Nat.size n := by
      rw [encodeBinaryNat_def, Nat.size_eq_bits_len]
    have hsize : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
    have hlt_size : n < 2 ^ Nat.size n := Nat.lt_size_self n
    rw [← hbits_len] at hlt_size
    omega

private lemma length_encodeBinaryNat_getD_le (ds : List ℕ) (idx : ℕ) :
    (encodeBinaryNat (ds.getD idx 0)).length ≤ (encodeBinaryNatList ds).length := by
  induction ds generalizing idx with
  | nil => simp
  | cons d ds ih =>
    cases idx with
    | zero =>
      simp only [List.getD_cons_zero, length_encodeBinaryNatList_cons]
      omega
    | succ idx' =>
      have h := ih idx'
      simp only [List.getD_cons_succ, length_encodeBinaryNatList_cons]
      omega

private def divStepUnary (p : (((StageMid × ℕ) × ℕ) × ℕ) × List Bool) : List Bool :=
  List.replicate (p.2.length / (p.1.1.1.1.2.1 + 1)) true

private def clampedDigit (w : StageMid) (c i : ℕ) : ℕ :=
  (iterUnary divStepUnary (fun q ↦ List.replicate (min q.1.2 q.1.1.2.2) true)
    ((w, c), i) i).length % (w.2.1 + 1)

private lemma clampedDigit_eq_typeCodeDigit (w : StageMid) {c : ℕ} (hc : c ≤ w.2.2) (i : ℕ) :
    clampedDigit w c i = typeCodeDigit w.2.1 c i := by
  have hiter : ∀ m,
      iterUnary divStepUnary (fun q ↦ List.replicate (min q.1.2 q.1.1.2.2) true) ((w, c), i) m =
        List.replicate (c / (w.2.1 + 1) ^ m) true := by
    intro m
    induction m with
    | zero => simp [Nat.min_eq_left hc]
    | succ m ih =>
      rw [iterUnary_succ, ih]
      simp [divStepUnary, pow_succ, Nat.div_div_eq_div_mul]
  unfold clampedDigit
  rw [hiter i, List.length_replicate, typeCodeDigit_def]

private lemma clampedDigit_le (w : StageMid) (c i : ℕ) : clampedDigit w c i ≤ w.2.1 := by
  unfold clampedDigit
  exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos w.2.1))

private def stage2DigitSum (w : StageMid) (c : ℕ) : ℕ :=
  ((List.range (w.1.length / 2)).flatMap fun i ↦ List.replicate (clampedDigit w c i) true).length

private lemma stage2DigitSum_eq (w : StageMid) {c : ℕ} (hc : c ≤ w.2.2) :
    stage2DigitSum w c = typeCodeDigitSum (w.1.length / 2) w.2.1 c := by
  unfold stage2DigitSum
  rw [length_flatMap_replicate_true, typeCodeDigitSum_def]
  congr 1
  exact List.map_congr_left fun i _ ↦ clampedDigit_eq_typeCodeDigit w hc i

private def stage2IsValid (w : StageMid) (c : ℕ) : Bool :=
  decide (stage2DigitSum w c = w.2.1)

private lemma filter_stage2IsValid_eq_validTypeCodes (q : ℕ × List (ℕ × ℕ)) :
    (List.range (stage1 q).2.2).filter (stage2IsValid (stage1 q)) =
      validTypeCodes q.2.length q.1 := by
  have hk : (stage1 q).1.length / 2 = q.2.length := by
    dsimp [stage1]
    rw [length_flattenCompressedPairs]
    omega
  rw [validTypeCodes_def]
  refine List.filter_congr fun c hc ↦ ?_
  have hle : c ≤ (stage1 q).2.2 := (List.mem_range.mp hc).le
  unfold stage2IsValid
  rw [stage2DigitSum_eq (stage1 q) hle, hk]
  rfl

private def stage2NumValid (w : StageMid) : ℕ :=
  ((List.range w.2.2).filter (stage2IsValid w)).length

private def stage2CodeAt (w : StageMid) (j : ℕ) : ℕ :=
  ((List.range w.2.2).filter fun p ↦
    (List.range w.2.2).any fun c ↦
      stage2IsValid w c &&
        decide (((List.range (min c w.2.2)).filter (stage2IsValid w)).length = j) &&
        decide (p < c)).length

private lemma stage2CodeAt_eq_getElem (q : ℕ × List (ℕ × ℕ))
    (j : Fin (validTypeCodes q.2.length q.1).length) :
    stage2CodeAt (stage1 q) j.1 = (validTypeCodes q.2.length q.1)[j] := by
  let w := stage1 q
  have hflt : (List.range w.2.2).filter (stage2IsValid w) = validTypeCodes q.2.length q.1 :=
    filter_stage2IsValid_eq_validTypeCodes q
  have hj : j.1 < ((List.range w.2.2).filter (stage2IsValid w)).length := by
    rw [hflt]
    exact j.2
  have hmin : (fun p ↦ (List.range w.2.2).any fun c ↦
      stage2IsValid w c &&
        decide (((List.range (min c w.2.2)).filter (stage2IsValid w)).length = j.1) &&
        decide (p < c)) =
      (fun p ↦ (List.range w.2.2).any fun c ↦
        stage2IsValid w c &&
          decide (((List.range c).filter (stage2IsValid w)).length = j.1) &&
          decide (p < c)) := by
    funext p
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨c, hc, ⟨hvc, hlen⟩, hpc⟩
      rw [Nat.min_eq_left hc.le] at hlen
      exact ⟨c, hc, ⟨hvc, hlen⟩, hpc⟩
    · rintro ⟨c, hc, ⟨hvc, hlen⟩, hpc⟩
      refine ⟨c, hc, ⟨hvc, ?_⟩, hpc⟩
      rwa [Nat.min_eq_left hc.le]
  unfold stage2CodeAt
  change ((List.range w.2.2).filter _).length = _
  rw [hmin, filter_range_index_formula w.2.2 (stage2IsValid w) j.1 hj]
  simp only [hflt]
  rfl

private def capStep (w : StageMid) (c s : ℕ) (acc : ℕ) : ℕ :=
  acc * (w.1.getD (2 * s + 2) 0).choose (clampedDigit w c s)

private def stage2CapIter (p : (StageMid × ℕ) × ℕ) (r : ℕ) : ℕ :=
  Nat.rec 1 (fun s acc ↦ capStep p.1.1 p.1.2 s acc) r

private def stage2ToIntListBits (w : StageMid) : List Bool :=
  let k := w.1.length / 2
  let n := stage2NumValid w
  let hdr := encodeBinaryIntList [((2 * k + 2 * n : ℕ) : ℤ), (n : ℤ)]
  let blk1 := (List.range k).flatMap fun i ↦
    encodeBinaryIntList [(((w.1.getD (2 * i + 2) 0) * (w.1.getD (2 * i + 1) 0) : ℕ) : ℤ)] ++
      (List.range n).flatMap fun j ↦
        encodeBinaryIntList [((clampedDigit w (stage2CodeAt w j) i : ℕ) : ℤ)]
  let blk2 := (List.range k).flatMap fun i ↦
    encodeBinaryIntList [-(((w.1.getD (2 * i + 2) 0) * (w.1.getD (2 * i + 1) 0) : ℕ) : ℤ)] ++
      (List.range n).flatMap fun j ↦
        encodeBinaryIntList [-((clampedDigit w (stage2CodeAt w j) i : ℕ) : ℤ)]
  let blk3 := (List.range n).flatMap fun m ↦
    encodeBinaryIntList [0] ++
      (List.range n).flatMap fun j ↦
        encodeBinaryIntList [if decide (j = m) then (-1 : ℤ) else 0]
  let blk4 := (List.range n).flatMap fun m ↦
    encodeBinaryIntList [((stage2CapIter ((w, stage2CodeAt w m), k) k : ℕ) : ℤ)] ++
      (List.range n).flatMap fun j ↦
        encodeBinaryIntList [if decide (j = m) then (1 : ℤ) else 0]
  hdr ++ blk1 ++ blk2 ++ blk3 ++ blk4

private def stage2ToBoxILPBits (w : StageMid) : List Bool :=
  let k := w.1.length / 2
  let n := stage2NumValid w
  let hdr := encodeBinaryIntList [(k : ℤ), (n : ℤ)]
  let blk1 := (List.range k).flatMap fun i ↦
    encodeBinaryIntList [(((w.1.getD (2 * i + 2) 0) * (w.1.getD (2 * i + 1) 0) : ℕ) : ℤ)] ++
      (List.range n).flatMap fun j ↦
        encodeBinaryIntList [((clampedDigit w (stage2CodeAt w j) i : ℕ) : ℤ)]
  let blkLb := (List.range n).flatMap fun _ ↦ encodeBinaryIntList [0]
  let blkUb := (List.range n).flatMap fun m ↦
    encodeBinaryIntList [((stage2CapIter ((w, stage2CodeAt w m), k) k : ℕ) : ℤ)]
  hdr ++ blk1 ++ blkLb ++ blkUb

private lemma flatMap_range_encodeBinaryIntList {m : ℕ} (g : Fin m → List ℤ) :
    ((List.finRange m).flatMap g) =
      (List.range m).flatMap (fun i ↦ if hi : i < m then g ⟨i, hi⟩ else []) := by
  have hrange : List.range m = (List.finRange m).map Fin.val := by
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    simp
  rw [hrange, List.flatMap_map]
  refine List.flatMap_congr fun i _ ↦ ?_
  rw [dite_eq_left i.2]

private lemma encodeBinaryIntList_flatMap_range (m : ℕ) (f : ℕ → List ℤ) :
    encodeBinaryIntList ((List.range m).flatMap f) =
      (List.range m).flatMap (fun i ↦ encodeBinaryIntList (f i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, encodeBinaryIntList_append, ih]
    simp

private lemma stage2ToIntListBits_stage1_eq (q : ℕ × List (ℕ × ℕ)) :
    stage2ToIntListBits (stage1 q) = Optimization.encodeIntHalfspaceProblem (hypergraphIP q) := by
  let w := stage1 q
  let t := q.1
  let classes := q.2
  let k := classes.length
  let codes := validTypeCodes k t
  let n := codes.length
  have hk : w.1.length / 2 = k := by
    dsimp [w, stage1, k, classes]
    rw [length_flattenCompressedPairs]
    omega
  have hn : stage2NumValid w = n := by
    unfold stage2NumValid
    rw [filter_stage2IsValid_eq_validTypeCodes q]
  have hget1 : ∀ i : Fin k, w.1.getD (2 * i.1 + 1) 0 = (classes[i]).1 := by
    intro i
    dsimp [w, stage1]
    rw [show 2 * i.1 + 1 = (2 * i.1) + 1 from rfl, List.getD_cons_succ]
    exact getD_flattenCompressedPairs_even classes i.1 i.2
  have hget2 : ∀ i : Fin k, w.1.getD (2 * i.1 + 2) 0 = (classes[i]).2 := by
    intro i
    dsimp [w, stage1]
    rw [show 2 * i.1 + 2 = (2 * i.1 + 1) + 1 by omega, List.getD_cons_succ]
    exact getD_flattenCompressedPairs_odd classes i.1 i.2
  have hcode_lt : ∀ j : Fin n, codes[j] ≤ w.2.2 := by
    intro j
    have hmem : codes[j] ∈ validTypeCodes k t := List.getElem_mem j.2
    exact (mem_validTypeCodes_iff.mp hmem).1.le
  have hcap_eq : ∀ m : Fin n,
      stage2CapIter ((w, stage2CodeAt w m.1), k) k = hypergraphCodeCapacity t classes codes[m] := by
    intro m
    rw [stage2CodeAt_eq_getElem q m]
    have hrec : ∀ r (hr : r ≤ classes.length),
        stage2CapIter ((w, codes[m]), k) r =
          ∏ i : Fin r,
            (classes[i.1]'(i.isLt.trans_le hr)).2.choose (typeCodeDigit t codes[m] i.1) := by
      intro r hr
      induction r with
      | zero => simp [stage2CapIter]
      | succ r ih =>
        rw [Fin.prod_univ_castSucc]
        change capStep w codes[m] r (stage2CapIter ((w, codes[m]), k) r) = _
        rw [ih (Nat.le_of_succ_le hr)]
        unfold capStep
        have hr_lt : r < classes.length := hr
        have hg2 := hget2 ⟨r, hr_lt⟩
        have hdig := clampedDigit_eq_typeCodeDigit w (hcode_lt m) r
        rw [hg2, hdig]
        rfl
    have hcap_fin := hrec k le_rfl
    have hprod_eq :
        (∏ i : Fin k,
          (classes[i.1]'(i.isLt.trans_le (le_refl classes.length))).2.choose
            (typeCodeDigit t codes[m] i.1)) =
          hypergraphCodeCapacity t classes codes[m] := by
      rw [hypergraphCodeCapacity_def]
      rfl
    exact hcap_fin.trans hprod_eq
  rw [Optimization.encodeIntHalfspaceProblem_def, hypergraphIP_toIntList q]
  have hhead :
      ((2 * k + 2 * n : ℕ) : ℤ) :: (n : ℤ) ::
        (((List.finRange k).flatMap fun i ↦
            ((classes[i]).2 : ℤ) * ((classes[i]).1 : ℤ) ::
              (List.finRange n).map fun j ↦ (typeCodeDigit t codes[j] i.1 : ℤ)) ++
          ((List.finRange k).flatMap fun i ↦
            (-(((classes[i]).2 : ℤ) * ((classes[i]).1 : ℤ))) ::
              (List.finRange n).map fun j ↦ -(typeCodeDigit t codes[j] i.1 : ℤ)) ++
          ((List.finRange n).flatMap fun m ↦
            (0 : ℤ) :: (List.finRange n).map fun j ↦ if j = m then (-1 : ℤ) else 0) ++
          ((List.finRange n).flatMap fun m ↦
            (hypergraphCodeCapacity t classes codes[m] : ℤ) ::
              (List.finRange n).map fun j ↦ if j = m then (1 : ℤ) else 0)) =
      [((2 * k + 2 * n : ℕ) : ℤ), (n : ℤ)] ++
        ((List.finRange k).flatMap fun i ↦
          ((classes[i]).2 : ℤ) * ((classes[i]).1 : ℤ) ::
            (List.finRange n).map fun j ↦ (typeCodeDigit t codes[j] i.1 : ℤ)) ++
        ((List.finRange k).flatMap fun i ↦
          (-(((classes[i]).2 : ℤ) * ((classes[i]).1 : ℤ))) ::
            (List.finRange n).map fun j ↦ -(typeCodeDigit t codes[j] i.1 : ℤ)) ++
        ((List.finRange n).flatMap fun m ↦
          (0 : ℤ) :: (List.finRange n).map fun j ↦ if j = m then (-1 : ℤ) else 0) ++
        ((List.finRange n).flatMap fun m ↦
          (hypergraphCodeCapacity t classes codes[m] : ℤ) ::
            (List.finRange n).map fun j ↦ if j = m then (1 : ℤ) else 0) := by
    simp [List.append_assoc]
  rw [hhead, encodeBinaryIntList_append, encodeBinaryIntList_append, encodeBinaryIntList_append,
    encodeBinaryIntList_append]
  unfold stage2ToIntListBits
  dsimp only [w]
  rw [hk, hn]
  have hmap_finRange : ∀ {m : ℕ} (g : Fin m → ℤ),
      encodeBinaryIntList ((List.finRange m).map g) =
        (List.range m).flatMap fun j ↦
          if hj : j < m then encodeBinaryIntList [g ⟨j, hj⟩] else [] := by
    intro m g
    have heq : (List.finRange m).map g = (List.finRange m).flatMap (fun j ↦ [g j]) := by
      induction List.finRange m with
      | nil => rfl
      | cons a as ih => simp [ih]
    rw [heq, flatMap_range_encodeBinaryIntList, encodeBinaryIntList_flatMap_range]
    refine List.flatMap_congr fun j hj ↦ ?_
    rw [dite_eq_left (List.mem_range.mp hj), dite_eq_left (List.mem_range.mp hj)]
  have hcons : ∀ (a : ℤ) (xs : List ℤ),
      encodeBinaryIntList (a :: xs) = encodeBinaryIntList [a] ++ encodeBinaryIntList xs :=
    fun a xs ↦ by
      rw [show a :: xs = [a] ++ xs from rfl, encodeBinaryIntList_append]
  congr 4
  · rw [flatMap_range_encodeBinaryIntList, encodeBinaryIntList_flatMap_range]
    refine List.flatMap_congr fun i hi ↦ ?_
    have hi_lt : i < k := List.mem_range.mp hi
    rw [dite_eq_left hi_lt]
    conv_rhs => rw [hcons, hmap_finRange]
    congr 1
    · rw [hget2 ⟨i, hi_lt⟩, hget1 ⟨i, hi_lt⟩, Nat.cast_mul]
    · refine List.flatMap_congr fun j hj ↦ ?_
      have hj_lt : j < n := List.mem_range.mp hj
      rw [dite_eq_left hj_lt, stage2CodeAt_eq_getElem q ⟨j, hj_lt⟩,
        clampedDigit_eq_typeCodeDigit w (hcode_lt ⟨j, hj_lt⟩) i]
      rfl
  · rw [flatMap_range_encodeBinaryIntList, encodeBinaryIntList_flatMap_range]
    refine List.flatMap_congr fun i hi ↦ ?_
    have hi_lt : i < k := List.mem_range.mp hi
    rw [dite_eq_left hi_lt]
    conv_rhs => rw [hcons, hmap_finRange]
    congr 1
    · rw [hget2 ⟨i, hi_lt⟩, hget1 ⟨i, hi_lt⟩, Nat.cast_mul]
    · refine List.flatMap_congr fun j hj ↦ ?_
      have hj_lt : j < n := List.mem_range.mp hj
      rw [dite_eq_left hj_lt, stage2CodeAt_eq_getElem q ⟨j, hj_lt⟩,
        clampedDigit_eq_typeCodeDigit w (hcode_lt ⟨j, hj_lt⟩) i]
      rfl
  · rw [flatMap_range_encodeBinaryIntList, encodeBinaryIntList_flatMap_range]
    refine List.flatMap_congr fun m hm ↦ ?_
    have hm_lt : m < n := List.mem_range.mp hm
    rw [dite_eq_left hm_lt]
    conv_rhs => rw [hcons, hmap_finRange]
    congr 1
    refine List.flatMap_congr fun j hj ↦ ?_
    have hj_lt : j < n := List.mem_range.mp hj
    rw [dite_eq_left hj_lt]
    by_cases hjm : j = m
    · subst hjm; simp
    · have hfin : (⟨j, hj_lt⟩ : Fin n) ≠ ⟨m, hm_lt⟩ := fun h ↦ hjm (congrArg Fin.val h)
      simp [hjm, hfin]
  · rw [flatMap_range_encodeBinaryIntList, encodeBinaryIntList_flatMap_range]
    refine List.flatMap_congr fun m hm ↦ ?_
    have hm_lt : m < n := List.mem_range.mp hm
    rw [dite_eq_left hm_lt]
    conv_rhs => rw [hcons, hmap_finRange]
    congr 1
    · rw [hcap_eq ⟨m, hm_lt⟩]
    · refine List.flatMap_congr fun j hj ↦ ?_
      have hj_lt : j < n := List.mem_range.mp hj
      rw [dite_eq_left hj_lt]
      by_cases hjm : j = m
      · subst hjm; simp
      · have hfin : (⟨j, hj_lt⟩ : Fin n) ≠ ⟨m, hm_lt⟩ := fun h ↦ hjm (congrArg Fin.val h)
        simp [hjm, hfin]

private lemma stage2ToBoxILPBits_stage1_eq (q : ℕ × List (ℕ × ℕ)) :
    stage2ToBoxILPBits (stage1 q) = Optimization.encodeBoxEqualityILP (hypergraphBoxILP q) := by
  let w := stage1 q
  let t := q.1
  let classes := q.2
  let k := classes.length
  let codes := validTypeCodes k t
  let n := codes.length
  have hk : w.1.length / 2 = k := by
    dsimp [w, stage1, k, classes]
    rw [length_flattenCompressedPairs]
    omega
  have hn : stage2NumValid w = n := by
    unfold stage2NumValid
    rw [filter_stage2IsValid_eq_validTypeCodes q]
  have hget1 : ∀ i : Fin k, w.1.getD (2 * i.1 + 1) 0 = (classes[i]).1 := by
    intro i
    dsimp [w, stage1]
    rw [show 2 * i.1 + 1 = (2 * i.1) + 1 from rfl, List.getD_cons_succ]
    exact getD_flattenCompressedPairs_even classes i.1 i.2
  have hget2 : ∀ i : Fin k, w.1.getD (2 * i.1 + 2) 0 = (classes[i]).2 := by
    intro i
    dsimp [w, stage1]
    rw [show 2 * i.1 + 2 = (2 * i.1 + 1) + 1 by omega, List.getD_cons_succ]
    exact getD_flattenCompressedPairs_odd classes i.1 i.2
  have hcode_lt : ∀ j : Fin n, codes[j] ≤ w.2.2 := by
    intro j
    have hmem : codes[j] ∈ validTypeCodes k t := List.getElem_mem j.2
    exact (mem_validTypeCodes_iff.mp hmem).1.le
  have hcap_eq : ∀ m : Fin n,
      stage2CapIter ((w, stage2CodeAt w m.1), k) k = hypergraphCodeCapacity t classes codes[m] := by
    intro m
    rw [stage2CodeAt_eq_getElem q m]
    have hrec : ∀ r (hr : r ≤ classes.length),
        stage2CapIter ((w, codes[m]), k) r =
          ∏ i : Fin r,
            (classes[i.1]'(i.isLt.trans_le hr)).2.choose (typeCodeDigit t codes[m] i.1) := by
      intro r hr
      induction r with
      | zero => simp [stage2CapIter]
      | succ r ih =>
        rw [Fin.prod_univ_castSucc]
        change capStep w codes[m] r (stage2CapIter ((w, codes[m]), k) r) = _
        rw [ih (Nat.le_of_succ_le hr)]
        unfold capStep
        have hr_lt : r < classes.length := hr
        have hg2 := hget2 ⟨r, hr_lt⟩
        have hdig := clampedDigit_eq_typeCodeDigit w (hcode_lt m) r
        rw [hg2, hdig]
        rfl
    have hcap_fin := hrec k le_rfl
    have hprod_eq :
        (∏ i : Fin k,
          (classes[i.1]'(i.isLt.trans_le (le_refl classes.length))).2.choose
            (typeCodeDigit t codes[m] i.1)) =
          hypergraphCodeCapacity t classes codes[m] := by
      rw [hypergraphCodeCapacity_def]
      rfl
    exact hcap_fin.trans hprod_eq
  rw [Optimization.encodeBoxEqualityILP_def, hypergraphBoxILP_toIntList q]
  have hhead :
      (k : ℤ) :: (n : ℤ) ::
        (((List.finRange k).flatMap fun i ↦
            ((classes[i]).2 : ℤ) * ((classes[i]).1 : ℤ) ::
              (List.finRange n).map fun j ↦ (typeCodeDigit t codes[j] i.1 : ℤ)) ++
          (List.finRange n).map (fun _ ↦ (0 : ℤ)) ++
          (List.finRange n).map fun j ↦ (hypergraphCodeCapacity t classes codes[j] : ℤ)) =
      [(k : ℤ), (n : ℤ)] ++
        ((List.finRange k).flatMap fun i ↦
          ((classes[i]).2 : ℤ) * ((classes[i]).1 : ℤ) ::
            (List.finRange n).map fun j ↦ (typeCodeDigit t codes[j] i.1 : ℤ)) ++
        (List.finRange n).map (fun _ ↦ (0 : ℤ)) ++
        (List.finRange n).map fun j ↦ (hypergraphCodeCapacity t classes codes[j] : ℤ) := by
    simp [List.append_assoc]
  rw [hhead, encodeBinaryIntList_append, encodeBinaryIntList_append, encodeBinaryIntList_append]
  unfold stage2ToBoxILPBits
  dsimp only [w]
  rw [hk, hn]
  have hmap_finRange : ∀ {m : ℕ} (g : Fin m → ℤ),
      encodeBinaryIntList ((List.finRange m).map g) =
        (List.range m).flatMap fun j ↦
          if hj : j < m then encodeBinaryIntList [g ⟨j, hj⟩] else [] := by
    intro m g
    have heq : (List.finRange m).map g = (List.finRange m).flatMap (fun j ↦ [g j]) := by
      induction List.finRange m with
      | nil => rfl
      | cons a as ih => simp [ih]
    rw [heq, flatMap_range_encodeBinaryIntList, encodeBinaryIntList_flatMap_range]
    refine List.flatMap_congr fun j hj ↦ ?_
    rw [dite_eq_left (List.mem_range.mp hj), dite_eq_left (List.mem_range.mp hj)]
  have hcons : ∀ (a : ℤ) (xs : List ℤ),
      encodeBinaryIntList (a :: xs) = encodeBinaryIntList [a] ++ encodeBinaryIntList xs :=
    fun a xs ↦ by
      rw [show a :: xs = [a] ++ xs from rfl, encodeBinaryIntList_append]
  congr 3
  · rw [flatMap_range_encodeBinaryIntList, encodeBinaryIntList_flatMap_range]
    refine List.flatMap_congr fun i hi ↦ ?_
    have hi_lt : i < k := List.mem_range.mp hi
    rw [dite_eq_left hi_lt]
    conv_rhs => rw [hcons, hmap_finRange]
    congr 1
    · rw [hget2 ⟨i, hi_lt⟩, hget1 ⟨i, hi_lt⟩, Nat.cast_mul]
    · refine List.flatMap_congr fun j hj ↦ ?_
      have hj_lt : j < n := List.mem_range.mp hj
      rw [dite_eq_left hj_lt, stage2CodeAt_eq_getElem q ⟨j, hj_lt⟩,
        clampedDigit_eq_typeCodeDigit w (hcode_lt ⟨j, hj_lt⟩) i]
      rfl
  · rw [hmap_finRange]
    refine List.flatMap_congr fun j hj ↦ ?_
    rw [dite_eq_left (List.mem_range.mp hj)]
  · rw [hmap_finRange]
    refine List.flatMap_congr fun m hm ↦ ?_
    have hm_lt : m < n := List.mem_range.mp hm
    rw [dite_eq_left hm_lt, hcap_eq ⟨m, hm_lt⟩]

private lemma computableInPolyTime_clampedDigit :
    ComputableInPolyTime (encodeProdList (encodeProdList encMid unaryUnit) unaryUnit) unaryUnit
      (fun q ↦ clampedDigit q.1.1 q.1.2 q.2) := by
  let encA := encodeProdList (encodeProdList encMid unaryUnit) unaryUnit
  let encStep := encodeProdList (encodeProdList encA unaryUnit) (id : List Bool → List Bool)
  have hw : ComputableInPolyTime encA encMid (fun q ↦ q.1.1) :=
    (computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)
  have hc : ComputableInPolyTime encA unaryUnit (fun q ↦ q.1.2) :=
    (computableInPolyTime_fst _ _).comp (computableInPolyTime_snd _ _)
  have hi : ComputableInPolyTime encA unaryUnit Prod.snd :=
    computableInPolyTime_snd _ _
  have ht : ComputableInPolyTime encA unaryUnit (fun q ↦ q.1.1.2.1) :=
    (hw.comp (computableInPolyTime_snd _ _)).comp (computableInPolyTime_fst _ _)
  have hB : ComputableInPolyTime encA unaryUnit (fun q ↦ q.1.1.2.2) :=
    (hw.comp (computableInPolyTime_snd _ _)).comp (computableInPolyTime_snd _ _)
  have hmin : ComputableInPolyTime encA unaryUnit (fun q ↦ min q.1.2 q.1.1.2.2) :=
    (ComputableInPolyTime.ite
      ((hc.prodMk hB).comp computableInPolyTime_le_unary) hc hB).of_eq fun q ↦ by
        by_cases h : q.1.2 ≤ q.1.1.2.2 <;> simp [h]; omega
  have hinit : ComputableInPolyTime encA (id : List Bool → List Bool)
      (fun q ↦ List.replicate (min q.1.2 q.1.1.2.2) true) :=
    (hmin.prodMk (computableInPolyTime_const _ encodeBool true)).comp
      computableInPolyTime_list_replicate
  have hst_len : ComputableInPolyTime encStep unaryUnit (fun p ↦ p.2.length) :=
    (computableInPolyTime_snd _ _).comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hst_t1 : ComputableInPolyTime encStep unaryUnit (fun p ↦ p.1.1.1.1.2.1 + 1) :=
    (((computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)).comp ht).comp
      computableInPolyTime_succ_unary
  have hstep : ComputableInPolyTime encStep (id : List Bool → List Bool) divStepUnary :=
    (((hst_len.prodMk hst_t1).comp computableInPolyTime_div_unary).prodMk
      (computableInPolyTime_const _ encodeBool true)).comp computableInPolyTime_list_replicate
  have hinv_le : ∀ (q : (StageMid × ℕ) × ℕ) (m : ℕ),
      (iterUnary divStepUnary (fun q ↦ List.replicate (min q.1.2 q.1.1.2.2) true) q m).length ≤
        q.1.1.2.2 := by
    intro q m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [iterUnary_succ]
      simp only [divStepUnary, List.length_replicate]
      exact (Nat.div_le_self _ _).trans ih
  have hiter := hi.iterate_unary hinit hstep Polynomial.X fun q m _ ↦ by
    refine (hinv_le q m).trans ?_
    simp only [encA, encMid, length_encodeProdList, length_unaryUnit, Polynomial.eval_X]
    omega
  exact (((hiter.comp (computableInPolyTime_length (id : List Bool → List Bool))).prodMk
    (ht.comp computableInPolyTime_succ_unary)).comp computableInPolyTime_mod_unary).of_eq
    fun _ ↦ rfl

private lemma computableInPolyTime_stage2IsValid :
    ComputableInPolyTime (encodeProdList encMid unaryUnit) encodeBool
      (fun p ↦ stage2IsValid p.1 p.2) := by
  let encWC := encodeProdList encMid unaryUnit
  have hk_wc : ComputableInPolyTime encWC unaryUnit (fun p ↦ p.1.1.length / 2) :=
    (((((computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)).comp
      computableInPolyTime_length_binaryNatList).prodMk
      (computableInPolyTime_const _ unaryUnit 2)).comp computableInPolyTime_div_unary)
  have ht_wc : ComputableInPolyTime encWC unaryUnit (fun p ↦ p.1.2.1) :=
    ((computableInPolyTime_fst _ _).comp (computableInPolyTime_snd _ _)).comp
      (computableInPolyTime_fst _ _)
  have hchunk : ComputableInPolyTime (encodeProdList encWC unaryUnit) (id : List Bool → List Bool)
      (fun q ↦ List.replicate (clampedDigit q.1.1 q.1.2 q.2) true) :=
    ((computableInPolyTime_clampedDigit.prodMk
      (computableInPolyTime_const _ encodeBool true)).comp computableInPolyTime_list_replicate)
  have hsum : ComputableInPolyTime encWC unaryUnit (fun p ↦ stage2DigitSum p.1 p.2) :=
    (hk_wc.build_flatMap_bool hchunk).comp
      (computableInPolyTime_length (id : List Bool → List Bool))
  exact (hsum.prodMk ht_wc).comp computableInPolyTime_eq_unary

private lemma computableInPolyTime_stage2NumValid :
    ComputableInPolyTime encMid unaryUnit stage2NumValid := by
  have hB : ComputableInPolyTime encMid unaryUnit (fun w ↦ w.2.2) :=
    (computableInPolyTime_snd _ _).comp (computableInPolyTime_snd _ _)
  exact hB.count_lt computableInPolyTime_stage2IsValid

private lemma computableInPolyTime_stage2CodeAt :
    ComputableInPolyTime (encodeProdList encMid unaryUnit) unaryUnit
      (fun p ↦ stage2CodeAt p.1 p.2) := by
  let encWJ := encodeProdList encMid unaryUnit
  let encWJP := encodeProdList encWJ unaryUnit
  let encWJPC := encodeProdList encWJP unaryUnit
  have hB_wj : ComputableInPolyTime encWJ unaryUnit (fun x ↦ x.1.2.2) :=
    ((computableInPolyTime_fst _ _).comp (computableInPolyTime_snd _ _)).comp
      (computableInPolyTime_snd _ _)
  have hB_wjp : ComputableInPolyTime encWJP unaryUnit (fun y ↦ y.1.1.2.2) :=
    (computableInPolyTime_fst _ _).comp hB_wj
  have hw_c : ComputableInPolyTime encWJPC encMid (fun z ↦ z.1.1.1) :=
    (((computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)).comp
      (computableInPolyTime_fst _ _))
  have hj_c : ComputableInPolyTime encWJPC unaryUnit (fun z ↦ z.1.1.2) :=
    ((computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)).comp
      (computableInPolyTime_snd _ _)
  have hp_c : ComputableInPolyTime encWJPC unaryUnit (fun z ↦ z.1.2) :=
    (computableInPolyTime_fst _ _).comp (computableInPolyTime_snd _ _)
  have hc_c : ComputableInPolyTime encWJPC unaryUnit Prod.snd :=
    computableInPolyTime_snd _ _
  have hB_c : ComputableInPolyTime encWJPC unaryUnit (fun z ↦ z.1.1.1.2.2) :=
    (hw_c.comp (computableInPolyTime_snd _ _)).comp (computableInPolyTime_snd _ _)
  have hmin_c : ComputableInPolyTime encWJPC unaryUnit (fun z ↦ min z.2 z.1.1.1.2.2) :=
    (ComputableInPolyTime.ite
      ((hc_c.prodMk hB_c).comp computableInPolyTime_le_unary) hc_c hB_c).of_eq fun z ↦ by
        by_cases h : z.2 ≤ z.1.1.1.2.2 <;> simp [h]; omega
  have hvalid_before : ComputableInPolyTime encWJPC unaryUnit
      (fun z ↦ ((List.range (min z.2 z.1.1.1.2.2)).filter (stage2IsValid z.1.1.1)).length) :=
    hmin_c.count_lt
      ((((computableInPolyTime_fst _ _).comp hw_c).prodMk
        (computableInPolyTime_snd _ _)).comp computableInPolyTime_stage2IsValid)
  have hcond_c : ComputableInPolyTime encWJPC encodeBool
      (fun z ↦ stage2IsValid z.1.1.1 z.2 &&
        decide (((List.range (min z.2 z.1.1.1.2.2)).filter (stage2IsValid z.1.1.1)).length =
          z.1.1.2) &&
        decide (z.1.2 < z.2)) :=
    ((((hw_c.prodMk hc_c).comp computableInPolyTime_stage2IsValid).and
      ((hvalid_before.prodMk hj_c).comp computableInPolyTime_eq_unary)).and
      ((hp_c.prodMk hc_c).comp computableInPolyTime_lt_unary))
  have hany_p : ComputableInPolyTime encWJP encodeBool
      (fun y ↦ (List.range y.1.1.2.2).any fun c ↦
        stage2IsValid y.1.1 c &&
          decide (((List.range (min c y.1.1.2.2)).filter (stage2IsValid y.1.1)).length = y.1.2) &&
          decide (y.2 < c)) :=
    hB_wjp.exists_lt hcond_c
  exact hB_wj.count_lt hany_p

private lemma length_encodeBinaryNat_le_of_lt_two_pow {n k : ℕ} (h : n < 2 ^ k) :
    (encodeBinaryNat n).length ≤ k := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hlog : Nat.log 2 n < k := (Nat.log_lt_iff_lt_pow (by decide) hn).mpr h
    exact (length_encodeBinaryNat_le n).trans hlog

private lemma change_out_encoding {α β β' αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {eb' : β' → List βΓ}
    {f : α → β} {f' : α → β'}
    (hf : ComputableInPolyTime ea eb f)
    (heq : ∀ x, eb' (f' x) = eb (f x)) :
    ComputableInPolyTime ea eb' f' := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

private lemma computableInPolyTime_unary_to_binaryNat :
    ComputableInPolyTime unaryUnit encodeBinaryNat id := by
  let encStep := encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
  let step : (ℕ × ℕ) × List Bool → List Bool := fun q ↦ encodeBinaryNat (natOfBits q.2 + 1)
  have hstrip : ComputableInPolyTime encStep (id : List Bool → List Bool)
      (fun q ↦ stripTrailingFalse q.2) :=
    (computableInPolyTime_snd _ _).comp computableInPolyTime_stripTrailingFalse
  have heval : ComputableInPolyTime encStep encodeBinaryNat (fun q ↦ natOfBits q.2) :=
    change_out_encoding hstrip fun q ↦ (stripTrailingFalse_eq_encodeBinaryNat q.2).symm
  have hadd1 : ComputableInPolyTime encStep encodeBinaryNat (fun q ↦ natOfBits q.2 + 1) :=
    (heval.prodMk (computableInPolyTime_const _ encodeBinaryNat 1)).comp
      computableInPolyTime_add_binary
  have hstep : ComputableInPolyTime encStep (id : List Bool → List Bool) step :=
    change_out_encoding hadd1 fun _ ↦ rfl
  have hinv : ∀ n j : ℕ, iterUnary step (fun _ ↦ []) n j = encodeBinaryNat j := by
    intro n j
    induction j with
    | zero => simp [encodeBinaryNat_zero]
    | succ j ih =>
      rw [iterUnary_succ, ih]
      dsimp only [step]
      rw [natOfBits_encodeBinaryNat]
  have hiter := (computableInPolyTime_id unaryUnit).iterate_unary
    (computableInPolyTime_const _ (id : List Bool → List Bool) [])
    hstep Polynomial.X fun n j hj ↦ by
      rw [hinv n j]
      have hle : (encodeBinaryNat j).length ≤ j :=
        length_encodeBinaryNat_le_of_lt_two_pow Nat.lt_two_pow_self
      simp only [length_unaryUnit, Polynomial.eval_X]
      exact hle.trans hj
  exact change_out_encoding hiter fun n ↦ by
    dsimp only [id_eq]
    rw [hinv n n]

private lemma length_le_length_encodeBinaryNatList (ds : List ℕ) :
    ds.length ≤ (encodeBinaryNatList ds).length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.length_cons, length_encodeBinaryNatList_cons]
    omega

private lemma computableInPolyTime_stage2Cap :
    ComputableInPolyTime (encodeProdList encMid unaryUnit) encodeBinaryNat
      (fun p ↦ stage2CapIter (p, p.1.1.length / 2) (p.1.1.length / 2)) := by
  let encWJ := encodeProdList encMid unaryUnit
  let encWJS := encodeProdList encWJ unaryUnit
  let encStep := encodeProdList encWJS (id : List Bool → List Bool)
  let step : ((StageMid × ℕ) × ℕ) × List Bool → List Bool := fun q ↦
    encodeBinaryNat
      (natOfBits q.2 *
        (q.1.1.1.1.getD (2 * q.1.2 + 2) 0).choose (clampedDigit q.1.1.1 q.1.1.2 q.1.2))
  have hbound : ComputableInPolyTime encWJ unaryUnit (fun p ↦ p.1.1.length / 2) :=
    ((((computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)).comp
      computableInPolyTime_length_binaryNatList).prodMk
      (computableInPolyTime_const _ unaryUnit 2)).comp computableInPolyTime_div_unary
  have hinit : ComputableInPolyTime encWJ (id : List Bool → List Bool)
      (fun _ ↦ encodeBinaryNat 1) :=
    computableInPolyTime_const _ _ (encodeBinaryNat 1)
  have hstep : ComputableInPolyTime encStep (id : List Bool → List Bool) step := by
    have hstrip : ComputableInPolyTime encStep (id : List Bool → List Bool)
        (fun q ↦ stripTrailingFalse q.2) :=
      (computableInPolyTime_snd _ _).comp computableInPolyTime_stripTrailingFalse
    have heval : ComputableInPolyTime encStep encodeBinaryNat (fun q ↦ natOfBits q.2) :=
      change_out_encoding hstrip fun q ↦ (stripTrailingFalse_eq_encodeBinaryNat q.2).symm
    have hds : ComputableInPolyTime encStep encodeBinaryNatList (fun q ↦ q.1.1.1.1) :=
      (((computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)).comp
        (computableInPolyTime_fst _ _)).comp (computableInPolyTime_fst _ _)
    have hs : ComputableInPolyTime encStep unaryUnit (fun q ↦ q.1.2) :=
      (computableInPolyTime_fst _ _).comp (computableInPolyTime_snd _ _)
    have hidx : ComputableInPolyTime encStep unaryUnit (fun q ↦ 2 * q.1.2 + 2) :=
      (((computableInPolyTime_const _ unaryUnit 2).prodMk hs).comp
        computableInPolyTime_mul_unary).prodMk (computableInPolyTime_const _ unaryUnit 2) |>.comp
        computableInPolyTime_add_unary
    have hni : ComputableInPolyTime encStep encodeBinaryNat
        (fun q ↦ q.1.1.1.1.getD (2 * q.1.2 + 2) 0) :=
      (hds.prodMk hidx).comp computableInPolyTime_getD_binaryNatList
    have hdig : ComputableInPolyTime encStep unaryUnit
        (fun q ↦ clampedDigit q.1.1.1 q.1.1.2 q.1.2) :=
      (computableInPolyTime_fst _ _).comp computableInPolyTime_clampedDigit
    have hchoose : ComputableInPolyTime encStep encodeBinaryNat
        (fun q ↦ (q.1.1.1.1.getD (2 * q.1.2 + 2) 0).choose (clampedDigit q.1.1.1 q.1.1.2 q.1.2)) :=
      (hni.prodMk hdig).comp computableInPolyTime_choose_binary_unary
    have hmul := (heval.prodMk hchoose).comp computableInPolyTime_mul_binary
    exact change_out_encoding hmul fun _ ↦ rfl
  have hinv : ∀ (p : StageMid × ℕ) (r : ℕ),
      iterUnary step (fun _ ↦ encodeBinaryNat 1) p r =
        encodeBinaryNat (stage2CapIter (p, p.1.1.length / 2) r) := by
    intro p r
    induction r with
    | zero => simp [stage2CapIter]
    | succ r ih =>
      rw [iterUnary_succ, ih]
      dsimp only [step]
      rw [natOfBits_encodeBinaryNat]
      rfl
  have hiter := hbound.iterate_unary hinit hstep (Polynomial.X ^ 3 + Polynomial.C 1) fun p j hj ↦ by
    rw [hinv p j]
    set L := (encWJ p).length
    have hL_ds : (encodeBinaryNatList p.1.1).length ≤ L := by
      simp only [L, encWJ, encMid, length_encodeProdList]
      omega
    have hL_t : p.1.2.1 ≤ L := by
      simp only [L, encWJ, encMid, length_encodeProdList, length_unaryUnit]
      omega
    have hL_j : j ≤ L := by
      have hlen := length_le_length_encodeBinaryNatList p.1.1
      omega
    have hpow_step : ∀ s : ℕ,
        (p.1.1.getD (2 * s + 2) 0).choose (clampedDigit p.1 p.2 s) ≤ 2 ^ (L * L) := by
      intro s
      have hn_lt : p.1.1.getD (2 * s + 2) 0 < 2 ^ L :=
        (lt_two_pow_length_encodeBinaryNat' _).trans_le
          (Nat.pow_le_pow_right (by decide : 1 ≤ 2)
            ((length_encodeBinaryNat_getD_le p.1.1 _).trans hL_ds))
      have hch : (p.1.1.getD (2 * s + 2) 0).choose (clampedDigit p.1 p.2 s) ≤
          (p.1.1.getD (2 * s + 2) 0) ^ (clampedDigit p.1 p.2 s) :=
        choose_le_pow _ _
      have hp1 : (p.1.1.getD (2 * s + 2) 0) ^ (clampedDigit p.1 p.2 s) ≤
          (2 ^ L) ^ (clampedDigit p.1 p.2 s) :=
        Nat.pow_le_pow_left hn_lt.le _
      have hp2 : (2 ^ L) ^ (clampedDigit p.1 p.2 s) ≤ (2 ^ L) ^ L :=
        Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by decide))
          ((clampedDigit_le p.1 p.2 s).trans hL_t)
      rw [← pow_mul] at hp1
      rw [← pow_mul] at hp2
      exact hch.trans (hp1.trans (hp2.trans_eq (pow_mul 2 L L).symm))
    have hcap_le_all : ∀ r ≤ L, stage2CapIter (p, p.1.1.length / 2) r ≤ 2 ^ (L * L * r) := by
      intro r hr
      induction r with
      | zero => simp [stage2CapIter]
      | succ r ihr =>
        change capStep p.1 p.2 r (stage2CapIter (p, p.1.1.length / 2) r) ≤ _
        unfold capStep
        have hm := Nat.mul_le_mul (ihr (by omega)) (hpow_step r)
        rw [← pow_add] at hm
        refine hm.trans_eq ?_
        ring_nf
    have hcap_le := hcap_le_all j hL_j
    have hcap_lt : stage2CapIter (p, p.1.1.length / 2) j < 2 ^ (L ^ 3 + 1) := by
      have hjpow : L * L * j ≤ L ^ 3 := by
        calc L * L * j ≤ L * L * L := Nat.mul_le_mul_left (L * L) hL_j
          _ = L ^ 3 := by ring
      exact hcap_le.trans_lt
        (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_of_le hjpow))
    have hlen := length_encodeBinaryNat_le_of_lt_two_pow hcap_lt
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    exact hlen
  exact change_out_encoding hiter fun p ↦ by
    dsimp only [id_eq]
    rw [hinv p (p.1.1.length / 2)]

private lemma poly_nat_to_singleton_binaryIntList {α αΓ : Type} {ea : α → List αΓ}
    {f : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeBinaryIntList [(f x : ℤ)]) :=
  change_out_encoding
    ((hf.comp computableInPolyTime_int_ofNat).comp computableInPolyTime_singleton_binaryIntList)
    fun _ ↦ rfl

private lemma poly_nat_to_neg_singleton_binaryIntList {α αΓ : Type} {ea : α → List αΓ}
    {f : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeBinaryIntList [-((f x : ℕ) : ℤ)]) :=
  change_out_encoding
    (((hf.comp computableInPolyTime_int_ofNat).comp computableInPolyTime_binaryInt_neg).comp
      computableInPolyTime_singleton_binaryIntList)
    fun _ ↦ rfl

private lemma poly_unary_to_singleton_binaryIntList {α αΓ : Type} {ea : α → List αΓ}
    {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeBinaryIntList [(f x : ℤ)]) :=
  poly_nat_to_singleton_binaryIntList (hf.comp computableInPolyTime_unary_to_binaryNat)

private lemma poly_unary_to_neg_singleton_binaryIntList {α αΓ : Type} {ea : α → List αΓ}
    {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeBinaryIntList [-((f x : ℕ) : ℤ)]) :=
  poly_nat_to_neg_singleton_binaryIntList (hf.comp computableInPolyTime_unary_to_binaryNat)

private lemma computableInPolyTime_stage2Bits_pair :
    ComputableInPolyTime encMid (id : List Bool → List Bool) stage2ToIntListBits ∧
      ComputableInPolyTime encMid (id : List Bool → List Bool) stage2ToBoxILPBits := by
  let encL : List Bool → List Bool := id
  let encWI := encodeProdList encMid unaryUnit
  let encWIJ := encodeProdList encWI unaryUnit
  let encWM := encodeProdList encMid unaryUnit
  let encWMJ := encodeProdList encWM unaryUnit
  have hk : ComputableInPolyTime encMid unaryUnit (fun w ↦ w.1.length / 2) :=
    (((computableInPolyTime_fst _ _).comp computableInPolyTime_length_binaryNatList).prodMk
      (computableInPolyTime_const _ unaryUnit 2)).comp computableInPolyTime_div_unary
  have hn : ComputableInPolyTime encMid unaryUnit stage2NumValid :=
    computableInPolyTime_stage2NumValid
  have hhdr : ComputableInPolyTime encMid encL
      (fun w ↦ encodeBinaryIntList [((2 * (w.1.length / 2) + 2 * stage2NumValid w : ℕ) : ℤ),
        (stage2NumValid w : ℤ)]) := by
    have hfirst : ComputableInPolyTime encMid unaryUnit
        (fun w ↦ 2 * (w.1.length / 2) + 2 * stage2NumValid w) :=
      (((computableInPolyTime_const _ unaryUnit 2).prodMk hk).comp
        computableInPolyTime_mul_unary).prodMk
        (((computableInPolyTime_const _ unaryUnit 2).prodMk hn).comp
          computableInPolyTime_mul_unary) |>.comp computableInPolyTime_add_unary
    exact (((poly_unary_to_singleton_binaryIntList hfirst).prodMk
      (poly_unary_to_singleton_binaryIntList hn)).comp
      computableInPolyTime_list_append).of_eq fun w ↦ by
        dsimp only [Function.comp_apply]
        rw [show [((2 * (w.1.length / 2) + 2 * stage2NumValid w : ℕ) : ℤ),
            (stage2NumValid w : ℤ)] =
            [((2 * (w.1.length / 2) + 2 * stage2NumValid w : ℕ) : ℤ)] ++
              [(stage2NumValid w : ℤ)] from rfl, encodeBinaryIntList_append]
  have hhdrBox : ComputableInPolyTime encMid encL
      (fun w ↦ encodeBinaryIntList [((w.1.length / 2 : ℕ) : ℤ), (stage2NumValid w : ℤ)]) :=
    (((poly_unary_to_singleton_binaryIntList hk).prodMk
      (poly_unary_to_singleton_binaryIntList hn)).comp
      computableInPolyTime_list_append).of_eq fun w ↦ by
        dsimp only [Function.comp_apply]
        rw [show [((w.1.length / 2 : ℕ) : ℤ), (stage2NumValid w : ℤ)] =
            [((w.1.length / 2 : ℕ) : ℤ)] ++ [(stage2NumValid w : ℤ)] from rfl,
          encodeBinaryIntList_append]
  have hprod_wi : ComputableInPolyTime encWI encodeBinaryNat
      (fun p ↦ (p.1.1.getD (2 * p.2 + 2) 0) * (p.1.1.getD (2 * p.2 + 1) 0)) := by
    have hds := (computableInPolyTime_fst encMid unaryUnit).comp (computableInPolyTime_fst _ _)
    have hi := computableInPolyTime_snd encMid unaryUnit
    have h2i := ((computableInPolyTime_const _ unaryUnit 2).prodMk hi).comp
      computableInPolyTime_mul_unary
    have hi2 := (h2i.prodMk (computableInPolyTime_const _ unaryUnit 2)).comp
      computableInPolyTime_add_unary
    have hi1 := h2i.comp computableInPolyTime_succ_unary
    exact (((hds.prodMk hi2).comp computableInPolyTime_getD_binaryNatList).prodMk
      ((hds.prodMk hi1).comp computableInPolyTime_getD_binaryNatList)).comp
      computableInPolyTime_mul_binary
  have hdig_wij : ComputableInPolyTime encWIJ unaryUnit
      (fun q ↦ clampedDigit q.1.1 (stage2CodeAt q.1.1 q.2) q.1.2) := by
    have hw := (computableInPolyTime_fst encWI unaryUnit).comp (computableInPolyTime_fst _ _)
    have hi := (computableInPolyTime_fst encWI unaryUnit).comp (computableInPolyTime_snd _ _)
    have hj := computableInPolyTime_snd encWI unaryUnit
    have hc := (hw.prodMk hj).comp computableInPolyTime_stage2CodeAt
    exact ((hw.prodMk hc).prodMk hi).comp computableInPolyTime_clampedDigit
  have hn_wi : ComputableInPolyTime encWI unaryUnit (fun p ↦ stage2NumValid p.1) :=
    (computableInPolyTime_fst _ _).comp hn
  have hblk1 : ComputableInPolyTime encMid encL
      (fun w ↦ (List.range (w.1.length / 2)).flatMap fun i ↦
        encodeBinaryIntList [(((w.1.getD (2 * i + 2) 0) * (w.1.getD (2 * i + 1) 0) : ℕ) : ℤ)] ++
          (List.range (stage2NumValid w)).flatMap fun j ↦
            encodeBinaryIntList [((clampedDigit w (stage2CodeAt w j) i : ℕ) : ℤ)]) :=
    hk.build_flatMap_bool
      (((poly_nat_to_singleton_binaryIntList hprod_wi).prodMk
        (hn_wi.build_flatMap_bool (poly_unary_to_singleton_binaryIntList hdig_wij))).comp
        computableInPolyTime_list_append)
  have hblk2 : ComputableInPolyTime encMid encL
      (fun w ↦ (List.range (w.1.length / 2)).flatMap fun i ↦
        encodeBinaryIntList
          [-(((w.1.getD (2 * i + 2) 0) * (w.1.getD (2 * i + 1) 0) : ℕ) : ℤ)] ++
          (List.range (stage2NumValid w)).flatMap fun j ↦
            encodeBinaryIntList [-((clampedDigit w (stage2CodeAt w j) i : ℕ) : ℤ)]) :=
    hk.build_flatMap_bool
      (((poly_nat_to_neg_singleton_binaryIntList hprod_wi).prodMk
        (hn_wi.build_flatMap_bool (poly_unary_to_neg_singleton_binaryIntList hdig_wij))).comp
        computableInPolyTime_list_append)
  have hn_wm : ComputableInPolyTime encWM unaryUnit (fun p ↦ stage2NumValid p.1) :=
    (computableInPolyTime_fst _ _).comp hn
  have heq_wmj : ComputableInPolyTime encWMJ encodeBool (fun q ↦ decide (q.2 = q.1.2)) :=
    ((computableInPolyTime_snd encWM unaryUnit).prodMk
      ((computableInPolyTime_fst encWM unaryUnit).comp (computableInPolyTime_snd _ _))).comp
      computableInPolyTime_eq_unary
  have hdiag_neg : ComputableInPolyTime encWMJ encL
      (fun q ↦ encodeBinaryIntList [if decide (q.2 = q.1.2) then (-1 : ℤ) else 0]) :=
    (ComputableInPolyTime.ite heq_wmj
      (computableInPolyTime_const encWMJ encL (encodeBinaryIntList [(-1 : ℤ)]))
      (computableInPolyTime_const encWMJ encL (encodeBinaryIntList [0]))).of_eq fun q ↦ by
        by_cases h : q.2 = q.1.2 <;> simp [h]
  have hblk3 : ComputableInPolyTime encMid encL
      (fun w ↦ (List.range (stage2NumValid w)).flatMap fun m ↦
        encodeBinaryIntList [0] ++
          (List.range (stage2NumValid w)).flatMap fun j ↦
            encodeBinaryIntList [if decide (j = m) then (-1 : ℤ) else 0]) :=
    hn.build_flatMap_bool
      (((computableInPolyTime_const encWM encL (encodeBinaryIntList [0])).prodMk
        (hn_wm.build_flatMap_bool hdiag_neg)).comp computableInPolyTime_list_append)
  have hcap_wm : ComputableInPolyTime encWM encodeBinaryNat
      (fun p ↦ stage2CapIter ((p.1, stage2CodeAt p.1 p.2), p.1.1.length / 2)
        (p.1.1.length / 2)) :=
    ((computableInPolyTime_fst encMid unaryUnit).prodMk computableInPolyTime_stage2CodeAt).comp
      computableInPolyTime_stage2Cap
  have hdiag_pos : ComputableInPolyTime encWMJ encL
      (fun q ↦ encodeBinaryIntList [if decide (q.2 = q.1.2) then (1 : ℤ) else 0]) :=
    (ComputableInPolyTime.ite heq_wmj
      (computableInPolyTime_const encWMJ encL (encodeBinaryIntList [(1 : ℤ)]))
      (computableInPolyTime_const encWMJ encL (encodeBinaryIntList [0]))).of_eq fun q ↦ by
        by_cases h : q.2 = q.1.2 <;> simp [h]
  have hblk4 : ComputableInPolyTime encMid encL
      (fun w ↦ (List.range (stage2NumValid w)).flatMap fun m ↦
        encodeBinaryIntList
          [((stage2CapIter ((w, stage2CodeAt w m), w.1.length / 2) (w.1.length / 2) : ℕ) : ℤ)] ++
          (List.range (stage2NumValid w)).flatMap fun j ↦
            encodeBinaryIntList [if decide (j = m) then (1 : ℤ) else 0]) :=
    hn.build_flatMap_bool
      (((poly_nat_to_singleton_binaryIntList hcap_wm).prodMk
        (hn_wm.build_flatMap_bool hdiag_pos)).comp computableInPolyTime_list_append)
  have hblkLb : ComputableInPolyTime encMid encL
      (fun w ↦ (List.range (stage2NumValid w)).flatMap fun _ ↦ encodeBinaryIntList [0]) :=
    hn.build_flatMap_bool (computableInPolyTime_const encWM encL (encodeBinaryIntList [0]))
  have hblkUb : ComputableInPolyTime encMid encL
      (fun w ↦ (List.range (stage2NumValid w)).flatMap fun m ↦
        encodeBinaryIntList
          [((stage2CapIter ((w, stage2CodeAt w m), w.1.length / 2)
            (w.1.length / 2) : ℕ) : ℤ)]) :=
    hn.build_flatMap_bool (poly_nat_to_singleton_binaryIntList hcap_wm)
  refine ⟨((((hhdr.prodMk hblk1).comp computableInPolyTime_list_append).prodMk hblk2).comp
      computableInPolyTime_list_append |>.prodMk hblk3).comp computableInPolyTime_list_append
      |>.prodMk hblk4 |>.comp computableInPolyTime_list_append,
    ((((hhdrBox.prodMk hblk1).comp computableInPolyTime_list_append).prodMk hblkLb).comp
      computableInPolyTime_list_append |>.prodMk hblkUb).comp computableInPolyTime_list_append⟩

/-! ### FPT Reduction to Fixed-Dimension Integer Programming -/

private lemma natPair_le_add_sq (a b : ℕ) : Nat.pair a b ≤ (a + b + 1) ^ 2 := by
  rw [Nat.pair]
  split_ifs <;> nlinarith

/-- The fixed-dimension integer linear feasibility instance `hypergraphIP q` is computable in
fixed-parameter tractable time parameterized by `hypergraphicalityParam q = Nat.pair k t` under
standard Lean axioms. -/
theorem computableInFPTTime_hypergraphIP :
    Computability.ComputableInFPTTime encodeHypergraphicalityInst
      Optimization.encodeIntHalfspaceProblem hypergraphicalityParam hypergraphIP := by
  have hbits : ComputableInFPTTime encodeHypergraphicalityInst (id : List Bool → List Bool)
      hypergraphicalityParam (stage2ToIntListBits ∘ stage1) :=
    computableInFPTTime_stage1.comp_polyTime computableInPolyTime_stage2Bits_pair.1
  rcases computableInFPTTime_iff.mp hbits with ⟨g, c, hg, ⟨M⟩⟩
  refine computableInFPTTime_iff.mpr
    ⟨g, c, hg, ⟨{ toTM2ComputableAux := M.toTM2ComputableAux, outputsFun := fun q ↦ ?_ }⟩⟩
  have hout := M.outputsFun q
  rw [Function.comp_apply, id_eq, stage2ToIntListBits_stage1_eq q] at hout
  exact hout

/-- Parameter-bounded FPT many-one reduction from `compressedHypergraphicalityLanguage`
(parameterized by `Nat.pair k t`) to `Optimization.intHalfspaceFeasibleLanguage` (parameterized by
ambient dimension `numVars`). -/
theorem fptReducible_compressedHypergraphicality :
    Computability.FPTReducible encodeHypergraphicalityInst
      Optimization.encodeIntHalfspaceProblem hypergraphicalityParam
      Optimization.IntHalfspaceProblem.numVars compressedHypergraphicalityLanguage
      Optimization.intHalfspaceFeasibleLanguage := by
  let u1 : ℕ → ℕ := fun z ↦ (Nat.unpair z).1
  let u2 : ℕ → ℕ := fun z ↦ (Nat.unpair z).2
  have hu1 : Computable u1 := Computable.fst.comp Primrec.unpair.to_comp
  have hu2 : Computable u2 := Computable.snd.comp Primrec.unpair.to_comp
  refine fptReducible_iff.mpr
    ⟨hypergraphIP, fun z ↦ (u2 z + 1) ^ u1 z, computableInFPTTime_hypergraphIP,
      computable_natPow.comp
        (Computable.pair (Primrec.nat_add.to_comp.comp hu2 (Computable.const 1)) hu1),
      fun q ↦ ?_, fun q ↦ ?_⟩
  · rw [hypergraphIP_numVars, hypergraphicalityParam_apply, numDegreeClasses_apply]
    simp only [u1, u2, Nat.unpair_pair]
    rw [validTypeCodes_def]
    exact (List.length_filter_le _ _).trans (by rw [List.length_range])
  · exact (mem_compressedHypergraphicalityLanguage_iff_hypergraphIP_isFeasible q).trans
      Optimization.mem_intHalfspaceFeasibleLanguage_iff.symm

/-- The box-constrained equality integer linear feasibility instance `hypergraphBoxILP q` is
computable in fixed-parameter tractable time parameterized by
`hypergraphicalityParam q = Nat.pair k t` under standard Lean axioms. -/
theorem computableInFPTTime_hypergraphBoxILP :
    Computability.ComputableInFPTTime encodeHypergraphicalityInst
      Optimization.encodeBoxEqualityILP hypergraphicalityParam hypergraphBoxILP := by
  have hbits : ComputableInFPTTime encodeHypergraphicalityInst (id : List Bool → List Bool)
      hypergraphicalityParam (stage2ToBoxILPBits ∘ stage1) :=
    computableInFPTTime_stage1.comp_polyTime computableInPolyTime_stage2Bits_pair.2
  rcases computableInFPTTime_iff.mp hbits with ⟨g, c, hg, ⟨M⟩⟩
  refine computableInFPTTime_iff.mpr
    ⟨g, c, hg, ⟨{ toTM2ComputableAux := M.toTM2ComputableAux, outputsFun := fun q ↦ ?_ }⟩⟩
  have hout := M.outputsFun q
  rw [Function.comp_apply, id_eq, stage2ToBoxILPBits_stage1_eq q] at hout
  exact hout

/-- Parameter-bounded FPT many-one reduction from `compressedHypergraphicalityLanguage`
(parameterized by `Nat.pair k t`) to `Optimization.boxEqualityILPFeasibleLanguage` (parameterized
by `boxEqualityILPParam P = Nat.pair P.numEqs (Nat.pair P.numVars P.maxAbsEntry)`). -/
theorem fptReducible_compressedHypergraphicality_boxILP :
    Computability.FPTReducible encodeHypergraphicalityInst
      Optimization.encodeBoxEqualityILP hypergraphicalityParam
      Optimization.boxEqualityILPParam compressedHypergraphicalityLanguage
      Optimization.boxEqualityILPFeasibleLanguage := by
  let u1 : ℕ → ℕ := fun z ↦ (Nat.unpair z).1
  let u2 : ℕ → ℕ := fun z ↦ (Nat.unpair z).2
  let addC : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) := fun f g z ↦ f z + g z
  let sqC : (ℕ → ℕ) → (ℕ → ℕ) := fun f z ↦ f z * f z
  let g : ℕ → ℕ := fun z ↦ (u1 z + ((u2 z + 1) ^ u1 z + u2 z + 1) ^ 2 + 1) ^ 2
  have hu1 : Computable u1 := Computable.fst.comp Primrec.unpair.to_comp
  have hu2 : Computable u2 := Computable.snd.comp Primrec.unpair.to_comp
  have hadd : ∀ {f₁ f₂}, Computable f₁ → Computable f₂ → Computable (addC f₁ f₂) :=
    fun hf₁ hf₂ ↦ Primrec.nat_add.to_comp.comp hf₁ hf₂
  have hpow : Computable (fun z ↦ (u2 z + 1) ^ u1 z) :=
    computable_natPow.comp (Computable.pair (hadd hu2 (Computable.const 1)) hu1)
  have hsq : ∀ {f₁}, Computable f₁ → Computable (sqC f₁) :=
    fun hf₁ ↦ Primrec.nat_mul.to_comp.comp hf₁ hf₁
  have hg1 : Computable (fun z ↦ (u2 z + 1) ^ u1 z + u2 z + 1) :=
    hadd (hadd hpow hu2) (Computable.const 1)
  have hg2 : Computable (fun z ↦ u1 z + ((u2 z + 1) ^ u1 z + u2 z + 1) ^ 2 + 1) :=
    (hadd (hadd hu1 (hsq hg1)) (Computable.const 1)).of_eq fun z ↦ by
      simp only [addC, sqC, sq]
  have hg : Computable g :=
    (hsq hg2).of_eq fun z ↦ by simp only [g, sqC, sq]
  refine fptReducible_iff.mpr
    ⟨hypergraphBoxILP, g, computableInFPTTime_hypergraphBoxILP, hg, fun q ↦ ?_, fun q ↦ ?_⟩
  · rw [boxEqualityILPParam_hypergraphBoxILP, hypergraphicalityParam_apply, numDegreeClasses_apply]
    set k := q.2.length
    set t := q.1
    set n := (validTypeCodes k t).length
    set m := if k = 0 then 0 else t
    have hn : n ≤ (t + 1) ^ k := by
      dsimp only [n]
      rw [validTypeCodes_def]
      exact (List.length_filter_le _ _).trans (by rw [List.length_range])
    have hm : m ≤ t := by dsimp only [m]; split_ifs <;> omega
    have hpair2 : Nat.pair n m ≤ ((t + 1) ^ k + t + 1) ^ 2 :=
      (natPair_le_add_sq n m).trans (Nat.pow_le_pow_left (by omega) 2)
    have hpair1 : Nat.pair k (Nat.pair n m) ≤
        (k + ((t + 1) ^ k + t + 1) ^ 2 + 1) ^ 2 :=
      (natPair_le_add_sq k (Nat.pair n m)).trans (Nat.pow_le_pow_left (by omega) 2)
    simpa only [g, u1, u2, Nat.unpair_pair] using hpair1
  · exact (mem_compressedHypergraphicalityLanguage_iff_hypergraphBoxILP_isFeasible q).trans
      Optimization.mem_boxEqualityILPFeasibleLanguage_iff.symm

end Papers.arxiv_2606_08523
