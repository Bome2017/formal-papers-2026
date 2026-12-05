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

public import Papers.arxiv_2602_19934.BoundedArithmeticPV0
public import Papers.arxiv_2602_19934.ModelWitnessing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import Mathlib.Tactic.FinCases

/-!
# Witnessing Utilities: Bijective Bit-String Coding and `PV_1` Sequence Combinators

Shared polynomial-time coding primitives and model-theoretic term-combining helpers for the
witnessing theorems in Sections 3.2 and 3.3:

* Bijective bit-string coding `bitsToCode0` / `codeToBits0` (`List Bool ≃ ℕ`).
* `PV_1` bound powers `pvBoundPow b hb c i` (`(b(|x|) + 1)^c`) and sequence combinators
  `pvSeqConstB`, `pvSeqRangeB`, `pvSeqDiffIdx`, `pvSeqOffset`, `pvSeqMaskRead`, `pvSeqUnmaskRead`,
  and `pvMax2`.
* Tuple packing `packVec` / `unpackVec` / `pvFuncPack` for elementwise `k`-ary `PVFunc i k`
  application on coded sequences.
* `combine_finset_in_model`: combining finitely many witness terms inside a single model of a
  theory closed under definition by cases.
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Complexity Turing.MultiTapeTM FirstOrder FirstOrder.Language

/-! ### Bijective bit-string coding `List Bool ≃ ℕ` -/

/-- Total bijective encoding `List Bool → ℕ` shifting `bitsToCode` down by `1`. -/
def bitsToCode0 (w : List Bool) : ℕ := bitsToCode w - 1

/-- Total bijective decoding `ℕ → List Bool` inverse to `bitsToCode0`. -/
def codeToBits0 (n : ℕ) : List Bool := codeToBits (n + 1)

theorem codeToBits0_bitsToCode0 (w : List Bool) : codeToBits0 (bitsToCode0 w) = w := by
  have hne : bitsToCode w ≠ 0 := bitsToCode_ne_zero w
  rw [codeToBits0, bitsToCode0, Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)]
  exact codeToBits_bitsToCode w

theorem bitsToCode0_codeToBits0 (n : ℕ) : bitsToCode0 (codeToBits0 n) = n := by
  rw [bitsToCode0, codeToBits0, bitsToCode_codeToBits_of_ne_zero (Nat.succ_ne_zero n)]
  exact Nat.add_sub_cancel n 1

theorem bitsToCode0_size_le (w : List Bool) : (bitsToCode0 w).size ≤ w.length + 1 := by
  have hle : bitsToCode0 w ≤ bitsToCode w := Nat.sub_le _ _
  exact (Nat.size_le_size hle).trans (by rw [bitsToCode_size])

theorem length_codeToBits0_le (n : ℕ) : (codeToBits0 n).length ≤ n.size + 1 := by
  have h1 := length_codeToBits_le (n + 1)
  have h2 : (n + 1).size ≤ n.size + 1 := by
    rw [Nat.size_le]
    have hlt := Nat.lt_size_self n
    have hpos : 1 ≤ 2 ^ n.size := Nat.one_le_two_pow
    rw [pow_succ]; omega
  exact h1.trans h2

theorem computableInPolyTime_bitsToCode0 :
    ComputableInPolyTime bitsToCode0 encBits encNat :=
  (ComputableInPolyTime.binary_sub.comp
    (computableInPolyTime_bitsToCode.prod (.const 1))).of_enc_eq fun _ => rfl

theorem computableInPolyTime_codeToBits0 :
    ComputableInPolyTime codeToBits0 encNat encBits :=
  (computableInPolyTime_codeToBits.comp
    (ComputableInPolyTime.binary_add.comp (.prod .id' (.const 1)))).of_enc_eq fun _ => rfl

/-! ### `PV_1` bound powers `(b(|x|) + 1)^c` and sequence combinators -/

/-- Parallel query bound `(b(|x|) + 1)^c` on `ℕ`. -/
def pvBoundPowFn (b : PVFunc 0 1) (c x : ℕ) : ℕ := (b.fn ![x.size] + 1) ^ c

theorem pvBoundPowFn_eq (b : PVFunc 0 1) (c x : ℕ) :
    pvBoundPowFn b c x = (b.fn ![x.size] + 1) ^ c := by rfl

theorem pvBoundPowFn_pos (b : PVFunc 0 1) (c x : ℕ) : 0 < pvBoundPowFn b c x :=
  Nat.pow_pos (Nat.succ_pos _)

theorem pvBoundPowFn_one (b : PVFunc 0 1) (x : ℕ) :
    pvBoundPowFn b 1 x = b.fn ![x.size] + 1 := by
  simp [pvBoundPowFn]

theorem pvBoundPowFn_add (b : PVFunc 0 1) (c d x : ℕ) :
    pvBoundPowFn b (c + d) x = pvBoundPowFn b c x * pvBoundPowFn b d x := by
  simp [pvBoundPowFn, pow_add]

theorem pvBoundPowFn_mono {b : PVFunc 0 1} (hb : IsValidBound b) (c : ℕ) {x y : ℕ}
    (hxy : x ≤ y) : pvBoundPowFn b c x ≤ pvBoundPowFn b c y :=
  Nat.pow_le_pow_left (Nat.add_le_add_right (hb.mono _ _ (Nat.size_le_size hxy)) 1) c

theorem computableInPolyTime_pvBoundPowFn_unary {b : PVFunc 0 1} (hb : IsValidBound b) (c : ℕ) :
    ComputableInPolyTime (pvBoundPowFn b c) encNat encUnary := by
  have hb0 : ComputableInPolyTime (fun x : ℕ => b.fn ![x.size]) encNat encNat := by
    have hvec : ComputableInPolyTime (fun x : ℕ => (![x.size] : Fin 1 → ℕ))
        encNat (encFinVec encNat 1) := by
      have h1 := computableInPolyTime_finVec_mk (encIn := encNat) (enc := encNat) (k := 1)
        (g := fun _ (x : ℕ) => x.size)
        (fun _ => (ComputableInPolyTime.unary_to_binary.comp
          ComputableInPolyTime.binary_size).of_enc_eq fun _ => rfl)
      convert h1 using 1; funext x j; fin_cases j; rfl
    exact (pvFunc0_computableInPolyTime b).comp hvec
  have hbU : ComputableInPolyTime (fun x : ℕ => b.fn ![x.size]) encNat encUnary := by
    have hmin := ComputableInPolyTime.binary_min_unary' ComputableInPolyTime.binary_size hb0
    convert hmin using 1
    funext x
    exact (Nat.min_eq_right (hb.le_id x.size)).symm
  have h1 := ComputableInPolyTime.unary_add.comp
    (hbU.prod (ComputableInPolyTime.const (encOut := encUnary) 1))
  exact ((ComputableInPolyTime.unary_pow c).comp h1).of_enc_eq fun _ => rfl

theorem computableInPolyTime_pvBoundPowFn {b : PVFunc 0 1} (hb : IsValidBound b) (c : ℕ) :
    ComputableInPolyTime (pvBoundPowFn b c) encNat encNat :=
  ComputableInPolyTime.unary_to_binary.comp (computableInPolyTime_pvBoundPowFn_unary hb c)

/-- `PV_1` symbol for `(b(|x|) + 1)^c`. -/
def pvBoundPow (b : PVFunc 0 1) (hb : IsValidBound b) (c i : ℕ) : PVFunc i 1 :=
  pvUnary (pvBoundPowFn b c) (computableInPolyTime_pvBoundPowFn hb c)

theorem pvBoundPow_fn (b : PVFunc 0 1) (hb : IsValidBound b) (c i : ℕ) (v : Fin 1 → ℕ) :
    (pvBoundPow b hb c i).fn v = pvBoundPowFn b c (v 0) :=
  pvUnary_fn (pvBoundPowFn b c) (computableInPolyTime_pvBoundPowFn hb c) v

/-- Constant sequence of length `(b(|x|) + 1)^c` with every entry equal to `val`. -/
def pvSeqConstBFn (b : PVFunc 0 1) (c val x : ℕ) : ℕ :=
  pvSeqEncode (List.replicate (pvBoundPowFn b c x) val)

theorem pvSeqConstBFn_is (b : PVFunc 0 1) (c val x : ℕ) :
    pvSeqIsFn (pvSeqConstBFn b c val x) = 1 :=
  pvSeqIsFn_encode _

theorem pvSeqConstBFn_len (b : PVFunc 0 1) (c val x : ℕ) :
    pvSeqLenFn (pvSeqConstBFn b c val x) = pvBoundPowFn b c x := by
  rw [pvSeqConstBFn, pvSeqLenFn_encode, List.length_replicate]

theorem pvSeqConstBFn_get (b : PVFunc 0 1) (c val x j : ℕ) (hj : j < pvBoundPowFn b c x) :
    pvSeqGetFn (pvSeqConstBFn b c val x) j = val := by
  rw [pvSeqConstBFn, pvSeqGetFn_encode, List.getD_eq_getElem _ _ (by simp [hj]),
    List.getElem_replicate]

theorem computableInPolyTime_pvSeqConstBFn {b : PVFunc 0 1} (hb : IsValidBound b) (c : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => pvSeqConstBFn b c p.1 p.2)
      (encPair encNat encNat) encNat := by
  have hlen : ComputableInPolyTime (fun p : ℕ × ℕ => pvBoundPowFn b c p.2)
      (encPair encNat encNat) encUnary :=
    (computableInPolyTime_pvBoundPowFn_unary hb c).comp (ComputableInPolyTime.snd encNat encNat)
  have hmap : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range (pvBoundPowFn b c p.2)).map (fun _ => p.1))
      (encPair encNat encNat) (encList encNat) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hlen)
      ((ComputableInPolyTime.fst (encPair encNat encNat) encUnary).fst')
  refine (computableInPolyTime_pvSeqEncode.comp hmap).of_enc_eq fun p => congrArg encNat ?_
  rw [pvSeqConstBFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro j hj _
  simp [List.getElem_replicate]

/-- `PV_1` constant-sequence symbol of length `(b(|x|) + 1)^c`. -/
def pvSeqConstB (b : PVFunc 0 1) (hb : IsValidBound b) (c i : ℕ) : PVFunc i 2 :=
  pvBinary (pvSeqConstBFn b c) (computableInPolyTime_pvSeqConstBFn hb c)

theorem pvSeqConstB_fn (b : PVFunc 0 1) (hb : IsValidBound b) (c i : ℕ) (v : Fin 2 → ℕ) :
    (pvSeqConstB b hb c i).fn v = pvSeqConstBFn b c (v 0) (v 1) :=
  pvBinary_fn (pvSeqConstBFn b c) (computableInPolyTime_pvSeqConstBFn hb c) v

/-- Range sequence `[0, 1, …, (b(|x|) + 1)^c - 1]`. -/
def pvSeqRangeBFn (b : PVFunc 0 1) (c x : ℕ) : ℕ :=
  pvSeqEncode (List.range (pvBoundPowFn b c x))

theorem pvSeqRangeBFn_is (b : PVFunc 0 1) (c x : ℕ) :
    pvSeqIsFn (pvSeqRangeBFn b c x) = 1 :=
  pvSeqIsFn_encode _

theorem pvSeqRangeBFn_len (b : PVFunc 0 1) (c x : ℕ) :
    pvSeqLenFn (pvSeqRangeBFn b c x) = pvBoundPowFn b c x := by
  rw [pvSeqRangeBFn, pvSeqLenFn_encode, List.length_range]

theorem pvSeqRangeBFn_get (b : PVFunc 0 1) (c x j : ℕ) (hj : j < pvBoundPowFn b c x) :
    pvSeqGetFn (pvSeqRangeBFn b c x) j = j := by
  rw [pvSeqRangeBFn, pvSeqGetFn_encode, List.getD_eq_getElem _ _ (by simp [hj]),
    List.getElem_range]

theorem computableInPolyTime_pvSeqRangeBFn {b : PVFunc 0 1} (hb : IsValidBound b) (c : ℕ) :
    ComputableInPolyTime (pvSeqRangeBFn b c) encNat encNat := by
  have hr := ComputableInPolyTime.range.comp (computableInPolyTime_pvBoundPowFn_unary hb c)
  have hmap := (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hr
  refine (computableInPolyTime_pvSeqEncode.comp hmap).of_enc_eq fun x => congrArg encNat ?_
  simp [pvSeqRangeBFn]

/-- `PV_1` range-sequence symbol of length `(b(|x|) + 1)^c`. -/
def pvSeqRangeB (b : PVFunc 0 1) (hb : IsValidBound b) (c i : ℕ) : PVFunc i 1 :=
  pvUnary (pvSeqRangeBFn b c) (computableInPolyTime_pvSeqRangeBFn hb c)

theorem pvSeqRangeB_fn (b : PVFunc 0 1) (hb : IsValidBound b) (c i : ℕ) (v : Fin 1 → ℕ) :
    (pvSeqRangeB b hb c i).fn v = pvSeqRangeBFn b c (v 0) :=
  pvUnary_fn (pvSeqRangeBFn b c) (computableInPolyTime_pvSeqRangeBFn hb c) v

/-- First differing index witness between two coded sequences (for extensionality in `TPV 0`). -/
def pvSeqDiffIdxFn (u v : ℕ) : ℕ :=
  ((List.range (pvSeqLenFn u)).find? (fun k => decide (pvSeqGetFn u k ≠ pvSeqGetFn v k))).getD 0

theorem pvSeqDiffIdxFn_spec {u v : ℕ} (hu : pvSeqIsFn u = 1) (hv : pvSeqIsFn v = 1)
    (hlen : pvSeqLenFn u = pvSeqLenFn v) (hne : u ≠ v) :
    pvSeqDiffIdxFn u v < pvSeqLenFn u ∧
      pvSeqGetFn u (pvSeqDiffIdxFn u v) ≠ pvSeqGetFn v (pvSeqDiffIdxFn u v) := by
  have huE : pvSeqEncode (pvSeqDecode u) = u := pvSeqEncode_of_is hu
  have hvE : pvSeqEncode (pvSeqDecode v) = v := pvSeqEncode_of_is hv
  have hdecNe : pvSeqDecode u ≠ pvSeqDecode v := fun h => hne (by rw [← huE, ← hvE, h])
  have hex : ∃ k ∈ List.range (pvSeqLenFn u),
      decide (pvSeqGetFn u k ≠ pvSeqGetFn v k) = true := by
    by_contra hall
    apply hdecNe
    apply List.ext_getElem (by simpa [pvSeqLenFn_eq] using hlen)
    intro k hk _
    have hnot : ¬(decide (pvSeqGetFn u k ≠ pvSeqGetFn v k) = true) :=
      fun ht => hall ⟨k, List.mem_range.mpr (by simpa [pvSeqLenFn_eq] using hk), ht⟩
    simp only [decide_eq_true_eq, not_not] at hnot
    have hk' : k < (pvSeqDecode v).length := by
      rw [pvSeqLenFn_eq, pvSeqLenFn_eq] at hlen; omega
    rw [pvSeqGetFn_eq, pvSeqGetFn_eq, List.getD_eq_getElem _ _ hk,
      List.getD_eq_getElem _ _ hk'] at hnot
    exact hnot
  cases hfind : (List.range (pvSeqLenFn u)).find?
      (fun k => decide (pvSeqGetFn u k ≠ pvSeqGetFn v k)) with
  | none =>
    obtain ⟨k, hkm, hkt⟩ := hex
    exact absurd hkt (List.find?_eq_none.mp hfind k hkm)
  | some k =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hdec := List.find?_some (p := fun k => decide (pvSeqGetFn u k ≠ pvSeqGetFn v k)) hfind
    rw [pvSeqDiffIdxFn, hfind]
    exact ⟨List.mem_range.mp hmem, of_decide_eq_true hdec⟩

theorem computableInPolyTime_pvSeqDiffIdxFn :
    ComputableInPolyTime (fun p : ℕ × ℕ => pvSeqDiffIdxFn p.1 p.2)
      (encPair encNat encNat) encNat := by
  have hr : ComputableInPolyTime (fun p : ℕ × ℕ => List.range (pvSeqLenFn p.1))
      (encPair encNat encNat) (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (computableInPolyTime_pvSeqLenFn_unary.comp (ComputableInPolyTime.fst encNat encNat))
  have hfind : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range (pvSeqLenFn p.1)).find?
        (fun k => decide (pvSeqGetFn p.1 k ≠ pvSeqGetFn p.2 k)))
      (encPair encNat encNat) (encOption encUnary) := by
    refine ComputableInPolyTime.findWithInput hr ?_
    have hp := ComputableInPolyTime.fst (encPair encNat encNat) encUnary
    have hk := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.snd (encPair encNat encNat) encUnary)
    have hgu := computableInPolyTime_pvSeqGetFn.comp (hp.fst'.prod hk)
    have hgv := computableInPolyTime_pvSeqGetFn.comp (hp.snd'.prod hk)
    exact (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq' hgu hgv)).of_enc_eq
      fun q => congrArg encBool (by simp [decide_not])
  exact (ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.optionGetDWithInput hfind (.const 0))).of_enc_eq fun _ => rfl

/-- `PV_1` extensionality witness symbol. -/
def pvSeqDiffIdx (i : ℕ) : PVFunc i 2 :=
  pvBinary pvSeqDiffIdxFn computableInPolyTime_pvSeqDiffIdxFn

theorem pvSeqDiffIdx_fn (i : ℕ) (v : Fin 2 → ℕ) :
    (pvSeqDiffIdx i).fn v = pvSeqDiffIdxFn (v 0) (v 1) :=
  pvBinary_fn pvSeqDiffIdxFn computableInPolyTime_pvSeqDiffIdxFn v

/-- Prefix sum of subsequence lengths `∑_{r < j} Len(w_r)` (offset into `Concat(w)`). -/
def pvSeqOffsetFn (w j : ℕ) : ℕ :=
  (((pvSeqDecode w).take j).map pvSeqLenFn).sum

theorem pvSeqOffsetFn_eq (w j : ℕ) :
    pvSeqOffsetFn w j = (((pvSeqDecode w).take j).map pvSeqLenFn).sum := by rfl

theorem pvSeqOffsetFn_add_le_concat {w j : ℕ} (hj : j < pvSeqLenFn w) :
    pvSeqOffsetFn w j + pvSeqLenFn (pvSeqGetFn w j) ≤ pvSeqLenFn (pvSeqConcatFn w) := by
  rw [pvSeqLenFn_concat, pvSeqOffsetFn]
  set ls := pvSeqDecode w
  have hj' : j < ls.length := by simpa [pvSeqLenFn_eq] using hj
  have hsplit : ls = ls.take j ++ ls[j] :: ls.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j ls]
    congr 1; exact List.drop_eq_getElem_cons hj'
  have hget : pvSeqGetFn w j = ls[j] := by
    rw [pvSeqGetFn_eq, List.getD_eq_getElem _ _ hj']
  rw [hget]
  conv_rhs => rw [hsplit]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

theorem computableInPolyTime_pvSeqOffsetFn :
    ComputableInPolyTime (fun p : ℕ × ℕ => pvSeqOffsetFn p.1 p.2)
      (encPair encNat encNat) encNat := by
  have hw := computableInPolyTime_pvSeqDecode.comp (ComputableInPolyTime.fst encNat encNat)
  have hlen := computableInPolyTime_pvSeqLenFn_unary.comp (ComputableInPolyTime.fst encNat encNat)
  have hjMin : ComputableInPolyTime (fun p : ℕ × ℕ => min p.2 (pvSeqLenFn p.1))
      (encPair encNat encNat) encUnary := by
    have h := ComputableInPolyTime.binary_min_unary' hlen (ComputableInPolyTime.snd encNat encNat)
    convert h using 1; funext p; exact Nat.min_comm _ _
  have htake := ComputableInPolyTime.listTakeWithInput hw hjMin
  have hsum : ComputableInPolyTime
      (fun p : ℕ × ℕ => (((pvSeqDecode p.1).take (min p.2 (pvSeqLenFn p.1))).map pvSeqLenFn).sum)
      (encPair encNat encNat) encUnary := by
    have h1 := (ComputableInPolyTime.length_list encNat).comp
      ((ComputableInPolyTime.flatten encNat).comp
        ((ComputableInPolyTime.map computableInPolyTime_pvSeqDecode).comp htake))
    convert h1 using 1
    funext p
    simp only [Function.comp_apply, List.length_flatten, List.map_map, Function.comp_def]
    congr 1; congr 1
    exact funext pvSeqLenFn_eq
  refine (ComputableInPolyTime.unary_to_binary.comp hsum).of_enc_eq fun p => congrArg encNat ?_
  rw [pvSeqOffsetFn]
  have htake_eq : (pvSeqDecode p.1).take (min p.2 (pvSeqLenFn p.1)) =
      (pvSeqDecode p.1).take p.2 := by
    by_cases hle : p.2 ≤ (pvSeqDecode p.1).length
    · rw [Nat.min_eq_left (by simpa [pvSeqLenFn_eq] using hle)]
    · rw [Nat.min_eq_right (by rw [pvSeqLenFn_eq]; omega),
        List.take_of_length_le (by rw [pvSeqLenFn_eq]),
        List.take_of_length_le (by omega)]
  dsimp only [Function.comp_apply]
  rw [htake_eq]

/-- `PV_1` sequence-of-sequences offset symbol. -/
def pvSeqOffset (i : ℕ) : PVFunc i 2 :=
  pvBinary pvSeqOffsetFn computableInPolyTime_pvSeqOffsetFn

theorem pvSeqOffset_fn (i : ℕ) (v : Fin 2 → ℕ) :
    (pvSeqOffset i).fn v = pvSeqOffsetFn (v 0) (v 1) :=
  pvBinary_fn pvSeqOffsetFn computableInPolyTime_pvSeqOffsetFn v

/-- Mask a sequence of query lists `wU` against bound arguments `wV` and uniform cap `capLen`:
invalid entries are replaced by `pvSeqEmptyFn`. -/
def pvSeqMaskReadFn (b : PVFunc 0 1) (d wU wV capLen : ℕ) : ℕ :=
  pvSeqEncode ((List.range (min (pvSeqLenFn wU) (pvSeqLenFn wV))).map fun j =>
    let u := pvSeqGetFn wU j
    let v := pvSeqGetFn wV j
    if pvSeqIsFn u = 1 ∧ pvSeqLenFn u ≤ pvBoundPowFn b d v ∧ pvBoundPowFn b d v ≤ capLen then
      u
    else pvSeqEmptyFn)

theorem pvSeqMaskReadFn_len (b : PVFunc 0 1) (d wU wV capLen : ℕ) :
    pvSeqLenFn (pvSeqMaskReadFn b d wU wV capLen) = min (pvSeqLenFn wU) (pvSeqLenFn wV) := by
  rw [pvSeqMaskReadFn, pvSeqLenFn_encode, List.length_map, List.length_range]

theorem pvSeqMaskReadFn_get (b : PVFunc 0 1) (d wU wV capLen j : ℕ)
    (hj : j < min (pvSeqLenFn wU) (pvSeqLenFn wV)) :
    pvSeqGetFn (pvSeqMaskReadFn b d wU wV capLen) j =
      if pvSeqIsFn (pvSeqGetFn wU j) = 1 ∧
          pvSeqLenFn (pvSeqGetFn wU j) ≤ pvBoundPowFn b d (pvSeqGetFn wV j) ∧
          pvBoundPowFn b d (pvSeqGetFn wV j) ≤ capLen then
        pvSeqGetFn wU j
      else pvSeqEmptyFn := by
  rw [pvSeqMaskReadFn, pvSeqGetFn_encode, List.getD_eq_getElem _ _ (by simp [hj]),
    List.getElem_map, List.getElem_range]

theorem pvSeqLenFn_concat_maskRead_le (b : PVFunc 0 1) (d wU wV capLen : ℕ) :
    pvSeqLenFn (pvSeqConcatFn (pvSeqMaskReadFn b d wU wV capLen)) ≤
      pvSeqLenFn wU * capLen := by
  rw [pvSeqLenFn_concat, pvSeqMaskReadFn, pvSeqDecode_encode, List.map_map]
  have hbound : ∀ l : List ℕ, (∀ a ∈ l, a ≤ capLen) → l.sum ≤ l.length * capLen := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a as ih =>
      intro hall
      have h1 := hall a (List.mem_cons_self ..)
      have h2 := ih (fun x hx => hall x (List.mem_cons_of_mem a hx))
      simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  have hall : ∀ a ∈ ((List.range (min (pvSeqLenFn wU) (pvSeqLenFn wV))).map
      (pvSeqLenFn ∘ fun j =>
        let u := pvSeqGetFn wU j; let v := pvSeqGetFn wV j
        if pvSeqIsFn u = 1 ∧ pvSeqLenFn u ≤ pvBoundPowFn b d v ∧ pvBoundPowFn b d v ≤ capLen
        then u else pvSeqEmptyFn)), a ≤ capLen := by
    intro a ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
    simp only [Function.comp_apply]
    split_ifs with h
    · exact h.2.1.trans h.2.2
    · rw [pvSeqLenFn_empty]; exact Nat.zero_le _
  have hsum := hbound _ hall
  simp only [List.length_map, List.length_range] at hsum
  exact hsum.trans (Nat.mul_le_mul_right capLen (Nat.min_le_left _ _))

theorem computableInPolyTime_pvSeqMaskReadFn {b : PVFunc 0 1} (hb : IsValidBound b) (d : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => pvSeqMaskReadFn b d p.1 p.2.1 p.2.2)
      (encPair encNat (encPair encNat encNat)) encNat := by
  let enc3 := encPair encNat (encPair encNat encNat)
  have hwU : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.1) enc3 encNat :=
    ComputableInPolyTime.fst encNat (encPair encNat encNat)
  have hwV : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.1) enc3 encNat :=
    (ComputableInPolyTime.snd encNat (encPair encNat encNat)).fst'
  have hcap : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.2) enc3 encNat :=
    (ComputableInPolyTime.snd encNat (encPair encNat encNat)).snd'
  have hlen : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ => min (pvSeqLenFn p.1) (pvSeqLenFn p.2.1)) enc3 encUnary :=
    ComputableInPolyTime.unary_min.comp
      ((computableInPolyTime_pvSeqLenFn_unary.comp hwU).prod
        (computableInPolyTime_pvSeqLenFn_unary.comp hwV))
  have hmap : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ =>
        (List.range (min (pvSeqLenFn p.1) (pvSeqLenFn p.2.1))).map fun j =>
          let u := pvSeqGetFn p.1 j
          let v := pvSeqGetFn p.2.1 j
          if pvSeqIsFn u = 1 ∧ pvSeqLenFn u ≤ pvBoundPowFn b d v ∧
              pvBoundPowFn b d v ≤ p.2.2 then u else pvSeqEmptyFn)
      enc3 (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hlen) ?_
    have hp := ComputableInPolyTime.fst enc3 encUnary
    have hj := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd enc3 encUnary)
    have hu := computableInPolyTime_pvSeqGetFn.comp ((hwU.comp hp).prod hj)
    have hv := computableInPolyTime_pvSeqGetFn.comp ((hwV.comp hp).prod hj)
    have hbp := (computableInPolyTime_pvBoundPowFn hb d).comp hv
    have hc1 := ComputableInPolyTime.decide_eq'
      (computableInPolyTime_pvSeqIsFn.comp hu) (.const 1)
    have hc2 := ComputableInPolyTime.binary_le.comp
      ((computableInPolyTime_pvSeqLenFn.comp hu).prod hbp)
    have hc3 := ComputableInPolyTime.binary_le.comp (hbp.prod (hcap.comp hp))
    have hcond := ComputableInPolyTime.bool_and.comp
      (hc1.prod (ComputableInPolyTime.bool_and.comp (hc2.prod hc3)))
    exact (ComputableInPolyTime.ite' hcond hu (.const pvSeqEmptyFn)).of_enc_eq fun q =>
      congrArg encNat (by
        simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq])
  exact (computableInPolyTime_pvSeqEncode.comp hmap).of_enc_eq fun _ => rfl

/-- `PV_1` masking symbol for `Read_d` batching. -/
def pvSeqMaskRead (b : PVFunc 0 1) (hb : IsValidBound b) (d i : ℕ) : PVFunc i 3 :=
  pvTernary (pvSeqMaskReadFn b d) (computableInPolyTime_pvSeqMaskReadFn hb d)

theorem pvSeqMaskRead_fn (b : PVFunc 0 1) (hb : IsValidBound b) (d i : ℕ) (v : Fin 3 → ℕ) :
    (pvSeqMaskRead b hb d i).fn v = pvSeqMaskReadFn b d (v 0) (v 1) (v 2) :=
  pvTernary_fn (pvSeqMaskReadFn b d) (computableInPolyTime_pvSeqMaskReadFn hb d) v

/-- Unmask regrouped results of `Read_{c+d}`, restoring `0` on invalid entries. -/
def pvSeqUnmaskReadFn (b : PVFunc 0 1) (d reg wU wV : ℕ) : ℕ :=
  pvSeqEncode ((List.range (min (pvSeqLenFn wU) (pvSeqLenFn wV))).map fun j =>
    let u := pvSeqGetFn wU j
    let v := pvSeqGetFn wV j
    if pvSeqIsFn u = 1 ∧ pvSeqLenFn u ≤ pvBoundPowFn b d v then pvSeqGetFn reg j else 0)

theorem pvSeqUnmaskReadFn_is (b : PVFunc 0 1) (d reg wU wV : ℕ) :
    pvSeqIsFn (pvSeqUnmaskReadFn b d reg wU wV) = 1 :=
  pvSeqIsFn_encode _

theorem pvSeqUnmaskReadFn_len (b : PVFunc 0 1) (d reg wU wV : ℕ) :
    pvSeqLenFn (pvSeqUnmaskReadFn b d reg wU wV) = min (pvSeqLenFn wU) (pvSeqLenFn wV) := by
  rw [pvSeqUnmaskReadFn, pvSeqLenFn_encode, List.length_map, List.length_range]

theorem pvSeqUnmaskReadFn_get (b : PVFunc 0 1) (d reg wU wV j : ℕ)
    (hj : j < min (pvSeqLenFn wU) (pvSeqLenFn wV)) :
    pvSeqGetFn (pvSeqUnmaskReadFn b d reg wU wV) j =
      if pvSeqIsFn (pvSeqGetFn wU j) = 1 ∧
          pvSeqLenFn (pvSeqGetFn wU j) ≤ pvBoundPowFn b d (pvSeqGetFn wV j) then
        pvSeqGetFn reg j
      else 0 := by
  rw [pvSeqUnmaskReadFn, pvSeqGetFn_encode, List.getD_eq_getElem _ _ (by simp [hj]),
    List.getElem_map, List.getElem_range]

theorem computableInPolyTime_pvSeqUnmaskReadFn {b : PVFunc 0 1} (hb : IsValidBound b) (d : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => pvSeqUnmaskReadFn b d p.1 p.2.1 p.2.2)
      (encPair encNat (encPair encNat encNat)) encNat := by
  let enc3 := encPair encNat (encPair encNat encNat)
  have hreg : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.1) enc3 encNat :=
    ComputableInPolyTime.fst encNat (encPair encNat encNat)
  have hwU : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.1) enc3 encNat :=
    (ComputableInPolyTime.snd encNat (encPair encNat encNat)).fst'
  have hwV : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.2) enc3 encNat :=
    (ComputableInPolyTime.snd encNat (encPair encNat encNat)).snd'
  have hlen : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ => min (pvSeqLenFn p.2.1) (pvSeqLenFn p.2.2)) enc3 encUnary :=
    ComputableInPolyTime.unary_min.comp
      ((computableInPolyTime_pvSeqLenFn_unary.comp hwU).prod
        (computableInPolyTime_pvSeqLenFn_unary.comp hwV))
  have hmap : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ =>
        (List.range (min (pvSeqLenFn p.2.1) (pvSeqLenFn p.2.2))).map fun j =>
          let u := pvSeqGetFn p.2.1 j
          let v := pvSeqGetFn p.2.2 j
          if pvSeqIsFn u = 1 ∧ pvSeqLenFn u ≤ pvBoundPowFn b d v then
            pvSeqGetFn p.1 j
          else 0)
      enc3 (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hlen) ?_
    have hp := ComputableInPolyTime.fst enc3 encUnary
    have hj := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd enc3 encUnary)
    have hr := computableInPolyTime_pvSeqGetFn.comp ((hreg.comp hp).prod hj)
    have hu := computableInPolyTime_pvSeqGetFn.comp ((hwU.comp hp).prod hj)
    have hv := computableInPolyTime_pvSeqGetFn.comp ((hwV.comp hp).prod hj)
    have hbp := (computableInPolyTime_pvBoundPowFn hb d).comp hv
    have hc1 := ComputableInPolyTime.decide_eq'
      (computableInPolyTime_pvSeqIsFn.comp hu) (.const 1)
    have hc2 := ComputableInPolyTime.binary_le.comp
      ((computableInPolyTime_pvSeqLenFn.comp hu).prod hbp)
    have hcond := ComputableInPolyTime.bool_and.comp (hc1.prod hc2)
    exact (ComputableInPolyTime.ite' hcond hr (.const 0)).of_enc_eq fun q =>
      congrArg encNat (by
        simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq])
  exact (computableInPolyTime_pvSeqEncode.comp hmap).of_enc_eq fun _ => rfl

/-- `PV_1` unmasking symbol for `Read_d` batching. -/
def pvSeqUnmaskRead (b : PVFunc 0 1) (hb : IsValidBound b) (d i : ℕ) : PVFunc i 3 :=
  pvTernary (pvSeqUnmaskReadFn b d) (computableInPolyTime_pvSeqUnmaskReadFn hb d)

theorem pvSeqUnmaskRead_fn (b : PVFunc 0 1) (hb : IsValidBound b) (d i : ℕ) (v : Fin 3 → ℕ) :
    (pvSeqUnmaskRead b hb d i).fn v = pvSeqUnmaskReadFn b d (v 0) (v 1) (v 2) :=
  pvTernary_fn (pvSeqUnmaskReadFn b d) (computableInPolyTime_pvSeqUnmaskReadFn hb d) v

/-- Binary maximum `max a b` as a `PV_1` symbol. -/
def pvMax2 (i : ℕ) : PVFunc i 2 :=
  pvBinary max ((ComputableInPolyTime.ite' ComputableInPolyTime.binary_le
    (ComputableInPolyTime.snd encNat encNat)
    (ComputableInPolyTime.fst encNat encNat)).of_enc_eq fun p => congrArg encNat (by
      by_cases h : p.1 ≤ p.2 <;> simp [h, max_def]))

theorem pvMax2_fn (i : ℕ) (v : Fin 2 → ℕ) : (pvMax2 i).fn v = max (v 0) (v 1) :=
  pvBinary_fn max _ v

/-! ### Tuple packing for `k`-ary elementwise `PVFunc i k` application -/

/-- Pack a nonempty `Fin (n + 1)`-tuple of naturals using nested `pvPairFn`. -/
def packVec : ∀ {n : ℕ}, (Fin (n + 1) → ℕ) → ℕ
  | 0, v => v 0
  | _ + 1, v => pvPairFn (v 0) (packVec fun r => v r.succ)

theorem packVec_zero (v : Fin 1 → ℕ) : packVec v = v 0 := by rfl

theorem packVec_succ {n : ℕ} (v : Fin (n + 2) → ℕ) :
    packVec v = pvPairFn (v 0) (packVec fun r => v r.succ) := by rfl

/-- Unpack a nested `pvPairFn` code back into a `Fin (n + 1)`-tuple of naturals. -/
def unpackVec : ∀ (n : ℕ), ℕ → (Fin (n + 1) → ℕ)
  | 0, a => ![a]
  | n + 1, a => Fin.cons (pvFstFn a) (unpackVec n (pvSndFn a))

theorem unpackVec_packVec : ∀ {n : ℕ} (v : Fin (n + 1) → ℕ), unpackVec n (packVec v) = v
  | 0, v => by ext r; fin_cases r; rfl
  | n + 1, v => by
    ext r
    cases r using Fin.cases with
    | zero => simp [unpackVec, packVec, pvFstFn_pair]
    | succ r' =>
      simp only [unpackVec, packVec, Fin.cons_succ, pvSndFn_pair]
      exact congrFun (unpackVec_packVec (fun j => v j.succ)) r'

theorem computableInPolyTime_unpackVec :
    ∀ n : ℕ, ComputableInPolyTime (unpackVec n) encNat (encFinVec encNat (n + 1))
  | 0 => by
    have h := computableInPolyTime_finVec_mk (encIn := encNat) (enc := encNat) (k := 1)
      (g := fun _ a => a) (fun _ => ComputableInPolyTime.id')
    convert h using 1; funext a j; fin_cases j; rfl
  | n + 1 => by
    have ih := computableInPolyTime_unpackVec n
    have hhd : ComputableInPolyTime (fun a : ℕ => pvFstFn a) encNat encNat :=
      computableInPolyTime_pvFstFn
    have htl : ComputableInPolyTime (fun a : ℕ => unpackVec n (pvSndFn a))
        encNat (encFinVec encNat (n + 1)) :=
      ih.comp computableInPolyTime_pvSndFn
    have hof : ComputableInPolyTime (List.ofFn (α := ℕ) (n := n + 1))
        (encFinVec encNat (n + 1)) (encList encNat) :=
      ComputableInPolyTime.of_eq (fun v => (encFinVec_apply encNat (n + 1) v).symm)
    have hcons : ComputableInPolyTime
        (fun a : ℕ => pvFstFn a :: List.ofFn (unpackVec n (pvSndFn a))) encNat (encList encNat) :=
      ((ComputableInPolyTime.cons encNat).comp (hhd.prod (hof.comp htl))).of_enc_eq fun _ => rfl
    refine hcons.of_enc_eq fun a => ?_
    rw [encFinVec_apply, unpackVec, List.ofFn_succ]
    rfl

/-- Unary packed wrapper around any `(n + 1)`-ary `PVFunc i (n + 1)`. -/
def pvFuncPack {i n : ℕ} (g : PVFunc i (n + 1)) : PVFunc i 1 :=
  ⟨fun u => g.fn (unpackVec n (u 0)),
    g.computable.preprocess ((computableInPolyTime_unpackVec n).comp
      (computableInPolyTime_finVec_apply 0 0))⟩

theorem pvFuncPack_fn {i n : ℕ} (g : PVFunc i (n + 1)) (a : ℕ) :
    (pvFuncPack g).fn ![a] = g.fn (unpackVec n a) := by rfl

/-! ### Combining finite witness sets in a single model -/

/-- Combine a finite nonempty finset of terms inside a single model `M ⊨ T` using closure under
definition by cases by open formulas. -/
theorem combine_finset_in_model.{u, v} {L : FirstOrder.Language.{u, v}} {T : L.Theory}
    (hcases : ClosedUnderDefByCases T) {M : Type max u v} [L.Structure M] [M ⊨ T] [Nonempty M]
    {m : ℕ} {φ : L.BoundedFormula (Fin m) 1} (hφ : φ.IsQF)
    {ts : Finset (L.Term (Fin m))} (hne : ts.Nonempty)
    (hdisj : ∀ v : Fin m → M, ∃ t ∈ ts, φ.Realize v ![t.realize v]) :
    ∃ s : L.Term (Fin m), ∀ v : Fin m → M, φ.Realize v ![s.realize v] := by
  classical
  have hcomb : ∀ l : List (L.Term (Fin m)), l ≠ [] →
      ∃ s : L.Term (Fin m), ∀ v : Fin m → M,
        (∃ t ∈ l, φ.Realize v ![t.realize v]) → φ.Realize v ![s.realize v] := by
    intro l
    induction l with
    | nil => intro h; exact (h rfl).elim
    | cons t₁ rest ih =>
      intro _
      cases rest with
      | nil =>
        refine ⟨t₁, fun v ⟨t, ht, hreal⟩ => ?_⟩
        simp only [List.mem_singleton] at ht; rwa [← ht]
      | cons t₂ tail =>
        obtain ⟨s₂, hs₂⟩ := ih (List.cons_ne_nil t₂ tail)
        obtain ⟨s, hs⟩ := hcases m (substBound1 φ t₁) (isQF_substBound1 hφ t₁) t₁ s₂
        refine ⟨s, fun v ⟨t, ht, hreal⟩ => ?_⟩
        have hM := hs.realize_formula M (v := v)
        simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
          Formula.realize_equal, realize_substBound1] at hM
        rcases hM with ⟨h1, hseq⟩ | ⟨hnot1, hseq⟩
        · rwa [hseq]
        · rw [hseq]
          rcases List.mem_cons.mp ht with rfl | ht_rest
          · exact (hnot1 hreal).elim
          · exact hs₂ v ⟨t, ht_rest, hreal⟩
  obtain ⟨s, hs⟩ := hcomb ts.toList (by
    rw [ne_eq, Finset.toList_eq_nil]
    exact Finset.nonempty_iff_ne_empty.mp hne)
  exact ⟨s, fun v => hs v (by obtain ⟨t, ht, h⟩ := hdisj v; exact ⟨t, Finset.mem_toList.mpr ht, h⟩)⟩

/-- Canonical `PVLang i` term packing `(k + 1)` sequence variables via nested `pvSeqPairUp`. -/
def packLangTerm (i : ℕ) : ∀ (k : ℕ), (PVLang i).Term (Fin (k + 1) ⊕ Fin 0)
  | 0 => Term.var (Sum.inl 0)
  | k + 1 => pvFuncT (pvLangHom (Nat.zero_le i)) (pvSeqPairUp 0)
      ![Term.var (Sum.inl 0), (packLangTerm i k).relabel (Sum.map Fin.succ id)]

theorem packLangTerm_zero (i : ℕ) : packLangTerm i 0 = Term.var (Sum.inl 0) := by rfl

theorem packLangTerm_succ (i k : ℕ) :
    packLangTerm i (k + 1) = pvFuncT (pvLangHom (Nat.zero_le i)) (pvSeqPairUp 0)
      ![Term.var (Sum.inl 0), (packLangTerm i k).relabel (Sum.map Fin.succ id)] := by rfl

/-- Conjunction asserting equal sequence lengths across `Fin (k + 1)` terms. -/
def lenEqsForm (i n : ℕ) :
    ∀ k : ℕ, (Fin (k + 1) → (PVLang i).Term (Fin (n + 2) ⊕ Fin 0)) →
      (PVLang i).Formula (Fin (n + 2))
  | 0, _ => pvOneT (pvLangHom (Nat.zero_le i)) =' pvOneT (pvLangHom (Nat.zero_le i))
  | k + 1, ts =>
      (pvFuncT (pvLangHom (Nat.zero_le i)) (pvSeqLen 0) ![ts (Fin.last (k + 1))] ='
        pvFuncT (pvLangHom (Nat.zero_le i)) (pvSeqLen 0) ![ts 0]) ⊓
      lenEqsForm i n k (fun r => ts r.castSucc)

theorem lenEqsForm_isQF (i n : ℕ) :
    ∀ (k : ℕ) (ts : Fin (k + 1) → (PVLang i).Term (Fin (n + 2) ⊕ Fin 0)),
      (lenEqsForm i n k ts).IsQF
  | 0, _ => (BoundedFormula.IsAtomic.equal _ _).isQF
  | k + 1, _ => (BoundedFormula.IsAtomic.equal _ _).isQF.inf (lenEqsForm_isQF i n k _)

theorem lenEqsForm_realize.{u} {i n : ℕ} {N : Type u} [(PVLang i).Structure N] :
    ∀ (k : ℕ) (ts : Fin (k + 1) → (PVLang i).Term (Fin (n + 2) ⊕ Fin 0)) (u : Fin (n + 2) → N),
      (lenEqsForm i n k ts).Realize u ↔
        ∀ r : Fin (k + 1),
          Structure.funMap ((pvLangHom (Nat.zero_le i)).onFunction (pvSeqLen 0))
              ![(ts r).realize (Sum.elim u default)] =
            Structure.funMap ((pvLangHom (Nat.zero_le i)).onFunction (pvSeqLen 0))
              ![(ts 0).realize (Sum.elim u default)]
  | 0, ts, u => by
    constructor
    · intro _ r; fin_cases r; rfl
    · intro _; simp [lenEqsForm, Formula.Realize]
  | k + 1, ts, u => by
    rw [lenEqsForm, Formula.Realize, BoundedFormula.realize_inf]
    change (Formula.Realize _ u ∧ (lenEqsForm i n k (fun r => ts r.castSucc)).Realize u) ↔ _
    rw [lenEqsForm_realize k (fun r => ts r.castSucc) u]
    simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1]
    constructor
    · rintro ⟨hlast, hrest⟩ r
      refine Fin.lastCases hlast (fun r' => hrest r') r
    · intro hall; exact ⟨hall (Fin.last (k + 1)), fun r => hall r.castSucc⟩

end Papers.arxiv_2602_19934
