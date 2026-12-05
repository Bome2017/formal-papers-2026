module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keigo Oka, "Counting Linear Extensions
   Faster than $2^n$", arXiv:2608.19505, https://arxiv.org/abs/2608.19505. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19505.Defs
public import Papers.arxiv_2608_19505.ProfileDecoding
public import Papers.arxiv_2608_19505.DeadlineDP
public import Papers.arxiv_2608_19505.PatternEnumTM
public import Papers.arxiv_2608_19505.Branch2Bridge
public import Papers.arxiv_2608_19505.RadixMerge
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import Papers.arxiv_2608_19505.MaxAntichainTM
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic

/-!
# Branch 2 Stage 2b: Deadline-DP Transition Expansion

This module implements the single-state transition expander `expandBranch2` for the Branch 2
deadline dynamic program (transitions (i) and (ii) of `main.tex`, Section 4), certifies its
polynomial-time computability on a multi-tape Turing machine, and proves exact weighted agreement
with `deadlineStep` and `transWeight`.

## Main definitions

* `expandBranch2`: polynomial-time transition expander emitting all outgoing `(nextKey, weight)`
  entries from a bit-encoded deadline-DP state `(R, (I, q))`.

## Main results

* `expandBranch2_mem_props`, `length_expandBranch2_le`: key-length, weight-growth, and fan-out
  bounds for `expandBranch2`.
* `expandBranch2_polyTime`: multi-tape TM polynomial-time certificate for `expandBranch2`.
* `mem_reachableLayer_core_and_queue_le`: structural bounds on reachable deadline-DP states.
* `expandBranch2_sound_and_weight`: exact agreement between `expandBranch2` and `transWeight`.
-/

public section

namespace Papers.arxiv_2608_19505

open Turing.MultiTapeTM

section Branch2Expansion

/-- One-state transition expander for the Branch 2 deadline dynamic program:
- Transition (i): for each deadline class `idx ∈ {0, …, s}` with `q[idx] > 0`, decrement `q[idx]`
  with weight `w * q[idx]`.
- Transition (ii): for each core element `x = xs[ci]` not yet in `I` whose $P_R$-predecessors in
  `core B` all lie in `I` and whose finite deadline queue (if `x ∈ corePlus B`) is `0`, insert
  `x` into `I`, update `q` by `releasedCountList(I ∪ {x}) - releasedCountList(I)`, with weight
  `w`. -/
def expandBranch2 (p : Branch2Ctx × Entry) : List Entry :=
  let ctx := p.1
  let key := p.2.1
  let w := p.2.2
  let M := ctx.1
  let maskB := ctx.2
  let n := M.length
  let bw := bwOf n
  let xs := coreList M maskB
  let xPlus := corePlusList M maskB
  let k := xs.length
  let s := xPlus.length
  if key.length == branch2KeyLen ctx then
    let profBits := key.take (s * bw)
    let iBits := (key.drop (s * bw)).take k
    let qBits := key.drop (s * bw + k)
    let q := unpackList n (s + 1) bw qBits
    match decodeProfileBits ctx profBits with
    | none => []
    | some g =>
      let tc := patternTCOfCtx ctx g
      if isAcyclicMat tc then
        let trans1 := ((List.range (s + 1)).filter fun idx => !(q.getD idx 0 == 0)).map
          fun idx =>
            let c := q.getD idx 0
            let q' := (List.range (s + 1)).map fun j => if j == idx then c - 1 else q.getD j 0
            (profBits ++ iBits ++ packList bw q', w * c)
        let rOld := releasedCountList ctx g iBits
        let canInsert : ℕ → Bool := fun ci =>
          !(iBits.getD ci false) &&
          ((List.range k).all fun cj =>
            !((tc.getD (xs.getD cj 0) []).getD (xs.getD ci 0) false) || iBits.getD cj false) &&
          ((List.range s).all fun j =>
            !(xPlus.getD j 0 == xs.getD ci 0) || (q.getD (j + 1) 0 == 0))
        let trans2 := ((List.range k).filter canInsert).map fun ci =>
          let iBits' := (List.range k).map fun idx =>
            if idx == ci then true else iBits.getD idx false
          let rNew := releasedCountList ctx g iBits'
          let q' := (List.range (s + 1)).map fun j =>
            q.getD j 0 + rNew.getD j 0 - rOld.getD j 0
          (profBits ++ iBits' ++ packList bw q', w)
        trans1 ++ trans2
      else []
  else []

/-- Every entry emitted by `expandBranch2` has key length `branch2KeyLen ctx` and weight at most
`e.2 * (ctx.1.length + 1)`. -/
theorem expandBranch2_mem_props {ctx : Branch2Ctx} {e e' : Entry}
    (he' : e' ∈ expandBranch2 (ctx, e)) :
    e'.1.length = branch2KeyLen ctx ∧ e'.2 ≤ e.2 * (ctx.1.length + 1) := by
  unfold expandBranch2 at he'
  dsimp only at he'
  split_ifs at he' with hlen
  · have hlenEq : e.1.length = branch2KeyLen ctx := beq_iff_eq.mp hlen
    rw [branch2KeyLen_eq] at hlenEq
    cases hdec : decodeProfileBits ctx (e.1.take ((corePlusList ctx.1 ctx.2).length *
        bwOf ctx.1.length)) with
    | none => simp only [hdec, List.not_mem_nil] at he'
    | some g =>
      simp only [hdec] at he'
      split_ifs at he' with hacyc
      · rw [List.mem_append] at he'
        rcases he' with h1 | h2
        · rw [List.mem_map] at h1
          obtain ⟨idx, _, rfl⟩ := h1
          refine ⟨?_, ?_⟩
          · rw [branch2KeyLen_eq]
            simp only [List.length_append, List.length_take, List.length_drop, length_packList,
              List.length_map, List.length_range]
            omega
          · have hqLe : (unpackList ctx.1.length ((corePlusList ctx.1 ctx.2).length + 1)
                (bwOf ctx.1.length) (e.1.drop ((corePlusList ctx.1 ctx.2).length *
                  bwOf ctx.1.length + (coreList ctx.1 ctx.2).length))).getD idx 0 ≤
                ctx.1.length := by
              rw [List.getD_eq_getElem?_getD]
              cases hg : (unpackList ctx.1.length ((corePlusList ctx.1 ctx.2).length + 1)
                  (bwOf ctx.1.length) (e.1.drop ((corePlusList ctx.1 ctx.2).length *
                    bwOf ctx.1.length + (coreList ctx.1 ctx.2).length)))[idx]? with
              | none => simp
              | some v =>
                simp only [Option.getD_some]
                exact mem_unpackList_le (List.mem_of_getElem? hg)
            exact Nat.mul_le_mul_left e.2 (Nat.le_succ_of_le hqLe)
        · rw [List.mem_map] at h2
          obtain ⟨ci, _, rfl⟩ := h2
          refine ⟨?_, Nat.le_mul_of_pos_right e.2 (Nat.succ_pos _)⟩
          rw [branch2KeyLen_eq]
          simp only [List.length_append, List.length_take, length_packList, List.length_map,
            List.length_range]
          omega
      · cases he'
  · cases he'

/-- Fan-out bound: `expandBranch2 (ctx, e)` emits at most `s + 1 + k` entries. -/
theorem length_expandBranch2_le (ctx : Branch2Ctx) (e : Entry) :
    (expandBranch2 (ctx, e)).length ≤
      (corePlusList ctx.1 ctx.2).length + 1 + (coreList ctx.1 ctx.2).length := by
  unfold expandBranch2
  dsimp only
  split_ifs
  · cases decodeProfileBits ctx _ with
    | none => simp
    | some g =>
      dsimp only
      split_ifs
      · rw [List.length_append, List.length_map, List.length_map]
        calc _ ≤ (List.range ((corePlusList ctx.1 ctx.2).length + 1)).length +
              (List.range (coreList ctx.1 ctx.2).length).length :=
            Nat.add_le_add (List.length_filter_le _ _) (List.length_filter_le _ _)
          _ = (corePlusList ctx.1 ctx.2).length + 1 + (coreList ctx.1 ctx.2).length := by simp
      · simp
  · simp

/-- `expandBranch2` is computable in polynomial time on a multi-tape Turing machine. -/
theorem expandBranch2_polyTime :
    ComputableInPolyTime expandBranch2
      (encPair (encPair (encList encBits) encBits) encEntry) (encList encEntry) := by
  let encCtx := encPair (encList encBits) encBits
  let encIn := encPair encCtx encEntry
  have hCtx : ComputableInPolyTime (fun p : Branch2Ctx × Entry => p.1) encIn encCtx :=
    ComputableInPolyTime.fst encCtx encEntry
  have hKey : ComputableInPolyTime (fun p : Branch2Ctx × Entry => p.2.1) encIn encBits :=
    (ComputableInPolyTime.fst encBits encNat).comp (ComputableInPolyTime.snd encCtx encEntry)
  have hW : ComputableInPolyTime (fun p : Branch2Ctx × Entry => p.2.2) encIn encNat :=
    (ComputableInPolyTime.snd encBits encNat).comp (ComputableInPolyTime.snd encCtx encEntry)
  have hM : ComputableInPolyTime (fun p : Branch2Ctx × Entry => p.1.1) encIn (encList encBits) :=
    (ComputableInPolyTime.fst (encList encBits) encBits).comp hCtx
  have hn : ComputableInPolyTime (fun p : Branch2Ctx × Entry => p.1.1.length) encIn encUnary :=
    (ComputableInPolyTime.length_list encBits).comp hM
  have hbw : ComputableInPolyTime (fun p : Branch2Ctx × Entry => bwOf p.1.1.length)
      encIn encUnary := bwOf_polyTime.comp hn
  have hxs := coreList_polyTime.comp hCtx
  have hxPlus := corePlusList_polyTime.comp hCtx
  have hk := (ComputableInPolyTime.length_list encUnary).comp hxs
  have hs := (ComputableInPolyTime.length_list encUnary).comp hxPlus
  have hs1 := ComputableInPolyTime.unary_add' hs (ComputableInPolyTime.const 1)
  have hsbw := ComputableInPolyTime.unary_mul' hs hbw
  have hsbwk := ComputableInPolyTime.unary_add' hsbw hk
  have hKeyLen := branch2KeyLen_polyTime.comp hCtx
  have hLenKey : ComputableInPolyTime (fun p : Branch2Ctx × Entry => p.2.1.length)
      encIn encUnary :=
    (ComputableInPolyTime.length_list encBool).comp (ComputableInPolyTime.bitsToList.comp hKey)
  have hLenCond := ComputableInPolyTime.beq hLenKey hKeyLen
  have hProfBits := ComputableInPolyTime.bitsTakeWithInput hKey hsbw
  have hiBits := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hKey hsbw) hk
  have hqBits := ComputableInPolyTime.bitsDropWithInput hKey hsbwk
  have hq := unpackList_polyTime.comp ((hn.prod hs1).prod (hbw.prod hqBits))
  have hDec := decodeProfileBits_polyTime.comp (hCtx.prod hProfBits)
  let bodyFn : (Branch2Ctx × Entry) → List ℕ → List Entry := fun p g =>
    let ctx := p.1
    let key := p.2.1
    let w := p.2.2
    let bw := bwOf ctx.1.length
    let xs := coreList ctx.1 ctx.2
    let xPlus := corePlusList ctx.1 ctx.2
    let k := xs.length
    let s := xPlus.length
    let profBits := key.take (s * bw)
    let iBits := (key.drop (s * bw)).take k
    let q := unpackList ctx.1.length (s + 1) bw (key.drop (s * bw + k))
    let tc := patternTCOfCtx ctx g
    if isAcyclicMat tc then
      let trans1 := ((List.range (s + 1)).filter fun idx => !(q.getD idx 0 == 0)).map fun idx =>
        let c := q.getD idx 0
        let q' := (List.range (s + 1)).map fun j => if j == idx then c - 1 else q.getD j 0
        (profBits ++ iBits ++ packList bw q', w * c)
      let rOld := releasedCountList ctx g iBits
      let canInsert : ℕ → Bool := fun ci =>
        !(iBits.getD ci false) &&
        ((List.range k).all fun cj =>
          !((tc.getD (xs.getD cj 0) []).getD (xs.getD ci 0) false) || iBits.getD cj false) &&
        ((List.range s).all fun j =>
          !(xPlus.getD j 0 == xs.getD ci 0) || (q.getD (j + 1) 0 == 0))
      let trans2 := ((List.range k).filter canInsert).map fun ci =>
        let iBits' := (List.range k).map fun idx =>
          if idx == ci then true else iBits.getD idx false
        let rNew := releasedCountList ctx g iBits'
        let q' := (List.range (s + 1)).map fun j =>
          q.getD j 0 + rNew.getD j 0 - rOld.getD j 0
        (profBits ++ iBits' ++ packList bw q', w)
      trans1 ++ trans2
    else []
  have hBody : ComputableInPolyTime (fun r : (Branch2Ctx × Entry) × List ℕ => bodyFn r.1 r.2)
      (encPair encIn (encList encUnary)) (encList encEntry) := by
    let encQ := encPair encIn (encList encUnary)
    have hFst := ComputableInPolyTime.fst encIn (encList encUnary)
    have hCtx' := hCtx.comp hFst
    have hW' := hW.comp hFst
    have hbw' := hbw.comp hFst
    have hxs' := hxs.comp hFst
    have hxPlus' := hxPlus.comp hFst
    have hk' := hk.comp hFst
    have hs' := hs.comp hFst
    have hs1' := hs1.comp hFst
    have hProfBits' := hProfBits.comp hFst
    have hiBits' := hiBits.comp hFst
    have hq' := hq.comp hFst
    have hg' := ComputableInPolyTime.snd encIn (encList encUnary)
    have htc := patternTCOfCtx_polyTime.comp (hCtx'.prod hg')
    have hAcyc := isAcyclicMat_polyTime.comp htc
    have hRangeS1 := ComputableInPolyTime.range.comp hs1'
    -- Transition (i)
    have hTrans1 : ComputableInPolyTime
        (fun r : (Branch2Ctx × Entry) × List ℕ =>
          let bw := bwOf r.1.1.1.length
          let s := (corePlusList r.1.1.1 r.1.1.2).length
          let k := (coreList r.1.1.1 r.1.1.2).length
          let profBits := r.1.2.1.take (s * bw)
          let iBits := (r.1.2.1.drop (s * bw)).take k
          let q := unpackList r.1.1.1.length (s + 1) bw (r.1.2.1.drop (s * bw + k))
          ((List.range (s + 1)).filter fun idx => !(q.getD idx 0 == 0)).map fun idx =>
            let c := q.getD idx 0
            let q' := (List.range (s + 1)).map fun j => if j == idx then c - 1 else q.getD j 0
            (profBits ++ iBits ++ packList bw q', r.1.2.2 * c))
        encQ (encList encEntry) := by
      have hFilt : ComputableInPolyTime
          (fun r : (Branch2Ctx × Entry) × List ℕ =>
            let bw := bwOf r.1.1.1.length
            let s := (corePlusList r.1.1.1 r.1.1.2).length
            let k := (coreList r.1.1.1 r.1.1.2).length
            let q := unpackList r.1.1.1.length (s + 1) bw (r.1.2.1.drop (s * bw + k))
            (List.range (s + 1)).filter fun idx => !(q.getD idx 0 == 0))
          encQ (encList encUnary) := by
        refine ComputableInPolyTime.filterWithInput hRangeS1 ?_
        have hq1 := hq'.comp (ComputableInPolyTime.fst encQ encUnary)
        have hidx := ComputableInPolyTime.snd encQ encUnary
        have hc := (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp (hq1.prod hidx)
        exact ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.beq hc (ComputableInPolyTime.const 0))
      refine ComputableInPolyTime.mapWithInput hFilt ?_
      let encR := encPair encQ encUnary
      have hR1 := ComputableInPolyTime.fst encQ encUnary
      have hidx := ComputableInPolyTime.snd encQ encUnary
      have hbw1 := hbw'.comp hR1
      have hs11 := hs1'.comp hR1
      have hProf1 := hProfBits'.comp hR1
      have hi1 := hiBits'.comp hR1
      have hq1 := hq'.comp hR1
      have hW1 := hW'.comp hR1
      have hc := (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp (hq1.prod hidx)
      have hqNew : ComputableInPolyTime
          (fun t : ((Branch2Ctx × Entry) × List ℕ) × ℕ =>
            let bw := bwOf t.1.1.1.1.length
            let s := (corePlusList t.1.1.1.1 t.1.1.1.2).length
            let k := (coreList t.1.1.1.1 t.1.1.1.2).length
            let q := unpackList t.1.1.1.1.length (s + 1) bw (t.1.1.2.1.drop (s * bw + k))
            (List.range (s + 1)).map fun j =>
              if j == t.2 then q.getD t.2 0 - 1 else q.getD j 0)
          encR (encList encUnary) := by
        refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hs11) ?_
        have hF := ComputableInPolyTime.fst encR encUnary
        have hj := ComputableInPolyTime.snd encR encUnary
        have hcSub := ComputableInPolyTime.unary_sub' (hc.comp hF) (ComputableInPolyTime.const 1)
        have hqj := (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp
          ((hq1.comp hF).prod hj)
        exact ComputableInPolyTime.ite (ComputableInPolyTime.beq hj (hidx.comp hF)) hcSub hqj
      have hKeyOut := ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.bitsAppend hProf1 hi1) (packList_polyTime.comp (hbw1.prod hqNew))
      have hWOut := ComputableInPolyTime.binary_mul.comp
        (hW1.prod (ComputableInPolyTime.unary_to_binary.comp hc))
      exact hKeyOut.prod hWOut
    -- Transition (ii)
    have hrOld := releasedCountList_polyTime.comp (hCtx'.prod (hg'.prod hiBits'))
    have hTrans2 : ComputableInPolyTime
        (fun r : (Branch2Ctx × Entry) × List ℕ =>
          let ctx := r.1.1
          let key := r.1.2.1
          let bw := bwOf ctx.1.length
          let xs := coreList ctx.1 ctx.2
          let xPlus := corePlusList ctx.1 ctx.2
          let k := xs.length
          let s := xPlus.length
          let profBits := key.take (s * bw)
          let iBits := (key.drop (s * bw)).take k
          let q := unpackList ctx.1.length (s + 1) bw (key.drop (s * bw + k))
          let tc := patternTCOfCtx ctx r.2
          let rOld := releasedCountList ctx r.2 iBits
          let canInsert : ℕ → Bool := fun ci =>
            !(iBits.getD ci false) &&
            ((List.range k).all fun cj =>
              !((tc.getD (xs.getD cj 0) []).getD (xs.getD ci 0) false) || iBits.getD cj false) &&
            ((List.range s).all fun j =>
              !(xPlus.getD j 0 == xs.getD ci 0) || (q.getD (j + 1) 0 == 0))
          ((List.range k).filter canInsert).map fun ci =>
            let iBits' := (List.range k).map fun idx =>
              if idx == ci then true else iBits.getD idx false
            let rNew := releasedCountList ctx r.2 iBits'
            let q' := (List.range (s + 1)).map fun j =>
              q.getD j 0 + rNew.getD j 0 - rOld.getD j 0
            (profBits ++ iBits' ++ packList bw q', r.1.2.2))
        encQ (encList encEntry) := by
      have hFilt : ComputableInPolyTime
          (fun r : (Branch2Ctx × Entry) × List ℕ =>
            let ctx := r.1.1
            let key := r.1.2.1
            let bw := bwOf ctx.1.length
            let xs := coreList ctx.1 ctx.2
            let xPlus := corePlusList ctx.1 ctx.2
            let k := xs.length
            let s := xPlus.length
            let iBits := (key.drop (s * bw)).take k
            let q := unpackList ctx.1.length (s + 1) bw (key.drop (s * bw + k))
            let tc := patternTCOfCtx ctx r.2
            (List.range k).filter fun ci =>
              !(iBits.getD ci false) &&
              ((List.range k).all fun cj =>
                !((tc.getD (xs.getD cj 0) []).getD (xs.getD ci 0) false) || iBits.getD cj false) &&
              ((List.range s).all fun j =>
                !(xPlus.getD j 0 == xs.getD ci 0) || (q.getD (j + 1) 0 == 0)))
          encQ (encList encUnary) := by
        refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hk') ?_
        let encR := encPair encQ encUnary
        have hF := ComputableInPolyTime.fst encQ encUnary
        have hci := ComputableInPolyTime.snd encQ encUnary
        have hxs1 := hxs'.comp hF
        have hxPlus1 := hxPlus'.comp hF
        have hk1 := hk'.comp hF
        have hs1_ := hs'.comp hF
        have hi1 := hiBits'.comp hF
        have hq1 := hq'.comp hF
        have htc1 := htc.comp hF
        have hxci := (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp (hxs1.prod hci)
        have hc1 := ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.bitsGetDWithInput hi1 hci false)
        have hc2 : ComputableInPolyTime
            (fun t : ((Branch2Ctx × Entry) × List ℕ) × ℕ =>
              let ctx := t.1.1.1
              let bw := bwOf ctx.1.length
              let xs := coreList ctx.1 ctx.2
              let s := (corePlusList ctx.1 ctx.2).length
              let iBits := (t.1.1.2.1.drop (s * bw)).take xs.length
              let tc := patternTCOfCtx ctx t.1.2
              (List.range xs.length).all fun cj =>
                !((tc.getD (xs.getD cj 0) []).getD (xs.getD t.2 0) false) || iBits.getD cj false)
            encR encBool := by
          refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hk1) ?_
          have hF2 := ComputableInPolyTime.fst encR encUnary
          have hcj := ComputableInPolyTime.snd encR encUnary
          have hxcj := (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp
            ((hxs1.comp hF2).prod hcj)
          have hrow := (ComputableInPolyTime.listGetD (encA := encBits) []).comp
            ((htc1.comp hF2).prod hxcj)
          have hEdge := ComputableInPolyTime.bitsGetDWithInput hrow (hxci.comp hF2) false
          have hIn := ComputableInPolyTime.bitsGetDWithInput (hi1.comp hF2) hcj false
          exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hEdge) hIn
        have hc3 : ComputableInPolyTime
            (fun t : ((Branch2Ctx × Entry) × List ℕ) × ℕ =>
              let ctx := t.1.1.1
              let bw := bwOf ctx.1.length
              let xs := coreList ctx.1 ctx.2
              let xPlus := corePlusList ctx.1 ctx.2
              let q := unpackList ctx.1.length (xPlus.length + 1) bw
                (t.1.1.2.1.drop (xPlus.length * bw + xs.length))
              (List.range xPlus.length).all fun j =>
                !(xPlus.getD j 0 == xs.getD t.2 0) || (q.getD (j + 1) 0 == 0))
            encR encBool := by
          refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hs1_) ?_
          have hF2 := ComputableInPolyTime.fst encR encUnary
          have hj := ComputableInPolyTime.snd encR encUnary
          have hxpj := (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp
            ((hxPlus1.comp hF2).prod hj)
          have hEq := ComputableInPolyTime.beq hxpj (hxci.comp hF2)
          have hj1 := ComputableInPolyTime.unary_add' hj (ComputableInPolyTime.const 1)
          have hqj1 := (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp
            ((hq1.comp hF2).prod hj1)
          exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hEq)
            (ComputableInPolyTime.beq hqj1 (ComputableInPolyTime.const 0))
        exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hc1 hc2) hc3
      refine ComputableInPolyTime.mapWithInput hFilt ?_
      let encR := encPair encQ encUnary
      have hF := ComputableInPolyTime.fst encQ encUnary
      have hci := ComputableInPolyTime.snd encQ encUnary
      have hCtx1 := hCtx'.comp hF
      have hg1 := hg'.comp hF
      have hbw1 := hbw'.comp hF
      have hk1 := hk'.comp hF
      have hs11 := hs1'.comp hF
      have hProf1 := hProfBits'.comp hF
      have hi1 := hiBits'.comp hF
      have hq1 := hq'.comp hF
      have hrOld1 := hrOld.comp hF
      have hW1 := hW'.comp hF
      have hiNew : ComputableInPolyTime
          (fun t : ((Branch2Ctx × Entry) × List ℕ) × ℕ =>
            let ctx := t.1.1.1
            let bw := bwOf ctx.1.length
            let k := (coreList ctx.1 ctx.2).length
            let s := (corePlusList ctx.1 ctx.2).length
            let iBits := (t.1.1.2.1.drop (s * bw)).take k
            (List.range k).map fun idx => if idx == t.2 then true else iBits.getD idx false)
          encR encBits := by
        refine ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp hk1) ?_
        have hF2 := ComputableInPolyTime.fst encR encUnary
        have hidx := ComputableInPolyTime.snd encR encUnary
        exact ComputableInPolyTime.ite (ComputableInPolyTime.beq hidx (hci.comp hF2))
          (ComputableInPolyTime.const true)
          (ComputableInPolyTime.bitsGetDWithInput (hi1.comp hF2) hidx false)
      have hrNew := releasedCountList_polyTime.comp (hCtx1.prod (hg1.prod hiNew))
      have hqNew : ComputableInPolyTime
          (fun t : ((Branch2Ctx × Entry) × List ℕ) × ℕ =>
            let ctx := t.1.1.1
            let bw := bwOf ctx.1.length
            let k := (coreList ctx.1 ctx.2).length
            let s := (corePlusList ctx.1 ctx.2).length
            let iBits := (t.1.1.2.1.drop (s * bw)).take k
            let q := unpackList ctx.1.length (s + 1) bw (t.1.1.2.1.drop (s * bw + k))
            let iBits' := (List.range k).map fun idx =>
              if idx == t.2 then true else iBits.getD idx false
            let rOld := releasedCountList ctx t.1.2 iBits
            let rNew := releasedCountList ctx t.1.2 iBits'
            (List.range (s + 1)).map fun j => q.getD j 0 + rNew.getD j 0 - rOld.getD j 0)
          encR (encList encUnary) := by
        refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hs11) ?_
        have hF2 := ComputableInPolyTime.fst encR encUnary
        have hj := ComputableInPolyTime.snd encR encUnary
        have hqj := (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp
          ((hq1.comp hF2).prod hj)
        have hrNj := (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp
          ((hrNew.comp hF2).prod hj)
        have hrOj := (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp
          ((hrOld1.comp hF2).prod hj)
        exact ComputableInPolyTime.unary_sub' (ComputableInPolyTime.unary_add' hqj hrNj) hrOj
      have hKeyOut := ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.bitsAppend hProf1 hiNew) (packList_polyTime.comp (hbw1.prod hqNew))
      exact hKeyOut.prod hW1
    have hThen := (ComputableInPolyTime.listAppend encEntry).comp (hTrans1.prod hTrans2)
    have hNil : ComputableInPolyTime (fun _ : (Branch2Ctx × Entry) × List ℕ => ([] : List Entry))
        encQ (encList encEntry) := ComputableInPolyTime.const []
    exact ComputableInPolyTime.ite hAcyc hThen hNil
  have hElim := ComputableInPolyTime.optionElimWithInput
    (encA := encIn) (encB := encList encUnary) (encC := encList encEntry)
    (value := fun p => decodeProfileBits p.1 (p.2.1.take ((corePlusList p.1.1 p.1.2).length *
      bwOf p.1.1.length)))
    (fallback := fun _ => ([] : List Entry)) (body := bodyFn)
    hDec (ComputableInPolyTime.const []) hBody
  have hFull := ComputableInPolyTime.ite hLenCond hElim (ComputableInPolyTime.const [])
  convert hFull using 1
  funext p
  unfold expandBranch2
  dsimp only [Function.comp_apply, bodyFn]
  split_ifs
  · cases decodeProfileBits p.1 _ <;> rfl
  · rfl

/-! ## Exact weighted correspondence with `deadlineStep` and `transWeight` -/

/-- Every reachable state `st ∈ reachableLayer B R m` has a core ideal `st.ideal` and all queue
counters bounded by `Q.n`. -/
theorem mem_reachableLayer_core_and_queue_le {Q : FinitePoset} {B : Finset Q.Elem}
    (hB : IsAntichain (· ≤ ·) (B : Set Q.Elem)) {R : Pattern B} (hR : R.IsConsistent B)
    {m : ℕ} {st : DeadlineState B} (hs : st ∈ reachableLayer B R m) :
    IsCoreIdeal B R st.ideal ∧ ∀ c : DeadlineClass B, st.queue c ≤ Q.n := by
  classical
  obtain ⟨J, hJ, _, rfl⟩ := exists_ideal_of_mem_reachableLayer hB hR m st hs
  refine ⟨isCoreIdeal_idealProjection hR hJ, fun c => ?_⟩
  obtain ⟨_, hqNone, hqSome, _⟩ := mem_reachableLayer_bounds hB hR hs
  cases c with
  | none =>
    refine hqNone.trans ?_
    rw [← card_filter_deadline_none B R]
    exact (Finset.card_le_univ _).trans_eq Q.card_elem
  | some u =>
    refine (hqSome u).trans ?_
    rw [patternProfile_eq]
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_attach]
    exact (Finset.card_le_univ _).trans_eq Q.card_elem

private theorem listWeight_of_nodup {L : List Entry} (hnd : (L.map Prod.fst).Nodup)
    {k : List Bool} {v : ℕ} (hmem : (k, v) ∈ L) : listWeight L k = v := by
  rw [listWeight_eq]
  induction L with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hrest
    · have hrestNil : rest.filter (fun x => decide (x.1 = k)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp only [decide_eq_true_eq]
        intro hEq
        exact hnd.1 (List.mem_map.mpr ⟨x, hx, hEq⟩)
      simp [hrestNil]
    · have hne : a.1 ≠ k := fun hEq => hnd.1 (hEq ▸ List.mem_map_of_mem hrest)
      have hdec : decide (a.1 = k) = false := decide_eq_false hne
      simp only [List.filter_cons, hdec, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2 hrest

private theorem listWeight_of_not_mem {L : List Entry} {k : List Bool}
    (hnot : ∀ e ∈ L, e.1 ≠ k) : listWeight L k = 0 := by
  rw [listWeight_eq]
  have hf : L.filter (fun x => decide (x.1 = k)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp only [decide_eq_true_eq]
    exact hnot x hx
  simp [hf]

/-- **Exact transition agreement for `expandBranch2`:** from any encoded reachable state
`(R, st)` at layer `m` with weight `w`, every emitted entry encodes a state in layer `m + 1` of
the same pattern `R`, and the list weight of any encoded target `(R', st')` equals
`w * transWeight B R st st'` when `R = R'` and `0` when `R ≠ R'`. -/
theorem expandBranch2_sound_and_weight (P : FinitePoset) :
    let Q := orientPoset P
    let B := orientAntichain P
    let maskB := maxAntichainMask P
    let hmask := (orientAntichain_spec P).2.2.2.2.2
    ∀ (m : ℕ) (R : Pattern B) (_ : R.IsConsistent B) (st : DeadlineState B),
      st ∈ reachableLayer B R m → ∀ (w : ℕ),
      (∀ e' ∈ expandBranch2 (orientCtx P, (encodeBranch2State Q B maskB hmask R st, w)),
        ∃ st' ∈ reachableLayer B R (m + 1),
          e'.1 = encodeBranch2State Q B maskB hmask R st') ∧
      (∀ (st' : DeadlineState B),
        st'.ideal ⊆ core B → (∀ c, st'.queue c ≤ Q.n) →
        listWeight (expandBranch2 (orientCtx P, (encodeBranch2State Q B maskB hmask R st, w)))
          (encodeBranch2State Q B maskB hmask R st') =
          w * transWeight B R st st') ∧
      (∀ (R' : Pattern B), R'.IsConsistent B → R ≠ R' → ∀ (st' : DeadlineState B),
        st'.ideal ⊆ core B → (∀ c, st'.queue c ≤ Q.n) →
        listWeight (expandBranch2 (orientCtx P, (encodeBranch2State Q B maskB hmask R st, w)))
          (encodeBranch2State Q B maskB hmask R' st') = 0) := by
  classical
  dsimp only
  intro m R hR st hst w
  let Q := orientPoset P
  let B := orientAntichain P
  let maskB := maxAntichainMask P
  obtain ⟨hB, _, _, _, _, hmask⟩ := orientAntichain_spec P
  obtain ⟨hCoreI, hqLe⟩ := mem_reachableLayer_core_and_queue_le hB hR hst
  have hIsub : st.ideal ⊆ core B := (isCoreIdeal_iff.mp hCoreI).1
  let bw := bwOf Q.n
  let xs := coreList Q.adjMatrix maskB
  let xPlus := corePlusList Q.adjMatrix maskB
  let k := xs.length
  let s := xPlus.length
  let profBits := packList bw (profileListOfPattern Q B maskB hmask R)
  let iBits := idealBitsOfCore Q B maskB hmask st.ideal
  let qList := queueListOfState Q B maskB hmask st
  let qBits := packList bw qList
  let key := encodeBranch2State Q B maskB hmask R st
  have hpLen : profBits.length = s * bw := by
    simp [profBits, length_packList, length_profileListOfPattern, s, xPlus]
  have hiLen : iBits.length = k := length_idealBitsOfCore Q B maskB hmask st.ideal
  have hqLen : qBits.length = (s + 1) * bw := by
    simp [qBits, qList, length_packList, length_queueListOfState, s, xPlus]
  have hKeyEq : key = profBits ++ iBits ++ qBits :=
    encodeBranch2State_eq Q B maskB hmask R st
  have hKeyLen : key.length = branch2KeyLen (Q.adjMatrix, maskB) :=
    length_encodeBranch2State Q B maskB hmask R st
  have hTakeProf : key.take (s * bw) = profBits := by
    rw [hKeyEq, List.append_assoc, List.take_left' hpLen]
  have hDropTakeI : (key.drop (s * bw)).take k = iBits := by
    rw [hKeyEq, List.append_assoc, List.drop_left' hpLen, List.take_left' hiLen]
  have hDropQ : key.drop (s * bw + k) = qBits := by
    have hpref : (profBits ++ iBits).length = s * bw + k := by simp [hpLen, hiLen]
    rw [hKeyEq, List.drop_left' hpref]
  have hUnpQ : unpackList Q.n (s + 1) bw qBits = qList := by
    have hcap : ∀ v ∈ qList, v ≤ Q.n := fun _ hv =>
      mem_queueListOfState_le Q B maskB hmask hqLe hv
    have hlen : qList.length = s + 1 := length_queueListOfState Q B maskB hmask st
    simpa [qBits, hlen] using unpackList_packList (cap := Q.n) (bw := bw) hcap
      (fun v hv => lt_two_pow_bwOf (hcap v hv))
  let g := choiceListOfPattern Q B maskB hmask R
  let tc := patternTCOfCtx (Q.adjMatrix, maskB) g
  have hDec : decodeProfileBits (Q.adjMatrix, maskB) profBits = some g :=
    decodeProfileBits_of_consistent Q B maskB hmask hR
  have hAcyc : isAcyclicMat tc = true :=
    (isAcyclicMat_patternTCOfCtx_iff Q B maskB hmask R).mpr hR
  -- Simplify `expandBranch2 (orientCtx P, (key, w))` to `trans1 ++ trans2`.
  let trans1 : List Entry := ((List.range (s + 1)).filter fun idx => !(qList.getD idx 0 == 0)).map
    fun idx =>
      let c := qList.getD idx 0
      let q' := (List.range (s + 1)).map fun j => if j == idx then c - 1 else qList.getD j 0
      (profBits ++ iBits ++ packList bw q', w * c)
  let rOld := releasedCountList (Q.adjMatrix, maskB) g iBits
  let canInsert : ℕ → Bool := fun ci =>
    !(iBits.getD ci false) &&
    ((List.range k).all fun cj =>
      !((tc.getD (xs.getD cj 0) []).getD (xs.getD ci 0) false) || iBits.getD cj false) &&
    ((List.range s).all fun j =>
      !(xPlus.getD j 0 == xs.getD ci 0) || (qList.getD (j + 1) 0 == 0))
  let trans2 : List Entry := ((List.range k).filter canInsert).map fun ci =>
    let iBits' := (List.range k).map fun idx => if idx == ci then true else iBits.getD idx false
    let rNew := releasedCountList (Q.adjMatrix, maskB) g iBits'
    let q' := (List.range (s + 1)).map fun j => qList.getD j 0 + rNew.getD j 0 - rOld.getD j 0
    (profBits ++ iBits' ++ packList bw q', w)
  have hExpEq : expandBranch2 (orientCtx P, (key, w)) = trans1 ++ trans2 := by
    unfold expandBranch2
    dsimp only
    rw [orientCtx_eq P]
    dsimp only
    rw [show (orientPoset P).adjMatrix = Q.adjMatrix from rfl,
      show maxAntichainMask P = maskB from rfl,
      hKeyLen, beq_self_eq_true, ite_eq_left rfl, Q.length_adjMatrix]
    change (match decodeProfileBits (Q.adjMatrix, maskB) (key.take (s * bw)) with
      | none => []
      | some g' =>
        if isAcyclicMat (patternTCOfCtx (Q.adjMatrix, maskB) g') then _ else []) = _
    rw [hTakeProf, hDec]
    dsimp only
    rw [ite_eq_left_iff.mpr fun h => (h hAcyc).elim]
    simp only [hDropTakeI, hDropQ, hUnpQ, trans1, trans2, rOld, canInsert, tc, g, bw, xs, xPlus,
      k, s, profBits, iBits, qList]
  -- Helper: map `idx < s + 1` to `DeadlineClass B`.
  let idxToClass : ∀ idx, idx < s + 1 → DeadlineClass B := fun idx hidx =>
    if h0 : idx = 0 then none
    else some (corePlusEquiv Q B maskB hmask
      ⟨idx - 1, by dsimp only [s, xPlus] at hidx; omega⟩)
  have hqAtIdx : ∀ idx (hidx : idx < s + 1),
      qList.getD idx 0 = st.queue (idxToClass idx hidx) := fun idx hidx => by
    cases idx with
    | zero =>
      simp only [idxToClass, ↓reduceDIte]
      exact queueListOfState_getD_zero Q B maskB hmask st
    | succ j =>
      simp only [idxToClass, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      exact queueListOfState_getD_succ Q B maskB hmask st
        ⟨j, by dsimp only [s, xPlus] at hidx; omega⟩
  have hTrans1Elem : ∀ idx (hidx : idx < s + 1), 0 < st.queue (idxToClass idx hidx) →
      let c := idxToClass idx hidx
      let st' : DeadlineState B := ⟨st.ideal, Function.update st.queue c (st.queue c - 1)⟩
      deadlineStep B R st (Sum.inl c) = some (st', st.queue c) ∧
      ((List.range (s + 1)).map fun j =>
        if j == idx then qList.getD idx 0 - 1 else qList.getD j 0) =
        queueListOfState Q B maskB hmask st' := by
    intro idx hidx hpos
    refine ⟨?_, ?_⟩
    · rw [deadlineStep_inl, ite_eq_left_iff.mpr fun h => (h hpos).elim]
    · apply List.ext_getElem (by simp [length_queueListOfState, s, xPlus])
      intro j hj₁ hj₂
      have hj : j < s + 1 := by simpa using hj₁
      simp only [List.getElem_map, List.getElem_range]
      have hRhs : (queueListOfState Q B maskB hmask
          ⟨st.ideal, Function.update st.queue (idxToClass idx hidx)
            (st.queue (idxToClass idx hidx) - 1)⟩)[j]'hj₂ =
          (Function.update st.queue (idxToClass idx hidx)
            (st.queue (idxToClass idx hidx) - 1)) (idxToClass j hj) := by
        let st' : DeadlineState B := ⟨st.ideal, Function.update st.queue (idxToClass idx hidx)
            (st.queue (idxToClass idx hidx) - 1)⟩
        have hget : (queueListOfState Q B maskB hmask st')[j]'hj₂ =
            (queueListOfState Q B maskB hmask st').getD j 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₂, Option.getD_some]
        rw [hget]
        cases j with
        | zero =>
          simp only [idxToClass, ↓reduceDIte]
          exact queueListOfState_getD_zero Q B maskB hmask st'
        | succ j' =>
          simp only [idxToClass, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
          exact queueListOfState_getD_succ Q B maskB hmask st'
            ⟨j', by dsimp only [s, xPlus] at hj; omega⟩
      rw [hRhs, hqAtIdx idx hidx, hqAtIdx j hj]
      by_cases hji : j = idx
      · subst hji
        simp only [beq_self_eq_true, ↓reduceIte, Function.update_self]
      · have hbeq : (j == idx) = false := beq_false_of_ne hji
        have hneC : idxToClass j hj ≠ idxToClass idx hidx := by
          intro hEq
          cases j with
          | zero =>
            cases idx with
            | zero => exact hji rfl
            | succ idx' => simp [idxToClass] at hEq
          | succ j' =>
            cases idx with
            | zero => simp [idxToClass] at hEq
            | succ idx' =>
              simp only [idxToClass, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel,
                Option.some.injEq] at hEq
              have := (corePlusEquiv Q B maskB hmask).injective hEq
              exact hji (congrArg (· + 1) (congrArg Fin.val this))
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Function.update_of_ne hneC]
  -- Characterization of `canInsert ci` for `ci < k`.
  have hCanInsert : ∀ ci (hci : ci < k),
      canInsert ci = true ↔
        let x := (coreEquiv Q B maskB hmask ⟨ci, hci⟩).1
        x ∉ st.ideal ∧ IsCoreIdeal B R (insert x st.ideal) ∧
          ∀ hx : x ∈ corePlus B, st.queue (some ⟨x, hx⟩) = 0 := by
    intro ci hci
    let x := (coreEquiv Q B maskB hmask ⟨ci, hci⟩).1
    have hxC : x ∈ core B := (coreEquiv Q B maskB hmask ⟨ci, hci⟩).2
    have hxVal : xs.getD ci 0 = x.val.val := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hci, Option.getD_some]
      exact (coreEquiv_val Q B maskB hmask ⟨ci, hci⟩).symm
    dsimp only [canInsert]
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.all_eq_true]
    have hc1 : iBits.getD ci false = false ↔ x ∉ st.ideal := by
      rw [idealBitsOfCore_getD Q B maskB hmask st.ideal ⟨ci, hci⟩, decide_eq_false_iff_not]
    have hc2 : (∀ cj ∈ List.range k,
        (!((tc.getD (xs.getD cj 0) []).getD (xs.getD ci 0) false) || iBits.getD cj false) = true) ↔
        IsCoreIdeal B R (insert x st.ideal) := by
      rw [isCoreIdeal_iff]
      constructor
      · intro hall
        refine ⟨Finset.insert_subset hxC hIsub, fun y hyC z hzIns hyz => ?_⟩
        rcases Finset.mem_insert.mp hzIns with rfl | hzI
        · let cj := (coreEquiv Q B maskB hmask).symm ⟨y, hyC⟩
          have hcj := hall cj.val (List.mem_range.mpr cj.isLt)
          rw [Bool.or_eq_true, Bool.not_eq_true'] at hcj
          have hyEq : coreEquiv Q B maskB hmask cj = ⟨y, hyC⟩ :=
            (coreEquiv Q B maskB hmask).apply_symm_apply ⟨y, hyC⟩
          have hxcj : xs.getD cj.val 0 = y.val.val := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem cj.isLt, Option.getD_some,
              ← coreEquiv_val Q B maskB hmask cj, hyEq]
          have htcTrue : (tc.getD y.val.val []).getD x.val.val false = true :=
            (patternTCOfCtx_getD_iff Q B maskB hmask R y.val.isLt x.val.isLt).mpr hyz
          rw [hxcj, hxVal, htcTrue] at hcj
          rcases hcj with hf | hi
          · cases hf
          · rw [idealBitsOfCore_getD Q B maskB hmask st.ideal cj, hyEq] at hi
            exact Finset.mem_insert_of_mem (of_decide_eq_true hi)
        · exact Finset.mem_insert_of_mem ((isCoreIdeal_iff.mp hCoreI).2 y hyC z hzI hyz)
      · rintro ⟨_, hcl⟩ cj hcjR
        have hcj : cj < k := List.mem_range.mp hcjR
        let yE := coreEquiv Q B maskB hmask ⟨cj, hcj⟩
        have hxcj : xs.getD cj 0 = yE.1.val.val := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcj, Option.getD_some]
          exact (coreEquiv_val Q B maskB hmask ⟨cj, hcj⟩).symm
        rw [hxcj, hxVal, Bool.or_eq_true, Bool.not_eq_true']
        by_cases htcTrue : (tc.getD yE.1.val.val []).getD x.val.val false = true
        · right
          have hyx : patternTC B R yE.1 x :=
            (patternTCOfCtx_getD_iff Q B maskB hmask R yE.1.val.isLt x.val.isLt).mp htcTrue
          have hyIns : yE.1 ∈ insert x st.ideal := hcl yE.1 yE.2 x (Finset.mem_insert_self _ _) hyx
          rcases Finset.mem_insert.mp hyIns with hEq | hyI
          · rw [hEq] at hyx
            exact ((Pattern.isConsistent_iff.mp hR) x hyx).elim
          · rw [idealBitsOfCore_getD Q B maskB hmask st.ideal ⟨cj, hcj⟩]
            exact decide_eq_true hyI
        · left
          exact Bool.eq_false_iff.mpr htcTrue
    have hc3 : (∀ j ∈ List.range s,
        (!(xPlus.getD j 0 == xs.getD ci 0) || (qList.getD (j + 1) 0 == 0)) = true) ↔
        ∀ hx : x ∈ corePlus B, st.queue (some ⟨x, hx⟩) = 0 := by
      constructor
      · intro hall hxP
        let jF := (corePlusEquiv Q B maskB hmask).symm ⟨x, hxP⟩
        have hj := hall jF.val (List.mem_range.mpr jF.isLt)
        rw [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at hj
        have hxpEq : corePlusEquiv Q B maskB hmask jF = ⟨x, hxP⟩ :=
          (corePlusEquiv Q B maskB hmask).apply_symm_apply ⟨x, hxP⟩
        have hxpj : xPlus.getD jF.val 0 = x.val.val := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem jF.isLt, Option.getD_some,
            ← corePlusEquiv_val Q B maskB hmask jF, hxpEq]
        rw [hxpj, hxVal] at hj
        rcases hj with hne | hq0
        · exact (hne rfl).elim
        · rw [queueListOfState_getD_succ Q B maskB hmask st jF, hxpEq] at hq0
          exact hq0
      · intro hq0 j hjR
        have hj : j < s := List.mem_range.mp hjR
        rw [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq]
        have hxpj : xPlus.getD j 0 = (corePlusEquiv Q B maskB hmask ⟨j, hj⟩).1.val.val := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
          exact (corePlusEquiv_val Q B maskB hmask ⟨j, hj⟩).symm
        rw [hxpj, hxVal]
        by_cases hEq : (corePlusEquiv Q B maskB hmask ⟨j, hj⟩).1.val.val = x.val.val
        · right
          have hxEq : (corePlusEquiv Q B maskB hmask ⟨j, hj⟩).1 = x :=
            FinitePoset.Elem.ext (Fin.ext hEq)
          have hxP : x ∈ corePlus B := hxEq ▸ (corePlusEquiv Q B maskB hmask ⟨j, hj⟩).2
          have hsub : corePlusEquiv Q B maskB hmask ⟨j, hj⟩ = ⟨x, hxP⟩ := Subtype.ext hxEq
          rw [queueListOfState_getD_succ Q B maskB hmask st ⟨j, hj⟩, hsub]
          exact hq0 hxP
        · exact Or.inl hEq
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨hc1.mp h1, hc2.mp h2, hc3.mp h3⟩,
      fun ⟨h1, h2, h3⟩ => ⟨⟨hc1.mpr h1, hc2.mpr h2⟩, hc3.mpr h3⟩⟩
  have hTrans2Elem : ∀ ci (hci : ci < k), canInsert ci = true →
      let x := (coreEquiv Q B maskB hmask ⟨ci, hci⟩).1
      let I' := insert x st.ideal
      let st' : DeadlineState B :=
        ⟨I', fun c => st.queue c + releasedCount B R I' c - releasedCount B R st.ideal c⟩
      deadlineStep B R st (Sum.inr x) = some (st', 1) ∧
      ((List.range k).map fun idx => if idx == ci then true else iBits.getD idx false) =
        idealBitsOfCore Q B maskB hmask I' ∧
      ((List.range (s + 1)).map fun j =>
        qList.getD j 0 +
          (releasedCountList (Q.adjMatrix, maskB) g
            ((List.range k).map fun idx => if idx == ci then true else iBits.getD idx false)).getD
            j 0 - rOld.getD j 0) =
        queueListOfState Q B maskB hmask st' := by
    intro ci hci hcan
    obtain ⟨hxNotI, hCoreIns, hq0⟩ := (hCanInsert ci hci).mp hcan
    let x := (coreEquiv Q B maskB hmask ⟨ci, hci⟩).1
    have hxC : x ∈ core B := (coreEquiv Q B maskB hmask ⟨ci, hci⟩).2
    have hiNew : ((List.range k).map fun idx => if idx == ci then true else iBits.getD idx false) =
        idealBitsOfCore Q B maskB hmask (insert x st.ideal) := by
      apply List.ext_getElem (by simp [length_idealBitsOfCore, k, xs])
      intro idx hidx₁ hidx₂
      have hidx : idx < k := by simpa using hidx₁
      simp only [List.getElem_map, List.getElem_range]
      have hRhs : (idealBitsOfCore Q B maskB hmask (insert x st.ideal))[idx]'hidx₂ =
          decide ((coreEquiv Q B maskB hmask ⟨idx, hidx⟩).1 ∈ insert x st.ideal) := by
        have h1 := idealBitsOfCore_getD Q B maskB hmask (insert x st.ideal) ⟨idx, hidx⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx₂, Option.getD_some] at h1
        exact h1
      rw [hRhs]
      by_cases hEq : idx = ci
      · subst hEq
        simp only [beq_self_eq_true, ↓reduceIte]
        exact (decide_eq_true (Finset.mem_insert_self x st.ideal)).symm
      · have hbeq : (idx == ci) = false := beq_false_of_ne hEq
        have hneX : (coreEquiv Q B maskB hmask ⟨idx, hidx⟩).1 ≠ x := fun h =>
          hEq (congrArg Fin.val ((coreEquiv Q B maskB hmask).injective (Subtype.ext h)))
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, hneX, false_or]
        exact idealBitsOfCore_getD Q B maskB hmask st.ideal ⟨idx, hidx⟩
    refine ⟨deadlineStep_inr_of_valid ⟨hxC, hxNotI, hCoreIns, hq0⟩, hiNew, ?_⟩
    rw [hiNew]
    have hrOldEq := releasedCountList_eq Q B maskB hmask R st.ideal
    have hrNewEq := releasedCountList_eq Q B maskB hmask R (insert x st.ideal)
    apply List.ext_getElem (by simp [length_queueListOfState, s, xPlus])
    intro j hj₁ hj₂
    have hj : j < s + 1 := by simpa using hj₁
    simp only [List.getElem_map, List.getElem_range]
    let st' : DeadlineState B :=
      ⟨insert x st.ideal,
        fun c => st.queue c + releasedCount B R (insert x st.ideal) c -
          releasedCount B R st.ideal c⟩
    have hRhs : (queueListOfState Q B maskB hmask st')[j]'hj₂ =
        (queueListOfState Q B maskB hmask st').getD j 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₂, Option.getD_some]
    rw [hRhs, hqAtIdx j hj]
    cases j with
    | zero =>
      simp only [idxToClass, ↓reduceDIte]
      rw [queueListOfState_getD_zero]
      dsimp only [rOld, st']
      rw [hrOldEq, hrNewEq]
      simp
    | succ j' =>
      have hj' : j' < (corePlusList Q.adjMatrix maskB).length := by
        dsimp only [s, xPlus] at hj; omega
      simp only [idxToClass, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      rw [queueListOfState_getD_succ Q B maskB hmask st' ⟨j', hj'⟩]
      dsimp only [rOld, st']
      rw [hrOldEq, hrNewEq]
      simp only [List.getD_cons_succ]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj']), Option.getD_some,
        List.getElem_map, List.getElem_finRange,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj']), Option.getD_some,
        List.getElem_map, List.getElem_finRange]
      simp only [Fin.cast_mk]
  -- Exact membership characterization of `trans1 ++ trans2`.
  have hMemIff : ∀ e' : Entry, e' ∈ trans1 ++ trans2 ↔
      ∃ (a : DeadlineAction B) (st' : DeadlineState B) (wStep : ℕ),
        deadlineStep B R st a = some (st', wStep) ∧
        e' = (encodeBranch2State Q B maskB hmask R st', w * wStep) := by
    intro e'
    rw [List.mem_append]
    constructor
    · rintro (h1 | h2)
      · rw [List.mem_map] at h1
        obtain ⟨idx, hidxF, rfl⟩ := h1
        obtain ⟨hidxR, hposB⟩ := List.mem_filter.mp hidxF
        have hidx : idx < s + 1 := List.mem_range.mp hidxR
        rw [Bool.not_eq_true', beq_eq_false_iff_ne, hqAtIdx idx hidx] at hposB
        have hpos : 0 < st.queue (idxToClass idx hidx) := Nat.pos_of_ne_zero hposB
        obtain ⟨hstep, hqEq⟩ := hTrans1Elem idx hidx hpos
        refine ⟨Sum.inl (idxToClass idx hidx), _, st.queue (idxToClass idx hidx), hstep, ?_⟩
        dsimp only
        rw [hqEq, hqAtIdx idx hidx, encodeBranch2State_eq]
      · rw [List.mem_map] at h2
        obtain ⟨ci, hciF, rfl⟩ := h2
        obtain ⟨hciR, hcan⟩ := List.mem_filter.mp hciF
        have hci : ci < k := List.mem_range.mp hciR
        obtain ⟨hstep, hiEq, hqEq⟩ := hTrans2Elem ci hci hcan
        refine ⟨Sum.inr (coreEquiv Q B maskB hmask ⟨ci, hci⟩).1, _, 1, hstep, ?_⟩
        dsimp only
        rw [hqEq, hiEq, Nat.mul_one, encodeBranch2State_eq]
    · rintro ⟨a, st', wStep, hstep, rfl⟩
      cases a with
      | inl c =>
        rw [deadlineStep_inl] at hstep
        split_ifs at hstep with hpos
        injection hstep with hpair
        have hst'Eq : st' = ⟨st.ideal, Function.update st.queue c (st.queue c - 1)⟩ :=
          (Prod.mk.inj hpair).1.symm
        have hwEq : wStep = st.queue c := (Prod.mk.inj hpair).2.symm
        subst hst'Eq; subst hwEq
        left
        rw [List.mem_map]
        cases c with
        | none =>
          have h0 : 0 < s + 1 := Nat.succ_pos s
          have hclass0 : idxToClass 0 h0 = none := by simp [idxToClass]
          have hpos0 : 0 < st.queue (idxToClass 0 h0) := hclass0.symm ▸ hpos
          obtain ⟨_, hqEq⟩ := hTrans1Elem 0 h0 hpos0
          refine ⟨0, List.mem_filter.mpr ⟨List.mem_range.mpr h0, ?_⟩, ?_⟩
          · rw [Bool.not_eq_true', beq_eq_false_iff_ne, hqAtIdx 0 h0]
            exact Nat.ne_of_gt hpos0
          · dsimp only
            rw [hqEq, hqAtIdx 0 h0, hclass0, encodeBranch2State_eq]
        | some u =>
          let jF := (corePlusEquiv Q B maskB hmask).symm u
          have hj1 : jF.val + 1 < s + 1 := Nat.succ_lt_succ jF.isLt
          have hclass : idxToClass (jF.val + 1) hj1 = some u := by
            simp only [idxToClass, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel,
              Option.some.injEq]
            exact (corePlusEquiv Q B maskB hmask).apply_symm_apply u
          have hpos' : 0 < st.queue (idxToClass (jF.val + 1) hj1) := hclass.symm ▸ hpos
          obtain ⟨_, hqEq⟩ := hTrans1Elem (jF.val + 1) hj1 hpos'
          refine ⟨jF.val + 1, List.mem_filter.mpr ⟨List.mem_range.mpr hj1, ?_⟩, ?_⟩
          · rw [Bool.not_eq_true', beq_eq_false_iff_ne, hqAtIdx (jF.val + 1) hj1]
            exact Nat.ne_of_gt hpos'
          · dsimp only
            rw [hqEq, hqAtIdx (jF.val + 1) hj1, hclass, encodeBranch2State_eq]
      | inr x =>
        obtain ⟨⟨hxC, hxNotI, hCoreIns, hq0⟩, hst'Eq, hwEq⟩ := deadlineStep_inr_eq_some_iff.mp hstep
        subst hst'Eq; subst hwEq
        right
        rw [List.mem_map]
        let ci := (coreEquiv Q B maskB hmask).symm ⟨x, hxC⟩
        have hxEq : (coreEquiv Q B maskB hmask ci).1 = x :=
          congrArg Subtype.val ((coreEquiv Q B maskB hmask).apply_symm_apply ⟨x, hxC⟩)
        have hcan : canInsert ci.val = true := by
          rw [hCanInsert ci.val ci.isLt]
          dsimp only
          have hEq : (coreEquiv Q B maskB hmask ⟨ci.val, ci.isLt⟩).1 = x := by
            simpa only [Fin.eta] using hxEq
          rw [hEq]
          exact ⟨hxNotI, hCoreIns, hq0⟩
        obtain ⟨_, hiEq, hqEq⟩ := hTrans2Elem ci.val ci.isLt hcan
        refine ⟨ci.val, List.mem_filter.mpr ⟨List.mem_range.mpr ci.isLt, hcan⟩, ?_⟩
        dsimp only
        have hEq : (coreEquiv Q B maskB hmask ⟨ci.val, ci.isLt⟩).1 = x := by
          simpa only [Fin.eta] using hxEq
        rw [hqEq, hiEq, hEq, Nat.mul_one, encodeBranch2State_eq]
  -- Nodup of `(trans1 ++ trans2).map Prod.fst`.
  have hNodup : ((trans1 ++ trans2).map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    have hnd1 : (trans1.map Prod.fst).Nodup := by
      rw [List.map_map]
      refine (List.nodup_range.filter _).map_on ?_
      intro idx₁ h₁ idx₂ h₂ hEq
      have hi₁ : idx₁ < s + 1 := List.mem_range.mp (List.mem_filter.mp h₁).1
      have hi₂ : idx₂ < s + 1 := List.mem_range.mp (List.mem_filter.mp h₂).1
      have hp₁ : 0 < st.queue (idxToClass idx₁ hi₁) := by
        have hb := (List.mem_filter.mp h₁).2
        rw [Bool.not_eq_true', beq_eq_false_iff_ne, hqAtIdx idx₁ hi₁] at hb
        exact Nat.pos_of_ne_zero hb
      have hp₂ : 0 < st.queue (idxToClass idx₂ hi₂) := by
        have hb := (List.mem_filter.mp h₂).2
        rw [Bool.not_eq_true', beq_eq_false_iff_ne, hqAtIdx idx₂ hi₂] at hb
        exact Nat.pos_of_ne_zero hb
      obtain ⟨hstep₁, hq₁⟩ := hTrans1Elem idx₁ hi₁ hp₁
      obtain ⟨hstep₂, hq₂⟩ := hTrans1Elem idx₂ hi₂ hp₂
      have hs₁ : (⟨st.ideal, Function.update st.queue (idxToClass idx₁ hi₁)
          (st.queue (idxToClass idx₁ hi₁) - 1)⟩ : DeadlineState B) ∈ reachableLayer B R (m + 1) :=
        mem_reachableLayer_succ.mpr ⟨st, hst, _, _, hstep₁⟩
      have hs₂ : (⟨st.ideal, Function.update st.queue (idxToClass idx₂ hi₂)
          (st.queue (idxToClass idx₂ hi₂) - 1)⟩ : DeadlineState B) ∈ reachableLayer B R (m + 1) :=
        mem_reachableLayer_succ.mpr ⟨st, hst, _, _, hstep₂⟩
      obtain ⟨hc₁, hql₁⟩ := mem_reachableLayer_core_and_queue_le hB hR hs₁
      obtain ⟨hc₂, hql₂⟩ := mem_reachableLayer_core_and_queue_le hB hR hs₂
      dsimp only [Function.comp_apply] at hEq
      rw [hq₁, hq₂] at hEq
      have hstEq := (encodeBranch2State_inj Q B maskB hmask hR hR
        (isCoreIdeal_iff.mp hc₁).1 (isCoreIdeal_iff.mp hc₂).1 hql₁ hql₂
        (by simpa only [encodeBranch2State_eq] using hEq)).2
      rw [hstEq] at hstep₁
      have hactEq := (deadlineStep_inj_state hstep₁ hstep₂).1
      have hcEq := Sum.inl.inj hactEq
      cases idx₁ with
      | zero =>
        cases idx₂ with
        | zero => rfl
        | succ j₂ => simp [idxToClass] at hcEq
      | succ j₁ =>
        cases idx₂ with
        | zero => simp [idxToClass] at hcEq
        | succ j₂ =>
          simp only [idxToClass, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel,
            Option.some.injEq] at hcEq
          exact congrArg (· + 1) (congrArg Fin.val ((corePlusEquiv Q B maskB hmask).injective hcEq))
    have hnd2 : (trans2.map Prod.fst).Nodup := by
      rw [List.map_map]
      refine (List.nodup_range.filter _).map_on ?_
      intro ci₁ h₁ ci₂ h₂ hEq
      have hc₁Lt : ci₁ < k := List.mem_range.mp (List.mem_filter.mp h₁).1
      have hc₂Lt : ci₂ < k := List.mem_range.mp (List.mem_filter.mp h₂).1
      obtain ⟨hstep₁, hi₁, hq₁⟩ := hTrans2Elem ci₁ hc₁Lt (List.mem_filter.mp h₁).2
      obtain ⟨hstep₂, hi₂, hq₂⟩ := hTrans2Elem ci₂ hc₂Lt (List.mem_filter.mp h₂).2
      have hs₁ := mem_reachableLayer_succ.mpr ⟨st, hst, _, _, hstep₁⟩
      have hs₂ := mem_reachableLayer_succ.mpr ⟨st, hst, _, _, hstep₂⟩
      obtain ⟨hco₁, hql₁⟩ := mem_reachableLayer_core_and_queue_le hB hR hs₁
      obtain ⟨hco₂, hql₂⟩ := mem_reachableLayer_core_and_queue_le hB hR hs₂
      dsimp only [Function.comp_apply] at hEq
      rw [hq₁, hi₁, hq₂, hi₂] at hEq
      have hstEq := (encodeBranch2State_inj Q B maskB hmask hR hR
        (isCoreIdeal_iff.mp hco₁).1 (isCoreIdeal_iff.mp hco₂).1 hql₁ hql₂
        (by simpa only [encodeBranch2State_eq] using hEq)).2
      rw [hstEq] at hstep₁
      have hxEq := Sum.inr.inj (deadlineStep_inj_state hstep₁ hstep₂).1
      exact congrArg Fin.val ((coreEquiv Q B maskB hmask).injective (Subtype.ext hxEq))
    refine ⟨hnd1, hnd2, ?_⟩
    intro k₁ hk₁ k₂ hk₂ hEq
    subst hEq
    rw [List.mem_map] at hk₁ hk₂
    obtain ⟨e₁, he₁, rfl⟩ := hk₁
    obtain ⟨e₂, he₂, hkEq⟩ := hk₂
    obtain ⟨idx₁, h₁, rfl⟩ := List.mem_map.mp he₁
    obtain ⟨ci₂, h₂, rfl⟩ := List.mem_map.mp he₂
    have hi₁ : idx₁ < s + 1 := List.mem_range.mp (List.mem_filter.mp h₁).1
    have hp₁ : 0 < st.queue (idxToClass idx₁ hi₁) := by
      have hb := (List.mem_filter.mp h₁).2
      rw [Bool.not_eq_true', beq_eq_false_iff_ne, hqAtIdx idx₁ hi₁] at hb
      exact Nat.pos_of_ne_zero hb
    have hc₂Lt : ci₂ < k := List.mem_range.mp (List.mem_filter.mp h₂).1
    obtain ⟨hstep₁, hq₁⟩ := hTrans1Elem idx₁ hi₁ hp₁
    obtain ⟨hstep₂, hi₂, hq₂⟩ := hTrans2Elem ci₂ hc₂Lt (List.mem_filter.mp h₂).2
    have hs₁ := mem_reachableLayer_succ.mpr ⟨st, hst, _, _, hstep₁⟩
    have hs₂ := mem_reachableLayer_succ.mpr ⟨st, hst, _, _, hstep₂⟩
    obtain ⟨hco₁, hql₁⟩ := mem_reachableLayer_core_and_queue_le hB hR hs₁
    obtain ⟨hco₂, hql₂⟩ := mem_reachableLayer_core_and_queue_le hB hR hs₂
    dsimp only at hkEq
    rw [hq₁, hq₂, hi₂] at hkEq
    have hstEq :=
      (encodeBranch2State_inj Q B maskB hmask hR hR
        (isCoreIdeal_iff.mp hco₂).1 (isCoreIdeal_iff.mp hco₁).1 hql₂ hql₁
        (by simpa only [encodeBranch2State_eq] using hkEq)).2
    rw [hstEq] at hstep₂
    have hactEq := (deadlineStep_inj_state hstep₂ hstep₁).1
    cases hactEq
  rw [hExpEq]
  refine ⟨?_, ?_, ?_⟩
  · intro e' he'
    obtain ⟨a, st', wStep, hstep, rfl⟩ := (hMemIff e').mp he'
    exact ⟨st', mem_reachableLayer_succ.mpr ⟨st, hst, a, wStep, hstep⟩, rfl⟩
  · intro st' hI' hq'
    by_cases hex : ∃ a wStep, deadlineStep B R st a = some (st', wStep)
    · obtain ⟨a, wStep, hstep⟩ := hex
      have hmem : (encodeBranch2State Q B maskB hmask R st', w * wStep) ∈ trans1 ++ trans2 :=
        (hMemIff _).mpr ⟨a, st', wStep, hstep, rfl⟩
      rw [listWeight_of_nodup hNodup hmem, transWeight_eq_of_step hstep]
    · push Not at hex
      rw [transWeight_eq_zero_of_forall hex, Nat.mul_zero]
      refine listWeight_of_not_mem fun e' he' heq => ?_
      obtain ⟨a, st'', wStep, hstep, rfl⟩ := (hMemIff e').mp he'
      have hs'' := mem_reachableLayer_succ.mpr ⟨st, hst, a, wStep, hstep⟩
      obtain ⟨hco'', hql''⟩ := mem_reachableLayer_core_and_queue_le hB hR hs''
      have hstEq :=
        (encodeBranch2State_inj Q B maskB hmask hR hR (isCoreIdeal_iff.mp hco'').1 hI' hql'' hq'
          heq).2
      subst hstEq
      exact hex a wStep hstep
  · intro R' hR' hReq st' hI' hq'
    refine listWeight_of_not_mem fun e' he' heq => ?_
    obtain ⟨a, st'', wStep, hstep, rfl⟩ := (hMemIff e').mp he'
    have hs'' := mem_reachableLayer_succ.mpr ⟨st, hst, a, wStep, hstep⟩
    obtain ⟨hco'', hql''⟩ := mem_reachableLayer_core_and_queue_le hB hR hs''
    have hReq' :=
      (encodeBranch2State_inj Q B maskB hmask hR hR' (isCoreIdeal_iff.mp hco'').1 hI' hql'' hq'
        heq).1
    exact hReq hReq'

end Branch2Expansion

end Papers.arxiv_2608_19505
