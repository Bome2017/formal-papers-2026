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
public import Papers.arxiv_2608_19505.ProfileDecodingTM
public import Papers.arxiv_2608_19505.DeadlineDP
public import Papers.arxiv_2608_19505.PatternEnumTM
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic

/-!
# Concrete-to-Abstract Semantic Bridge for Branch 2

This module defines the Branch 2 context `(M, maskB)`, key-length layout, concrete released-count
computation, packed-profile decoder, transitive-closure wrapper, and canonical bijections and
injective bitstring state encoding linking concrete list representations to `Pattern B` and
`DeadlineState B`.

## Main definitions

* `Branch2Ctx`, `branch2KeyLen`: Branch 2 context `(M, maskB)` and fixed DP key bit-length.
* `isReleasedByBits`, `releasedCountList`: concrete computation of $A_c(I)$ from bit-encoded
  core ideals.
* `decodeProfileBits`, `patternTCOfCtx`: packed-profile decoding and $P_R$ transitive closure.
* `coreEquiv`, `corePlusEquiv`, `activeEquiv`, `encodeBranch2State`: canonical bijections and
  injective bitstring state encoding for `(R, st)`.

## Main results

* `encodeBranch2State_inj`: injectivity of the fixed-width bitstring encoding on consistent
  patterns and bounded deadline states.
* `decodeProfileBits_of_consistent`, `decodeProfileBits_sound`: exact agreement between
  `decodeProfileBits` and `Pattern.IsConsistent`.
* `patternTCOfCtx_getD_iff`, `isAcyclicMat_patternTCOfCtx_iff`: exact agreement between
  `patternTCOfCtx` and `patternTC` / `Pattern.IsConsistent`.
* `releasedCountList_eq`: exact agreement between `releasedCountList` and `releasedCount`.
-/

public section

namespace Papers.arxiv_2608_19505

open Turing.MultiTapeTM

section Branch2Bridge

/-! ## Concrete computational primitives -/

/-- Branch 2 context `(M, maskB)`: adjacency matrix of the oriented poset and bitmask of its
maximum antichain $B$. -/
abbrev Branch2Ctx : Type := List (List Bool) × List Bool

/-- Fixed bit-length of a Branch 2 deadline-DP state key:
`s * bw` profile bits + `k` core-ideal bits + `(s + 1) * bw` queue-counter bits. -/
def branch2KeyLen (ctx : Branch2Ctx) : ℕ :=
  let bw := bwOf ctx.1.length
  let k := (coreList ctx.1 ctx.2).length
  let s := (corePlusList ctx.1 ctx.2).length
  s * bw + k + (s + 1) * bw

/-- Definitional expansion of `branch2KeyLen`. -/
theorem branch2KeyLen_eq (ctx : Branch2Ctx) :
    branch2KeyLen ctx =
      (corePlusList ctx.1 ctx.2).length * bwOf ctx.1.length +
        (coreList ctx.1 ctx.2).length +
        ((corePlusList ctx.1 ctx.2).length + 1) * bwOf ctx.1.length := by rfl

/-- Test whether antichain element `b` is released by the core ideal encoded by `iBits`,
i.e., every strict predecessor of `b` in `xs = coreList M maskB` has its bit set in `iBits`. -/
def isReleasedByBits (M : List (List Bool)) (xs : List ℕ) (iBits : List Bool) (b : ℕ) : Bool :=
  (List.range xs.length).all fun ci =>
    !((M.getD (xs.getD ci 0) []).getD b false) || iBits.getD ci false

/-- Compute the released-count vector `[A_∞(I), A_{u_0}(I), …, A_{u_{s-1}}(I)]` (length `s + 1`)
for decoded choice vector `g` and core-ideal bitmask `iBits`. -/
def releasedCountList (ctx : Branch2Ctx) (g : List ℕ) (iBits : List Bool) : List ℕ :=
  let M := ctx.1
  let maskB := ctx.2
  let xs := coreList M maskB
  let xPlus := corePlusList M maskB
  let bList := antichainListOf M maskB
  let bAct := activeAntichainList M maskB
  let cInf := (bList.filter fun b =>
    !(xPlus.any fun x => (M.getD b []).getD x false) &&
    isReleasedByBits M xs iBits b).length
  let cFins := (List.range xPlus.length).map fun j =>
    ((List.range bAct.length).filter fun i =>
      (g.getD i 0 == j) && isReleasedByBits M xs iBits (bAct.getD i 0)).length
  cInf :: cFins

/-- Length of `releasedCountList ctx g iBits` is `(corePlusList ctx.1 ctx.2).length + 1`. -/
theorem length_releasedCountList (ctx : Branch2Ctx) (g : List ℕ) (iBits : List Bool) :
    (releasedCountList ctx g iBits).length = (corePlusList ctx.1 ctx.2).length + 1 := by
  simp [releasedCountList]

/-- Unpack a fixed-width packed profile bitstring and decode it via `decodeProfileList`. -/
def decodeProfileBits (ctx : Branch2Ctx) (profBits : List Bool) : Option (List ℕ) :=
  let n := ctx.1.length
  let s := (corePlusList ctx.1 ctx.2).length
  let prof := unpackList n s (bwOf n) profBits
  decodeProfileList (upperIncidence ctx.1 ctx.2) prof

/-- Transitive-closure adjacency matrix of $P_R$ for decoded choice vector `g`. -/
def patternTCOfCtx (ctx : Branch2Ctx) (g : List ℕ) : List (List Bool) :=
  boolMatTC (patternEdgeMat ctx.1 (corePlusList ctx.1 ctx.2) (upperIncidence ctx.1 ctx.2) g)

/-! ## Polynomial-time certificates -/

/-- `branch2KeyLen` is polynomial-time on `Branch2Ctx`. -/
theorem branch2KeyLen_polyTime :
    ComputableInPolyTime branch2KeyLen (encPair (encList encBits) encBits) encUnary := by
  unfold branch2KeyLen
  let encIn := encPair (encList encBits) encBits
  have hn : ComputableInPolyTime (fun c : Branch2Ctx => c.1.length) encIn encUnary :=
    (ComputableInPolyTime.length_list encBits).comp (ComputableInPolyTime.fst _ _)
  have hbw : ComputableInPolyTime (fun c : Branch2Ctx => bwOf c.1.length) encIn encUnary :=
    bwOf_polyTime.comp hn
  have hk : ComputableInPolyTime (fun c : Branch2Ctx => (coreList c.1 c.2).length)
      encIn encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp coreList_polyTime
  have hs : ComputableInPolyTime (fun c : Branch2Ctx => (corePlusList c.1 c.2).length)
      encIn encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp corePlusList_polyTime
  have h1 := ComputableInPolyTime.unary_mul' hs hbw
  have h2 := ComputableInPolyTime.unary_add' h1 hk
  have h3 := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_add' hs (ComputableInPolyTime.const 1)) hbw
  exact ComputableInPolyTime.unary_add' h2 h3

/-- `isReleasedByBits` is polynomial-time on `((M, xs), (iBits, b))`. -/
theorem isReleasedByBits_polyTime :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List ℕ) × (List Bool × ℕ) =>
        isReleasedByBits p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encList encBits) (encList encUnary)) (encPair encBits encUnary))
      encBool := by
  unfold isReleasedByBits
  let encL := encPair (encList encBits) (encList encUnary)
  let encR := encPair encBits encUnary
  let encIn := encPair encL encR
  have hM : ComputableInPolyTime
      (fun p : (List (List Bool) × List ℕ) × (List Bool × ℕ) => p.1.1) encIn (encList encBits) :=
    (ComputableInPolyTime.fst (encList encBits) (encList encUnary)).comp
      (ComputableInPolyTime.fst encL encR)
  have hxs : ComputableInPolyTime
      (fun p : (List (List Bool) × List ℕ) × (List Bool × ℕ) => p.1.2) encIn (encList encUnary) :=
    (ComputableInPolyTime.snd (encList encBits) (encList encUnary)).comp
      (ComputableInPolyTime.fst encL encR)
  have hib : ComputableInPolyTime
      (fun p : (List (List Bool) × List ℕ) × (List Bool × ℕ) => p.2.1) encIn encBits :=
    (ComputableInPolyTime.fst encBits encUnary).comp (ComputableInPolyTime.snd encL encR)
  have hb : ComputableInPolyTime
      (fun p : (List (List Bool) × List ℕ) × (List Bool × ℕ) => p.2.2) encIn encUnary :=
    (ComputableInPolyTime.snd encBits encUnary).comp (ComputableInPolyTime.snd encL encR)
  have hRange := ComputableInPolyTime.range.comp
    ((ComputableInPolyTime.length_list encUnary).comp hxs)
  refine ComputableInPolyTime.allWithInput hRange ?_
  have hM' := hM.comp (ComputableInPolyTime.fst encIn encUnary)
  have hxs' := hxs.comp (ComputableInPolyTime.fst encIn encUnary)
  have hib' := hib.comp (ComputableInPolyTime.fst encIn encUnary)
  have hb' := hb.comp (ComputableInPolyTime.fst encIn encUnary)
  have hci := ComputableInPolyTime.snd encIn encUnary
  have hxci := (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp (hxs'.prod hci)
  have hrow := (ComputableInPolyTime.listGetD (encA := encBits) []).comp (hM'.prod hxci)
  have hlt := ComputableInPolyTime.bitsGetDWithInput hrow hb' false
  have hin := ComputableInPolyTime.bitsGetDWithInput hib' hci false
  exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hlt) hin

/-- `releasedCountList` is polynomial-time on `(ctx, (g, iBits))`. -/
theorem releasedCountList_polyTime :
    ComputableInPolyTime
      (fun p : Branch2Ctx × (List ℕ × List Bool) => releasedCountList p.1 p.2.1 p.2.2)
      (encPair (encPair (encList encBits) encBits) (encPair (encList encUnary) encBits))
      (encList encUnary) := by
  unfold releasedCountList
  let encCtx := encPair (encList encBits) encBits
  let encGI := encPair (encList encUnary) encBits
  let encIn := encPair encCtx encGI
  have hCtx : ComputableInPolyTime (fun p : Branch2Ctx × (List ℕ × List Bool) => p.1)
      encIn encCtx := ComputableInPolyTime.fst encCtx encGI
  have hM : ComputableInPolyTime (fun p : Branch2Ctx × (List ℕ × List Bool) => p.1.1)
      encIn (encList encBits) :=
    (ComputableInPolyTime.fst (encList encBits) encBits).comp hCtx
  have hg : ComputableInPolyTime (fun p : Branch2Ctx × (List ℕ × List Bool) => p.2.1)
      encIn (encList encUnary) :=
    (ComputableInPolyTime.fst (encList encUnary) encBits).comp
      (ComputableInPolyTime.snd encCtx encGI)
  have hib : ComputableInPolyTime (fun p : Branch2Ctx × (List ℕ × List Bool) => p.2.2)
      encIn encBits :=
    (ComputableInPolyTime.snd (encList encUnary) encBits).comp
      (ComputableInPolyTime.snd encCtx encGI)
  have hxs := coreList_polyTime.comp hCtx
  have hxPlus := corePlusList_polyTime.comp hCtx
  have hbList := antichainListOf_polyTime.comp hCtx
  have hbAct := activeAntichainList_polyTime.comp hCtx
  have hcInf : ComputableInPolyTime
      (fun p : Branch2Ctx × (List ℕ × List Bool) =>
        ((antichainListOf p.1.1 p.1.2).filter fun b =>
          !((corePlusList p.1.1 p.1.2).any fun x => (p.1.1.getD b []).getD x false) &&
          isReleasedByBits p.1.1 (coreList p.1.1 p.1.2) p.2.2 b).length)
      encIn encUnary := by
    refine (ComputableInPolyTime.length_list encUnary).comp
      (ComputableInPolyTime.filterWithInput hbList ?_)
    let encQ := encPair encIn encUnary
    have hM' := hM.comp (ComputableInPolyTime.fst encIn encUnary)
    have hxs' := hxs.comp (ComputableInPolyTime.fst encIn encUnary)
    have hxPlus' := hxPlus.comp (ComputableInPolyTime.fst encIn encUnary)
    have hib' := hib.comp (ComputableInPolyTime.fst encIn encUnary)
    have hb' := ComputableInPolyTime.snd encIn encUnary
    have hAny : ComputableInPolyTime
        (fun q : (Branch2Ctx × (List ℕ × List Bool)) × ℕ =>
          (corePlusList q.1.1.1 q.1.1.2).any fun x => (q.1.1.1.getD q.2 []).getD x false)
        encQ encBool := by
      refine ComputableInPolyTime.anyWithInput hxPlus' ?_
      have hM'' := hM'.comp (ComputableInPolyTime.fst encQ encUnary)
      have hb'' := hb'.comp (ComputableInPolyTime.fst encQ encUnary)
      have hx'' := ComputableInPolyTime.snd encQ encUnary
      have hrow := (ComputableInPolyTime.listGetD (encA := encBits) []).comp (hM''.prod hb'')
      exact ComputableInPolyTime.bitsGetDWithInput hrow hx'' false
    have hRel := isReleasedByBits_polyTime.comp ((hM'.prod hxs').prod (hib'.prod hb'))
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_not.comp hAny) hRel
  have hcFins : ComputableInPolyTime
      (fun p : Branch2Ctx × (List ℕ × List Bool) =>
        (List.range (corePlusList p.1.1 p.1.2).length).map fun j =>
          ((List.range (activeAntichainList p.1.1 p.1.2).length).filter fun i =>
            (p.2.1.getD i 0 == j) &&
            isReleasedByBits p.1.1 (coreList p.1.1 p.1.2) p.2.2
              ((activeAntichainList p.1.1 p.1.2).getD i 0)).length)
      encIn (encList encUnary) := by
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encUnary).comp hxPlus)) ?_
    let encQ := encPair encIn encUnary
    have hM' := hM.comp (ComputableInPolyTime.fst encIn encUnary)
    have hxs' := hxs.comp (ComputableInPolyTime.fst encIn encUnary)
    have hg' := hg.comp (ComputableInPolyTime.fst encIn encUnary)
    have hib' := hib.comp (ComputableInPolyTime.fst encIn encUnary)
    have hbAct' := hbAct.comp (ComputableInPolyTime.fst encIn encUnary)
    have hj' := ComputableInPolyTime.snd encIn encUnary
    refine (ComputableInPolyTime.length_list encUnary).comp
      (ComputableInPolyTime.filterWithInput
        (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encUnary).comp hbAct'))
        ?_)
    have hM'' := hM'.comp (ComputableInPolyTime.fst encQ encUnary)
    have hxs'' := hxs'.comp (ComputableInPolyTime.fst encQ encUnary)
    have hg'' := hg'.comp (ComputableInPolyTime.fst encQ encUnary)
    have hib'' := hib'.comp (ComputableInPolyTime.fst encQ encUnary)
    have hbAct'' := hbAct'.comp (ComputableInPolyTime.fst encQ encUnary)
    have hj'' := hj'.comp (ComputableInPolyTime.fst encQ encUnary)
    have hi'' := ComputableInPolyTime.snd encQ encUnary
    have hgi := (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp (hg''.prod hi'')
    have hbi := (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp (hbAct''.prod hi'')
    have hEq := ComputableInPolyTime.beq hgi hj''
    have hRel := isReleasedByBits_polyTime.comp ((hM''.prod hxs'').prod (hib''.prod hbi))
    exact ComputableInPolyTime.bool_and' hEq hRel
  exact ComputableInPolyTime.cons' hcInf hcFins

/-- `decodeProfileBits` is polynomial-time on `(ctx, profBits)`. -/
theorem decodeProfileBits_polyTime :
    ComputableInPolyTime (fun p : Branch2Ctx × List Bool => decodeProfileBits p.1 p.2)
      (encPair (encPair (encList encBits) encBits) encBits) (encOption (encList encUnary)) := by
  unfold decodeProfileBits
  let encCtx := encPair (encList encBits) encBits
  let encIn := encPair encCtx encBits
  have hCtx : ComputableInPolyTime (fun p : Branch2Ctx × List Bool => p.1) encIn encCtx :=
    ComputableInPolyTime.fst encCtx encBits
  have hBits : ComputableInPolyTime (fun p : Branch2Ctx × List Bool => p.2) encIn encBits :=
    ComputableInPolyTime.snd encCtx encBits
  have hn : ComputableInPolyTime (fun p : Branch2Ctx × List Bool => p.1.1.length) encIn encUnary :=
    (ComputableInPolyTime.length_list encBits).comp
      ((ComputableInPolyTime.fst (encList encBits) encBits).comp hCtx)
  have hs : ComputableInPolyTime
      (fun p : Branch2Ctx × List Bool => (corePlusList p.1.1 p.1.2).length) encIn encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp (corePlusList_polyTime.comp hCtx)
  have hbw : ComputableInPolyTime (fun p : Branch2Ctx × List Bool => bwOf p.1.1.length)
      encIn encUnary := bwOf_polyTime.comp hn
  have hProf : ComputableInPolyTime
      (fun p : Branch2Ctx × List Bool =>
        unpackList p.1.1.length (corePlusList p.1.1 p.1.2).length (bwOf p.1.1.length) p.2)
      encIn (encList encUnary) :=
    unpackList_polyTime.comp ((hn.prod hs).prod (hbw.prod hBits))
  have hS : ComputableInPolyTime
      (fun p : Branch2Ctx × List Bool => upperIncidence p.1.1 p.1.2) encIn (encList encBits) :=
    upperIncidence_polyTime.comp hCtx
  exact decodeProfileList_computableInPolyTime_unary.comp (hS.prod hProf)

/-- `patternTCOfCtx` is polynomial-time on `(ctx, g)`. -/
theorem patternTCOfCtx_polyTime :
    ComputableInPolyTime (fun p : Branch2Ctx × List ℕ => patternTCOfCtx p.1 p.2)
      (encPair (encPair (encList encBits) encBits) (encList encUnary)) (encList encBits) := by
  unfold patternTCOfCtx
  let encCtx := encPair (encList encBits) encBits
  let encIn := encPair encCtx (encList encUnary)
  have hCtx := ComputableInPolyTime.fst encCtx (encList encUnary)
  have hM := (ComputableInPolyTime.fst (encList encBits) encBits).comp hCtx
  have hxPlus := corePlusList_polyTime.comp hCtx
  have hS := upperIncidence_polyTime.comp hCtx
  have hg := ComputableInPolyTime.snd encCtx (encList encUnary)
  exact boolMatTC_polyTime.comp (patternEdgeMat_polyTime.comp ((hM.prod hxPlus).prod (hS.prod hg)))

/-! ## Canonical bijections and bitstring state encoding -/

private noncomputable def finListEquiv (Q : FinitePoset) (L : List ℕ) (S : Finset Q.Elem)
    (hnd : L.Nodup)
    (hmem : ∀ i, i ∈ L ↔ ∃ h : i < Q.n, (⟨⟨i, h⟩⟩ : Q.Elem) ∈ S) :
    Fin L.length ≃ { x : Q.Elem // x ∈ S } :=
  Equiv.ofBijective
    (fun idx => ⟨⟨⟨L[idx.val], ((hmem L[idx.val]).mp (List.getElem_mem idx.isLt)).1⟩⟩,
      ((hmem L[idx.val]).mp (List.getElem_mem idx.isLt)).2⟩)
    ⟨fun i j h => by
      have hv : L[i.val] = L[j.val] := congrArg (fun p => p.1.val.val) h
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hv),
     fun ⟨x, hx⟩ => by
      have hin : x.val.val ∈ L := (hmem x.val.val).mpr ⟨x.val.isLt, hx⟩
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hin
      exact ⟨⟨i, hi⟩, Subtype.ext (FinitePoset.Elem.ext (Fin.ext hget))⟩⟩

/-- Canonical bijection between `Fin (coreList Q.adjMatrix maskB).length` and `core B`. -/
noncomputable def coreEquiv (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B)) :
    Fin (coreList Q.adjMatrix maskB).length ≃ { x : Q.Elem // x ∈ core B } :=
  finListEquiv Q (coreList Q.adjMatrix maskB) (core B) (nodup_coreList _ _)
    (mem_coreList_iff Q B maskB hmask)

/-- Canonical bijection between `Fin (corePlusList Q.adjMatrix maskB).length` and `corePlus B`. -/
noncomputable def corePlusEquiv (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B)) :
    Fin (corePlusList Q.adjMatrix maskB).length ≃ { x : Q.Elem // x ∈ corePlus B } :=
  finListEquiv Q (corePlusList Q.adjMatrix maskB) (corePlus B) (nodup_corePlusList _ _)
    (mem_corePlusList_iff Q B maskB hmask)

/-- Canonical bijection between `Fin (activeAntichainList Q.adjMatrix maskB).length` and
`activeAntichain B`. -/
noncomputable def activeEquiv (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B)) :
    Fin (activeAntichainList Q.adjMatrix maskB).length ≃ { b : Q.Elem // b ∈ activeAntichain B } :=
  finListEquiv Q (activeAntichainList Q.adjMatrix maskB) (activeAntichain B)
    (nodup_activeAntichainList _ _) (mem_activeAntichainList_iff Q B maskB hmask)

/-- Underlying vertex index of `coreEquiv`. -/
theorem coreEquiv_val (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B))
    (ci : Fin (coreList Q.adjMatrix maskB).length) :
    (coreEquiv Q B maskB hmask ci).1.val.val = (coreList Q.adjMatrix maskB)[ci.val] := by
  rfl

/-- Underlying vertex index of `corePlusEquiv`. -/
theorem corePlusEquiv_val (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B))
    (j : Fin (corePlusList Q.adjMatrix maskB).length) :
    (corePlusEquiv Q B maskB hmask j).1.val.val = (corePlusList Q.adjMatrix maskB)[j.val] := by
  rfl

/-- Underlying vertex index of `activeEquiv`. -/
theorem activeEquiv_val (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B))
    (i : Fin (activeAntichainList Q.adjMatrix maskB).length) :
    (activeEquiv Q B maskB hmask i).1.val.val =
      (activeAntichainList Q.adjMatrix maskB)[i.val] := by
  rfl

/-- Abstract set family $S_i = \{j : b_i < x^+_j\}$ indexed by `activeEquiv` and
`corePlusEquiv`. -/
noncomputable def upperSetsOf (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B)) :
    Fin (activeAntichainList Q.adjMatrix maskB).length →
      Finset (Fin (corePlusList Q.adjMatrix maskB).length) := fun i =>
  Finset.univ.filter fun j =>
    (activeEquiv Q B maskB hmask i).1 < (corePlusEquiv Q B maskB hmask j).1

/-- `setsToList (upperSetsOf ...)` equals `upperIncidence Q.adjMatrix maskB` verbatim. -/
theorem setsToList_upperSetsOf (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B)) :
    setsToList (upperSetsOf Q B maskB hmask) = upperIncidence Q.adjMatrix maskB := by
  apply List.ext_getElem
  · rw [setsToList_length, length_upperIncidence]
  · intro i hi₁ hi₂
    have hi : i < (activeAntichainList Q.adjMatrix maskB).length := by
      rwa [setsToList_length] at hi₁
    have h1 := setsToList_getElem (upperSetsOf Q B maskB hmask) ⟨i, hi⟩
    rw [h1]
    apply List.ext_getElem
    · have hrow : (upperIncidence Q.adjMatrix maskB)[i]'hi₂ ∈ upperIncidence Q.adjMatrix maskB :=
        List.getElem_mem hi₂
      simp [upperIncidence_row_length _ _ hrow]
    · intro j hj₁ hj₂
      have hj : j < (corePlusList Q.adjMatrix maskB).length := by simpa using hj₁
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, upperSetsOf,
        Finset.mem_filter, Finset.mem_univ, true_and]
      have hget : ((upperIncidence Q.adjMatrix maskB)[i]'hi₂)[j]'hj₂ =
          ((upperIncidence Q.adjMatrix maskB).getD i []).getD j false := by
        have hrow1 : (upperIncidence Q.adjMatrix maskB).getD i [] =
            (upperIncidence Q.adjMatrix maskB)[i]'hi₂ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]
        rw [hrow1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₂, Option.getD_some]
      rw [hget, upperIncidence_getD Q.adjMatrix maskB hi hj]
      have hbVal := activeEquiv_val Q B maskB hmask ⟨i, hi⟩
      have hxVal := corePlusEquiv_val Q B maskB hmask ⟨j, hj⟩
      rw [← hbVal, ← hxVal, Q.adjMatrix_getD]
      cases hlt : Q.lt ((activeEquiv Q B maskB hmask ⟨i, hi⟩).1.val,
          (corePlusEquiv Q B maskB hmask ⟨j, hj⟩).1.val) with
      | true => exact decide_eq_true ((Q.elem_lt_iff _ _).mpr hlt)
      | false =>
        exact decide_eq_false fun h => by
          have := (Q.elem_lt_iff _ _).mp h
          rw [hlt] at this; cases this

/-- Convert a `Pattern B` to a choice vector `Fin t → Fin s` on `upperSetsOf`. -/
noncomputable def patternToChoice (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B)) (R : Pattern B) :
    Fin (activeAntichainList Q.adjMatrix maskB).length →
      Fin (corePlusList Q.adjMatrix maskB).length := fun i =>
  (corePlusEquiv Q B maskB hmask).symm
    ⟨R.choice (activeEquiv Q B maskB hmask i).1 (activeEquiv Q B maskB hmask i).2,
      mem_corePlus_of_mem_upperCore (mem_activeAntichain.mp (activeEquiv Q B maskB hmask i).2).1
        (R.mem_upper (activeEquiv Q B maskB hmask i).1 (activeEquiv Q B maskB hmask i).2)⟩

/-- Convert a valid choice vector `g` (satisfying `g i ∈ upperSetsOf ... i`) to a `Pattern B`. -/
noncomputable def choiceToPattern (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B))
    (g : Fin (activeAntichainList Q.adjMatrix maskB).length →
      Fin (corePlusList Q.adjMatrix maskB).length)
    (hmem : ∀ i, g i ∈ upperSetsOf Q B maskB hmask i) : Pattern B where
  choice b hb := (corePlusEquiv Q B maskB hmask (g ((activeEquiv Q B maskB hmask).symm ⟨b, hb⟩))).1
  mem_upper b hb := by
    let i := (activeEquiv Q B maskB hmask).symm ⟨b, hb⟩
    have hi := Finset.mem_filter.mp (hmem i)
    have hbi : (activeEquiv Q B maskB hmask i).1 = b :=
      congrArg Subtype.val ((activeEquiv Q B maskB hmask).apply_symm_apply ⟨b, hb⟩)
    rw [hbi] at hi
    exact mem_upperCore.mpr ⟨(mem_corePlus.mp (corePlusEquiv Q B maskB hmask (g i)).2).1, hi.2⟩

/-- Decoded index list `choiceListOfPattern` corresponding to a pattern `R`. -/
noncomputable def choiceListOfPattern (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B)) (R : Pattern B) : List ℕ :=
  (List.finRange (activeAntichainList Q.adjMatrix maskB).length).map fun i =>
    (patternToChoice Q B maskB hmask R i).val

/-- Multiplicity profile vector `[M_{u_0}, …, M_{u_{s-1}}]` of a pattern `R`. -/
noncomputable def profileListOfPattern (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B)) (R : Pattern B) : List ℕ :=
  (List.finRange (corePlusList Q.adjMatrix maskB).length).map fun j =>
    patternProfile B R (corePlusEquiv Q B maskB hmask j).1

/-- Core-ideal bitmask encoding `I ⊆ core B` as a `Bool` list of length `|core B|`. -/
noncomputable def idealBitsOfCore (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B))
    (I : Finset Q.Elem) : List Bool :=
  (List.finRange (coreList Q.adjMatrix maskB).length).map fun ci =>
    decide ((coreEquiv Q B maskB hmask ci).1 ∈ I)

/-- Queue-counter vector `[q_∞, q_{u_0}, …, q_{u_{s-1}}]` (length `s + 1`) of a `DeadlineState`. -/
noncomputable def queueListOfState (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B))
    (st : DeadlineState B) : List ℕ :=
  st.queue none ::
    (List.finRange (corePlusList Q.adjMatrix maskB).length).map fun j =>
      st.queue (some (corePlusEquiv Q B maskB hmask j))

/-- Canonical fixed-width bitstring encoding of `(R, st)` for the Branch 2 deadline DP. -/
noncomputable def encodeBranch2State (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B))
    (R : Pattern B) (st : DeadlineState B) : List Bool :=
  packList (bwOf Q.n) (profileListOfPattern Q B maskB hmask R) ++
    idealBitsOfCore Q B maskB hmask st.ideal ++
    packList (bwOf Q.n) (queueListOfState Q B maskB hmask st)

/-- Definitional expansion of `encodeBranch2State`. -/
theorem encodeBranch2State_eq (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B))
    (R : Pattern B) (st : DeadlineState B) :
    encodeBranch2State Q B maskB hmask R st =
      packList (bwOf Q.n) (profileListOfPattern Q B maskB hmask R) ++
        idealBitsOfCore Q B maskB hmask st.ideal ++
        packList (bwOf Q.n) (queueListOfState Q B maskB hmask st) := by rfl

/-- `idealBitsOfCore` on the empty set is `List.replicate k false`. -/
theorem idealBitsOfCore_empty (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B)) :
    idealBitsOfCore Q B maskB hmask ∅ =
      List.replicate (coreList Q.adjMatrix maskB).length false := by
  apply List.ext_getElem (by simp [idealBitsOfCore])
  intro i hi _
  simp [idealBitsOfCore]

/-- `queueListOfState` on `initialState B R`. -/
theorem queueListOfState_initialState (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B)) (R : Pattern B) :
    queueListOfState Q B maskB hmask (initialState B R) =
      releasedCount B R ∅ none ::
        (List.finRange (corePlusList Q.adjMatrix maskB).length).map fun j =>
          releasedCount B R ∅ (some (corePlusEquiv Q B maskB hmask j)) := by
  simp only [queueListOfState, initialState_queue]

/-- Every entry of `queueListOfState` is bounded by `Q.n` when `∀ c, st.queue c ≤ Q.n`. -/
theorem mem_queueListOfState_le (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B))
    {st : DeadlineState B} (hq : ∀ c, st.queue c ≤ Q.n)
    {v : ℕ} (hv : v ∈ queueListOfState Q B maskB hmask st) : v ≤ Q.n := by
  simp only [queueListOfState, List.mem_cons, List.mem_map] at hv
  rcases hv with rfl | ⟨j, _, rfl⟩
  · exact hq none
  · exact hq (some (corePlusEquiv Q B maskB hmask j))

/-- Length of `profileListOfPattern` is `(corePlusList Q.adjMatrix maskB).length`. -/
theorem length_profileListOfPattern (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B)) (R : Pattern B) :
    (profileListOfPattern Q B maskB hmask R).length =
      (corePlusList Q.adjMatrix maskB).length := by
  simp [profileListOfPattern]

/-- Length of `idealBitsOfCore` is `(coreList Q.adjMatrix maskB).length`. -/
theorem length_idealBitsOfCore (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B)) (I : Finset Q.Elem) :
    (idealBitsOfCore Q B maskB hmask I).length = (coreList Q.adjMatrix maskB).length := by
  simp [idealBitsOfCore]

/-- Length of `queueListOfState` is `(corePlusList Q.adjMatrix maskB).length + 1`. -/
theorem length_queueListOfState (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B)) (st : DeadlineState B) :
    (queueListOfState Q B maskB hmask st).length =
      (corePlusList Q.adjMatrix maskB).length + 1 := by
  simp [queueListOfState]

/-- Entry lookup in `idealBitsOfCore`. -/
theorem idealBitsOfCore_getD (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B))
    (I : Finset Q.Elem) (ci : Fin (coreList Q.adjMatrix maskB).length) :
    (idealBitsOfCore Q B maskB hmask I).getD ci.val false =
      decide ((coreEquiv Q B maskB hmask ci).1 ∈ I) := by
  dsimp only [idealBitsOfCore]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [ci.isLt]), Option.getD_some,
    List.getElem_map, List.getElem_finRange]
  simp only [Fin.cast_mk, Fin.eta]

/-- Entry lookup in `queueListOfState` at index `0` (`none`) and `j + 1` (`some j`). -/
theorem queueListOfState_getD_zero (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B))
    (st : DeadlineState B) :
    (queueListOfState Q B maskB hmask st).getD 0 0 = st.queue none := by
  simp [queueListOfState]

/-- Entry lookup in `queueListOfState` at finite index `j + 1`. -/
theorem queueListOfState_getD_succ (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B))
    (st : DeadlineState B) (j : Fin (corePlusList Q.adjMatrix maskB).length) :
    (queueListOfState Q B maskB hmask st).getD (j.val + 1) 0 =
      st.queue (some (corePlusEquiv Q B maskB hmask j)) := by
  dsimp only [queueListOfState]
  rw [List.getD_cons_succ, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [j.isLt]), Option.getD_some,
    List.getElem_map, List.getElem_finRange]
  simp only [Fin.cast_mk, Fin.eta]

/-- `encodeBranch2State` has exact length `branch2KeyLen (Q.adjMatrix, maskB)`. -/
theorem length_encodeBranch2State (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B))
    (R : Pattern B) (st : DeadlineState B) :
    (encodeBranch2State Q B maskB hmask R st).length =
      branch2KeyLen (Q.adjMatrix, maskB) := by
  simp only [encodeBranch2State, branch2KeyLen, List.length_append, length_packList,
    length_profileListOfPattern, length_idealBitsOfCore, length_queueListOfState,
    FinitePoset.length_adjMatrix]

/-- Every entry of `profileListOfPattern` is at most `Q.n`. -/
theorem mem_profileListOfPattern_le (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B))
    (R : Pattern B) {v : ℕ} (hv : v ∈ profileListOfPattern Q B maskB hmask R) : v ≤ Q.n := by
  classical
  simp only [profileListOfPattern, List.mem_map] at hv
  obtain ⟨j, _, rfl⟩ := hv
  rw [patternProfile_eq]
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_attach]
  exact (Finset.card_le_univ _).trans_eq Q.card_elem

/-- `choiceProfile (patternToChoice ... R) j = patternProfile B R (corePlusEquiv ... j).1`. -/
theorem choiceProfile_patternToChoice (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B))
    (R : Pattern B) (j : Fin (corePlusList Q.adjMatrix maskB).length) :
    choiceProfile (patternToChoice Q B maskB hmask R) j =
      patternProfile B R (corePlusEquiv Q B maskB hmask j).1 := by
  classical
  rw [choiceProfile_eq, patternProfile_eq]
  let eB := activeEquiv Q B maskB hmask
  let eP := corePlusEquiv Q B maskB hmask
  refine Finset.card_bij (fun i _ => eB i) (fun i hi => ?_)
    (fun i₁ _ i₂ _ h => eB.injective h) (fun b hb => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attach] at hi ⊢
    have h1 := congrArg (fun x => (eP x).1) hi
    dsimp only [patternToChoice, eP] at h1
    simpa only [Equiv.apply_symm_apply] using h1
  · simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hb
    refine ⟨eB.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eB.apply_symm_apply b⟩
    apply eP.injective
    apply Subtype.ext
    dsimp only [patternToChoice, eP]
    rw [Equiv.apply_symm_apply]
    have heq : (eB (eB.symm b)).1 = b.1 := congrArg Subtype.val (eB.apply_symm_apply b)
    have hch : R.choice (eB (eB.symm b)).1 (eB (eB.symm b)).2 = R.choice b.1 b.2 := by
      congr 1
    exact hch.trans hb

/-- `profileToList (choiceProfile (patternToChoice ... R)) = profileListOfPattern ... R`. -/
theorem profileToList_choiceProfile_patternToChoice (Q : FinitePoset) (B : Finset Q.Elem)
    (maskB : List Bool) (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B))
    (R : Pattern B) :
    profileToList (choiceProfile (patternToChoice Q B maskB hmask R)) =
      profileListOfPattern Q B maskB hmask R := by
  apply List.ext_getElem
  · rw [profileToList_length, length_profileListOfPattern]
  · intro j hj₁ hj₂
    have hj : j < (corePlusList Q.adjMatrix maskB).length := by
      rwa [profileToList_length] at hj₁
    have h1 := profileToList_getElem (choiceProfile (patternToChoice Q B maskB hmask R)) ⟨j, hj⟩
    rw [h1, choiceProfile_patternToChoice Q B maskB hmask R ⟨j, hj⟩]
    simp only [profileListOfPattern, List.getElem_map, List.getElem_finRange, Fin.cast_mk]

/-- Sum of `profileListOfPattern` equals `(activeAntichainList Q.adjMatrix maskB).length`. -/
theorem sum_profileListOfPattern (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B)) (R : Pattern B) :
    (profileListOfPattern Q B maskB hmask R).sum =
      (activeAntichainList Q.adjMatrix maskB).length := by
  classical
  rw [← profileToList_choiceProfile_patternToChoice Q B maskB hmask R,
    profileToList_sum, sum_choiceProfile]

/-- `patternToChoice ... (choiceToPattern ... g hmem) = g`. -/
theorem patternToChoice_choiceToPattern (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B))
    (g : Fin (activeAntichainList Q.adjMatrix maskB).length →
      Fin (corePlusList Q.adjMatrix maskB).length)
    (hmem : ∀ i, g i ∈ upperSetsOf Q B maskB hmask i) :
    patternToChoice Q B maskB hmask (choiceToPattern Q B maskB hmask g hmem) = g := by
  funext i
  dsimp only [patternToChoice, choiceToPattern]
  have h1 : (activeEquiv Q B maskB hmask).symm ⟨(activeEquiv Q B maskB hmask i).1,
      (activeEquiv Q B maskB hmask i).2⟩ = i :=
    (activeEquiv Q B maskB hmask).symm_apply_apply i
  have hsub : (⟨(corePlusEquiv Q B maskB hmask (g ((activeEquiv Q B maskB hmask).symm
      ⟨(activeEquiv Q B maskB hmask i).1, (activeEquiv Q B maskB hmask i).2⟩))).1,
      mem_corePlus_of_mem_upperCore (mem_activeAntichain.mp (activeEquiv Q B maskB hmask i).2).1
        ((choiceToPattern Q B maskB hmask g hmem).mem_upper
          (activeEquiv Q B maskB hmask i).1 (activeEquiv Q B maskB hmask i).2)⟩ :
      { x : Q.Elem // x ∈ corePlus B }) = corePlusEquiv Q B maskB hmask (g i) := by
    apply Subtype.ext
    dsimp only
    rw [h1]
  rw [hsub, Equiv.symm_apply_apply]

/-- Every consistent pattern gives a realizable choice vector on `upperSetsOf`. -/
theorem isRealizableChoice_patternToChoice (Q : FinitePoset) (B : Finset Q.Elem)
    (maskB : List Bool) (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B))
    {R : Pattern B} (hR : R.IsConsistent B) :
    IsRealizableChoice (upperSetsOf Q B maskB hmask) (patternToChoice Q B maskB hmask R) := by
  rw [isRealizableChoice_iff]
  obtain ⟨r, hr, hmin⟩ := consistent_pattern_realizable hR
  let eP := corePlusEquiv Q B maskB hmask
  let eB := activeEquiv Q B maskB hmask
  refine ⟨fun i => ?_, fun j₁ j₂ => r (eP j₁).1 (eP j₂).1, ?_, fun i j hj => ?_⟩
  · simp only [upperSetsOf, Finset.mem_filter, Finset.mem_univ, true_and, patternToChoice]
    rw [Equiv.apply_symm_apply]
    exact (mem_upperCore.mp (R.mem_upper (eB i).1 (eB i).2)).2
  · exact
      { refl := fun j => hr.toIsPartialOrder.toIsPreorder.toRefl.refl (eP j).1
        trans := fun _ _ _ => hr.toIsPartialOrder.toIsPreorder.toIsTrans.trans _ _ _
        antisymm := fun j₁ j₂ h₁ h₂ => eP.injective (Subtype.ext
          (hr.toIsPartialOrder.toAntisymm.antisymm (eP j₁).1 (eP j₂).1 h₁ h₂))
        total := fun j₁ j₂ => hr.toTotal.total (eP j₁).1 (eP j₂).1 }
  · simp only [upperSetsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    dsimp only [patternToChoice, eP]
    rw [Equiv.apply_symm_apply]
    have hyU : (eP j).1 ∈ upperCore B (eB i).1 :=
      mem_upperCore.mpr ⟨(mem_corePlus.mp (eP j).2).1, hj⟩
    exact hmin (eB i).1 (eB i).2 (eP j).1 hyU

/-! ## Semantic agreement for decoding, transitive closure, released counts, and injectivity -/

/-- **Completeness of `decodeProfileBits`:** for any consistent pattern $R$, `decodeProfileBits`
returns `some (choiceListOfPattern ... R)`. -/
theorem decodeProfileBits_of_consistent (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B))
    {R : Pattern B} (hR : R.IsConsistent B) :
    decodeProfileBits (Q.adjMatrix, maskB)
        (packList (bwOf Q.n) (profileListOfPattern Q B maskB hmask R)) =
      some (choiceListOfPattern Q B maskB hmask R) := by
  unfold decodeProfileBits
  dsimp only
  rw [FinitePoset.length_adjMatrix]
  have hcap : ∀ v ∈ profileListOfPattern Q B maskB hmask R, v ≤ Q.n :=
    fun _ hv => mem_profileListOfPattern_le Q B maskB hmask R hv
  have hbw : ∀ v ∈ profileListOfPattern Q B maskB hmask R, v < 2 ^ bwOf Q.n :=
    fun _ hv => lt_two_pow_bwOf (hcap _ hv)
  have hlen : (profileListOfPattern Q B maskB hmask R).length =
      (corePlusList Q.adjMatrix maskB).length :=
    length_profileListOfPattern Q B maskB hmask R
  have hunp : unpackList Q.n (corePlusList Q.adjMatrix maskB).length (bwOf Q.n)
      (packList (bwOf Q.n) (profileListOfPattern Q B maskB hmask R)) =
      profileListOfPattern Q B maskB hmask R := by
    simpa [hlen] using unpackList_packList (cap := Q.n) (bw := bwOf Q.n) hcap hbw
  rw [hunp, ← setsToList_upperSetsOf Q B maskB hmask,
    ← profileToList_choiceProfile_patternToChoice Q B maskB hmask R]
  exact decodeProfileList_complete (upperSetsOf Q B maskB hmask)
    (patternToChoice Q B maskB hmask R)
    (isRealizableChoice_patternToChoice Q B maskB hmask hR)

/-- **Soundness of `decodeProfileBits`:** if `decodeProfileBits` succeeds on a packed vector `m`
with `m.length = s` and `m.sum ≤ Q.n`, then the output is `choiceListOfPattern ... R` for a
pattern $R$ whose profile is `m`. -/
theorem decodeProfileBits_sound (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B))
    {m : List ℕ} (hmLen : m.length = (corePlusList Q.adjMatrix maskB).length)
    (hmSum : m.sum ≤ Q.n) {gList : List ℕ}
    (hdec : decodeProfileBits (Q.adjMatrix, maskB) (packList (bwOf Q.n) m) = some gList) :
    ∃ R : Pattern B,
      profileListOfPattern Q B maskB hmask R = m ∧
      gList = choiceListOfPattern Q B maskB hmask R := by
  unfold decodeProfileBits at hdec
  dsimp only at hdec
  rw [FinitePoset.length_adjMatrix] at hdec
  have hcap : ∀ v ∈ m, v ≤ Q.n := fun v hv => (List.le_sum_of_mem hv).trans hmSum
  have hbw : ∀ v ∈ m, v < 2 ^ bwOf Q.n := fun v hv => lt_two_pow_bwOf (hcap v hv)
  have hunp : unpackList Q.n (corePlusList Q.adjMatrix maskB).length (bwOf Q.n)
      (packList (bwOf Q.n) m) = m := by
    simpa [hmLen] using unpackList_packList (cap := Q.n) (bw := bwOf Q.n) hcap hbw
  rw [hunp, ← setsToList_upperSetsOf Q B maskB hmask] at hdec
  let mf : Fin (corePlusList Q.adjMatrix maskB).length → ℕ := fun j => m[j.val]'(by omega)
  have hmfEq : profileToList mf = m := by
    apply List.ext_getElem
    · rw [profileToList_length, hmLen]
    · intro i hi₁ hi₂
      have hi : i < (corePlusList Q.adjMatrix maskB).length := by omega
      exact profileToList_getElem mf ⟨i, hi⟩
  rw [← hmfEq] at hdec
  obtain ⟨g, hreal, hprof, hgList⟩ := decodeProfileList_sound (upperSetsOf Q B maskB hmask) mf hdec
  let R := choiceToPattern Q B maskB hmask g hreal.mem
  have hptc : patternToChoice Q B maskB hmask R = g :=
    patternToChoice_choiceToPattern Q B maskB hmask g hreal.mem
  refine ⟨R, ?_, ?_⟩
  · rw [← profileToList_choiceProfile_patternToChoice Q B maskB hmask R, hptc, hprof, hmfEq]
  · rw [hgList]
    unfold choiceListOfPattern
    rw [hptc]

/-- Exact entry-wise agreement between `patternEdgeMat` on `choiceListOfPattern` and
`patternEdge B R`. -/
theorem patternEdgeMat_getD_iff (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B))
    (R : Pattern B) {u v : ℕ} (hu : u < Q.n) (hv : v < Q.n) :
    ((patternEdgeMat Q.adjMatrix (corePlusList Q.adjMatrix maskB)
        (upperIncidence Q.adjMatrix maskB)
        (choiceListOfPattern Q B maskB hmask R)).getD u []).getD v false = true ↔
      patternEdge B R ⟨⟨u, hu⟩⟩ ⟨⟨v, hv⟩⟩ := by
  let M := Q.adjMatrix
  let xPlus := corePlusList M maskB
  let S := upperIncidence M maskB
  let g := choiceListOfPattern Q B maskB hmask R
  have hMlen : M.length = Q.n := Q.length_adjMatrix
  rw [patternEdgeMat_getD M xPlus S g (by omega) (by omega),
    Bool.or_eq_true, List.any_eq_true, patternEdge_iff]
  have hMlt : (M.getD u []).getD v false = true ↔ (⟨⟨u, hu⟩⟩ : Q.Elem) < ⟨⟨v, hv⟩⟩ := by
    rw [Q.adjMatrix_getD ⟨u, hu⟩ ⟨v, hv⟩, Q.elem_lt_iff]
  rw [hMlt]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨i, hiR, hiCond⟩
    have hi : i < (activeAntichainList Q.adjMatrix maskB).length := by
      simpa [g, choiceListOfPattern] using List.mem_range.mp hiR
    have hgi : g.getD i 0 = (patternToChoice Q B maskB hmask R ⟨i, hi⟩).val := by
      dsimp only [g, choiceListOfPattern]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]), Option.getD_some,
        List.getElem_map, List.getElem_finRange]
      simp only [Fin.cast_mk]
    simp only [hgi, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range,
      Bool.not_eq_true', beq_eq_false_iff_ne] at hiCond
    obtain ⟨huEq, j, hj, ⟨hvEq, hSij⟩, hjne⟩ := hiCond
    let bE := activeEquiv Q B maskB hmask ⟨i, hi⟩
    let giF := patternToChoice Q B maskB hmask R ⟨i, hi⟩
    have hgiElem : (corePlusEquiv Q B maskB hmask giF).1 = R.choice bE.1 bE.2 :=
      congrArg Subtype.val ((corePlusEquiv Q B maskB hmask).apply_symm_apply _)
    have hgiVal : xPlus.getD giF.val 0 = (R.choice bE.1 bE.2).val.val := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem giF.isLt, Option.getD_some,
        ← corePlusEquiv_val Q B maskB hmask giF, hgiElem]
    have hjVal : xPlus.getD j 0 = (corePlusEquiv Q B maskB hmask ⟨j, hj⟩).1.val.val := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact (corePlusEquiv_val Q B maskB hmask ⟨j, hj⟩).symm
    have huE : (⟨⟨u, hu⟩⟩ : Q.Elem) = R.choice bE.1 bE.2 :=
      FinitePoset.Elem.ext (Fin.ext (huEq.symm.trans hgiVal))
    have hvE : (⟨⟨v, hv⟩⟩ : Q.Elem) = (corePlusEquiv Q B maskB hmask ⟨j, hj⟩).1 :=
      FinitePoset.Elem.ext (Fin.ext (hvEq.symm.trans hjVal))
    have hbv : bE.1 < ⟨⟨v, hv⟩⟩ := by
      rw [upperIncidence_getD M maskB hi hj] at hSij
      have hbVal := activeEquiv_val Q B maskB hmask ⟨i, hi⟩
      have hxVal := corePlusEquiv_val Q B maskB hmask ⟨j, hj⟩
      rw [← hbVal, ← hxVal, Q.adjMatrix_getD, ← Q.elem_lt_iff, ← hvE] at hSij
      exact hSij
    have hvU : (⟨⟨v, hv⟩⟩ : Q.Elem) ∈ upperCore B bE.1 := by
      refine mem_upperCore.mpr ⟨?_, hbv⟩
      rw [hvE]
      exact (mem_corePlus.mp (corePlusEquiv Q B maskB hmask ⟨j, hj⟩).2).1
    have hne : (⟨⟨v, hv⟩⟩ : Q.Elem) ≠ ⟨⟨u, hu⟩⟩ := by
      intro hEq
      have hsub : corePlusEquiv Q B maskB hmask ⟨j, hj⟩ = corePlusEquiv Q B maskB hmask giF := by
        apply Subtype.ext
        rw [← hvE, hEq, huE, hgiElem]
      exact hjne (congrArg Fin.val ((corePlusEquiv Q B maskB hmask).injective hsub))
    exact ⟨bE.1, bE.2, huE, hvU, hne⟩
  · rintro ⟨b, hb, huE, hvU, hne⟩
    let iF := (activeEquiv Q B maskB hmask).symm ⟨b, hb⟩
    have hi : iF.val < (activeAntichainList Q.adjMatrix maskB).length := iF.isLt
    have hbE : activeEquiv Q B maskB hmask iF = ⟨b, hb⟩ :=
      (activeEquiv Q B maskB hmask).apply_symm_apply ⟨b, hb⟩
    have hvCP : (⟨⟨v, hv⟩⟩ : Q.Elem) ∈ corePlus B :=
      mem_corePlus_of_mem_upperCore (mem_activeAntichain.mp hb).1 hvU
    let jF := (corePlusEquiv Q B maskB hmask).symm ⟨⟨⟨v, hv⟩⟩, hvCP⟩
    have hj : jF.val < xPlus.length := jF.isLt
    have hvE : corePlusEquiv Q B maskB hmask jF = ⟨⟨⟨v, hv⟩⟩, hvCP⟩ :=
      (corePlusEquiv Q B maskB hmask).apply_symm_apply _
    have hgi : g.getD iF.val 0 = (patternToChoice Q B maskB hmask R iF).val := by
      dsimp only [g, choiceListOfPattern]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]), Option.getD_some,
        List.getElem_map, List.getElem_finRange]
      simp only [Fin.cast_mk, Fin.eta]
    refine ⟨iF.val, List.mem_range.mpr (by simp [g, choiceListOfPattern]), ?_⟩
    simp only [hgi, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range,
      Bool.not_eq_true', beq_eq_false_iff_ne]
    let giF := patternToChoice Q B maskB hmask R iF
    have hgiElem : (corePlusEquiv Q B maskB hmask giF).1 = R.choice b hb := by
      have h1 : (corePlusEquiv Q B maskB hmask giF).1 =
          R.choice (activeEquiv Q B maskB hmask iF).1 (activeEquiv Q B maskB hmask iF).2 :=
        congrArg Subtype.val ((corePlusEquiv Q B maskB hmask).apply_symm_apply _)
      rw [h1]
      congr 1
      exact congrArg Subtype.val hbE
    have hgiVal : xPlus.getD giF.val 0 = u := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem giF.isLt, Option.getD_some,
        ← corePlusEquiv_val Q B maskB hmask giF, hgiElem, ← huE]
    refine ⟨hgiVal, jF.val, hj, ⟨?_, ?_⟩, ?_⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
        ← corePlusEquiv_val Q B maskB hmask jF, hvE]
    · rw [upperIncidence_getD M maskB hi hj, ← activeEquiv_val Q B maskB hmask iF,
        ← corePlusEquiv_val Q B maskB hmask jF, hbE, hvE, Q.adjMatrix_getD, ← Q.elem_lt_iff]
      exact (mem_upperCore.mp hvU).2
    · intro hjEq
      have hfin : jF = giF := Fin.ext hjEq
      have hEq := congrArg (fun x => (corePlusEquiv Q B maskB hmask x).1) hfin
      rw [hvE, hgiElem, ← huE] at hEq
      exact hne hEq

/-- Exact agreement between `patternTCOfCtx` and `patternTC B R`. -/
theorem patternTCOfCtx_getD_iff (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B))
    (R : Pattern B) {u v : ℕ} (hu : u < Q.n) (hv : v < Q.n) :
    ((patternTCOfCtx (Q.adjMatrix, maskB) (choiceListOfPattern Q B maskB hmask R)).getD u []).getD v
        false = true ↔
      patternTC B R ⟨⟨u, hu⟩⟩ ⟨⟨v, hv⟩⟩ := by
  unfold patternTCOfCtx
  let E := patternEdgeMat Q.adjMatrix (corePlusList Q.adjMatrix maskB)
    (upperIncidence Q.adjMatrix maskB) (choiceListOfPattern Q B maskB hmask R)
  have hElen : E.length = Q.n := by
    dsimp only [E]
    rw [length_patternEdgeMat, Q.length_adjMatrix]
  rw [boolMatTC_getD_iff E (by omega : u < E.length) (by omega : v < E.length), patternTC_iff]
  constructor
  · intro h
    have hgen : ∀ a b : Fin E.length,
        Relation.TransGen (fun x y : Fin E.length => (E.getD x.val []).getD y.val false = true)
          a b →
        Relation.TransGen (patternEdge B R) ⟨⟨a.val, by omega⟩⟩ ⟨⟨b.val, by omega⟩⟩ := by
      intro a b hab
      induction hab with
      | @single c hac =>
        exact Relation.TransGen.single
          ((patternEdgeMat_getD_iff Q B maskB hmask R (by omega) (by omega)).mp hac)
      | @tail c d _ hcd ih =>
        exact Relation.TransGen.tail ih
          ((patternEdgeMat_getD_iff Q B maskB hmask R (by omega) (by omega)).mp hcd)
    exact hgen ⟨u, by omega⟩ ⟨v, by omega⟩ h
  · intro h
    have hgen : ∀ x y : Q.Elem, Relation.TransGen (patternEdge B R) x y →
        Relation.TransGen (fun a b : Fin E.length => (E.getD a.val []).getD b.val false = true)
          ⟨x.val.val, by omega⟩ ⟨y.val.val, by omega⟩ := by
      intro x y hxy
      induction hxy with
      | @single z hxz =>
        exact Relation.TransGen.single
          ((patternEdgeMat_getD_iff Q B maskB hmask R x.val.isLt z.val.isLt).mpr hxz)
      | @tail z w _ hzw ih =>
        exact Relation.TransGen.tail ih
          ((patternEdgeMat_getD_iff Q B maskB hmask R z.val.isLt w.val.isLt).mpr hzw)
    exact hgen ⟨⟨u, hu⟩⟩ ⟨⟨v, hv⟩⟩ h

/-- Exact agreement between `isAcyclicMat (patternTCOfCtx ...)` and `R.IsConsistent B`. -/
theorem isAcyclicMat_patternTCOfCtx_iff (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B)) (R : Pattern B) :
    isAcyclicMat (patternTCOfCtx (Q.adjMatrix, maskB) (choiceListOfPattern Q B maskB hmask R)) =
        true ↔
      R.IsConsistent B := by
  unfold patternTCOfCtx
  let E := patternEdgeMat Q.adjMatrix (corePlusList Q.adjMatrix maskB)
    (upperIncidence Q.adjMatrix maskB) (choiceListOfPattern Q B maskB hmask R)
  have hElen : E.length = Q.n := by
    dsimp only [E]
    rw [length_patternEdgeMat, Q.length_adjMatrix]
  rw [isAcyclicMat_boolMatTC_iff E, Pattern.isConsistent_iff]
  constructor
  · intro hno x hloop
    have hu : x.val.val < E.length := by omega
    have htc := (patternTCOfCtx_getD_iff Q B maskB hmask R x.val.isLt x.val.isLt).mpr hloop
    exact hno ⟨x.val.val, hu⟩ ((boolMatTC_getD_iff E hu hu).mp htc)
  · intro hno u hloop
    have hu : u.val < Q.n := by omega
    have htc := (boolMatTC_getD_iff E u.isLt u.isLt).mpr hloop
    exact hno ⟨⟨u.val, hu⟩⟩ ((patternTCOfCtx_getD_iff Q B maskB hmask R hu hu).mp htc)

/-- Exact agreement between `isReleasedByBits` and `lowerCore B b ⊆ I`. -/
theorem isReleasedByBits_iff (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B))
    (I : Finset Q.Elem) (b : Q.Elem) :
    isReleasedByBits Q.adjMatrix (coreList Q.adjMatrix maskB)
        (idealBitsOfCore Q B maskB hmask I) b.val.val = true ↔
      lowerCore B b ⊆ I := by
  unfold isReleasedByBits
  rw [List.all_eq_true]
  constructor
  · intro hall x hxD
    have hxC : x ∈ core B := mem_core.mpr (mem_lowerCore.mp hxD).1
    have hxb : x < b := (mem_lowerCore.mp hxD).2
    let ci := (coreEquiv Q B maskB hmask).symm ⟨x, hxC⟩
    have hci := hall ci.val (List.mem_range.mpr ci.isLt)
    rw [Bool.or_eq_true, Bool.not_eq_true'] at hci
    have hEq : coreEquiv Q B maskB hmask ci = ⟨x, hxC⟩ :=
      (coreEquiv Q B maskB hmask).apply_symm_apply ⟨x, hxC⟩
    have hxs : (coreList Q.adjMatrix maskB).getD ci.val 0 = x.val.val := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ci.isLt, Option.getD_some,
        ← coreEquiv_val Q B maskB hmask ci, hEq]
    have hlt : (Q.adjMatrix.getD x.val.val []).getD b.val.val false = true := by
      rw [Q.adjMatrix_getD, ← Q.elem_lt_iff]; exact hxb
    rw [hxs, hlt] at hci
    rcases hci with hfalse | hib
    · cases hfalse
    · rw [idealBitsOfCore_getD Q B maskB hmask I ci, hEq] at hib
      exact of_decide_eq_true hib
  · intro hsub ci hciR
    have hci : ci < (coreList Q.adjMatrix maskB).length := List.mem_range.mp hciR
    let xE := coreEquiv Q B maskB hmask ⟨ci, hci⟩
    have hxs : (coreList Q.adjMatrix maskB).getD ci 0 = xE.1.val.val := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hci, Option.getD_some]
      exact (coreEquiv_val Q B maskB hmask ⟨ci, hci⟩).symm
    rw [hxs, Q.adjMatrix_getD, Bool.or_eq_true, Bool.not_eq_true']
    by_cases hlt : Q.lt (xE.1.val, b.val) = true
    · right
      have hxD : xE.1 ∈ lowerCore B b :=
        mem_lowerCore.mpr ⟨mem_core.mp xE.2, (Q.elem_lt_iff _ _).mpr hlt⟩
      rw [idealBitsOfCore_getD Q B maskB hmask I ⟨ci, hci⟩]
      exact decide_eq_true (hsub hxD)
    · left
      exact Bool.eq_false_iff.mpr hlt

/-- Exact agreement between `releasedCountList` and `releasedCount B R I`. -/
theorem releasedCountList_eq (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B))
    (R : Pattern B) (I : Finset Q.Elem) :
    releasedCountList (Q.adjMatrix, maskB) (choiceListOfPattern Q B maskB hmask R)
        (idealBitsOfCore Q B maskB hmask I) =
      releasedCount B R I none ::
        (List.finRange (corePlusList Q.adjMatrix maskB).length).map fun j =>
          releasedCount B R I (some (corePlusEquiv Q B maskB hmask j)) := by
  classical
  unfold releasedCountList
  dsimp only
  congr 1
  · rw [releasedCount_eq]
    have hnd : ((antichainListOf Q.adjMatrix maskB).filter fun b =>
        !((corePlusList Q.adjMatrix maskB).any fun x =>
          (Q.adjMatrix.getD b []).getD x false) &&
        isReleasedByBits Q.adjMatrix (coreList Q.adjMatrix maskB)
          (idealBitsOfCore Q B maskB hmask I) b).Nodup :=
      (nodup_antichainListOf _ _).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij
      (fun b hb => ⟨⟨b, ((mem_antichainListOf_iff Q B maskB hmask b).mp
        (List.mem_filter.mp (List.mem_toFinset.mp hb)).1).1⟩⟩)
      (fun b hb => ?_)
      (fun b₁ _ b₂ _ h => by simpa using congrArg (fun x : Q.Elem => x.val.val) h)
      (fun b hb => ?_)
    · obtain ⟨hbList, hcond⟩ := List.mem_filter.mp (List.mem_toFinset.mp hb)
      obtain ⟨hbLt, hbB⟩ := (mem_antichainListOf_iff Q B maskB hmask b).mp hbList
      rw [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at hcond
      refine Finset.mem_filter.mpr ⟨hbB, ?_, ?_⟩
      · rw [deadline_eq_none_iff]
        intro hact
        have hin := (mem_activeAntichainList_iff Q B maskB hmask b).mpr ⟨hbLt, hact⟩
        exact hcond.1 ((mem_activeAntichainList_def Q.adjMatrix maskB b).mp hin).2
      · exact (isReleasedByBits_iff Q B maskB hmask I ⟨⟨b, hbLt⟩⟩).mp hcond.2
    · obtain ⟨hbB, hdead, hsub⟩ := Finset.mem_filter.mp hb
      have hbNotAct : b ∉ activeAntichain B := deadline_eq_none_iff.mp hdead
      have hbList : b.val.val ∈ antichainListOf Q.adjMatrix maskB :=
        (mem_antichainListOf_iff Q B maskB hmask b.val.val).mpr ⟨b.val.isLt, hbB⟩
      have hnotAny : ((corePlusList Q.adjMatrix maskB).any fun x =>
          (Q.adjMatrix.getD b.val.val []).getD x false) = false := by
        rw [Bool.eq_false_iff]
        intro hany
        have hin : b.val.val ∈ activeAntichainList Q.adjMatrix maskB :=
          (mem_activeAntichainList_def Q.adjMatrix maskB b.val.val).mpr ⟨hbList, hany⟩
        obtain ⟨_, hact⟩ := (mem_activeAntichainList_iff Q B maskB hmask b.val.val).mp hin
        exact hbNotAct hact
      refine ⟨b.val.val, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hbList, ?_⟩),
        by cases b; rfl⟩
      rw [Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨hnotAny, (isReleasedByBits_iff Q B maskB hmask I b).mpr hsub⟩
  · apply List.ext_getElem (by simp)
    intro j hj₁ hj₂
    have hj : j < (corePlusList Q.adjMatrix maskB).length := by simpa using hj₁
    simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, Fin.cast_mk]
    rw [releasedCount_eq]
    have hnd : ((List.range (activeAntichainList Q.adjMatrix maskB).length).filter fun i =>
        ((choiceListOfPattern Q B maskB hmask R).getD i 0 == j) &&
        isReleasedByBits Q.adjMatrix (coreList Q.adjMatrix maskB)
          (idealBitsOfCore Q B maskB hmask I)
          ((activeAntichainList Q.adjMatrix maskB).getD i 0)).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    let eB := activeEquiv Q B maskB hmask
    let eP := corePlusEquiv Q B maskB hmask
    refine Finset.card_bij
      (fun i hi => (eB ⟨i, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hi)).1⟩).1)
      (fun i hi => ?_)
      (fun i₁ hi₁ i₂ hi₂ h => by
        have heq := eB.injective (Subtype.ext h)
        exact congrArg Fin.val heq)
      (fun b hb => ?_)
    · obtain ⟨hiR, hcond⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
      have hiLt : i < (activeAntichainList Q.adjMatrix maskB).length := List.mem_range.mp hiR
      rw [Bool.and_eq_true, beq_iff_eq] at hcond
      have hgi : (choiceListOfPattern Q B maskB hmask R).getD i 0 =
          (patternToChoice Q B maskB hmask R ⟨i, hiLt⟩).val := by
        dsimp only [choiceListOfPattern]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hiLt]), Option.getD_some,
          List.getElem_map, List.getElem_finRange]
        simp only [Fin.cast_mk]
      have hbi : (activeAntichainList Q.adjMatrix maskB).getD i 0 = (eB ⟨i, hiLt⟩).1.val.val := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLt, Option.getD_some]
        exact (activeEquiv_val Q B maskB hmask ⟨i, hiLt⟩).symm
      have hfin : patternToChoice Q B maskB hmask R ⟨i, hiLt⟩ = ⟨j, hj⟩ :=
        Fin.ext (hgi.symm.trans hcond.1)
      have hch : R.choice (eB ⟨i, hiLt⟩).1 (eB ⟨i, hiLt⟩).2 = (eP ⟨j, hj⟩).1 := by
        have h2 := congrArg (fun x => (eP x).1) hfin
        dsimp only [patternToChoice, eP] at h2
        simpa only [Equiv.apply_symm_apply] using h2
      rw [hbi] at hcond
      refine Finset.mem_filter.mpr ⟨(mem_activeAntichain.mp (eB ⟨i, hiLt⟩).2).1,
        deadline_eq_some_iff.mpr ⟨(eB ⟨i, hiLt⟩).2, hch⟩,
        (isReleasedByBits_iff Q B maskB hmask I (eB ⟨i, hiLt⟩).1).mp hcond.2⟩
    · obtain ⟨_, hdead, hsub⟩ := Finset.mem_filter.mp hb
      obtain ⟨hbAct, hch⟩ := deadline_eq_some_iff.mp hdead
      let iF := eB.symm ⟨b, hbAct⟩
      have hbEq : eB iF = ⟨b, hbAct⟩ := eB.apply_symm_apply ⟨b, hbAct⟩
      have hgi : (choiceListOfPattern Q B maskB hmask R).getD iF.val 0 = j := by
        dsimp only [choiceListOfPattern]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [iF.isLt]),
          Option.getD_some, List.getElem_map, List.getElem_finRange]
        simp only [Fin.cast_mk, Fin.eta]
        have hfin : patternToChoice Q B maskB hmask R iF = ⟨j, hj⟩ := by
          apply eP.injective
          apply Subtype.ext
          dsimp only [patternToChoice, eP]
          rw [Equiv.apply_symm_apply]
          have hch' : R.choice (eB iF).1 (eB iF).2 = R.choice b hbAct := by
            congr 1; exact congrArg Subtype.val hbEq
          exact hch'.trans hch
        exact congrArg Fin.val hfin
      have hbi : (activeAntichainList Q.adjMatrix maskB).getD iF.val 0 = b.val.val := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem iF.isLt, Option.getD_some,
          ← activeEquiv_val Q B maskB hmask iF, hbEq]
      refine ⟨iF.val, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_range.mpr iF.isLt, ?_⟩), congrArg Subtype.val hbEq⟩
      rw [Bool.and_eq_true, beq_iff_eq, hgi, hbi]
      exact ⟨rfl, (isReleasedByBits_iff Q B maskB hmask I b).mpr hsub⟩

/-- **Injectivity of `encodeBranch2State`:** distinct pairs `(R, st)` with consistent `R`,
`st.ideal ⊆ core B`, and all queue counts `≤ Q.n` map to distinct bitstrings. -/
theorem encodeBranch2State_inj (Q : FinitePoset) (B : Finset Q.Elem) (maskB : List Bool)
    (hmask : ∀ x : Q.Elem, maskB.getD x.val.val false = decide (x ∈ B))
    {R₁ R₂ : Pattern B} (hR₁ : R₁.IsConsistent B) (hR₂ : R₂.IsConsistent B)
    {st₁ st₂ : DeadlineState B}
    (hI₁ : st₁.ideal ⊆ core B) (hI₂ : st₂.ideal ⊆ core B)
    (hq₁ : ∀ c, st₁.queue c ≤ Q.n) (hq₂ : ∀ c, st₂.queue c ≤ Q.n)
    (heq : encodeBranch2State Q B maskB hmask R₁ st₁ =
      encodeBranch2State Q B maskB hmask R₂ st₂) :
    R₁ = R₂ ∧ st₁ = st₂ := by
  unfold encodeBranch2State at heq
  have hpLen : (packList (bwOf Q.n) (profileListOfPattern Q B maskB hmask R₁)).length =
      (packList (bwOf Q.n) (profileListOfPattern Q B maskB hmask R₂)).length := by
    simp [length_packList, length_profileListOfPattern]
  have hiLen : (idealBitsOfCore Q B maskB hmask st₁.ideal).length =
      (idealBitsOfCore Q B maskB hmask st₂.ideal).length := by
    simp [length_idealBitsOfCore]
  have hprefLen : (packList (bwOf Q.n) (profileListOfPattern Q B maskB hmask R₁) ++
      idealBitsOfCore Q B maskB hmask st₁.ideal).length =
      (packList (bwOf Q.n) (profileListOfPattern Q B maskB hmask R₂) ++
      idealBitsOfCore Q B maskB hmask st₂.ideal).length := by
    simp [hpLen, hiLen]
  obtain ⟨hPref, hQbits⟩ := List.append_inj heq hprefLen
  obtain ⟨hPbits, hIbits⟩ := List.append_inj hPref hpLen
  have hProfEq : profileListOfPattern Q B maskB hmask R₁ =
      profileListOfPattern Q B maskB hmask R₂ :=
    packList_inj (by simp [length_profileListOfPattern])
      (fun _ hv => lt_two_pow_bwOf (mem_profileListOfPattern_le Q B maskB hmask R₁ hv))
      (fun _ hv => lt_two_pow_bwOf (mem_profileListOfPattern_le Q B maskB hmask R₂ hv))
      hPbits
  have hReq : R₁ = R₂ := by
    refine consistent_pattern_profile_injective hR₁ hR₂ fun u hu => ?_
    let j := (corePlusEquiv Q B maskB hmask).symm ⟨u, hu⟩
    have hj := congrArg (fun L : List ℕ => L.getD j.val 0) hProfEq
    dsimp only [profileListOfPattern] at hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [j.isLt]), Option.getD_some,
      List.getElem_map, List.getElem_finRange,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [j.isLt]), Option.getD_some,
      List.getElem_map, List.getElem_finRange] at hj
    simp only [Fin.cast_mk, Fin.eta] at hj
    have hEq : (corePlusEquiv Q B maskB hmask j).1 = u :=
      congrArg Subtype.val ((corePlusEquiv Q B maskB hmask).apply_symm_apply ⟨u, hu⟩)
    rwa [hEq] at hj
  have hIdealEq : st₁.ideal = st₂.ideal := by
    ext x
    by_cases hxC : x ∈ core B
    · let ci := (coreEquiv Q B maskB hmask).symm ⟨x, hxC⟩
      have hci := congrArg (fun L : List Bool => L.getD ci.val false) hIbits
      rw [idealBitsOfCore_getD, idealBitsOfCore_getD] at hci
      have hEq : (coreEquiv Q B maskB hmask ci).1 = x :=
        congrArg Subtype.val ((coreEquiv Q B maskB hmask).apply_symm_apply ⟨x, hxC⟩)
      rw [hEq] at hci
      exact ⟨fun h => of_decide_eq_true (hci.symm.trans (decide_eq_true h)),
        fun h => of_decide_eq_true (hci.trans (decide_eq_true h))⟩
    · exact ⟨fun h => (hxC (hI₁ h)).elim, fun h => (hxC (hI₂ h)).elim⟩
  have hQmem : ∀ (st : DeadlineState B), (∀ c, st.queue c ≤ Q.n) →
      ∀ v ∈ queueListOfState Q B maskB hmask st, v < 2 ^ bwOf Q.n := fun st hq v hv => by
    simp only [queueListOfState, List.mem_cons, List.mem_map] at hv
    rcases hv with rfl | ⟨j, _, rfl⟩
    · exact lt_two_pow_bwOf (hq none)
    · exact lt_two_pow_bwOf (hq (some (corePlusEquiv Q B maskB hmask j)))
  have hQlistEq : queueListOfState Q B maskB hmask st₁ =
      queueListOfState Q B maskB hmask st₂ :=
    packList_inj (by simp [length_queueListOfState]) (hQmem st₁ hq₁) (hQmem st₂ hq₂) hQbits
  have hQueueEq : st₁.queue = st₂.queue := by
    funext c
    cases c with
    | none =>
      exact (List.cons.inj hQlistEq).1
    | some u =>
      let j := (corePlusEquiv Q B maskB hmask).symm u
      have hj := congrArg (fun L : List ℕ => L.getD (j.val + 1) 0) hQlistEq
      rw [queueListOfState_getD_succ, queueListOfState_getD_succ] at hj
      have hEq : corePlusEquiv Q B maskB hmask j = u :=
        (corePlusEquiv Q B maskB hmask).apply_symm_apply u
      rwa [hEq] at hj
  exact ⟨hReq, DeadlineState.ext hIdealEq hQueueEq⟩

end Branch2Bridge

end Papers.arxiv_2608_19505
