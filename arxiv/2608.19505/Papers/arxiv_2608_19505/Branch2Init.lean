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
public import Papers.arxiv_2608_19505.ProfileEnumTM
public import Papers.arxiv_2608_19505.Branch2Bridge
public import Papers.arxiv_2608_19505.RadixMerge
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import Papers.arxiv_2608_19505.MaxAntichainTM
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Branch 2 Stage 2a: Consistent-Pattern Initializer

This module implements Stage 2a of Branch 2: filtering `enumProfilesOfPoset P` through
`decodeProfileBits` (Lemma 1) and `isAcyclicMat (patternTCOfCtx ...)` to build the deduplicated
initial deadline-DP layer `initBranch2 P` containing `(R, initialState B R)` with weight `1`
for every consistent pattern $R$, together with its multi-tape TM complexity bound.

## Main definitions

* `initBranch2Step`, `initBranch2`: Stage 2a consistent-pattern filter and initial DP layer.

## Main results

* `initBranch2Step_polyTime`: polynomial-time certificate for `initBranch2Step`.
* `initBranch2_spec`: exact 1:1 characterization of `initBranch2 P`.
* `initBranch2_inO`: multi-tape TM time and space bound
  $O((\mathrm{branch2ProfileBound}(P) + 1) \cdot (n + 1)^D)$.
-/

public section

namespace Papers.arxiv_2608_19505

open Turing.MultiTapeTM

section Branch2Stage2a

/-- Map one candidate profile entry `(profBits, _)` to `[(initKey, 1)]` if `profBits` decodes to
a consistent pattern $R$, or `[]` otherwise. -/
def initBranch2Step (p : Branch2Ctx × Entry) : List Entry :=
  let ctx := p.1
  let profBits := p.2.1
  let n := ctx.1.length
  let k := (coreList ctx.1 ctx.2).length
  let bw := bwOf n
  match decodeProfileBits ctx profBits with
  | none => []
  | some g =>
    let tc := patternTCOfCtx ctx g
    if isAcyclicMat tc then
      let iBits := List.replicate k false
      let q0 := releasedCountList ctx g iBits
      [(profBits ++ iBits ++ packList bw q0, 1)]
    else []

/-- Stage 2a initializer: all initial deadline-DP states `(R, (∅, A(∅)))` with weight `1` over
every consistent pattern $R$ of `orientPoset P`. -/
def initBranch2 (P : FinitePoset) : List Entry :=
  flatMapList initBranch2Step (orientCtx P) (enumProfilesOfPoset P)

/-- `initBranch2Step` is polynomial-time on `(ctx, entry)`. -/
theorem initBranch2Step_polyTime :
    ComputableInPolyTime initBranch2Step
      (encPair (encPair (encList encBits) encBits) encEntry) (encList encEntry) := by
  let encCtx := encPair (encList encBits) encBits
  let encIn := encPair encCtx encEntry
  have hCtx : ComputableInPolyTime (fun p : Branch2Ctx × Entry => p.1) encIn encCtx :=
    ComputableInPolyTime.fst encCtx encEntry
  have hProfBits : ComputableInPolyTime (fun p : Branch2Ctx × Entry => p.2.1) encIn encBits :=
    (ComputableInPolyTime.fst encBits encNat).comp (ComputableInPolyTime.snd encCtx encEntry)
  have hDec : ComputableInPolyTime (fun p : Branch2Ctx × Entry => decodeProfileBits p.1 p.2.1)
      encIn (encOption (encList encUnary)) :=
    decodeProfileBits_polyTime.comp (hCtx.prod hProfBits)
  let bodyFn : (Branch2Ctx × Entry) → List ℕ → List Entry := fun p g =>
    if isAcyclicMat (patternTCOfCtx p.1 g) then
      let iBits := List.replicate (coreList p.1.1 p.1.2).length false
      let q0 := releasedCountList p.1 g iBits
      [(p.2.1 ++ iBits ++ packList (bwOf p.1.1.length) q0, 1)]
    else []
  have hBody : ComputableInPolyTime
      (fun q : (Branch2Ctx × Entry) × List ℕ => bodyFn q.1 q.2)
      (encPair encIn (encList encUnary)) (encList encEntry) := by
    let encQ := encPair encIn (encList encUnary)
    have hCtx' := hCtx.comp (ComputableInPolyTime.fst encIn (encList encUnary))
    have hProfBits' := hProfBits.comp (ComputableInPolyTime.fst encIn (encList encUnary))
    have hg' := ComputableInPolyTime.snd encIn (encList encUnary)
    have htc := patternTCOfCtx_polyTime.comp (hCtx'.prod hg')
    have hAcyc := isAcyclicMat_polyTime.comp htc
    have hk := (ComputableInPolyTime.length_list encUnary).comp (coreList_polyTime.comp hCtx')
    have hiBits : ComputableInPolyTime
        (fun q : (Branch2Ctx × Entry) × List ℕ =>
          List.replicate (coreList q.1.1.1 q.1.1.2).length false) encQ encBits :=
      (ComputableInPolyTime.bitsReplicate false).comp hk
    have hq0 := releasedCountList_polyTime.comp (hCtx'.prod (hg'.prod hiBits))
    have hbw := bwOf_polyTime.comp ((ComputableInPolyTime.length_list encBits).comp
      ((ComputableInPolyTime.fst (encList encBits) encBits).comp hCtx'))
    have hqBits := packList_polyTime.comp (hbw.prod hq0)
    have hKey := ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsAppend hProfBits' hiBits) hqBits
    have hOne : ComputableInPolyTime (fun _ : (Branch2Ctx × Entry) × List ℕ => (1 : ℕ))
        encQ encNat := ComputableInPolyTime.const 1
    have hNil : ComputableInPolyTime (fun _ : (Branch2Ctx × Entry) × List ℕ => ([] : List Entry))
        encQ (encList encEntry) := ComputableInPolyTime.const []
    have hThen : ComputableInPolyTime
        (fun q : (Branch2Ctx × Entry) × List ℕ =>
          let iBits := List.replicate (coreList q.1.1.1 q.1.1.2).length false
          let q0 := releasedCountList q.1.1 q.2 iBits
          [(q.1.2.1 ++ iBits ++ packList (bwOf q.1.1.1.length) q0, 1)])
        encQ (encList encEntry) :=
      ComputableInPolyTime.cons' (hKey.prod hOne) hNil
    exact ComputableInPolyTime.ite hAcyc hThen hNil
  have hElim := ComputableInPolyTime.optionElimWithInput
    (encA := encIn) (encB := encList encUnary) (encC := encList encEntry)
    (value := fun p => decodeProfileBits p.1 p.2.1) (fallback := fun _ => ([] : List Entry))
    (body := bodyFn) hDec (ComputableInPolyTime.const []) hBody
  convert hElim using 1
  funext p
  unfold initBranch2Step
  dsimp only [bodyFn]
  cases decodeProfileBits p.1 p.2.1 <;> rfl

/-- **Complete specification of `initBranch2 P`:** deduplicated list of entries `(key, 1)` in exact
1:1 correspondence with `{ R : Pattern (orientAntichain P) // R.IsConsistent (orientAntichain P) }`
at `initialState (orientAntichain P) R`. -/
theorem initBranch2_spec (P : FinitePoset) :
    let Q := orientPoset P
    let B := orientAntichain P
    let maskB := maxAntichainMask P
    let hmask := (orientAntichain_spec P).2.2.2.2.2
    let L := initBranch2 P
    (L.map Prod.fst).Nodup ∧
    (∀ e ∈ L, e.1.length = branch2KeyLen (orientCtx P) ∧ e.2 = 1) ∧
    (∀ e ∈ L, ∃ R : Pattern B, R.IsConsistent B ∧
      e.1 = encodeBranch2State Q B maskB hmask R (initialState B R)) ∧
    (∀ R : Pattern B, R.IsConsistent B →
      (encodeBranch2State Q B maskB hmask R (initialState B R), 1) ∈ L) := by
  classical
  let Q := orientPoset P
  let B := orientAntichain P
  let maskB := maxAntichainMask P
  obtain ⟨_, hBcard, hwidthEq, hcoreCard, hcpLe, hmask⟩ := orientAntichain_spec P
  have hQn : Q.n = P.n := orientPoset_n P
  have htEq : (activeAntichainList Q.adjMatrix maskB).length = (activeAntichain B).card :=
    length_activeAntichainList Q B maskB hmask
  have hsEq : (corePlusList Q.adjMatrix maskB).length = (corePlus B).card :=
    length_corePlusList Q B maskB hmask
  have htn : (activeAntichainList Q.adjMatrix maskB).length ≤ P.n := by
    rw [htEq]
    exact (Finset.card_le_univ _).trans_eq (by rw [Q.card_elem, hQn])
  have hsn : (corePlusList Q.adjMatrix maskB).length ≤ P.n := by
    rw [hsEq]
    exact (Finset.card_le_univ _).trans_eq (by rw [Q.card_elem, hQn])
  have hs0 : (corePlusList Q.adjMatrix maskB).length = 0 →
      (activeAntichainList Q.adjMatrix maskB).length = 0 := fun h0 => by
    rw [hsEq, Finset.card_eq_zero] at h0
    rw [htEq, Finset.card_eq_zero]
    ext b
    simp only [Finset.notMem_empty, iff_false]
    intro hb
    obtain ⟨hbB, x, hxU⟩ := mem_activeAntichain.mp hb
    have hxcp := mem_corePlus_of_mem_upperCore hbB hxU
    rw [h0] at hxcp
    exact Finset.notMem_empty x hxcp
  have hEnumSpec := enumProfiles_spec htn hsn hs0
  have hProfEq : enumProfilesOfPoset P =
      enumProfiles P.n (activeAntichainList Q.adjMatrix maskB).length
        (corePlusList Q.adjMatrix maskB).length := enumProfilesOfPoset_eq P
  have hInitEq : initBranch2 P =
      (enumProfilesOfPoset P).flatMap fun e => initBranch2Step (orientCtx P, e) := by
    unfold initBranch2
    exact flatMapList_eq initBranch2Step (orientCtx P) (enumProfilesOfPoset P)
  have hEmptyBits : List.replicate (coreList Q.adjMatrix maskB).length false =
      idealBitsOfCore Q B maskB hmask ∅ :=
    (idealBitsOfCore_empty Q B maskB hmask).symm
  have hStepChar : ∀ e ∈ enumProfilesOfPoset P, ∀ e' ∈ initBranch2Step (orientCtx P, e),
      ∃ R : Pattern B, R.IsConsistent B ∧
        e.1 = packList (bwOf Q.n) (profileListOfPattern Q B maskB hmask R) ∧
        e' = (encodeBranch2State Q B maskB hmask R (initialState B R), 1) := by
    intro e he e' he'
    rw [hProfEq] at he
    obtain ⟨m, hmLen, hmSum, heKey⟩ := hEnumSpec.2.2.1 e he
    unfold initBranch2Step at he'
    dsimp only at he'
    rw [orientCtx_eq P] at he'
    change e' ∈ match decodeProfileBits (Q.adjMatrix, maskB) e.1 with
      | none => []
      | some g =>
        if isAcyclicMat (patternTCOfCtx (Q.adjMatrix, maskB) g) = true then
          [(e.1 ++ List.replicate (coreList Q.adjMatrix maskB).length false ++
              packList (bwOf Q.adjMatrix.length)
                (releasedCountList (Q.adjMatrix, maskB) g
                  (List.replicate (coreList Q.adjMatrix maskB).length false)), 1)]
        else [] at he'
    cases hdec : decodeProfileBits (Q.adjMatrix, maskB) e.1 with
    | none => rw [hdec] at he'; cases he'
    | some gList =>
      rw [hdec] at he'
      dsimp only at he'
      split_ifs at he' with hacyc
      · rw [List.mem_singleton] at he'
        subst he'
        rw [heKey, ← hQn] at hdec
        obtain ⟨R, hProfR, hgEq⟩ :=
          decodeProfileBits_sound Q B maskB hmask hmLen (by omega) hdec
        subst hgEq
        have hRcons : R.IsConsistent B :=
          (isAcyclicMat_patternTCOfCtx_iff Q B maskB hmask R).mp hacyc
        refine ⟨R, hRcons, by rw [heKey, hProfR, hQn], ?_⟩
        congr 1
        rw [Q.length_adjMatrix, heKey, ← hProfR, ← hQn, hEmptyBits,
          releasedCountList_eq Q B maskB hmask R ∅, encodeBranch2State_eq,
          initialState_ideal, queueListOfState_initialState]
      · cases he'
  have hStepLen : ∀ e : Entry, (initBranch2Step (orientCtx P, e)).length ≤ 1 := fun e => by
    unfold initBranch2Step
    dsimp only
    cases decodeProfileBits (orientCtx P) e.1 with
    | none => simp
    | some g => dsimp only; split_ifs <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hInitEq]
    have hndProf : ((enumProfilesOfPoset P).map Prod.fst).Nodup := by
      rw [hProfEq]; exact hEnumSpec.1
    have haux : ∀ L : List Entry, (L.map Prod.fst).Nodup →
        (∀ e ∈ L, e ∈ enumProfilesOfPoset P) →
        ((L.flatMap fun e => initBranch2Step (orientCtx P, e)).map Prod.fst).Nodup := by
      intro L hndL hsubL
      induction L with
      | nil => simp
      | cons a rest ih =>
        simp only [List.flatMap_cons, List.map_append, List.nodup_append]
        simp only [List.map_cons, List.nodup_cons] at hndL
        have haSub : a ∈ enumProfilesOfPoset P := hsubL a List.mem_cons_self
        have hrestSub : ∀ e ∈ rest, e ∈ enumProfilesOfPoset P :=
          fun e he => hsubL e (List.mem_cons_of_mem _ he)
        refine ⟨?_, ih hndL.2 hrestSub, ?_⟩
        · have hle := hStepLen a
          cases hst : initBranch2Step (orientCtx P, a) with
          | nil => simp
          | cons x xs =>
            rw [hst] at hle
            simp only [List.length_cons] at hle
            have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hxs; simp
        · intro k₁ hk₁ k₂ hk₂ heq
          subst heq
          rw [List.mem_map] at hk₁ hk₂
          obtain ⟨e₁, he₁, rfl⟩ := hk₁
          obtain ⟨e₂, he₂, hkEq⟩ := hk₂
          rw [List.mem_flatMap] at he₂
          obtain ⟨b, hbRest, hbStep⟩ := he₂
          obtain ⟨R₁, _, haKey, he₁Eq⟩ := hStepChar a haSub e₁ he₁
          obtain ⟨R₂, _, hbKey, he₂Eq⟩ := hStepChar b (hrestSub b hbRest) e₂ hbStep
          have hEncEq : encodeBranch2State Q B maskB hmask R₁ (initialState B R₁) =
              encodeBranch2State Q B maskB hmask R₂ (initialState B R₂) := by
            rw [he₁Eq, he₂Eq] at hkEq
            exact hkEq.symm
          have hPrefEq : packList (bwOf Q.n) (profileListOfPattern Q B maskB hmask R₁) =
              packList (bwOf Q.n) (profileListOfPattern Q B maskB hmask R₂) := by
            rw [encodeBranch2State_eq, encodeBranch2State_eq] at hEncEq
            have hpL : (packList (bwOf Q.n) (profileListOfPattern Q B maskB hmask R₁)).length =
                (packList (bwOf Q.n) (profileListOfPattern Q B maskB hmask R₂)).length := by
              simp [length_packList, length_profileListOfPattern]
            have hiL : (idealBitsOfCore Q B maskB hmask (initialState B R₁).ideal).length =
                (idealBitsOfCore Q B maskB hmask (initialState B R₂).ideal).length := by
              simp [length_idealBitsOfCore]
            have h1 := (List.append_inj hEncEq (by simp [hpL, hiL])).1
            exact (List.append_inj h1 hpL).1
          have haEqb : a.1 = b.1 := haKey.trans (hPrefEq.trans hbKey.symm)
          exact hndL.1 (haEqb ▸ List.mem_map_of_mem hbRest)
    exact haux (enumProfilesOfPoset P) hndProf (fun _ h => h)
  · intro e' he'
    rw [hInitEq, List.mem_flatMap] at he'
    obtain ⟨e, he, he'⟩ := he'
    obtain ⟨R, _, _, rfl⟩ := hStepChar e he e' he'
    refine ⟨?_, rfl⟩
    dsimp only
    rw [orientCtx_eq P]
    exact length_encodeBranch2State Q B maskB hmask R (initialState B R)
  · intro e' he'
    rw [hInitEq, List.mem_flatMap] at he'
    obtain ⟨e, he, he'⟩ := he'
    obtain ⟨R, hR, _, rfl⟩ := hStepChar e he e' he'
    exact ⟨R, hR, rfl⟩
  · intro R hR
    rw [hInitEq, List.mem_flatMap]
    let m := profileListOfPattern Q B maskB hmask R
    have hmLen : m.length = (corePlusList Q.adjMatrix maskB).length :=
      length_profileListOfPattern Q B maskB hmask R
    have hmSum : m.sum = (activeAntichainList Q.adjMatrix maskB).length :=
      sum_profileListOfPattern Q B maskB hmask R
    have hmIn : packList (bwOf P.n) m ∈ (enumProfilesOfPoset P).map Prod.fst := by
      rw [hProfEq]
      exact hEnumSpec.2.2.2 m hmLen hmSum
    rw [List.mem_map] at hmIn
    obtain ⟨e, he, heKey⟩ := hmIn
    refine ⟨e, he, ?_⟩
    unfold initBranch2Step
    dsimp only
    rw [orientCtx_eq P, heKey, ← hQn]
    dsimp only [m]
    rw [decodeProfileBits_of_consistent Q B maskB hmask hR]
    dsimp only
    have hacyc : isAcyclicMat (patternTCOfCtx (Q.adjMatrix, maskB)
        (choiceListOfPattern Q B maskB hmask R)) = true :=
      (isAcyclicMat_patternTCOfCtx_iff Q B maskB hmask R).mpr hR
    rw [ite_eq_left_iff.mpr fun h => (h hacyc).elim, List.mem_singleton]
    congr 1
    rw [Q.length_adjMatrix, hEmptyBits, releasedCountList_eq Q B maskB hmask R ∅,
      encodeBranch2State_eq, initialState_ideal, queueListOfState_initialState]

/-- **Multi-tape TM time and space bound for `initBranch2`:** computes the initial deadline-DP
layer in time and space $O((\mathrm{branch2ProfileBound}(P) + 1) \cdot (n + 1)^D)$. -/
theorem initBranch2_inO :
    ∃ D : ℕ, ComputableInO initBranch2 encFinitePoset (encList encEntry)
      (fun P => (branch2ProfileBound P + 1) * (P.n + 1) ^ D)
      (fun P => (branch2ProfileBound P + 1) * (P.n + 1) ^ D) := by
  obtain ⟨D1, hEnumO⟩ := enumProfilesOfPoset_inO
  obtain ⟨Tc, Sc, hTc, hSc, hCtxO⟩ := orientCtx_polyTime.exists_computableInO
  obtain ⟨cc, dc, hTcLe⟩ := hTc.exists_le
  obtain ⟨csc, dsc, hScLe⟩ := hSc.exists_le
  obtain ⟨D2, hMapO⟩ := flatMapList_inO initBranch2Step_polyTime
  let D := max (max D1 (2 * max dc dsc)) (2 * D2 + 2)
  let U : FinitePoset → ℕ := fun P => (branch2ProfileBound P + 1) * (P.n + 1) ^ D
  have hEncLen : ∀ P : FinitePoset, (encFinitePoset P).length + 1 ≤ 3 * (P.n + 1) ^ 2 := fun P => by
    rw [length_encFinitePoset]; nlinarith
  have hPowEnc : ∀ (d : ℕ) (P : FinitePoset), 2 * d ≤ D →
      ((encFinitePoset P).length + 1) ^ d ≤ 3 ^ d * (P.n + 1) ^ D := fun d P hd => by
    have h2 : ((encFinitePoset P).length + 1) ^ d ≤ 3 ^ d * (P.n + 1) ^ (2 * d) := by
      calc ((encFinitePoset P).length + 1) ^ d
          ≤ (3 * (P.n + 1) ^ 2) ^ d := Nat.pow_le_pow_left (hEncLen P) d
        _ = 3 ^ d * ((P.n + 1) ^ 2) ^ d := mul_pow _ _ _
        _ = 3 ^ d * (P.n + 1) ^ (2 * d) := by rw [← pow_mul]
    exact h2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hd))
  have hD1 : D1 ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hDc : 2 * dc ≤ D :=
    (Nat.mul_le_mul_left 2 (le_max_left dc dsc)).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  have hDsc : 2 * dsc ≤ D :=
    (Nat.mul_le_mul_left 2 (le_max_right dc dsc)).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  have hD2 : 2 * D2 + 2 ≤ D := le_max_right _ _
  have hCtxU : ComputableInO orientCtx encFinitePoset (encPair (encList encBits) encBits) U U := by
    refine hCtxO.mono (cc * 3 ^ dc + csc * 3 ^ dsc) (fun P => ?_) (fun P => ?_)
    · have hUge : (P.n + 1) ^ D ≤ U P := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      calc Tc P ≤ cc * ((encFinitePoset P).length + 1) ^ dc := hTcLe P
        _ ≤ cc * (3 ^ dc * (P.n + 1) ^ D) := Nat.mul_le_mul_left _ (hPowEnc dc P hDc)
        _ ≤ cc * (3 ^ dc * U P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hUge)
        _ = cc * 3 ^ dc * U P := by ring
        _ ≤ (cc * 3 ^ dc + csc * 3 ^ dsc) * (U P + 1) :=
            Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_succ _)
    · have hUge : (P.n + 1) ^ D ≤ U P := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      calc Sc P ≤ csc * ((encFinitePoset P).length + 1) ^ dsc := hScLe P
        _ ≤ csc * (3 ^ dsc * (P.n + 1) ^ D) := Nat.mul_le_mul_left _ (hPowEnc dsc P hDsc)
        _ ≤ csc * (3 ^ dsc * U P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hUge)
        _ = csc * 3 ^ dsc * U P := by ring
        _ ≤ (cc * 3 ^ dc + csc * 3 ^ dsc) * (U P + 1) :=
            Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_succ _)
  have hEnumU : ComputableInO enumProfilesOfPoset encFinitePoset (encList encEntry) U U := by
    have hle : ∀ P, (branch2ProfileBound P + 1) * (P.n + 1) ^ D1 ≤ U P := fun P =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hD1)
    exact hEnumO.mono 1 (fun P => by simpa using (hle P).trans (Nat.le_succ _))
      (fun P => by simpa using (hle P).trans (Nat.le_succ _))
  have hComp := hMapO.comp (hCtxU.prod hEnumU)
  have hSz : ∀ P : FinitePoset,
      ((encPair (encList encBits) encBits) (orientCtx P)).length ≤ 10 * (P.n + 1) ^ 2 ∧
      (enumProfilesOfPoset P).length ≤ branch2ProfileBound P + 1 ∧
      maxElemLen encEntry (enumProfilesOfPoset P) ≤ 4 * (P.n + 1) ^ 2 + 4 := fun P => by
    obtain ⟨_, hBcard, hwidthEq, hcoreCard, hcpLe, hmask⟩ := orientAntichain_spec P
    let Q := orientPoset P
    let B := orientAntichain P
    have hQn : Q.n = P.n := orientPoset_n P
    have hCtxLen : ((encPair (encList encBits) encBits) (orientCtx P)).length ≤
        10 * (P.n + 1) ^ 2 := by
      rw [length_encPair, orientCtx_fst, orientCtx_snd, encBits_apply]
      have hAdj : (encList encBits Q.adjMatrix).length ≤ Q.n * (2 * Q.n + 1) := by
        have h1 := length_encList_le encBits Q.adjMatrix fun r hr => by
          simpa [encBits_apply] using (Q.length_adjMatrix_row hr).le
        rwa [Q.length_adjMatrix] at h1
      have hMaskLen : (maxAntichainMask P).length = P.n := length_maxAntichainMask P
      rw [hQn] at hAdj
      nlinarith
    have htEq : (activeAntichainList Q.adjMatrix (maxAntichainMask P)).length =
        (activeAntichain B).card :=
      length_activeAntichainList Q B (maxAntichainMask P) hmask
    have hsEq : (corePlusList Q.adjMatrix (maxAntichainMask P)).length = (corePlus B).card :=
      length_corePlusList Q B (maxAntichainMask P) hmask
    have htn : (activeAntichainList Q.adjMatrix (maxAntichainMask P)).length ≤ P.n := by
      rw [htEq]; exact (Finset.card_le_univ _).trans_eq (by rw [Q.card_elem, hQn])
    have hsn : (corePlusList Q.adjMatrix (maxAntichainMask P)).length ≤ P.n := by
      rw [hsEq]; exact (Finset.card_le_univ _).trans_eq (by rw [Q.card_elem, hQn])
    have hs0 : (corePlusList Q.adjMatrix (maxAntichainMask P)).length = 0 →
        (activeAntichainList Q.adjMatrix (maxAntichainMask P)).length = 0 := fun h0 => by
      rw [hsEq, Finset.card_eq_zero] at h0
      rw [htEq, Finset.card_eq_zero]
      ext b; simp only [Finset.notMem_empty, iff_false]
      intro hb
      obtain ⟨hbB, x, hxU⟩ := mem_activeAntichain.mp hb
      have hxcp := mem_corePlus_of_mem_upperCore hbB hxU
      rw [h0] at hxcp; exact Finset.notMem_empty x hxcp
    have hMaxE : maxElemLen encEntry (enumProfilesOfPoset P) ≤ 4 * (P.n + 1) ^ 2 + 4 := by
      rw [enumProfilesOfPoset_eq]
      have hSpec := enumProfiles_spec (n := P.n) htn hsn hs0
      refine maxElemLen_le_of_forall encEntry fun e he => ?_
      obtain ⟨hkL, hw1⟩ := hSpec.2.1 e he
      rw [length_encEntry_le_of_key_weight, hkL, hw1]
      have hbw : bwOf P.n ≤ P.n + 1 := bwOf_le P.n
      have hsz1 : Nat.size 1 = 1 := by decide
      rw [hsz1]
      nlinarith
    exact ⟨hCtxLen, length_enumProfilesOfPoset_le P, hMaxE⟩
  have hMapBound : ∀ P : FinitePoset,
      ((encPair (encPair (encList encBits) encBits) (encList encEntry))
          (orientCtx P, enumProfilesOfPoset P)).length +
        ((enumProfilesOfPoset P).length + 1) *
          (max ((encPair (encList encBits) encBits) (orientCtx P)).length
            (maxElemLen encEntry (enumProfilesOfPoset P)) + 1) ^ D2 ≤
      (40 + 2 * 11 ^ D2) * U P := fun P => by
    obtain ⟨hCtxL, hLenE, hMaxE⟩ := hSz P
    have hNge1 : 1 ≤ P.n + 1 := Nat.succ_pos _
    have hUge : (P.n + 1) ^ D ≤ U P := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hSqLe : (P.n + 1) ^ 2 ≤ (P.n + 1) ^ D := Nat.pow_le_pow_right hNge1 (by omega)
    have hEncPairB : ((encPair (encPair (encList encBits) encBits) (encList encEntry))
        (orientCtx P, enumProfilesOfPoset P)).length ≤ 40 * U P := by
      rw [length_encPair]
      dsimp only
      have hEncL : (encList encEntry (enumProfilesOfPoset P)).length ≤
          (branch2ProfileBound P + 1) * (2 * (4 * (P.n + 1) ^ 2 + 4) + 1) :=
        (length_encList_le encEntry _ fun e he =>
          (length_le_maxElemLen_of_mem encEntry he).trans hMaxE).trans
          (Nat.mul_le_mul_right _ hLenE)
      have h1 : 2 * (4 * (P.n + 1) ^ 2 + 4) + 1 ≤ 17 * (P.n + 1) ^ 2 := by nlinarith
      have h2 : (encList encEntry (enumProfilesOfPoset P)).length ≤ 17 * U P := by
        calc (encList encEntry (enumProfilesOfPoset P)).length
            ≤ (branch2ProfileBound P + 1) * (17 * (P.n + 1) ^ D) :=
              hEncL.trans (Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_left 17 hSqLe)))
          _ = 17 * U P := by ring
      have h3 : 2 * ((encPair (encList encBits) encBits) (orientCtx P)).length + 1 ≤
          21 * U P := by
        have : 10 * (P.n + 1) ^ 2 ≤ 10 * U P :=
          (Nat.mul_le_mul_left 10 hSqLe).trans (Nat.mul_le_mul_left 10 hUge)
        have : 1 ≤ U P := (Nat.one_le_pow D (P.n + 1) hNge1).trans hUge
        omega
      omega
    have hProdB : ((enumProfilesOfPoset P).length + 1) *
        (max ((encPair (encList encBits) encBits) (orientCtx P)).length
          (maxElemLen encEntry (enumProfilesOfPoset P)) + 1) ^ D2 ≤
        2 * 11 ^ D2 * U P := by
      have hbase : max ((encPair (encList encBits) encBits) (orientCtx P)).length
          (maxElemLen encEntry (enumProfilesOfPoset P)) + 1 ≤ 11 * (P.n + 1) ^ 2 := by
        have h1 : 4 * (P.n + 1) ^ 2 + 4 ≤ 10 * (P.n + 1) ^ 2 := by nlinarith
        have h2 := max_le hCtxL (hMaxE.trans h1)
        nlinarith
      have h1 : (max ((encPair (encList encBits) encBits) (orientCtx P)).length
          (maxElemLen encEntry (enumProfilesOfPoset P)) + 1) ^ D2 ≤
          11 ^ D2 * (P.n + 1) ^ D := by
        calc _ ≤ (11 * (P.n + 1) ^ 2) ^ D2 := Nat.pow_le_pow_left hbase D2
          _ = 11 ^ D2 * ((P.n + 1) ^ 2) ^ D2 := mul_pow _ _ _
          _ = 11 ^ D2 * (P.n + 1) ^ (2 * D2) := by rw [← pow_mul]
          _ ≤ 11 ^ D2 * (P.n + 1) ^ D :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hNge1 (by omega))
      calc ((enumProfilesOfPoset P).length + 1) * _
          ≤ (2 * (branch2ProfileBound P + 1)) * (11 ^ D2 * (P.n + 1) ^ D) :=
            Nat.mul_le_mul (by omega) h1
        _ = 2 * 11 ^ D2 * U P := by ring
    calc _ ≤ 40 * U P + 2 * 11 ^ D2 * U P := Nat.add_le_add hEncPairB hProdB
      _ = (40 + 2 * 11 ^ D2) * U P := by ring
  refine ⟨D, hComp.mono (42 + 2 * 11 ^ D2) (fun P => ?_) (fun P => ?_)⟩
  · dsimp only [Function.comp_apply]
    have hm := hMapBound P
    calc U P + U P + _ ≤ U P + U P + (40 + 2 * 11 ^ D2) * U P := Nat.add_le_add_left hm _
      _ = (42 + 2 * 11 ^ D2) * U P := by ring
      _ ≤ (42 + 2 * 11 ^ D2) * (U P + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  · dsimp only [Function.comp_apply]
    have hm := hMapBound P
    calc U P + U P + _ ≤ U P + U P + (40 + 2 * 11 ^ D2) * U P := Nat.add_le_add_left hm _
      _ = (42 + 2 * 11 ^ D2) * U P := by ring
      _ ≤ (42 + 2 * 11 ^ D2) * (U P + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

end Branch2Stage2a

end Papers.arxiv_2608_19505
