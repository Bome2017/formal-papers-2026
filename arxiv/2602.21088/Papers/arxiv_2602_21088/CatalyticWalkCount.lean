module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Edenhofer, "A Space-space Trade-off
   for Directed st-Connectivity", arXiv:2602.21088, https://arxiv.org/abs/2602.21088. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21088.CatalyticModWalk
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Binary Walk Counting Trade-off (Theorems 1.1 and 2.5)

Compiles `CRRWalkState` (Algorithm 2 + CRR-to-binary) through a two-pass `CatalyticRAM`
(`stconWalkRAM`) on canonical `Cslib.Complexity.STCONInstance` graphs to output the exact binary
representation (`encNat`) of the number of length-`ℓ` `st`-walks `N_ℓ(s, t)`:

* **Theorem 1.1 (exact walk-counting part, `theorem_1_1_walkCount_tradeoff`)**: computes
  `N_ℓ(s, t)` in regular space `O(log ℓ · log k + log n)` and catalytic space
  `O((n / k) · log ℓ · log n)` (hence `O((n / k) · log² n)`).
* **Theorem 2.5 (warmup exact walk-counting part, `theorem_2_5_warmup_walkCount`)**: the `k = 1`
  specialization computing exact binary `N_ℓ(s, t)` in `O(log n)` regular space and
  `O(n · log² n)` catalytic space.

## Main definitions

* `Papers.arxiv_2602_21088.STCONWalkQuery`, `encSTCONWalkQuery`.

## Main results

* `Papers.arxiv_2602_21088.theorem_1_1_walkCount_tradeoff`.
* `Papers.arxiv_2602_21088.theorem_2_5_warmup_walkCount`.
-/

public section

namespace Papers.arxiv_2602_21088

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.Complexity

/-! ### Part 1: Exact Walk-Counting Query Structure and Encoding -/

/-- An exact walk-counting query `(G, ℓ, k)` with `1 ≤ ℓ ≤ n`, `1 ≤ k ≤ n`. -/
@[ext] structure STCONWalkQuery where
  /-- Underlying directed `st`-connectivity instance `(n, adj, s, t)`. -/
  graph : STCONInstance
  /-- Walk length `ℓ ∈ [n]`. -/
  len : ℕ
  /-- Partition trade-off parameter `k ∈ [n]`. -/
  param : ℕ
  hlen_pos : 1 ≤ len
  hlen_le : len ≤ graph.n
  hparam_pos : 1 ≤ param
  hparam_le : param ≤ graph.n

/-- Canonical binary encoding of `STCONWalkQuery`: framed binary `(ℓ, k)` followed by
`encSTCON Q.graph`. -/
@[expose] def encSTCONWalkQuery : STCONWalkQuery ↪ List Bool where
  toFun Q := encPair encNat (encPair encNat encSTCON) (Q.len, Q.param, Q.graph)
  inj' a b h := by
    have h' := (encPair encNat (encPair encNat encSTCON)).injective h
    rcases Prod.mk.inj h' with ⟨hℓ, h1⟩
    rcases Prod.mk.inj h1 with ⟨hk, hg⟩
    exact STCONWalkQuery.ext hg hℓ hk

/-! ### Part 2: `STCONWalkRAM` Definition and `ComputableInSpace` Transitions -/

private abbrev STCONWalkState :=
  (((ℕ × ℕ × ℕ × ℕ) × Bool) × ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ))) × CRRWalkState

private def encSTCONWalkState : STCONWalkState ↪ List Bool :=
  encPair (encPair (encPair encNat4 encBool) (encPair encNat5 encNat2)) encCRRWalkState

private theorem length_encSTCONWalkState_le (ph pos v p2 : ℕ) (fl : Bool)
    (a1 a2 a3 a4 a5 bi ol : ℕ) (cw : CRRWalkState) :
    (encSTCONWalkState ((((ph, pos, v, p2), fl), ((a1, a2, a3, a4, a5), (bi, ol))), cw)).length ≤
      128 * ((encNat ph).length + (encNat pos).length + (encNat v).length + (encNat p2).length +
        (encNat a1).length + (encNat a2).length + (encNat a3).length + (encNat a4).length +
        (encNat a5).length + (encNat bi).length + (encNat ol).length) +
      (encCRRWalkState cw).length + 256 := by
  change (encPair (encPair (encPair encNat4 encBool) (encPair encNat5 encNat2))
    encCRRWalkState _).length ≤ _
  enc_len

private def stconWalkInit : STCONWalkState :=
  ((((0, 0, 0, 1), false), ((0, 0, 0, 0, 0), (0, 0))), crrWalkInit 0 0 0 0 0 0 0 0)

private def stconWalkRAM : CatalyticRAM STCONWalkState where
  init := stconWalkInit
  query st :=
    let phase := st.1.1.1.1
    let pos := st.1.1.1.2.1
    let n := st.1.2.1.2.2.1
    if phase = 5 ∨ phase = 6 then
      pos + (crrWalkEdgeQuery st.2).1 * n + (crrWalkEdgeQuery st.2).2
    else pos
  catIdx st :=
    if (st.1.1.1.1 = 5 ∨ st.1.1.1.1 = 6) ∧ !crrWalkDone st.2 then crrWalkCatIdx st.2 else 0
  catWrite p :=
    if (p.1.1.1.1.1 = 5 ∨ p.1.1.1.1.1 = 6) ∧ !crrWalkDone p.1.2 then
      crrWalkCatWrite p.1.2 p.2.2
    else p.2.2
  emit p :=
    let st := p.1
    let phase := st.1.1.1.1
    let bitIdx := st.1.2.2.1
    let outLen := st.1.2.2.2
    let cw := st.2
    if phase = 6 ∧ !crrWalkDone cw ∧ cw.2.1.1.1 = 2 ∧ bitIdx < outLen then [cw.2.1.2.1] else []
  halted st := decide (st.1.1.1.1 = 6) && crrWalkDone st.2
  finish _ := []
  next p :=
    let st := p.1
    let inp := p.2.1
    let cb := p.2.2
    let phase := st.1.1.1.1
    let pos := st.1.1.1.2.1
    let val := st.1.1.1.2.2.1
    let pow2 := st.1.1.1.2.2.2
    let flag := st.1.1.2
    let ℓ := st.1.2.1.1
    let k := st.1.2.1.2.1
    let n := st.1.2.1.2.2.1
    let s := st.1.2.1.2.2.2.1
    let t := st.1.2.1.2.2.2.2
    let bitIdx := st.1.2.2.1
    let outLen := st.1.2.2.2
    let cw := st.2
    if phase < 2 then
      if flag then
        let val' := if inp.getD false then val + pow2 else val
        ((((phase, pos + 1, val', 2 * pow2), false), ((ℓ, k, n, s, t), (bitIdx, outLen))), cw)
      else if inp == some true then
        ((((phase, pos + 1, val, pow2), true), ((ℓ, k, n, s, t), (bitIdx, outLen))), cw)
      else if phase = 0 then
        ((((1, pos + 1, 0, 1), false), ((val, k, n, s, t), (0, 0))), cw)
      else
        ((((2, pos + 1, 0, 1), false), ((ℓ, val, n, s, t), (0, 0))), cw)
    else if phase = 2 then
      if inp == some true then
        ((((2, pos + 1, 0, 1), false), ((ℓ, k, n + 1, s, t), (0, 0))), cw)
      else
        ((((3, pos + 1, 0, 1), false), ((ℓ, k, n, s, t), (0, 0))), cw)
    else if phase = 3 then
      if inp == some true then
        ((((3, pos + 1, 0, 1), false), ((ℓ, k, n, s + 1, t), (0, 0))), cw)
      else
        ((((4, pos + 1, 0, 1), false), ((ℓ, k, n, s, t), (0, 0))), cw)
    else if phase = 4 then
      if inp == some true then
        ((((4, pos + 1, 0, 1), false), ((ℓ, k, n, s, t + 1), (0, 0))), cw)
      else
        let r := natClog2 ℓ
        let blk := (n + k - 1) / k
        let N := ℓ * (Nat.log2 n + 1) + 1
        ((((5, pos + 1, 0, 1), false), ((ℓ, k, n, s, t), (0, 0))), crrWalkInit n s t ℓ k r blk N)
    else if phase = 5 then
      if crrWalkDone cw then
        let r := natClog2 ℓ
        let blk := (n + k - 1) / k
        let N := ℓ * (Nat.log2 n + 1) + 1
        ((((6, pos, 0, 1), false), ((ℓ, k, n, s, t), (0, outLen))), crrWalkInit n s t ℓ k r blk N)
      else
        let isEmit := decide (cw.2.1.1.1 = 2)
        let bitIdx' := if isEmit then bitIdx + 1 else bitIdx
        let outLen' := if isEmit && cw.2.1.2.1 then bitIdx + 1 else outLen
        ((((5, pos, 0, 1), false), ((ℓ, k, n, s, t), (bitIdx', outLen'))),
          crrWalkStep cw (inp.getD false) cb)
    else
      if crrWalkDone cw then st
      else
        let isEmit := decide (cw.2.1.1.1 = 2)
        let bitIdx' := if isEmit then bitIdx + 1 else bitIdx
        ((((6, pos, 0, 1), false), ((ℓ, k, n, s, t), (bitIdx', outLen))),
          crrWalkStep cw (inp.getD false) cb)

private theorem stconWalkRAM_query_inSpace :
    ComputableInSpace stconWalkRAM.query encSTCONWalkState encNat
      fun st => (encSTCONWalkState st).length := by
  have hid := inSpace_id encSTCONWalkState
  have hphase := fst' (fst' (fst' (fst' hid)))
  have hpos := fst' (snd' (fst' (fst' (fst' hid))))
  have hn := fst' (snd' (snd' (fst' (snd' (fst' hid)))))
  have hcw := snd' hid
  have heq := budget_crrWalkEdgeQuery hcw
  have h56 := budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 || p.2)
    (budget_prod (budget_natEq hphase (bNatConst 5)) (budget_natEq hphase (bNatConst 6)))
  refine (budget_ite h56
    (budget_natAdd (budget_natAdd hpos (budget_natMul (fst' heq) hn)) (snd' heq))
    hpos).of_enc_eq fun st => ?_
  simp [stconWalkRAM]

private theorem stconWalkRAM_catIdx_inSpace :
    ComputableInSpace stconWalkRAM.catIdx encSTCONWalkState encNat
      fun st => (encSTCONWalkState st).length := by
  have hid := inSpace_id encSTCONWalkState
  have hphase := fst' (fst' (fst' (fst' hid)))
  have hcw := snd' hid
  have hdone := snd' (snd' (snd' (fst' (snd' hcw))))
  have hcond := budget_finite (encC := encBool)
    (fun p : (Bool × Bool) × Bool => (p.1.1 || p.1.2) && !p.2)
    (budget_prod
      (budget_prod (budget_natEq hphase (bNatConst 5)) (budget_natEq hphase (bNatConst 6)))
      hdone)
  refine (budget_ite hcond (budget_crrWalkCatIdx hcw) (bNatConst 0)).of_enc_eq fun st => ?_
  simp [stconWalkRAM, crrWalkDone_eq]

private theorem stconWalkRAM_catWrite_inSpace :
    ComputableInSpace stconWalkRAM.catWrite
      (CatalyticQueryMachine.encCatStateRead encSTCONWalkState) encBool
      fun p => (CatalyticQueryMachine.encCatStateRead encSTCONWalkState p).length := by
  have hst := fst encSTCONWalkState (encPair (encOption encBool) encBool)
  have hcb := snd' (snd encSTCONWalkState (encPair (encOption encBool) encBool))
  have hphase := fst' (fst' (fst' (fst' hst)))
  have hcw := snd' hst
  have hdone := snd' (snd' (snd' (fst' (snd' hcw))))
  have hcond := budget_finite (encC := encBool)
    (fun p : (Bool × Bool) × Bool => (p.1.1 || p.1.2) && !p.2)
    (budget_prod
      (budget_prod (budget_natEq hphase (bNatConst 5)) (budget_natEq hphase (bNatConst 6)))
      hdone)
  refine (budget_ite hcond (budget_crrWalkCatWrite hcw hcb) hcb).of_enc_eq fun p => ?_
  simp [stconWalkRAM, crrWalkDone_eq]

private theorem stconWalkRAM_emit_inSpace :
    ComputableInSpace stconWalkRAM.emit
      (CatalyticQueryMachine.encCatStateRead encSTCONWalkState) encBits
      fun p => (CatalyticQueryMachine.encCatStateRead encSTCONWalkState p).length := by
  have hst := fst encSTCONWalkState (encPair (encOption encBool) encBool)
  have hphase := fst' (fst' (fst' (fst' hst)))
  have hbi := fst' (snd' (snd' (fst' hst)))
  have hol := snd' (snd' (snd' (fst' hst)))
  have hcw := snd' hst
  have hsub := fst' (fst' (fst' (snd' hcw)))
  have hbv := fst' (snd' (fst' (snd' hcw)))
  have hdone := snd' (snd' (snd' (fst' (snd' hcw))))
  have hcond := budget_finite (encC := encBool)
    (fun p : (Bool × Bool) × (Bool × Bool) => p.1.1 && !p.1.2 && p.2.1 && p.2.2)
    (budget_prod
      (budget_prod (budget_natEq hphase (bNatConst 6)) hdone)
      (budget_prod (budget_natEq hsub (bNatConst 2)) (budget_natLt hbi hol)))
  refine (budget_finite (encC := encBits)
    (fun p : Bool × Bool => if p.1 then [p.2] else [])
    (budget_prod hcond hbv)).of_enc_eq fun p => ?_
  simp [stconWalkRAM, crrWalkDone_eq, Bool.and_assoc]

private theorem stconWalkRAM_halted_inSpace :
    ComputableInSpace stconWalkRAM.halted encSTCONWalkState encBool
      fun st => (encSTCONWalkState st).length := by
  have hid := inSpace_id encSTCONWalkState
  have hphase := fst' (fst' (fst' (fst' hid)))
  have hcw := snd' hid
  have hdone := snd' (snd' (snd' (fst' (snd' hcw))))
  refine (budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 && p.2)
    (budget_prod (budget_natEq hphase (bNatConst 6)) hdone)).of_enc_eq fun st => ?_
  simp [stconWalkRAM, crrWalkDone_eq]

private theorem stconWalkRAM_finish_inSpace :
    ComputableInSpace stconWalkRAM.finish encSTCONWalkState encBits
      fun st => (encSTCONWalkState st).length :=
  budget_const (encB := encBits) []

private theorem stconWalkRAM_next_inSpace :
    ComputableInSpace stconWalkRAM.next
      (CatalyticQueryMachine.encCatStateRead encSTCONWalkState) encSTCONWalkState
      fun p => (CatalyticQueryMachine.encCatStateRead encSTCONWalkState p).length := by
  let encIn := CatalyticQueryMachine.encCatStateRead encSTCONWalkState
  have hst := fst encSTCONWalkState (encPair (encOption encBool) encBool)
  have hrest := snd encSTCONWalkState (encPair (encOption encBool) encBool)
  have hinp := fst' hrest
  have hcb := snd' hrest
  have hhd := fst' (fst' hst)
  have h4 := fst' hhd
  have hphase := fst' h4
  have hpos := fst' (snd' h4)
  have hval := fst' (snd' (snd' h4))
  have hpow2 := snd' (snd' (snd' h4))
  have hflag := snd' hhd
  have h5 := fst' (snd' (fst' hst))
  have hℓ := fst' h5
  have hk := fst' (snd' h5)
  have hn := fst' (snd' (snd' h5))
  have hs := fst' (snd' (snd' (snd' h5)))
  have ht := snd' (snd' (snd' (snd' h5)))
  have h2 := snd' (snd' (fst' hst))
  have hbi := fst' h2
  have hol := snd' h2
  have hcw := snd' hst
  have heb := budget_finite (encC := encBool) (fun o : Option Bool => o.getD false) hinp
  have hisT := budget_finite (encC := encBool) (fun o : Option Bool => o == some true) hinp
  have hmk : ∀ (c1 c2 c3 c4 : _ → ℕ) (cf : _ → Bool) (cℓ ck cn cs ct cbi col : _ → ℕ)
      (ccw : _ → CRRWalkState),
      ComputableInSpace c1 encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace c2 encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace c3 encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace c4 encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace cf encIn encBool (fun p => (encIn p).length) →
      ComputableInSpace cℓ encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace ck encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace cn encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace cs encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace ct encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace cbi encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace col encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace ccw encIn encCRRWalkState (fun p => (encIn p).length) →
      ComputableInSpace
        (fun p => ((((c1 p, c2 p, c3 p, c4 p), cf p),
          ((cℓ p, ck p, cn p, cs p, ct p), (cbi p, col p))), ccw p))
        encIn encSTCONWalkState (fun p => (encIn p).length) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ i1 i2 i3 i4 if_ iℓ ik in_ is_ it_ ibi iol icw =>
      budget_prod
        (budget_prod
          (budget_prod (budget_prod i1 (budget_prod i2 (budget_prod i3 i4))) if_)
          (budget_prod (budget_prod iℓ (budget_prod ik (budget_prod in_ (budget_prod is_ it_))))
            (budget_prod ibi iol)))
        icw
  have hpos1 := budget_natSucc hpos
  have hval' := budget_ite heb (budget_natAdd hval hpow2) hval
  have hpow2' := budget_natMul (bNatConst 2) hpow2
  have hb_lt2 := budget_ite hflag
    (hmk _ _ _ _ _ _ _ _ _ _ _ _ _ hphase hpos1 hval' hpow2' (bBoolConst false)
      hℓ hk hn hs ht hbi hol hcw)
    (budget_ite hisT
      (hmk _ _ _ _ _ _ _ _ _ _ _ _ _ hphase hpos1 hval hpow2 (bBoolConst true)
        hℓ hk hn hs ht hbi hol hcw)
      (budget_ite (budget_natEq hphase (bNatConst 0))
        (hmk _ _ _ _ _ _ _ _ _ _ _ _ _ (bNatConst 1) hpos1 (bNatConst 0) (bNatConst 1)
          (bBoolConst false) hval hk hn hs ht (bNatConst 0) (bNatConst 0) hcw)
        (hmk _ _ _ _ _ _ _ _ _ _ _ _ _ (bNatConst 2) hpos1 (bNatConst 0) (bNatConst 1)
          (bBoolConst false) hℓ hval hn hs ht (bNatConst 0) (bNatConst 0) hcw)))
  have hb2 := budget_ite hisT
    (hmk _ _ _ _ _ _ _ _ _ _ _ _ _ (bNatConst 2) hpos1 (bNatConst 0) (bNatConst 1)
      (bBoolConst false) hℓ hk (budget_natSucc hn) hs ht (bNatConst 0) (bNatConst 0) hcw)
    (hmk _ _ _ _ _ _ _ _ _ _ _ _ _ (bNatConst 3) hpos1 (bNatConst 0) (bNatConst 1)
      (bBoolConst false) hℓ hk hn hs ht (bNatConst 0) (bNatConst 0) hcw)
  have hb3 := budget_ite hisT
    (hmk _ _ _ _ _ _ _ _ _ _ _ _ _ (bNatConst 3) hpos1 (bNatConst 0) (bNatConst 1)
      (bBoolConst false) hℓ hk hn (budget_natSucc hs) ht (bNatConst 0) (bNatConst 0) hcw)
    (hmk _ _ _ _ _ _ _ _ _ _ _ _ _ (bNatConst 4) hpos1 (bNatConst 0) (bNatConst 1)
      (bBoolConst false) hℓ hk hn hs ht (bNatConst 0) (bNatConst 0) hcw)
  have hr := budget_natClog2 hℓ
  have hblk := budget_natDiv (budget_natSub (budget_natAdd hn hk) (bNatConst 1)) hk
  have hN := budget_natAdd (budget_natMul hℓ
    (budget_natAdd (budget_comp_linear natLog2_inSpace hn) (bNatConst 1))) (bNatConst 1)
  have hcwInit := budget_crrWalkInit hn hs ht hℓ hk hr hblk hN
  have hb4 := budget_ite hisT
    (hmk _ _ _ _ _ _ _ _ _ _ _ _ _ (bNatConst 4) hpos1 (bNatConst 0) (bNatConst 1)
      (bBoolConst false) hℓ hk hn hs (budget_natSucc ht) (bNatConst 0) (bNatConst 0) hcw)
    (hmk _ _ _ _ _ _ _ _ _ _ _ _ _ (bNatConst 5) hpos1 (bNatConst 0) (bNatConst 1)
      (bBoolConst false) hℓ hk hn hs ht (bNatConst 0) (bNatConst 0) hcwInit)
  have hdone := snd' (snd' (snd' (fst' (snd' hcw))))
  have hsub := fst' (fst' (fst' (snd' hcw)))
  have hbv := fst' (snd' (fst' (snd' hcw)))
  have hisEmit := budget_natEq hsub (bNatConst 2)
  have hbi1 := budget_natSucc hbi
  have hbi' := budget_ite hisEmit hbi1 hbi
  have hol' := budget_ite
    (budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 && p.2) (budget_prod hisEmit hbv))
    hbi1 hol
  have hcwStep := budget_crrWalkStep hcw heb hcb
  have hb5 := budget_ite hdone
    (hmk _ _ _ _ _ _ _ _ _ _ _ _ _ (bNatConst 6) hpos (bNatConst 0) (bNatConst 1)
      (bBoolConst false) hℓ hk hn hs ht (bNatConst 0) hol hcwInit)
    (hmk _ _ _ _ _ _ _ _ _ _ _ _ _ (bNatConst 5) hpos (bNatConst 0) (bNatConst 1)
      (bBoolConst false) hℓ hk hn hs ht hbi' hol' hcwStep)
  have hb6 := budget_ite hdone hst
    (hmk _ _ _ _ _ _ _ _ _ _ _ _ _ (bNatConst 6) hpos (bNatConst 0) (bNatConst 1)
      (bBoolConst false) hℓ hk hn hs ht hbi' hol hcwStep)
  have hfull := budget_ite (budget_natLt hphase (bNatConst 2)) hb_lt2
    (budget_ite (budget_natEq hphase (bNatConst 2)) hb2
      (budget_ite (budget_natEq hphase (bNatConst 3)) hb3
        (budget_ite (budget_natEq hphase (bNatConst 4)) hb4
          (budget_ite (budget_natEq hphase (bNatConst 5)) hb5 hb6))))
  refine hfull.of_enc_eq fun p => ?_
  dsimp only [stconWalkRAM]
  rw [crrWalkDone_eq]
  simp only [decide_eq_true_eq]

/-! ### Part 3: Parsing Simulation Helpers -/

private theorem stconWalkRAM_readFramed (w : List Bool) (p₀ x phase ℓ k n s t : ℕ)
    (cw : CRRWalkState) (cat : ℤ → Bool) (hph : phase < 2)
    (hw : ∀ i < (frame (encNat x)).length, w[p₀ + i]? = (frame (encNat x))[i]?) :
    let st0 : STCONWalkState := ((((phase, p₀, 0, 1), false), ((ℓ, k, n, s, t), (0, 0))), cw)
    let d := (encNat x).length
    let out5 := if phase = 0 then (x, k, n, s, t) else (ℓ, x, n, s, t)
    (∀ i < 2 * d + 1,
      stconWalkRAM.halted (stconWalkRAM.runFrom w st0 cat i).1 = false ∧
      stconWalkRAM.catIdx (stconWalkRAM.runFrom w st0 cat i).1 = 0 ∧
      let st := (stconWalkRAM.runFrom w st0 cat i).1
      st.1.1.1.1 = phase ∧ st.1.1.1.2.1 ≤ p₀ + 2 * d ∧
      st.1.1.1.2.2.1 ≤ x ∧ st.1.1.1.2.2.2 ≤ 2 ^ d ∧
      st.1.2 = ((ℓ, k, n, s, t), (0, 0)) ∧ st.2 = cw) ∧
    stconWalkRAM.runFrom w st0 cat (2 * d + 1) =
      (((((phase + 1, p₀ + (frame (encNat x)).length, 0, 1), false),
        (out5, (0, 0))), cw), cat) := by
  dsimp only
  set d := (encNat x).length
  set st0 : STCONWalkState := ((((phase, p₀, 0, 1), false), ((ℓ, k, n, s, t), (0, 0))), cw)
  have hbits : ∀ j ≤ d,
      stconWalkRAM.runFrom w st0 cat (2 * j) =
        (((((phase, p₀ + 2 * j, x % 2 ^ j, 2 ^ j), false),
          ((ℓ, k, n, s, t), (0, 0))), cw), cat) := by
    intro j hj
    induction j with
    | zero => simp [st0, Nat.mod_one]
    | succ j ih =>
      have hjlt : j < d := by omega
      have hlenf : (frame (encNat x)).length = 2 * d + 1 := length_frame _
      have heven : w[p₀ + 2 * j]? = some true := by
        rw [hw (2 * j) (by omega), frame_getElem?_even (encNat x) j hjlt]
      have hodd : w[p₀ + (2 * j + 1)]? = some (encNat x)[j] := by
        rw [hw (2 * j + 1) (by omega), frame_getElem?_odd (encNat x) j hjlt]
      have hstep1 : stconWalkRAM.runFrom w st0 cat (2 * j + 1) =
          (((((phase, p₀ + 2 * j + 1, x % 2 ^ j, 2 ^ j), true),
            ((ℓ, k, n, s, t), (0, 0))), cw), cat) := by
        rw [CatalyticRAM.runFrom_succ, ih (by omega),
          CatalyticRAM.step_of_not_halted _ _ (by simp [stconWalkRAM, show phase ≠ 6 by omega])]
        simp only [stconWalkRAM, show phase ≠ 6 by omega, show phase ≠ 5 by omega, or_self,
          false_and, Bool.false_eq_true, ↓reduceIte, hph, heven, beq_self_eq_true,
          Function.update_eq_self]
      have hval_next : (if (encNat x)[j] = true then x % 2 ^ j + 2 ^ j else x % 2 ^ j) =
          x % 2 ^ (j + 1) := by
        have hp1 := prefixVal_encNat x j (by omega)
        have hp2 := prefixVal_encNat x (j + 1) hj
        rw [Finset.sum_range_succ, hp1, List.getElem?_eq_getElem hjlt, Option.getD_some] at hp2
        cases hbj : (encNat x)[j]
        · simp only [hbj, Bool.false_eq_true, ↓reduceIte, add_zero] at hp2 ⊢; exact hp2
        · simp only [hbj, ↓reduceIte] at hp2 ⊢; exact hp2
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, CatalyticRAM.runFrom_succ, hstep1,
        CatalyticRAM.step_of_not_halted _ _ (by simp [stconWalkRAM, show phase ≠ 6 by omega])]
      simp only [stconWalkRAM, show phase ≠ 6 by omega, show phase ≠ 5 by omega, or_self,
        false_and, ↓reduceIte, hph, show p₀ + 2 * j + 1 = p₀ + (2 * j + 1) by omega, hodd,
        Option.getD_some, hval_next, Function.update_eq_self]
      refine Prod.ext (Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext (by dsimp only; omega)
        (Prod.ext rfl (pow_succ' 2 j).symm))) rfl) rfl) rfl) rfl
  refine ⟨fun i hi => ?_, ?_⟩
  · rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
    · have hj : j ≤ d := by omega
      rw [hbits j hj]
      exact ⟨by simp [stconWalkRAM, show phase ≠ 6 by omega],
        by simp [stconWalkRAM, show phase ≠ 5 by omega, show phase ≠ 6 by omega],
        rfl, by dsimp only; omega, Nat.mod_le _ _, Nat.pow_le_pow_right (by decide) hj, rfl, rfl⟩
    · have hjlt : j < d := by omega
      have hlenf : (frame (encNat x)).length = 2 * d + 1 := length_frame _
      have heven : w[p₀ + 2 * j]? = some true := by
        rw [hw (2 * j) (by omega), frame_getElem?_even (encNat x) j hjlt]
      have hstep1 : stconWalkRAM.runFrom w st0 cat (2 * j + 1) =
          (((((phase, p₀ + 2 * j + 1, x % 2 ^ j, 2 ^ j), true),
            ((ℓ, k, n, s, t), (0, 0))), cw), cat) := by
        rw [CatalyticRAM.runFrom_succ, hbits j (by omega),
          CatalyticRAM.step_of_not_halted _ _ (by simp [stconWalkRAM, show phase ≠ 6 by omega])]
        simp only [stconWalkRAM, show phase ≠ 6 by omega, show phase ≠ 5 by omega, or_self,
          false_and, Bool.false_eq_true, ↓reduceIte, hph, heven, beq_self_eq_true,
          Function.update_eq_self]
      rw [hstep1]
      exact ⟨by simp [stconWalkRAM, show phase ≠ 6 by omega],
        by simp [stconWalkRAM, show phase ≠ 5 by omega, show phase ≠ 6 by omega],
        rfl, by dsimp only; omega, Nat.mod_le _ _, Nat.pow_le_pow_right (by decide) (by omega),
        rfl, rfl⟩
  · have hlenf : (frame (encNat x)).length = 2 * d + 1 := length_frame _
    have hend : w[p₀ + 2 * d]? = some false := by
      rw [hw (2 * d) (by omega), frame_getElem?_end (encNat x)]
    have hmodx : x % 2 ^ d = x := by
      apply Nat.mod_eq_of_lt
      have hsz : d = Nat.size x := by dsimp only [d]; rw [encNat_apply, Nat.size_eq_bits_len]
      rw [hsz]; exact Nat.lt_size_self x
    rw [CatalyticRAM.runFrom_succ, hbits d le_rfl,
      CatalyticRAM.step_of_not_halted _ _ (by simp [stconWalkRAM, show phase ≠ 6 by omega])]
    simp only [stconWalkRAM, show phase ≠ 6 by omega, show phase ≠ 5 by omega, or_self,
      false_and, Bool.false_eq_true, ↓reduceIte, hph, hend, hmodx, Function.update_eq_self, hlenf]
    rcases (by omega : phase = 0 ∨ phase = 1) with rfl | rfl <;> simp [Nat.add_assoc]

private theorem stconWalkRAM_readUnary (w : List Bool) (p₀ u phase ℓ k n s t : ℕ)
    (cw : CRRWalkState) (cat : ℤ → Bool) (hph : phase = 2 ∨ phase = 3 ∨ phase = 4)
    (h0 : (phase = 2 → n = 0) ∧ (phase = 3 → s = 0) ∧ (phase = 4 → t = 0))
    (hw : ∀ i ≤ u, w[p₀ + i]? = some (decide (i < u))) :
    let st0 : STCONWalkState := ((((phase, p₀, 0, 1), false), ((ℓ, k, n, s, t), (0, 0))), cw)
    ∀ i ≤ u,
      let cfg := stconWalkRAM.runFrom w st0 cat i
      stconWalkRAM.halted cfg.1 = false ∧ stconWalkRAM.catIdx cfg.1 = 0 ∧
      cfg.1 = ((((phase, p₀ + i, 0, 1), false),
        ((if phase = 2 then (ℓ, k, i, s, t)
          else if phase = 3 then (ℓ, k, n, i, t) else (ℓ, k, n, s, i)), (0, 0))), cw) ∧
      cfg.2 = cat := by
  dsimp only
  set st0 : STCONWalkState := ((((phase, p₀, 0, 1), false), ((ℓ, k, n, s, t), (0, 0))), cw)
  intro i hi
  induction i with
  | zero =>
    rcases hph with rfl | rfl | rfl <;> simp [st0, stconWalkRAM, h0]
  | succ i ih =>
    obtain ⟨_, _, hst, hcat⟩ := ih (by omega)
    have hbit : w[p₀ + i]? = some true := by simpa [show i < u by omega] using hw i (by omega)
    have hcfg : stconWalkRAM.runFrom w st0 cat i =
        (((((phase, p₀ + i, 0, 1), false),
          ((if phase = 2 then (ℓ, k, i, s, t)
            else if phase = 3 then (ℓ, k, n, i, t) else (ℓ, k, n, s, i)), (0, 0))), cw), cat) :=
      Prod.ext hst hcat
    rw [CatalyticRAM.runFrom_succ, hcfg]
    rcases hph with rfl | rfl | rfl <;>
      (rw [CatalyticRAM.step_of_not_halted _ _ (by simp [stconWalkRAM])];
       simp [stconWalkRAM, hbit, Nat.add_assoc])

/-! ### Part 4: Theorems 1.1 and 2.5 (Exact Binary Walk Counting) -/

/-- **Theorem 1.1 (Exact Walk Counting Trade-off)**: Given a directed graph `G` of size `n`,
vertices `s, t`, walk length `ℓ ∈ [n]`, and parameter `k ∈ [n]`, outputs the exact binary
representation (`encNat`) of `N_ℓ(s, t)` in regular space
`O(Nat.clog 2 ℓ · (Nat.log2 k + 1) + Nat.log2 n + 1)` and catalytic space
`O(((n / k) + 1) · (Nat.clog 2 ℓ + 2) · (Nat.log2 n + 1))` (hence `O((n / k) · log² n)`). -/
theorem theorem_1_1_walkCount_tradeoff :
    ∃ t c₁ c₂, ComputableInCatalyticTimeAndSpace
      (fun Q : STCONWalkQuery => walkCount Q.graph.adj Q.len Q.graph.s Q.graph.t)
      encSTCONWalkQuery encNat t
      (fun Q => c₁ * (Nat.clog 2 Q.len * (Nat.log2 Q.param + 1) + Nat.log2 Q.graph.n + 1))
      (fun Q => c₂ * (((Q.graph.n / Q.param) + 1) * (Nat.clog 2 Q.len + 2) *
        (Nat.log2 Q.graph.n + 1))) := by
  let S (Q : STCONWalkQuery) : ℕ :=
    64 * (Nat.clog 2 Q.len * (Nat.log2 Q.param + 1) + Nat.log2 Q.graph.n + 1)
  let cap (Q : STCONWalkQuery) : ℕ :=
    let r := Nat.clog 2 Q.len
    let blk := blockLen Q.graph.n Q.param
    let N := Q.len * (Nat.log2 Q.graph.n + 1) + 1
    baseQBits (oddPrimeBound ((N + 4) * (N + 1))) ((r + 2) * blk)
  have hinit : ComputableInSpace (fun _ : STCONWalkQuery => stconWalkInit)
      encSTCONWalkQuery encSTCONWalkState S := budget_const stconWalkInit
  have hlog : ∀ Q : STCONWalkQuery, Nat.log2 (encSTCONWalkQuery Q).length + 1 ≤ S Q := by
    intro Q
    have hlen : (encSTCONWalkQuery Q).length ≤ 16 * (Q.graph.n + 1) ^ 2 := by
      have h1 := length_encNat_le_log2 (le_refl Q.len)
      have h2 := length_encNat_le_log2 (le_refl Q.param)
      have h3 : (encSTCON Q.graph).length =
          Q.graph.n + Q.graph.s + Q.graph.t + 3 + Q.graph.n * Q.graph.n := Q.graph.length_encode
      have hs := Q.graph.s.isLt; have ht := Q.graph.t.isLt
      have hl1 : Nat.log2 Q.len ≤ Q.graph.n := (Nat.log2_le_self _).trans Q.hlen_le
      have hl2 : Nat.log2 Q.param ≤ Q.graph.n := (Nat.log2_le_self _).trans Q.hparam_le
      change (encPair encNat (encPair encNat encSTCON) (Q.len, Q.param, Q.graph)).length ≤ _
      simp only [length_encPair]
      nlinarith
    have h1 : Nat.log2 (encSTCONWalkQuery Q).length ≤ Nat.log2 (16 * (Q.graph.n + 1) ^ 2) :=
      log2_mono hlen
    have h2 := log2_mul_le 16 ((Q.graph.n + 1) ^ 2)
    have h3 := log2_pow_le (Q.graph.n + 1) 2
    have h4 := log2_add_le_max Q.graph.n 1
    have h16 : Nat.log2 16 = 4 := by decide
    have h01 : Nat.log2 1 = 0 := by decide
    dsimp only [S]; omega
  have hlogCap : ∀ Q : STCONWalkQuery, Nat.log2 (cap Q) + 1 ≤ S Q := by
    intro Q
    obtain ⟨hW, _, _⟩ := crrWalk_bounds Q.hlen_le Q.hparam_pos Q.hparam_le
    have hcapW : cap Q ≤ max (max Q.graph.n Q.len)
        (max Q.param (max (Nat.clog 2 Q.len + 2)
          (max (oddPrimeBound ((Q.len * (Nat.log2 Q.graph.n + 1) + 1 + 4) *
              (Q.len * (Nat.log2 Q.graph.n + 1) + 1 + 1)))
            (max (cap Q) (128 * (2 * (Q.len * (Nat.log2 Q.graph.n + 1) + 1) + 4) ^ 3))))) :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_left _ _))))
    have hle := log2_mono hcapW
    dsimp only [S, cap] at hle ⊢; omega
  have hexec : ∀ (Q : STCONWalkQuery) (cat : ℤ → Bool), ∃ T,
      stconWalkRAM.halted (stconWalkRAM.runFrom (encSTCONWalkQuery Q) stconWalkInit cat T).1 =
        true ∧
      (∀ i < T, stconWalkRAM.halted
          (stconWalkRAM.runFrom (encSTCONWalkQuery Q) stconWalkInit cat i).1 = false ∧
        stconWalkRAM.catIdx
          (stconWalkRAM.runFrom (encSTCONWalkQuery Q) stconWalkInit cat i).1 < cap Q) ∧
      (∀ i ≤ T, (encSTCONWalkState
          (stconWalkRAM.runFrom (encSTCONWalkQuery Q) stconWalkInit cat i).1).length ≤
          500000000 * S Q) ∧
      (stconWalkRAM.runFrom (encSTCONWalkQuery Q) stconWalkInit cat T).2 = cat ∧
      stconWalkRAM.outputFrom (encSTCONWalkQuery Q) stconWalkInit cat T =
        encNat (walkCount Q.graph.adj Q.len Q.graph.s Q.graph.t) := by
    intro Q cat
    set I := Q.graph
    set n := I.n; set s := I.s.val; set t := I.t.val
    set ℓ := Q.len; set k := Q.param
    set r := Nat.clog 2 ℓ; set blk := blockLen n k; set m := (r + 2) * blk
    set N := ℓ * (Nat.log2 n + 1) + 1
    set pMax := oddPrimeBound ((N + 4) * (N + 1))
    set Bmax := baseQBits pMax m
    set precMax := 128 * (2 * N + 4) ^ 3
    set Wmax := max (max n ℓ) (max k (max (r + 2) (max pMax (max Bmax precMax))))
    set capMax := baseQFieldCap pMax m
    set w := encSTCONWalkQuery Q
    set fℓ := frame (encNat ℓ); set fk := frame (encNat k)
    have hw_eq : w = fℓ ++ (fk ++ I.encode) := rfl
    have hBpos : 0 < Bmax := by
      have hp3 : 3 ≤ pMax := by
        have h0 : 3 ≤ oddPrime 0 := by have := oddPrime_ge 0; omega
        exact (h0.trans (oddPrime_le_bound 0)).trans (oddPrimeBound_mono (Nat.zero_le _))
      have hm1 : 1 ≤ m := by have := blockLen_pos I.n_pos Q.hparam_pos; dsimp only [m]; nlinarith
      exact baseQBits_pos (by omega) hm1
    -- Parse phases 0..4.
    have hph0 := stconWalkRAM_readFramed w 0 ℓ 0 0 0 0 0 0
      (crrWalkInit 0 0 0 0 0 0 0 0) cat (by omega) (fun i hi => by
        rw [hw_eq, Nat.zero_add, List.getElem?_append_left hi])
    set T0 := 2 * (encNat ℓ).length + 1
    have hph1 := stconWalkRAM_readFramed w fℓ.length k 1 ℓ 0 0 0 0
      (crrWalkInit 0 0 0 0 0 0 0 0) cat (by omega) (fun i hi => by
        rw [hw_eq, List.getElem?_append_right (by omega : fℓ.length ≤ fℓ.length + i),
          Nat.add_sub_cancel_left, List.getElem?_append_left hi])
    set T1 := 2 * (encNat k).length + 1
    set off := fℓ.length + fk.length
    have hw_off : ∀ j, w[off + j]? = I.encode[j]? := by
      intro j
      rw [hw_eq, List.getElem?_append_right (by omega),
        show off + j - fℓ.length = fk.length + j by omega,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    have hph2 := stconWalkRAM_readUnary w off n 2 ℓ k 0 0 0
      (crrWalkInit 0 0 0 0 0 0 0 0) cat (Or.inl rfl) ⟨fun _ => rfl, by omega, by omega⟩
      (fun i hi => by rw [hw_off]; exact I.getElem?_encode_n hi)
    have hph3 := stconWalkRAM_readUnary w (off + n + 1) s 3 ℓ k n 0 0
      (crrWalkInit 0 0 0 0 0 0 0 0) cat (Or.inr (Or.inl rfl)) ⟨by omega, fun _ => rfl, by omega⟩
      (fun i hi => by
        rw [show off + n + 1 + i = off + (n + 1 + i) by omega, hw_off]
        exact I.getElem?_encode_s hi)
    have hph4 := stconWalkRAM_readUnary w (off + n + 1 + s + 1) t 4 ℓ k n s 0
      (crrWalkInit 0 0 0 0 0 0 0 0) cat (Or.inr (Or.inr rfl)) ⟨by omega, by omega, fun _ => rfl⟩
      (fun i hi => by
        rw [show off + n + 1 + s + 1 + i = off + (n + 1 + s + 1 + i) by omega, hw_off]
        exact I.getElem?_encode_t hi)
    have hrun0 : stconWalkRAM.runFrom w stconWalkInit cat T0 =
        (((((1, fℓ.length, 0, 1), false), ((ℓ, 0, 0, 0, 0), (0, 0))),
          crrWalkInit 0 0 0 0 0 0 0 0), cat) := by
      have h := hph0.2
      simp only [Nat.zero_add, ↓reduceIte] at h
      exact h
    have hrun01 : stconWalkRAM.runFrom w stconWalkInit cat (T0 + T1) =
        (((((2, off, 0, 1), false), ((ℓ, k, 0, 0, 0), (0, 0))),
          crrWalkInit 0 0 0 0 0 0 0 0), cat) := by
      rw [stconWalkRAM.runFrom_add, hrun0]
      have h := hph1.2
      simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at h
      exact h
    have hstep2end : stconWalkRAM.runFrom w
        ((((2, off, 0, 1), false), ((ℓ, k, 0, 0, 0), (0, 0))),
          crrWalkInit 0 0 0 0 0 0 0 0) cat (n + 1) =
        (((((3, off + n + 1, 0, 1), false), ((ℓ, k, n, 0, 0), (0, 0))),
          crrWalkInit 0 0 0 0 0 0 0 0), cat) := by
      obtain ⟨_, _, hst, hcat⟩ := hph2 n le_rfl
      simp only [↓reduceIte] at hst
      have hcfg : stconWalkRAM.runFrom w
          ((((2, off, 0, 1), false), ((ℓ, k, 0, 0, 0), (0, 0))),
            crrWalkInit 0 0 0 0 0 0 0 0) cat n =
          (((((2, off + n, 0, 1), false), ((ℓ, k, n, 0, 0), (0, 0))),
            crrWalkInit 0 0 0 0 0 0 0 0), cat) := Prod.ext hst hcat
      have hf : w[off + n]? = some false := by
        rw [hw_off]; simpa [n] using I.getElem?_encode_n (le_refl I.n)
      rw [CatalyticRAM.runFrom_succ, hcfg,
        CatalyticRAM.step_of_not_halted _ _ (by simp [stconWalkRAM])]
      simp [stconWalkRAM, hf]
    have hstep3end : stconWalkRAM.runFrom w
        ((((3, off + n + 1, 0, 1), false), ((ℓ, k, n, 0, 0), (0, 0))),
          crrWalkInit 0 0 0 0 0 0 0 0) cat (s + 1) =
        (((((4, off + n + 1 + s + 1, 0, 1), false), ((ℓ, k, n, s, 0), (0, 0))),
          crrWalkInit 0 0 0 0 0 0 0 0), cat) := by
      obtain ⟨_, _, hst, hcat⟩ := hph3 s le_rfl
      simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at hst
      have hcfg : stconWalkRAM.runFrom w
          ((((3, off + n + 1, 0, 1), false), ((ℓ, k, n, 0, 0), (0, 0))),
            crrWalkInit 0 0 0 0 0 0 0 0) cat s =
          (((((3, off + n + 1 + s, 0, 1), false), ((ℓ, k, n, s, 0), (0, 0))),
            crrWalkInit 0 0 0 0 0 0 0 0), cat) := Prod.ext hst hcat
      have hf : w[off + n + 1 + s]? = some false := by
        rw [show off + n + 1 + s = off + (n + 1 + s) by omega, hw_off]
        simpa [n, s] using I.getElem?_encode_s (le_refl I.s.val)
      rw [CatalyticRAM.runFrom_succ, hcfg,
        CatalyticRAM.step_of_not_halted _ _ (by simp [stconWalkRAM])]
      simp [stconWalkRAM, hf]
    set matStart := off + n + s + t + 3
    set cw0 := crrWalkInit n s t ℓ k r blk N
    have hstep4end : stconWalkRAM.runFrom w
        ((((4, off + n + 1 + s + 1, 0, 1), false), ((ℓ, k, n, s, 0), (0, 0))),
          crrWalkInit 0 0 0 0 0 0 0 0) cat (t + 1) =
        (((((5, matStart, 0, 1), false), ((ℓ, k, n, s, t), (0, 0))), cw0), cat) := by
      obtain ⟨_, _, hst, hcat⟩ := hph4 t le_rfl
      simp only [show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte] at hst
      have hcfg : stconWalkRAM.runFrom w
          ((((4, off + n + 1 + s + 1, 0, 1), false), ((ℓ, k, n, s, 0), (0, 0))),
            crrWalkInit 0 0 0 0 0 0 0 0) cat t =
          (((((4, off + n + 1 + s + 1 + t, 0, 1), false), ((ℓ, k, n, s, t), (0, 0))),
            crrWalkInit 0 0 0 0 0 0 0 0), cat) := Prod.ext hst hcat
      have hf : w[off + n + 1 + s + 1 + t]? = some false := by
        rw [show off + n + 1 + s + 1 + t = off + (n + 1 + s + 1 + t) by omega, hw_off]
        simpa [n, s, t] using I.getElem?_encode_t (le_refl I.t.val)
      have hr_eq : natClog2 ℓ = r := natClog2_eq ℓ
      rw [CatalyticRAM.runFrom_succ, hcfg,
        CatalyticRAM.step_of_not_halted _ _ (by simp [stconWalkRAM])]
      simp only [stconWalkRAM, show (4 : ℕ) ≠ 6 by decide, show (4 : ℕ) ≠ 5 by decide, or_self,
        false_and, Bool.false_eq_true, ↓reduceIte, show ¬ (4 : ℕ) < 2 by decide,
        show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, hf,
        show (some false == some true) = false by decide, hr_eq,
        show (n + k - 1) / k = blk from rfl, Function.update_eq_self]
      refine Prod.ext (Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext
        (by dsimp only [matStart]; omega) rfl)) rfl) rfl) rfl) rfl
    set Tparse := T0 + T1 + (n + 1) + (s + 1) + (t + 1)
    have hrunParse : stconWalkRAM.runFrom w stconWalkInit cat Tparse =
        (((((5, matStart, 0, 1), false), ((ℓ, k, n, s, t), (0, 0))), cw0), cat) := by
      rw [show Tparse = (T0 + T1 + (n + 1) + (s + 1)) + (t + 1) from rfl,
        stconWalkRAM.runFrom_add, stconWalkRAM.runFrom_add _ _ _ _ (s + 1),
        stconWalkRAM.runFrom_add _ _ _ _ (n + 1), hrun01, hstep2end, hstep3end, hstep4end]
    -- Call `crrWalk_correct`.
    let edge : ℕ → ℕ → Bool := fun u v => (w[matStart + u * n + v]?).getD false
    have hedge : ∀ (u v : ℕ) (hu : u < n) (hv : v < n), edge u v = I.adj ⟨u, hu⟩ ⟨v, hv⟩ := by
      intro u v hu hv
      dsimp only [edge]
      rw [show matStart + u * n + v = off + (n + s + t + 3 + (u * n + v)) by
        dsimp only [matStart]; omega, hw_off, I.getElem?_encode_matrix hu hv, Option.getD_some]
    set x := walkCount I.adj ℓ I.s I.t
    have hx : x < 2 ^ N := walkCount_lt_two_pow_bits I.adj ℓ I.s I.t
    obtain ⟨Tcw, hcwD0, hcwPre0, hcwBnd0, hcwCat0, hcwStr0, _⟩ :=
      crrWalk_correct I.adj edge hedge I.n_pos I.s.isLt I.t.isLt Q.hlen_pos Q.hparam_pos
        le_rfl (by dsimp only [N]; omega) hx cat
    have hcwD : crrWalkDone (crrWalkRun edge cw0 cat Tcw).1 = true := hcwD0
    have hcwPre : ∀ i < Tcw, crrWalkDone (crrWalkRun edge cw0 cat i).1 = false ∧
        crrWalkCatIdx (crrWalkRun edge cw0 cat i).1 < Bmax := hcwPre0
    have hcwBnd : ∀ i ≤ Tcw, CRRWalkBounded Wmax capMax r k (crrWalkRun edge cw0 cat i).1 := hcwBnd0
    have hcwCat : (crrWalkRun edge cw0 cat Tcw).2 = cat := hcwCat0
    have hcwStr : crrWalkStream edge cw0 cat Tcw = (List.range N).map x.testBit := hcwStr0
    -- Pass 0 (`phase = 5`): compute `outLen = lastTruePos (crrWalkStream ...)`.
    have hsim5 : ∀ i ≤ Tcw,
        stconWalkRAM.runFrom w
          ((((5, matStart, 0, 1), false), ((ℓ, k, n, s, t), (0, 0))), cw0) cat i =
        (((((5, matStart, 0, 1), false), ((ℓ, k, n, s, t),
          ((crrWalkStream edge cw0 cat i).length, lastTruePos (crrWalkStream edge cw0 cat i)))),
          (crrWalkRun edge cw0 cat i).1), (crrWalkRun edge cw0 cat i).2) := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [CatalyticRAM.runFrom_succ, ih (by omega)]
        have hnh := (hcwPre i (by omega)).1
        have hnh' : (crrWalkRun edge cw0 cat i).1.2.1.2.2.2 = false := hnh
        rw [crrWalkRun_succ, crrWalkStream_succ,
          CatalyticRAM.step_of_not_halted _ _ (by simp [stconWalkRAM]),
          crrWalkStepCfg_of_not_done edge hnh, crrWalkEmit_eq]
        simp only [stconWalkRAM, hnh, hnh', Bool.false_eq_true, ↓reduceIte, true_or,
          Bool.not_false, and_self, show ¬ (5 : ℕ) < 2 by decide, show (5 : ℕ) ≠ 2 by decide,
          show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide, Bool.true_and]
        by_cases hsub : (crrWalkRun edge cw0 cat i).1.2.1.1.1 = 2
        · simp only [hsub, decide_true, ↓reduceIte, List.length_append,
            List.length_singleton, lastTruePos_append_singleton]; rfl
        · simp only [hsub, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.append_nil]; rfl
    set outLen := Nat.size x
    have houtLen_eq : lastTruePos (crrWalkStream edge cw0 cat Tcw) = outLen := by
      rw [hcwStr]; exact lastTruePos_range_testBit hx
    have hstep5to6 : stconWalkRAM.runFrom w
        ((((5, matStart, 0, 1), false), ((ℓ, k, n, s, t), (0, 0))), cw0) cat (Tcw + 1) =
        (((((6, matStart, 0, 1), false), ((ℓ, k, n, s, t), (0, outLen))), cw0), cat) := by
      rw [CatalyticRAM.runFrom_succ, hsim5 Tcw le_rfl, houtLen_eq, hcwCat,
        CatalyticRAM.step_of_not_halted _ _ (by simp [stconWalkRAM])]
      have hr_eq : natClog2 ℓ = r := natClog2_eq ℓ
      simp only [stconWalkRAM, true_or, hcwD, Bool.not_true, Bool.false_eq_true, and_false,
        ↓reduceIte, show ¬ (5 : ℕ) < 2 by decide, show (5 : ℕ) ≠ 2 by decide,
        show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide, hr_eq,
        show (n + k - 1) / k = blk from rfl, Function.update_eq_self]
      rfl
    -- Pass 1 (`phase = 6`): emit `(crrWalkStream ...).take outLen`.
    have hsim6 : ∀ i ≤ Tcw,
        stconWalkRAM.runFrom w
          ((((6, matStart, 0, 1), false), ((ℓ, k, n, s, t), (0, outLen))), cw0) cat i =
        (((((6, matStart, 0, 1), false), ((ℓ, k, n, s, t),
          ((crrWalkStream edge cw0 cat i).length, outLen))),
          (crrWalkRun edge cw0 cat i).1), (crrWalkRun edge cw0 cat i).2) := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [CatalyticRAM.runFrom_succ, ih (by omega)]
        have hnh := (hcwPre i (by omega)).1
        have hnh' : (crrWalkRun edge cw0 cat i).1.2.1.2.2.2 = false := hnh
        rw [crrWalkRun_succ, crrWalkStream_succ,
          CatalyticRAM.step_of_not_halted _ _ (by simp [stconWalkRAM, hnh]),
          crrWalkStepCfg_of_not_done edge hnh, crrWalkEmit_eq]
        simp only [stconWalkRAM, hnh, hnh', Bool.false_eq_true, ↓reduceIte, or_true,
          Bool.not_false, and_self, show ¬ (6 : ℕ) < 2 by decide, show (6 : ℕ) ≠ 2 by decide,
          show (6 : ℕ) ≠ 3 by decide, show (6 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 5 by decide,
          Bool.true_and]
        by_cases hsub : (crrWalkRun edge cw0 cat i).1.2.1.1.1 = 2
        · simp only [hsub, decide_true, ↓reduceIte, List.length_append, List.length_singleton]; rfl
        · simp only [hsub, decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]; rfl
    have hemit6 : ∀ i ≤ Tcw,
        ((List.range i).map fun j =>
          let cfg := stconWalkRAM.runFrom w
            ((((6, matStart, 0, 1), false), ((ℓ, k, n, s, t), (0, outLen))), cw0) cat j
          if stconWalkRAM.halted cfg.1 then []
          else stconWalkRAM.emit (cfg.1, w[stconWalkRAM.query cfg.1]?,
            cfg.2 (stconWalkRAM.catIdx cfg.1 : ℤ))).flatten =
        (crrWalkStream edge cw0 cat i).take outLen := by
      intro i hi
      induction i with
      | zero => rw [crrWalkStream_zero]; simp
      | succ i ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
          List.flatten_singleton, ih (by omega), hsim6 i (by omega), crrWalkStream_succ,
          crrWalkEmit_eq]
        have hnh := (hcwPre i (by omega)).1
        have hnh' : (crrWalkRun edge cw0 cat i).1.2.1.2.2.2 = false := hnh
        simp only [stconWalkRAM, hnh, hnh', decide_true, Bool.true_and,
          Bool.false_eq_true, ↓reduceIte, Bool.not_false, true_and]
        by_cases hsub : (crrWalkRun edge cw0 cat i).1.2.1.1.1 = 2
        · simp only [hsub, decide_true, true_and, ↓reduceIte]
          by_cases hlt : (crrWalkStream edge cw0 cat i).length < outLen
          · simp only [hlt, ↓reduceIte]
            rw [List.take_append, List.take_of_length_le (by omega :
              (crrWalkStream edge cw0 cat i).length ≤ outLen)]
            rw [show outLen - (crrWalkStream edge cw0 cat i).length =
              (outLen - (crrWalkStream edge cw0 cat i).length - 1) + 1 by omega]
            simp
          · simp only [hlt, ↓reduceIte, List.append_nil]
            rw [List.take_append_of_le_length (by omega)]
        · simp only [hsub, decide_false, Bool.false_eq_true, false_and, ↓reduceIte,
            List.append_nil]
    -- State size bounds.
    obtain ⟨hWlog, hcaplog, _⟩ := crrWalk_bounds Q.hlen_le Q.hparam_pos Q.hparam_le
    have hWlog' : Nat.log2 Wmax + 1 ≤ 45 * (Nat.log2 Q.graph.n + 1) := hWlog
    have hcaplog' : Nat.log2 capMax + 1 ≤ 1200 * (Nat.log2 Q.graph.n + 1) := hcaplog
    have hnW : n ≤ Wmax := le_max_of_le_left (le_max_left _ _)
    have hℓW : ℓ ≤ Wmax := le_max_of_le_left (le_max_right _ _)
    have hkW : k ≤ Wmax := le_max_of_le_right (le_max_left _ _)
    have hsW : s ≤ Wmax := I.s.isLt.le.trans hnW
    have htW : t ≤ Wmax := I.t.isLt.le.trans hnW
    have hprecW : precMax ≤ Wmax :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_right _ _))))
    have hpos_len : (encNat matStart).length ≤ S Q := by
      have hle : matStart ≤ w.length := by
        have h1 := I.length_encode
        have h2 : w.length = off + I.encode.length := by
          rw [hw_eq]; simp [off, List.length_append, Nat.add_assoc]
        dsimp only [matStart]; omega
      exact (length_encNat_le_log2 hle).trans (hlog Q)
    have hW_S : (encNat Wmax).length ≤ S Q :=
      (length_encNat_le_log2 le_rfl).trans (by dsimp only [S]; omega)
    have hcap_S : (encNat capMax).length ≤ 20 * S Q :=
      (length_encNat_le_log2 le_rfl).trans (by dsimp only [S]; omega)
    have hS1 : 1 ≤ S Q := by dsimp only [S]; omega
    have hN_W : N ≤ Wmax := by
      have h1 : N ≤ 2 * N + 4 := by omega
      have h2 : 2 * N + 4 ≤ (2 * N + 4) ^ 3 := Nat.le_self_pow (by decide) _
      have h3 : (2 * N + 4) ^ 3 ≤ 128 * (2 * N + 4) ^ 3 := Nat.le_mul_of_pos_left _ (by decide)
      exact (h1.trans (h2.trans h3)).trans hprecW
    have hsz_parse : ∀ (ph pos v p2 : ℕ) (fl : Bool) (a1 a2 a3 a4 a5 : ℕ),
        ph ≤ 5 → pos ≤ matStart → v ≤ max ℓ k →
        p2 ≤ max (2 ^ (encNat ℓ).length) (2 ^ (encNat k).length) →
        a1 ≤ ℓ → a2 ≤ k → a3 ≤ n → a4 ≤ s → a5 ≤ t →
        (encSTCONWalkState ((((ph, pos, v, p2), fl), ((a1, a2, a3, a4, a5), (0, 0))),
          crrWalkInit 0 0 0 0 0 0 0 0)).length ≤ 500000000 * S Q := by
      intro ph pos v p2 fl a1 a2 a3 a4 a5 hph hpos hv hp2 ha1 ha2 ha3 ha4 ha5
      have h0 := length_encSTCONWalkState_le ph pos v p2 fl a1 a2 a3 a4 a5 0 0
        (crrWalkInit 0 0 0 0 0 0 0 0)
      have h1 : (encNat ph).length ≤ 3 := (length_encNat_mono hph).trans (by decide)
      have h2 : (encNat pos).length ≤ S Q := (length_encNat_mono hpos).trans hpos_len
      have h3 : (encNat v).length ≤ S Q :=
        (length_encNat_mono (hv.trans (max_le hℓW hkW))).trans hW_S
      have h4 : (encNat p2).length ≤ S Q := by
        have hp2' : p2 ≤ 2 * Wmax + 1 := by
          have hl1 := two_pow_length_encNat_le ℓ
          have hl2 := two_pow_length_encNat_le k
          exact hp2.trans (max_le (by omega) (by omega))
        have hlp : Nat.log2 p2 ≤ Nat.log2 Wmax + 2 := by
          calc Nat.log2 p2 ≤ Nat.log2 (2 * Wmax + 1) := log2_mono hp2'
            _ ≤ max (Nat.log2 (2 * Wmax)) (Nat.log2 1) + 1 := log2_add_le_max _ 1
            _ ≤ Nat.log2 Wmax + 2 := by
              have h1' : Nat.log2 1 = 0 := by decide
              rcases Nat.eq_zero_or_pos Wmax with h0' | hpos'
              · rw [h0']; decide
              · have hlt : 2 * Wmax < 2 ^ (Nat.log2 Wmax + 2) := by
                  calc 2 * Wmax < 2 * 2 ^ (Nat.log2 Wmax + 1) :=
                        Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by decide)
                    _ = 2 ^ (Nat.log2 Wmax + 2) := (pow_succ' 2 _).symm
                have := (Nat.log2_lt (by omega)).mpr hlt; omega
        have hlenp := length_encNat_le_log2 (le_refl p2)
        dsimp only [S]; omega
      have ha1' := (length_encNat_mono (ha1.trans hℓW)).trans hW_S
      have ha2' := (length_encNat_mono (ha2.trans hkW)).trans hW_S
      have ha3' := (length_encNat_mono (ha3.trans hnW)).trans hW_S
      have ha4' := (length_encNat_mono (ha4.trans hsW)).trans hW_S
      have ha5' := (length_encNat_mono (ha5.trans htW)).trans hW_S
      have h0len : (encNat 0).length = 0 := by decide
      have hcw0 := length_encCRRWalkInit_zero
      omega
    have hsz_run : ∀ (ph bi ol : ℕ) (cw : CRRWalkState),
        ph ≤ 6 → bi ≤ N → ol ≤ N → CRRWalkBounded Wmax capMax r k cw →
        (encSTCONWalkState ((((ph, matStart, 0, 1), false),
          ((ℓ, k, n, s, t), (bi, ol))), cw)).length ≤ 500000000 * S Q := by
      intro ph bi ol cw hph hbi hol hcwB
      have h0 := length_encSTCONWalkState_le ph matStart 0 1 false ℓ k n s t bi ol cw
      have hcwLen := length_encCRRWalkState_of_bounded hcwB
      have hk_len : (encNat k).length ≤ Nat.log2 k + 1 := length_encNat_le_log2 le_rfl
      have hrk : r * ((encNat k).length + 8) ≤ S Q := by
        have h9 : r * ((encNat k).length + 8) ≤ 9 * (r * (Nat.log2 k + 1)) := by
          calc r * ((encNat k).length + 8)
              ≤ r * (Nat.log2 k + 9) := Nat.mul_le_mul_left r (by omega)
            _ ≤ r * (9 * (Nat.log2 k + 1)) := Nat.mul_le_mul_left r (by omega)
            _ = 9 * (r * (Nat.log2 k + 1)) := by ring
        have h9' : 9 * (r * (Nat.log2 k + 1)) ≤ S Q := by
          dsimp only [S, r, k, ℓ]; omega
        exact h9.trans h9'
      have hj : 1024 * r * ((encNat k).length + 8) = 1024 * (r * ((encNat k).length + 8)) := by ring
      have hph' : (encNat ph).length ≤ 3 := (length_encNat_mono hph).trans (by decide)
      have h0len : (encNat 0).length = 0 := by decide
      have h1len : (encNat 1).length = 1 := by decide
      have hℓ' := (length_encNat_mono hℓW).trans hW_S
      have hk' := (length_encNat_mono hkW).trans hW_S
      have hn' := (length_encNat_mono hnW).trans hW_S
      have hs' := (length_encNat_mono hsW).trans hW_S
      have ht' := (length_encNat_mono htW).trans hW_S
      have hbi' := (length_encNat_mono (hbi.trans hN_W)).trans hW_S
      have hol' := (length_encNat_mono (hol.trans hN_W)).trans hW_S
      omega
    have hstr_le : ∀ i ≤ Tcw, (crrWalkStream edge cw0 cat i).length ≤ N := by
      intro i hi
      have h1 : crrWalkStream edge cw0 cat Tcw =
          crrWalkStream edge cw0 cat i ++
            crrWalkStream edge (crrWalkRun edge cw0 cat i).1 (crrWalkRun edge cw0 cat i).2
              (Tcw - i) := by
        rw [← crrWalkStream_add, Nat.add_sub_of_le hi]
      have hlen : (crrWalkStream edge cw0 cat Tcw).length = N := by
        rw [hcwStr, List.length_map, List.length_range]
      rw [h1, List.length_append] at hlen; omega
    -- Assemble total run `Tparse + (Tcw + 1) + Tcw`.
    refine ⟨Tparse + (Tcw + 1) + Tcw, ?_, ?_, ?_, ?_, ?_⟩
    · rw [stconWalkRAM.runFrom_add, stconWalkRAM.runFrom_add _ _ _ Tparse (Tcw + 1),
        hrunParse, hstep5to6, hsim6 Tcw le_rfl]
      simp [stconWalkRAM, hcwD]
    · intro i hi
      by_cases hi1 : i < Tparse
      · have hzero : stconWalkRAM.halted (stconWalkRAM.runFrom w stconWalkInit cat i).1 = false ∧
            stconWalkRAM.catIdx (stconWalkRAM.runFrom w stconWalkInit cat i).1 = 0 := by
          by_cases c0 : i < T0
          · exact ⟨(hph0.1 i c0).1, (hph0.1 i c0).2.1⟩
          · by_cases c1 : i < T0 + T1
            · rw [show i = T0 + (i - T0) by omega, stconWalkRAM.runFrom_add, hrun0]
              exact ⟨(hph1.1 (i - T0) (by omega)).1, (hph1.1 (i - T0) (by omega)).2.1⟩
            · by_cases c2 : i < T0 + T1 + (n + 1)
              · rw [show i = (T0 + T1) + (i - (T0 + T1)) by omega, stconWalkRAM.runFrom_add, hrun01]
                exact ⟨(hph2 (i - (T0 + T1)) (by omega)).1, (hph2 (i - (T0 + T1)) (by omega)).2.1⟩
              · by_cases c3 : i < T0 + T1 + (n + 1) + (s + 1)
                · rw [show i = (T0 + T1 + (n + 1)) + (i - (T0 + T1 + (n + 1))) by omega,
                    stconWalkRAM.runFrom_add, stconWalkRAM.runFrom_add _ _ _ _ (n + 1),
                    hrun01, hstep2end]
                  exact ⟨(hph3 (i - (T0 + T1 + (n + 1))) (by omega)).1,
                    (hph3 (i - (T0 + T1 + (n + 1))) (by omega)).2.1⟩
                · rw [show i = (T0 + T1 + (n + 1) + (s + 1)) +
                      (i - (T0 + T1 + (n + 1) + (s + 1))) by omega,
                    stconWalkRAM.runFrom_add, stconWalkRAM.runFrom_add _ _ _ _ (s + 1),
                    stconWalkRAM.runFrom_add _ _ _ _ (n + 1), hrun01, hstep2end, hstep3end]
                  exact ⟨(hph4 (i - (T0 + T1 + (n + 1) + (s + 1))) (by omega)).1,
                    (hph4 (i - (T0 + T1 + (n + 1) + (s + 1))) (by omega)).2.1⟩
        exact ⟨hzero.1, hzero.2.symm ▸ hBpos⟩
      · by_cases hi2 : i < Tparse + (Tcw + 1)
        · rw [show i = Tparse + (i - Tparse) by omega, stconWalkRAM.runFrom_add, hrunParse,
            hsim5 (i - Tparse) (by omega)]
          by_cases heq : i - Tparse = Tcw
          · rw [heq]
            exact ⟨by simp [stconWalkRAM], by simpa [stconWalkRAM, hcwD, cap] using hBpos⟩
          · obtain ⟨h1, h2⟩ := hcwPre (i - Tparse) (by omega)
            exact ⟨by simp [stconWalkRAM], by simpa [stconWalkRAM, h1, cap] using h2⟩
        · rw [show i = (Tparse + (Tcw + 1)) + (i - (Tparse + (Tcw + 1))) by omega,
            stconWalkRAM.runFrom_add, stconWalkRAM.runFrom_add _ _ _ Tparse (Tcw + 1),
            hrunParse, hstep5to6, hsim6 (i - (Tparse + (Tcw + 1))) (by omega)]
          obtain ⟨h1, h2⟩ := hcwPre (i - (Tparse + (Tcw + 1))) (by omega)
          exact ⟨by simp [stconWalkRAM, h1], by simpa [stconWalkRAM, h1, cap] using h2⟩
    · intro i hi
      by_cases hi1 : i < Tparse
      · by_cases c0 : i < T0
        · obtain ⟨_, _, e1, e2, e3, e4, e5, e6⟩ := hph0.1 i c0
          rcases hst : (stconWalkRAM.runFrom w stconWalkInit cat i).1 with
            ⟨⟨⟨⟨a1, a2, a3, a4⟩, b1⟩, ⟨⟨u1, u2, u3, u4, u5⟩, ⟨v1, v2⟩⟩⟩, cc⟩
          have hst' : (stconWalkRAM.runFrom w
              ((((0, 0, 0, 1), false), ((0, 0, 0, 0, 0), (0, 0))),
                crrWalkInit 0 0 0 0 0 0 0 0) cat i).1 =
              ((((a1, a2, a3, a4), b1), ((u1, u2, u3, u4, u5), (v1, v2))), cc) := hst
          rw [hst'] at e1 e2 e3 e4 e5 e6
          dsimp only at e1 e2 e3 e4 e5 e6
          rcases Prod.mk.inj e5 with ⟨h5a, h5b⟩
          rcases Prod.mk.inj h5a with ⟨rfl, rfl, rfl, rfl, rfl⟩
          rcases Prod.mk.inj h5b with ⟨rfl, rfl⟩; subst e6
          exact hsz_parse _ _ _ _ _ _ _ _ _ _ (by omega)
            (by have := length_frame (encNat ℓ); dsimp only [matStart, off, fℓ] at *; omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases c1 : i < T0 + T1
          · rw [show i = T0 + (i - T0) by omega, stconWalkRAM.runFrom_add, hrun0]
            obtain ⟨_, _, e1, e2, e3, e4, e5, e6⟩ := hph1.1 (i - T0) (by omega)
            rcases hst : (stconWalkRAM.runFrom w
                ((((1, fℓ.length, 0, 1), false), ((ℓ, 0, 0, 0, 0), (0, 0))),
                  crrWalkInit 0 0 0 0 0 0 0 0) cat (i - T0)).1 with
              ⟨⟨⟨⟨a1, a2, a3, a4⟩, b1⟩, ⟨⟨u1, u2, u3, u4, u5⟩, ⟨v1, v2⟩⟩⟩, cc⟩
            rw [hst] at e1 e2 e3 e4 e5 e6
            dsimp only at e1 e2 e3 e4 e5 e6
            rcases Prod.mk.inj e5 with ⟨h5a, h5b⟩
            rcases Prod.mk.inj h5a with ⟨rfl, rfl, rfl, rfl, rfl⟩
            rcases Prod.mk.inj h5b with ⟨rfl, rfl⟩; subst e6
            exact hsz_parse _ _ _ _ _ _ _ _ _ _ (by omega)
              (by have := length_frame (encNat k); dsimp only [matStart, off, fk] at *; omega)
              (by omega) (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
          · by_cases c2 : i < T0 + T1 + (n + 1)
            · rw [show i = (T0 + T1) + (i - (T0 + T1)) by omega, stconWalkRAM.runFrom_add,
                hrun01, (hph2 (i - (T0 + T1)) (by omega)).2.2.1]
              simp only [↓reduceIte]
              exact hsz_parse _ _ _ _ _ _ _ _ _ _ (by omega) (by dsimp only [matStart]; omega)
                (by omega) (by have : 1 ≤ 2 ^ (encNat ℓ).length := Nat.one_le_two_pow; omega)
                le_rfl le_rfl (by omega) (by omega) (by omega)
            · by_cases c3 : i < T0 + T1 + (n + 1) + (s + 1)
              · rw [show i = (T0 + T1 + (n + 1)) + (i - (T0 + T1 + (n + 1))) by omega,
                  stconWalkRAM.runFrom_add, stconWalkRAM.runFrom_add _ _ _ _ (n + 1),
                  hrun01, hstep2end, (hph3 (i - (T0 + T1 + (n + 1))) (by omega)).2.2.1]
                simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
                exact hsz_parse _ _ _ _ _ _ _ _ _ _ (by omega) (by dsimp only [matStart]; omega)
                  (by omega) (by have : 1 ≤ 2 ^ (encNat ℓ).length := Nat.one_le_two_pow; omega)
                  le_rfl le_rfl le_rfl (by omega) (by omega)
              · rw [show i = (T0 + T1 + (n + 1) + (s + 1)) +
                    (i - (T0 + T1 + (n + 1) + (s + 1))) by omega,
                  stconWalkRAM.runFrom_add, stconWalkRAM.runFrom_add _ _ _ _ (s + 1),
                  stconWalkRAM.runFrom_add _ _ _ _ (n + 1), hrun01, hstep2end, hstep3end,
                  (hph4 (i - (T0 + T1 + (n + 1) + (s + 1))) (by omega)).2.2.1]
                simp only [show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]
                exact hsz_parse _ _ _ _ _ _ _ _ _ _ (by omega) (by dsimp only [matStart]; omega)
                  (by omega) (by have : 1 ≤ 2 ^ (encNat ℓ).length := Nat.one_le_two_pow; omega)
                  le_rfl le_rfl le_rfl le_rfl (by omega)
      · by_cases hi2 : i < Tparse + (Tcw + 1)
        · rw [show i = Tparse + (i - Tparse) by omega, stconWalkRAM.runFrom_add, hrunParse,
            hsim5 (i - Tparse) (by omega)]
          exact hsz_run 5 _ _ _ (by omega) (hstr_le _ (by omega))
            ((lastTruePos_le_length _).trans (hstr_le _ (by omega))) (hcwBnd _ (by omega))
        · rw [show i = (Tparse + (Tcw + 1)) + (i - (Tparse + (Tcw + 1))) by omega,
            stconWalkRAM.runFrom_add, stconWalkRAM.runFrom_add _ _ _ Tparse (Tcw + 1),
            hrunParse, hstep5to6, hsim6 (i - (Tparse + (Tcw + 1))) (by omega)]
          exact hsz_run 6 _ _ _ le_rfl (hstr_le _ (by omega)) (Nat.size_le.mpr hx)
            (hcwBnd _ (by omega))
    · rw [stconWalkRAM.runFrom_add, stconWalkRAM.runFrom_add _ _ _ Tparse (Tcw + 1),
        hrunParse, hstep5to6, hsim6 Tcw le_rfl]
      exact hcwCat
    · rw [CatalyticRAM.outputFrom_eq_flatten_append]
      rw [show stconWalkRAM.finish _ = [] from rfl, List.append_nil]
      rw [List.range_add, List.map_append, List.flatten_append]
      have hpre_nil : ((List.range (Tparse + (Tcw + 1))).map fun j =>
          let cfg := stconWalkRAM.runFrom w stconWalkInit cat j
          if stconWalkRAM.halted cfg.1 then []
          else stconWalkRAM.emit (cfg.1, w[stconWalkRAM.query cfg.1]?,
            cfg.2 (stconWalkRAM.catIdx cfg.1 : ℤ))).flatten = [] := by
        rw [List.flatten_eq_nil_iff]
        intro l hl
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
        have hjlt : j < Tparse + (Tcw + 1) := List.mem_range.mp hj
        have hph_ne6 : (stconWalkRAM.runFrom w stconWalkInit cat j).1.1.1.1.1 ≠ 6 := by
          by_cases hj1 : j < Tparse
          · by_cases c0 : j < T0
            · dsimp only [stconWalkInit]; rw [(hph0.1 j c0).2.2.1]; decide
            · by_cases c1 : j < T0 + T1
              · rw [show j = T0 + (j - T0) by omega, stconWalkRAM.runFrom_add, hrun0,
                  (hph1.1 (j - T0) (by omega)).2.2.1]; decide
              · by_cases c2 : j < T0 + T1 + (n + 1)
                · rw [show j = (T0 + T1) + (j - (T0 + T1)) by omega, stconWalkRAM.runFrom_add,
                    hrun01, (hph2 (j - (T0 + T1)) (by omega)).2.2.1]; simp
                · by_cases c3 : j < T0 + T1 + (n + 1) + (s + 1)
                  · rw [show j = (T0 + T1 + (n + 1)) + (j - (T0 + T1 + (n + 1))) by omega,
                      stconWalkRAM.runFrom_add, stconWalkRAM.runFrom_add _ _ _ _ (n + 1),
                      hrun01, hstep2end, (hph3 (j - (T0 + T1 + (n + 1))) (by omega)).2.2.1]; simp
                  · rw [show j = (T0 + T1 + (n + 1) + (s + 1)) +
                        (j - (T0 + T1 + (n + 1) + (s + 1))) by omega,
                      stconWalkRAM.runFrom_add, stconWalkRAM.runFrom_add _ _ _ _ (s + 1),
                      stconWalkRAM.runFrom_add _ _ _ _ (n + 1), hrun01, hstep2end, hstep3end,
                      (hph4 (j - (T0 + T1 + (n + 1) + (s + 1))) (by omega)).2.2.1]; simp
          · rw [show j = Tparse + (j - Tparse) by omega, stconWalkRAM.runFrom_add, hrunParse,
              hsim5 (j - Tparse) (by omega)]; simp
        have hcfg_ne6 : ∀ cfg : STCONWalkState × (ℤ → Bool), cfg.1.1.1.1.1 ≠ 6 →
            (if stconWalkRAM.halted cfg.1 then []
             else stconWalkRAM.emit (cfg.1, w[stconWalkRAM.query cfg.1]?,
               cfg.2 (stconWalkRAM.catIdx cfg.1 : ℤ))) = [] := by
          intro cfg hne
          simp [stconWalkRAM, hne]
        exact hcfg_ne6 _ hph_ne6
      rw [hpre_nil, List.nil_append, List.map_map]
      have hcongr : List.map ((fun j =>
          let cfg := stconWalkRAM.runFrom w stconWalkInit cat j
          if stconWalkRAM.halted cfg.1 then []
          else stconWalkRAM.emit (cfg.1, w[stconWalkRAM.query cfg.1]?,
            cfg.2 (stconWalkRAM.catIdx cfg.1 : ℤ))) ∘ (Tparse + (Tcw + 1) + ·))
          (List.range Tcw) =
          List.map (fun j =>
          let cfg := stconWalkRAM.runFrom w
            ((((6, matStart, 0, 1), false), ((ℓ, k, n, s, t), (0, outLen))), cw0) cat j
          if stconWalkRAM.halted cfg.1 then []
          else stconWalkRAM.emit (cfg.1, w[stconWalkRAM.query cfg.1]?,
            cfg.2 (stconWalkRAM.catIdx cfg.1 : ℤ))) (List.range Tcw) := by
        refine List.map_congr_left fun j _ => ?_
        dsimp only [Function.comp_apply]
        rw [stconWalkRAM.runFrom_add, stconWalkRAM.runFrom_add _ _ _ Tparse (Tcw + 1),
          hrunParse, hstep5to6]
      rw [hcongr, hemit6 Tcw le_rfl, hcwStr]
      exact take_map_testBit_eq_encNat hx
  obtain ⟨t, c, hcomp⟩ := stconWalkRAM.computableInCatalyticSpace_of_bounded
    stconWalkRAM_query_inSpace stconWalkRAM_catIdx_inSpace stconWalkRAM_next_inSpace
    stconWalkRAM_catWrite_inSpace stconWalkRAM_emit_inSpace stconWalkRAM_halted_inSpace
    stconWalkRAM_finish_inSpace S cap hinit hlog hlogCap hexec
  refine ⟨t, c * 64, 30, hcomp.mono (fun _ => le_rfl)
    (fun Q => by dsimp only [S]; rw [mul_assoc]) (fun Q => ?_)⟩
  obtain ⟨_, _, hB⟩ := crrWalk_bounds Q.hlen_le Q.hparam_pos Q.hparam_le
  have h1 : 1 ≤ 30 * (((Q.graph.n / Q.param) + 1) * (Nat.clog 2 Q.len + 2) *
      (Nat.log2 Q.graph.n + 1)) :=
    Nat.mul_pos (by decide)
      (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _))
  have hB' : cap Q ≤ 30 * (((Q.graph.n / Q.param) + 1) * (Nat.clog 2 Q.len + 2) *
      (Nat.log2 Q.graph.n + 1)) := by
    dsimp only [cap]; linarith
  exact max_le hB' h1

/-- **Theorem 2.5 (Warmup Exact Walk Counting)**: specialization of Theorem 1.1 at `k = 1`,
outputting exact binary `N_ℓ(s, t)` in regular space `O(log n)` and catalytic space
`O(n · log² n)`. -/
theorem theorem_2_5_warmup_walkCount :
    let Sub := {Q : STCONWalkQuery // Q.param = 1}
    ∃ t c₁ c₂, ComputableInCatalyticTimeAndSpace
      (fun Q : Sub => walkCount Q.1.graph.adj Q.1.len Q.1.graph.s Q.1.graph.t)
      ((Function.Embedding.subtype _).trans encSTCONWalkQuery) encNat t
      (fun Q => c₁ * (Nat.log2 Q.1.graph.n + 1))
      (fun Q => c₂ * (Q.1.graph.n * (Nat.log2 Q.1.graph.n + 1) ^ 2)) := by
  obtain ⟨t, c₁, c₂, k, State, hfin, tm, htm⟩ := theorem_1_1_walkCount_tradeoff
  refine ⟨fun Q => t Q.1, c₁ * 2, c₂ * 6, k, State, hfin, tm, fun Q => ?_⟩
  have hk1 : Q.1.param = 1 := Q.2
  have hlogk : Nat.log2 Q.1.param = 0 := by rw [hk1]; decide
  have hr : Nat.clog 2 Q.1.len ≤ Nat.log2 Q.1.graph.n + 1 :=
    (clog2_le_log2_succ Q.1.len).trans (by have := log2_mono Q.1.hlen_le; omega)
  have hdiv : Q.1.graph.n / Q.1.param + 1 ≤ 2 * Q.1.graph.n := by
    rw [hk1, Nat.div_one]; have := Q.1.graph.n_pos; omega
  refine (htm Q.1).mono le_rfl ?_ ?_
  · dsimp only; rw [hlogk]
    have h1 : Nat.clog 2 Q.1.len * (0 + 1) + Nat.log2 Q.1.graph.n + 1 ≤
        2 * (Nat.log2 Q.1.graph.n + 1) := by omega
    calc c₁ * _ ≤ c₁ * (2 * _) := Nat.mul_le_mul_left c₁ h1
      _ = c₁ * 2 * _ := by ring
  · dsimp only
    have h1 : ((Q.1.graph.n / Q.1.param) + 1) * (Nat.clog 2 Q.1.len + 2) *
        (Nat.log2 Q.1.graph.n + 1) ≤
        6 * (Q.1.graph.n * (Nat.log2 Q.1.graph.n + 1) ^ 2) := by
      have h2 : Nat.clog 2 Q.1.len + 2 ≤ 3 * (Nat.log2 Q.1.graph.n + 1) := by omega
      calc ((Q.1.graph.n / Q.1.param) + 1) * (Nat.clog 2 Q.1.len + 2) * (Nat.log2 Q.1.graph.n + 1)
          ≤ (2 * Q.1.graph.n) * (3 * (Nat.log2 Q.1.graph.n + 1)) * (Nat.log2 Q.1.graph.n + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hdiv h2)
        _ = 6 * (Q.1.graph.n * (Nat.log2 Q.1.graph.n + 1) ^ 2) := by ring
    calc c₂ * _ ≤ c₂ * (6 * _) := Nat.mul_le_mul_left c₂ h1
      _ = c₂ * 6 * _ := by ring

end Papers.arxiv_2602_21088
