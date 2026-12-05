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

public import Papers.arxiv_2602_21088.CatalyticCompiler
public import CslibFrontier.Computability.Complexity.Classes.Space.Nondeterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.InputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Routines
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.RadixRounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Savitch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nondeterministic Space Trade-off (Corollary 1.2)

Formalizes Corollary 1.2 of Roman Edenhofer, *"A Space-space Trade-off for Directed
st-Connectivity"* (`arXiv:2602.21088`), via an implicit-graph `CatalyticRAM` that computes
`2 ^ K(n)` and the configuration-graph radix `B` via doubling loops and runs `CRRWalkState`
with a 1-query local edge oracle and target self-loop:

* **Exact `O(2^S)` Configuration-Graph Form (`corollary_1_2_configGraph_tradeoff`)**: for any
  problem `A` represented by an implicit configuration-graph family of size `O(2^{S(n)})` and
  space-constructible `1 ≤ K(n) ≤ S(n)` with `Nat.log2 n ≤ S(n)`,
  `A ∈ CSPACE enc (fun n => S n * K n) (fun n => 2 ^ (S n - K n) * (S n) ^ 2)`.
* **Direct `Cslib.Complexity.NSPACE` Form (`corollary_1_2_NSPACE_subset_CSPACE`)**: for every
  problem `A ∈ Cslib.Complexity.NSPACE enc S` decided by a multi-tape NTM in space
  `c₁ · S(n) + c₂`, applying our engine directly to `Turing.MultiTapeNTM.ConfigurationGraph`
  at radix `roundRadix State n (4 * (c₁ * S n + c₂) + 1)` yields an explicit machine-dependent
  constant `D ≥ 1` such that
  `A ∈ CSPACE enc (fun n => S n * K n) (fun n => 2 ^ (D * S n - K n) * (S n) ^ 2)`.
* Non-degenerate joint non-vacuity witnesses for both forms.

## Main definitions

* `Papers.arxiv_2602_21088.ImplicitConfigGraphFamily`: implicit configuration graph family of
  size `O(2^{S(n)})` with linear-space 1-query local edge evaluation.

## Main results

* `Papers.arxiv_2602_21088.corollary_1_2_configGraph_tradeoff`: literal
  `CSPACE(O(S · K), O(2^{S - K} · S²))` trade-off on `O(2^S)`-size implicit configuration graphs.
* `Papers.arxiv_2602_21088.corollary_1_2_NSPACE_subset_CSPACE`: end-to-end trade-off directly
  from `Cslib.Complexity.NSPACE` via `Turing.MultiTapeNTM.ConfigurationGraph`.
-/

public section

namespace Papers.arxiv_2602_21088

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.Complexity
open Turing.MultiTapeNTM.ConfigurationGraph

/-! ### Part 1: General Implicit-Graph `CatalyticRAM` Engine -/

/-- State of the implicit-graph catalytic RAM:
`(((phase, n, cnt, k), (B, remK, remB)), cw)` where:
* `phase = 0`: doubles `k` from `1` to `2 ^ remK`;
* `phase = 1`: multiplies `B` by `stepMul` `remB` times and initializes `CRRWalkState`;
* `phase = 2`: executes `CRRWalkState` with 1-query edge oracle `edgeTest` + target self-loop. -/
private abbrev ImplState := ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × CRRWalkState

private def encImplHead : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) ↪ List Bool :=
  encPair (encPair encNat (encPair encNat (encPair encNat encNat)))
    (encPair encNat (encPair encNat encNat))

private def encImplState : ImplState ↪ List Bool :=
  encPair encImplHead encCRRWalkState

private theorem length_encImplState_le (ph n cnt k B remK remB : ℕ) (cw : CRRWalkState) :
    (encImplState (((ph, n, cnt, k), (B, remK, remB)), cw)).length ≤
      64 * ((encNat ph).length + (encNat n).length + (encNat cnt).length +
        (encNat k).length + (encNat B).length + (encNat remK).length + (encNat remB).length) +
      (encCRRWalkState cw).length + 128 := by
  change (encPair encImplHead encCRRWalkState _).length ≤ _
  enc_len [encImplHead]

private def implRAM (stepMul : ℕ)
    (numVerts src dst : ℕ × ℕ → ℕ)
    (qIdx : (ℕ × ℕ) × ℕ → ℕ)
    (edgeTest : ((ℕ × ℕ) × (ℕ × ℕ)) × Option Bool → Bool) : CatalyticRAM ImplState where
  init := (((0, 0, 0, 1), (1, 0, 0)), crrWalkInit 0 0 0 0 0 0 0 0)
  query st :=
    if st.1.1.1 = 2 then qIdx ((st.1.1.2.1, st.1.2.1), (crrWalkEdgeQuery st.2).1) else 0
  catIdx st := if st.1.1.1 = 2 ∧ !crrWalkDone st.2 then crrWalkCatIdx st.2 else 0
  catWrite p :=
    if p.1.1.1.1 = 2 ∧ !crrWalkDone p.1.2 then crrWalkCatWrite p.1.2 p.2.2 else p.2.2
  emit _ := []
  halted st := decide (st.1.1.1 = 2) && crrWalkDone st.2
  finish st := [crrWalkAnyOne st.2]
  next p :=
    let st := p.1; let inp := p.2.1; let cb := p.2.2
    let phase := st.1.1.1; let n := st.1.1.2.1
    let cnt := st.1.1.2.2.1; let k := st.1.1.2.2.2
    let B := st.1.2.1; let remK := st.1.2.2.1; let remB := st.1.2.2.2
    let cw := st.2
    if phase = 0 then
      if cnt < remK then (((0, n, cnt + 1, 2 * k), (B, remK, remB)), cw)
      else (((1, n, 0, k), (B, remK, remB)), cw)
    else if phase = 1 then
      if cnt < remB then (((1, n, cnt + 1, k), (stepMul * B, remK, remB)), cw)
      else
        let nv := numVerts (n, B)
        let s := src (n, B)
        let t := dst (n, B)
        let k' := min k nv
        let r := natClog2 nv
        let blk := (nv + k' - 1) / k'
        let N := nv * (Nat.log2 nv + 1) + 1
        (((2, n, 0, k'), (B, remK, remB)), crrWalkInit nv s t nv k' r blk N)
    else
      let eq := crrWalkEdgeQuery cw
      let t := dst (n, B)
      let eb := edgeTest (((n, B), eq), inp) || (decide (eq.1 = t) && decide (eq.2 = t))
      (((2, n, 0, k), (B, remK, remB)), crrWalkStep cw eb cb)

private theorem implRAM_query_inSpace (stepMul : ℕ)
    (numVerts src dst : ℕ × ℕ → ℕ) (qIdx : (ℕ × ℕ) × ℕ → ℕ)
    (edgeTest : ((ℕ × ℕ) × (ℕ × ℕ)) × Option Bool → Bool)
    (hqIdx : ComputableInSpace qIdx (encPair (encPair encNat encNat) encNat) encNat
      fun p => (encPair (encPair encNat encNat) encNat p).length) :
    ComputableInSpace (implRAM stepMul numVerts src dst qIdx edgeTest).query
      encImplState encNat fun st => (encImplState st).length := by
  have hid := inSpace_id encImplState
  have hhd := fst' hid
  have h4 := fst' hhd; have h3 := snd' hhd
  have hphase := fst' h4; have hn := fst' (snd' h4); have hB := fst' h3
  have hcw := snd' hid
  have heq := budget_crrWalkEdgeQuery hcw
  have hq := budget_comp_linear hqIdx (budget_prod (budget_prod hn hB) (fst' heq))
  refine (budget_ite (budget_natEq hphase (bNatConst 2)) hq (bNatConst 0)).of_enc_eq fun st => ?_
  simp [implRAM]

private theorem implRAM_catIdx_inSpace (stepMul : ℕ)
    (numVerts src dst : ℕ × ℕ → ℕ) (qIdx : (ℕ × ℕ) × ℕ → ℕ)
    (edgeTest : ((ℕ × ℕ) × (ℕ × ℕ)) × Option Bool → Bool) :
    ComputableInSpace (implRAM stepMul numVerts src dst qIdx edgeTest).catIdx
      encImplState encNat fun st => (encImplState st).length := by
  have hid := inSpace_id encImplState
  have hphase := fst' (fst' (fst' hid))
  have hcw := snd' hid
  have hdone := snd' (snd' (snd' (fst' (snd' hcw))))
  have hcond := budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 && !p.2)
    (budget_prod (budget_natEq hphase (bNatConst 2)) hdone)
  refine (budget_ite hcond (budget_crrWalkCatIdx hcw) (bNatConst 0)).of_enc_eq fun st => ?_
  simp [implRAM, crrWalkDone_eq]

private theorem implRAM_catWrite_inSpace (stepMul : ℕ)
    (numVerts src dst : ℕ × ℕ → ℕ) (qIdx : (ℕ × ℕ) × ℕ → ℕ)
    (edgeTest : ((ℕ × ℕ) × (ℕ × ℕ)) × Option Bool → Bool) :
    ComputableInSpace (implRAM stepMul numVerts src dst qIdx edgeTest).catWrite
      (CatalyticQueryMachine.encCatStateRead encImplState) encBool
      fun p => (CatalyticQueryMachine.encCatStateRead encImplState p).length := by
  have hst := fst encImplState (encPair (encOption encBool) encBool)
  have hcb := snd' (snd encImplState (encPair (encOption encBool) encBool))
  have hphase := fst' (fst' (fst' hst))
  have hcw := snd' hst
  have hdone := snd' (snd' (snd' (fst' (snd' hcw))))
  have hcond := budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 && !p.2)
    (budget_prod (budget_natEq hphase (bNatConst 2)) hdone)
  refine (budget_ite hcond (budget_crrWalkCatWrite hcw hcb) hcb).of_enc_eq fun p => ?_
  simp [implRAM, crrWalkDone_eq]

private theorem implRAM_emit_inSpace (stepMul : ℕ)
    (numVerts src dst : ℕ × ℕ → ℕ) (qIdx : (ℕ × ℕ) × ℕ → ℕ)
    (edgeTest : ((ℕ × ℕ) × (ℕ × ℕ)) × Option Bool → Bool) :
    ComputableInSpace (implRAM stepMul numVerts src dst qIdx edgeTest).emit
      (CatalyticQueryMachine.encCatStateRead encImplState) encBits
      fun p => (CatalyticQueryMachine.encCatStateRead encImplState p).length :=
  budget_const (encB := encBits) []

private theorem implRAM_halted_inSpace (stepMul : ℕ)
    (numVerts src dst : ℕ × ℕ → ℕ) (qIdx : (ℕ × ℕ) × ℕ → ℕ)
    (edgeTest : ((ℕ × ℕ) × (ℕ × ℕ)) × Option Bool → Bool) :
    ComputableInSpace (implRAM stepMul numVerts src dst qIdx edgeTest).halted
      encImplState encBool fun st => (encImplState st).length := by
  have hid := inSpace_id encImplState
  have hphase := fst' (fst' (fst' hid))
  have hcw := snd' hid
  have hdone := snd' (snd' (snd' (fst' (snd' hcw))))
  refine (budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 && p.2)
    (budget_prod (budget_natEq hphase (bNatConst 2)) hdone)).of_enc_eq fun st => ?_
  simp [implRAM, crrWalkDone_eq]

private theorem implRAM_finish_inSpace (stepMul : ℕ)
    (numVerts src dst : ℕ × ℕ → ℕ) (qIdx : (ℕ × ℕ) × ℕ → ℕ)
    (edgeTest : ((ℕ × ℕ) × (ℕ × ℕ)) × Option Bool → Bool) :
    ComputableInSpace (implRAM stepMul numVerts src dst qIdx edgeTest).finish
      encImplState encBits fun st => (encImplState st).length := by
  have hid := inSpace_id encImplState
  have hany := fst' (snd' (snd' (fst' (snd' (snd' hid)))))
  exact (computableInSpace_encBool_to_encBits hany).of_enc_eq fun _ => rfl

private theorem implRAM_next_inSpace (stepMul : ℕ)
    (numVerts src dst : ℕ × ℕ → ℕ) (qIdx : (ℕ × ℕ) × ℕ → ℕ)
    (edgeTest : ((ℕ × ℕ) × (ℕ × ℕ)) × Option Bool → Bool)
    (hnumVerts : ComputableInSpace numVerts (encPair encNat encNat) encNat
      fun p => (encPair encNat encNat p).length)
    (hsrc : ComputableInSpace src (encPair encNat encNat) encNat
      fun p => (encPair encNat encNat p).length)
    (hdst : ComputableInSpace dst (encPair encNat encNat) encNat
      fun p => (encPair encNat encNat p).length)
    (hedgeTest : ComputableInSpace edgeTest
      (encPair (encPair (encPair encNat encNat) (encPair encNat encNat)) (encOption encBool))
      encBool
      fun p => (encPair (encPair (encPair encNat encNat) (encPair encNat encNat))
        (encOption encBool) p).length) :
    ComputableInSpace (implRAM stepMul numVerts src dst qIdx edgeTest).next
      (CatalyticQueryMachine.encCatStateRead encImplState) encImplState
      fun p => (CatalyticQueryMachine.encCatStateRead encImplState p).length := by
  let encIn := CatalyticQueryMachine.encCatStateRead encImplState
  have hst := fst encImplState (encPair (encOption encBool) encBool)
  have hrest := snd encImplState (encPair (encOption encBool) encBool)
  have hinp := fst' hrest; have hcb := snd' hrest
  have hhd := fst' hst; have h4 := fst' hhd; have h3 := snd' hhd
  have hphase := fst' h4; have hn := fst' (snd' h4)
  have hcnt := fst' (snd' (snd' h4)); have hk := snd' (snd' (snd' h4))
  have hB := fst' h3; have hremK := fst' (snd' h3); have hremB := snd' (snd' h3)
  have hcw := snd' hst
  have hmk : ∀ (cph cn ccnt ck cB crK crB : _ → ℕ) (ccw : _ → CRRWalkState),
      ComputableInSpace cph encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace cn encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace ccnt encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace ck encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace cB encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace crK encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace crB encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace ccw encIn encCRRWalkState (fun p => (encIn p).length) →
      ComputableInSpace
        (fun p => (((cph p, cn p, ccnt p, ck p), (cB p, crK p, crB p)), ccw p))
        encIn encImplState (fun p => (encIn p).length) :=
    fun _ _ _ _ _ _ _ _ iph in_ icnt ik iB irK irB icw =>
      budget_prod (budget_prod
        (budget_prod iph (budget_prod in_ (budget_prod icnt ik)))
        (budget_prod iB (budget_prod irK irB))) icw
  have hb0 := budget_ite (budget_natLt hcnt hremK)
    (hmk _ _ _ _ _ _ _ _ (bNatConst 0) hn (budget_natSucc hcnt)
      (budget_natMul (bNatConst 2) hk) hB hremK hremB hcw)
    (hmk _ _ _ _ _ _ _ _ (bNatConst 1) hn (bNatConst 0) hk hB hremK hremB hcw)
  have hnB := budget_prod hn hB
  have hnv := budget_comp_linear hnumVerts hnB
  have hs := budget_comp_linear hsrc hnB
  have ht := budget_comp_linear hdst hnB
  have hk' := budget_natMin hk hnv
  have hr := budget_natClog2 hnv
  have hblk := budget_natDiv (budget_natSub (budget_natAdd hnv hk') (bNatConst 1)) hk'
  have hN := budget_natAdd (budget_natMul hnv
    (budget_natAdd (budget_comp_linear natLog2_inSpace hnv) (bNatConst 1))) (bNatConst 1)
  have hcwInit := budget_crrWalkInit hnv hs ht hnv hk' hr hblk hN
  have hb1 := budget_ite (budget_natLt hcnt hremB)
    (hmk _ _ _ _ _ _ _ _ (bNatConst 1) hn (budget_natSucc hcnt) hk
      (budget_natMul (bNatConst stepMul) hB) hremK hremB hcw)
    (hmk _ _ _ _ _ _ _ _ (bNatConst 2) hn (bNatConst 0) hk' hB hremK hremB hcwInit)
  have heq := budget_crrWalkEdgeQuery hcw
  have het := budget_comp_linear hedgeTest (budget_prod (budget_prod hnB heq) hinp)
  have heb := budget_finite (encC := encBool)
    (fun p : Bool × Bool × Bool => p.1 || (p.2.1 && p.2.2))
    (budget_prod het (budget_prod (budget_natEq (fst' heq) ht) (budget_natEq (snd' heq) ht)))
  have hb2 := hmk _ _ _ _ _ _ _ _ (bNatConst 2) hn (bNatConst 0) hk hB hremK hremB
    (budget_crrWalkStep hcw heb hcb)
  have hfull := budget_ite (budget_natEq hphase (bNatConst 0)) hb0
    (budget_ite (budget_natEq hphase (bNatConst 1)) hb1 hb2)
  refine hfull.of_enc_eq fun p => ?_
  dsimp only [implRAM]
  simp only [decide_eq_true_eq]

private theorem implRAM_phase0 (stepMul : ℕ)
    (numVerts src dst : ℕ × ℕ → ℕ) (qIdx : (ℕ × ℕ) × ℕ → ℕ)
    (edgeTest : ((ℕ × ℕ) × (ℕ × ℕ)) × Option Bool → Bool)
    (w : List Bool) (n B0 remK remB : ℕ) (cw : CRRWalkState) (cat : ℤ → Bool) :
    let M := implRAM stepMul numVerts src dst qIdx edgeTest
    let st0 : ImplState := (((0, n, 0, 1), (B0, remK, remB)), cw)
    ∀ j ≤ remK,
      M.runFrom w st0 cat j = ((((0, n, j, 2 ^ j), (B0, remK, remB)), cw), cat) := by
  dsimp only
  set M := implRAM stepMul numVerts src dst qIdx edgeTest
  set st0 : ImplState := (((0, n, 0, 1), (B0, remK, remB)), cw)
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [CatalyticRAM.runFrom_succ, ih (by omega),
      CatalyticRAM.step_of_not_halted _ _ (by simp [M, implRAM])]
    have hlt : j < remK := by omega
    simp only [M, implRAM, show (0 : ℕ) ≠ 2 by decide, false_and, ↓reduceIte, hlt,
      Function.update_eq_self]
    rw [pow_succ']

private theorem implRAM_phase1 (stepMul : ℕ)
    (numVerts src dst : ℕ × ℕ → ℕ) (qIdx : (ℕ × ℕ) × ℕ → ℕ)
    (edgeTest : ((ℕ × ℕ) × (ℕ × ℕ)) × Option Bool → Bool)
    (w : List Bool) (n k B0 remK remB : ℕ) (cw : CRRWalkState) (cat : ℤ → Bool) :
    let M := implRAM stepMul numVerts src dst qIdx edgeTest
    let st0 : ImplState := (((1, n, 0, k), (B0, remK, remB)), cw)
    ∀ j ≤ remB,
      M.runFrom w st0 cat j = ((((1, n, j, k), (stepMul ^ j * B0, remK, remB)), cw), cat) := by
  dsimp only
  set M := implRAM stepMul numVerts src dst qIdx edgeTest
  set st0 : ImplState := (((1, n, 0, k), (B0, remK, remB)), cw)
  intro j hj
  induction j with
  | zero => simp [st0]
  | succ j ih =>
    rw [CatalyticRAM.runFrom_succ, ih (by omega),
      CatalyticRAM.step_of_not_halted _ _ (by simp [M, implRAM])]
    have hlt : j < remB := by omega
    simp only [M, implRAM, show (1 : ℕ) ≠ 2 by decide, false_and, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide, hlt, Function.update_eq_self]
    rw [pow_succ', mul_assoc]

/-- Master compilation theorem for `implRAM`: given linear-space graph routines, a space-bounded
initializer producing `(n, initB n, remK n, remB n)`, and per-instance reachability and size
bounds, decides `A` in `CSPACE enc S_reg capBound`. -/
private theorem implRAM_decides {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (stepMul : ℕ) (hstepMul : 1 ≤ stepMul)
    (initB remKFn remBFn : ℕ → ℕ)
    (numVerts src dst : ℕ × ℕ → ℕ) (qIdx : (ℕ × ℕ) × ℕ → ℕ)
    (edgeTest : ((ℕ × ℕ) × (ℕ × ℕ)) × Option Bool → Bool)
    (hnumVerts : ComputableInSpace numVerts (encPair encNat encNat) encNat
      fun p => (encPair encNat encNat p).length)
    (hsrc : ComputableInSpace src (encPair encNat encNat) encNat
      fun p => (encPair encNat encNat p).length)
    (hdst : ComputableInSpace dst (encPair encNat encNat) encNat
      fun p => (encPair encNat encNat p).length)
    (hqIdx : ComputableInSpace qIdx (encPair (encPair encNat encNat) encNat) encNat
      fun p => (encPair (encPair encNat encNat) encNat p).length)
    (hedgeTest : ComputableInSpace edgeTest
      (encPair (encPair (encPair encNat encNat) (encPair encNat encNat)) (encOption encBool))
      encBool
      fun p => (encPair (encPair (encPair encNat encNat) (encPair encNat encNat))
        (encOption encBool) p).length)
    (S_reg capBound : ℕ → ℕ)
    (hinitB : ComputableInSpace (fun a => initB (enc a).length) enc encNat
      fun a => S_reg (enc a).length)
    (hremK : ComputableInSpace (fun a => remKFn (enc a).length) enc encNat
      fun a => S_reg (enc a).length)
    (hremB : ComputableInSpace (fun a => remBFn (enc a).length) enc encNat
      fun a => S_reg (enc a).length)
    (hspec : ∀ a : α,
      let n := (enc a).length
      let K := remKFn n
      let I := remBFn n
      let B := stepMul ^ I * initB n
      let nv := numVerts (n, B)
      let k' := min (2 ^ K) nv
      1 ≤ nv ∧ ∃ (hs : src (n, B) < nv) (ht : dst (n, B) < nv),
        (a ∈ A ↔ Relation.ReflTransGen
          (fun u v : Fin nv =>
            edgeTest (((n, B), (u.val, v.val)), (enc a)[qIdx ((n, B), u.val)]?) = true)
          ⟨src (n, B), hs⟩ ⟨dst (n, B), ht⟩) ∧
        Nat.log2 n + 1 ≤ S_reg n ∧
        Nat.log2 nv + 1 ≤ S_reg n ∧
        Nat.log2 B + 1 ≤ S_reg n ∧
        K + 1 ≤ S_reg n ∧
        Nat.log2 I + 1 ≤ S_reg n ∧
        (Nat.log2 nv + 1) * (K + 1) ≤ S_reg n ∧
        30 * ((nv / k') + 1) * (Nat.clog 2 nv + 2) * (Nat.log2 nv + 1) ≤ capBound n ∧
        1 ≤ capBound n) :
    A ∈ CSPACE enc S_reg capBound := by
  let M := implRAM stepMul numVerts src dst qIdx edgeTest
  let start (a : α) : ImplState :=
    let n := (enc a).length
    (((0, n, 0, 1), (initB n, remKFn n, remBFn n)), crrWalkInit 0 0 0 0 0 0 0 0)
  let S_big (a : α) : ℕ := 64 * S_reg (enc a).length
  let cap (a : α) : ℕ :=
    let n := (enc a).length
    let B := stepMul ^ (remBFn n) * initB n
    let nv := numVerts (n, B)
    let k' := min (2 ^ remKFn n) nv
    let r := Nat.clog 2 nv
    let blk := blockLen nv k'
    let N := nv * (Nat.log2 nv + 1) + 1
    baseQBits (oddPrimeBound ((N + 4) * (N + 1))) ((r + 2) * blk)
  have hinit : ComputableInSpace start enc encImplState S_big := by
    have hn : ComputableInSpace (fun a => (enc a).length) enc encNat
        (fun a => S_reg (enc a).length) :=
      (inputLength_inSpace enc).mono_le fun a => by
        obtain ⟨_, _, _, _, hlogn, _⟩ := hspec a; exact hlogn
    have hcw0 : ComputableInSpace (fun _ : α => crrWalkInit 0 0 0 0 0 0 0 0) enc
        encCRRWalkState (fun a => S_reg (enc a).length) :=
      budget_const (crrWalkInit 0 0 0 0 0 0 0 0)
    have hst := budget_prod (budget_prod
      (budget_prod (bNatConst 0) (budget_prod hn (budget_prod (bNatConst 0) (bNatConst 1))))
      (budget_prod hinitB (budget_prod hremK hremB))) hcw0
    exact (hst.mono_le fun a => by dsimp only [S_big]; omega).of_enc_eq fun _ => rfl
  have hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S_big a := by
    intro a; obtain ⟨_, _, _, _, hlogn, _⟩ := hspec a; dsimp only [S_big]; omega
  have hlogCap : ∀ a, Nat.log2 (cap a) + 1 ≤ S_big a := by
    intro a
    obtain ⟨hnv1, _, _, _, _, hlognv, _⟩ := hspec a
    set n := (enc a).length
    set B := stepMul ^ (remBFn n) * initB n
    set nv := numVerts (n, B)
    set k' := min (2 ^ remKFn n) nv
    have hk'1 : 1 ≤ k' := le_min Nat.one_le_two_pow hnv1
    have hk'le : k' ≤ nv := min_le_right _ _
    obtain ⟨hW, _, _⟩ := crrWalk_bounds (le_refl nv) hk'1 hk'le
    have hcapW : baseQBits (oddPrimeBound ((nv * (Nat.log2 nv + 1) + 1 + 4) *
            (nv * (Nat.log2 nv + 1) + 1 + 1))) ((Nat.clog 2 nv + 2) * blockLen nv k') ≤
        max (max nv nv)
          (max k' (max (Nat.clog 2 nv + 2)
            (max (oddPrimeBound ((nv * (Nat.log2 nv + 1) + 1 + 4) *
                (nv * (Nat.log2 nv + 1) + 1 + 1)))
              (max (baseQBits (oddPrimeBound ((nv * (Nat.log2 nv + 1) + 1 + 4) *
                  (nv * (Nat.log2 nv + 1) + 1 + 1))) ((Nat.clog 2 nv + 2) * blockLen nv k'))
                (128 * (2 * (nv * (Nat.log2 nv + 1) + 1) + 4) ^ 3))))) :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_left _ _))))
    have hle := log2_mono hcapW
    change Nat.log2 (baseQBits (oddPrimeBound ((nv * (Nat.log2 nv + 1) + 1 + 4) *
      (nv * (Nat.log2 nv + 1) + 1 + 1))) ((Nat.clog 2 nv + 2) * blockLen nv k')) + 1 ≤
      64 * S_reg n
    omega
  have hexec : ∀ a (cat : ℤ → Bool), ∃ T,
      M.halted (M.runFrom (enc a) (start a) cat T).1 = true ∧
      (∀ i < T, M.halted (M.runFrom (enc a) (start a) cat i).1 = false ∧
        M.catIdx (M.runFrom (enc a) (start a) cat i).1 < cap a) ∧
      (∀ i ≤ T, (encImplState (M.runFrom (enc a) (start a) cat i).1).length ≤
        500000000 * S_big a) ∧
      (M.runFrom (enc a) (start a) cat T).2 = cat ∧
      M.outputFrom (enc a) (start a) cat T = encBool (MultiTapeTM.indicator A a) := by
    intro a cat
    obtain ⟨hnv1, hs, ht, hA_iff, hlogn, hlognv, hlogB, hKS, hlogI, hnvKS, _, _⟩ := hspec a
    set w := enc a; set n := w.length
    set K := remKFn n; set I := remBFn n; set B0 := initB n
    set B := stepMul ^ I * B0; set nv := numVerts (n, B)
    set s := src (n, B); set t := dst (n, B)
    set k' := min (2 ^ K) nv
    have hk'1 : 1 ≤ k' := le_min Nat.one_le_two_pow hnv1
    have hk'le : k' ≤ nv := min_le_right _ _
    set r := Nat.clog 2 nv; set blk := blockLen nv k'; set m := (r + 2) * blk
    set N := nv * (Nat.log2 nv + 1) + 1
    set pMax := oddPrimeBound ((N + 4) * (N + 1))
    set Bmax := baseQBits pMax m
    set precMax := 128 * (2 * N + 4) ^ 3
    set Wmax := max (max nv nv) (max k' (max (r + 2) (max pMax (max Bmax precMax))))
    set capMax := baseQFieldCap pMax m
    set cw0 := crrWalkInit nv s t nv k' r blk N
    have hBpos : 0 < Bmax := by
      have hp3 : 3 ≤ pMax := by
        have h0 : 3 ≤ oddPrime 0 := by have := oddPrime_ge 0; omega
        exact (h0.trans (oddPrime_le_bound 0)).trans (oddPrimeBound_mono (Nat.zero_le _))
      have hm1 : 1 ≤ m := by have := blockLen_pos hnv1 hk'1; dsimp only [m]; nlinarith
      exact baseQBits_pos (by omega) hm1
    have hph0 := implRAM_phase0 stepMul numVerts src dst qIdx edgeTest w n B0 K I
      (crrWalkInit 0 0 0 0 0 0 0 0) cat
    have hph1 := implRAM_phase1 stepMul numVerts src dst qIdx edgeTest w n (2 ^ K) B0 K I
      (crrWalkInit 0 0 0 0 0 0 0 0) cat
    have hstep0end : M.runFrom w (start a) cat (K + 1) =
        ((((1, n, 0, 2 ^ K), (B0, K, I)), crrWalkInit 0 0 0 0 0 0 0 0), cat) := by
      rw [CatalyticRAM.runFrom_succ]
      have h0 : M.runFrom w (start a) cat K =
          ((((0, n, K, 2 ^ K), (B0, K, I)), crrWalkInit 0 0 0 0 0 0 0 0), cat) := hph0 K le_rfl
      rw [h0, CatalyticRAM.step_of_not_halted _ _ (by simp [M, implRAM])]
      simp [M, implRAM]
    have hstep1end : M.runFrom w (((1, n, 0, 2 ^ K), (B0, K, I)),
        crrWalkInit 0 0 0 0 0 0 0 0) cat (I + 1) =
        ((((2, n, 0, k'), (B, K, I)), cw0), cat) := by
      rw [CatalyticRAM.runFrom_succ, hph1 I le_rfl,
        CatalyticRAM.step_of_not_halted _ _ (by simp [M, implRAM])]
      have hr_eq : natClog2 nv = r := natClog2_eq nv
      simp only [M, implRAM, show (1 : ℕ) ≠ 2 by decide, false_and, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by decide, lt_irrefl, Function.update_eq_self]
      change ((((2, n, 0, k'), (B, K, I)),
        crrWalkInit nv s t nv k' (natClog2 nv) blk N), cat) = _
      rw [hr_eq]
    set Tprep := (K + 1) + (I + 1)
    have hrunPrep : M.runFrom w (start a) cat Tprep = ((((2, n, 0, k'), (B, K, I)), cw0), cat) := by
      rw [show Tprep = (K + 1) + (I + 1) from rfl, M.runFrom_add, hstep0end, hstep1end]
    let adj : Fin nv → Fin nv → Bool :=
      fun u v => edgeTest (((n, B), (u.val, v.val)), w[qIdx ((n, B), u.val)]?)
    let edge : ℕ → ℕ → Bool :=
      fun u v => edgeTest (((n, B), (u, v)), w[qIdx ((n, B), u)]?) ||
        (decide (u = t) && decide (v = t))
    have hedge : ∀ (u v : ℕ) (hu : u < nv) (hv : v < nv),
        edge u v = withTargetLoop adj ⟨t, ht⟩ ⟨u, hu⟩ ⟨v, hv⟩ := by
      intro u v hu hv
      dsimp only [edge, adj]
      rw [withTargetLoop_apply]
      have hu' : decide (u = t) = decide ((⟨u, hu⟩ : Fin nv) = ⟨t, ht⟩) :=
        decide_eq_decide.mpr (by simp [Fin.ext_iff])
      have hv' : decide (v = t) = decide ((⟨v, hv⟩ : Fin nv) = ⟨t, ht⟩) :=
        decide_eq_decide.mpr (by simp [Fin.ext_iff])
      rw [hu', hv']
    have hx : walkCount (withTargetLoop adj ⟨t, ht⟩) nv ⟨s, hs⟩ ⟨t, ht⟩ < 2 ^ N :=
      walkCount_lt_two_pow_bits (withTargetLoop adj ⟨t, ht⟩) nv ⟨s, hs⟩ ⟨t, ht⟩
    obtain ⟨Tcw, hcwD0, hcwPre0, hcwBnd0, hcwCat0, _, hcwAny0⟩ :=
      crrWalk_correct (withTargetLoop adj ⟨t, ht⟩) edge hedge hnv1 hs ht hnv1 hk'1 le_rfl
        (by dsimp only [N]; omega) hx cat
    have hcwD : crrWalkDone (crrWalkRun edge cw0 cat Tcw).1 = true := hcwD0
    have hcwPre : ∀ i < Tcw, crrWalkDone (crrWalkRun edge cw0 cat i).1 = false ∧
        crrWalkCatIdx (crrWalkRun edge cw0 cat i).1 < Bmax := hcwPre0
    have hcwBnd : ∀ i ≤ Tcw,
        CRRWalkBounded Wmax capMax r k' (crrWalkRun edge cw0 cat i).1 := hcwBnd0
    have hcwCat : (crrWalkRun edge cw0 cat Tcw).2 = cat := hcwCat0
    have hcwAny : crrWalkAnyOne (crrWalkRun edge cw0 cat Tcw).1 =
        decide (0 < walkCount (withTargetLoop adj ⟨t, ht⟩) nv ⟨s, hs⟩ ⟨t, ht⟩) := hcwAny0
    have hsim2 : ∀ i ≤ Tcw,
        M.runFrom w (((2, n, 0, k'), (B, K, I)), cw0) cat i =
        ((((2, n, 0, k'), (B, K, I)), (crrWalkRun edge cw0 cat i).1),
          (crrWalkRun edge cw0 cat i).2) := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [CatalyticRAM.runFrom_succ, ih (by omega)]
        have hnh := (hcwPre i (by omega)).1
        rw [crrWalkRun_succ,
          CatalyticRAM.step_of_not_halted _ _ (by simp [M, implRAM, hnh]),
          crrWalkStepCfg_of_not_done edge hnh]
        simp only [M, implRAM, hnh, Bool.not_false, and_self, ↓reduceIte,
          show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
        rfl
    -- Size bounds.
    obtain ⟨hWlog, hcaplog, _⟩ := crrWalk_bounds (le_refl nv) hk'1 hk'le
    have hWlog' : Nat.log2 Wmax + 1 ≤ 45 * (Nat.log2 nv + 1) := hWlog
    have hcaplog' : Nat.log2 capMax + 1 ≤ 1200 * (Nat.log2 nv + 1) := hcaplog
    have hS1 : 1 ≤ S_reg n := by omega
    have hn_len : (encNat n).length ≤ S_reg n := (length_encNat_le_log2 le_rfl).trans hlogn
    have hB_len : (encNat B).length ≤ S_reg n := (length_encNat_le_log2 le_rfl).trans hlogB
    have hK_len : (encNat K).length ≤ S_reg n :=
      (length_encNat_le_log2 le_rfl).trans (by have := Nat.log2_le_self K; omega)
    have hI_len : (encNat I).length ≤ S_reg n := (length_encNat_le_log2 le_rfl).trans hlogI
    have h2K_len : (encNat (2 ^ K)).length ≤ S_reg n := by
      have h1 := length_encNat_le_log2 (le_refl (2 ^ K))
      have h2 : Nat.log2 (2 ^ K) = K := by rw [Nat.log2_eq_log_two, Nat.log_pow one_lt_two]
      omega
    have hW_len : (encNat Wmax).length ≤ 45 * S_reg n :=
      (length_encNat_le_log2 le_rfl).trans (by omega)
    have hcap_len : (encNat capMax).length ≤ 1200 * S_reg n :=
      (length_encNat_le_log2 le_rfl).trans (by omega)
    have hsz_prep : ∀ (ph cnt kcur Bcur : ℕ), ph ≤ 1 → cnt ≤ max K I → kcur ≤ 2 ^ K → Bcur ≤ B →
        (encImplState (((ph, n, cnt, kcur), (Bcur, K, I)),
          crrWalkInit 0 0 0 0 0 0 0 0)).length ≤ 500000000 * S_big a := by
      intro ph cnt kcur Bcur hph hcnt hkcur hBcur
      have h0 := length_encImplState_le ph n cnt kcur Bcur K I (crrWalkInit 0 0 0 0 0 0 0 0)
      have h1 : (encNat ph).length ≤ 2 := (length_encNat_mono hph).trans (by decide)
      have hcnt_len : (encNat cnt).length ≤ S_reg n := by
        rcases le_total K I with hKI | hIK
        · exact (length_encNat_mono (hcnt.trans (by rw [max_eq_right hKI]))).trans hI_len
        · exact (length_encNat_mono (hcnt.trans (by rw [max_eq_left hIK]))).trans hK_len
      have hk_l := (length_encNat_mono hkcur).trans h2K_len
      have hB_l := (length_encNat_mono hBcur).trans hB_len
      have hcw0_l := length_encCRRWalkInit_zero
      change _ ≤ 500000000 * (64 * S_reg n)
      omega
    refine ⟨Tprep + Tcw, ?_, ?_, ?_, ?_, ?_⟩
    · rw [M.runFrom_add, hrunPrep, hsim2 Tcw le_rfl]
      simp [M, implRAM, hcwD]
    · intro i hi
      by_cases hi1 : i < Tprep
      · have hzero : M.halted (M.runFrom w (start a) cat i).1 = false ∧
            M.catIdx (M.runFrom w (start a) cat i).1 = 0 := by
          by_cases c0 : i < K + 1
          · rw [hph0 i (by omega)]; simp [M, implRAM]
          · rw [show i = (K + 1) + (i - (K + 1)) by omega, M.runFrom_add, hstep0end,
              hph1 (i - (K + 1)) (by omega)]
            simp [M, implRAM]
        exact ⟨hzero.1, hzero.2.symm ▸ hBpos⟩
      · rw [show i = Tprep + (i - Tprep) by omega, M.runFrom_add, hrunPrep,
          hsim2 (i - Tprep) (by omega)]
        obtain ⟨h1, h2⟩ := hcwPre (i - Tprep) (by omega)
        exact ⟨by simp [M, implRAM, h1], by simpa [M, implRAM, h1, cap] using h2⟩
    · intro i hi
      by_cases hi1 : i < Tprep
      · by_cases c0 : i < K + 1
        · rw [hph0 i (by omega)]
          have hB0le : B0 ≤ B := Nat.le_mul_of_pos_left B0 (pow_pos hstepMul I)
          exact hsz_prep 0 i (2 ^ i) B0 (by omega) (le_max_of_le_left (by omega))
            (Nat.pow_le_pow_right (by decide) (by omega)) hB0le
        · rw [show i = (K + 1) + (i - (K + 1)) by omega, M.runFrom_add, hstep0end,
            hph1 (i - (K + 1)) (by omega)]
          have hBle : stepMul ^ (i - (K + 1)) * B0 ≤ B :=
            Nat.mul_le_mul_right B0 (Nat.pow_le_pow_right hstepMul (by omega))
          exact hsz_prep 1 (i - (K + 1)) (2 ^ K) (stepMul ^ (i - (K + 1)) * B0) (by omega)
            (le_max_of_le_right (by omega)) le_rfl hBle
      · rw [show i = Tprep + (i - Tprep) by omega, M.runFrom_add, hrunPrep,
          hsim2 (i - Tprep) (by omega)]
        dsimp only
        have h0 := length_encImplState_le 2 n 0 k' B K I (crrWalkRun edge cw0 cat (i - Tprep)).1
        have hcwLen := length_encCRRWalkState_of_bounded (hcwBnd (i - Tprep) (by omega))
        have hk'_len : (encNat k').length ≤ K + 1 := by
          have h1 : k' ≤ 2 ^ K := min_le_left _ _
          have h2 := length_encNat_mono h1
          have h3 := length_encNat_le_log2 (le_refl (2 ^ K))
          have h4 : Nat.log2 (2 ^ K) = K := by rw [Nat.log2_eq_log_two, Nat.log_pow one_lt_two]
          omega
        have hk'_S : (encNat k').length ≤ S_reg n := hk'_len.trans hKS
        have hr_le : r ≤ Nat.log2 nv + 1 := clog2_le_log2_succ nv
        have hrk : r * ((encNat k').length + 8) ≤ 9 * S_reg n := by
          calc r * ((encNat k').length + 8)
              ≤ (Nat.log2 nv + 1) * (K + 9) := Nat.mul_le_mul hr_le (by omega)
            _ ≤ (Nat.log2 nv + 1) * (9 * (K + 1)) := Nat.mul_le_mul_left _ (by omega)
            _ = 9 * ((Nat.log2 nv + 1) * (K + 1)) := by ring
            _ ≤ 9 * S_reg n := Nat.mul_le_mul_left 9 hnvKS
        have hj : 1024 * r * ((encNat k').length + 8) =
            1024 * (r * ((encNat k').length + 8)) := by ring
        have h2len : (encNat 2).length = 2 := by decide
        have h0len : (encNat 0).length = 0 := by decide
        change _ ≤ 500000000 * (64 * S_reg n)
        omega
    · rw [M.runFrom_add, hrunPrep, hsim2 Tcw le_rfl]
      exact hcwCat
    · rw [CatalyticRAM.outputFrom_eq_flatten_append]
      have hnil : ((List.range (Tprep + Tcw)).map fun j =>
          let cfg := M.runFrom w (start a) cat j
          if M.halted cfg.1 then []
          else M.emit (cfg.1, w[M.query cfg.1]?, cfg.2 (M.catIdx cfg.1 : ℤ))).flatten = [] := by
        rw [List.flatten_eq_nil_iff]
        intro l hl
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
        simp [M, implRAM]
      rw [hnil, List.nil_append, M.runFrom_add, hrunPrep, hsim2 Tcw le_rfl]
      dsimp only [M, implRAM]
      rw [hcwAny]
      change [decide (0 < walkCount (withTargetLoop adj ⟨t, ht⟩) nv ⟨s, hs⟩ ⟨t, ht⟩)] =
        [MultiTapeTM.indicator A a]
      congr 1
      let inst : STCONInstance := ⟨nv, adj, ⟨s, hs⟩, ⟨t, ht⟩⟩
      have hinst_mem : a ∈ A ↔ inst ∈ STCON := by
        rw [mem_STCON]
        exact hA_iff
      have hiff : a ∈ A ↔ walkCount (withTargetLoop adj ⟨t, ht⟩) nv ⟨s, hs⟩ ⟨t, ht⟩ ≠ 0 :=
        hinst_mem.trans (mem_STCON_iff_walkCount_withTargetLoop_ne_zero inst (Nat.sub_le nv 1))
      have hind : a ∈ A ↔ MultiTapeTM.indicator A a = true :=
        (MultiTapeTM.indicator_eq_iff (A := A) (g := MultiTapeTM.indicator A)).mp rfl a
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, ← hind, hiff]
      omega
  obtain ⟨t, c, hcomp⟩ := M.computableInCatalyticSpace_of_bounded
    (implRAM_query_inSpace stepMul numVerts src dst qIdx edgeTest hqIdx)
    (implRAM_catIdx_inSpace stepMul numVerts src dst qIdx edgeTest)
    (implRAM_next_inSpace stepMul numVerts src dst qIdx edgeTest hnumVerts hsrc hdst hedgeTest)
    (implRAM_catWrite_inSpace stepMul numVerts src dst qIdx edgeTest)
    (implRAM_emit_inSpace stepMul numVerts src dst qIdx edgeTest)
    (implRAM_halted_inSpace stepMul numVerts src dst qIdx edgeTest)
    (implRAM_finish_inSpace stepMul numVerts src dst qIdx edgeTest)
    S_big cap hinit hlog hlogCap hexec
  refine ⟨c * 64, 0, 1, 0, t, hcomp.mono (fun _ => le_rfl)
    (fun a => by dsimp only [S_big]; rw [Nat.add_zero, mul_assoc]) (fun a => ?_)⟩
  obtain ⟨hnv1, _, _, _, _, _, _, _, _, _, hcapB, hcap1⟩ := hspec a
  set n := (enc a).length
  set B := stepMul ^ (remBFn n) * initB n
  set nv := numVerts (n, B)
  set k' := min (2 ^ remKFn n) nv
  have hk'1 : 1 ≤ k' := le_min Nat.one_le_two_pow hnv1
  have hk'le : k' ≤ nv := min_le_right _ _
  obtain ⟨_, _, hB⟩ := crrWalk_bounds (le_refl nv) hk'1 hk'le
  rw [one_mul, Nat.add_zero]
  exact max_le (hB.trans hcapB) hcap1

/-! ### Part 2: Exact `O(2^S)` Configuration-Graph Form (Corollary 1.2) -/

/-- An implicit configuration-graph family of size `O(2^{S(n)})` deciding a problem `A` under
encoding `enc`: for each input `a` of length `n = (enc a).length`, the graph is parameterized by
`(n, 2 ^ S n)` with vertex count `1 ≤ numVerts (n, 2 ^ S n) ≤ sizeConst · 2 ^ S n`, start and
target vertices `< numVerts (n, 2 ^ S n)`, and a linear-space local edge predicate querying at
most one input bit per edge test (`qIdx`). -/
structure ImplicitConfigGraphFamily {α : Type} (enc : α ↪ List Bool) (A : Set α)
    (S : ℕ → ℕ) where
  /-- Number of vertices as a function of `(n, 2 ^ S n)`. -/
  numVerts : ℕ × ℕ → ℕ
  /-- Start vertex index `< numVerts (n, 2 ^ S n)`. -/
  src : ℕ × ℕ → ℕ
  /-- Target vertex index `< numVerts (n, 2 ^ S n)`. -/
  dst : ℕ × ℕ → ℕ
  /-- Input bit position queried for edges out of `u`. -/
  qIdx : (ℕ × ℕ) × ℕ → ℕ
  /-- Local edge test given `(((n, 2 ^ S n), (u, v)), inpBit)`. -/
  edgeTest : ((ℕ × ℕ) × (ℕ × ℕ)) × Option Bool → Bool
  /-- Constant factor in the `O(2^{S(n)})` configuration-graph size bound. -/
  sizeConst : ℕ
  hsizeConst_pos : 1 ≤ sizeConst
  hnumVerts_inSpace : ComputableInSpace numVerts (encPair encNat encNat) encNat
    fun p => (encPair encNat encNat p).length
  hsrc_inSpace : ComputableInSpace src (encPair encNat encNat) encNat
    fun p => (encPair encNat encNat p).length
  hdst_inSpace : ComputableInSpace dst (encPair encNat encNat) encNat
    fun p => (encPair encNat encNat p).length
  hqIdx_inSpace : ComputableInSpace qIdx (encPair (encPair encNat encNat) encNat) encNat
    fun p => (encPair (encPair encNat encNat) encNat p).length
  hedgeTest_inSpace : ComputableInSpace edgeTest
    (encPair (encPair (encPair encNat encNat) (encPair encNat encNat)) (encOption encBool)) encBool
    fun p => (encPair (encPair (encPair encNat encNat) (encPair encNat encNat))
      (encOption encBool) p).length
  hnumVerts_pos : ∀ n, 1 ≤ numVerts (n, 2 ^ S n)
  hnumVerts_le : ∀ n, numVerts (n, 2 ^ S n) ≤ sizeConst * 2 ^ S n
  hsrc_lt : ∀ n, src (n, 2 ^ S n) < numVerts (n, 2 ^ S n)
  hdst_lt : ∀ n, dst (n, 2 ^ S n) < numVerts (n, 2 ^ S n)
  hdecides : ∀ a : α,
    let n := (enc a).length
    let B := 2 ^ S n
    let nv := numVerts (n, B)
    a ∈ A ↔ Relation.ReflTransGen
      (fun u v : Fin nv =>
        edgeTest (((n, B), (u.val, v.val)), (enc a)[qIdx ((n, B), u.val)]?) = true)
      ⟨src (n, B), hsrc_lt n⟩ ⟨dst (n, B), hdst_lt n⟩

/-- Helper: dividing `nv ≤ C * 2 ^ E` by `min (2 ^ K) nv` when `K ≤ E` gives at most
`C * 2 ^ (E - K)` (and `nv / min (2 ^ K) nv + 1 ≤ (C + 1) * 2 ^ (E - K)`). -/
private theorem div_min_two_pow_le {nv C E K : ℕ} (hC : 1 ≤ C) (hKE : K ≤ E)
    (hnv : nv ≤ C * 2 ^ E) :
    nv / min (2 ^ K) nv + 1 ≤ (C + 1) * 2 ^ (E - K) := by
  have hpow : 1 ≤ 2 ^ (E - K) := Nat.one_le_two_pow
  by_cases hle : 2 ^ K ≤ nv
  · rw [min_eq_left hle]
    have hsplit : C * 2 ^ E = 2 ^ K * (C * 2 ^ (E - K)) := by
      rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hKE]
    have hdiv : nv / 2 ^ K ≤ C * 2 ^ (E - K) :=
      (Nat.div_le_iff_le_mul_add_pred (Nat.two_pow_pos K)).mpr (by rw [← hsplit]; omega)
    nlinarith
  · rw [min_eq_right (le_of_not_ge hle)]
    have hdiv : nv / nv ≤ 1 := by
      rcases Nat.eq_zero_or_pos nv with rfl | hpos
      · simp
      · rw [Nat.div_self hpos]
    nlinarith

/-- **Corollary 1.2 (Exact `O(2^S)` Configuration-Graph Form)**: if `A` has an implicit
configuration-graph family of size `O(2^{S(n)})`, then for all space-constructible `S, K` with
`Nat.log2 n ≤ S n` and `1 ≤ K n ≤ S n`,
`A ∈ CSPACE enc (fun n => S n * K n) (fun n => 2 ^ (S n - K n) * (S n) ^ 2)`. -/
theorem corollary_1_2_configGraph_tradeoff {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {S K : ℕ → ℕ}
    (G : ImplicitConfigGraphFamily enc A S)
    (hSlog : ∀ n, Nat.log2 n ≤ S n)
    (hKbounds : ∀ n, 1 ≤ K n ∧ K n ≤ S n)
    (hScomp : ComputableInSpace S encNat encNat S)
    (hKcomp : ComputableInSpace K encNat encNat S) :
    A ∈ CSPACE enc (fun n => S n * K n) (fun n => 2 ^ (S n - K n) * (S n) ^ 2) := by
  set C := G.sizeConst
  have hC1 : 1 ≤ C := G.hsizeConst_pos
  set L := Nat.log2 C + 4
  let S_reg (n : ℕ) : ℕ := 2 * L * (S n * K n)
  let capBound (n : ℕ) : ℕ := 30 * (C + 1) * (2 * L) ^ 2 * (2 ^ (S n - K n) * (S n) ^ 2)
  have hlen_S : ∀ a : α, Nat.log2 (enc a).length + 1 + S (enc a).length ≤ S_reg (enc a).length := by
    intro a
    set n := (enc a).length
    have hlog := hSlog n; have hK := hKbounds n
    have hSK : S n ≤ S n * K n := Nat.le_mul_of_pos_right _ (by omega)
    dsimp only [S_reg, L]; nlinarith
  have hS_a : ComputableInSpace (fun a => S (enc a).length) enc encNat
      (fun a => S_reg (enc a).length) :=
    (hScomp.comp (inputLength_inSpace enc)).mono_le hlen_S
  have hK_a : ComputableInSpace (fun a => K (enc a).length) enc encNat
      (fun a => S_reg (enc a).length) :=
    (hKcomp.comp (inputLength_inSpace enc)).mono_le hlen_S
  have hinit1 : ComputableInSpace (fun _ : α => 1) enc encNat (fun a => S_reg (enc a).length) :=
    bNatConst 1
  have hmem : A ∈ CSPACE enc S_reg capBound :=
    implRAM_decides 2 (by decide) (fun _ => 1) K S G.numVerts G.src G.dst G.qIdx G.edgeTest
      G.hnumVerts_inSpace G.hsrc_inSpace G.hdst_inSpace G.hqIdx_inSpace G.hedgeTest_inSpace
      S_reg capBound hinit1 hK_a hS_a fun a => by
      dsimp only
      set n := (enc a).length
      have hBeq : 2 ^ S n * 1 = 2 ^ S n := mul_one _
      rw [hBeq]
      have hK := hKbounds n; have hlog := hSlog n
      have hS1 : 1 ≤ S n := by omega
      have hSK : S n ≤ S n * K n := Nat.le_mul_of_pos_right _ (by omega)
      have hnv_le : G.numVerts (n, 2 ^ S n) ≤ C * 2 ^ S n := G.hnumVerts_le n
      have hlog_nv : Nat.log2 (G.numVerts (n, 2 ^ S n)) + 1 ≤ L * S n := by
        have h1 : Nat.log2 (G.numVerts (n, 2 ^ S n)) ≤ Nat.log2 (C * 2 ^ S n) := log2_mono hnv_le
        have h2 := log2_mul_le C (2 ^ S n)
        have h3 : Nat.log2 (2 ^ S n) = S n := by rw [Nat.log2_eq_log_two, Nat.log_pow one_lt_two]
        dsimp only [L]; nlinarith
      have hlog_B : Nat.log2 (2 ^ S n) + 1 ≤ S_reg n := by
        have h3 : Nat.log2 (2 ^ S n) = S n := by rw [Nat.log2_eq_log_two, Nat.log_pow one_lt_two]
        dsimp only [S_reg, L]; nlinarith
      have hnvKS : (Nat.log2 (G.numVerts (n, 2 ^ S n)) + 1) * (K n + 1) ≤ S_reg n := by
        have hK2 : K n + 1 ≤ 2 * K n := by omega
        calc (Nat.log2 (G.numVerts (n, 2 ^ S n)) + 1) * (K n + 1)
            ≤ (L * S n) * (2 * K n) := Nat.mul_le_mul hlog_nv hK2
          _ = 2 * L * (S n * K n) := by ring
      have hdiv := div_min_two_pow_le hC1 hK.2 hnv_le
      have hclog : Nat.clog 2 (G.numVerts (n, 2 ^ S n)) + 2 ≤ 2 * L * S n := by
        have := clog2_le_log2_succ (G.numVerts (n, 2 ^ S n))
        dsimp only [L] at hlog_nv ⊢; nlinarith
      have hcapB : 30 * (G.numVerts (n, 2 ^ S n) / min (2 ^ K n) (G.numVerts (n, 2 ^ S n)) + 1) *
          (Nat.clog 2 (G.numVerts (n, 2 ^ S n)) + 2) *
          (Nat.log2 (G.numVerts (n, 2 ^ S n)) + 1) ≤ capBound n := by
        have hlog_nv2 : Nat.log2 (G.numVerts (n, 2 ^ S n)) + 1 ≤ 2 * L * S n := by
          dsimp only [L] at hlog_nv ⊢; nlinarith
        calc 30 * (G.numVerts (n, 2 ^ S n) / min (2 ^ K n) (G.numVerts (n, 2 ^ S n)) + 1) *
              (Nat.clog 2 (G.numVerts (n, 2 ^ S n)) + 2) *
              (Nat.log2 (G.numVerts (n, 2 ^ S n)) + 1)
            ≤ 30 * ((C + 1) * 2 ^ (S n - K n)) * (2 * L * S n) * (2 * L * S n) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 30 hdiv) hclog) hlog_nv2
          _ = 30 * (C + 1) * (2 * L) ^ 2 * (2 ^ (S n - K n) * (S n) ^ 2) := by ring
      refine ⟨G.hnumVerts_pos n, G.hsrc_lt n, G.hdst_lt n, G.hdecides a, ?_, ?_, hlog_B, ?_, ?_,
        hnvKS, hcapB, ?_⟩
      · dsimp only [S_reg, L]; nlinarith
      · dsimp only [S_reg, L] at hlog_nv ⊢; nlinarith
      · dsimp only [S_reg, L]; nlinarith
      · have := Nat.log2_le_self (S n); dsimp only [S_reg, L]; nlinarith
      · dsimp only [capBound, L]
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by positivity))
          (Nat.mul_pos Nat.one_le_two_pow (by positivity))
  exact CSPACE_mono_of_le_mul_add (Cs := 2 * L) (Cc := 30 * (C + 1) * (2 * L) ^ 2)
    (fun n => by dsimp only [S_reg]; omega) (fun n => by dsimp only [capBound]; omega) hmem

/-! ### Part 3: Direct `Cslib.Complexity.NSPACE` Form (Corollary 1.2) -/

/-- Exact equivalence between reachability of the added sink `vertexBound B` in the finite
`Fin (vertexBound B + 1)` graph and reachability of a `bad` vertex in `ConfigurationGraph`. -/
private theorem ntm_sink_reach_iff {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) {B : ℕ} {w : List Bool}
    (hstart : startID ntm B < vertexBound (k := k) B) :
    let nv := vertexBound (k := k) B + 1
    let adj : Fin nv → Fin nv → Bool := fun u v =>
      edgeWithSymbol ntm B w.length u.val v.val w[queryIndex (k := k) B u.val]? ||
        (bad (k := k) (State := State) B w.length u.val && decide (v.val = vertexBound (k := k) B))
    Relation.ReflTransGen (fun u v => adj u v = true)
      ⟨startID ntm B, Nat.lt_succ_of_lt hstart⟩ ⟨vertexBound (k := k) B, Nat.lt_succ_self _⟩ ↔
      ∃ u, Relation.ReflTransGen (Edge ntm B w) (startID ntm B) u ∧
        bad (k := k) (State := State) B w.length u = true := by
  dsimp only
  set nv := vertexBound (k := k) B + 1
  set adj : Fin nv → Fin nv → Bool := fun u v =>
    edgeWithSymbol ntm B w.length u.val v.val w[queryIndex (k := k) B u.val]? ||
      (bad (k := k) (State := State) B w.length u.val && decide (v.val = vertexBound (k := k) B))
  constructor
  · intro h
    have key : ∀ x : Fin nv,
        Relation.ReflTransGen (fun u v => adj u v = true)
          ⟨startID ntm B, Nat.lt_succ_of_lt hstart⟩ x →
        (∃ u, Relation.ReflTransGen (Edge ntm B w) (startID ntm B) u ∧
          bad (k := k) (State := State) B w.length u = true) ∨
        (Relation.ReflTransGen (Edge ntm B w) (startID ntm B) x.val ∧
          x.val ≠ vertexBound (k := k) B) := by
      intro x hx
      induction hx with
      | refl => exact Or.inr ⟨.refl, ne_of_lt hstart⟩
      | @tail a b _ hab ih =>
        rcases ih with ih | ⟨hr, _⟩
        · exact Or.inl ih
        · simp only [adj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab
          rcases hab with he | ⟨hb, _⟩
          · refine Or.inr ⟨hr.tail he, ne_of_lt (lt_vertexBound_of_edgeWithSymbol he).2⟩
          · exact Or.inl ⟨a.val, hr, hb⟩
    rcases key ⟨vertexBound (k := k) B, Nat.lt_succ_self _⟩ h with h | ⟨_, hne⟩
    · exact h
    · exact absurd rfl hne
  · rintro ⟨u, hu, hb⟩
    have key : ∀ x, Relation.ReflTransGen (Edge ntm B w) (startID ntm B) x →
        ∃ hx : x < nv, Relation.ReflTransGen (fun a b => adj a b = true)
          ⟨startID ntm B, Nat.lt_succ_of_lt hstart⟩ ⟨x, hx⟩ := by
      intro x hx
      induction hx with
      | refl => exact ⟨Nat.lt_succ_of_lt hstart, .refl⟩
      | @tail a b _ hab ih =>
        obtain ⟨ha, hra⟩ := ih
        have hlt := lt_vertexBound_of_edgeWithSymbol hab
        refine ⟨Nat.lt_succ_of_lt hlt.2, hra.tail ?_⟩
        simp only [adj, Bool.or_eq_true]
        exact Or.inl hab
    obtain ⟨hu_lt, hru⟩ := key u hu
    refine hru.tail ?_
    simp only [adj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact Or.inr ⟨hb, trivial⟩

/-- **Corollary 1.2 (Direct `Cslib.Complexity.NSPACE` Form)**: for every problem
`A ∈ Cslib.Complexity.NSPACE enc S` and all space-constructible `S, K` with
`Nat.log2 n ≤ S n` and `1 ≤ K n ≤ S n`, there exists an explicit machine-dependent constant
`D ≥ 1` such that
`A ∈ CSPACE enc (fun n => S n * K n) (fun n => 2 ^ (D * S n - K n) * (S n) ^ 2)`. -/
theorem corollary_1_2_NSPACE_subset_CSPACE {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {S K : ℕ → ℕ}
    (hA : A ∈ Cslib.Complexity.NSPACE enc S)
    (hSlog : ∀ n, Nat.log2 n ≤ S n)
    (hKbounds : ∀ n, 1 ≤ K n ∧ K n ≤ S n)
    (hScomp : ComputableInSpace S encNat encNat S)
    (hKcomp : ComputableInSpace K encNat encNat S) :
    ∃ D : ℕ, 1 ≤ D ∧
      A ∈ CSPACE enc (fun n => S n * K n) (fun n => 2 ^ (D * S n - K n) * (S n) ^ 2) := by
  obtain ⟨kTape, State, hfin, ntm, c₁, c₂, hdec⟩ := hA
  have : Fintype State := Fintype.ofFinite State
  set M := 8 * c₁ + 8 * c₂ + Fintype.card (Option State) + 7
  set D := Fintype.card (Register kTape) * M + 1
  have hD1 : 1 ≤ D := by dsimp only [D]; omega
  refine ⟨D, hD1, ?_⟩
  let initB (n : ℕ) : ℕ := startRadix State n
  let itersB (n : ℕ) : ℕ := 4 * (c₁ * S n + c₂) + 1
  let numVerts : ℕ × ℕ → ℕ := fun p => vertexBound (k := kTape) p.2 + 1
  let src : ℕ × ℕ → ℕ := fun p => startID ntm p.2
  let dst : ℕ × ℕ → ℕ := fun p => vertexBound (k := kTape) p.2
  let qIdx : (ℕ × ℕ) × ℕ → ℕ := fun p => queryIndex (k := kTape) p.1.2 p.2
  let edgeTest : ((ℕ × ℕ) × (ℕ × ℕ)) × Option Bool → Bool := fun p =>
    edgeWithSymbol ntm p.1.1.2 p.1.1.1 p.1.2.1 p.1.2.2 p.2 ||
      (bad (k := kTape) (State := State) p.1.1.2 p.1.1.1 p.1.2.1 &&
        decide (p.1.2.2 = vertexBound (k := kTape) p.1.1.2))
  have hnumVerts_sp : ComputableInSpace numVerts (encPair encNat encNat) encNat
      fun p => (encPair encNat encNat p).length :=
    budget_natSucc (vertexBound_budget (k := kTape) (snd encNat encNat))
  have hsrc_sp : ComputableInSpace src (encPair encNat encNat) encNat
      fun p => (encPair encNat encNat p).length :=
    startID_budget ntm (snd encNat encNat)
  have hdst_sp : ComputableInSpace dst (encPair encNat encNat) encNat
      fun p => (encPair encNat encNat p).length :=
    vertexBound_budget (k := kTape) (snd encNat encNat)
  have hqIdx_sp : ComputableInSpace qIdx (encPair (encPair encNat encNat) encNat) encNat
      fun p => (encPair (encPair encNat encNat) encNat p).length :=
    queryIndex_budget (k := kTape)
      (snd' (fst (encPair encNat encNat) encNat)) (snd (encPair encNat encNat) encNat)
  have hedgeTest_sp : ComputableInSpace edgeTest
      (encPair (encPair (encPair encNat encNat) (encPair encNat encNat)) (encOption encBool))
      encBool
      fun p => (encPair (encPair (encPair encNat encNat) (encPair encNat encNat))
        (encOption encBool) p).length := by
    have h1 := fst (encPair (encPair encNat encNat) (encPair encNat encNat)) (encOption encBool)
    have hinp := snd (encPair (encPair encNat encNat) (encPair encNat encNat)) (encOption encBool)
    have hnB := fst' h1; have huv := snd' h1
    have hn := fst' hnB; have hB := snd' hnB
    have hu := fst' huv; have hv := snd' huv
    exact budget_finite (encC := encBool) (fun p : Bool × Bool × Bool => p.1 || (p.2.1 && p.2.2))
      (budget_prod (edgeWithSymbol_budget ntm hB hn hu hv hinp)
        (budget_prod (bad_budget (k := kTape) (State := State) hB hn hu)
          (budget_natEq hv (vertexBound_budget (k := kTape) hB))))
  set L := D + 4
  let S_reg (n : ℕ) : ℕ := 2 * L * (S n * K n)
  let capBound (n : ℕ) : ℕ := 60 * (2 * L) ^ 2 * (2 ^ (D * S n - K n) * (S n) ^ 2)
  have hlen_S : ∀ a : α, Nat.log2 (enc a).length + 1 + S (enc a).length ≤ S_reg (enc a).length := by
    intro a
    set n := (enc a).length
    have hlog := hSlog n; have hK := hKbounds n
    have hS1 : 1 ≤ S n := by omega
    have hSK : S n ≤ S n * K n := Nat.le_mul_of_pos_right _ (by omega)
    dsimp only [S_reg, L]; nlinarith
  have hS_a : ComputableInSpace (fun a => S (enc a).length) enc encNat
      (fun a => S_reg (enc a).length) :=
    (hScomp.comp (inputLength_inSpace enc)).mono_le hlen_S
  have hK_a : ComputableInSpace (fun a => K (enc a).length) enc encNat
      (fun a => S_reg (enc a).length) :=
    (hKcomp.comp (inputLength_inSpace enc)).mono_le hlen_S
  have hn_a : ComputableInSpace (fun a => (enc a).length) enc encNat
      (fun a => S_reg (enc a).length) :=
    (inputLength_inSpace enc).mono_le fun a => by
      have := hlen_S a; omega
  have hinitB_a : ComputableInSpace (fun a => initB (enc a).length) enc encNat
      (fun a => S_reg (enc a).length) :=
    budget_natMul (budget_natAdd hn_a (bNatConst 2))
      (bNatConst (2 ^ (Fintype.card (Option State) + 2)))
  have hitersB_a : ComputableInSpace (fun a => itersB (enc a).length) enc encNat
      (fun a => S_reg (enc a).length) :=
    budget_natAdd (budget_natMul (bNatConst 4)
      (budget_natAdd (budget_natMul (bNatConst c₁) hS_a) (bNatConst c₂))) (bNatConst 1)
  have hmem : A ∈ CSPACE enc S_reg capBound :=
    implRAM_decides 4 (by decide) initB K itersB numVerts src dst qIdx edgeTest
      hnumVerts_sp hsrc_sp hdst_sp hqIdx_sp hedgeTest_sp
      S_reg capBound hinitB_a hK_a hitersB_a fun a => by
      dsimp only
      set w := enc a; set n := w.length
      set j := itersB n
      have hBeq : 4 ^ j * initB n = roundRadix State n j := rfl
      rw [hBeq]
      set B := roundRadix State n j
      have hK := hKbounds n; have hlog := hSlog n
      have hS1 : 1 ≤ S n := by omega
      have hSK : S n ≤ S n * K n := Nat.le_mul_of_pos_right _ (by omega)
      have hstart_lt : startID ntm B < vertexBound (k := kTape) B :=
        startID_lt (card_lt_roundRadix n j)
      have hnv_pos : 1 ≤ vertexBound (k := kTape) B + 1 := Nat.succ_pos _
      have hs_lt : startID ntm B < vertexBound (k := kTape) B + 1 := Nat.lt_succ_of_lt hstart_lt
      have ht_lt : vertexBound (k := kTape) B < vertexBound (k := kTape) B + 1 := Nat.lt_succ_self _
      have hA_iff : a ∈ A ↔ Relation.ReflTransGen
          (fun u v : Fin (vertexBound (k := kTape) B + 1) =>
            edgeTest (((n, B), (u.val, v.val)), w[qIdx ((n, B), u.val)]?) = true)
          ⟨startID ntm B, hs_lt⟩ ⟨vertexBound (k := kTape) B, ht_lt⟩ := by
        obtain ⟨hruns, hacc⟩ := hdec.1 a
        have hfit : ∀ v, Relation.ReflTransGen ntm.ViewStep (ntm.initView w) v →
            Fits B (registers v) := fun _ hv =>
          fits_roundRadix_of_runsInSpace hruns le_rfl hv
        rw [hacc, accepts_iff_reachable_bad hfit]
        exact (ntm_sink_reach_iff ntm hstart_lt).symm
      -- Bound `vertexWidth`, `nv`, and `B` by `2 ^ (D * S n)`.
      have hlin : 2 * j + Nat.log2 n + Fintype.card (Option State) + 4 ≤ M * S n := by
        dsimp only [j, itersB, M]; nlinarith
      have hvw : vertexWidth kTape B ≤ D * S n := by
        have h1 := vertexWidth_roundRadix_le kTape State n j
        have h2 : Fintype.card (Register kTape) *
            (2 * j + Nat.log2 n + Fintype.card (Option State) + 4) ≤
            Fintype.card (Register kTape) * (M * S n) := Nat.mul_le_mul_left _ hlin
        dsimp only [D]; nlinarith
      have hnv_le : vertexBound (k := kTape) B + 1 ≤ 2 ^ (D * S n) := by
        have h1 : vertexBound (k := kTape) B < 2 ^ vertexWidth kTape B :=
          vertexBound_lt_two_pow_vertexWidth kTape B
        have h2 : 2 ^ vertexWidth kTape B ≤ 2 ^ (D * S n) :=
          Nat.pow_le_pow_right (by decide) hvw
        omega
      have hB_le : B ≤ 2 ^ (D * S n) := by
        have h1 : B ≤ 2 ^ (2 * j + Nat.log2 n + Fintype.card (Option State) + 4) :=
          roundRadix_le_two_pow n j
        have hcard : 1 ≤ Fintype.card (Register kTape) :=
          Fintype.card_pos_iff.mpr ⟨.inputPos⟩
        have hle_exp : 2 * j + Nat.log2 n + Fintype.card (Option State) + 4 ≤ D * S n := by
          dsimp only [D]; nlinarith
        exact h1.trans (Nat.pow_le_pow_right (by decide) hle_exp)
      have hlog_nv : Nat.log2 (vertexBound (k := kTape) B + 1) + 1 ≤ L * S n := by
        have h1 : Nat.log2 (vertexBound (k := kTape) B + 1) ≤ Nat.log2 (2 ^ (D * S n)) :=
          log2_mono hnv_le
        have h2 : Nat.log2 (2 ^ (D * S n)) = D * S n := by
          rw [Nat.log2_eq_log_two, Nat.log_pow one_lt_two]
        dsimp only [L]; nlinarith
      have hlog_B : Nat.log2 B + 1 ≤ S_reg n := by
        have h1 : Nat.log2 B ≤ Nat.log2 (2 ^ (D * S n)) := log2_mono hB_le
        have h2 : Nat.log2 (2 ^ (D * S n)) = D * S n := by
          rw [Nat.log2_eq_log_two, Nat.log_pow one_lt_two]
        dsimp only [S_reg, L]; nlinarith
      have hlog_j : Nat.log2 j + 1 ≤ S_reg n := by
        have h1 : Nat.log2 j ≤ j := Nat.log2_le_self j
        have h2 : j ≤ M * S n := by dsimp only [j, itersB, M]; nlinarith
        have hcard : 1 ≤ Fintype.card (Register kTape) :=
          Fintype.card_pos_iff.mpr ⟨.inputPos⟩
        have hMD : M ≤ D := by
          have : M ≤ Fintype.card (Register kTape) * M := Nat.le_mul_of_pos_left M hcard
          dsimp only [D]; omega
        have h3 : M * S n ≤ D * S n := Nat.mul_le_mul_right (S n) hMD
        have h4 : D * S n + 1 ≤ (D + 4) * S n := by nlinarith
        have h5 : (D + 4) * S n ≤ 2 * (D + 4) * (S n * K n) := by
          calc (D + 4) * S n ≤ (D + 4) * (S n * K n) := Nat.mul_le_mul_left _ hSK
            _ ≤ 2 * ((D + 4) * (S n * K n)) := Nat.le_mul_of_pos_left _ (by decide)
            _ = 2 * (D + 4) * (S n * K n) := by ring
        dsimp only [S_reg, L]; omega
      have hnvKS : (Nat.log2 (vertexBound (k := kTape) B + 1) + 1) * (K n + 1) ≤ S_reg n := by
        have hK2 : K n + 1 ≤ 2 * K n := by omega
        calc (Nat.log2 (vertexBound (k := kTape) B + 1) + 1) * (K n + 1)
            ≤ (L * S n) * (2 * K n) := Nat.mul_le_mul hlog_nv hK2
          _ = 2 * L * (S n * K n) := by ring
      have hK_DS : K n ≤ D * S n := hK.2.trans (Nat.le_mul_of_pos_left (S n) hD1)
      have hdiv := div_min_two_pow_le (nv := vertexBound (k := kTape) B + 1) (C := 1)
        (E := D * S n) le_rfl hK_DS (by rw [one_mul]; exact hnv_le)
      have hLSn_ge2 : 2 ≤ L * S n := by
        have hL2 : 2 ≤ L := by dsimp only [L]; omega
        calc 2 = 2 * 1 := by ring
          _ ≤ L * S n := Nat.mul_le_mul hL2 hS1
      have hclog : Nat.clog 2 (vertexBound (k := kTape) B + 1) + 2 ≤ 2 * L * S n := by
        have hcl := clog2_le_log2_succ (vertexBound (k := kTape) B + 1)
        have h2L : 2 * L * S n = 2 * (L * S n) := by ring
        omega
      have hcapB : 30 * ((vertexBound (k := kTape) B + 1) /
            min (2 ^ K n) (vertexBound (k := kTape) B + 1) + 1) *
          (Nat.clog 2 (vertexBound (k := kTape) B + 1) + 2) *
          (Nat.log2 (vertexBound (k := kTape) B + 1) + 1) ≤ capBound n := by
        have hlog_nv2 : Nat.log2 (vertexBound (k := kTape) B + 1) + 1 ≤ 2 * L * S n := by
          have h2L : 2 * L * S n = 2 * (L * S n) := by ring
          omega
        calc 30 * ((vertexBound (k := kTape) B + 1) /
              min (2 ^ K n) (vertexBound (k := kTape) B + 1) + 1) *
            (Nat.clog 2 (vertexBound (k := kTape) B + 1) + 2) *
            (Nat.log2 (vertexBound (k := kTape) B + 1) + 1)
            ≤ 30 * ((1 + 1) * 2 ^ (D * S n - K n)) * (2 * L * S n) * (2 * L * S n) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 30 hdiv) hclog) hlog_nv2
          _ = 60 * (2 * L) ^ 2 * (2 ^ (D * S n - K n) * (S n) ^ 2) := by ring
      have hLSn_Sreg : L * S n ≤ S_reg n := by
        calc L * S n ≤ L * (S n * K n) := Nat.mul_le_mul_left L hSK
          _ ≤ 2 * (L * (S n * K n)) := Nat.le_mul_of_pos_left _ (by decide)
          _ = S_reg n := by dsimp only [S_reg]; ring
      have hSn_Sreg : 2 * S n ≤ S_reg n := by
        have h2L : 2 ≤ L := by dsimp only [L]; omega
        calc 2 * S n ≤ L * S n := Nat.mul_le_mul_right (S n) h2L
          _ ≤ S_reg n := hLSn_Sreg
      refine ⟨hnv_pos, hs_lt, ht_lt, hA_iff, by omega, hlog_nv.trans hLSn_Sreg, hlog_B, by omega,
        hlog_j, hnvKS, hcapB, ?_⟩
      dsimp only [capBound, L]
      exact Nat.mul_pos (Nat.mul_pos (by decide) (by positivity))
        (Nat.mul_pos Nat.one_le_two_pow (by positivity))
  exact CSPACE_mono_of_le_mul_add (Cs := 2 * L) (Cc := 60 * (2 * L) ^ 2)
    (fun n => by dsimp only [S_reg]; omega) (fun n => by dsimp only [capBound]; omega) hmem

/-! ### Part 4: Concrete Non-Degenerate Joint Non-Vacuity Witnesses -/

private def exampleHeadQM : QueryMachine (ℕ × Bool) where
  init := (0, false)
  query _ := 0
  next p := if p.1.1 = 0 then (1, p.2 == some true) else p.1
  emit _ := []
  halted st := decide (st.1 = 1)
  finish st := [st.2]

private theorem exampleHead_mem_NSPACE :
    ({w : List Bool | w[0]? = some true} : Set (List Bool)) ∈
      Cslib.Complexity.NSPACE encBits (fun n => Nat.log2 n + 2) := by
  let f : List Bool → Bool := fun w => w[0]? == some true
  have hq : ComputableInSpace exampleHeadQM.query (encPair encNat encBool) encNat
      fun st => (encPair encNat encBool st).length := bNatConst 0
  have hnx : ComputableInSpace exampleHeadQM.next
      (QueryMachine.encStateRead (encPair encNat encBool)) (encPair encNat encBool)
      fun p => (QueryMachine.encStateRead (encPair encNat encBool) p).length := by
    have hst := fst (encPair encNat encBool) (encOption encBool)
    have hinp := snd (encPair encNat encBool) (encOption encBool)
    have hisT := budget_finite (encC := encBool) (fun o : Option Bool => o == some true) hinp
    refine (budget_ite (budget_natEq (fst' hst) (bNatConst 0))
      (budget_prod (bNatConst 1) hisT) hst).of_enc_eq fun p => ?_
    simp [exampleHeadQM]
  have hem : ComputableInSpace exampleHeadQM.emit
      (QueryMachine.encStateRead (encPair encNat encBool)) encBits
      fun p => (QueryMachine.encStateRead (encPair encNat encBool) p).length :=
    budget_const (encB := encBits) []
  have hh : ComputableInSpace exampleHeadQM.halted (encPair encNat encBool) encBool
      fun st => (encPair encNat encBool st).length :=
    budget_natEq (fst' (inSpace_id (encPair encNat encBool))) (bNatConst 1)
  have hfin : ComputableInSpace exampleHeadQM.finish (encPair encNat encBool) encBits
      fun st => (encPair encNat encBool st).length :=
    computableInSpace_encBool_to_encBits (snd' (inSpace_id (encPair encNat encBool)))
  obtain ⟨t, c, hct⟩ := exampleHeadQM.computableInSpace (α := List Bool) (β := Bool)
    (enc := encBits) (encOut := encBool) (encS := encPair encNat encBool) hq hnx hem hh hfin
    (f := f) (fun _ => 1)
    (fun w => by simp [exampleHeadQM, QueryMachine.run, QueryMachine.step])
    (fun w t ht => by cases t with | zero => rfl | succ _ => omega)
    (fun _ => rfl)
    (fun w => Nat.log2 w.length + 2)
    (fun w => by change Nat.log2 w.length + 1 ≤ Nat.log2 w.length + 2; omega)
    ⟨20, fun w t ht => by
      cases t with
      | zero =>
        change (encPair encNat encBool (0, false)).length ≤ _
        have : (encPair encNat encBool (0, false)).length ≤ 20 := by decide
        omega
      | succ t =>
        have ht0 : t = 0 := by omega
        subst ht0
        change (encPair encNat encBool (1, w[0]? == some true)).length ≤ _
        cases w[0]? == some true
        · have : (encPair encNat encBool (1, false)).length ≤ 20 := by decide
          omega
        · have : (encPair encNat encBool (1, true)).length ≤ 20 := by decide
          omega⟩
  obtain ⟨k, State, hfinS, ntm, hdec⟩ := hct.exists_decidesInSpace
    (A := {w : List Bool | w[0]? = some true}) (fun w => by simp [f])
  exact ⟨k, State, hfinS, ntm, c, 0, hdec.mono fun _ => by simp⟩

/-- Non-degenerate language `{w : List Bool | w[0]? = some true}` witnessing all hypotheses of
both forms of Corollary 1.2 simultaneously with `S(n) = Nat.log2 n + 2` and
`K(n) = max 1 ((Nat.log2 n + 2) / 2)`. -/
theorem example_corollary_1_2_nonvacuous :
    let A : Set (List Bool) := {w | w[0]? = some true}
    let S : ℕ → ℕ := fun n => Nat.log2 n + 2
    let K : ℕ → ℕ := fun n => max 1 (S n / 2)
    ([true, false] ∈ A ∧ [false, true] ∉ A) ∧
    Nonempty (ImplicitConfigGraphFamily encBits A S) ∧
    A ∈ Cslib.Complexity.NSPACE encBits S ∧
    (∀ n, Nat.log2 n ≤ S n) ∧
    (∀ n, 1 ≤ K n ∧ K n ≤ S n) ∧
    ComputableInSpace S encNat encNat S ∧
    ComputableInSpace K encNat encNat S := by
  dsimp only
  set A : Set (List Bool) := {w | w[0]? = some true}
  set S : ℕ → ℕ := fun n => Nat.log2 n + 2
  set K : ℕ → ℕ := fun n => max 1 (S n / 2)
  have hS_sp : ComputableInSpace S encNat encNat S := by
    have h1 := budget_natAdd natLog2_inSpace (bNatConst 2)
    exact h1.mono_le fun n => by
      have := length_encNat_le_log2 (le_refl n)
      dsimp only [S]; omega
  have hK_sp : ComputableInSpace K encNat encNat S := by
    have hhalf := budget_natDiv hS_sp (bNatConst 2)
    have hmax := budget_ite (budget_natLt hhalf (bNatConst 1)) (bNatConst 1) hhalf
    refine hmax.of_enc_eq fun n => ?_
    by_cases h : S n / 2 < 1
    · simp [K, h, Nat.max_eq_left (by omega : S n / 2 ≤ 1)]
    · simp [K, h, Nat.max_eq_right (by omega : 1 ≤ S n / 2)]
  have hG : ImplicitConfigGraphFamily encBits A S :=
    { numVerts := fun _ => 3
      src := fun _ => 0
      dst := fun _ => 2
      qIdx := fun _ => 0
      edgeTest := fun p =>
        (decide (p.1.2.1 = 0) && decide (p.1.2.2 = 1) && (p.2 == some true)) ||
        (decide (p.1.2.1 = 1) && decide (p.1.2.2 = 2))
      sizeConst := 3
      hsizeConst_pos := by decide
      hnumVerts_inSpace := bNatConst 3
      hsrc_inSpace := bNatConst 0
      hdst_inSpace := bNatConst 2
      hqIdx_inSpace := bNatConst 0
      hedgeTest_inSpace := by
        have h1 := fst (encPair (encPair encNat encNat) (encPair encNat encNat)) (encOption encBool)
        have hinp := snd (encPair (encPair encNat encNat) (encPair encNat encNat))
          (encOption encBool)
        have huv := snd' h1
        have hu := fst' huv; have hv := snd' huv
        have hisT := budget_finite (encC := encBool) (fun o : Option Bool => o == some true) hinp
        exact budget_finite (encC := encBool)
          (fun p : (Bool × Bool × Bool) × (Bool × Bool) =>
            (p.1.1 && p.1.2.1 && p.1.2.2) || (p.2.1 && p.2.2))
          (budget_prod
            (budget_prod (budget_natEq hu (bNatConst 0))
              (budget_prod (budget_natEq hv (bNatConst 1)) hisT))
            (budget_prod (budget_natEq hu (bNatConst 1)) (budget_natEq hv (bNatConst 2))))
      hnumVerts_pos := fun _ => by decide
      hnumVerts_le := fun n => by
        have h1 : 1 ≤ 2 ^ S n := Nat.one_le_two_pow; omega
      hsrc_lt := fun _ => by decide
      hdst_lt := fun _ => by decide
      hdecides := fun w => by
        constructor
        · intro hw
          have hw' : w[0]? = some true := hw
          have h01 : ((decide ((0 : ℕ) = 0) && decide ((1 : ℕ) = 1) &&
              ((encBits w)[0]? == some true)) ||
              (decide ((0 : ℕ) = 1) && decide ((1 : ℕ) = 2))) = true := by
            simp [encBits, hw']
          have h12 : ((decide ((1 : ℕ) = 0) && decide ((2 : ℕ) = 1) &&
              ((encBits w)[0]? == some true)) ||
              (decide ((1 : ℕ) = 1) && decide ((2 : ℕ) = 2))) = true := by
            simp
          exact Relation.ReflTransGen.head (b := ⟨1, by decide⟩) h01
            (Relation.ReflTransGen.single h12)
        · intro hr
          have hkey : ∀ x : Fin 3,
              Relation.ReflTransGen
                (fun u v : Fin 3 =>
                  ((decide (u.val = 0) && decide (v.val = 1) &&
                      ((encBits w)[0]? == some true)) ||
                    (decide (u.val = 1) && decide (v.val = 2))) = true)
                ⟨0, by decide⟩ x → x.val = 0 ∨ w[0]? = some true := by
            intro x hx
            induction hx with
            | refl => exact Or.inl rfl
            | @tail a b _ hab ih =>
              rcases ih with ha0 | hw
              · have h1 : (decide ((0 : ℕ) = 0) && decide (b.val = 1) &&
                    (w[0]? == some true) ||
                    decide ((0 : ℕ) = 1) && decide (b.val = 2)) = true := by
                  simpa [ha0, encBits] using hab
                simp only [decide_true, Bool.true_and, show (0 : ℕ) ≠ 1 by decide, decide_false,
                  Bool.false_and, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at h1
                exact Or.inr h1.2
              · exact Or.inr hw
          rcases hkey ⟨2, by decide⟩ hr with h02 | hw
          · simp at h02
          · exact hw }
  exact ⟨⟨by decide, by decide⟩, ⟨hG⟩, exampleHead_mem_NSPACE,
    fun n => by omega,
    fun n => by omega,
    hS_sp, hK_sp⟩

end Papers.arxiv_2602_21088
