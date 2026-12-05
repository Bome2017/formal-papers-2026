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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Catalytic Modular Walk Counting (Claims 2.3 and 3.3)

Compiles `Alg2ModState` (Algorithm 2) through `CatalyticRAM.computableInCatalyticSpace_of_bounded`
on canonical `Cslib.Complexity.STCONInstance` graphs to prove:

* **Claim 3.3 (`claim_3_3_alg2_cspace`, `claim_3_3_alg2_poly_modulus`)**: computing
  `N_ℓ(s, t) mod q` in regular space `O(log ℓ · log k + log n + log q)` and catalytic space
  `O((n / k) · log ℓ · log q)` (and `O((n / k) · log² n)` for polynomial moduli `q`).
* **Claim 2.3 (`claim_2_3_alg1_cspace`, `claim_2_3_alg1_poly_modulus`)**: the `k = 1`
  specialization (Algorithm 1), computing `N_ℓ(s, t) mod q` in `O(log n)` regular space and
  `O(n · log² n)` catalytic space.

## Main definitions

* `Papers.arxiv_2602_21088.STCONModQuery`, `encSTCONModQuery`.

## Main results

* `Papers.arxiv_2602_21088.claim_3_3_alg2_cspace`,
  `Papers.arxiv_2602_21088.claim_3_3_alg2_poly_modulus`.
* `Papers.arxiv_2602_21088.claim_2_3_alg1_cspace`,
  `Papers.arxiv_2602_21088.claim_2_3_alg1_poly_modulus`.
-/

public section

namespace Papers.arxiv_2602_21088

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.Complexity

/-! ### Part 1: Modular Walk-Counting Query Structure and Encoding -/

/-- A modular walk-counting query `(G, ℓ, k, q)` with `1 ≤ ℓ ≤ n`, `1 ≤ k ≤ n`, `2 ≤ q`. -/
@[ext] structure STCONModQuery where
  /-- Underlying directed `st`-connectivity instance `(n, adj, s, t)`. -/
  graph : STCONInstance
  /-- Walk length `ℓ ∈ [n]`. -/
  len : ℕ
  /-- Partition trade-off parameter `k ∈ [n]`. -/
  param : ℕ
  /-- Modulus `q ≥ 2`. -/
  modulus : ℕ
  hlen_pos : 1 ≤ len
  hlen_le : len ≤ graph.n
  hparam_pos : 1 ≤ param
  hparam_le : param ≤ graph.n
  hmodulus : 2 ≤ modulus

/-- Canonical binary encoding of `STCONModQuery`: framed binary `(ℓ, k, q)` followed by
`encSTCON Q.graph`. -/
@[expose] def encSTCONModQuery : STCONModQuery ↪ List Bool where
  toFun Q := encPair encNat (encPair encNat (encPair encNat encSTCON))
    (Q.len, Q.param, Q.modulus, Q.graph)
  inj' a b h := by
    have h' := (encPair encNat (encPair encNat (encPair encNat encSTCON))).injective h
    rcases Prod.mk.inj h' with ⟨hℓ, h1⟩
    rcases Prod.mk.inj h1 with ⟨hk, h2⟩
    rcases Prod.mk.inj h2 with ⟨hq, hg⟩
    exact STCONModQuery.ext hg hℓ hk hq

/-! ### Part 2: `STCONModRAM` Definition and `ComputableInSpace` Transitions -/

private abbrev STCONModState :=
  (((ℕ × ℕ × ℕ × ℕ) × Bool) × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) × Alg2ModState

private def encSTCONModState : STCONModState ↪ List Bool :=
  encPair (encPair (encPair encNat4 encBool) encNat6) encAlg2ModState

private theorem length_encSTCONModState_le (ph pos v p2 : ℕ) (fl : Bool)
    (a1 a2 a3 a4 a5 a6 : ℕ) (alg : Alg2ModState) :
    (encSTCONModState ((((ph, pos, v, p2), fl), (a1, a2, a3, a4, a5, a6)), alg)).length ≤
      64 * ((encNat ph).length + (encNat pos).length + (encNat v).length + (encNat p2).length +
        (encNat a1).length + (encNat a2).length + (encNat a3).length + (encNat a4).length +
        (encNat a5).length + (encNat a6).length) +
      (encAlg2ModState alg).length + 128 := by
  change (encPair (encPair (encPair encNat4 encBool) encNat6) encAlg2ModState _).length ≤ _
  enc_len

private def stconModInit : STCONModState :=
  ((((0, 0, 0, 1), false), (0, 0, 0, 0, 0, 0)), alg2ModInit 0 0 0 0 0 0 0 0 0)

private def stconModRAM : CatalyticRAM STCONModState where
  init := stconModInit
  query st :=
    let phase := st.1.1.1.1
    let pos := st.1.1.1.2.1
    let n := st.1.2.2.2.2.1
    if phase = 6 then pos + (alg2ModEdgeQuery st.2).1 * n + (alg2ModEdgeQuery st.2).2
    else pos
  catIdx st := if st.1.1.1.1 = 6 then alg2ModCatIdx st.2 else 0
  catWrite p := if p.1.1.1.1.1 = 6 then alg2ModCatWrite p.1.2 p.2.2 else p.2.2
  emit _ := []
  halted st := decide (st.1.1.1.1 = 6) && alg2ModDone st.2
  finish st := encNat (alg2ModOut st.2)
  next p :=
    let st := p.1
    let inp := p.2.1
    let cb := p.2.2
    let phase := st.1.1.1.1
    let pos := st.1.1.1.2.1
    let val := st.1.1.1.2.2.1
    let pow2 := st.1.1.1.2.2.2
    let flag := st.1.1.2
    let ℓ := st.1.2.1
    let k := st.1.2.2.1
    let q := st.1.2.2.2.1
    let n := st.1.2.2.2.2.1
    let s := st.1.2.2.2.2.2.1
    let t := st.1.2.2.2.2.2.2
    let alg := st.2
    if phase < 3 then
      if flag then
        let val' := if inp.getD false then val + pow2 else val
        ((((phase, pos + 1, val', 2 * pow2), false), (ℓ, k, q, n, s, t)), alg)
      else if inp == some true then
        ((((phase, pos + 1, val, pow2), true), (ℓ, k, q, n, s, t)), alg)
      else if phase = 0 then
        ((((1, pos + 1, 0, 1), false), (val, k, q, n, s, t)), alg)
      else if phase = 1 then
        ((((2, pos + 1, 0, 1), false), (ℓ, val, q, n, s, t)), alg)
      else
        ((((3, pos + 1, 0, 1), false), (ℓ, k, val, n, s, t)), alg)
    else if phase = 3 then
      if inp == some true then
        ((((3, pos + 1, 0, 1), false), (ℓ, k, q, n + 1, s, t)), alg)
      else
        ((((4, pos + 1, 0, 1), false), (ℓ, k, q, n, s, t)), alg)
    else if phase = 4 then
      if inp == some true then
        ((((4, pos + 1, 0, 1), false), (ℓ, k, q, n, s + 1, t)), alg)
      else
        ((((5, pos + 1, 0, 1), false), (ℓ, k, q, n, s, t)), alg)
    else if phase = 5 then
      if inp == some true then
        ((((5, pos + 1, 0, 1), false), (ℓ, k, q, n, s, t + 1)), alg)
      else
        let r := natClog2 ℓ
        let blk := (n + k - 1) / k
        let B := powClog q ((r + 2) * blk)
        ((((6, pos + 1, 0, 1), false), (ℓ, k, q, n, s, t)), alg2ModInit n s t ℓ k q r blk B)
    else
      ((((phase, pos, val, pow2), flag), (ℓ, k, q, n, s, t)), alg2ModStep alg (inp.getD false) cb)

private theorem stconModRAM_query_inSpace :
    ComputableInSpace stconModRAM.query encSTCONModState encNat
      fun st => (encSTCONModState st).length := by
  have hid := inSpace_id encSTCONModState
  have hphase := fst' (fst' (fst' (fst' hid)))
  have hpos := fst' (snd' (fst' (fst' (fst' hid))))
  have hn := fst' (snd' (snd' (snd' (snd' (fst' hid)))))
  have halg := snd' hid
  have heq := budget_alg2ModEdgeQuery halg
  refine (budget_ite (budget_natEq hphase (bNatConst 6))
    (budget_natAdd (budget_natAdd hpos (budget_natMul (fst' heq) hn)) (snd' heq))
    hpos).of_enc_eq fun st => ?_
  simp [stconModRAM]

private theorem stconModRAM_catIdx_inSpace :
    ComputableInSpace stconModRAM.catIdx encSTCONModState encNat
      fun st => (encSTCONModState st).length := by
  have hid := inSpace_id encSTCONModState
  have hphase := fst' (fst' (fst' (fst' hid)))
  have halg := snd' hid
  refine (budget_ite (budget_natEq hphase (bNatConst 6))
    (budget_alg2ModCatIdx halg) (bNatConst 0)).of_enc_eq fun st => ?_
  simp [stconModRAM]

private theorem stconModRAM_catWrite_inSpace :
    ComputableInSpace stconModRAM.catWrite
      (CatalyticQueryMachine.encCatStateRead encSTCONModState) encBool
      fun p => (CatalyticQueryMachine.encCatStateRead encSTCONModState p).length := by
  have hst := fst encSTCONModState (encPair (encOption encBool) encBool)
  have hcb := snd' (snd encSTCONModState (encPair (encOption encBool) encBool))
  have hphase := fst' (fst' (fst' (fst' hst)))
  have halg := snd' hst
  refine (budget_ite (budget_natEq hphase (bNatConst 6))
    (budget_alg2ModCatWrite halg hcb) hcb).of_enc_eq fun p => ?_
  simp [stconModRAM]

private theorem stconModRAM_emit_inSpace :
    ComputableInSpace stconModRAM.emit
      (CatalyticQueryMachine.encCatStateRead encSTCONModState) encBits
      fun p => (CatalyticQueryMachine.encCatStateRead encSTCONModState p).length :=
  budget_const (encB := encBits) []

private theorem stconModRAM_halted_inSpace :
    ComputableInSpace stconModRAM.halted encSTCONModState encBool
      fun st => (encSTCONModState st).length := by
  have hid := inSpace_id encSTCONModState
  have hphase := fst' (fst' (fst' (fst' hid)))
  have halg := snd' hid
  have hdone := snd' (snd' (fst' (snd' halg)))
  refine (budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 && p.2)
    (budget_prod (budget_natEq hphase (bNatConst 6)) hdone)).of_enc_eq fun st => ?_
  simp [stconModRAM, alg2ModDone_eq]

private theorem stconModRAM_finish_inSpace :
    ComputableInSpace stconModRAM.finish encSTCONModState encBits
      fun st => (encSTCONModState st).length := by
  have hid := inSpace_id encSTCONModState
  have hout := snd' (snd' (snd' (fst' (fst' (snd' (snd' hid))))))
  exact (computableInSpace_encNat_to_encBits hout).of_enc_eq fun _ => rfl

private theorem stconModRAM_next_inSpace :
    ComputableInSpace stconModRAM.next
      (CatalyticQueryMachine.encCatStateRead encSTCONModState) encSTCONModState
      fun p => (CatalyticQueryMachine.encCatStateRead encSTCONModState p).length := by
  let encIn := CatalyticQueryMachine.encCatStateRead encSTCONModState
  have hst := fst encSTCONModState (encPair (encOption encBool) encBool)
  have hrest := snd encSTCONModState (encPair (encOption encBool) encBool)
  have hinp := fst' hrest
  have hcb := snd' hrest
  have hhd := fst' (fst' hst)
  have h4 := fst' hhd
  have hphase := fst' h4
  have hpos := fst' (snd' h4)
  have hval := fst' (snd' (snd' h4))
  have hpow2 := snd' (snd' (snd' h4))
  have hflag := snd' hhd
  have h6 := snd' (fst' hst)
  have hℓ := fst' h6
  have hk := fst' (snd' h6)
  have hq := fst' (snd' (snd' h6))
  have hn := fst' (snd' (snd' (snd' h6)))
  have hs := fst' (snd' (snd' (snd' (snd' h6))))
  have ht := snd' (snd' (snd' (snd' (snd' h6))))
  have halg := snd' hst
  have heb := budget_finite (encC := encBool) (fun o : Option Bool => o.getD false) hinp
  have hisT := budget_finite (encC := encBool) (fun o : Option Bool => o == some true) hinp
  have hmk : ∀ (c1 c2 c3 c4 : _ → ℕ) (cf : _ → Bool) (cℓ ck cq cn cs ct : _ → ℕ)
      (ca : _ → Alg2ModState),
      ComputableInSpace c1 encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace c2 encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace c3 encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace c4 encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace cf encIn encBool (fun p => (encIn p).length) →
      ComputableInSpace cℓ encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace ck encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace cq encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace cn encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace cs encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace ct encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace ca encIn encAlg2ModState (fun p => (encIn p).length) →
      ComputableInSpace
        (fun p => ((((c1 p, c2 p, c3 p, c4 p), cf p),
          (cℓ p, ck p, cq p, cn p, cs p, ct p)), ca p))
        encIn encSTCONModState (fun p => (encIn p).length) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ i1 i2 i3 i4 if_ iℓ ik iq in_ is_ it_ ia =>
      budget_prod
        (budget_prod
          (budget_prod (budget_prod i1 (budget_prod i2 (budget_prod i3 i4))) if_)
          (budget_prod iℓ (budget_prod ik (budget_prod iq (budget_prod in_
            (budget_prod is_ it_))))))
        ia
  have hpos1 := budget_natSucc hpos
  have hval' := budget_ite heb (budget_natAdd hval hpow2) hval
  have hpow2' := budget_natMul (bNatConst 2) hpow2
  have hb_lt3 := budget_ite hflag
    (hmk _ _ _ _ _ _ _ _ _ _ _ _ hphase hpos1 hval' hpow2' (bBoolConst false)
      hℓ hk hq hn hs ht halg)
    (budget_ite hisT
      (hmk _ _ _ _ _ _ _ _ _ _ _ _ hphase hpos1 hval hpow2 (bBoolConst true)
        hℓ hk hq hn hs ht halg)
      (budget_ite (budget_natEq hphase (bNatConst 0))
        (hmk _ _ _ _ _ _ _ _ _ _ _ _ (bNatConst 1) hpos1 (bNatConst 0) (bNatConst 1)
          (bBoolConst false) hval hk hq hn hs ht halg)
        (budget_ite (budget_natEq hphase (bNatConst 1))
          (hmk _ _ _ _ _ _ _ _ _ _ _ _ (bNatConst 2) hpos1 (bNatConst 0) (bNatConst 1)
            (bBoolConst false) hℓ hval hq hn hs ht halg)
          (hmk _ _ _ _ _ _ _ _ _ _ _ _ (bNatConst 3) hpos1 (bNatConst 0) (bNatConst 1)
            (bBoolConst false) hℓ hk hval hn hs ht halg))))
  have hb3 := budget_ite hisT
    (hmk _ _ _ _ _ _ _ _ _ _ _ _ (bNatConst 3) hpos1 (bNatConst 0) (bNatConst 1)
      (bBoolConst false) hℓ hk hq (budget_natSucc hn) hs ht halg)
    (hmk _ _ _ _ _ _ _ _ _ _ _ _ (bNatConst 4) hpos1 (bNatConst 0) (bNatConst 1)
      (bBoolConst false) hℓ hk hq hn hs ht halg)
  have hb4 := budget_ite hisT
    (hmk _ _ _ _ _ _ _ _ _ _ _ _ (bNatConst 4) hpos1 (bNatConst 0) (bNatConst 1)
      (bBoolConst false) hℓ hk hq hn (budget_natSucc hs) ht halg)
    (hmk _ _ _ _ _ _ _ _ _ _ _ _ (bNatConst 5) hpos1 (bNatConst 0) (bNatConst 1)
      (bBoolConst false) hℓ hk hq hn hs ht halg)
  have hr := budget_natClog2 hℓ
  have hblk := budget_natDiv (budget_natSub (budget_natAdd hn hk) (bNatConst 1)) hk
  have hB := budget_powClog hq (budget_natMul (budget_natAdd hr (bNatConst 2)) hblk)
  have halgInit := budget_alg2ModInit hn hs ht hℓ hk hq hr hblk hB
  have hb5 := budget_ite hisT
    (hmk _ _ _ _ _ _ _ _ _ _ _ _ (bNatConst 5) hpos1 (bNatConst 0) (bNatConst 1)
      (bBoolConst false) hℓ hk hq hn hs (budget_natSucc ht) halg)
    (hmk _ _ _ _ _ _ _ _ _ _ _ _ (bNatConst 6) hpos1 (bNatConst 0) (bNatConst 1)
      (bBoolConst false) hℓ hk hq hn hs ht halgInit)
  have hb6 := hmk _ _ _ _ _ _ _ _ _ _ _ _ hphase hpos hval hpow2 hflag
    hℓ hk hq hn hs ht (budget_alg2ModStep halg heb hcb)
  have hfull := budget_ite (budget_natLt hphase (bNatConst 3)) hb_lt3
    (budget_ite (budget_natEq hphase (bNatConst 3)) hb3
      (budget_ite (budget_natEq hphase (bNatConst 4)) hb4
        (budget_ite (budget_natEq hphase (bNatConst 5)) hb5 hb6)))
  refine hfull.of_enc_eq fun p => ?_
  dsimp only [stconModRAM]
  simp only [decide_eq_true_eq]

/-! ### Part 3: Parsing Simulation Helpers -/

private theorem stconModRAM_readFramed (w : List Bool) (p₀ x phase ℓ k q n s t : ℕ)
    (alg : Alg2ModState) (cat : ℤ → Bool) (hph : phase < 3)
    (hw : ∀ i < (frame (encNat x)).length, w[p₀ + i]? = (frame (encNat x))[i]?) :
    let st0 : STCONModState := ((((phase, p₀, 0, 1), false), (ℓ, k, q, n, s, t)), alg)
    let d := (encNat x).length
    let out6 := if phase = 0 then (x, k, q, n, s, t)
      else if phase = 1 then (ℓ, x, q, n, s, t)
      else (ℓ, k, x, n, s, t)
    (∀ i < 2 * d + 1,
      stconModRAM.halted (stconModRAM.runFrom w st0 cat i).1 = false ∧
      stconModRAM.catIdx (stconModRAM.runFrom w st0 cat i).1 = 0 ∧
      let st := (stconModRAM.runFrom w st0 cat i).1
      st.1.1.1.1 = phase ∧ st.1.1.1.2.1 ≤ p₀ + 2 * d ∧
      st.1.1.1.2.2.1 ≤ x ∧ st.1.1.1.2.2.2 ≤ 2 ^ d ∧
      st.1.2 = (ℓ, k, q, n, s, t) ∧ st.2 = alg) ∧
    stconModRAM.runFrom w st0 cat (2 * d + 1) =
      (((((phase + 1, p₀ + (frame (encNat x)).length, 0, 1), false), out6), alg), cat) := by
  dsimp only
  set d := (encNat x).length
  set st0 : STCONModState := ((((phase, p₀, 0, 1), false), (ℓ, k, q, n, s, t)), alg)
  have hbits : ∀ j ≤ d,
      stconModRAM.runFrom w st0 cat (2 * j) =
        (((((phase, p₀ + 2 * j, x % 2 ^ j, 2 ^ j), false), (ℓ, k, q, n, s, t)), alg), cat) := by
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
      have hstep1 : stconModRAM.runFrom w st0 cat (2 * j + 1) =
          (((((phase, p₀ + 2 * j + 1, x % 2 ^ j, 2 ^ j), true),
            (ℓ, k, q, n, s, t)), alg), cat) := by
        rw [CatalyticRAM.runFrom_succ, ih (by omega),
          CatalyticRAM.step_of_not_halted _ _ (by simp [stconModRAM, show phase ≠ 6 by omega])]
        simp only [stconModRAM, show phase ≠ 6 by omega, Bool.false_eq_true, ↓reduceIte, hph,
          heven, beq_self_eq_true, Function.update_eq_self]
      have hval_next : (if (encNat x)[j] = true then x % 2 ^ j + 2 ^ j else x % 2 ^ j) =
          x % 2 ^ (j + 1) := by
        have hp1 := prefixVal_encNat x j (by omega)
        have hp2 := prefixVal_encNat x (j + 1) hj
        rw [Finset.sum_range_succ, hp1, List.getElem?_eq_getElem hjlt, Option.getD_some] at hp2
        cases hbj : (encNat x)[j]
        · simp only [hbj, Bool.false_eq_true, ↓reduceIte, add_zero] at hp2 ⊢; exact hp2
        · simp only [hbj, ↓reduceIte] at hp2 ⊢; exact hp2
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, CatalyticRAM.runFrom_succ, hstep1,
        CatalyticRAM.step_of_not_halted _ _ (by simp [stconModRAM, show phase ≠ 6 by omega])]
      simp only [stconModRAM, show phase ≠ 6 by omega, ↓reduceIte, hph,
        show p₀ + 2 * j + 1 = p₀ + (2 * j + 1) by omega, hodd, Option.getD_some, hval_next,
        Function.update_eq_self]
      refine Prod.ext (Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext (by dsimp only; omega)
        (Prod.ext rfl (pow_succ' 2 j).symm))) rfl) rfl) rfl) rfl
  refine ⟨fun i hi => ?_, ?_⟩
  · rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
    · have hj : j ≤ d := by omega
      rw [hbits j hj]
      exact ⟨by simp [stconModRAM, show phase ≠ 6 by omega],
        by simp [stconModRAM, show phase ≠ 6 by omega],
        rfl, by dsimp only; omega, Nat.mod_le _ _, Nat.pow_le_pow_right (by decide) hj, rfl, rfl⟩
    · have hjlt : j < d := by omega
      have hlenf : (frame (encNat x)).length = 2 * d + 1 := length_frame _
      have heven : w[p₀ + 2 * j]? = some true := by
        rw [hw (2 * j) (by omega), frame_getElem?_even (encNat x) j hjlt]
      have hstep1 : stconModRAM.runFrom w st0 cat (2 * j + 1) =
          (((((phase, p₀ + 2 * j + 1, x % 2 ^ j, 2 ^ j), true),
            (ℓ, k, q, n, s, t)), alg), cat) := by
        rw [CatalyticRAM.runFrom_succ, hbits j (by omega),
          CatalyticRAM.step_of_not_halted _ _ (by simp [stconModRAM, show phase ≠ 6 by omega])]
        simp only [stconModRAM, show phase ≠ 6 by omega, Bool.false_eq_true, ↓reduceIte, hph,
          heven, beq_self_eq_true, Function.update_eq_self]
      rw [hstep1]
      exact ⟨by simp [stconModRAM, show phase ≠ 6 by omega],
        by simp [stconModRAM, show phase ≠ 6 by omega],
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
      CatalyticRAM.step_of_not_halted _ _ (by simp [stconModRAM, show phase ≠ 6 by omega])]
    simp only [stconModRAM, show phase ≠ 6 by omega, Bool.false_eq_true, ↓reduceIte, hph, hend,
      hmodx, Function.update_eq_self, hlenf]
    rcases (by omega : phase = 0 ∨ phase = 1 ∨ phase = 2) with rfl | rfl | rfl <;>
      simp [Nat.add_assoc]

private theorem stconModRAM_readUnary (w : List Bool) (p₀ u phase ℓ k q n s t : ℕ)
    (alg : Alg2ModState) (cat : ℤ → Bool) (hph : phase = 3 ∨ phase = 4 ∨ phase = 5)
    (h0 : (phase = 3 → n = 0) ∧ (phase = 4 → s = 0) ∧ (phase = 5 → t = 0))
    (hw : ∀ i ≤ u, w[p₀ + i]? = some (decide (i < u))) :
    let st0 : STCONModState := ((((phase, p₀, 0, 1), false), (ℓ, k, q, n, s, t)), alg)
    ∀ i ≤ u,
      let cfg := stconModRAM.runFrom w st0 cat i
      stconModRAM.halted cfg.1 = false ∧ stconModRAM.catIdx cfg.1 = 0 ∧
      cfg.1 = ((((phase, p₀ + i, 0, 1), false),
        if phase = 3 then (ℓ, k, q, i, s, t)
        else if phase = 4 then (ℓ, k, q, n, i, t) else (ℓ, k, q, n, s, i)), alg) ∧
      cfg.2 = cat := by
  dsimp only
  set st0 : STCONModState := ((((phase, p₀, 0, 1), false), (ℓ, k, q, n, s, t)), alg)
  intro i hi
  induction i with
  | zero =>
    rcases hph with rfl | rfl | rfl <;> simp [st0, stconModRAM, h0]
  | succ i ih =>
    obtain ⟨_, _, hst, hcat⟩ := ih (by omega)
    have hbit : w[p₀ + i]? = some true := by simpa [show i < u by omega] using hw i (by omega)
    have hcfg : stconModRAM.runFrom w st0 cat i =
        (((((phase, p₀ + i, 0, 1), false),
          if phase = 3 then (ℓ, k, q, i, s, t)
          else if phase = 4 then (ℓ, k, q, n, i, t) else (ℓ, k, q, n, s, i)), alg), cat) :=
      Prod.ext hst hcat
    rw [CatalyticRAM.runFrom_succ, hcfg]
    rcases hph with rfl | rfl | rfl <;>
      (rw [CatalyticRAM.step_of_not_halted _ _ (by simp [stconModRAM])];
       simp [stconModRAM, hbit, Nat.add_assoc])

/-! ### Part 4: Claims 3.3 and 2.3 -/

/-- **Claim 3.3 (General Modulus)**: For every `Q : STCONModQuery` (`G` of size `n`, `1 ≤ ℓ ≤ n`,
`1 ≤ k ≤ n`, `q ≥ 2`), Algorithm 2 computes `N_ℓ(s, t) mod q` catalytically in regular workspace
`O(Nat.clog 2 ℓ · (Nat.log2 k + 1) + Nat.log2 n + Nat.log2 q + 1)` and catalytic space
`O(((n / k) + 1) · (Nat.clog 2 ℓ + 2) · (Nat.log2 q + 1))`. -/
theorem claim_3_3_alg2_cspace :
    ∃ t c₁ c₂, ComputableInCatalyticTimeAndSpace
      (fun Q : STCONModQuery => walkCount Q.graph.adj Q.len Q.graph.s Q.graph.t % Q.modulus)
      encSTCONModQuery encNat t
      (fun Q => c₁ * (Nat.clog 2 Q.len * (Nat.log2 Q.param + 1) +
        Nat.log2 Q.graph.n + Nat.log2 Q.modulus + 1))
      (fun Q => c₂ * (((Q.graph.n / Q.param) + 1) * (Nat.clog 2 Q.len + 2) *
        (Nat.log2 Q.modulus + 1))) := by
  let S (Q : STCONModQuery) : ℕ :=
    16 * (Nat.clog 2 Q.len * (Nat.log2 Q.param + 1) +
      Nat.log2 Q.graph.n + Nat.log2 Q.modulus + 1)
  let cap (Q : STCONModQuery) : ℕ :=
    baseQBits Q.modulus ((Nat.clog 2 Q.len + 2) * blockLen Q.graph.n Q.param)
  have hinit : ComputableInSpace (fun _ : STCONModQuery => stconModInit)
      encSTCONModQuery encSTCONModState S := budget_const stconModInit
  have hlog : ∀ Q : STCONModQuery, Nat.log2 (encSTCONModQuery Q).length + 1 ≤ S Q := by
    intro Q
    have hlen : (encSTCONModQuery Q).length ≤ 16 * (Q.graph.n + Q.modulus + 1) ^ 2 := by
      have h1 := length_encNat_le_log2 (le_refl Q.len)
      have h2 := length_encNat_le_log2 (le_refl Q.param)
      have h3 := length_encNat_le_log2 (le_refl Q.modulus)
      have h4 : (encSTCON Q.graph).length =
          Q.graph.n + Q.graph.s + Q.graph.t + 3 + Q.graph.n * Q.graph.n := Q.graph.length_encode
      have hs := Q.graph.s.isLt; have ht := Q.graph.t.isLt
      have hl1 : Nat.log2 Q.len ≤ Q.graph.n := (Nat.log2_le_self _).trans Q.hlen_le
      have hl2 : Nat.log2 Q.param ≤ Q.graph.n := (Nat.log2_le_self _).trans Q.hparam_le
      have hl3 : Nat.log2 Q.modulus ≤ Q.modulus := Nat.log2_le_self _
      change (encPair encNat (encPair encNat (encPair encNat encSTCON))
        (Q.len, Q.param, Q.modulus, Q.graph)).length ≤ _
      simp only [length_encPair]
      nlinarith
    have hlog1 : Nat.log2 (encSTCONModQuery Q).length ≤
        Nat.log2 (16 * (Q.graph.n + Q.modulus + 1) ^ 2) := log2_mono hlen
    have hlog2 := log2_mul_le 16 ((Q.graph.n + Q.modulus + 1) ^ 2)
    have hlog3 := log2_pow_le (Q.graph.n + Q.modulus + 1) 2
    have hlog4 := log2_add_le_max (Q.graph.n + Q.modulus) 1
    have hlog5 := log2_add_le_max Q.graph.n Q.modulus
    have h16 : Nat.log2 16 = 4 := by decide
    have h1 : Nat.log2 1 = 0 := by decide
    dsimp only [S]; omega
  have hlogCap : ∀ Q : STCONModQuery, Nat.log2 (cap Q) + 1 ≤ S Q := by
    intro Q
    obtain ⟨hW, _, _⟩ := alg2Mod_bounds Q.hlen_le Q.hparam_pos Q.hparam_le (q := Q.modulus)
    have hcapW : cap Q ≤ max (max Q.graph.n Q.len)
        (max Q.param (max (Nat.clog 2 Q.len + 2) (max Q.modulus (cap Q)))) :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right le_rfl)))
    have hle : Nat.log2 (cap Q) ≤ _ := log2_mono hcapW
    dsimp only [S, cap] at hle ⊢; omega
  have hexec : ∀ (Q : STCONModQuery) (cat : ℤ → Bool), ∃ T,
      stconModRAM.halted (stconModRAM.runFrom (encSTCONModQuery Q) stconModInit cat T).1 = true ∧
      (∀ i < T, stconModRAM.halted
          (stconModRAM.runFrom (encSTCONModQuery Q) stconModInit cat i).1 = false ∧
        stconModRAM.catIdx
          (stconModRAM.runFrom (encSTCONModQuery Q) stconModInit cat i).1 < cap Q) ∧
      (∀ i ≤ T, (encSTCONModState
          (stconModRAM.runFrom (encSTCONModQuery Q) stconModInit cat i).1).length ≤
          50000000 * S Q) ∧
      (stconModRAM.runFrom (encSTCONModQuery Q) stconModInit cat T).2 = cat ∧
      stconModRAM.outputFrom (encSTCONModQuery Q) stconModInit cat T =
        encNat (walkCount Q.graph.adj Q.len Q.graph.s Q.graph.t % Q.modulus) := by
    intro Q cat
    set I := Q.graph
    set n := I.n; set s := I.s.val; set t := I.t.val
    set ℓ := Q.len; set k := Q.param; set q := Q.modulus
    set r := Nat.clog 2 ℓ; set blk := blockLen n k; set m := (r + 2) * blk
    set B := baseQBits q m
    set w := encSTCONModQuery Q
    set fℓ := frame (encNat ℓ); set fk := frame (encNat k); set fq := frame (encNat q)
    have hw_eq : w = fℓ ++ (fk ++ (fq ++ I.encode)) := rfl
    have hBpos : 0 < B := baseQBits_pos Q.hmodulus (by
      have := blockLen_pos I.n_pos Q.hparam_pos; dsimp only [m]; nlinarith)
    -- Phase 0, 1, 2: read framed `ℓ`, `k`, `q`.
    have hph0 := stconModRAM_readFramed w 0 ℓ 0 0 0 0 0 0 0
      (alg2ModInit 0 0 0 0 0 0 0 0 0) cat (by omega) (fun i hi => by
        rw [hw_eq, Nat.zero_add, List.getElem?_append_left hi])
    set T0 := 2 * (encNat ℓ).length + 1
    have hph1 := stconModRAM_readFramed w fℓ.length k 1 ℓ 0 0 0 0 0
      (alg2ModInit 0 0 0 0 0 0 0 0 0) cat (by omega) (fun i hi => by
        rw [hw_eq, List.getElem?_append_right (by omega : fℓ.length ≤ fℓ.length + i),
          Nat.add_sub_cancel_left, List.getElem?_append_left hi])
    set T1 := 2 * (encNat k).length + 1
    have hph2 := stconModRAM_readFramed w (fℓ.length + fk.length) q 2 ℓ k 0 0 0 0
      (alg2ModInit 0 0 0 0 0 0 0 0 0) cat (by omega) (fun i hi => by
        rw [hw_eq, List.getElem?_append_right (by omega),
          show fℓ.length + fk.length + i - fℓ.length = fk.length + i by omega,
          List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          List.getElem?_append_left hi])
    set T2 := 2 * (encNat q).length + 1
    set off := fℓ.length + fk.length + fq.length
    have hw_off : ∀ j, w[off + j]? = I.encode[j]? := by
      intro j
      rw [hw_eq, List.getElem?_append_right (by omega),
        show off + j - fℓ.length = fk.length + (fq.length + j) by omega,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    -- Phase 3, 4, 5: read unary `n`, `s`, `t`.
    have hph3 := stconModRAM_readUnary w off n 3 ℓ k q 0 0 0
      (alg2ModInit 0 0 0 0 0 0 0 0 0) cat (Or.inl rfl) ⟨fun _ => rfl, by omega, by omega⟩
      (fun i hi => by rw [hw_off]; exact I.getElem?_encode_n hi)
    have hph4 := stconModRAM_readUnary w (off + n + 1) s 4 ℓ k q n 0 0
      (alg2ModInit 0 0 0 0 0 0 0 0 0) cat (Or.inr (Or.inl rfl)) ⟨by omega, fun _ => rfl, by omega⟩
      (fun i hi => by
        rw [show off + n + 1 + i = off + (n + 1 + i) by omega, hw_off]
        exact I.getElem?_encode_s hi)
    have hph5 := stconModRAM_readUnary w (off + n + 1 + s + 1) t 5 ℓ k q n s 0
      (alg2ModInit 0 0 0 0 0 0 0 0 0) cat (Or.inr (Or.inr rfl)) ⟨by omega, by omega, fun _ => rfl⟩
      (fun i hi => by
        rw [show off + n + 1 + s + 1 + i = off + (n + 1 + s + 1 + i) by omega, hw_off]
        exact I.getElem?_encode_t hi)
    have hrun0 : stconModRAM.runFrom w stconModInit cat T0 =
        (((((1, fℓ.length, 0, 1), false), (ℓ, 0, 0, 0, 0, 0)),
          alg2ModInit 0 0 0 0 0 0 0 0 0), cat) := by
      have h := hph0.2
      simp only [Nat.zero_add, ↓reduceIte] at h
      exact h
    have hrun01 : stconModRAM.runFrom w stconModInit cat (T0 + T1) =
        (((((2, fℓ.length + fk.length, 0, 1), false), (ℓ, k, 0, 0, 0, 0)),
          alg2ModInit 0 0 0 0 0 0 0 0 0), cat) := by
      rw [stconModRAM.runFrom_add, hrun0]
      have h := hph1.2
      simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at h
      exact h
    have hrun012 : stconModRAM.runFrom w stconModInit cat (T0 + T1 + T2) =
        (((((3, off, 0, 1), false), (ℓ, k, q, 0, 0, 0)), alg2ModInit 0 0 0 0 0 0 0 0 0), cat) := by
      rw [stconModRAM.runFrom_add, hrun01]
      have h := hph2.2
      simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at h
      exact h
    have hstep3end : stconModRAM.runFrom w
        ((((3, off, 0, 1), false), (ℓ, k, q, 0, 0, 0)), alg2ModInit 0 0 0 0 0 0 0 0 0) cat (n + 1) =
        (((((4, off + n + 1, 0, 1), false), (ℓ, k, q, n, 0, 0)),
          alg2ModInit 0 0 0 0 0 0 0 0 0), cat) := by
      obtain ⟨_, _, hst, hcat⟩ := hph3 n le_rfl
      simp only [↓reduceIte] at hst
      have hcfg : stconModRAM.runFrom w
          ((((3, off, 0, 1), false), (ℓ, k, q, 0, 0, 0)), alg2ModInit 0 0 0 0 0 0 0 0 0) cat n =
          (((((3, off + n, 0, 1), false), (ℓ, k, q, n, 0, 0)),
            alg2ModInit 0 0 0 0 0 0 0 0 0), cat) := Prod.ext hst hcat
      have hf : w[off + n]? = some false := by
        rw [hw_off]; simpa [n] using I.getElem?_encode_n (le_refl I.n)
      rw [CatalyticRAM.runFrom_succ, hcfg,
        CatalyticRAM.step_of_not_halted _ _ (by simp [stconModRAM])]
      simp [stconModRAM, hf]
    have hstep4end : stconModRAM.runFrom w
        ((((4, off + n + 1, 0, 1), false), (ℓ, k, q, n, 0, 0)),
          alg2ModInit 0 0 0 0 0 0 0 0 0) cat (s + 1) =
        (((((5, off + n + 1 + s + 1, 0, 1), false), (ℓ, k, q, n, s, 0)),
          alg2ModInit 0 0 0 0 0 0 0 0 0), cat) := by
      obtain ⟨_, _, hst, hcat⟩ := hph4 s le_rfl
      simp only [show (4 : ℕ) ≠ 3 by decide, ↓reduceIte] at hst
      have hcfg : stconModRAM.runFrom w
          ((((4, off + n + 1, 0, 1), false), (ℓ, k, q, n, 0, 0)),
            alg2ModInit 0 0 0 0 0 0 0 0 0) cat s =
          (((((4, off + n + 1 + s, 0, 1), false), (ℓ, k, q, n, s, 0)),
            alg2ModInit 0 0 0 0 0 0 0 0 0), cat) := Prod.ext hst hcat
      have hf : w[off + n + 1 + s]? = some false := by
        rw [show off + n + 1 + s = off + (n + 1 + s) by omega, hw_off]
        simpa [n, s] using I.getElem?_encode_s (le_refl I.s.val)
      rw [CatalyticRAM.runFrom_succ, hcfg,
        CatalyticRAM.step_of_not_halted _ _ (by simp [stconModRAM])]
      simp [stconModRAM, hf]
    set matStart := off + n + s + t + 3
    set alg0 := alg2ModInit n s t ℓ k q r blk B
    have hstep5end : stconModRAM.runFrom w
        ((((5, off + n + 1 + s + 1, 0, 1), false), (ℓ, k, q, n, s, 0)),
          alg2ModInit 0 0 0 0 0 0 0 0 0) cat (t + 1) =
        (((((6, matStart, 0, 1), false), (ℓ, k, q, n, s, t)), alg0), cat) := by
      obtain ⟨_, _, hst, hcat⟩ := hph5 t le_rfl
      simp only [show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide, ↓reduceIte] at hst
      have hcfg : stconModRAM.runFrom w
          ((((5, off + n + 1 + s + 1, 0, 1), false), (ℓ, k, q, n, s, 0)),
            alg2ModInit 0 0 0 0 0 0 0 0 0) cat t =
          (((((5, off + n + 1 + s + 1 + t, 0, 1), false), (ℓ, k, q, n, s, t)),
            alg2ModInit 0 0 0 0 0 0 0 0 0), cat) := Prod.ext hst hcat
      have hf : w[off + n + 1 + s + 1 + t]? = some false := by
        rw [show off + n + 1 + s + 1 + t = off + (n + 1 + s + 1 + t) by omega, hw_off]
        simpa [n, s, t] using I.getElem?_encode_t (le_refl I.t.val)
      have hr_eq : natClog2 ℓ = r := natClog2_eq ℓ
      have hB_eq : powClog q ((r + 2) * blk) = B :=
        powClog_eq (Or.inl (by have := Q.hmodulus; omega))
      rw [CatalyticRAM.runFrom_succ, hcfg,
        CatalyticRAM.step_of_not_halted _ _ (by simp [stconModRAM])]
      simp only [stconModRAM, show (5 : ℕ) ≠ 6 by decide, Bool.false_eq_true, ↓reduceIte,
        show ¬ (5 : ℕ) < 3 by decide, show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide, hf,
        show (some false == some true) = false by decide, hr_eq,
        show (n + k - 1) / k = blk from rfl, hB_eq, Function.update_eq_self]
      refine Prod.ext (Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext
        (by dsimp only [matStart]; omega) rfl)) rfl) rfl) rfl) rfl
    set Tparse := T0 + T1 + T2 + (n + 1) + (s + 1) + (t + 1)
    have hrunParse : stconModRAM.runFrom w stconModInit cat Tparse =
        (((((6, matStart, 0, 1), false), (ℓ, k, q, n, s, t)), alg0), cat) := by
      rw [show Tparse = (T0 + T1 + T2 + (n + 1) + (s + 1)) + (t + 1) from rfl,
        stconModRAM.runFrom_add, stconModRAM.runFrom_add _ _ _ _ (s + 1),
        stconModRAM.runFrom_add _ _ _ _ (n + 1), hrun012, hstep3end, hstep4end, hstep5end]
    -- Phase 6: run `alg2Mod_correct`.
    let edge : ℕ → ℕ → Bool := fun u v => (w[matStart + u * n + v]?).getD false
    have hedge : ∀ (u v : ℕ) (hu : u < n) (hv : v < n), edge u v = I.adj ⟨u, hu⟩ ⟨v, hv⟩ := by
      intro u v hu hv
      dsimp only [edge]
      rw [show matStart + u * n + v = off + (n + s + t + 3 + (u * n + v)) by
        dsimp only [matStart]; omega, hw_off, I.getElem?_encode_matrix hu hv, Option.getD_some]
    obtain ⟨Talg, halgD0, halgPre0, halgBnd0, halgCat0, halgOut0⟩ :=
      alg2Mod_correct I.adj edge hedge I.n_pos I.s.isLt I.t.isLt Q.hlen_pos Q.hparam_pos
        Q.hmodulus le_rfl cat
    set Wmax := max (max n ℓ) (max k (max q (max (r + 2) B)))
    set capMax := baseQFieldCap q m
    have halgD : alg2ModDone (alg2ModRun edge alg0 cat Talg).1 = true := halgD0
    have halgPre : ∀ i < Talg, alg2ModDone (alg2ModRun edge alg0 cat i).1 = false ∧
        alg2ModCatIdx (alg2ModRun edge alg0 cat i).1 < B := halgPre0
    have halgBnd : ∀ i ≤ Talg, Alg2ModBounded Wmax capMax r k (alg2ModRun edge alg0 cat i).1 :=
      halgBnd0
    have halgCat : (alg2ModRun edge alg0 cat Talg).2 = cat := halgCat0
    have halgOut : alg2ModOut (alg2ModRun edge alg0 cat Talg).1 =
        walkCount I.adj ℓ I.s I.t % q := halgOut0
    have hsim6 : ∀ i ≤ Talg,
        stconModRAM.runFrom w
          ((((6, matStart, 0, 1), false), (ℓ, k, q, n, s, t)), alg0) cat i =
        (((((6, matStart, 0, 1), false), (ℓ, k, q, n, s, t)), (alg2ModRun edge alg0 cat i).1),
          (alg2ModRun edge alg0 cat i).2) := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [CatalyticRAM.runFrom_succ, ih (by omega)]
        have hnh := (halgPre i (by omega)).1
        rw [alg2ModRun_succ,
          CatalyticRAM.step_of_not_halted _ _ (by simp [stconModRAM, hnh]),
          alg2ModStepCfg_of_not_done edge hnh]
        simp only [stconModRAM, show ¬ (6 : ℕ) < 3 by decide,
          show (6 : ℕ) ≠ 3 by decide, show (6 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 5 by decide,
          ↓reduceIte]
        rfl
    -- State size bounds.
    obtain ⟨hWlog, hcaplog, _⟩ := alg2Mod_bounds Q.hlen_le Q.hparam_pos Q.hparam_le (q := q)
    have hWmax_eq : Wmax = max (max Q.graph.n Q.len)
        (max Q.param (max (Nat.clog 2 Q.len + 2) (max Q.modulus B))) := by
      dsimp only [Wmax, n, ℓ, k, q, r, I]
      congr 1; congr 1; exact max_left_comm _ _ _
    have hWlog' : Nat.log2 Wmax + 1 ≤ 8 * (Nat.log2 Q.graph.n + Nat.log2 Q.modulus + 1) := by
      rw [hWmax_eq]; exact hWlog
    have hcaplog' : Nat.log2 capMax + 1 ≤ 250 * (Nat.log2 Q.graph.n + Nat.log2 Q.modulus + 1) :=
      hcaplog
    have hnW : n ≤ Wmax := le_max_of_le_left (le_max_left _ _)
    have hℓW : ℓ ≤ Wmax := le_max_of_le_left (le_max_right _ _)
    have hkW : k ≤ Wmax := le_max_of_le_right (le_max_left _ _)
    have hqW : q ≤ Wmax := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
    have hsW : s ≤ Wmax := I.s.isLt.le.trans hnW
    have htW : t ≤ Wmax := I.t.isLt.le.trans hnW
    have hpos_len : (encNat matStart).length ≤ S Q := by
      have hle : matStart ≤ w.length := by
        have h1 := I.length_encode
        have h2 : w.length = off + I.encode.length := by
          rw [hw_eq]; simp [off, List.length_append, Nat.add_assoc]
        dsimp only [matStart]; omega
      exact (length_encNat_le_log2 hle).trans (hlog Q)
    have hW_S : (encNat Wmax).length ≤ S Q :=
      (length_encNat_le_log2 le_rfl).trans (by dsimp only [S]; omega)
    have hcap_S : (encNat capMax).length ≤ 16 * S Q :=
      (length_encNat_le_log2 le_rfl).trans (by dsimp only [S]; omega)
    have hS1 : 1 ≤ S Q := by dsimp only [S]; omega
    have hsz_parse : ∀ (ph pos v p2 : ℕ) (fl : Bool) (a1 a2 a3 a4 a5 a6 : ℕ),
        ph ≤ 6 → pos ≤ matStart → v ≤ max (max ℓ k) q →
        p2 ≤ max (max (2 ^ (encNat ℓ).length) (2 ^ (encNat k).length)) (2 ^ (encNat q).length) →
        a1 ≤ ℓ → a2 ≤ k → a3 ≤ q → a4 ≤ n → a5 ≤ s → a6 ≤ t →
        (encSTCONModState ((((ph, pos, v, p2), fl), (a1, a2, a3, a4, a5, a6)),
          alg2ModInit 0 0 0 0 0 0 0 0 0)).length ≤ 50000000 * S Q := by
      intro ph pos v p2 fl a1 a2 a3 a4 a5 a6 hph hpos hv hp2 ha1 ha2 ha3 ha4 ha5 ha6
      have h0 := length_encSTCONModState_le ph pos v p2 fl a1 a2 a3 a4 a5 a6
        (alg2ModInit 0 0 0 0 0 0 0 0 0)
      have h1 : (encNat ph).length ≤ 3 := (length_encNat_mono hph).trans (by decide)
      have h2 : (encNat pos).length ≤ S Q := (length_encNat_mono hpos).trans hpos_len
      have h3 : (encNat v).length ≤ S Q :=
        (length_encNat_mono (hv.trans (max_le (max_le hℓW hkW) hqW))).trans hW_S
      have h4 : (encNat p2).length ≤ S Q := by
        have hp2' : p2 ≤ 2 * Wmax + 1 := by
          have hl1 := two_pow_length_encNat_le ℓ
          have hl2 := two_pow_length_encNat_le k
          have hl3 := two_pow_length_encNat_le q
          have hm : max (max (2 ^ (encNat ℓ).length) (2 ^ (encNat k).length))
              (2 ^ (encNat q).length) ≤ 2 * Wmax + 1 :=
            max_le (max_le (by omega) (by omega)) (by omega)
          exact hp2.trans hm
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
      have ha3' := (length_encNat_mono (ha3.trans hqW)).trans hW_S
      have ha4' := (length_encNat_mono (ha4.trans hnW)).trans hW_S
      have ha5' := (length_encNat_mono (ha5.trans hsW)).trans hW_S
      have ha6' := (length_encNat_mono (ha6.trans htW)).trans hW_S
      have halg0 := length_encAlg2ModInit_zero
      omega
    -- Combine parse + phase 6.
    refine ⟨Tparse + Talg, ?_, ?_, ?_, ?_, ?_⟩
    · rw [stconModRAM.runFrom_add, hrunParse, hsim6 Talg le_rfl]
      simp [stconModRAM, halgD]
    · intro i hi
      by_cases hi1 : i < Tparse
      · have hzero : stconModRAM.halted (stconModRAM.runFrom w stconModInit cat i).1 = false ∧
            stconModRAM.catIdx (stconModRAM.runFrom w stconModInit cat i).1 = 0 := by
          by_cases c0 : i < T0
          · exact ⟨(hph0.1 i c0).1, (hph0.1 i c0).2.1⟩
          · by_cases c1 : i < T0 + T1
            · rw [show i = T0 + (i - T0) by omega, stconModRAM.runFrom_add, hrun0]
              exact ⟨(hph1.1 (i - T0) (by omega)).1, (hph1.1 (i - T0) (by omega)).2.1⟩
            · by_cases c2 : i < T0 + T1 + T2
              · rw [show i = (T0 + T1) + (i - (T0 + T1)) by omega, stconModRAM.runFrom_add, hrun01]
                exact ⟨(hph2.1 (i - (T0 + T1)) (by omega)).1,
                  (hph2.1 (i - (T0 + T1)) (by omega)).2.1⟩
              · by_cases c3 : i < T0 + T1 + T2 + (n + 1)
                · rw [show i = (T0 + T1 + T2) + (i - (T0 + T1 + T2)) by omega,
                    stconModRAM.runFrom_add, hrun012]
                  exact ⟨(hph3 (i - (T0 + T1 + T2)) (by omega)).1,
                    (hph3 (i - (T0 + T1 + T2)) (by omega)).2.1⟩
                · by_cases c4 : i < T0 + T1 + T2 + (n + 1) + (s + 1)
                  · rw [show i = (T0 + T1 + T2 + (n + 1)) +
                        (i - (T0 + T1 + T2 + (n + 1))) by omega,
                      stconModRAM.runFrom_add, stconModRAM.runFrom_add _ _ _ _ (n + 1),
                      hrun012, hstep3end]
                    exact ⟨(hph4 (i - (T0 + T1 + T2 + (n + 1))) (by omega)).1,
                      (hph4 (i - (T0 + T1 + T2 + (n + 1))) (by omega)).2.1⟩
                  · rw [show i = (T0 + T1 + T2 + (n + 1) + (s + 1)) +
                        (i - (T0 + T1 + T2 + (n + 1) + (s + 1))) by omega,
                      stconModRAM.runFrom_add, stconModRAM.runFrom_add _ _ _ _ (s + 1),
                      stconModRAM.runFrom_add _ _ _ _ (n + 1), hrun012, hstep3end, hstep4end]
                    exact ⟨(hph5 (i - (T0 + T1 + T2 + (n + 1) + (s + 1))) (by omega)).1,
                      (hph5 (i - (T0 + T1 + T2 + (n + 1) + (s + 1))) (by omega)).2.1⟩
        exact ⟨hzero.1, hzero.2.symm ▸ hBpos⟩
      · rw [show i = Tparse + (i - Tparse) by omega, stconModRAM.runFrom_add, hrunParse,
          hsim6 (i - Tparse) (by omega)]
        obtain ⟨h1, h2⟩ := halgPre (i - Tparse) (by omega)
        exact ⟨by simp [stconModRAM, h1], by simpa [stconModRAM, cap] using h2⟩
    · intro i hi
      by_cases hi1 : i < Tparse
      · by_cases c0 : i < T0
        · obtain ⟨_, _, e1, e2, e3, e4, e5, e6⟩ := hph0.1 i c0
          rcases hst : (stconModRAM.runFrom w stconModInit cat i).1 with
            ⟨⟨⟨⟨a1, a2, a3, a4⟩, b1⟩, ⟨u1, u2, u3, u4, u5, u6⟩⟩, ca⟩
          have hst' : (stconModRAM.runFrom w
              ((((0, 0, 0, 1), false), (0, 0, 0, 0, 0, 0)),
                alg2ModInit 0 0 0 0 0 0 0 0 0) cat i).1 =
              ((((a1, a2, a3, a4), b1), (u1, u2, u3, u4, u5, u6)), ca) := hst
          rw [hst'] at e1 e2 e3 e4 e5 e6
          dsimp only at e1 e2 e3 e4 e5 e6
          rcases Prod.mk.inj e5 with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; subst e6
          exact hsz_parse _ _ _ _ _ _ _ _ _ _ _ (by omega)
            (by have := length_frame (encNat ℓ); dsimp only [matStart, off, fℓ] at *; omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases c1 : i < T0 + T1
          · rw [show i = T0 + (i - T0) by omega, stconModRAM.runFrom_add, hrun0]
            obtain ⟨_, _, e1, e2, e3, e4, e5, e6⟩ := hph1.1 (i - T0) (by omega)
            rcases hst : (stconModRAM.runFrom w
                ((((1, fℓ.length, 0, 1), false), (ℓ, 0, 0, 0, 0, 0)),
                  alg2ModInit 0 0 0 0 0 0 0 0 0) cat (i - T0)).1 with
              ⟨⟨⟨⟨a1, a2, a3, a4⟩, b1⟩, ⟨u1, u2, u3, u4, u5, u6⟩⟩, ca⟩
            rw [hst] at e1 e2 e3 e4 e5 e6
            dsimp only at e1 e2 e3 e4 e5 e6
            rcases Prod.mk.inj e5 with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; subst e6
            exact hsz_parse _ _ _ _ _ _ _ _ _ _ _ (by omega)
              (by have := length_frame (encNat k); dsimp only [matStart, off, fk] at *; omega)
              (by omega) (by omega) le_rfl (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases c2 : i < T0 + T1 + T2
            · rw [show i = (T0 + T1) + (i - (T0 + T1)) by omega, stconModRAM.runFrom_add, hrun01]
              obtain ⟨_, _, e1, e2, e3, e4, e5, e6⟩ := hph2.1 (i - (T0 + T1)) (by omega)
              rcases hst : (stconModRAM.runFrom w
                  ((((2, fℓ.length + fk.length, 0, 1), false), (ℓ, k, 0, 0, 0, 0)),
                    alg2ModInit 0 0 0 0 0 0 0 0 0) cat (i - (T0 + T1))).1 with
                ⟨⟨⟨⟨a1, a2, a3, a4⟩, b1⟩, ⟨u1, u2, u3, u4, u5, u6⟩⟩, ca⟩
              rw [hst] at e1 e2 e3 e4 e5 e6
              dsimp only at e1 e2 e3 e4 e5 e6
              rcases Prod.mk.inj e5 with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; subst e6
              exact hsz_parse _ _ _ _ _ _ _ _ _ _ _ (by omega)
                (by have := length_frame (encNat q); dsimp only [matStart, off, fq] at *; omega)
                (by omega) (by omega) le_rfl le_rfl (by omega) (by omega) (by omega) (by omega)
            · by_cases c3 : i < T0 + T1 + T2 + (n + 1)
              · rw [show i = (T0 + T1 + T2) + (i - (T0 + T1 + T2)) by omega,
                  stconModRAM.runFrom_add, hrun012,
                  (hph3 (i - (T0 + T1 + T2)) (by omega)).2.2.1]
                simp only [↓reduceIte]
                exact hsz_parse _ _ _ _ _ _ _ _ _ _ _ (by omega) (by dsimp only [matStart]; omega)
                  (by omega) (by have : 1 ≤ 2 ^ (encNat ℓ).length := Nat.one_le_two_pow; omega)
                  le_rfl le_rfl le_rfl (by omega) (by omega) (by omega)
              · by_cases c4 : i < T0 + T1 + T2 + (n + 1) + (s + 1)
                · rw [show i = (T0 + T1 + T2 + (n + 1)) +
                      (i - (T0 + T1 + T2 + (n + 1))) by omega,
                    stconModRAM.runFrom_add, stconModRAM.runFrom_add _ _ _ _ (n + 1),
                    hrun012, hstep3end,
                    (hph4 (i - (T0 + T1 + T2 + (n + 1))) (by omega)).2.2.1]
                  simp only [show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]
                  exact hsz_parse _ _ _ _ _ _ _ _ _ _ _ (by omega) (by dsimp only [matStart]; omega)
                    (by omega) (by have : 1 ≤ 2 ^ (encNat ℓ).length := Nat.one_le_two_pow; omega)
                    le_rfl le_rfl le_rfl le_rfl (by omega) (by omega)
                · rw [show i = (T0 + T1 + T2 + (n + 1) + (s + 1)) +
                      (i - (T0 + T1 + T2 + (n + 1) + (s + 1))) by omega,
                    stconModRAM.runFrom_add, stconModRAM.runFrom_add _ _ _ _ (s + 1),
                    stconModRAM.runFrom_add _ _ _ _ (n + 1), hrun012, hstep3end, hstep4end,
                    (hph5 (i - (T0 + T1 + T2 + (n + 1) + (s + 1))) (by omega)).2.2.1]
                  simp only [show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide, ↓reduceIte]
                  exact hsz_parse _ _ _ _ _ _ _ _ _ _ _ (by omega) (by dsimp only [matStart]; omega)
                    (by omega) (by have : 1 ≤ 2 ^ (encNat ℓ).length := Nat.one_le_two_pow; omega)
                    le_rfl le_rfl le_rfl le_rfl le_rfl (by omega)
      · rw [show i = Tparse + (i - Tparse) by omega, stconModRAM.runFrom_add, hrunParse,
          hsim6 (i - Tparse) (by omega)]
        dsimp only
        have h0 := length_encSTCONModState_le 6 matStart 0 1 false ℓ k q n s t
          (alg2ModRun edge alg0 cat (i - Tparse)).1
        have halgLen := length_encAlg2ModState_of_bounded (halgBnd (i - Tparse) (by omega))
        have hk_len : (encNat k).length ≤ Nat.log2 k + 1 := length_encNat_le_log2 le_rfl
        have hrk : r * ((encNat k).length + 8) ≤ S Q := by
          have h9 : r * ((encNat k).length + 8) ≤ 9 * (r * (Nat.log2 k + 1)) := by
            calc r * ((encNat k).length + 8) ≤ r * (Nat.log2 k + 9) :=
                  Nat.mul_le_mul_left r (by omega)
              _ ≤ r * (9 * (Nat.log2 k + 1)) := Nat.mul_le_mul_left r (by omega)
              _ = 9 * (r * (Nat.log2 k + 1)) := by ring
          have h9' : 9 * (r * (Nat.log2 k + 1)) ≤ S Q := by
            dsimp only [S, r, k, ℓ]; omega
          exact h9.trans h9'
        have hj : 256 * r * ((encNat k).length + 8) = 256 * (r * ((encNat k).length + 8)) := by ring
        have hℓ' := (length_encNat_mono hℓW).trans hW_S
        have hk' := (length_encNat_mono hkW).trans hW_S
        have hq' := (length_encNat_mono hqW).trans hW_S
        have hn' := (length_encNat_mono hnW).trans hW_S
        have hs' := (length_encNat_mono hsW).trans hW_S
        have ht' := (length_encNat_mono htW).trans hW_S
        have h6len : (encNat 6).length = 3 := by decide
        have h0len : (encNat 0).length = 0 := by decide
        have h1len : (encNat 1).length = 1 := by decide
        omega
    · rw [stconModRAM.runFrom_add, hrunParse, hsim6 Talg le_rfl]
      exact halgCat
    · rw [CatalyticRAM.outputFrom_eq_flatten_append]
      have hnil : ((List.range (Tparse + Talg)).map fun i =>
          let cfg := stconModRAM.runFrom w stconModInit cat i
          if stconModRAM.halted cfg.1 then []
          else stconModRAM.emit (cfg.1, w[stconModRAM.query cfg.1]?,
            cfg.2 (stconModRAM.catIdx cfg.1 : ℤ))).flatten = [] := by
        rw [List.flatten_eq_nil_iff]
        intro l hl
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
        simp [stconModRAM]
      rw [hnil, List.nil_append, stconModRAM.runFrom_add, hrunParse, hsim6 Talg le_rfl]
      dsimp only [stconModRAM]
      rw [halgOut]
  obtain ⟨t, c, hcomp⟩ := stconModRAM.computableInCatalyticSpace_of_bounded
    stconModRAM_query_inSpace stconModRAM_catIdx_inSpace stconModRAM_next_inSpace
    stconModRAM_catWrite_inSpace stconModRAM_emit_inSpace stconModRAM_halted_inSpace
    stconModRAM_finish_inSpace S cap hinit hlog hlogCap hexec
  refine ⟨t, c * 16, 1, hcomp.mono (fun _ => le_rfl)
    (fun Q => by dsimp only [S]; rw [mul_assoc]) (fun Q => ?_)⟩
  obtain ⟨_, _, hB⟩ := alg2Mod_bounds Q.hlen_le Q.hparam_pos Q.hparam_le (q := Q.modulus)
  have h1 : 1 ≤ ((Q.graph.n / Q.param) + 1) * (Nat.clog 2 Q.len + 2) *
      (Nat.log2 Q.modulus + 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)
  dsimp only [cap]; rw [one_mul]; exact max_le hB h1

/-- **Claim 3.3 (Polynomial Modulus Form)**: for any fixed polynomial modulus bound
`q ≤ (n + 2) ^ d`, Algorithm 2 outputs `N_ℓ(s, t) mod q` in regular space
`O(log ℓ · log k + log n)` and catalytic space `O((n / k) · log² n)`. -/
theorem claim_3_3_alg2_poly_modulus (d : ℕ) :
    let Sub := {Q : STCONModQuery // Q.modulus ≤ (Q.graph.n + 2) ^ d}
    ∃ t c₁ c₂, ComputableInCatalyticTimeAndSpace
      (fun Q : Sub => walkCount Q.1.graph.adj Q.1.len Q.1.graph.s Q.1.graph.t % Q.1.modulus)
      ((Function.Embedding.subtype _).trans encSTCONModQuery) encNat t
      (fun Q => c₁ * (Nat.clog 2 Q.1.len * (Nat.log2 Q.1.param + 1) + Nat.log2 Q.1.graph.n + 1))
      (fun Q => c₂ * (((Q.1.graph.n / Q.1.param) + 1) * (Nat.log2 Q.1.graph.n + 1) ^ 2)) := by
  obtain ⟨t, c₁, c₂, k, State, hfin, tm, htm⟩ := claim_3_3_alg2_cspace
  refine ⟨fun Q => t Q.1, c₁ * (3 * d + 2), c₂ * (9 * d + 6), k, State, hfin, tm, fun Q => ?_⟩
  have hqlog : Nat.log2 Q.1.modulus + 1 ≤ (3 * d + 1) * (Nat.log2 Q.1.graph.n + 1) := by
    have h1 : Nat.log2 Q.1.modulus ≤ Nat.log2 ((Q.1.graph.n + 2) ^ d) := log2_mono Q.2
    have h2 := log2_pow_le (Q.1.graph.n + 2) d
    have h3 := log2_add_le_max Q.1.graph.n 2
    have h2' : Nat.log2 2 = 1 := by decide
    have h4 : Nat.log2 (Q.1.graph.n + 2) + 1 ≤ 3 * (Nat.log2 Q.1.graph.n + 1) := by omega
    have h5 : d * (Nat.log2 (Q.1.graph.n + 2) + 1) ≤ 3 * d * (Nat.log2 Q.1.graph.n + 1) := by
      calc d * (Nat.log2 (Q.1.graph.n + 2) + 1) ≤ d * (3 * (Nat.log2 Q.1.graph.n + 1)) :=
            Nat.mul_le_mul_left d h4
        _ = 3 * d * (Nat.log2 Q.1.graph.n + 1) := by ring
    nlinarith
  have hrle : Nat.clog 2 Q.1.len + 2 ≤ 3 * (Nat.log2 Q.1.graph.n + 1) := by
    have h1 := clog2_le_log2_succ Q.1.len
    have h2 : Nat.log2 Q.1.len ≤ Nat.log2 Q.1.graph.n := log2_mono Q.1.hlen_le
    omega
  refine (htm Q.1).mono le_rfl ?_ ?_
  · have h1 : Nat.clog 2 Q.1.len * (Nat.log2 Q.1.param + 1) + Nat.log2 Q.1.graph.n +
        Nat.log2 Q.1.modulus + 1 ≤
        (3 * d + 2) * (Nat.clog 2 Q.1.len * (Nat.log2 Q.1.param + 1) +
          Nat.log2 Q.1.graph.n + 1) := by
      have hle : (3 * d + 1) * (Nat.log2 Q.1.graph.n + 1) ≤
          (3 * d + 1) * (Nat.clog 2 Q.1.len * (Nat.log2 Q.1.param + 1) +
            Nat.log2 Q.1.graph.n + 1) := Nat.mul_le_mul_left _ (by omega)
      have hsplit : (3 * d + 2) * (Nat.clog 2 Q.1.len * (Nat.log2 Q.1.param + 1) +
            Nat.log2 Q.1.graph.n + 1) =
          (3 * d + 1) * (Nat.clog 2 Q.1.len * (Nat.log2 Q.1.param + 1) +
            Nat.log2 Q.1.graph.n + 1) +
          (Nat.clog 2 Q.1.len * (Nat.log2 Q.1.param + 1) + Nat.log2 Q.1.graph.n + 1) := by ring
      omega
    calc c₁ * _ ≤ c₁ * ((3 * d + 2) * _) := Nat.mul_le_mul_left c₁ h1
      _ = c₁ * (3 * d + 2) * _ := by ring
  · have hmul : ((Q.1.graph.n / Q.1.param) + 1) * (Nat.clog 2 Q.1.len + 2) *
        (Nat.log2 Q.1.modulus + 1) ≤
        (9 * d + 6) * (((Q.1.graph.n / Q.1.param) + 1) * (Nat.log2 Q.1.graph.n + 1) ^ 2) := by
      have h1 : (Nat.clog 2 Q.1.len + 2) * (Nat.log2 Q.1.modulus + 1) ≤
          (3 * (Nat.log2 Q.1.graph.n + 1)) * ((3 * d + 1) * (Nat.log2 Q.1.graph.n + 1)) :=
        Nat.mul_le_mul hrle hqlog
      have h2 : (3 * (Nat.log2 Q.1.graph.n + 1)) * ((3 * d + 1) * (Nat.log2 Q.1.graph.n + 1)) ≤
          (9 * d + 6) * (Nat.log2 Q.1.graph.n + 1) ^ 2 := by nlinarith
      calc ((Q.1.graph.n / Q.1.param) + 1) * (Nat.clog 2 Q.1.len + 2) *
              (Nat.log2 Q.1.modulus + 1)
          = ((Q.1.graph.n / Q.1.param) + 1) *
              ((Nat.clog 2 Q.1.len + 2) * (Nat.log2 Q.1.modulus + 1)) := by ring
        _ ≤ ((Q.1.graph.n / Q.1.param) + 1) *
              ((9 * d + 6) * (Nat.log2 Q.1.graph.n + 1) ^ 2) :=
            Nat.mul_le_mul_left _ (h1.trans h2)
        _ = (9 * d + 6) * (((Q.1.graph.n / Q.1.param) + 1) *
              (Nat.log2 Q.1.graph.n + 1) ^ 2) := by ring
    calc c₂ * _ ≤ c₂ * ((9 * d + 6) * _) := Nat.mul_le_mul_left c₂ hmul
      _ = c₂ * (9 * d + 6) * _ := by ring

/-- **Claim 2.3 (Algorithm 1, General Modulus)**: specialization of Algorithm 2 at `k = 1`,
computing `N_ℓ(s, t) mod q` in regular space `O(log n + log q)` and catalytic space
`O(n · log ℓ · log q)`. -/
theorem claim_2_3_alg1_cspace :
    let Sub := {Q : STCONModQuery // Q.param = 1}
    ∃ t c₁ c₂, ComputableInCatalyticTimeAndSpace
      (fun Q : Sub => walkCount Q.1.graph.adj Q.1.len Q.1.graph.s Q.1.graph.t % Q.1.modulus)
      ((Function.Embedding.subtype _).trans encSTCONModQuery) encNat t
      (fun Q => c₁ * (Nat.log2 Q.1.graph.n + Nat.log2 Q.1.modulus + 1))
      (fun Q => c₂ * (Q.1.graph.n * (Nat.clog 2 Q.1.len + 2) * (Nat.log2 Q.1.modulus + 1))) := by
  obtain ⟨t, c₁, c₂, k, State, hfin, tm, htm⟩ := claim_3_3_alg2_cspace
  refine ⟨fun Q => t Q.1, c₁ * 2, c₂ * 2, k, State, hfin, tm, fun Q => ?_⟩
  have hk1 : Q.1.param = 1 := Q.2
  have hlogk : Nat.log2 Q.1.param = 0 := by rw [hk1]; decide
  have hr : Nat.clog 2 Q.1.len ≤ Nat.log2 Q.1.graph.n + 1 :=
    (clog2_le_log2_succ Q.1.len).trans (by have := log2_mono Q.1.hlen_le; omega)
  have hdiv : Q.1.graph.n / Q.1.param + 1 ≤ 2 * Q.1.graph.n := by
    rw [hk1, Nat.div_one]; have := Q.1.graph.n_pos; omega
  refine (htm Q.1).mono le_rfl ?_ ?_
  · dsimp only; rw [hlogk]
    have h1 : Nat.clog 2 Q.1.len * (0 + 1) + Nat.log2 Q.1.graph.n + Nat.log2 Q.1.modulus + 1 ≤
        2 * (Nat.log2 Q.1.graph.n + Nat.log2 Q.1.modulus + 1) := by omega
    calc c₁ * _ ≤ c₁ * (2 * _) := Nat.mul_le_mul_left c₁ h1
      _ = c₁ * 2 * _ := by ring
  · dsimp only
    have h1 : (Q.1.graph.n / Q.1.param + 1) * (Nat.clog 2 Q.1.len + 2) *
        (Nat.log2 Q.1.modulus + 1) ≤
        2 * (Q.1.graph.n * (Nat.clog 2 Q.1.len + 2) * (Nat.log2 Q.1.modulus + 1)) := by
      calc (Q.1.graph.n / Q.1.param + 1) * (Nat.clog 2 Q.1.len + 2) * (Nat.log2 Q.1.modulus + 1)
          ≤ (2 * Q.1.graph.n) * (Nat.clog 2 Q.1.len + 2) * (Nat.log2 Q.1.modulus + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdiv)
        _ = 2 * (Q.1.graph.n * (Nat.clog 2 Q.1.len + 2) * (Nat.log2 Q.1.modulus + 1)) := by ring
    calc c₂ * _ ≤ c₂ * (2 * _) := Nat.mul_le_mul_left c₂ h1
      _ = c₂ * 2 * _ := by ring

/-- **Claim 2.3 (Algorithm 1, Polynomial Modulus)**: for `q ≤ (n + 2) ^ d`, Algorithm 1 outputs
`N_ℓ(s, t) mod q` in regular space `O(log n)` and catalytic space `O(n · log² n)`. -/
theorem claim_2_3_alg1_poly_modulus (d : ℕ) :
    let Sub := {Q : STCONModQuery // Q.param = 1 ∧ Q.modulus ≤ (Q.graph.n + 2) ^ d}
    ∃ t c₁ c₂, ComputableInCatalyticTimeAndSpace
      (fun Q : Sub => walkCount Q.1.graph.adj Q.1.len Q.1.graph.s Q.1.graph.t % Q.1.modulus)
      ((Function.Embedding.subtype _).trans encSTCONModQuery) encNat t
      (fun Q => c₁ * (Nat.log2 Q.1.graph.n + 1))
      (fun Q => c₂ * (Q.1.graph.n * (Nat.log2 Q.1.graph.n + 1) ^ 2)) := by
  obtain ⟨t, c₁, c₂, k, State, hfin, tm, htm⟩ := claim_3_3_alg2_poly_modulus d
  refine ⟨fun Q => t ⟨Q.1, Q.2.2⟩, c₁ * 2, c₂ * 2, k, State, hfin, tm, fun Q => ?_⟩
  have hk1 : Q.1.param = 1 := Q.2.1
  have hlogk : Nat.log2 Q.1.param = 0 := by rw [hk1]; decide
  have hr : Nat.clog 2 Q.1.len ≤ Nat.log2 Q.1.graph.n + 1 :=
    (clog2_le_log2_succ Q.1.len).trans (by have := log2_mono Q.1.hlen_le; omega)
  have hdiv : Q.1.graph.n / Q.1.param + 1 ≤ 2 * Q.1.graph.n := by
    rw [hk1, Nat.div_one]; have := Q.1.graph.n_pos; omega
  refine (htm ⟨Q.1, Q.2.2⟩).mono le_rfl ?_ ?_
  · dsimp only; rw [hlogk]
    have h1 : Nat.clog 2 Q.1.len * (0 + 1) + Nat.log2 Q.1.graph.n + 1 ≤
        2 * (Nat.log2 Q.1.graph.n + 1) := by omega
    calc c₁ * _ ≤ c₁ * (2 * _) := Nat.mul_le_mul_left c₁ h1
      _ = c₁ * 2 * _ := by ring
  · dsimp only
    have h1 : ((Q.1.graph.n / Q.1.param) + 1) * (Nat.log2 Q.1.graph.n + 1) ^ 2 ≤
        2 * (Q.1.graph.n * (Nat.log2 Q.1.graph.n + 1) ^ 2) := by
      calc ((Q.1.graph.n / Q.1.param) + 1) * (Nat.log2 Q.1.graph.n + 1) ^ 2
          ≤ (2 * Q.1.graph.n) * (Nat.log2 Q.1.graph.n + 1) ^ 2 :=
            Nat.mul_le_mul_right _ hdiv
        _ = 2 * (Q.1.graph.n * (Nat.log2 Q.1.graph.n + 1) ^ 2) := by ring
    calc c₂ * _ ≤ c₂ * (2 * _) := Nat.mul_le_mul_left c₂ h1
      _ = c₂ * 2 * _ := by ring

end Papers.arxiv_2602_21088
