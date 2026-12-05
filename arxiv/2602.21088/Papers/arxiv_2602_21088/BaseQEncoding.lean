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

public import Papers.arxiv_2602_21088.BaseQEngine
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Ring

/-!
# Appendix A: Unified Base-`q` Catalytic Register Operations (`BaseQOpState`)

Combines the read-only register-read engine (`BaseQReadState`) and the in-place ripple add/sub
engine (`BaseQAddState`) from `Papers.arxiv_2602_21088.BaseQEngine` into a single unified
catalytic register-operation state machine `BaseQOpState` supporting:

* `opMode = 0`: read-only extraction of register `R[dst] ∈ {0, ..., q - 1}` without modifying the
  catalytic tape;
* `opMode = 1`: in-place modular constant update `R[dst] ← R[dst] ± uVal (mod q)`;
* `opMode = 2`: in-place modular register-to-register update `R[dst] ← R[dst] ± R[src] (mod q)`.

All three operations access only catalytic indices `0 .. baseQBits q m - 1` (where
`baseQBits q m = Nat.clog 2 (q ^ m)`) and keep every workspace state within
`O(log q + log m)` bits.

## Main definitions

* `Papers.arxiv_2602_21088.BaseQOpState`, `encBaseQOpState`, `BaseQOpBounded`: unified
  state machine for base-`q` catalytic register read and in-place modular addition/subtraction.
* `Papers.arxiv_2602_21088.baseQOpInit`, `baseQOpStep`, `baseQOpCatIdx`, `baseQOpCatWrite`,
  `baseQOpDone`, `baseQOpOut`, `baseQOpRun`.

## Main results

* `Papers.arxiv_2602_21088.baseQOp_correct`: exact termination, catalytic tape update
  `catWriteNat cat B (baseQUpdateVal ...)`, index bound `< B`, and uniform `baseQFieldCap q m`
  workspace bound for all three operation modes.
* `Papers.arxiv_2602_21088.appendixA_register_update_inPlace`: Appendix A Lemma for
  `R[dst] ← R[dst] ± R[src] (mod q)`, `R[dst] ← R[dst] ± c (mod q)`, and `read R[dst]` on
  `baseQEncode q m r` in `Nat.clog 2 (q ^ m)` catalytic bits and `O(log q + log m)` workspace.
-/

public section

namespace Papers.arxiv_2602_21088

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-! ### Part 1: Unified Base-`q` Catalytic Register-Operation Machine (`BaseQOpState`) -/

/-- Unified base-`q` catalytic register operation state:
`((q, B, opMode, dst, src, uVal), (phase, rDst, outVal, isSub, done), (rdSt, addSt))`.
* `opMode = 0`: read `R[dst]` (output in `outVal`, read-only on `cat`).
* `opMode = 1`: `R[dst] ← R[dst] ± uVal (mod q)` in place.
* `opMode = 2`: `R[dst] ← R[dst] ± R[src] (mod q)` in place. -/
abbrev BaseQOpState :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × Bool × Bool) × (BaseQReadState × BaseQAddState)

/-- Binary encoding of `BaseQOpState`. -/
@[expose] def encBaseQOpState : BaseQOpState ↪ List Bool :=
  encPair encNat6
    (encPair (encPair encNat (encPair encNat (encPair encNat (encPair encBool encBool))))
      (encPair encBaseQReadState encBaseQAddState))

/-- Boundedness predicate for `BaseQOpState`. -/
@[expose] def BaseQOpBounded (cap : ℕ) (st : BaseQOpState) : Prop :=
  st.1.1 ≤ cap ∧ st.1.2.1 ≤ cap ∧ st.1.2.2.1 ≤ cap ∧ st.1.2.2.2.1 ≤ cap ∧
  st.1.2.2.2.2.1 ≤ cap ∧ st.1.2.2.2.2.2 ≤ cap ∧
  st.2.1.1 ≤ cap ∧ st.2.1.2.1 ≤ cap ∧ st.2.1.2.2.1 ≤ cap ∧
  BaseQReadBounded cap st.2.2.1 ∧ BaseQAddBounded cap st.2.2.2

theorem BaseQOpBounded_iff (cap : ℕ) (st : BaseQOpState) :
    BaseQOpBounded cap st ↔
      st.1.1 ≤ cap ∧ st.1.2.1 ≤ cap ∧ st.1.2.2.1 ≤ cap ∧ st.1.2.2.2.1 ≤ cap ∧
      st.1.2.2.2.2.1 ≤ cap ∧ st.1.2.2.2.2.2 ≤ cap ∧
      st.2.1.1 ≤ cap ∧ st.2.1.2.1 ≤ cap ∧ st.2.1.2.2.1 ≤ cap ∧
      BaseQReadBounded cap st.2.2.1 ∧ BaseQAddBounded cap st.2.2.2 := Iff.rfl

theorem length_encBaseQOpState_of_bounded {cap : ℕ} {st : BaseQOpState}
    (hb : BaseQOpBounded cap st) :
    (encBaseQOpState st).length ≤ 2048 * (encNat cap).length + 4096 := by
  dsimp only [BaseQOpBounded] at hb
  have h1 := length_encNat_mono hb.1
  have h2 := length_encNat_mono hb.2.1
  have h3 := length_encNat_mono hb.2.2.1
  have h4 := length_encNat_mono hb.2.2.2.1
  have h5 := length_encNat_mono hb.2.2.2.2.1
  have h6 := length_encNat_mono hb.2.2.2.2.2.1
  have h7 := length_encNat_mono hb.2.2.2.2.2.2.1
  have h8 := length_encNat_mono hb.2.2.2.2.2.2.2.1
  have h9 := length_encNat_mono hb.2.2.2.2.2.2.2.2.1
  have h10 := length_encBaseQReadState_of_bounded hb.2.2.2.2.2.2.2.2.2.1
  have h11 := length_encBaseQAddState_of_bounded hb.2.2.2.2.2.2.2.2.2.2
  enc_len [encBaseQOpState] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ⊢

/-- Initialize `BaseQOpState`. -/
@[expose] def baseQOpInit (q B opMode dst src uVal : ℕ) (isSub : Bool) : BaseQOpState :=
  let phase0 := if opMode = 2 then 0 else 1
  let rd0 := if opMode = 2 then baseQReadInit q B src else baseQReadInit q B dst
  ((q, B, opMode, dst, src, uVal), (phase0, 0, 0, isSub, false),
    (rd0, baseQAddInit 0 0 0 0 false))

theorem baseQOpInit_eq (q B opMode dst src uVal : ℕ) (isSub : Bool) :
    baseQOpInit q B opMode dst src uVal isSub =
      ((q, B, opMode, dst, src, uVal),
        ((if opMode = 2 then 0 else 1), 0, 0, isSub, false),
        ((if opMode = 2 then baseQReadInit q B src else baseQReadInit q B dst),
          baseQAddInit 0 0 0 0 false)) := rfl

/-- Active catalytic bit index accessed by `BaseQOpState`. -/
@[expose] def baseQOpCatIdx (st : BaseQOpState) : ℕ :=
  if st.2.1.2.2.2.2 then 0
  else if st.2.1.1 < 2 then baseQReadCatIdx st.2.2.1
  else baseQAddCatIdx st.2.2.2

/-- Completion flag of `BaseQOpState`. -/
@[expose] def baseQOpDone (st : BaseQOpState) : Bool :=
  st.2.1.2.2.2.2

theorem baseQOpDone_eq (st : BaseQOpState) : baseQOpDone st = st.2.1.2.2.2.2 := rfl

theorem baseQOpDone_init (q B opMode dst src uVal : ℕ) (isSub : Bool) :
    baseQOpDone (baseQOpInit q B opMode dst src uVal isSub) = false := rfl

/-- Output register value of `BaseQOpState` (for `opMode = 0`, equals `R[dst]`). -/
@[expose] def baseQOpOut (st : BaseQOpState) : ℕ :=
  st.2.1.2.2.1

theorem baseQOpOut_eq (st : BaseQOpState) : baseQOpOut st = st.2.1.2.2.1 := rfl

/-- Catalytic bit written by `BaseQOpState` given the currently read bit `cb`. -/
@[expose] def baseQOpCatWrite (st : BaseQOpState) (cb : Bool) : Bool :=
  if !st.2.1.2.2.2.2 && decide (st.2.1.1 = 2) then baseQAddCatWrite st.2.2.2 cb else cb

/-- One workspace transition step of `BaseQOpState`. -/
@[expose] def baseQOpStep (st : BaseQOpState) (cb : Bool) : BaseQOpState :=
  let (q, B, opMode, dst, src, uVal) := st.1
  let (phase, rDst, outVal, isSub, done) := st.2.1
  let (rdSt, addSt) := st.2.2
  if done then st
  else if phase = 0 then
    let rd' := baseQReadStep rdSt cb
    if baseQReadDone rd' then
      ((q, B, opMode, dst, src, baseQReadOut rd'), (1, 0, 0, isSub, false),
        (baseQReadInit q B dst, addSt))
    else
      ((q, B, opMode, dst, src, uVal), (0, 0, 0, isSub, false), (rd', addSt))
  else if phase = 1 then
    let rd' := baseQReadStep rdSt cb
    if baseQReadDone rd' then
      let r := baseQReadOut rd'
      if opMode = 0 then
        ((q, B, opMode, dst, src, uVal), (1, r, r, isSub, true), (rd', addSt))
      else
        let u := uVal % q
        let subEff := if isSub then decide (u < r + 1) else !decide (r + u < q)
        let cEff :=
          if isSub then (if u < r + 1 then u else q - u)
          else (if r + u < q then u else q - u)
        ((q, B, opMode, dst, src, uVal), (2, r, r, isSub, false),
          (rd', baseQAddInit q B dst cEff subEff))
    else
      ((q, B, opMode, dst, src, uVal), (1, rDst, outVal, isSub, false), (rd', addSt))
  else
    let add' := baseQAddStep addSt cb
    if baseQAddDone add' then
      ((q, B, opMode, dst, src, uVal), (2, rDst, outVal, isSub, true), (rdSt, add'))
    else
      ((q, B, opMode, dst, src, uVal), (2, rDst, outVal, isSub, false), (rdSt, add'))

theorem baseQOpStep_of_done {st : BaseQOpState} (h : baseQOpDone st = true) (cb : Bool) :
    baseQOpStep st cb = st := by
  rcases st with ⟨a1, ⟨ph, rDst, outVal, isSub, done⟩, rdSt, addSt⟩
  simp [baseQOpDone] at h
  simp [baseQOpStep, h]

/-- Single joint `(state, cat)` transition step of `BaseQOpState`. -/
@[expose] def baseQOpStepCfg (cfg : BaseQOpState × (ℤ → Bool)) : BaseQOpState × (ℤ → Bool) :=
  if baseQOpDone cfg.1 then cfg
  else
    let idx := baseQOpCatIdx cfg.1
    let cb := cfg.2 (idx : ℤ)
    (baseQOpStep cfg.1 cb, Function.update cfg.2 (idx : ℤ) (baseQOpCatWrite cfg.1 cb))

theorem baseQOpStepCfg_of_not_done {cfg : BaseQOpState × (ℤ → Bool)}
    (h : baseQOpDone cfg.1 = false) :
    baseQOpStepCfg cfg =
      (baseQOpStep cfg.1 (cfg.2 (baseQOpCatIdx cfg.1 : ℤ)),
       Function.update cfg.2 (baseQOpCatIdx cfg.1 : ℤ)
         (baseQOpCatWrite cfg.1 (cfg.2 (baseQOpCatIdx cfg.1 : ℤ)))) := by
  simp [baseQOpStepCfg, h]

/-- Joint `(state, cat)` transition of `BaseQOpState` for `t` steps. -/
@[expose] def baseQOpRun (st : BaseQOpState) (cat : ℤ → Bool) (t : ℕ) :
    BaseQOpState × (ℤ → Bool) :=
  baseQOpStepCfg^[t] (st, cat)

theorem baseQOpRun_zero (st : BaseQOpState) (cat : ℤ → Bool) :
    baseQOpRun st cat 0 = (st, cat) := rfl

theorem baseQOpRun_succ (st : BaseQOpState) (cat : ℤ → Bool) (t : ℕ) :
    baseQOpRun st cat (t + 1) = baseQOpStepCfg (baseQOpRun st cat t) :=
  Function.iterate_succ_apply' _ _ _

theorem baseQOpRun_add (st : BaseQOpState) (cat : ℤ → Bool) (a b : ℕ) :
    baseQOpRun st cat (a + b) =
      baseQOpRun (baseQOpRun st cat a).1 (baseQOpRun st cat a).2 b := by
  unfold baseQOpRun; rw [add_comm, Function.iterate_add_apply]

/-! ### Part 2: Linear-Space Computability of `BaseQOpState` Transitions -/

theorem baseQOpInit_inSpace :
    ComputableInSpace
      (fun p : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × Bool =>
        baseQOpInit p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2 p.2)
      (encPair encNat6 encBool) encBaseQOpState
      fun p => (encPair encNat6 encBool p).length := by
  have h1 := fst encNat6 encBool
  have hsub := snd encNat6 encBool
  have hq := fst' h1
  have hB := fst' (snd' h1)
  have hop := fst' (snd' (snd' h1))
  have hdst := fst' (snd' (snd' (snd' h1)))
  have hsrc := fst' (snd' (snd' (snd' (snd' h1))))
  have his2 := budget_natEq hop (bNatConst 2)
  have hph := budget_ite his2 (bNatConst 0) (bNatConst 1)
  have hrd := budget_ite his2 (budget_baseQReadInit hq hB hsrc) (budget_baseQReadInit hq hB hdst)
  have hadd : ComputableInSpace
      (fun _ : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × Bool => baseQAddInit 0 0 0 0 false)
      (encPair encNat6 encBool) encBaseQAddState
      fun p => (encPair encNat6 encBool p).length :=
    budget_const (baseQAddInit 0 0 0 0 false)
  have hfull := budget_prod h1
    (budget_prod (budget_prod hph (budget_prod (bNatConst 0) (budget_prod (bNatConst 0)
      (budget_prod hsub (bBoolConst false))))) (budget_prod hrd hadd))
  refine hfull.of_enc_eq fun p => ?_
  rcases p with ⟨⟨q, B, opMode, dst, src, uVal⟩, isSub⟩
  dsimp only [baseQOpInit]
  by_cases h2 : opMode = 2
  · simp only [h2, ↓reduceIte, decide_true]; rfl
  · simp only [h2, ↓reduceIte, decide_false, Bool.false_eq_true]; rfl

theorem budget_baseQOpInit {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {q B opMode dst src uVal : α → ℕ} {isSub : α → Bool}
    (hq : ComputableInSpace q encIn encNat Bs)
    (hB : ComputableInSpace B encIn encNat Bs)
    (hop : ComputableInSpace opMode encIn encNat Bs)
    (hdst : ComputableInSpace dst encIn encNat Bs)
    (hsrc : ComputableInSpace src encIn encNat Bs)
    (hu : ComputableInSpace uVal encIn encNat Bs)
    (hsub : ComputableInSpace isSub encIn encBool Bs) :
    ComputableInSpace (fun x => baseQOpInit (q x) (B x) (opMode x) (dst x) (src x) (uVal x)
      (isSub x)) encIn encBaseQOpState Bs :=
  (budget_comp_linear
    (g := fun p : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × Bool =>
      baseQOpInit p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2 p.2)
    baseQOpInit_inSpace
    (budget_prod (budget_prod hq (budget_prod hB (budget_prod hop (budget_prod hdst
      (budget_prod hsrc hu))))) hsub)).of_enc_eq fun _ => rfl

theorem baseQOpCatIdx_inSpace :
    ComputableInSpace baseQOpCatIdx encBaseQOpState encNat
      fun st => (encBaseQOpState st).length := by
  have hid := inSpace_id encBaseQOpState
  have h2 := snd' hid
  have h21 := fst' h2; have h22 := snd' h2
  have hph := fst' h21
  have hdone := snd' (snd' (snd' (snd' h21)))
  have hrd := fst' h22; have hadd := snd' h22
  have hrdIdx := snd' (snd' (snd' (snd' (snd' (fst' hrd)))))
  have haddIdx := budget_ite (fst' (snd' (snd' (fst' (snd' hadd)))))
    (fst' (fst' (snd' hadd))) (bNatConst 0)
  have hfull := budget_ite hdone (bNatConst 0)
    (budget_ite (budget_natLt hph (bNatConst 2)) hrdIdx haddIdx)
  refine hfull.of_enc_eq fun st => ?_
  rcases st with ⟨a1, ⟨ph, rDst, outVal, isSub, done⟩, rdSt, addSt⟩
  dsimp only [baseQOpCatIdx, id]
  rw [baseQReadCatIdx_eq, baseQAddCatIdx_eq]
  cases done
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : ph < 2
    · simp [hlt]
    · simp only [hlt, ↓reduceIte, decide_false, Bool.false_eq_true]
  · simp

theorem budget_baseQOpCatIdx {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {st : α → BaseQOpState} (hst : ComputableInSpace st encIn encBaseQOpState Bs) :
    ComputableInSpace (fun x => baseQOpCatIdx (st x)) encIn encNat Bs :=
  (budget_comp_linear baseQOpCatIdx_inSpace hst).of_enc_eq fun _ => rfl

theorem baseQOpCatWrite_inSpace :
    ComputableInSpace (fun p : BaseQOpState × Bool => baseQOpCatWrite p.1 p.2)
      (encPair encBaseQOpState encBool) encBool
      fun p => (encPair encBaseQOpState encBool p).length := by
  have hst := fst encBaseQOpState encBool
  have hcb := snd encBaseQOpState encBool
  have h2 := snd' hst
  have h21 := fst' h2; have h22 := snd' h2
  have hph := fst' h21
  have hdone := snd' (snd' (snd' (snd' h21)))
  have hadd := snd' h22
  have hcond := budget_finite (encC := encBool) (fun p : Bool × Bool => !p.1 && p.2)
    (budget_prod hdone (budget_natEq hph (bNatConst 2)))
  have hfull := budget_ite hcond (budget_baseQAddCatWrite hadd hcb) hcb
  refine hfull.of_enc_eq fun _ => rfl

theorem budget_baseQOpCatWrite {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {st : α → BaseQOpState} {cb : α → Bool}
    (hst : ComputableInSpace st encIn encBaseQOpState Bs)
    (hcb : ComputableInSpace cb encIn encBool Bs) :
    ComputableInSpace (fun x => baseQOpCatWrite (st x) (cb x)) encIn encBool Bs :=
  (budget_comp_linear (g := fun p : BaseQOpState × Bool => baseQOpCatWrite p.1 p.2)
    baseQOpCatWrite_inSpace (budget_prod hst hcb)).of_enc_eq fun _ => rfl

theorem baseQOpStep_inSpace :
    ComputableInSpace (fun p : BaseQOpState × Bool => baseQOpStep p.1 p.2)
      (encPair encBaseQOpState encBool) encBaseQOpState
      fun p => (encPair encBaseQOpState encBool p).length := by
  have hst := fst encBaseQOpState encBool
  have hcb := snd encBaseQOpState encBool
  have h1 := fst' hst; have h2 := snd' hst
  have h21 := fst' h2; have h22 := snd' h2
  have hq := fst' h1
  have hB := fst' (snd' h1)
  have hop := fst' (snd' (snd' h1))
  have hdst := fst' (snd' (snd' (snd' h1)))
  have hsrc := fst' (snd' (snd' (snd' (snd' h1))))
  have huVal := snd' (snd' (snd' (snd' (snd' h1))))
  have hph := fst' h21
  have hrDst := fst' (snd' h21)
  have hout := fst' (snd' (snd' h21))
  have hsub := fst' (snd' (snd' (snd' h21)))
  have hdone := snd' (snd' (snd' (snd' h21)))
  have hrd := fst' h22; have hadd := snd' h22
  have hrd' := budget_baseQReadStep hrd hcb
  have hrdDone := snd' (snd' (fst' (snd' hrd')))
  have hrdOut := fst' (snd' (fst' (snd' hrd')))
  have hadd' := budget_baseQAddStep hadd hcb
  have haddDone := snd' (snd' (snd' (snd' (fst' (snd' hadd')))))
  have hmk (hu' hph' hr' ho' : BaseQOpState × Bool → ℕ)
      (hd' : BaseQOpState × Bool → Bool)
      (hrdf : BaseQOpState × Bool → BaseQReadState)
      (haddf : BaseQOpState × Bool → BaseQAddState)
      (cu' : ComputableInSpace hu' (encPair encBaseQOpState encBool) encNat
        fun p => (encPair encBaseQOpState encBool p).length)
      (cph' : ComputableInSpace hph' (encPair encBaseQOpState encBool) encNat
        fun p => (encPair encBaseQOpState encBool p).length)
      (cr' : ComputableInSpace hr' (encPair encBaseQOpState encBool) encNat
        fun p => (encPair encBaseQOpState encBool p).length)
      (co' : ComputableInSpace ho' (encPair encBaseQOpState encBool) encNat
        fun p => (encPair encBaseQOpState encBool p).length)
      (cd' : ComputableInSpace hd' (encPair encBaseQOpState encBool) encBool
        fun p => (encPair encBaseQOpState encBool p).length)
      (crdf : ComputableInSpace hrdf (encPair encBaseQOpState encBool) encBaseQReadState
        fun p => (encPair encBaseQOpState encBool p).length)
      (caddf : ComputableInSpace haddf (encPair encBaseQOpState encBool) encBaseQAddState
        fun p => (encPair encBaseQOpState encBool p).length) :=
    budget_prod
      (budget_prod hq (budget_prod hB (budget_prod hop (budget_prod hdst (budget_prod hsrc cu')))))
      (budget_prod (budget_prod cph' (budget_prod cr' (budget_prod co' (budget_prod hsub cd'))))
        (budget_prod crdf caddf))
  have hbr0Done := hmk _ _ _ _ _ _ _ hrdOut (bNatConst 1) (bNatConst 0) (bNatConst 0)
    (bBoolConst false) (budget_baseQReadInit hq hB hdst) hadd
  have hbr0Cont := hmk _ _ _ _ _ _ _ huVal (bNatConst 0) (bNatConst 0) (bNatConst 0)
    (bBoolConst false) hrd' hadd
  have huMod := budget_natMod huVal hq
  have hltSub := budget_natLt huMod (budget_natSucc hrdOut)
  have hltAdd := budget_natLt (budget_natAdd hrdOut huMod) hq
  have hsubEff := budget_ite hsub hltSub
    (budget_finite (encC := encBool) (fun b : Bool => !b) hltAdd)
  have hcEff := budget_ite hsub
    (budget_ite hltSub huMod (budget_natSub hq huMod))
    (budget_ite hltAdd huMod (budget_natSub hq huMod))
  have haddInit := budget_baseQAddInit hq hB hdst hcEff hsubEff
  have hbr1Read := hmk _ _ _ _ _ _ _ huVal (bNatConst 1) hrdOut hrdOut (bBoolConst true) hrd' hadd
  have hbr1Upd := hmk _ _ _ _ _ _ _ huVal (bNatConst 2) hrdOut hrdOut (bBoolConst false)
    hrd' haddInit
  have hbr1Cont := hmk _ _ _ _ _ _ _ huVal (bNatConst 1) hrDst hout (bBoolConst false) hrd' hadd
  have hbr2Done := hmk _ _ _ _ _ _ _ huVal (bNatConst 2) hrDst hout (bBoolConst true) hrd hadd'
  have hbr2Cont := hmk _ _ _ _ _ _ _ huVal (bNatConst 2) hrDst hout (bBoolConst false) hrd hadd'
  have hfull := budget_ite hdone hst
    (budget_ite (budget_natEq hph (bNatConst 0))
      (budget_ite hrdDone hbr0Done hbr0Cont)
      (budget_ite (budget_natEq hph (bNatConst 1))
        (budget_ite hrdDone
          (budget_ite (budget_natEq hop (bNatConst 0)) hbr1Read hbr1Upd)
          hbr1Cont)
        (budget_ite haddDone hbr2Done hbr2Cont)))
  refine hfull.of_enc_eq fun p => ?_
  dsimp only [baseQOpStep]
  rw [baseQReadDone_eq, baseQReadOut_eq, baseQAddDone_eq]
  simp only [decide_eq_true_eq]

theorem budget_baseQOpStep {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {st : α → BaseQOpState} {cb : α → Bool}
    (hst : ComputableInSpace st encIn encBaseQOpState Bs)
    (hcb : ComputableInSpace cb encIn encBool Bs) :
    ComputableInSpace (fun x => baseQOpStep (st x) (cb x)) encIn encBaseQOpState Bs :=
  (budget_comp_linear (g := fun p : BaseQOpState × Bool => baseQOpStep p.1 p.2)
    baseQOpStep_inSpace (budget_prod hst hcb)).of_enc_eq fun _ => rfl

/-! ### Part 3: Exact Correctness and Space Bound of `BaseQOpState` -/

/-- Default idle `BaseQAddState` is bounded by `baseQFieldCap q m`. -/
private theorem baseQAddInit_zero_bounded {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    BaseQAddBounded (baseQFieldCap q m) (baseQAddInit 0 0 0 0 false) := by
  have harith := baseQFieldCap_arith hq hm
  dsimp only at harith
  have hprec : crrBitPrec 0 0 0 ≤ baseQFieldCap q m := by
    have h1 : 0 + 0 + 0 + 4 ≤
        2 * (baseQBits q m + (baseQBits q m + 1) * (2 * baseQBits q m + 2)) + 4 := by omega
    exact (crrBitPrec_le_poly 0 0 0).trans
      ((Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left h1 3)).trans harith.2.2.2.2.2.2)
  rw [BaseQAddBounded_iff, baseQAddInit_eq, CRRBitBounded_iff, crrBitInit_eq]
  dsimp only
  exact ⟨by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, hprec, by omega, by omega, by omega, by omega,
    by omega, by omega⟩

private theorem baseQOpCatWrite_phase0 (a1 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (rDst outVal : ℕ)
    (isSub : Bool) (rdSt : BaseQReadState) (addSt : BaseQAddState) (cb : Bool) :
    baseQOpCatWrite (a1, (0, rDst, outVal, isSub, false), (rdSt, addSt)) cb = cb := rfl

private theorem baseQOpCatWrite_phase1 (a1 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (rDst outVal : ℕ)
    (isSub : Bool) (rdSt : BaseQReadState) (addSt : BaseQAddState) (cb : Bool) :
    baseQOpCatWrite (a1, (1, rDst, outVal, isSub, false), (rdSt, addSt)) cb = cb := rfl

/-- Helper: simulating `BaseQReadState` inside `BaseQOpState` during `phase = 0` or `phase = 1`. -/
private theorem baseQOp_sim_read (q B opMode dst src uVal phase : ℕ)
    (isSub : Bool) (rd0 : BaseQReadState) (addSt : BaseQAddState) (cat : ℤ → Bool)
    (hph : phase = 0 ∨ phase = 1) {T : ℕ}
    (hpre : ∀ t < T, baseQReadDone (baseQReadRun cat rd0 t) = false) :
    ∀ t < T,
      baseQOpRun ((q, B, opMode, dst, src, uVal), (phase, 0, 0, isSub, false),
        (rd0, addSt)) cat t =
      (((q, B, opMode, dst, src, uVal), (phase, 0, 0, isSub, false),
        (baseQReadRun cat rd0 t, addSt)), cat) := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [baseQOpRun_succ, ih (by omega)]
    have hdone : baseQReadDone (baseQReadRun cat rd0 (t + 1)) = false := hpre (t + 1) ht
    have hstep_eq : baseQReadStep (baseQReadRun cat rd0 t)
        (cat (baseQReadCatIdx (baseQReadRun cat rd0 t) : ℤ)) =
        baseQReadRun cat rd0 (t + 1) := by
      rw [baseQReadRun_succ]
    rcases hph with rfl | rfl
    · simp only [baseQOpStepCfg, baseQOpDone, Bool.false_eq_true, ↓reduceIte, baseQOpCatIdx,
        Nat.zero_lt_two, baseQOpCatWrite_phase0, Function.update_eq_self, baseQOpStep,
        hstep_eq, hdone]
    · simp only [baseQOpStepCfg, baseQOpDone, Bool.false_eq_true, ↓reduceIte, baseQOpCatIdx,
        show (1 : ℕ) < 2 by decide, baseQOpCatWrite_phase1, Function.update_eq_self,
        baseQOpStep, show (1 : ℕ) ≠ 0 by decide, hstep_eq, hdone]

/-- Helper: simulating `BaseQAddState` inside `BaseQOpState` while `phase = 2`. -/
private theorem baseQOp_sim_add (q B opMode dst src uVal rDst outVal : ℕ)
    (isSub : Bool) (rdSt : BaseQReadState) (add0 : BaseQAddState) (cat : ℤ → Bool) {T : ℕ}
    (hpre : ∀ t < T, baseQAddDone (baseQAddRun add0 cat t).1 = false) :
    ∀ t < T,
      baseQOpRun ((q, B, opMode, dst, src, uVal), (2, rDst, outVal, isSub, false),
        (rdSt, add0)) cat t =
      (((q, B, opMode, dst, src, uVal), (2, rDst, outVal, isSub, false),
        (rdSt, (baseQAddRun add0 cat t).1)), (baseQAddRun add0 cat t).2) := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [baseQOpRun_succ, ih (by omega)]
    have hpre_t : baseQAddDone (baseQAddRun add0 cat t).1 = false := hpre t (by omega)
    have hpre_s : baseQAddDone (baseQAddRun add0 cat (t + 1)).1 = false := hpre (t + 1) ht
    have hadd_succ : baseQAddRun add0 cat (t + 1) =
        (baseQAddStep (baseQAddRun add0 cat t).1
          ((baseQAddRun add0 cat t).2 (baseQAddCatIdx (baseQAddRun add0 cat t).1 : ℤ)),
         Function.update (baseQAddRun add0 cat t).2 (baseQAddCatIdx (baseQAddRun add0 cat t).1 : ℤ)
          (baseQAddCatWrite (baseQAddRun add0 cat t).1
            ((baseQAddRun add0 cat t).2 (baseQAddCatIdx (baseQAddRun add0 cat t).1 : ℤ)))) := by
      rw [baseQAddRun_succ, baseQAddStepCfg_of_not_done hpre_t]
    have hst_s : baseQAddStep (baseQAddRun add0 cat t).1
        ((baseQAddRun add0 cat t).2 (baseQAddCatIdx (baseQAddRun add0 cat t).1 : ℤ)) =
        (baseQAddRun add0 cat (t + 1)).1 := by simpa using congrArg Prod.fst hadd_succ.symm
    have hcat_s : Function.update (baseQAddRun add0 cat t).2
        (baseQAddCatIdx (baseQAddRun add0 cat t).1 : ℤ)
        (baseQAddCatWrite (baseQAddRun add0 cat t).1
          ((baseQAddRun add0 cat t).2 (baseQAddCatIdx (baseQAddRun add0 cat t).1 : ℤ))) =
        (baseQAddRun add0 cat (t + 1)).2 := by simpa using congrArg Prod.snd hadd_succ.symm
    simp only [baseQOpStepCfg, baseQOpDone, Bool.false_eq_true, ↓reduceIte, baseQOpCatIdx,
      lt_irrefl, baseQOpCatWrite, Bool.not_false, decide_true, Bool.and_self, baseQOpStep,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, hst_s, hcat_s, hpre_s]

/-- **Correctness of `BaseQOpState`**: executes any of the three base-`q` catalytic register
operations (`opMode = 0`: read `R[dst]`; `opMode = 1`: `R[dst] ← R[dst] ± uVal (mod q)`;
`opMode = 2`: `R[dst] ← R[dst] ± R[src] (mod q)`) on `B = baseQBits q m` catalytic bits holding
`x < q ^ m`, accessing only indices `< B` and keeping every workspace field bounded by
`baseQFieldCap q m`. -/
theorem baseQOp_correct {q m opMode dst src uVal : ℕ} (isSub : Bool)
    (hq : 2 ≤ q) (hm : 1 ≤ m) (hop : opMode ≤ 2) (hdst : dst < m) (hsrc : src < m)
    (hu : uVal < q) (cat : ℤ → Bool) (hx : catReadNat cat (baseQBits q m) < q ^ m) :
    let B := baseQBits q m
    let x := catReadNat cat B
    let uEff := if opMode = 2 then (x / q ^ src) % q else uVal
    let x' := if opMode = 0 then x else baseQUpdateVal q x dst uEff isSub
    let st0 := baseQOpInit q B opMode dst src uVal isSub
    ∃ T,
      baseQOpDone (baseQOpRun st0 cat T).1 = true ∧
      (∀ t < T, baseQOpDone (baseQOpRun st0 cat t).1 = false ∧
        baseQOpCatIdx (baseQOpRun st0 cat t).1 < B) ∧
      (∀ t ≤ T, BaseQOpBounded (baseQFieldCap q m) (baseQOpRun st0 cat t).1) ∧
      (baseQOpRun st0 cat T).2 = catWriteNat cat B x' ∧
      (opMode = 0 → baseQOpOut (baseQOpRun st0 cat T).1 = (x / q ^ dst) % q) := by
  dsimp only
  set B := baseQBits q m
  set x := catReadNat cat B
  set cap := baseQFieldCap q m
  have hBpos : 1 ≤ B := baseQBits_pos hq hm
  have hqm_le : q ^ m ≤ 2 ^ B := Nat.le_pow_clog one_lt_two (q ^ m)
  have harith := baseQFieldCap_arith hq hm
  dsimp only at harith
  have hadd0_bnd : BaseQAddBounded cap (baseQAddInit 0 0 0 0 false) :=
    baseQAddInit_zero_bounded hq hm
  have hrun_from_phase1 : ∀ (uEff : ℕ) (huEff : uEff < q),
      let st1 : BaseQOpState :=
        ((q, B, opMode, dst, src, uEff), (1, 0, 0, isSub, false),
          (baseQReadInit q B dst, baseQAddInit 0 0 0 0 false))
      let x' := if opMode = 0 then x else baseQUpdateVal q x dst uEff isSub
      ∃ T1,
        baseQOpDone (baseQOpRun st1 cat T1).1 = true ∧
        (∀ t < T1, baseQOpDone (baseQOpRun st1 cat t).1 = false ∧
          baseQOpCatIdx (baseQOpRun st1 cat t).1 < B ∧
          BaseQOpBounded cap (baseQOpRun st1 cat t).1) ∧
        BaseQOpBounded cap (baseQOpRun st1 cat T1).1 ∧
        (baseQOpRun st1 cat T1).2 = catWriteNat cat B x' ∧
        (opMode = 0 → baseQOpOut (baseQOpRun st1 cat T1).1 = (x / q ^ dst) % q) := by
    intro uEff huEff
    dsimp only
    set st1 : BaseQOpState :=
      ((q, B, opMode, dst, src, uEff), (1, 0, 0, isSub, false),
        (baseQReadInit q B dst, baseQAddInit 0 0 0 0 false))
    obtain ⟨Tr, hrDone, hrPre, hrBnd, hrOut⟩ := baseQRead_correct hq hm hdst cat hx
    have hrDone' : baseQReadDone (baseQReadRun cat (baseQReadInit q B dst) Tr) = true := hrDone
    have hrOut' : baseQReadOut (baseQReadRun cat (baseQReadInit q B dst) Tr) = (x / q ^ dst) % q :=
      hrOut
    have hTr_pos : 0 < Tr := by
      by_contra h0
      have hTr0 : Tr = 0 := by omega
      rw [hTr0, baseQReadRun_zero, baseQReadInit_eq, baseQReadDone_eq] at hrDone'
      exact Bool.false_ne_true hrDone'
    have hsim1 := baseQOp_sim_read q B opMode dst src uEff 1 isSub
      (baseQReadInit q B dst) (baseQAddInit 0 0 0 0 false) cat (Or.inr rfl)
      (fun t ht => (hrPre t ht).1)
    have hpre1 : ∀ t < Tr,
        baseQOpDone (baseQOpRun st1 cat t).1 = false ∧
        baseQOpCatIdx (baseQOpRun st1 cat t).1 < B ∧
        BaseQOpBounded cap (baseQOpRun st1 cat t).1 := by
      intro t ht
      rw [hsim1 t ht]
      simp only [baseQOpDone, baseQOpCatIdx, Bool.false_eq_true, ↓reduceIte,
        show (1 : ℕ) < 2 by decide]
      refine ⟨trivial, (hrPre t ht).2, ?_⟩
      dsimp only [BaseQOpBounded]
      exact ⟨harith.1, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, hrBnd t ht.le, hadd0_bnd⟩
    have hstepTr : baseQOpRun st1 cat Tr =
        baseQOpStepCfg (baseQOpRun st1 cat (Tr - 1)) := by
      rw [← baseQOpRun_succ, Nat.sub_add_cancel hTr_pos]
    rw [hsim1 (Tr - 1) (by omega)] at hstepTr
    have hrd_step : baseQReadStep (baseQReadRun cat (baseQReadInit q B dst) (Tr - 1))
        (cat (baseQReadCatIdx (baseQReadRun cat (baseQReadInit q B dst) (Tr - 1)) : ℤ)) =
        baseQReadRun cat (baseQReadInit q B dst) Tr := by
      rw [← baseQReadRun_succ, Nat.sub_add_cancel hTr_pos]
    simp only [baseQOpStepCfg, baseQOpDone, Bool.false_eq_true, ↓reduceIte,
      baseQOpCatIdx, show (1 : ℕ) < 2 by decide, baseQOpCatWrite_phase1,
      Function.update_eq_self, baseQOpStep, show (1 : ℕ) ≠ 0 by decide,
      hrd_step, hrDone', hrOut'] at hstepTr
    set r := (x / q ^ dst) % q
    have hr_lt : r < q := Nat.mod_lt _ (by omega)
    by_cases hop0 : opMode = 0
    · simp only [hop0, ↓reduceIte] at hstepTr ⊢
      refine ⟨Tr, by rw [hstepTr]; rfl, hpre1, ?_, ?_, fun _ => by rw [hstepTr]; rfl⟩
      · rw [hstepTr]
        dsimp only [BaseQOpBounded]
        exact ⟨harith.1, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, hrBnd Tr le_rfl, hadd0_bnd⟩
      · rw [hstepTr]; exact (catWriteNat_catReadNat cat B).symm
    · simp only [hop0, ↓reduceIte, Nat.mod_eq_of_lt huEff] at hstepTr ⊢
      set subEff : Bool := if isSub then decide (uEff < r + 1) else !decide (r + uEff < q)
      set cEff : ℕ :=
        if isSub then (if uEff < r + 1 then uEff else q - uEff)
        else (if r + uEff < q then uEff else q - uEff)
      have hcEff_lt : cEff < q := by
        dsimp only [cEff]; cases isSub <;> split_ifs <;> omega
      have hvalid_add : if subEff then cEff * q ^ dst ≤ x else x + cEff * q ^ dst < 2 ^ B := by
        dsimp only [subEff, cEff]
        cases isSub
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : r + uEff < q
          · simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact lt_of_lt_of_le (add_mul_pow_lt_of_digit_add_lt (by omega) hdst hx hlt) hqm_le
          · simp only [hlt, decide_false, Bool.not_false, ↓reduceIte]
            exact mul_pow_le_of_le_digit (by omega)
        · simp only [↓reduceIte]
          by_cases hle : uEff < r + 1
          · simp only [hle, decide_true, ↓reduceIte]
            exact mul_pow_le_of_le_digit (by omega)
          · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact lt_of_lt_of_le
              (add_mul_pow_lt_of_digit_add_lt (by omega) hdst hx (by omega)) hqm_le
      have hval_eq : (if subEff then x - cEff * q ^ dst else x + cEff * q ^ dst) =
          baseQUpdateVal q x dst uEff isSub := by
        rw [baseQUpdateVal_eq]
        dsimp only [subEff, cEff]
        change (if (if isSub = true then decide (uEff < r + 1) else !decide (r + uEff < q)) = true
            then x - (if isSub = true then if uEff < r + 1 then uEff else q - uEff
              else if r + uEff < q then uEff else q - uEff) * q ^ dst
            else x + (if isSub = true then if uEff < r + 1 then uEff else q - uEff
              else if r + uEff < q then uEff else q - uEff) * q ^ dst) =
          if isSub = true then if uEff ≤ r then x - uEff * q ^ dst else x + (q - uEff) * q ^ dst
          else if r + uEff < q then x + uEff * q ^ dst else x - (q - uEff) * q ^ dst
        cases isSub
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : r + uEff < q
          · simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          · simp only [hlt, decide_false, Bool.not_false, ↓reduceIte]
        · simp only [↓reduceIte]
          by_cases hle : uEff ≤ r
          · have hlt' : uEff < r + 1 := by omega
            simp only [hle, hlt', decide_true, ↓reduceIte]
          · have hlt' : ¬ uEff < r + 1 := by omega
            simp only [hle, hlt', decide_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨Ta, haDone, haPre, haBnd, haCat⟩ :=
        baseQAdd_correct subEff hq hm hdst hcEff_lt cat hx hvalid_add
      have hTa_pos : 0 < Ta := by
        by_contra h0
        have hTa0 : Ta = 0 := by omega
        rw [hTa0, baseQAddRun_zero, baseQAddInit_eq, baseQAddDone_eq] at haDone
        exact Bool.false_ne_true haDone
      set rdEnd := baseQReadRun cat (baseQReadInit q B dst) Tr
      set add0 := baseQAddInit q B dst cEff subEff
      have hsim2 := baseQOp_sim_add q B opMode dst src uEff r r isSub rdEnd add0 cat
        (fun t ht => (haPre t ht).1)
      have hstepTa : baseQOpRun
          ((q, B, opMode, dst, src, uEff), (2, r, r, isSub, false), (rdEnd, add0)) cat Ta =
          (((q, B, opMode, dst, src, uEff), (2, r, r, isSub, true),
            (rdEnd, (baseQAddRun add0 cat Ta).1)), (baseQAddRun add0 cat Ta).2) := by
        have hTa_eq : Ta = (Ta - 1) + 1 := by omega
        conv_lhs => rw [hTa_eq, baseQOpRun_succ]
        rw [hsim2 (Ta - 1) (by omega)]
        have hpre_last : baseQAddDone (baseQAddRun add0 cat (Ta - 1)).1 = false :=
          (haPre (Ta - 1) (by omega)).1
        have hadd_last : baseQAddRun add0 cat Ta =
            (baseQAddStep (baseQAddRun add0 cat (Ta - 1)).1
              ((baseQAddRun add0 cat (Ta - 1)).2
                (baseQAddCatIdx (baseQAddRun add0 cat (Ta - 1)).1 : ℤ)),
             Function.update (baseQAddRun add0 cat (Ta - 1)).2
              (baseQAddCatIdx (baseQAddRun add0 cat (Ta - 1)).1 : ℤ)
              (baseQAddCatWrite (baseQAddRun add0 cat (Ta - 1)).1
                ((baseQAddRun add0 cat (Ta - 1)).2
                  (baseQAddCatIdx (baseQAddRun add0 cat (Ta - 1)).1 : ℤ)))) := by
          conv_lhs => rw [hTa_eq, baseQAddRun_succ, baseQAddStepCfg_of_not_done hpre_last]
        have hst_last : baseQAddStep (baseQAddRun add0 cat (Ta - 1)).1
            ((baseQAddRun add0 cat (Ta - 1)).2
              (baseQAddCatIdx (baseQAddRun add0 cat (Ta - 1)).1 : ℤ)) =
            (baseQAddRun add0 cat Ta).1 := by simpa using congrArg Prod.fst hadd_last.symm
        have hcat_last : Function.update (baseQAddRun add0 cat (Ta - 1)).2
            (baseQAddCatIdx (baseQAddRun add0 cat (Ta - 1)).1 : ℤ)
            (baseQAddCatWrite (baseQAddRun add0 cat (Ta - 1)).1
              ((baseQAddRun add0 cat (Ta - 1)).2
                (baseQAddCatIdx (baseQAddRun add0 cat (Ta - 1)).1 : ℤ))) =
            (baseQAddRun add0 cat Ta).2 := by simpa using congrArg Prod.snd hadd_last.symm
        simp only [baseQOpStepCfg, baseQOpDone, Bool.false_eq_true, ↓reduceIte, baseQOpCatIdx,
          lt_irrefl, baseQOpCatWrite, Bool.not_false, decide_true, Bool.and_self, baseQOpStep,
          show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, hst_last, hcat_last, haDone]
      have htot : baseQOpRun st1 cat (Tr + Ta) =
          (((q, B, opMode, dst, src, uEff), (2, r, r, isSub, true),
            (rdEnd, (baseQAddRun add0 cat Ta).1)), (baseQAddRun add0 cat Ta).2) := by
        rw [baseQOpRun_add, hstepTr]
        exact hstepTa
      refine ⟨Tr + Ta, by rw [htot]; rfl, fun t ht => ?_, ?_, ?_, fun h => False.elim h⟩
      · rcases lt_or_ge t Tr with hlt | hge
        · exact hpre1 t hlt
        · rw [show t = Tr + (t - Tr) by omega, baseQOpRun_add, hstepTr, hsim2 (t - Tr) (by omega)]
          refine ⟨rfl, ?_, ?_⟩
          · simp only [baseQOpCatIdx, Bool.false_eq_true, ↓reduceIte, lt_irrefl]
            exact (haPre (t - Tr) (by omega)).2
          · dsimp only [BaseQOpBounded]
            exact ⟨harith.1, by omega, by omega, by omega, by omega, by omega,
              by omega, by omega, by omega, hrBnd Tr le_rfl, haBnd (t - Tr) (by omega)⟩
      · rw [htot]
        dsimp only [BaseQOpBounded]
        exact ⟨harith.1, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, hrBnd Tr le_rfl, haBnd Ta le_rfl⟩
      · rw [htot, haCat, hval_eq]
  by_cases hop2 : opMode = 2
  · simp only [hop2, ↓reduceIte]
    have hinit2 : baseQOpInit q B 2 dst src uVal isSub =
        ((q, B, 2, dst, src, uVal), (0, 0, 0, isSub, false),
          (baseQReadInit q B src, baseQAddInit 0 0 0 0 false)) := by
      simp [baseQOpInit]
    rw [hinit2]
    obtain ⟨Ts, hsDone, hsPre, hsBnd, hsOut⟩ := baseQRead_correct hq hm hsrc cat hx
    have hsDone' : baseQReadDone (baseQReadRun cat (baseQReadInit q B src) Ts) = true := hsDone
    have hsOut' : baseQReadOut (baseQReadRun cat (baseQReadInit q B src) Ts) = (x / q ^ src) % q :=
      hsOut
    have hTs_pos : 0 < Ts := by
      by_contra h0
      have hTs0 : Ts = 0 := by omega
      rw [hTs0, baseQReadRun_zero, baseQReadInit_eq, baseQReadDone_eq] at hsDone'
      exact Bool.false_ne_true hsDone'
    have hsim0 := baseQOp_sim_read q B 2 dst src uVal 0 isSub
      (baseQReadInit q B src) (baseQAddInit 0 0 0 0 false) cat (Or.inl rfl)
      (fun t ht => (hsPre t ht).1)
    set st0' : BaseQOpState :=
      ((q, B, 2, dst, src, uVal), (0, 0, 0, isSub, false),
        (baseQReadInit q B src, baseQAddInit 0 0 0 0 false))
    have hstepTs : baseQOpRun st0' cat Ts =
        (((q, B, 2, dst, src, (x / q ^ src) % q), (1, 0, 0, isSub, false),
          (baseQReadInit q B dst, baseQAddInit 0 0 0 0 false)), cat) := by
      rw [show Ts = (Ts - 1) + 1 by omega, baseQOpRun_succ, hsim0 (Ts - 1) (by omega)]
      have hrd_step : baseQReadStep (baseQReadRun cat (baseQReadInit q B src) (Ts - 1))
          (cat (baseQReadCatIdx (baseQReadRun cat (baseQReadInit q B src) (Ts - 1)) : ℤ)) =
          baseQReadRun cat (baseQReadInit q B src) Ts := by
        rw [← baseQReadRun_succ, Nat.sub_add_cancel hTs_pos]
      simp only [baseQOpStepCfg, baseQOpDone, Bool.false_eq_true, ↓reduceIte, baseQOpCatIdx,
        Nat.zero_lt_two, baseQOpCatWrite_phase0, Function.update_eq_self,
        baseQOpStep, hrd_step, hsDone', hsOut']
    have huSrc : (x / q ^ src) % q < q := Nat.mod_lt _ (by omega)
    obtain ⟨T1, h1Done, h1Pre, h1Bnd, h1Cat, _⟩ := hrun_from_phase1 ((x / q ^ src) % q) huSrc
    simp only [hop2, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte] at h1Done h1Pre h1Bnd h1Cat
    refine ⟨Ts + T1, ?_, fun t ht => ?_, fun t ht => ?_, ?_, fun h => by omega⟩
    · rw [baseQOpRun_add, hstepTs]; exact h1Done
    · rcases lt_or_ge t Ts with hlt | hge
      · rw [hsim0 t hlt]
        simp only [baseQOpDone, baseQOpCatIdx, Bool.false_eq_true, ↓reduceIte, Nat.zero_lt_two]
        exact ⟨trivial, (hsPre t hlt).2⟩
      · rw [show t = Ts + (t - Ts) by omega, baseQOpRun_add, hstepTs]
        exact ⟨(h1Pre (t - Ts) (by omega)).1, (h1Pre (t - Ts) (by omega)).2.1⟩
    · rcases lt_or_ge t Ts with hlt | hge
      · rw [hsim0 t hlt]
        dsimp only [BaseQOpBounded]
        exact ⟨harith.1, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, hsBnd t hlt.le, hadd0_bnd⟩
      · rw [show t = Ts + (t - Ts) by omega, baseQOpRun_add, hstepTs]
        rcases lt_or_eq_of_le (show t - Ts ≤ T1 by omega) with hlt' | heq'
        · exact (h1Pre (t - Ts) hlt').2.2
        · rw [heq']; exact h1Bnd
    · rw [baseQOpRun_add, hstepTs]; exact h1Cat
  · simp only [hop2, ↓reduceIte]
    have hinit1 : baseQOpInit q B opMode dst src uVal isSub =
        ((q, B, opMode, dst, src, uVal), (1, 0, 0, isSub, false),
          (baseQReadInit q B dst, baseQAddInit 0 0 0 0 false)) := by
      simp [baseQOpInit, hop2]
    rw [hinit1]
    obtain ⟨T1, h1Done, h1Pre, h1Bnd, h1Cat, h1Out⟩ := hrun_from_phase1 uVal hu
    refine ⟨T1, h1Done, fun t ht => ⟨(h1Pre t ht).1, (h1Pre t ht).2.1⟩, fun t ht => ?_,
      h1Cat, h1Out⟩
    rcases lt_or_eq_of_le ht with hlt | rfl
    · exact (h1Pre t hlt).2.2
    · exact h1Bnd

/-! ### Part 4: Appendix A Lemma — In-Place Register Update Theorem -/

/-- **Appendix A Lemma (In-Place Register Operations on `⌈m log₂ q⌉` Catalytic Bits)**:
Given `m ≥ 1` registers `r : Fin m → Fin q` (`q ≥ 2`) encoded in
`B = baseQBits q m = Nat.clog 2 (q ^ m)` catalytic bits as `catWriteNat cat B (baseQEncode q m r)`,
`BaseQOpState` performs:
* `opMode = 0`: read `R[dst]` without changing `cat`, returning `(r ⟨dst, hdst⟩).val`;
* `opMode = 1`: in-place update `R[dst] ← R[dst] ± c (mod q)` preserving every `R[j]` (`j ≠ dst`);
* `opMode = 2`: in-place update `R[dst] ← R[dst] ± R[src] (mod q)` preserving every `R[j]`
  (`j ≠ dst`);
while touching only catalytic bits `0 .. B - 1` and keeping every workspace state within
`O(log q + log m)` bits. -/
theorem appendixA_register_update_inPlace {q m opMode dst src c : ℕ} (isSub : Bool)
    (hq : 2 ≤ q) (hm : 1 ≤ m) (hop : opMode ≤ 2) (hdst : dst < m) (hsrc : src < m) (hc : c < q)
    (r : Fin m → Fin q) (cat : ℤ → Bool) :
    let B := baseQBits q m
    let cat0 := catWriteNat cat B (baseQEncode q m r)
    let st0 := baseQOpInit q B opMode dst src c isSub
    let uEff := if opMode = 2 then (r ⟨src, hsrc⟩).val else c
    let r' : Fin m → Fin q := fun j =>
      if opMode = 0 then r j
      else if j.val = dst then
        ⟨if isSub then ((r j).val + q - uEff) % q else ((r j).val + uEff) % q,
         by split_ifs <;> exact Nat.mod_lt _ (by omega)⟩
      else r j
    ∃ T,
      baseQOpDone (baseQOpRun st0 cat0 T).1 = true ∧
      (∀ t < T, baseQOpDone (baseQOpRun st0 cat0 t).1 = false ∧
        baseQOpCatIdx (baseQOpRun st0 cat0 t).1 < B) ∧
      (∀ t ≤ T, (encBaseQOpState (baseQOpRun st0 cat0 t).1).length ≤
        307200 * (Nat.log2 q + Nat.log2 m + 1) + 516096) ∧
      (baseQOpRun st0 cat0 T).2 = catWriteNat cat B (baseQEncode q m r') ∧
      (opMode = 0 → baseQOpOut (baseQOpRun st0 cat0 T).1 = (r ⟨dst, hdst⟩).val) := by
  dsimp only
  set B := baseQBits q m
  set x := baseQEncode q m r
  set cat0 := catWriteNat cat B x
  have hq0 : 0 < q := by omega
  have hx_lt : x < q ^ m := baseQEncode_lt hq0 r
  have hqm_le : q ^ m ≤ 2 ^ B := Nat.le_pow_clog one_lt_two (q ^ m)
  have hx_2B : x < 2 ^ B := lt_of_lt_of_le hx_lt hqm_le
  have hread0 : catReadNat cat0 B = x := catReadNat_catWriteNat hx_2B
  have hsrc_val : (x / q ^ src) % q = (r ⟨src, hsrc⟩).val :=
    congrArg Fin.val (baseQDecode_baseQEncode hq0 r ⟨src, hsrc⟩)
  have hdst_val : (x / q ^ dst) % q = (r ⟨dst, hdst⟩).val :=
    congrArg Fin.val (baseQDecode_baseQEncode hq0 r ⟨dst, hdst⟩)
  obtain ⟨T, hDone, hPre, hBnd, hCat, hOut⟩ :=
    baseQOp_correct isSub hq hm hop hdst hsrc hc cat0 (by rw [hread0]; exact hx_lt)
  rw [hread0, hsrc_val] at hCat
  rw [hread0, hdst_val] at hOut
  set uEff := if opMode = 2 then (r ⟨src, hsrc⟩).val else c
  have huEff_lt : uEff < q := by
    dsimp only [uEff]; split_ifs
    · exact (r ⟨src, hsrc⟩).isLt
    · exact hc
  let r' : Fin m → Fin q := fun j =>
    if opMode = 0 then r j
    else if j.val = dst then
      ⟨if isSub then ((r j).val + q - uEff) % q else ((r j).val + uEff) % q,
       by split_ifs <;> exact Nat.mod_lt _ hq0⟩
    else r j
  have hEnc_eq : baseQEncode q m r' =
      (if opMode = 0 then x else baseQUpdateVal q x dst uEff isSub) := by
    by_cases hop0 : opMode = 0
    · simp [hop0, r', x]
    · simp only [hop0, ↓reduceIte]
      obtain ⟨hupd_lt, hupd_dec⟩ := baseQUpdateVal_spec hq0 hdst hx_lt huEff_lt isSub
      rw [← baseQEncode_baseQDecode hq0 hupd_lt]
      congr 1; funext j
      rw [hupd_dec j]
      have hdec_j : baseQDecode q m hq0 x j = r j := baseQDecode_baseQEncode hq0 r j
      dsimp only [r']
      simp only [hop0, ↓reduceIte, hdec_j]
  refine ⟨T, hDone, hPre, fun t ht => ?_, ?_, hOut⟩
  · have h1 := length_encBaseQOpState_of_bounded (hBnd t ht)
    have h2 := length_encNat_le_of_le_baseQFieldCap (q := q) (m := m) le_rfl
    dsimp only [B] at h1 ⊢
    omega
  · rw [hCat, catWriteNat_catWriteNat, ← hEnc_eq]

end Papers.arxiv_2602_21088
