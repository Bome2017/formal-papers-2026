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

public import Papers.arxiv_2602_21088.ProgPModEngine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Catalytic Algorithm 2 Engine (`Alg2ModState`)

Implements the full 10-stage catalytic Algorithm 2 (`N_ℓ(s, t) mod q` with exact catalyst
restoration for arbitrary initial catalytic tape `cat : ℤ → Bool`) against an abstract binary
edge oracle `edge : ℕ → ℕ → Bool`:

* Stage 0: 1-bit MSB flip clearing `cat (B - 1)` so the `B`-bit catalytic prefix lies in
  `[0, q ^ m)` (`Appendix A`).
* Stages 1–8: `P^{(ℓ)}_{s,t}`, read `α₀ = V[λ_t]`, `(P^{(ℓ)}_{s,t})^{-1}`, `U[λ_s] ← U[λ_s] + 1`,
  `P^{(ℓ)}_{s,t}`, read `α₁ = V[λ_t]`, `(P^{(ℓ)}_{s,t})^{-1}`, `U[λ_s] ← U[λ_s] - 1`.
* Stage 9: restore `cat (B - 1)` to its saved bit and output `(α₁ + q - α₀) % q`.

## Main definitions

* `Papers.arxiv_2602_21088.Alg2ModState`, `encAlg2ModState`, `alg2ModInit`, `alg2ModStep`,
  `alg2ModCatIdx`, `alg2ModCatWrite`, `alg2ModEdgeQuery`, `alg2ModDone`, `alg2ModOut`,
  `alg2ModRun`, `Alg2ModBounded`.

## Main results

* `Papers.arxiv_2602_21088.alg2ModInit_inSpace`, `alg2ModCatIdx_inSpace`,
  `alg2ModCatWrite_inSpace`, `alg2ModEdgeQuery_inSpace`, `alg2ModStep_inSpace`.
* `Papers.arxiv_2602_21088.length_encAlg2ModState_of_bounded`.
* `Papers.arxiv_2602_21088.alg2Mod_correct`: exact computation of `walkCount adj ℓ s t % q`
  with exact catalyst restoration on arbitrary `cat : ℤ → Bool`.
-/

public section

namespace Papers.arxiv_2602_21088

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-! ### Part 1: State Machine Definition (`Alg2ModState`) -/

/-- Constant parameters `((n, s, t, ℓ, k, q), (r, blk, B))` of `Alg2ModState`. -/
abbrev Alg2Params := (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

/-- Binary encoding of `Alg2Params`. -/
@[expose] def encAlg2Params : Alg2Params ↪ List Bool :=
  encPair encNat6 encNat3

/-- Control fields `((stage, α₀, α₁, outVal), (msbSaved, done))` of `Alg2ModState`. -/
abbrev Alg2Ctrl := (ℕ × ℕ × ℕ × ℕ) × (Bool × Bool)

/-- Binary encoding of `Alg2Ctrl`. -/
@[expose] def encAlg2Ctrl : Alg2Ctrl ↪ List Bool :=
  encPair encNat4 (encPair encBool encBool)

/-- Full workspace state of the 10-stage catalytic Algorithm 2 engine. -/
abbrev Alg2ModState := Alg2Params × Alg2Ctrl × (ProgPModState × BaseQOpState)

/-- Binary encoding of `Alg2ModState`. -/
@[expose] def encAlg2ModState : Alg2ModState ↪ List Bool :=
  encPair encAlg2Params (encPair encAlg2Ctrl (encPair encProgPModState encBaseQOpState))

/-- Initialize `Alg2ModState` for parameters `(n, s, t, ℓ, k, q, r, blk, B)`. -/
@[expose] def alg2ModInit (n s t ℓ k q r blk B : ℕ) : Alg2ModState :=
  (((n, s, t, ℓ, k, q), (r, blk, B)),
   ((0, 0, 0, 0), (false, false)),
   (progPModInit 0 0 0 0 0 0 0 0 0 false, baseQOpInit 0 0 0 0 0 0 false))

theorem alg2ModInit_eq (n s t ℓ k q r blk B : ℕ) :
    alg2ModInit n s t ℓ k q r blk B =
      (((n, s, t, ℓ, k, q), (r, blk, B)),
       ((0, 0, 0, 0), (false, false)),
       (progPModInit 0 0 0 0 0 0 0 0 0 false, baseQOpInit 0 0 0 0 0 0 false)) := rfl

/-- Completion flag of `Alg2ModState`. -/
@[expose] def alg2ModDone (st : Alg2ModState) : Bool :=
  st.2.1.2.2

theorem alg2ModDone_eq (st : Alg2ModState) : alg2ModDone st = st.2.1.2.2 := rfl

theorem alg2ModDone_init (n s t ℓ k q r blk B : ℕ) :
    alg2ModDone (alg2ModInit n s t ℓ k q r blk B) = false := rfl

/-- Output value `(α₁ + q - α₀) % q = walkCount adj ℓ s t % q` upon completion. -/
@[expose] def alg2ModOut (st : Alg2ModState) : ℕ :=
  st.2.1.1.2.2.2

theorem alg2ModOut_eq (st : Alg2ModState) : alg2ModOut st = st.2.1.1.2.2.2 := rfl

/-- Whether `stage` is one of the four `ProgPModState` stages (`1, 3, 5, 7`). -/
@[expose] def alg2IsProgStage (stage : ℕ) : Bool :=
  decide (stage = 1) || decide (stage = 3) || decide (stage = 5) || decide (stage = 7)

/-- Active catalytic bit index accessed by `Alg2ModState`. -/
@[expose] def alg2ModCatIdx (st : Alg2ModState) : ℕ :=
  let B := st.1.2.2.2
  let stage := st.2.1.1.1
  let done := st.2.1.2.2
  if done then 0
  else if stage = 0 ∨ stage = 9 then B - 1
  else if alg2IsProgStage stage then progPModCatIdx st.2.2.1
  else baseQOpCatIdx st.2.2.2

/-- Catalytic bit written by `Alg2ModState` given currently read bit `cb`. -/
@[expose] def alg2ModCatWrite (st : Alg2ModState) (cb : Bool) : Bool :=
  let stage := st.2.1.1.1
  let msbSaved := st.2.1.2.1
  let done := st.2.1.2.2
  if done then cb
  else if stage = 0 then false
  else if stage = 9 then msbSaved
  else if alg2IsProgStage stage then progPModCatWrite st.2.2.1 cb
  else baseQOpCatWrite st.2.2.2 cb

/-- Edge query `(u, v)` (`u < n`, `v < n` whenever `1 ≤ n`) issued by `Alg2ModState`. -/
@[expose] def alg2ModEdgeQuery (st : Alg2ModState) : ℕ × ℕ :=
  if !st.2.1.2.2 && alg2IsProgStage st.2.1.1.1 then progPModEdgeQuery st.2.2.1 else (0, 0)

/-- One workspace transition step of `Alg2ModState` given `(edgeBit, catBit)`. -/
@[expose] def alg2ModStep (st : Alg2ModState) (edgeBit cb : Bool) : Alg2ModState :=
  let P := st.1
  let ((n, s, t, ℓ, k, q), (r, blk, B)) := P
  let ((stage, α₀, α₁, outVal), (msbSaved, done)) := st.2.1
  let (pSt, opSt) := st.2.2
  if done then st
  else if stage = 0 then
    (P, ((1, 0, 0, 0), (cb, false)), (progPModInit n s t ℓ k q r blk B true, opSt))
  else if stage = 1 then
    let p' := progPModStep pSt edgeBit cb
    if progPModDone p' then
      (P, ((2, α₀, α₁, outVal), (msbSaved, false)),
        (p', baseQOpInit q B 0 (blk + t / k) 0 0 false))
    else
      (P, ((1, α₀, α₁, outVal), (msbSaved, false)), (p', opSt))
  else if stage = 2 then
    let op' := baseQOpStep opSt cb
    if baseQOpDone op' then
      (P, ((3, baseQOpOut op', α₁, outVal), (msbSaved, false)),
        (progPModInit n s t ℓ k q r blk B false, op'))
    else
      (P, ((2, α₀, α₁, outVal), (msbSaved, false)), (pSt, op'))
  else if stage = 3 then
    let p' := progPModStep pSt edgeBit cb
    if progPModDone p' then
      (P, ((4, α₀, α₁, outVal), (msbSaved, false)),
        (p', baseQOpInit q B 1 (s / k) 0 1 false))
    else
      (P, ((3, α₀, α₁, outVal), (msbSaved, false)), (p', opSt))
  else if stage = 4 then
    let op' := baseQOpStep opSt cb
    if baseQOpDone op' then
      (P, ((5, α₀, α₁, outVal), (msbSaved, false)),
        (progPModInit n s t ℓ k q r blk B true, op'))
    else
      (P, ((4, α₀, α₁, outVal), (msbSaved, false)), (pSt, op'))
  else if stage = 5 then
    let p' := progPModStep pSt edgeBit cb
    if progPModDone p' then
      (P, ((6, α₀, α₁, outVal), (msbSaved, false)),
        (p', baseQOpInit q B 0 (blk + t / k) 0 0 false))
    else
      (P, ((5, α₀, α₁, outVal), (msbSaved, false)), (p', opSt))
  else if stage = 6 then
    let op' := baseQOpStep opSt cb
    if baseQOpDone op' then
      (P, ((7, α₀, baseQOpOut op', outVal), (msbSaved, false)),
        (progPModInit n s t ℓ k q r blk B false, op'))
    else
      (P, ((6, α₀, α₁, outVal), (msbSaved, false)), (pSt, op'))
  else if stage = 7 then
    let p' := progPModStep pSt edgeBit cb
    if progPModDone p' then
      (P, ((8, α₀, α₁, outVal), (msbSaved, false)),
        (p', baseQOpInit q B 1 (s / k) 0 1 true))
    else
      (P, ((7, α₀, α₁, outVal), (msbSaved, false)), (p', opSt))
  else if stage = 8 then
    let op' := baseQOpStep opSt cb
    if baseQOpDone op' then
      (P, ((9, α₀, α₁, outVal), (msbSaved, false)), (pSt, op'))
    else
      (P, ((8, α₀, α₁, outVal), (msbSaved, false)), (pSt, op'))
  else
    (P, ((9, α₀, α₁, (α₁ + q - α₀) % q), (msbSaved, true)), (pSt, opSt))

/-- Single joint `(state, cat)` transition step of `Alg2ModState`. -/
@[expose] def alg2ModStepCfg (edge : ℕ → ℕ → Bool) (cfg : Alg2ModState × (ℤ → Bool)) :
    Alg2ModState × (ℤ → Bool) :=
  if alg2ModDone cfg.1 then cfg
  else
    let q := alg2ModEdgeQuery cfg.1
    let idx := alg2ModCatIdx cfg.1
    let cb := cfg.2 (idx : ℤ)
    (alg2ModStep cfg.1 (edge q.1 q.2) cb,
      Function.update cfg.2 (idx : ℤ) (alg2ModCatWrite cfg.1 cb))

theorem alg2ModStepCfg_of_not_done (edge : ℕ → ℕ → Bool) {cfg : Alg2ModState × (ℤ → Bool)}
    (h : alg2ModDone cfg.1 = false) :
    alg2ModStepCfg edge cfg =
      (alg2ModStep cfg.1
          (edge (alg2ModEdgeQuery cfg.1).1 (alg2ModEdgeQuery cfg.1).2)
          (cfg.2 (alg2ModCatIdx cfg.1 : ℤ)),
       Function.update cfg.2 (alg2ModCatIdx cfg.1 : ℤ)
         (alg2ModCatWrite cfg.1 (cfg.2 (alg2ModCatIdx cfg.1 : ℤ)))) := by
  simp [alg2ModStepCfg, h]

/-- Joint `(state, cat)` run of `Alg2ModState` for `t` steps. -/
@[expose] def alg2ModRun (edge : ℕ → ℕ → Bool) (st : Alg2ModState) (cat : ℤ → Bool) (t : ℕ) :
    Alg2ModState × (ℤ → Bool) :=
  (alg2ModStepCfg edge)^[t] (st, cat)

theorem alg2ModRun_zero (edge : ℕ → ℕ → Bool) (st : Alg2ModState) (cat : ℤ → Bool) :
    alg2ModRun edge st cat 0 = (st, cat) := rfl

theorem alg2ModRun_succ (edge : ℕ → ℕ → Bool) (st : Alg2ModState) (cat : ℤ → Bool) (t : ℕ) :
    alg2ModRun edge st cat (t + 1) = alg2ModStepCfg edge (alg2ModRun edge st cat t) :=
  Function.iterate_succ_apply' _ _ _

theorem alg2ModRun_add (edge : ℕ → ℕ → Bool) (st : Alg2ModState) (cat : ℤ → Bool) (a b : ℕ) :
    alg2ModRun edge st cat (a + b) =
      alg2ModRun edge (alg2ModRun edge st cat a).1 (alg2ModRun edge st cat a).2 b := by
  unfold alg2ModRun; rw [add_comm, Function.iterate_add_apply]

/-! ### Part 2: Linear-Space Computability of `Alg2ModState` Transitions -/

private theorem budget_alg2IsProgStage {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {stage : α → ℕ} (hs : ComputableInSpace stage encIn encNat Bs) :
    ComputableInSpace (fun x => alg2IsProgStage (stage x)) encIn encBool Bs :=
  (budget_finite (encC := encBool)
    (fun p : (Bool × Bool) × (Bool × Bool) => p.1.1 || p.1.2 || p.2.1 || p.2.2)
    (budget_prod
      (budget_prod (budget_natEq hs (bNatConst 1)) (budget_natEq hs (bNatConst 3)))
      (budget_prod (budget_natEq hs (bNatConst 5)) (budget_natEq hs (bNatConst 7))))).of_enc_eq
    fun _ => rfl

theorem alg2ModInit_inSpace :
    ComputableInSpace
      (fun p : Alg2Params =>
        alg2ModInit p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2
          p.2.1 p.2.2.1 p.2.2.2)
      encAlg2Params encAlg2ModState fun p => (encAlg2Params p).length := by
  have hP := inSpace_id encAlg2Params
  have hctrl : ComputableInSpace (fun _ : Alg2Params => (((0, 0, 0, 0), (false, false)) : Alg2Ctrl))
      encAlg2Params encAlg2Ctrl fun p => (encAlg2Params p).length :=
    budget_const (((0, 0, 0, 0), (false, false)) : Alg2Ctrl)
  have hsub : ComputableInSpace
      (fun _ : Alg2Params =>
        (progPModInit 0 0 0 0 0 0 0 0 0 false, baseQOpInit 0 0 0 0 0 0 false))
      encAlg2Params (encPair encProgPModState encBaseQOpState) fun p => (encAlg2Params p).length :=
    budget_const (progPModInit 0 0 0 0 0 0 0 0 0 false, baseQOpInit 0 0 0 0 0 0 false)
  exact (budget_prod hP (budget_prod hctrl hsub)).of_enc_eq fun _ => rfl

theorem budget_alg2ModInit {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {n s t ℓ k q r blk B : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hs : ComputableInSpace s encIn encNat Bs)
    (ht : ComputableInSpace t encIn encNat Bs) (hℓ : ComputableInSpace ℓ encIn encNat Bs)
    (hk : ComputableInSpace k encIn encNat Bs) (hq : ComputableInSpace q encIn encNat Bs)
    (hr : ComputableInSpace r encIn encNat Bs) (hblk : ComputableInSpace blk encIn encNat Bs)
    (hB : ComputableInSpace B encIn encNat Bs) :
    ComputableInSpace (fun x => alg2ModInit (n x) (s x) (t x) (ℓ x) (k x) (q x)
      (r x) (blk x) (B x)) encIn encAlg2ModState Bs :=
  (budget_comp_linear alg2ModInit_inSpace
    (budget_prod (budget_prod hn (budget_prod hs (budget_prod ht (budget_prod hℓ
      (budget_prod hk hq))))) (budget_prod hr (budget_prod hblk hB)))).of_enc_eq fun _ => rfl

theorem alg2ModCatIdx_inSpace :
    ComputableInSpace alg2ModCatIdx encAlg2ModState encNat
      fun st => (encAlg2ModState st).length := by
  have hid := inSpace_id encAlg2ModState
  have hB := snd' (snd' (snd' (fst' hid)))
  have hctrl := fst' (snd' hid)
  have hstage := fst' (fst' hctrl)
  have hdone := snd' (snd' hctrl)
  have hpSt := fst' (snd' (snd' hid))
  have hopSt := snd' (snd' (snd' hid))
  have h09 := budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 || p.2)
    (budget_prod (budget_natEq hstage (bNatConst 0)) (budget_natEq hstage (bNatConst 9)))
  have hisP := budget_alg2IsProgStage hstage
  have hres := budget_ite hdone (bNatConst 0)
    (budget_ite h09 (budget_natPred hB)
      (budget_ite hisP (budget_progPModCatIdx hpSt) (budget_baseQOpCatIdx hopSt)))
  refine hres.of_enc_eq fun st => ?_
  rcases st with ⟨P, ⟨⟨stage, α₀, α₁, outVal⟩, ⟨msb, done⟩⟩, ⟨pSt, opSt⟩⟩
  dsimp only [alg2ModCatIdx, id]
  cases done
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : stage = 0
    · simp only [h0, true_or, ↓reduceIte, decide_true, Bool.true_or]
    · by_cases h9 : stage = 9
      · simp only [h9, or_true, ↓reduceIte, decide_true, Bool.or_true]
      · simp only [h0, h9, or_self, ↓reduceIte, decide_false, Bool.or_self, Bool.false_eq_true]
  · simp

theorem budget_alg2ModCatIdx {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {st : α → Alg2ModState} (hst : ComputableInSpace st encIn encAlg2ModState Bs) :
    ComputableInSpace (fun x => alg2ModCatIdx (st x)) encIn encNat Bs :=
  (budget_comp_linear alg2ModCatIdx_inSpace hst).of_enc_eq fun _ => rfl

theorem alg2ModCatWrite_inSpace :
    ComputableInSpace (fun p : Alg2ModState × Bool => alg2ModCatWrite p.1 p.2)
      (encPair encAlg2ModState encBool) encBool
      fun p => (encPair encAlg2ModState encBool p).length := by
  have hst := fst encAlg2ModState encBool
  have hcb := snd encAlg2ModState encBool
  have hctrl := fst' (snd' hst)
  have hstage := fst' (fst' hctrl)
  have hmsb := fst' (snd' hctrl); have hdone := snd' (snd' hctrl)
  have hpSt := fst' (snd' (snd' hst))
  have hopSt := snd' (snd' (snd' hst))
  have hisP := budget_alg2IsProgStage hstage
  have hres := budget_ite hdone hcb
    (budget_ite (budget_natEq hstage (bNatConst 0)) (bBoolConst false)
      (budget_ite (budget_natEq hstage (bNatConst 9)) hmsb
        (budget_ite hisP (budget_progPModCatWrite hpSt hcb) (budget_baseQOpCatWrite hopSt hcb))))
  refine hres.of_enc_eq fun p => ?_
  dsimp only [alg2ModCatWrite]
  simp only [decide_eq_true_eq]

theorem budget_alg2ModCatWrite {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {st : α → Alg2ModState} {cb : α → Bool}
    (hst : ComputableInSpace st encIn encAlg2ModState Bs)
    (hcb : ComputableInSpace cb encIn encBool Bs) :
    ComputableInSpace (fun x => alg2ModCatWrite (st x) (cb x)) encIn encBool Bs :=
  (budget_comp_linear (g := fun p : Alg2ModState × Bool => alg2ModCatWrite p.1 p.2)
    alg2ModCatWrite_inSpace (budget_prod hst hcb)).of_enc_eq fun _ => rfl

theorem alg2ModEdgeQuery_inSpace :
    ComputableInSpace alg2ModEdgeQuery encAlg2ModState encNat2
      fun st => (encAlg2ModState st).length := by
  have hid := inSpace_id encAlg2ModState
  have hctrl := fst' (snd' hid)
  have hstage := fst' (fst' hctrl)
  have hdone := snd' (snd' hctrl)
  have hpSt := fst' (snd' (snd' hid))
  have hcond := budget_finite (encC := encBool) (fun p : Bool × Bool => !p.1 && p.2)
    (budget_prod hdone (budget_alg2IsProgStage hstage))
  exact (budget_ite hcond (budget_progPModEdgeQuery hpSt)
    (budget_prod (bNatConst 0) (bNatConst 0))).of_enc_eq fun _ => rfl

theorem budget_alg2ModEdgeQuery {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {st : α → Alg2ModState} (hst : ComputableInSpace st encIn encAlg2ModState Bs) :
    ComputableInSpace (fun x => alg2ModEdgeQuery (st x)) encIn encNat2 Bs :=
  (budget_comp_linear alg2ModEdgeQuery_inSpace hst).of_enc_eq fun _ => rfl

theorem alg2ModStep_inSpace :
    ComputableInSpace (fun p : Alg2ModState × Bool × Bool => alg2ModStep p.1 p.2.1 p.2.2)
      (encPair encAlg2ModState (encPair encBool encBool)) encAlg2ModState
      fun p => (encPair encAlg2ModState (encPair encBool encBool) p).length := by
  let encIn := encPair encAlg2ModState (encPair encBool encBool)
  have hst := fst encAlg2ModState (encPair encBool encBool)
  have hbits := snd encAlg2ModState (encPair encBool encBool)
  have heb := fst' hbits; have hcb := snd' hbits
  have hP := fst' hst; have hP1 := fst' hP; have hP2 := snd' hP
  have hn := fst' hP1; have hs := fst' (snd' hP1); have ht := fst' (snd' (snd' hP1))
  have hℓ := fst' (snd' (snd' (snd' hP1))); have hk := fst' (snd' (snd' (snd' (snd' hP1))))
  have hq := snd' (snd' (snd' (snd' (snd' hP1))))
  have hr := fst' hP2; have hblk := fst' (snd' hP2); have hB := snd' (snd' hP2)
  have hctrl := fst' (snd' hst); have hsub := snd' (snd' hst)
  have hstage := fst' (fst' hctrl); have hα₀ := fst' (snd' (fst' hctrl))
  have hα₁ := fst' (snd' (snd' (fst' hctrl))); have hout := snd' (snd' (snd' (fst' hctrl)))
  have hmsb := fst' (snd' hctrl); have hdone := snd' (snd' hctrl)
  have hpSt := fst' hsub; have hopSt := snd' hsub
  have hmk (cs ca0 ca1 co : Alg2ModState × Bool × Bool → ℕ)
      (cmsb cd : Alg2ModState × Bool × Bool → Bool)
      (cp : Alg2ModState × Bool × Bool → ProgPModState)
      (cop : Alg2ModState × Bool × Bool → BaseQOpState)
      (is : ComputableInSpace cs encIn encNat fun p => (encIn p).length)
      (ia0 : ComputableInSpace ca0 encIn encNat fun p => (encIn p).length)
      (ia1 : ComputableInSpace ca1 encIn encNat fun p => (encIn p).length)
      (io : ComputableInSpace co encIn encNat fun p => (encIn p).length)
      (imsb : ComputableInSpace cmsb encIn encBool fun p => (encIn p).length)
      (id_ : ComputableInSpace cd encIn encBool fun p => (encIn p).length)
      (ip : ComputableInSpace cp encIn encProgPModState fun p => (encIn p).length)
      (iop : ComputableInSpace cop encIn encBaseQOpState fun p => (encIn p).length) :=
    budget_prod hP (budget_prod
      (budget_prod (budget_prod is (budget_prod ia0 (budget_prod ia1 io))) (budget_prod imsb id_))
      (budget_prod ip iop))
  have hpFwd := budget_progPModInit hn hs ht hℓ hk hq hr hblk hB (bBoolConst true)
  have hpInv := budget_progPModInit hn hs ht hℓ hk hq hr hblk hB (bBoolConst false)
  have hp' := budget_progPModStep hpSt heb hcb
  have hpDone := snd' (snd' (fst' (fst' (snd' hp'))))
  have hop' := budget_baseQOpStep hopSt hcb
  have hopDone := snd' (snd' (snd' (snd' (fst' (snd' hop')))))
  have hopOut := fst' (snd' (snd' (fst' (snd' hop'))))
  have hreadV := budget_baseQOpInit hq hB (bNatConst 0)
    (budget_natAdd hblk (budget_natDiv ht hk)) (bNatConst 0) (bNatConst 0) (bBoolConst false)
  have hincU := budget_baseQOpInit hq hB (bNatConst 1)
    (budget_natDiv hs hk) (bNatConst 0) (bNatConst 1) (bBoolConst false)
  have hdecU := budget_baseQOpInit hq hB (bNatConst 1)
    (budget_natDiv hs hk) (bNatConst 0) (bNatConst 1) (bBoolConst true)
  have hdiff := budget_natMod (budget_natSub (budget_natAdd hα₁ hq) hα₀) hq
  have hs0 := hmk _ _ _ _ _ _ _ _ (bNatConst 1) (bNatConst 0) (bNatConst 0) (bNatConst 0)
    hcb (bBoolConst false) hpFwd hopSt
  have hs1 := budget_ite hpDone
    (hmk _ _ _ _ _ _ _ _ (bNatConst 2) hα₀ hα₁ hout hmsb (bBoolConst false) hp' hreadV)
    (hmk _ _ _ _ _ _ _ _ (bNatConst 1) hα₀ hα₁ hout hmsb (bBoolConst false) hp' hopSt)
  have hs2 := budget_ite hopDone
    (hmk _ _ _ _ _ _ _ _ (bNatConst 3) hopOut hα₁ hout hmsb (bBoolConst false) hpInv hop')
    (hmk _ _ _ _ _ _ _ _ (bNatConst 2) hα₀ hα₁ hout hmsb (bBoolConst false) hpSt hop')
  have hs3 := budget_ite hpDone
    (hmk _ _ _ _ _ _ _ _ (bNatConst 4) hα₀ hα₁ hout hmsb (bBoolConst false) hp' hincU)
    (hmk _ _ _ _ _ _ _ _ (bNatConst 3) hα₀ hα₁ hout hmsb (bBoolConst false) hp' hopSt)
  have hs4 := budget_ite hopDone
    (hmk _ _ _ _ _ _ _ _ (bNatConst 5) hα₀ hα₁ hout hmsb (bBoolConst false) hpFwd hop')
    (hmk _ _ _ _ _ _ _ _ (bNatConst 4) hα₀ hα₁ hout hmsb (bBoolConst false) hpSt hop')
  have hs5 := budget_ite hpDone
    (hmk _ _ _ _ _ _ _ _ (bNatConst 6) hα₀ hα₁ hout hmsb (bBoolConst false) hp' hreadV)
    (hmk _ _ _ _ _ _ _ _ (bNatConst 5) hα₀ hα₁ hout hmsb (bBoolConst false) hp' hopSt)
  have hs6 := budget_ite hopDone
    (hmk _ _ _ _ _ _ _ _ (bNatConst 7) hα₀ hopOut hout hmsb (bBoolConst false) hpInv hop')
    (hmk _ _ _ _ _ _ _ _ (bNatConst 6) hα₀ hα₁ hout hmsb (bBoolConst false) hpSt hop')
  have hs7 := budget_ite hpDone
    (hmk _ _ _ _ _ _ _ _ (bNatConst 8) hα₀ hα₁ hout hmsb (bBoolConst false) hp' hdecU)
    (hmk _ _ _ _ _ _ _ _ (bNatConst 7) hα₀ hα₁ hout hmsb (bBoolConst false) hp' hopSt)
  have hs8 := budget_ite hopDone
    (hmk _ _ _ _ _ _ _ _ (bNatConst 9) hα₀ hα₁ hout hmsb (bBoolConst false) hpSt hop')
    (hmk _ _ _ _ _ _ _ _ (bNatConst 8) hα₀ hα₁ hout hmsb (bBoolConst false) hpSt hop')
  have hs9 := hmk _ _ _ _ _ _ _ _ (bNatConst 9) hα₀ hα₁ hdiff hmsb (bBoolConst true) hpSt hopSt
  have hfull := budget_ite hdone hst
    (budget_ite (budget_natEq hstage (bNatConst 0)) hs0
      (budget_ite (budget_natEq hstage (bNatConst 1)) hs1
        (budget_ite (budget_natEq hstage (bNatConst 2)) hs2
          (budget_ite (budget_natEq hstage (bNatConst 3)) hs3
            (budget_ite (budget_natEq hstage (bNatConst 4)) hs4
              (budget_ite (budget_natEq hstage (bNatConst 5)) hs5
                (budget_ite (budget_natEq hstage (bNatConst 6)) hs6
                  (budget_ite (budget_natEq hstage (bNatConst 7)) hs7
                    (budget_ite (budget_natEq hstage (bNatConst 8)) hs8 hs9)))))))))
  refine hfull.of_enc_eq fun p => ?_
  dsimp only [alg2ModStep]
  rw [progPModDone_eq, baseQOpDone_eq, baseQOpOut_eq]
  simp only [decide_eq_true_eq]

theorem budget_alg2ModStep {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {st : α → Alg2ModState} {eb cb : α → Bool}
    (hst : ComputableInSpace st encIn encAlg2ModState Bs)
    (heb : ComputableInSpace eb encIn encBool Bs)
    (hcb : ComputableInSpace cb encIn encBool Bs) :
    ComputableInSpace (fun x => alg2ModStep (st x) (eb x) (cb x)) encIn encAlg2ModState Bs :=
  (budget_comp_linear
    (g := fun p : Alg2ModState × Bool × Bool => alg2ModStep p.1 p.2.1 p.2.2)
    alg2ModStep_inSpace (budget_prod hst (budget_prod heb hcb))).of_enc_eq fun _ => rfl

/-! ### Part 3: Boundedness & State-Length Bound -/

/-- Boundedness invariant for `Alg2ModState`. -/
@[expose] def Alg2ModBounded (Smax cap r k : ℕ) (st : Alg2ModState) : Prop :=
  st.1.1.1 ≤ Smax ∧ st.1.1.2.1 ≤ Smax ∧ st.1.1.2.2.1 ≤ Smax ∧ st.1.1.2.2.2.1 ≤ Smax ∧
  st.1.1.2.2.2.2.1 ≤ Smax ∧ st.1.1.2.2.2.2.2 ≤ Smax ∧
  st.1.2.1 ≤ Smax ∧ st.1.2.2.1 ≤ Smax ∧ st.1.2.2.2 ≤ Smax ∧
  st.2.1.1.1 ≤ 9 ∧ st.2.1.1.2.1 ≤ Smax ∧ st.2.1.1.2.2.1 ≤ Smax ∧ st.2.1.1.2.2.2 ≤ Smax ∧
  ProgPModBounded Smax cap r k st.2.2.1 ∧ BaseQOpBounded cap st.2.2.2

theorem Alg2ModBounded_iff (Smax cap r k : ℕ) (st : Alg2ModState) :
    Alg2ModBounded Smax cap r k st ↔
      st.1.1.1 ≤ Smax ∧ st.1.1.2.1 ≤ Smax ∧ st.1.1.2.2.1 ≤ Smax ∧ st.1.1.2.2.2.1 ≤ Smax ∧
      st.1.1.2.2.2.2.1 ≤ Smax ∧ st.1.1.2.2.2.2.2 ≤ Smax ∧
      st.1.2.1 ≤ Smax ∧ st.1.2.2.1 ≤ Smax ∧ st.1.2.2.2 ≤ Smax ∧
      st.2.1.1.1 ≤ 9 ∧ st.2.1.1.2.1 ≤ Smax ∧ st.2.1.1.2.2.1 ≤ Smax ∧ st.2.1.1.2.2.2 ≤ Smax ∧
      ProgPModBounded Smax cap r k st.2.2.1 ∧ BaseQOpBounded cap st.2.2.2 := Iff.rfl

theorem length_encAlg2ModState_of_bounded {Smax cap r k : ℕ} {st : Alg2ModState}
    (hb : Alg2ModBounded Smax cap r k st) :
    (encAlg2ModState st).length ≤
      256 * r * ((encNat k).length + 8) + 32768 * (encNat Smax).length +
      131072 * (encNat cap).length + 524288 := by
  rcases hb with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, hp, hop⟩
  have l1 := length_encNat_mono a1; have l2 := length_encNat_mono a2
  have l3 := length_encNat_mono a3; have l4 := length_encNat_mono a4
  have l5 := length_encNat_mono a5; have l6 := length_encNat_mono a6
  have l7 := length_encNat_mono a7; have l8 := length_encNat_mono a8
  have l9 := length_encNat_mono a9
  have l10 := length_encNat_mono a10; have l9len : (encNat 9).length = 4 := by decide
  have l11 := length_encNat_mono a11; have l12 := length_encNat_mono a12
  have l13 := length_encNat_mono a13
  have lp := length_encProgPModState_of_bounded hp
  have lop := length_encBaseQOpState_of_bounded hop
  have hmain : (encAlg2ModState st).length ≤
      4 * (encProgPModState st.2.2.1).length + 4 * (encBaseQOpState st.2.2.2).length +
      16384 * (encNat Smax).length + 4096 := by
    enc_len [encAlg2ModState, encAlg2Params, encAlg2Ctrl]
      at l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l9len l11 l12 l13 ⊢
  have hmul : 4 * (64 * r * ((encNat k).length + 8)) = 256 * r * ((encNat k).length + 8) := by ring
  omega

/-- Idle `progPModInit 0 0 0 0 0 0 0 0 0 false` satisfies `ProgPModBounded`. -/
theorem progPModInit_zero_bounded {Smax r k q m : ℕ} (hS : 1 ≤ Smax) (hq : 2 ≤ q) (hm : 1 ≤ m) :
    ProgPModBounded Smax (baseQFieldCap q m) r k (progPModInit 0 0 0 0 0 0 0 0 0 false) := by
  rw [ProgPModBounded_iff, progPModInit_eq]
  dsimp only
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by simp, by simp, by simp, baseQOpInit_zero_bounded hq hm⟩

/-! ### Part 4: Stage Simulation Helpers & Correctness (`alg2Mod_correct`) -/

private theorem alg2Mod_sim_prog (edge : ℕ → ℕ → Bool) (P : Alg2Params)
    (stage α₀ α₁ outVal : ℕ) (msbSaved : Bool) (p0 : ProgPModState) (opSt : BaseQOpState)
    (cat : ℤ → Bool) (hstage : stage = 1 ∨ stage = 3 ∨ stage = 5 ∨ stage = 7) {T : ℕ}
    (hpre : ∀ i < T, progPModDone (progPModRun edge p0 cat i).1 = false) :
    ∀ i < T,
      alg2ModRun edge (P, ((stage, α₀, α₁, outVal), (msbSaved, false)), (p0, opSt)) cat i =
      ((P, ((stage, α₀, α₁, outVal), (msbSaved, false)),
          ((progPModRun edge p0 cat i).1, opSt)), (progPModRun edge p0 cat i).2) := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [alg2ModRun_succ, ih (by omega)]
    have hpre_i := hpre i (by omega)
    have hpre_s := hpre (i + 1) hi
    have hp_s : progPModRun edge p0 cat (i + 1) =
        (progPModStep (progPModRun edge p0 cat i).1
          (edge (progPModEdgeQuery (progPModRun edge p0 cat i).1).1
                (progPModEdgeQuery (progPModRun edge p0 cat i).1).2)
          ((progPModRun edge p0 cat i).2 (progPModCatIdx (progPModRun edge p0 cat i).1 : ℤ)),
         Function.update (progPModRun edge p0 cat i).2
          (progPModCatIdx (progPModRun edge p0 cat i).1 : ℤ)
          (progPModCatWrite (progPModRun edge p0 cat i).1
            ((progPModRun edge p0 cat i).2
              (progPModCatIdx (progPModRun edge p0 cat i).1 : ℤ)))) := by
      rw [progPModRun_succ, progPModStepCfg_of_not_done edge hpre_i]
    have hst_s : progPModStep (progPModRun edge p0 cat i).1
        (edge (progPModEdgeQuery (progPModRun edge p0 cat i).1).1
              (progPModEdgeQuery (progPModRun edge p0 cat i).1).2)
        ((progPModRun edge p0 cat i).2 (progPModCatIdx (progPModRun edge p0 cat i).1 : ℤ)) =
        (progPModRun edge p0 cat (i + 1)).1 := by simpa using congrArg Prod.fst hp_s.symm
    have hcat_s : Function.update (progPModRun edge p0 cat i).2
        (progPModCatIdx (progPModRun edge p0 cat i).1 : ℤ)
        (progPModCatWrite (progPModRun edge p0 cat i).1
          ((progPModRun edge p0 cat i).2 (progPModCatIdx (progPModRun edge p0 cat i).1 : ℤ))) =
        (progPModRun edge p0 cat (i + 1)).2 := by simpa using congrArg Prod.snd hp_s.symm
    rcases hstage with rfl | rfl | rfl | rfl <;>
      simp only [alg2ModStepCfg, alg2ModDone, Bool.false_eq_true, ↓reduceIte, alg2ModEdgeQuery,
        alg2ModCatIdx, alg2ModCatWrite, alg2IsProgStage, Bool.not_false, decide_true, decide_false,
        Bool.or_true, Bool.true_or, Bool.or_false, Bool.and_self,
        show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 9 by decide,
        show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
        show (3 : ℕ) ≠ 9 by decide,
        show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 2 by decide,
        show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide, show (5 : ℕ) ≠ 9 by decide,
        show (7 : ℕ) ≠ 0 by decide, show (7 : ℕ) ≠ 1 by decide, show (7 : ℕ) ≠ 2 by decide,
        show (7 : ℕ) ≠ 3 by decide, show (7 : ℕ) ≠ 4 by decide, show (7 : ℕ) ≠ 5 by decide,
        show (7 : ℕ) ≠ 6 by decide, show (7 : ℕ) ≠ 9 by decide,
        or_self, alg2ModStep, hst_s, hcat_s, hpre_s]

private theorem alg2Mod_sim_op (edge : ℕ → ℕ → Bool) (P : Alg2Params)
    (stage α₀ α₁ outVal : ℕ) (msbSaved : Bool) (pSt : ProgPModState) (op0 : BaseQOpState)
    (cat : ℤ → Bool) (hstage : stage = 2 ∨ stage = 4 ∨ stage = 6 ∨ stage = 8) {T : ℕ}
    (hpre : ∀ i < T, baseQOpDone (baseQOpRun op0 cat i).1 = false) :
    ∀ i < T,
      alg2ModRun edge (P, ((stage, α₀, α₁, outVal), (msbSaved, false)), (pSt, op0)) cat i =
      ((P, ((stage, α₀, α₁, outVal), (msbSaved, false)),
          (pSt, (baseQOpRun op0 cat i).1)), (baseQOpRun op0 cat i).2) := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [alg2ModRun_succ, ih (by omega)]
    have hpre_i := hpre i (by omega)
    have hpre_s := hpre (i + 1) hi
    have hop_s : baseQOpRun op0 cat (i + 1) =
        (baseQOpStep (baseQOpRun op0 cat i).1
          ((baseQOpRun op0 cat i).2 (baseQOpCatIdx (baseQOpRun op0 cat i).1 : ℤ)),
         Function.update (baseQOpRun op0 cat i).2
          (baseQOpCatIdx (baseQOpRun op0 cat i).1 : ℤ)
          (baseQOpCatWrite (baseQOpRun op0 cat i).1
            ((baseQOpRun op0 cat i).2 (baseQOpCatIdx (baseQOpRun op0 cat i).1 : ℤ)))) := by
      rw [baseQOpRun_succ, baseQOpStepCfg_of_not_done hpre_i]
    have hst_s : baseQOpStep (baseQOpRun op0 cat i).1
        ((baseQOpRun op0 cat i).2 (baseQOpCatIdx (baseQOpRun op0 cat i).1 : ℤ)) =
        (baseQOpRun op0 cat (i + 1)).1 := by simpa using congrArg Prod.fst hop_s.symm
    have hcat_s : Function.update (baseQOpRun op0 cat i).2
        (baseQOpCatIdx (baseQOpRun op0 cat i).1 : ℤ)
        (baseQOpCatWrite (baseQOpRun op0 cat i).1
          ((baseQOpRun op0 cat i).2 (baseQOpCatIdx (baseQOpRun op0 cat i).1 : ℤ))) =
        (baseQOpRun op0 cat (i + 1)).2 := by simpa using congrArg Prod.snd hop_s.symm
    rcases hstage with rfl | rfl | rfl | rfl <;>
      simp only [alg2ModStepCfg, alg2ModDone, Bool.false_eq_true, ↓reduceIte, alg2ModCatIdx,
        alg2ModCatWrite,
        show alg2IsProgStage 2 = false by decide, show alg2IsProgStage 4 = false by decide,
        show alg2IsProgStage 6 = false by decide, show alg2IsProgStage 8 = false by decide,
        show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 9 by decide,
        show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
        show (4 : ℕ) ≠ 3 by decide, show (4 : ℕ) ≠ 9 by decide,
        show (6 : ℕ) ≠ 0 by decide, show (6 : ℕ) ≠ 1 by decide, show (6 : ℕ) ≠ 2 by decide,
        show (6 : ℕ) ≠ 3 by decide, show (6 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 5 by decide,
        show (6 : ℕ) ≠ 9 by decide,
        show (8 : ℕ) ≠ 0 by decide, show (8 : ℕ) ≠ 1 by decide, show (8 : ℕ) ≠ 2 by decide,
        show (8 : ℕ) ≠ 3 by decide, show (8 : ℕ) ≠ 4 by decide, show (8 : ℕ) ≠ 5 by decide,
        show (8 : ℕ) ≠ 6 by decide, show (8 : ℕ) ≠ 7 by decide, show (8 : ℕ) ≠ 9 by decide,
        or_self, alg2ModStep, hst_s, hcat_s, hpre_s]

/-- Updating flat register `0 * blk + s / k` by `± 1 (mod q)` corresponds to updating block `0`
of `blocksOfRegs` by `± Pi.single (slotOf hk s) 1`. -/
private theorem blocksOfRegs_update_unit {r n k q : ℕ} (hq : 0 < q) (hk : 0 < k) (h1q : 1 < q)
    (s : Fin n) (isSub : Bool) (cat : ℤ → Bool)
    (hx : catReadNat cat (baseQBits q ((r + 2) * blockLen n k)) <
      q ^ ((r + 2) * blockLen n k)) :
    let blk := blockLen n k
    let m := (r + 2) * blk
    let B := baseQBits q m
    let st := blocksOfRegs (r := r) (n := n) (k := k) (q := q)
      (baseQDecode q m hq (catReadNat cat B))
    let x' := baseQUpdateVal q (catReadNat cat B) (s.val / k) 1 isSub
    x' < q ^ m ∧
    blocksOfRegs (r := r) (n := n) (k := k) (q := q) (baseQDecode q m hq x') =
      Function.update st ⟨0, by omega⟩
        (if isSub then st ⟨0, by omega⟩ - Pi.single (slotOf hk s) 1
         else st ⟨0, by omega⟩ + Pi.single (slotOf hk s) 1) := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  set blk := blockLen n k
  set m := (r + 2) * blk
  set B := baseQBits q m
  have hs_lt : s.val / k < blk := div_lt_blockLen s.isLt hk
  have hdst_lt : s.val / k < m := by
    have : 0 * blk + s.val / k < (r + 2) * blk := regIdx_lt (by omega) hs_lt
    simpa [m] using this
  have hspec := baseQUpdateVal_spec hq hdst_lt hx h1q isSub
  refine ⟨hspec.1, ?_⟩
  funext b lam
  rw [blocksOfRegs_apply]
  have hblk_pos : 0 < blk := lt_of_le_of_lt (Nat.zero_le _) hs_lt
  by_cases hb0 : b = ⟨0, by omega⟩
  · subst hb0
    rw [Function.update_self]
    by_cases hlam : lam = slotOf hk s
    · subst hlam
      have hidx : (0 * blk + (slotOf hk s).val : ℕ) = s.val / k := by
        simp [slotOf_val]
      have hval := hspec.2 ⟨0 * blk + (slotOf hk s).val, regIdx_lt (by omega) hs_lt⟩
      dsimp only at hval
      rw [ite_eq_left hidx] at hval
      rw [hval]
      set a := (baseQDecode q m hq (catReadNat cat B)
        ⟨0 * blk + (slotOf hk s).val, regIdx_lt (by omega) hs_lt⟩).val
      cases isSub
      · simp only [Bool.false_eq_true, ↓reduceIte, Pi.add_apply, Pi.single_eq_same]
        rw [blocksOfRegs_apply]
        rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
      · simp only [↓reduceIte, Pi.sub_apply, Pi.single_eq_same]
        rw [blocksOfRegs_apply]
        rw [ZMod.natCast_mod, Nat.cast_sub (by omega : 1 ≤ a + q), Nat.cast_add,
          ZMod.natCast_self, add_zero, Nat.cast_one]
    · have hne : 0 * blk + lam.val ≠ s.val / k := by
        intro heq; apply hlam; apply Fin.ext; rw [slotOf_val]; omega
      have hval := hspec.2 ⟨0 * blk + lam.val, regIdx_lt (by omega) lam.isLt⟩
      dsimp only at hval
      rw [ite_eq_right hne] at hval
      rw [hval]
      cases isSub <;> simp [Pi.single_eq_of_ne hlam, blocksOfRegs_apply, blk, m, B]
  · rw [Function.update_of_ne hb0]
    have hbpos : 0 < b.val := by
      rcases Nat.eq_zero_or_pos b.val with h0 | hp
      · exfalso; exact hb0 (Fin.ext h0)
      · exact hp
    have hne : b.val * blk + lam.val ≠ s.val / k := by
      have : blk ≤ b.val * blk := Nat.le_mul_of_pos_left blk hbpos
      omega
    have hval := hspec.2 ⟨b.val * blk + lam.val, regIdx_lt b.isLt lam.isLt⟩
    dsimp only at hval
    rw [ite_eq_right hne] at hval
    rw [hval]; rfl

/-- **Correctness of `Alg2ModState`**: executes Algorithm 2 against an abstract edge oracle
`edge` on **any** initial catalytic tape `cat : ℤ → Bool`, using only catalytic bit indices
`< B = baseQBits q ((r + 2) * blockLen n k)`, maintaining `Alg2ModBounded`, restoring `cat`
**identically**, and outputting `walkCount adj ℓ ⟨s, hs⟩ ⟨t, ht⟩ % q`. -/
theorem alg2Mod_correct {n s t ℓ k q r : ℕ} (adj : Fin n → Fin n → Bool)
    (edge : ℕ → ℕ → Bool)
    (hedge : ∀ (u v : ℕ) (hu : u < n) (hv : v < n), edge u v = adj ⟨u, hu⟩ ⟨v, hv⟩)
    (hn : 1 ≤ n) (hs : s < n) (ht : t < n) (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k) (hq : 2 ≤ q)
    (hr : Nat.clog 2 ℓ ≤ r) (cat : ℤ → Bool) :
    let blk := blockLen n k
    let m := (r + 2) * blk
    let B := baseQBits q m
    let Smax := max (max n ℓ) (max k (max q (max (r + 2) B)))
    let cap := baseQFieldCap q m
    let st0 := alg2ModInit n s t ℓ k q r blk B
    ∃ T,
      alg2ModDone (alg2ModRun edge st0 cat T).1 = true ∧
      (∀ i < T, alg2ModDone (alg2ModRun edge st0 cat i).1 = false ∧
        alg2ModCatIdx (alg2ModRun edge st0 cat i).1 < B) ∧
      (∀ i ≤ T, Alg2ModBounded Smax cap r k (alg2ModRun edge st0 cat i).1) ∧
      (alg2ModRun edge st0 cat T).2 = cat ∧
      alg2ModOut (alg2ModRun edge st0 cat T).1 = walkCount adj ℓ ⟨s, hs⟩ ⟨t, ht⟩ % q := by
  dsimp only
  set blk := blockLen n k
  set m := (r + 2) * blk
  set B := baseQBits q m
  set Smax := max (max n ℓ) (max k (max q (max (r + 2) B)))
  set cap := baseQFieldCap q m
  set P : Alg2Params := ((n, s, t, ℓ, k, q), (r, blk, B))
  have hblk_pos : 1 ≤ blk := blockLen_pos hn hk
  have hblk_le : blk ≤ n := blockLen_le hk
  have hm_pos : 1 ≤ m := by dsimp only [m]; nlinarith
  have hB_pos : 1 ≤ B := baseQBits_pos hq hm_pos
  have hqm_le : q ^ m ≤ 2 ^ B := Nat.le_pow_clog one_lt_two (q ^ m)
  have hq0 : 0 < q := by omega
  have : NeZero q := ⟨Nat.ne_of_gt hq0⟩
  have hk0 : 0 < k := by omega
  have hS1 : 1 ≤ Smax := by dsimp only [Smax]; omega
  have hp0_bnd : ProgPModBounded Smax cap r k (progPModInit 0 0 0 0 0 0 0 0 0 false) :=
    progPModInit_zero_bounded hS1 hq hm_pos
  have hop0_bnd : BaseQOpBounded cap (baseQOpInit 0 0 0 0 0 0 false) :=
    baseQOpInit_zero_bounded hq hm_pos
  have mkBnd : ∀ stage α₀ α₁ outVal msb done pSt opSt,
      stage ≤ 9 → α₀ ≤ Smax → α₁ ≤ Smax → outVal ≤ Smax →
      ProgPModBounded Smax cap r k pSt → BaseQOpBounded cap opSt →
      Alg2ModBounded Smax cap r k (P, ((stage, α₀, α₁, outVal), (msb, done)), (pSt, opSt)) := by
    intro stage α₀ α₁ outVal msb done pSt opSt hst h0 h1 ho hp hop
    dsimp only [Alg2ModBounded, P, Smax] at h0 h1 ho ⊢
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      hst, h0, h1, ho, hp, hop⟩
  -- Helper: run any `ProgPModState` stage (`1, 3, 5, 7`) to completion.
  have hrun_prog : ∀ (stage α₀ α₁ outVal : ℕ) (msb rootAdd : Bool) (opSt : BaseQOpState)
      (catIn : ℤ → Bool) (hstage : stage = 1 ∨ stage = 3 ∨ stage = 5 ∨ stage = 7)
      (nextOp : BaseQOpState)
      (hnext_eq : ∀ pEnd, progPModDone pEnd = true →
        alg2ModStep (P, ((stage, α₀, α₁, outVal), (msb, false)), (pEnd, opSt)) false false =
          (P, ((stage + 1, α₀, α₁, outVal), (msb, false)), (pEnd, nextOp)))
      (hα0 : α₀ ≤ Smax) (hα1 : α₁ ≤ Smax) (hout : outVal ≤ Smax)
      (hopB : BaseQOpBounded cap opSt)
      (hxIn : catReadNat catIn B < q ^ m),
      let initBlks := blocksOfRegs (r := r) (n := n) (k := k) (q := q)
        (baseQDecode q m hq0 (catReadNat catIn B))
      let finalBlks := progPModSigned adj hk0 (if rootAdd then 1 else -1) ℓ s t
        ⟨0, by omega⟩ ⟨1, by omega⟩ r (canonicalWs r (r + 2) le_rfl) initBlks
      ∃ (Tp : ℕ) (pEnd : ProgPModState),
        ProgPModBounded Smax cap r k pEnd ∧
        (∀ i < Tp,
          alg2ModDone (alg2ModRun edge
            (P, ((stage, α₀, α₁, outVal), (msb, false)),
              (progPModInit n s t ℓ k q r blk B rootAdd, opSt)) catIn i).1 = false ∧
          alg2ModCatIdx (alg2ModRun edge
            (P, ((stage, α₀, α₁, outVal), (msb, false)),
              (progPModInit n s t ℓ k q r blk B rootAdd, opSt)) catIn i).1 < B ∧
          Alg2ModBounded Smax cap r k (alg2ModRun edge
            (P, ((stage, α₀, α₁, outVal), (msb, false)),
              (progPModInit n s t ℓ k q r blk B rootAdd, opSt)) catIn i).1) ∧
        alg2ModRun edge
          (P, ((stage, α₀, α₁, outVal), (msb, false)),
            (progPModInit n s t ℓ k q r blk B rootAdd, opSt)) catIn Tp =
          ((P, ((stage + 1, α₀, α₁, outVal), (msb, false)), (pEnd, nextOp)),
            catWriteNat catIn B (baseQEncode q m (regsOfBlocks hq0 hblk_pos finalBlks))) := by
    intro stage α₀ α₁ outVal msb rootAdd opSt catIn hstage nextOp hnext_eq
      hα0 hα1 hout hopB hxIn
    dsimp only
    obtain ⟨Tp, hPD, hPP, hPB, hPC⟩ :=
      progPMod_correct adj edge hedge hn hs ht hk hq rootAdd catIn hxIn
    set p0 := progPModInit n s t ℓ k q r blk B rootAdd
    have hTp_pos : 0 < Tp := by
      by_contra h0; have : Tp = 0 := by omega
      rw [this, progPModRun_zero] at hPD
      rw [progPModDone_init] at hPD; exact Bool.false_ne_true hPD
    have hsim := alg2Mod_sim_prog edge P stage α₀ α₁ outVal msb p0 opSt catIn hstage
      (fun i hi => (hPP i hi).1)
    have hlast : progPModRun edge p0 catIn Tp =
        (progPModStep (progPModRun edge p0 catIn (Tp - 1)).1
          (edge (progPModEdgeQuery (progPModRun edge p0 catIn (Tp - 1)).1).1
                (progPModEdgeQuery (progPModRun edge p0 catIn (Tp - 1)).1).2)
          ((progPModRun edge p0 catIn (Tp - 1)).2
            (progPModCatIdx (progPModRun edge p0 catIn (Tp - 1)).1 : ℤ)),
         Function.update (progPModRun edge p0 catIn (Tp - 1)).2
          (progPModCatIdx (progPModRun edge p0 catIn (Tp - 1)).1 : ℤ)
          (progPModCatWrite (progPModRun edge p0 catIn (Tp - 1)).1
            ((progPModRun edge p0 catIn (Tp - 1)).2
              (progPModCatIdx (progPModRun edge p0 catIn (Tp - 1)).1 : ℤ)))) := by
      conv_lhs => rw [show Tp = (Tp - 1) + 1 by omega, progPModRun_succ]
      rw [progPModStepCfg_of_not_done edge (hPP (Tp - 1) (by omega)).1]
    have hstL : progPModStep (progPModRun edge p0 catIn (Tp - 1)).1
        (edge (progPModEdgeQuery (progPModRun edge p0 catIn (Tp - 1)).1).1
              (progPModEdgeQuery (progPModRun edge p0 catIn (Tp - 1)).1).2)
        ((progPModRun edge p0 catIn (Tp - 1)).2
          (progPModCatIdx (progPModRun edge p0 catIn (Tp - 1)).1 : ℤ)) =
        (progPModRun edge p0 catIn Tp).1 := by simpa using congrArg Prod.fst hlast.symm
    have hcatL : Function.update (progPModRun edge p0 catIn (Tp - 1)).2
        (progPModCatIdx (progPModRun edge p0 catIn (Tp - 1)).1 : ℤ)
        (progPModCatWrite (progPModRun edge p0 catIn (Tp - 1)).1
          ((progPModRun edge p0 catIn (Tp - 1)).2
            (progPModCatIdx (progPModRun edge p0 catIn (Tp - 1)).1 : ℤ))) =
        (progPModRun edge p0 catIn Tp).2 := by simpa using congrArg Prod.snd hlast.symm
    have hst_le9 : stage ≤ 9 := by rcases hstage with rfl | rfl | rfl | rfl <;> omega
    refine ⟨Tp, (progPModRun edge p0 catIn Tp).1, hPB Tp le_rfl, fun i hi => ?_, ?_⟩
    · rw [hsim i hi]
      refine ⟨rfl, ?_, mkBnd stage α₀ α₁ outVal msb false _ opSt hst_le9 hα0 hα1 hout
        (hPB i hi.le) hopB⟩
      rcases hstage with rfl | rfl | rfl | rfl <;>
        simpa [alg2ModCatIdx, alg2IsProgStage] using (hPP i hi).2
    · conv_lhs => rw [show Tp = (Tp - 1) + 1 by omega, alg2ModRun_succ]
      rw [hsim (Tp - 1) (by omega)]
      have hstep_final :
          alg2ModStepCfg edge
            ((P, ((stage, α₀, α₁, outVal), (msb, false)),
              ((progPModRun edge p0 catIn (Tp - 1)).1, opSt)),
             (progPModRun edge p0 catIn (Tp - 1)).2) =
          ((P, ((stage + 1, α₀, α₁, outVal), (msb, false)),
              ((progPModRun edge p0 catIn Tp).1, nextOp)),
            (progPModRun edge p0 catIn Tp).2) := by
        have hstep_tmp := hnext_eq (progPModRun edge p0 catIn Tp).1 hPD
        rcases hstage with rfl | rfl | rfl | rfl <;> (
          simp only [alg2ModStepCfg, alg2ModDone, Bool.false_eq_true, ↓reduceIte,
            alg2ModEdgeQuery, alg2ModCatIdx, alg2ModCatWrite, alg2IsProgStage, Bool.not_false,
            decide_true, decide_false, Bool.or_true, Bool.true_or, Bool.or_false,
            Bool.and_self, or_self, alg2ModStep,
            show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 9 by decide,
            show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
            show (3 : ℕ) ≠ 9 by decide,
            show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 2 by decide,
            show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide, show (5 : ℕ) ≠ 9 by decide,
            show (7 : ℕ) ≠ 0 by decide, show (7 : ℕ) ≠ 1 by decide, show (7 : ℕ) ≠ 2 by decide,
            show (7 : ℕ) ≠ 3 by decide, show (7 : ℕ) ≠ 4 by decide, show (7 : ℕ) ≠ 5 by decide,
            show (7 : ℕ) ≠ 6 by decide, show (7 : ℕ) ≠ 9 by decide,
            hstL, hcatL, hPD] at hstep_tmp ⊢
          exact Prod.ext (by
            have : (progPModStep (progPModRun edge p0 catIn Tp).1 false false) =
                (progPModRun edge p0 catIn Tp).1 := progPModStep_of_done hPD false false
            rw [this] at hstep_tmp
            simpa [hPD] using hstep_tmp) rfl)
      rw [hstep_final, hPC]
  -- Helper: run any `BaseQOpState` stage (`2, 4, 6, 8`) to completion.
  have hrun_op : ∀ (stage α₀ α₁ outVal : ℕ) (msb : Bool) (pSt : ProgPModState)
      (opMode dst uVal : ℕ) (isSub : Bool) (catIn : ℤ → Bool)
      (hstage : stage = 2 ∨ stage = 4 ∨ stage = 6 ∨ stage = 8)
      (hmode : opMode ≤ 1) (hdst : dst < m) (hu : uVal < q)
      (hα0 : α₀ ≤ Smax) (hα1 : α₁ ≤ Smax) (hout : outVal ≤ Smax)
      (hpB : ProgPModBounded Smax cap r k pSt)
      (hxIn : catReadNat catIn B < q ^ m),
      let op0 := baseQOpInit q B opMode dst 0 uVal isSub
      ∃ (To : ℕ) (opEnd : BaseQOpState),
        BaseQOpBounded cap opEnd ∧
        baseQOpDone opEnd = true ∧
        (opMode = 0 → baseQOpOut opEnd = (catReadNat catIn B / q ^ dst) % q) ∧
        (∀ i < To,
          alg2ModDone (alg2ModRun edge
            (P, ((stage, α₀, α₁, outVal), (msb, false)), (pSt, op0)) catIn i).1 = false ∧
          alg2ModCatIdx (alg2ModRun edge
            (P, ((stage, α₀, α₁, outVal), (msb, false)), (pSt, op0)) catIn i).1 < B ∧
          Alg2ModBounded Smax cap r k (alg2ModRun edge
            (P, ((stage, α₀, α₁, outVal), (msb, false)), (pSt, op0)) catIn i).1) ∧
        alg2ModRun edge (P, ((stage, α₀, α₁, outVal), (msb, false)), (pSt, op0)) catIn To =
          (alg2ModStep (P, ((stage, α₀, α₁, outVal), (msb, false)), (pSt, opEnd)) false false,
            if opMode = 0 then catIn
            else catWriteNat catIn B (baseQUpdateVal q (catReadNat catIn B) dst uVal isSub)) := by
    intro stage α₀ α₁ outVal msb pSt opMode dst uVal isSub catIn hstage hmode hdst hu
      hα0 hα1 hout hpB hxIn
    dsimp only
    obtain ⟨To, hOD, hOP, hOB, hOC, hOO⟩ :=
      baseQOp_correct isSub hq hm_pos (by omega : opMode ≤ 2) hdst (by omega : 0 < m) hu catIn hxIn
    set op0 := baseQOpInit q B opMode dst 0 uVal isSub
    have hTo_pos : 0 < To := by
      by_contra h0; have : To = 0 := by omega
      rw [this, baseQOpRun_zero] at hOD
      rw [baseQOpDone_init] at hOD; exact Bool.false_ne_true hOD
    have hsim := alg2Mod_sim_op edge P stage α₀ α₁ outVal msb pSt op0 catIn hstage
      (fun i hi => (hOP i hi).1)
    have hlast : baseQOpRun op0 catIn To =
        (baseQOpStep (baseQOpRun op0 catIn (To - 1)).1
          ((baseQOpRun op0 catIn (To - 1)).2 (baseQOpCatIdx (baseQOpRun op0 catIn (To - 1)).1 : ℤ)),
         Function.update (baseQOpRun op0 catIn (To - 1)).2
          (baseQOpCatIdx (baseQOpRun op0 catIn (To - 1)).1 : ℤ)
          (baseQOpCatWrite (baseQOpRun op0 catIn (To - 1)).1
            ((baseQOpRun op0 catIn (To - 1)).2
              (baseQOpCatIdx (baseQOpRun op0 catIn (To - 1)).1 : ℤ)))) := by
      conv_lhs => rw [show To = (To - 1) + 1 by omega, baseQOpRun_succ]
      rw [baseQOpStepCfg_of_not_done (hOP (To - 1) (by omega)).1]
    have hstL : baseQOpStep (baseQOpRun op0 catIn (To - 1)).1
        ((baseQOpRun op0 catIn (To - 1)).2 (baseQOpCatIdx (baseQOpRun op0 catIn (To - 1)).1 : ℤ)) =
        (baseQOpRun op0 catIn To).1 := by simpa using congrArg Prod.fst hlast.symm
    have hcatL : Function.update (baseQOpRun op0 catIn (To - 1)).2
        (baseQOpCatIdx (baseQOpRun op0 catIn (To - 1)).1 : ℤ)
        (baseQOpCatWrite (baseQOpRun op0 catIn (To - 1)).1
          ((baseQOpRun op0 catIn (To - 1)).2
            (baseQOpCatIdx (baseQOpRun op0 catIn (To - 1)).1 : ℤ))) =
        (baseQOpRun op0 catIn To).2 := by simpa using congrArg Prod.snd hlast.symm
    have hst_le9 : stage ≤ 9 := by rcases hstage with rfl | rfl | rfl | rfl <;> omega
    have hOC' : (baseQOpRun op0 catIn To).2 =
        if opMode = 0 then catIn
        else catWriteNat catIn B (baseQUpdateVal q (catReadNat catIn B) dst uVal isSub) := by
      by_cases hm0 : opMode = 0
      · have h0 : (baseQOpRun op0 catIn To).2 = catWriteNat catIn B (catReadNat catIn B) := by
          simpa [hm0, op0, B] using hOC
        rw [ite_eq_left hm0, h0, catWriteNat_catReadNat]
      · have hm1 : opMode = 1 := by omega
        simpa [hm1, op0, B] using hOC
    refine ⟨To, (baseQOpRun op0 catIn To).1, hOB To le_rfl, hOD, fun hm0 => by
        simpa [op0, B] using hOO hm0,
      fun i hi => ?_, ?_⟩
    · rw [hsim i hi]
      refine ⟨rfl, ?_, mkBnd stage α₀ α₁ outVal msb false pSt _ hst_le9 hα0 hα1 hout
        hpB (hOB i hi.le)⟩
      rcases hstage with rfl | rfl | rfl | rfl <;>
        simpa [alg2ModCatIdx, alg2IsProgStage] using (hOP i hi).2
    · conv_lhs => rw [show To = (To - 1) + 1 by omega, alg2ModRun_succ]
      rw [hsim (To - 1) (by omega)]
      have hop_fix : baseQOpStep (baseQOpRun op0 catIn To).1 false =
          (baseQOpRun op0 catIn To).1 := baseQOpStep_of_done hOD false
      rcases hstage with rfl | rfl | rfl | rfl <;> (
        simp only [alg2ModStepCfg, alg2ModDone, Bool.false_eq_true, ↓reduceIte, alg2ModCatIdx,
          alg2ModCatWrite,
          show alg2IsProgStage 2 = false by decide, show alg2IsProgStage 4 = false by decide,
          show alg2IsProgStage 6 = false by decide, show alg2IsProgStage 8 = false by decide,
          or_self, alg2ModStep,
          show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 9 by decide,
          show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
          show (4 : ℕ) ≠ 3 by decide, show (4 : ℕ) ≠ 9 by decide,
          show (6 : ℕ) ≠ 0 by decide, show (6 : ℕ) ≠ 1 by decide, show (6 : ℕ) ≠ 2 by decide,
          show (6 : ℕ) ≠ 3 by decide, show (6 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 5 by decide,
          show (6 : ℕ) ≠ 9 by decide,
          show (8 : ℕ) ≠ 0 by decide, show (8 : ℕ) ≠ 1 by decide, show (8 : ℕ) ≠ 2 by decide,
          show (8 : ℕ) ≠ 3 by decide, show (8 : ℕ) ≠ 4 by decide, show (8 : ℕ) ≠ 5 by decide,
          show (8 : ℕ) ≠ 6 by decide, show (8 : ℕ) ≠ 7 by decide, show (8 : ℕ) ≠ 9 by decide,
          hstL, hcatL, hop_fix, hOD, hOC'])
  -- Now chain all 10 stages cleanly!
  set st0 := alg2ModInit n s t ℓ k q r blk B
  set msb := cat ((B - 1 : ℕ) : ℤ)
  set cat0 := Function.update cat ((B - 1 : ℕ) : ℤ) false
  have hx0 : catReadNat cat0 B < q ^ m := msbFlip_lt_pow hq hm_pos cat
  set blk0 : ModBlockState (r + 2) n k q :=
    blocksOfRegs (baseQDecode q m hq0 (catReadNat cat0 B))
  set uIdx : Fin (r + 2) := ⟨0, by omega⟩
  set vIdx : Fin (r + 2) := ⟨1, by omega⟩
  set ws := canonicalWs r (r + 2) le_rfl
  have hdist : DistinctBlocks uIdx vIdx ws :=
    canonicalWs_distinct le_rfl uIdx vIdx (show uIdx.val < 2 by simp [uIdx])
      (show vIdx.val < 2 by simp [vIdx]) (fun h => by
        have := congrArg Fin.val h; simp [uIdx, vIdx] at this)
  -- Stage 0 (1 step): clear MSB and enter stage 1.
  have hS0 : alg2ModRun edge st0 cat 1 =
      ((P, ((1, 0, 0, 0), (msb, false)),
        (progPModInit n s t ℓ k q r blk B true, baseQOpInit 0 0 0 0 0 0 false)), cat0) := by
    rw [alg2ModRun, Function.iterate_one]
    simp [alg2ModStepCfg, alg2ModDone, alg2ModCatIdx, alg2ModCatWrite, alg2ModStep,
      st0, alg2ModInit, P, msb, cat0]
  have hS0_pre :
      alg2ModDone st0 = false ∧ alg2ModCatIdx st0 < B ∧ Alg2ModBounded Smax cap r k st0 :=
    ⟨rfl, by simp [st0, alg2ModInit, alg2ModCatIdx]; omega,
      mkBnd 0 0 0 0 false false _ _ (by omega) (by omega) (by omega) (by omega) hp0_bnd hop0_bnd⟩
  -- Stage 1: forward `P^{(ℓ)}_{s,t}`.
  set blk1 := progPMod adj hk0 ℓ s t uIdx vIdx r ws blk0
  set cat1 := catWriteNat cat0 B (baseQEncode q m (regsOfBlocks hq0 hblk_pos blk1))
  obtain ⟨T1, p1, hp1B, hpre1, hrun1⟩ :=
    hrun_prog 1 0 0 0 msb true (baseQOpInit 0 0 0 0 0 0 false) cat0 (Or.inl rfl)
      (baseQOpInit q B 0 (blk + t / k) 0 0 false)
      (fun pEnd hpd => by
        simp [alg2ModStep, P, progPModStep_of_done hpd false false, hpd])
      (by omega) (by omega) (by omega) hop0_bnd hx0
  have hx1_lt : baseQEncode q m (regsOfBlocks hq0 hblk_pos blk1) < q ^ m := baseQEncode_lt hq0 _
  have hread1 : catReadNat cat1 B = baseQEncode q m (regsOfBlocks hq0 hblk_pos blk1) :=
    catReadNat_catWriteNat (lt_of_lt_of_le hx1_lt hqm_le)
  -- Stage 2: read `α₀ = V[λ_t]`.
  have hdstV : blk + t / k < m := by
    have := regIdx_lt (r := r) (b := 1) (by omega) (div_lt_blockLen ht hk0)
    simpa [m, blk] using this
  obtain ⟨T2, op2, hop2B, hop2D, hop2Out, hpre2, hrun2⟩ :=
    hrun_op 2 0 0 0 msb p1 0 (blk + t / k) 0 false cat1 (Or.inl rfl) (by omega) hdstV (by omega)
      (by omega) (by omega) (by omega) hp1B (by rw [hread1]; exact hx1_lt)
  set α₀ := baseQOpOut op2
  have hα0_eq : α₀ = (blk1 vIdx (slotOf hk0 ⟨t, ht⟩)).val := by
    rw [hop2Out rfl, hread1]
    have hdec := baseQDecode_baseQEncode hq0 (regsOfBlocks hq0 hblk_pos blk1) ⟨blk + t / k, hdstV⟩
    have hval : (baseQEncode q m (regsOfBlocks hq0 hblk_pos blk1) / q ^ (blk + t / k)) % q =
        (regsOfBlocks hq0 hblk_pos blk1 ⟨blk + t / k, hdstV⟩).val := by
      simpa only [baseQDecode_val] using congrArg Fin.val hdec
    rw [hval, regsOfBlocks_val]
    have hdiv : (blk + t / k) / blk = 1 := by
      rw [Nat.add_div_left _ hblk_pos, Nat.div_eq_of_lt (div_lt_blockLen ht hk0), zero_add]
    have hmod : (blk + t / k) % blk = t / k := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (div_lt_blockLen ht hk0)]
    have hb : (⟨(blk + t / k) / blk, (Nat.div_lt_iff_lt_mul hblk_pos).mpr hdstV⟩ : Fin (r + 2)) =
        vIdx := Fin.ext hdiv
    have hs' : (⟨(blk + t / k) % blk, Nat.mod_lt _ hblk_pos⟩ : Fin blk) = slotOf hk0 ⟨t, ht⟩ :=
      Fin.ext hmod
    rw [hb, hs']
  have hα0_lt : α₀ < q := by rw [hα0_eq]; exact ZMod.val_lt _
  have hα0_S : α₀ ≤ Smax := by dsimp only [Smax]; omega
  have hrun2' : alg2ModRun edge
      (P, ((2, 0, 0, 0), (msb, false)), (p1, baseQOpInit q B 0 (blk + t / k) 0 0 false)) cat1 T2 =
      ((P, ((3, α₀, 0, 0), (msb, false)),
        (progPModInit n s t ℓ k q r blk B false, op2)), cat1) := by
    rw [hrun2]
    have hfix : baseQOpStep op2 false = op2 := baseQOpStep_of_done hop2D false
    simp [alg2ModStep, P, hfix, hop2D, α₀]
  -- Stage 3: backward `(P^{(ℓ)}_{s,t})^{-1}`, restoring `blk0` and `cat0`!
  obtain ⟨T3, p3, hp3B, hpre3, hrun3⟩ :=
    hrun_prog 3 α₀ 0 0 msb false op2 cat1 (Or.inr (Or.inl rfl))
      (baseQOpInit q B 1 (s / k) 0 1 false)
      (fun pEnd hpd => by
        simp [alg2ModStep, P, progPModStep_of_done hpd false false, hpd])
      hα0_S (by omega) (by omega) hop2B (by rw [hread1]; exact hx1_lt)
  have hcat3_eq : catWriteNat cat1 B (baseQEncode q m (regsOfBlocks hq0 hblk_pos
      (progPModSigned adj hk0 (if false then 1 else -1) ℓ s t uIdx vIdx r ws
        (blocksOfRegs (baseQDecode q m hq0 (catReadNat cat1 B)))))) = cat0 := by
    have hdec1 : blocksOfRegs (baseQDecode q m hq0 (catReadNat cat1 B)) = blk1 := by
      rw [hread1, funext (baseQDecode_baseQEncode hq0 _), blocksOfRegs_regsOfBlocks hq0 hblk_pos]
    rw [hdec1]
    have hinv : progPModSigned adj hk0 (if false then 1 else -1) ℓ s t uIdx vIdx r ws blk1 = blk0 :=
      progPModInv_progPMod adj hk0 hℓ s t hr hdist blk0
    rw [hinv, catWriteNat_catWriteNat]
    dsimp only [blk0]
    rw [regsOfBlocks_blocksOfRegs hq0 hblk_pos, baseQEncode_baseQDecode hq0 hx0]
    exact catWriteNat_catReadNat cat0 B
  rw [hcat3_eq] at hrun3
  -- Stage 4: `U[λ_s] ← U[λ_s] + 1 mod q`.
  have hdstU : s / k < m := by
    have := regIdx_lt (r := r) (b := 0) (by omega) (div_lt_blockLen hs hk0)
    simpa [m, blk] using this
  obtain ⟨T4, op4, hop4B, hop4D, _, hpre4, hrun4⟩ :=
    hrun_op 4 α₀ 0 0 msb p3 1 (s / k) 1 false cat0 (Or.inr (Or.inl rfl)) (by omega) hdstU
      (by omega) hα0_S (by omega) (by omega) hp3B hx0
  set x3 := baseQUpdateVal q (catReadNat cat0 B) (s / k) 1 false
  set cat3 := catWriteNat cat0 B x3
  obtain ⟨hx3_lt, hblk3_eq⟩ := blocksOfRegs_update_unit hq0 hk0 (by omega) ⟨s, hs⟩ false cat0 hx0
  set blk3 : ModBlockState (r + 2) n k q :=
    Function.update blk0 uIdx (blk0 uIdx + Pi.single (slotOf hk0 ⟨s, hs⟩) 1)
  have hread3 : catReadNat cat3 B = x3 :=
    catReadNat_catWriteNat (lt_of_lt_of_le hx3_lt hqm_le)
  have hdec3 : blocksOfRegs (baseQDecode q m hq0 (catReadNat cat3 B)) = blk3 := by
    rw [hread3]; simpa [blk3, blk0, uIdx] using hblk3_eq
  have hrun4' : alg2ModRun edge
      (P, ((4, α₀, 0, 0), (msb, false)), (p3, baseQOpInit q B 1 (s / k) 0 1 false)) cat0 T4 =
      ((P, ((5, α₀, 0, 0), (msb, false)), (progPModInit n s t ℓ k q r blk B true, op4)), cat3) := by
    rw [hrun4]
    have hfix : baseQOpStep op4 false = op4 := baseQOpStep_of_done hop4D false
    simp [alg2ModStep, P, hfix, hop4D, cat3, x3]
  -- Stage 5: forward `P^{(ℓ)}_{s,t}` on `blk3`.
  set blk4 := progPMod adj hk0 ℓ s t uIdx vIdx r ws blk3
  set cat4 := catWriteNat cat3 B (baseQEncode q m (regsOfBlocks hq0 hblk_pos blk4))
  obtain ⟨T5, p5, hp5B, hpre5, hrun5⟩ :=
    hrun_prog 5 α₀ 0 0 msb true op4 cat3 (Or.inr (Or.inr (Or.inl rfl)))
      (baseQOpInit q B 0 (blk + t / k) 0 0 false)
      (fun pEnd hpd => by
        simp [alg2ModStep, P, progPModStep_of_done hpd false false, hpd])
      hα0_S (by omega) (by omega) hop4B (by rw [hread3]; exact hx3_lt)
  rw [hdec3] at hrun5
  have hx4_lt : baseQEncode q m (regsOfBlocks hq0 hblk_pos blk4) < q ^ m := baseQEncode_lt hq0 _
  have hread4 : catReadNat cat4 B = baseQEncode q m (regsOfBlocks hq0 hblk_pos blk4) :=
    catReadNat_catWriteNat (lt_of_lt_of_le hx4_lt hqm_le)
  -- Stage 6: read `α₁ = V[λ_t]`.
  obtain ⟨T6, op6, hop6B, hop6D, hop6Out, hpre6, hrun6⟩ :=
    hrun_op 6 α₀ 0 0 msb p5 0 (blk + t / k) 0 false cat4 (Or.inr (Or.inr (Or.inl rfl)))
      (by omega) hdstV (by omega) hα0_S (by omega) (by omega) hp5B (by rw [hread4]; exact hx4_lt)
  set α₁ := baseQOpOut op6
  have hα1_eq : α₁ = (blk4 vIdx (slotOf hk0 ⟨t, ht⟩)).val := by
    rw [hop6Out rfl, hread4]
    have hdec := baseQDecode_baseQEncode hq0 (regsOfBlocks hq0 hblk_pos blk4) ⟨blk + t / k, hdstV⟩
    have hval : (baseQEncode q m (regsOfBlocks hq0 hblk_pos blk4) / q ^ (blk + t / k)) % q =
        (regsOfBlocks hq0 hblk_pos blk4 ⟨blk + t / k, hdstV⟩).val := by
      simpa only [baseQDecode_val] using congrArg Fin.val hdec
    rw [hval, regsOfBlocks_val]
    have hdiv : (blk + t / k) / blk = 1 := by
      rw [Nat.add_div_left _ hblk_pos, Nat.div_eq_of_lt (div_lt_blockLen ht hk0), zero_add]
    have hmod : (blk + t / k) % blk = t / k := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (div_lt_blockLen ht hk0)]
    have hb : (⟨(blk + t / k) / blk, (Nat.div_lt_iff_lt_mul hblk_pos).mpr hdstV⟩ : Fin (r + 2)) =
        vIdx := Fin.ext hdiv
    have hs' : (⟨(blk + t / k) % blk, Nat.mod_lt _ hblk_pos⟩ : Fin blk) = slotOf hk0 ⟨t, ht⟩ :=
      Fin.ext hmod
    rw [hb, hs']
  have hα1_lt : α₁ < q := by rw [hα1_eq]; exact ZMod.val_lt _
  have hα1_S : α₁ ≤ Smax := by dsimp only [Smax]; omega
  have hrun6' : alg2ModRun edge
      (P, ((6, α₀, 0, 0), (msb, false)), (p5, baseQOpInit q B 0 (blk + t / k) 0 0 false)) cat4 T6 =
      ((P, ((7, α₀, α₁, 0), (msb, false)),
        (progPModInit n s t ℓ k q r blk B false, op6)), cat4) := by
    rw [hrun6]
    have hfix : baseQOpStep op6 false = op6 := baseQOpStep_of_done hop6D false
    simp [alg2ModStep, P, hfix, hop6D, α₁]
  -- Stage 7: backward `(P^{(ℓ)}_{s,t})^{-1}`, restoring `blk3` and `cat3`.
  obtain ⟨T7, p7, hp7B, hpre7, hrun7⟩ :=
    hrun_prog 7 α₀ α₁ 0 msb false op6 cat4 (Or.inr (Or.inr (Or.inr rfl)))
      (baseQOpInit q B 1 (s / k) 0 1 true)
      (fun pEnd hpd => by
        simp [alg2ModStep, P, progPModStep_of_done hpd false false, hpd])
      hα0_S hα1_S (by omega) hop6B (by rw [hread4]; exact hx4_lt)
  have hcat7_eq : catWriteNat cat4 B (baseQEncode q m (regsOfBlocks hq0 hblk_pos
      (progPModSigned adj hk0 (if false then 1 else -1) ℓ s t uIdx vIdx r ws
        (blocksOfRegs (baseQDecode q m hq0 (catReadNat cat4 B)))))) = cat3 := by
    have hdec4 : blocksOfRegs (baseQDecode q m hq0 (catReadNat cat4 B)) = blk4 := by
      rw [hread4, funext (baseQDecode_baseQEncode hq0 _), blocksOfRegs_regsOfBlocks hq0 hblk_pos]
    rw [hdec4]
    have hinv : progPModSigned adj hk0 (if false then 1 else -1) ℓ s t uIdx vIdx r ws blk4 = blk3 :=
      progPModInv_progPMod adj hk0 hℓ s t hr hdist blk3
    rw [hinv, ← hdec3, catWriteNat_catWriteNat]
    rw [regsOfBlocks_blocksOfRegs hq0 hblk_pos,
      baseQEncode_baseQDecode hq0 (by rw [hread3]; exact hx3_lt)]
    exact catWriteNat_catReadNat cat3 B
  rw [hcat7_eq] at hrun7
  -- Stage 8: `U[λ_s] ← U[λ_s] - 1 mod q`, restoring `blk0` and `cat0`!
  obtain ⟨T8, op8, hop8B, hop8D, _, hpre8, hrun8⟩ :=
    hrun_op 8 α₀ α₁ 0 msb p7 1 (s / k) 1 true cat3 (Or.inr (Or.inr (Or.inr rfl)))
      (by omega) hdstU (by omega) hα0_S hα1_S (by omega) hp7B (by rw [hread3]; exact hx3_lt)
  obtain ⟨hx8_lt, hblk8_eq⟩ :=
    blocksOfRegs_update_unit hq0 hk0 (by omega) ⟨s, hs⟩ true cat3 (by rw [hread3]; exact hx3_lt)
  have hcat8_eq :
      catWriteNat cat3 B (baseQUpdateVal q (catReadNat cat3 B) (s / k) 1 true) = cat0 := by
    have hblk_back : blocksOfRegs (r := r) (n := n) (k := k) (q := q)
        (baseQDecode q m hq0 (baseQUpdateVal q (catReadNat cat3 B) (s / k) 1 true)) = blk0 := by
      have hdec3' : blocksOfRegs (r := r) (n := n) (k := k) (q := q)
          (baseQDecode q ((r + 2) * blockLen n k) hq0
            (catReadNat cat3 (baseQBits q ((r + 2) * blockLen n k)))) = blk3 := hdec3
      rw [hblk8_eq]
      simp only [↓reduceIte, hdec3']
      funext idx lam
      by_cases h : idx = uIdx
      · subst h; simp [blk3, uIdx]
      · simp [blk3, uIdx]
    have hx_back : baseQUpdateVal q (catReadNat cat3 B) (s / k) 1 true = catReadNat cat0 B := by
      set r8 := baseQDecode q m hq0 (baseQUpdateVal q (catReadNat cat3 B) (s / k) 1 true)
      have hr8 : r8 = baseQDecode q m hq0 (catReadNat cat0 B) := by
        rw [← regsOfBlocks_blocksOfRegs hq0 hblk_pos r8, hblk_back]
        exact regsOfBlocks_blocksOfRegs hq0 hblk_pos _
      rw [← baseQEncode_baseQDecode hq0 hx8_lt]
      change baseQEncode q m r8 = catReadNat cat0 B
      rw [hr8, baseQEncode_baseQDecode hq0 hx0]
    rw [hx_back, catWriteNat_catWriteNat]
    exact catWriteNat_catReadNat cat0 B
  have hrun8' : alg2ModRun edge
      (P, ((8, α₀, α₁, 0), (msb, false)), (p7, baseQOpInit q B 1 (s / k) 0 1 true)) cat3 T8 =
      ((P, ((9, α₀, α₁, 0), (msb, false)), (p7, op8)), cat0) := by
    rw [hrun8]
    have hfix : baseQOpStep op8 false = op8 := baseQOpStep_of_done hop8D false
    simp [alg2ModStep, P, hfix, hop8D, hcat8_eq]
  -- Stage 9 (1 step): restore MSB bit `cat (B - 1) := msb`, halt with `(α₁ + q - α₀) % q`.
  have hcat_restored : Function.update cat0 ((B - 1 : ℕ) : ℤ) msb = cat := by
    funext z
    by_cases hz : z = ((B - 1 : ℕ) : ℤ)
    · subst hz; simp [msb]
    · simp [cat0, Function.update_of_ne hz]
  have hS9 : alg2ModRun edge (P, ((9, α₀, α₁, 0), (msb, false)), (p7, op8)) cat0 1 =
      ((P, ((9, α₀, α₁, (α₁ + q - α₀) % q), (msb, true)), (p7, op8)), cat) := by
    rw [alg2ModRun, Function.iterate_one]
    simp [alg2ModStepCfg, alg2ModDone, alg2ModCatIdx, alg2ModCatWrite, alg2ModStep, P,
      hcat_restored]
  -- Algebraic output identity: `(α₁ + q - α₀) % q = walkCount adj ℓ ⟨s, hs⟩ ⟨t, ht⟩ % q`.
  have hout_eq : (α₁ + q - α₀) % q = walkCount adj ℓ ⟨s, hs⟩ ⟨t, ht⟩ % q := by
    have halg := alg2Run_eq adj hk0 ℓ hℓ uIdx vIdx r hr ws hdist ⟨s, hs⟩ ⟨t, ht⟩ blk0
    have hdiff_zmod : blk4 vIdx (slotOf hk0 ⟨t, ht⟩) - blk1 vIdx (slotOf hk0 ⟨t, ht⟩) =
        (walkCount adj ℓ ⟨s, hs⟩ ⟨t, ht⟩ : ZMod q) := by
      have hfst := congrArg Prod.fst halg
      rw [alg2Run_eq_steps] at hfst; dsimp only at hfst
      have hst2 := progPModInv_progPMod adj hk0 hℓ s t hr hdist blk0
      simpa [blk1, blk3, blk4, hst2] using hfst
    have hz_eq : (((α₁ + q - α₀) % q : ℕ) : ZMod q) =
        ((walkCount adj ℓ ⟨s, hs⟩ ⟨t, ht⟩ % q : ℕ) : ZMod q) := by
      rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_sub (by omega : α₀ ≤ α₁ + q), Nat.cast_add,
        ZMod.natCast_self, add_zero, hα1_eq, hα0_eq, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        hdiff_zmod]
    have hval := congrArg ZMod.val hz_eq
    rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hq0), ZMod.val_natCast_of_lt (Nat.mod_lt _ hq0)]
      at hval
  -- Total step count and prefix/final assembly.
  set Ttot := 1 + T1 + T2 + T3 + T4 + T5 + T6 + T7 + T8 + 1
  have hreach1 : alg2ModRun edge st0 cat (1 + T1) =
      ((P, ((2, 0, 0, 0), (msb, false)),
        (p1, baseQOpInit q B 0 (blk + t / k) 0 0 false)), cat1) := by
    rw [alg2ModRun_add, hS0]; exact hrun1
  have hreach2 : alg2ModRun edge st0 cat (1 + T1 + T2) =
      ((P, ((3, α₀, 0, 0), (msb, false)),
        (progPModInit n s t ℓ k q r blk B false, op2)), cat1) := by
    rw [alg2ModRun_add, hreach1]; exact hrun2'
  have hreach3 : alg2ModRun edge st0 cat (1 + T1 + T2 + T3) =
      ((P, ((4, α₀, 0, 0), (msb, false)), (p3, baseQOpInit q B 1 (s / k) 0 1 false)), cat0) := by
    rw [alg2ModRun_add, hreach2]; exact hrun3
  have hreach4 : alg2ModRun edge st0 cat (1 + T1 + T2 + T3 + T4) =
      ((P, ((5, α₀, 0, 0), (msb, false)),
        (progPModInit n s t ℓ k q r blk B true, op4)), cat3) := by
    rw [alg2ModRun_add, hreach3]; exact hrun4'
  have hreach5 : alg2ModRun edge st0 cat (1 + T1 + T2 + T3 + T4 + T5) =
      ((P, ((6, α₀, 0, 0), (msb, false)),
        (p5, baseQOpInit q B 0 (blk + t / k) 0 0 false)), cat4) := by
    rw [alg2ModRun_add, hreach4]; exact hrun5
  have hreach6 : alg2ModRun edge st0 cat (1 + T1 + T2 + T3 + T4 + T5 + T6) =
      ((P, ((7, α₀, α₁, 0), (msb, false)),
        (progPModInit n s t ℓ k q r blk B false, op6)), cat4) := by
    rw [alg2ModRun_add, hreach5]; exact hrun6'
  have hreach7 : alg2ModRun edge st0 cat (1 + T1 + T2 + T3 + T4 + T5 + T6 + T7) =
      ((P, ((8, α₀, α₁, 0), (msb, false)), (p7, baseQOpInit q B 1 (s / k) 0 1 true)), cat3) := by
    rw [alg2ModRun_add, hreach6]; exact hrun7
  have hreach8 : alg2ModRun edge st0 cat (1 + T1 + T2 + T3 + T4 + T5 + T6 + T7 + T8) =
      ((P, ((9, α₀, α₁, 0), (msb, false)), (p7, op8)), cat0) := by
    rw [alg2ModRun_add, hreach7]; exact hrun8'
  have hreach9 : alg2ModRun edge st0 cat Ttot =
      ((P, ((9, α₀, α₁, (α₁ + q - α₀) % q), (msb, true)), (p7, op8)), cat) := by
    dsimp only [Ttot]; rw [alg2ModRun_add, hreach8]; exact hS9
  have hpre_all : ∀ i < Ttot,
      alg2ModDone (alg2ModRun edge st0 cat i).1 = false ∧
      alg2ModCatIdx (alg2ModRun edge st0 cat i).1 < B ∧
      Alg2ModBounded Smax cap r k (alg2ModRun edge st0 cat i).1 := by
    intro i hi
    by_cases h0 : i < 1
    · have : i = 0 := by omega
      subst this; exact hS0_pre
    · by_cases h1 : i < 1 + T1
      · rw [show i = 1 + (i - 1) by omega, alg2ModRun_add, hS0]
        exact hpre1 (i - 1) (by omega)
      · by_cases h2 : i < 1 + T1 + T2
        · rw [show i = (1 + T1) + (i - (1 + T1)) by omega, alg2ModRun_add, hreach1]
          exact hpre2 (i - (1 + T1)) (by omega)
        · by_cases h3 : i < 1 + T1 + T2 + T3
          · rw [show i = (1 + T1 + T2) + (i - (1 + T1 + T2)) by omega, alg2ModRun_add, hreach2]
            exact hpre3 (i - (1 + T1 + T2)) (by omega)
          · by_cases h4 : i < 1 + T1 + T2 + T3 + T4
            · rw [show i = (1 + T1 + T2 + T3) + (i - (1 + T1 + T2 + T3)) by omega,
                alg2ModRun_add, hreach3]
              exact hpre4 (i - (1 + T1 + T2 + T3)) (by omega)
            · by_cases h5 : i < 1 + T1 + T2 + T3 + T4 + T5
              · rw [show i = (1 + T1 + T2 + T3 + T4) + (i - (1 + T1 + T2 + T3 + T4)) by omega,
                  alg2ModRun_add, hreach4]
                exact hpre5 (i - (1 + T1 + T2 + T3 + T4)) (by omega)
              · by_cases h6 : i < 1 + T1 + T2 + T3 + T4 + T5 + T6
                · rw [show i = (1 + T1 + T2 + T3 + T4 + T5) +
                      (i - (1 + T1 + T2 + T3 + T4 + T5)) by omega, alg2ModRun_add, hreach5]
                  exact hpre6 (i - (1 + T1 + T2 + T3 + T4 + T5)) (by omega)
                · by_cases h7 : i < 1 + T1 + T2 + T3 + T4 + T5 + T6 + T7
                  · rw [show i = (1 + T1 + T2 + T3 + T4 + T5 + T6) +
                        (i - (1 + T1 + T2 + T3 + T4 + T5 + T6)) by omega,
                      alg2ModRun_add, hreach6]
                    exact hpre7 (i - (1 + T1 + T2 + T3 + T4 + T5 + T6)) (by omega)
                  · by_cases h8 : i < 1 + T1 + T2 + T3 + T4 + T5 + T6 + T7 + T8
                    · rw [show i = (1 + T1 + T2 + T3 + T4 + T5 + T6 + T7) +
                          (i - (1 + T1 + T2 + T3 + T4 + T5 + T6 + T7)) by omega,
                        alg2ModRun_add, hreach7]
                      exact hpre8 (i - (1 + T1 + T2 + T3 + T4 + T5 + T6 + T7)) (by omega)
                    · have h9 : i = 1 + T1 + T2 + T3 + T4 + T5 + T6 + T7 + T8 := by
                        dsimp only [Ttot] at hi; omega
                      rw [h9, hreach8]
                      exact ⟨rfl, by simp [alg2ModCatIdx, P]; omega,
                        mkBnd 9 α₀ α₁ 0 msb false p7 op8 le_rfl hα0_S hα1_S (by omega) hp7B hop8B⟩
  refine ⟨Ttot, by rw [hreach9]; rfl, fun i hi => ⟨(hpre_all i hi).1, (hpre_all i hi).2.1⟩,
    fun i hi => ?_, by rw [hreach9], by rw [hreach9]; exact hout_eq⟩
  · rcases lt_or_eq_of_le hi with hlt | rfl
    · exact (hpre_all i hlt).2.2
    · rw [hreach9]
      have hout_S : (α₁ + q - α₀) % q ≤ Smax := by
        have := Nat.mod_lt (α₁ + q - α₀) hq0
        dsimp only [Smax]; omega
      exact mkBnd 9 α₀ α₁ ((α₁ + q - α₀) % q) msb true p7 op8 le_rfl hα0_S hα1_S hout_S hp7B hop8B

end Papers.arxiv_2602_21088
