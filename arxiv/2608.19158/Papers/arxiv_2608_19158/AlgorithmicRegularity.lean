module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Jordan Docter, Carmen Strassle,
   Li-Yang Tan, "Quantum Speedups Require Structure or Depth", arXiv:2608.19158,
   https://arxiv.org/abs/2608.19158. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Languages.Probabilistic.Iteration
public import Papers.arxiv_2608_19158.HeavyHitterPPT
public import Papers.arxiv_2608_19158.OracleRestrict

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Algorithmic Regularity Lemma (`cor:algorithmic_regularity_lemma`)

This module formalizes the algorithmic regularity lemma (`cor:algorithmic_regularity_lemma`,
`oracle-implications.tex:131-143`) of `arXiv:2608.19158`, parameterized by a generic strict PPT
circuit decider `dec` so that it instantiates both `cor:algorithmic_regularity_lemma`
(`PromiseBPP = PromiseBQP`) here and `claim:QNC-regularity` (`PromiseQNC ⊆ PromiseQuasi`) in
`QNCRegularity.lean`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2608_19158.regStepBound`, `regStepConf`, `regStep`, `algorithmicRegularityProg`:
  adaptive strict oracle PPT restriction finder iteratively invoking `heavyHitterProg` on
  `restrictCircuit C π` and querying the oracle on returned heavy words.

## Main results

* `Papers.arxiv_2608_19158.isOraclePPTOn_algorithmicRegularityProg`: strict oracle PPT
  certificate for `algorithmicRegularityProg`.
* `Papers.arxiv_2608_19158.algorithmicRegularityProg_correct`: exact regularity and consistency
  error bound `(1 / 2) ^ conf` over a uniform oracle `y : Fin (2^(m+1) - 1) → Bool` and internal
  randomness, proved via extremal-selector reduction to `robust_slot_regularity_lemma`.
* `Papers.arxiv_2608_19158.cor_algorithmic_regularity_lemma`: formal statement of Corollary
  `cor:algorithmic_regularity_lemma` under `PromiseBPP = PromiseBQP`.
-/

public section

open scoped BigOperators ENNReal
open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Complexity Cslib.Probability
open Turing.MultiTapeTM

namespace Papers.arxiv_2608_19158

/-! ### Part 1: Algorithmic Regularity Program and Strict Oracle PPT Certificate -/

/-- Exact iteration bound matching `robust_slot_regularity_lemma` at `c = 1/2`, `η = 1 / invEta`,
and `δ = exp (-(conf + 3))`. -/
@[expose] def regStepBound (C : LayeredOracleCircuit) (invEta conf : ℕ) : ℕ :=
  let P := C.effectiveRounds * C.effectiveSlots
  let e := max invEta 1
  32 * P ^ 2 * (conf + 3) * e ^ 2 + 4 * P * e + 1

lemma regStepBound_eq (C : LayeredOracleCircuit) (invEta conf : ℕ) :
    regStepBound C invEta conf =
      32 * (C.effectiveRounds * C.effectiveSlots) ^ 2 * (conf + 3) * (max invEta 1) ^ 2 +
        4 * (C.effectiveRounds * C.effectiveSlots) * max invEta 1 + 1 := rfl

/-- Per-step confidence parameter for `algorithmicRegularityProg`. -/
@[expose] def regStepConf (C : LayeredOracleCircuit) (invEta conf : ℕ) : ℕ :=
  conf + Nat.clog 2 (regStepBound C invEta conf) + 1

/-- Input type for `algorithmicRegularityProg`: `((C, x), (invEta, (conf, budget)))`. -/
abbrev RegIn := (LayeredOracleCircuit × List Bool) × (ℕ × ℕ × ℕ)

/-- Canonical polynomial-time encoding for `RegIn`. -/
abbrev encRegIn : RegIn ↪ List Bool :=
  encPair (encPair encLayeredOracleCircuit encBits) (encPair encUnary (encPair encUnary encUnary))

/-- Loop state for `algorithmicRegularityProg`: `(π, done)`. -/
abbrev RegState := List (List Bool × Bool) × Bool

/-- Canonical polynomial-time encoding for `RegState`. -/
abbrev encRegState : RegState ↪ List Bool :=
  encPair (encList (encPair encBits encBool)) encBool

/-- One adaptive step of `algorithmicRegularityProg`: if `done`, stay fixed; otherwise call
`heavyHitterProg` on `restrictCircuit C π`, stop if `none` or duplicate, else query the oracle
on the returned heavy word `w` and append `(w, O w)` to `π`. -/
noncomputable def regStep (dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool)
    (p : RegIn) (st : RegState) : WordOracleComp Unit RegState :=
  let C := p.1.1
  let x := p.1.2
  let invEta := p.2.1
  let conf := p.2.2.1
  let budget := p.2.2.2
  let π := st.1
  let done := st.2
  if done then
    pure (π, true)
  else do
    let optW ← ProbOracleComp.sample
      (heavyHitterProg dec
        ((restrictCircuit C π, x), (invEta, regStepConf C invEta conf, budget)))
    if optW.isSome then
      let w := optW.getD []
      if π.any (fun entry ↦ entry.1 == w) then
        pure (π, true)
      else do
        let ans ← List.take 1 <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool ↦ List Bool) ((), w)
        pure (π ++ [(w, ans.headD false)], false)
    else
      pure (π, true)

lemma regStep_true (dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool)
    (p : RegIn) (π : List (List Bool × Bool)) :
    regStep dec p (π, true) = pure (π, true) := by
  unfold regStep; simp

lemma regStep_false (dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool)
    (p : RegIn) (π : List (List Bool × Bool)) :
    regStep dec p (π, false) = (do
      let optW ← ProbOracleComp.sample
        (heavyHitterProg dec
          ((restrictCircuit p.1.1 π, p.1.2),
           (p.2.1, regStepConf p.1.1 p.2.1 p.2.2.1, p.2.2.2)))
      if optW.isSome then
        let w := optW.getD []
        if π.any (fun entry ↦ entry.1 == w) then
          pure (π, true)
        else do
          let ans ← List.take 1 <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool ↦ List Bool) ((), w)
          pure (π ++ [(w, ans.headD false)], false)
      else
        pure (π, true)) := by
  unfold regStep; simp

/-- Generic strict oracle PPT algorithmic regularity procedure (`cor:algorithmic_regularity_lemma`
and `claim:QNC-regularity`). If `C.maxParallelSlots = 0` (`C` makes no queries), returns `[]`
immediately; otherwise runs `regStepBound C invEta conf` adaptive steps of `regStep`. -/
noncomputable def algorithmicRegularityProg
    (dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool)
    (p : RegIn) : WordOracleComp Unit (List (List Bool × Bool)) :=
  if p.1.1.maxParallelSlots == 0 then
    pure []
  else
    Prod.fst <$>
      OracleComp.iterate (regStepBound p.1.1 p.2.1 p.2.2.1) (regStep dec p) ([], false)

lemma algorithmicRegularityProg_of_zero
    (dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool) {p : RegIn}
    (h0 : p.1.1.maxParallelSlots = 0) :
    algorithmicRegularityProg dec p = pure [] := by
  unfold algorithmicRegularityProg; simp [h0]

lemma algorithmicRegularityProg_of_ne_zero
    (dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool) {p : RegIn}
    (h0 : p.1.1.maxParallelSlots ≠ 0) :
    algorithmicRegularityProg dec p =
      Prod.fst <$>
        OracleComp.iterate (regStepBound p.1.1 p.2.1 p.2.2.1) (regStep dec p) ([], false) := by
  unfold algorithmicRegularityProg; simp [h0]

private lemma pt_regStepBound :
    ComputableInPolyTime (fun p : RegIn ↦ regStepBound p.1.1 p.2.1 p.2.2.1) encRegIn encUnary := by
  have hC : ComputableInPolyTime (fun p : RegIn ↦ p.1.1) encRegIn encLayeredOracleCircuit :=
    ComputableInPolyTime.id'.fst'.fst'
  have hP := ComputableInPolyTime.unary_mul'
    (computableInPolyTime_effectiveRounds.comp hC)
    (computableInPolyTime_effectiveSlots.comp hC)
  have he : ComputableInPolyTime (fun p : RegIn ↦ max p.2.1 1) encRegIn encUnary :=
    pt_max_unary_one.comp ComputableInPolyTime.id'.snd'.fst'
  have hconf3 : ComputableInPolyTime (fun p : RegIn ↦ p.2.2.1 + 3) encRegIn encUnary :=
    ComputableInPolyTime.unary_add' ComputableInPolyTime.id'.snd'.snd'.fst'
      (ComputableInPolyTime.const 3)
  have ht1 := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 32)
        ((ComputableInPolyTime.unary_pow 2).comp hP))
      hconf3)
    ((ComputableInPolyTime.unary_pow 2).comp he)
  have ht2 := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hP) he
  exact (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' ht1 ht2)
    (ComputableInPolyTime.const 1)).of_enc_eq fun _ ↦ rfl

private lemma pt_regStepConf :
    ComputableInPolyTime (fun p : RegIn ↦ regStepConf p.1.1 p.2.1 p.2.2.1) encRegIn encUnary := by
  have hconf : ComputableInPolyTime (fun p : RegIn ↦ p.2.2.1) encRegIn encUnary :=
    ComputableInPolyTime.id'.snd'.snd'.fst'
  have hlog := computableInPolyTime_clog2.comp pt_regStepBound
  exact (ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' hconf hlog) (ComputableInPolyTime.const 1)).of_enc_eq
    fun _ ↦ rfl

private lemma isOraclePPTOn_regStep
    {dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool}
    (hdec : IsPPTOn (encPair (encPair encLayeredCircuit encBits) encUnary) encBool dec) :
    IsOraclePPTOn (Operation := Unit) (encPair encRegIn encRegState) encRegState
      (fun pair ↦ regStep dec pair.1 pair.2) := by
  let encS := encPair encRegIn encRegState
  have hdone : ComputableInPolyTime (fun s : RegIn × RegState ↦ s.2.2) encS encBool :=
    ComputableInPolyTime.id'.snd'.snd'
  have hstop : IsOraclePPTOn (Operation := Unit) encS encRegState (fun s ↦ pure (s.2.1, true)) :=
    (ComputableInPolyTime.id'.snd'.fst'.prod (ComputableInPolyTime.const true)).isOraclePPTOn
  -- Build the `else` branch: sample `heavyHitterProg` on `restrictCircuit`, then query if needed.
  have hC : ComputableInPolyTime (fun s : RegIn × RegState ↦ s.1.1.1) encS
      encLayeredOracleCircuit := ComputableInPolyTime.id'.fst'.fst'.fst'
  have hx : ComputableInPolyTime (fun s : RegIn × RegState ↦ s.1.1.2) encS encBits :=
    ComputableInPolyTime.id'.fst'.fst'.snd'
  have hπ : ComputableInPolyTime (fun s : RegIn × RegState ↦ s.2.1) encS
      (encList (encPair encBits encBool)) := ComputableInPolyTime.id'.snd'.fst'
  have hres : ComputableInPolyTime (fun s : RegIn × RegState ↦ restrictCircuit s.1.1.1 s.2.1)
      encS encLayeredOracleCircuit := by
    have h := computableInPolyTime_restrictCircuit.comp (hC.prod hπ)
    dsimp only [Function.comp_def] at h; exact h
  have hconfS : ComputableInPolyTime
      (fun s : RegIn × RegState ↦ regStepConf s.1.1.1 s.1.2.1 s.1.2.2.1) encS encUnary := by
    have h := pt_regStepConf.comp (ComputableInPolyTime.fst encRegIn encRegState)
    dsimp only [Function.comp_def] at h; exact h
  have hinvEta : ComputableInPolyTime (fun s : RegIn × RegState ↦ s.1.2.1) encS encUnary :=
    ComputableInPolyTime.id'.fst'.snd'.fst'
  have hbud : ComputableInPolyTime (fun s : RegIn × RegState ↦ s.1.2.2.2) encS encUnary :=
    ComputableInPolyTime.id'.fst'.snd'.snd'.snd'
  have hheavyArg : ComputableInPolyTime
      (fun s : RegIn × RegState ↦
        ((restrictCircuit s.1.1.1 s.2.1, s.1.1.2),
         (s.1.2.1, regStepConf s.1.1.1 s.1.2.1 s.1.2.2.1, s.1.2.2.2)))
      encS encHeavyIn :=
    (hres.prod hx).prod (hinvEta.prod (hconfS.prod hbud))
  have hsample : IsOraclePPTOn (Operation := Unit) encS (encOption encBits)
      (fun s ↦ ProbOracleComp.sample (heavyHitterProg dec
        ((restrictCircuit s.1.1.1 s.2.1, s.1.1.2),
         (s.1.2.1, regStepConf s.1.1.1 s.1.2.1 s.1.2.2.1, s.1.2.2.2)))) :=
    ((isPPTOn_heavyHitterProg hdec).preprocess hheavyArg).isOraclePPTOn
  -- Continuation on `u : (RegIn × RegState) × Option (List Bool)`.
  let encU := encPair encS (encOption encBits)
  have huπ : ComputableInPolyTime (fun u : (RegIn × RegState) × Option (List Bool) ↦ u.1.2.1)
      encU (encList (encPair encBits encBool)) := ComputableInPolyTime.id'.fst'.snd'.fst'
  have huOpt : ComputableInPolyTime (fun u : (RegIn × RegState) × Option (List Bool) ↦ u.2)
      encU (encOption encBits) := ComputableInPolyTime.id'.snd'
  have hisSome : ComputableInPolyTime
      (fun u : (RegIn × RegState) × Option (List Bool) ↦ u.2.isSome) encU encBool := by
    have h1 : ComputableInPolyTime (fun o : Option (List Bool) ↦ o.isSome)
        (encOption encBits) encBool :=
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bitsIsEmpty.comp
          (ComputableInPolyTime.of_eq (f := encOption encBits) (encOut := encBits)
            fun _ ↦ rfl))).of_enc_eq fun o ↦ by
        cases o <;> rfl
    exact h1.comp huOpt
  have huW : ComputableInPolyTime
      (fun u : (RegIn × RegState) × Option (List Bool) ↦ u.2.getD []) encU encBits := by
    have h := (ComputableInPolyTime.optionGetD encBits).comp
      (huOpt.prod (ComputableInPolyTime.const ([] : List Bool)))
    dsimp only [Function.comp_def] at h; exact h
  have hdup : ComputableInPolyTime
      (fun u : (RegIn × RegState) × Option (List Bool) ↦
        u.1.2.1.any fun entry ↦ entry.1 == u.2.getD []) encU encBool := by
    let encV := encPair encU (encPair encBits encBool)
    have hv1 : ComputableInPolyTime (fun v : ((RegIn × RegState) × Option (List Bool)) ×
        (List Bool × Bool) ↦ v.2.1) encV encBits := ComputableInPolyTime.id'.snd'.fst'
    have hvW : ComputableInPolyTime (fun v : ((RegIn × RegState) × Option (List Bool)) ×
        (List Bool × Bool) ↦ v.1.2.getD []) encV encBits := by
      have h := huW.comp (ComputableInPolyTime.fst encU (encPair encBits encBool))
      dsimp only [Function.comp_def] at h; exact h
    exact ComputableInPolyTime.anyWithInput huπ (hv1.beq hvW)
  have hstopU : IsOraclePPTOn (Operation := Unit) encU encRegState
      (fun u ↦ pure (u.1.2.1, true)) :=
    (huπ.prod (ComputableInPolyTime.const true)).isOraclePPTOn
  have hquery : IsOraclePPTOn (Operation := Unit) encU encBits
      (fun u ↦ List.take 1 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool ↦ List Bool) ((), u.2.getD [])) :=
    IsOraclePPTOn.query_take () huW (ComputableInPolyTime.const 1)
  have happend : ComputableInPolyTime
      (fun q : ((RegIn × RegState) × Option (List Bool)) × List Bool ↦
        (q.1.1.2.1 ++ [(q.1.2.getD [], q.2.headD false)], false))
      (encPair encU encBits) encRegState := by
    let encQ := encPair encU encBits
    have hq1 : ComputableInPolyTime (fun q : ((RegIn × RegState) × Option (List Bool)) ×
        List Bool ↦ q.1) encQ encU := ComputableInPolyTime.id'.fst'
    have hq2 : ComputableInPolyTime (fun q : ((RegIn × RegState) × Option (List Bool)) ×
        List Bool ↦ q.2) encQ encBits := ComputableInPolyTime.id'.snd'
    have hhead : ComputableInPolyTime (fun q : ((RegIn × RegState) × Option (List Bool)) ×
        List Bool ↦ q.2.headD false) encQ encBool :=
      ComputableInPolyTime.bitsHeadDWithInput hq2 (ComputableInPolyTime.const false)
    have hpair : ComputableInPolyTime (fun q : ((RegIn × RegState) × Option (List Bool)) ×
        List Bool ↦ (q.1.2.getD [], q.2.headD false)) encQ (encPair encBits encBool) :=
      (huW.comp hq1).prod hhead
    have hsing : ComputableInPolyTime (fun q : ((RegIn × RegState) × Option (List Bool)) ×
        List Bool ↦ [(q.1.2.getD [], q.2.headD false)])
        encQ (encList (encPair encBits encBool)) :=
      ComputableInPolyTime.cons' hpair (ComputableInPolyTime.const [])
    have happ : ComputableInPolyTime (fun q : ((RegIn × RegState) × Option (List Bool)) ×
        List Bool ↦ q.1.1.2.1 ++ [(q.1.2.getD [], q.2.headD false)])
        encQ (encList (encPair encBits encBool)) :=
      (ComputableInPolyTime.listAppend (encPair encBits encBool)).comp ((huπ.comp hq1).prod hsing)
    exact happ.prod (ComputableInPolyTime.const false)
  have hqbranch : IsOraclePPTOn (Operation := Unit) encU encRegState
      (fun u ↦ do
        let ans ← List.take 1 <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool ↦ List Bool) ((), u.2.getD [])
        pure (u.1.2.1 ++ [(u.2.getD [], ans.headD false)], false)) :=
    (hquery.map_with (f := fun u ans ↦ (u.1.2.1 ++ [(u.2.getD [], ans.headD false)], false))
      happend).congr fun u State oracle s ↦ by
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_pure]
      rw [← PMF.bind_pure_comp]
      rfl
  have hcont : IsOraclePPTOn (Operation := Unit) encU encRegState
      (fun u ↦ if u.2.isSome then
          if u.1.2.1.any fun entry ↦ entry.1 == u.2.getD [] then pure (u.1.2.1, true)
          else do
            let ans ← List.take 1 <$>
              ProbOracleComp.query (spec := fun _ : Unit × List Bool ↦ List Bool) ((), u.2.getD [])
            pure (u.1.2.1 ++ [(u.2.getD [], ans.headD false)], false)
        else pure (u.1.2.1, true)) :=
    IsOraclePPTOn.cond hisSome (IsOraclePPTOn.cond hdup hstopU hqbranch) hstopU
  have helse := IsOraclePPTOn.bind_with
    (second := fun s optW ↦ if optW.isSome then
        if s.2.1.any fun entry ↦ entry.1 == optW.getD [] then pure (s.2.1, true)
        else do
          let ans ← List.take 1 <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool ↦ List Bool) ((), optW.getD [])
          pure (s.2.1 ++ [(optW.getD [], ans.headD false)], false)
      else pure (s.2.1, true))
    hsample hcont
  exact (IsOraclePPTOn.cond hdone hstop helse).congr fun s State oracle st ↦ by
    unfold regStep; rfl

/-- Strict oracle PPT certificate for `algorithmicRegularityProg` from any strict PPT decider
`dec`. -/
theorem isOraclePPTOn_algorithmicRegularityProg
    {dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool}
    (hdec : IsPPTOn (encPair (encPair encLayeredCircuit encBits) encUnary) encBool dec) :
    IsOraclePPTOn (Operation := Unit) encRegIn (encList (encPair encBits encBool))
      (algorithmicRegularityProg dec) := by
  have hC : ComputableInPolyTime (fun p : RegIn ↦ p.1.1) encRegIn encLayeredOracleCircuit :=
    ComputableInPolyTime.id'.fst'.fst'
  have hm : ComputableInPolyTime (fun p : RegIn ↦ p.1.1.queryWidth) encRegIn encUnary := by
    have h : ComputableInPolyTime LayeredOracleCircuit.queryWidth
        encLayeredOracleCircuit encUnary := by fun_prop
    exact h.comp hC
  have hcond : ComputableInPolyTime (fun p : RegIn ↦ p.1.1.maxParallelSlots == 0)
      encRegIn encBool :=
    ComputableInPolyTime.unary_beq (computableInPolyTime_maxParallelSlots.comp hC)
      (ComputableInPolyTime.const 0)
  have hzero : IsOraclePPTOn (Operation := Unit) encRegIn (encList (encPair encBits encBool))
      (fun _ ↦ pure []) :=
    (ComputableInPolyTime.const ([] : List (List Bool × Bool))).isOraclePPTOn
  have hinit : ComputableInPolyTime (fun _ : RegIn ↦ (([] : List (List Bool × Bool)), false))
      encRegIn encRegState :=
    ComputableInPolyTime.const (([] : List (List Bool × Bool)), false)
  let inv : RegIn → ℕ → RegState → Prop := fun p i st ↦
    st.1.length ≤ i ∧ ∀ entry ∈ st.1, entry.1.length ≤ p.1.1.queryWidth
  have hbase : ∀ p : RegIn, inv p 0 ([], false) := fun _ ↦ ⟨le_rfl, fun _ h ↦ by simp at h⟩
  have hpres : ∀ p i st, i < regStepBound p.1.1 p.2.1 p.2.2.1 → inv p i st →
      ∀ next ∈ OracleComp.support (regStep dec p st), inv p (i + 1) next := by
    intro p i st _ ⟨hlen, heach⟩ next hnext
    unfold regStep at hnext
    dsimp only at hnext
    split_ifs at hnext with hdone
    · simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hnext
      subst hnext; dsimp only [inv]; exact ⟨by omega, heach⟩
    · simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff] at hnext
      obtain ⟨optW, hopt_supp, hcont_supp⟩ := hnext
      split_ifs at hcont_supp with hisSome hdup
      · simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff] at hcont_supp
        subst hcont_supp; dsimp only [inv]; exact ⟨by omega, heach⟩
      · rw [OracleComp.mem_supportWith_bind_iff] at hcont_supp
        obtain ⟨ans, _, hpure⟩ := hcont_supp
        simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff] at hpure
        subst hpure
        cases hopt_eq : optW with
        | none => simp [hopt_eq] at hisSome
        | some w =>
          have hw_supp : some w ∈ (ProbComp.eval (heavyHitterProg dec
              ((restrictCircuit p.1.1 st.1, p.1.2),
               (p.2.1, regStepConf p.1.1 p.2.1 p.2.2.1, p.2.2.2)))).support := by
            rw [← hopt_eq, ← ProbOracleComp.support_sample (spec := fun _ : Unit × List Bool ↦
              List Bool)]
            exact hopt_supp
          have hw_len : w.length ≤ p.1.1.queryWidth := by
            have := heavyHitterProg_word_length_le dec _ hw_supp
            rwa [queryWidth_restrictCircuit] at this
          refine ⟨by simp; omega, fun entry hentry ↦ ?_⟩
          simp only [List.mem_append, List.mem_singleton, Option.getD_some] at hentry
          rcases hentry with h1 | rfl
          · exact heach entry h1
          · exact hw_len
      · simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff] at hcont_supp
        subst hcont_supp; dsimp only [inv]; exact ⟨by omega, heach⟩
  have hD_poly : PolyBounded (fun p : RegIn ↦ (encRegIn p).length)
      (fun p ↦ regStepBound p.1.1 p.2.1 p.2.2.1) := by
    simpa [encUnary_apply, List.length_replicate] using pt_regStepBound.polyBounded_length
  have hm_poly : PolyBounded (fun p : RegIn ↦ (encRegIn p).length)
      (fun p ↦ p.1.1.queryWidth) := by
    simpa [encUnary_apply, List.length_replicate] using hm.polyBounded_length
  have hsize : PolyBounded (fun p : RegIn ↦ (encRegIn p).length)
      (fun p ↦ 2 * (regStepBound p.1.1 p.2.1 p.2.2.1 * (4 * p.1.1.queryWidth + 5)) + 2) :=
    ((PolyBounded.const 2).mul
      (hD_poly.mul (((PolyBounded.const 4).mul hm_poly).add (.const 5)))).add (.const 2)
  have hbound : ∀ p i st, i ≤ regStepBound p.1.1 p.2.1 p.2.2.1 → inv p i st →
      (encRegState st).length ≤
        2 * (regStepBound p.1.1 p.2.1 p.2.2.1 * (4 * p.1.1.queryWidth + 5)) + 2 := by
    intro p i st hi ⟨hlen, heach⟩
    rw [length_encPair, length_encList]
    have hsum_le : (st.1.map fun e ↦ 2 * (encPair encBits encBool e).length + 1).sum ≤
        (st.1.map fun _ ↦ 4 * p.1.1.queryWidth + 5).sum :=
      List.sum_le_sum fun e he ↦ by
        rw [length_encPair]
        simp only [encBits_apply, encBool_apply, List.length_singleton]
        have := heach e he
        omega
    have hlist_le : (st.1.map fun e ↦ 2 * (encPair encBits encBool e).length + 1).sum ≤
        regStepBound p.1.1 p.2.1 p.2.2.1 * (4 * p.1.1.queryWidth + 5) := by
      refine hsum_le.trans ?_
      simp only [List.map_const', List.sum_replicate, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (hlen.trans hi)
    simp only [encBool_apply, List.length_singleton]
    omega
  have hloop := (IsOraclePPTOn.iterateWith_spec pt_regStepBound hinit
    (isOraclePPTOn_regStep hdec) inv hbase hpres hsize hbound).1
  have hproj : IsOraclePPTOn (Operation := Unit) encRegIn (encList (encPair encBits encBool))
      (fun p ↦ Prod.fst <$>
        OracleComp.iterate (regStepBound p.1.1 p.2.1 p.2.2.1) (regStep dec p) ([], false)) :=
    hloop.map ComputableInPolyTime.id'.fst'
  exact (IsOraclePPTOn.cond hcond hzero hproj).congr fun p State oracle s ↦ by
    unfold algorithmicRegularityProg; rfl

/-! ### Part 2: Regularity & Consistency Proof via Extremal-Selector Reduction -/

private lemma ennreal_sum_tsum {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    (∑ i ∈ s, ∑' a, f i a) = ∑' a, ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, ih, tsum_add]

private lemma sum_restrictInput_split_ennreal {N : ℕ} (π : Restriction N) {i : Fin N}
    (hi : π i = none) (f : (Fin N → Bool) → ℝ≥0∞) :
    2 * ∑ y : Fin N → Bool, f (restrictInput π y) =
      (∑ y : Fin N → Bool, f (restrictInput (Function.update π i (some false)) y)) +
      (∑ y : Fin N → Bool, f (restrictInput (Function.update π i (some true)) y)) := by
  have hsplit : ∑ y : Fin N → Bool, f (restrictInput π y) =
      (∑ y ∈ Finset.univ.filter (fun y : Fin N → Bool ↦ y i = false), f (restrictInput π y)) +
      (∑ y ∈ Finset.univ.filter (fun y : Fin N → Bool ↦ y i = true), f (restrictInput π y)) := by
    have h := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y : Fin N → Bool ↦ y i = false) (fun y ↦ f (restrictInput π y))).symm
    have hnot : Finset.univ.filter (fun y : Fin N → Bool ↦ ¬ y i = false) =
        Finset.univ.filter (fun y : Fin N → Bool ↦ y i = true) := by
      ext y; simp
    rwa [hnot] at h
  have hbij : ∀ b : Bool,
      ∑ y : Fin N → Bool, f (restrictInput (Function.update π i (some b)) y) =
        2 * ∑ y ∈ Finset.univ.filter (fun y : Fin N → Bool ↦ y i = b),
          f (restrictInput π y) := fun b ↦ by
    have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y : Fin N → Bool ↦ y i = b)
      (fun y ↦ f (restrictInput (Function.update π i (some b)) y))).symm
    have hsame : ∑ y ∈ Finset.univ.filter (fun y : Fin N → Bool ↦ y i = b),
        f (restrictInput (Function.update π i (some b)) y) =
        ∑ y ∈ Finset.univ.filter (fun y : Fin N → Bool ↦ y i = b),
          f (restrictInput π y) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hyb : y i = b := (Finset.mem_filter.mp hy).2
      congr 1; funext j
      by_cases hj : j = i
      · subst hj; rw [restrictInput_eq_of_some (b := b) (by simp), restrictInput_eq_of_none hi, hyb]
      · cases hπ : π j with
        | none =>
          rw [restrictInput_eq_of_none (by simpa [Function.update_of_ne hj] using hπ),
            restrictInput_eq_of_none hπ]
        | some c =>
          rw [restrictInput_eq_of_some (b := c) (by simpa [Function.update_of_ne hj] using hπ),
            restrictInput_eq_of_some (b := c) hπ]
    have hflip : ∑ y ∈ Finset.univ.filter (fun y : Fin N → Bool ↦ ¬ y i = b),
        f (restrictInput (Function.update π i (some b)) y) =
        ∑ y ∈ Finset.univ.filter (fun y : Fin N → Bool ↦ y i = b),
          f (restrictInput π y) := by
      refine Finset.sum_nbij (fun y ↦ Function.update y i b) ?_ ?_ ?_ ?_
      · intro y _; simp
      · intro y₁ hy₁ y₂ hy₂ heq
        have h1 : y₁ i = !b := by
          have := (Finset.mem_filter.mp hy₁).2; cases b <;> cases h : y₁ i <;> simp_all
        have h2 : y₂ i = !b := by
          have := (Finset.mem_filter.mp hy₂).2; cases b <;> cases h : y₂ i <;> simp_all
        funext j
        by_cases hj : j = i
        · subst hj; rw [h1, h2]
        · have := congrFun heq j; simpa [Function.update_of_ne hj] using this
      · intro y hy
        have hyb : y i = b := (Finset.mem_filter.mp hy).2
        refine ⟨Function.update y i (!b), ?_, ?_⟩
        · simp
        · funext j
          by_cases hj : j = i
          · subst hj; simp [hyb]
          · simp [Function.update_of_ne hj]
      · intro y _
        congr 1; funext j
        by_cases hj : j = i
        · subst hj
          rw [restrictInput_eq_of_some (b := b) (by simp), restrictInput_eq_of_none hi,
            Function.update_self]
        · cases hπ : π j with
          | none =>
            rw [restrictInput_eq_of_none (by simpa [Function.update_of_ne hj] using hπ),
              restrictInput_eq_of_none hπ, Function.update_of_ne hj]
          | some c =>
            rw [restrictInput_eq_of_some (b := c) (by simpa [Function.update_of_ne hj] using hπ),
              restrictInput_eq_of_some (b := c) hπ]
    rw [hsp, hsame, hflip, two_mul]
  rw [hbij false, hbij true, ← mul_add, hsplit]

private lemma restrictionOfList_append_new {m : ℕ} {π : List (List Bool × Bool)}
    {i : Fin (2 ^ (m + 1) - 1)} (hnone : restrictionOfList m π i = none) (b : Bool) :
    restrictionOfList m (π ++ [(queryWordOfFin m i, b)]) =
      Function.update (restrictionOfList m π) i (some b) := by
  funext j
  simp only [restrictionOfList_apply]
  rw [List.find?_append]
  by_cases hji : j = i
  · subst hji
    have hf : π.find? (fun p ↦ p.1 == queryWordOfFin m j) = none := by
      simp only [restrictionOfList_apply] at hnone
      cases h : π.find? (fun p ↦ p.1 == queryWordOfFin m j) <;> simp_all
    rw [hf, Option.none_or, Function.update_self]
    simp
  · rw [Function.update_of_ne hji, restrictionOfList_apply]
    cases hf : π.find? (fun p ↦ p.1 == queryWordOfFin m j) with
    | some p => simp
    | none =>
      have hne : (queryWordOfFin m i == queryWordOfFin m j) = false := by
        simp only [beq_eq_false_iff_ne]
        intro heq
        exact hji (queryWordOfFin_injective m heq).symm
      simp [hne]

private lemma any_eq_false_of_restrictionOfList_none {m : ℕ} {π : List (List Bool × Bool)}
    {i : Fin (2 ^ (m + 1) - 1)} (hnone : restrictionOfList m π i = none) :
    (π.any fun entry ↦ entry.1 == queryWordOfFin m i) = false := by
  rw [List.any_eq_false]
  intro entry hentry
  simp only [restrictionOfList_apply] at hnone
  cases hf : π.find? (fun p ↦ p.1 == queryWordOfFin m i) with
  | some p => simp [hf] at hnone
  | none => exact List.find?_eq_none.mp hf entry hentry

private lemma slotTotalIndexWeight_zero_of_maxParallelSlots_zero {C : LayeredOracleCircuit}
    {x : List Bool} (hC : C.WellFormed x.length) (h0 : C.maxParallelSlots = 0)
    (y : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool) (i : Fin (2 ^ (C.queryWidth + 1) - 1)) :
    (C.toParallelQuantumAlg x).slotTotalIndexWeight y i = 0 := by
  rw [ParallelQuantumAlg.slotTotalIndexWeight_eq]
  refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hy : y = oracleFinVec C.queryWidth (oracleOfFinVec C.queryWidth y) :=
    (oracleFinVec_oracleOfFinVec C.queryWidth y).symm
  rw [hy, C.slotRoundIndexWeight_eq_preQueryState hC (oracleOfFinVec C.queryWidth y) x r j i]
  set seg := C.paddedSegments[r.val]'(C.length_paddedSegments.symm ▸ r.isLt)
  have hmem : seg ∈ C.paddedSegments := List.getElem_mem _
  have hslots_nil : seg.2 = [] := by
    rw [C.paddedSegments_eq] at hmem
    split_ifs at hmem with hemp
    · simp only [List.mem_singleton] at hmem
      rw [hmem]
    · have hle := LayeredOracleCircuit.mem_splitRounds_slots_length_le C.layers hmem
      rw [← LayeredOracleCircuit.maxParallelSlots_eq, h0] at hle
      exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  rw [hslots_nil, LayeredOracleCircuit.slotQueryTuple_apply]
  simp

private noncomputable def allowedChoice {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (η : ℝ) (R : Restriction N) : Finset (Option (Fin N)) := by
  classical
  exact Finset.univ.filter fun opt ↦
    match opt with
    | none => ∀ j : Fin N, A.restrictSlotWeight R j ≤ η
    | some i => R i = none ∧ (1 / 2 : ℝ) * η ≤ A.restrictSlotWeight R i

private lemma allowedChoice_nonempty {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) {η : ℝ} (hη : 0 < η) (R : Restriction N) :
    (allowedChoice A η R).Nonempty := by
  classical
  by_cases hreg : ∀ j : Fin N, A.restrictSlotWeight R j ≤ η
  · exact ⟨none, by simp [allowedChoice, hreg]⟩
  · push Not at hreg
    obtain ⟨i, hi⟩ := hreg
    have hRi : R i = none := by
      by_contra hsome
      have hs : (R i).isSome = true := Option.isSome_iff_ne_none.mpr hsome
      have hw0 : A.restrictSlotWeight R i = 0 := by
        rw [ParallelQuantumAlg.restrictSlotWeight_eq, hs]; simp
      linarith
    refine ⟨some i, ?_⟩
    simp only [allowedChoice, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hRi, by linarith⟩

private noncomputable def worstBad {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) {η : ℝ} (hη : 0 < η) : ℕ → Restriction N → ℝ
  | 0, R => by classical exact if ∀ j : Fin N, A.restrictSlotWeight R j ≤ η then 0 else 1
  | k + 1, R =>
    (allowedChoice A η R).sup' (allowedChoice_nonempty A hη R) fun opt ↦
      match opt with
      | none => 0
      | some i =>
        (worstBad A hη k (Function.update R i (some false)) +
          worstBad A hη k (Function.update R i (some true))) / 2

private lemma worstBad_nonneg {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) {η : ℝ} (hη : 0 < η) :
    ∀ k R, 0 ≤ worstBad A hη k R := by
  intro k
  induction k with
  | zero => intro R; simp only [worstBad]; split_ifs <;> norm_num
  | succ k ih =>
    intro R
    simp only [worstBad]
    obtain ⟨opt, hopt⟩ := allowedChoice_nonempty A hη R
    refine le_trans ?_ (Finset.le_sup' (f := fun opt ↦ match opt with
      | none => 0
      | some i => (worstBad A hη k (Function.update R i (some false)) +
          worstBad A hη k (Function.update R i (some true))) / 2) hopt)
    cases opt with
    | none => exact le_rfl
    | some i =>
      have hF := ih (Function.update R i (some false))
      have hT := ih (Function.update R i (some true))
      linarith

/-- **Core accuracy, consistency, and regularity guarantee for `algorithmicRegularityProg`**:
whenever `dec` correctly decides every amplified hash-substituted prefix-interval circuit of
`restrictCircuit C π` (for every valid restriction list `π` of length `≤ regStepBound C invEta conf`
with `w.length ≤ C.queryWidth` and distinct words) at `budget`, running `algorithmicRegularityProg`
against a uniform oracle `y : Fin (2 ^ (C.queryWidth + 1) - 1) → Bool` produces a restriction list
`π` that is consistent with `y`, duplicate-free, of length `≤ regStepBound C invEta conf`, and
makes `(C.toParallelQuantumAlg x).restrictAlg (restrictionOfList C.queryWidth π)` `(1 / invEta)`-
regular, except with joint probability at most `(1 / 2) ^ conf`. -/
theorem algorithmicRegularityProg_correct
    {dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool}
    {C : LayeredOracleCircuit} {x : List Bool} (hC : C.WellFormed x.length)
    {invEta conf budget : ℕ} (hinv : 1 ≤ invEta)
    (hdec_ok : 1 ≤ C.maxParallelSlots →
      ∀ (π : List (List Bool × Bool)),
        π.length ≤ regStepBound C invEta conf →
        (π.map Prod.fst).Nodup →
        (∀ entry ∈ π, entry.1.length ≤ C.queryWidth) →
        let R := restrictCircuit C π
        ∀ (aBits bBits : List Bool) (r : Fin R.effectiveRounds) (j : Fin R.effectiveSlots),
          let P := prefixIntervalCircuit R x r.val j.val aBits bBits
          let invInner := R.effectiveRounds * R.effectiveSlots * max (4 * max invEta 1) 1
          ∀ words : Fin (2 * (P.effectiveRounds * P.effectiveSlots)) →
              BitString (2 * trinomialLimb P.queryWidth),
            let H := substHashCircuit P (trinomialLimb P.queryWidth)
              ((List.ofFn words).map List.ofFn)
            ∀ idx < estGrid (2 * max invInner 1),
              let A := qncAmplify H [] (estAmpCopies (2 * max invInner 1))
                ((idx + 1) * (8 * estGrid (2 * max invInner 1)))
              (2 / 3 ≤ A.acceptProb [] → 2 / 3 ≤ Pr[dec ((A, []), budget)]) ∧
              (A.acceptProb [] ≤ 1 / 3 → Pr[dec ((A, []), budget)] ≤ 1 / 3)) :
    let m := C.queryWidth
    let N := 2 ^ (m + 1) - 1
    let D := regStepBound C invEta conf
    (𝔼 y : Fin N → Bool,
      (((ProbOracleComp.runWith (oracleHandler (oracleOfFinVec m y))
          (algorithmicRegularityProg dec ((C, x), (invEta, conf, budget))) ()).map
          Prod.fst).toOuterMeasure
        {π | ¬ (π.length ≤ D ∧ (π.map Prod.fst).Nodup ∧
                (∀ entry ∈ π, entry.1.length ≤ m ∧ entry.2 = oracleOfFinVec m y entry.1) ∧
                (∀ j : Fin N,
                  (C.toParallelQuantumAlg x).restrictSlotWeight (restrictionOfList m π) j ≤
                    (1 : ℝ) / invEta))}).toReal) ≤
      (1 / 2 : ℝ) ^ conf := by
  intro m N D
  have hinvR : (0 : ℝ) < invEta := by exact_mod_cast (by omega : 0 < invEta)
  by_cases hmax0 : C.maxParallelSlots = 0
  · -- Zero-query circuit: `algorithmicRegularityProg` immediately returns `[]` which is 0-regular.
    have hprog : algorithmicRegularityProg dec ((C, x), (invEta, conf, budget)) = pure [] := by
      unfold algorithmicRegularityProg; simp [hmax0]
    simp_rw [hprog, ProbOracleComp.runWith_pure, PMF.pure_map]
    have hok : ∀ y : Fin N → Bool,
        ([] : List (List Bool × Bool)).length ≤ D ∧
        (([] : List (List Bool × Bool)).map Prod.fst).Nodup ∧
        (∀ entry ∈ ([] : List (List Bool × Bool)),
          entry.1.length ≤ m ∧ entry.2 = oracleOfFinVec m y entry.1) ∧
        (∀ j : Fin N, (C.toParallelQuantumAlg x).restrictSlotWeight
          (restrictionOfList m []) j ≤ (1 : ℝ) / invEta) := fun y ↦ by
      refine ⟨Nat.zero_le _, by simp, by simp, fun j ↦ ?_⟩
      rw [ParallelQuantumAlg.restrictSlotWeight_eq]
      have hnone : (restrictionOfList m [] j).isSome = false := by simp [restrictionOfList_apply]
      rw [hnone]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hzero : ∀ z : Fin N → Bool,
          (C.toParallelQuantumAlg x).slotTotalIndexWeight (restrictInput (restrictionOfList m []) z)
            j = 0 := fun z ↦ slotTotalIndexWeight_zero_of_maxParallelSlots_zero hC hmax0 _ j
      simp_rw [hzero, Finset.expect_const_zero]
      positivity
    have hterm : ∀ y : Fin N → Bool,
        ((PMF.pure ([] : List (List Bool × Bool))).toOuterMeasure
          {π : List (List Bool × Bool) |
            ¬ (π.length ≤ D ∧ (π.map Prod.fst).Nodup ∧
               (∀ entry ∈ π, entry.1.length ≤ m ∧ entry.2 = oracleOfFinVec m y entry.1) ∧
               ∀ j : Fin N, (C.toParallelQuantumAlg x).restrictSlotWeight
                 (restrictionOfList m π) j ≤ (1 : ℝ) / invEta)}).toReal = 0 := fun y ↦ by
      rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (fun h ↦ h (hok y))]
      simp
    simp_rw [hterm, Finset.expect_const_zero]
    positivity
  · -- Nonzero-query circuit (`1 ≤ C.maxParallelSlots`): extremal-selector reduction.
    classical
    have hprog : algorithmicRegularityProg dec ((C, x), (invEta, conf, budget)) =
        Prod.fst <$> OracleComp.iterate D (regStep dec ((C, x), (invEta, conf, budget)))
          ([], false) := by
      unfold algorithmicRegularityProg; simp [hmax0, D]
    let A := C.toParallelQuantumAlg x
    let η : ℝ := (1 : ℝ) / invEta
    have hη_pos : 0 < η := by positivity
    let confStep := regStepConf C invEta conf
    -- Construct the single static deterministic selector `chooseStar` attaining `worstBad`.
    let cardR (R : Restriction N) : ℕ :=
      (Finset.univ.filter fun j : Fin N ↦ (R j).isSome = true).card
    let stepVal (rem : ℕ) (R : Restriction N) (opt : Option (Fin N)) : ℝ :=
      match opt with
      | none => 0
      | some i =>
        (worstBad A hη_pos rem (Function.update R i (some false)) +
          worstBad A hη_pos rem (Function.update R i (some true))) / 2
    let chooseStar (R : Restriction N) : Option (Fin N) :=
      (Finset.exists_max_image (allowedChoice A η R) (stepVal (D - cardR R - 1) R)
        (allowedChoice_nonempty A hη_pos R)).choose
    have hchooseStar_mem : ∀ R : Restriction N, chooseStar R ∈ allowedChoice A η R := fun R ↦
      (Finset.exists_max_image (allowedChoice A η R) (stepVal (D - cardR R - 1) R)
        (allowedChoice_nonempty A hη_pos R)).choose_spec.1
    have hchooseStar_max : ∀ R : Restriction N, ∀ opt ∈ allowedChoice A η R,
        stepVal (D - cardR R - 1) R opt ≤ stepVal (D - cardR R - 1) R (chooseStar R) := fun R ↦
      (Finset.exists_max_image (allowedChoice A η R) (stepVal (D - cardR R - 1) R)
        (allowedChoice_nonempty A hη_pos R)).choose_spec.2
    have hchooseStar_none : ∀ R, chooseStar R = none → ∀ j : Fin N, A.restrictSlotWeight R j ≤ η :=
      fun R h ↦ by
        have hm := hchooseStar_mem R
        simp only [allowedChoice, Finset.mem_filter, Finset.mem_univ, true_and, h] at hm
        exact hm
    have hchooseStar_some : ∀ R i, chooseStar R = some i →
        R i = none ∧ (1 / 2 : ℝ) * η ≤ A.restrictSlotWeight R i := fun R i h ↦ by
      have hm := hchooseStar_mem R
      simp only [allowedChoice, Finset.mem_filter, Finset.mem_univ, true_and, h] at hm
      exact hm
    -- Step A: `worstBad A hη_pos k R` equals the exact failure probability of `slotGreedyLeaf`
    -- whenever `cardR R + k = D`.
    have hworst_eq_greedy : ∀ k (R : Restriction N), cardR R + k = D →
        worstBad A hη_pos k R =
          𝔼 y : Fin N → Bool,
            if ∀ j : Fin N,
                A.restrictSlotWeight (slotGreedyLeaf chooseStar R k (restrictInput R y)) j ≤ η
            then (0 : ℝ) else 1 := by
      intro k
      induction k with
      | zero =>
        intro R _
        simp only [worstBad, slotGreedyLeaf_zero]
        rw [Finset.expect_const (Finset.univ_nonempty (α := Fin N → Bool))]
      | succ k ih =>
        intro R hsum
        have hrem : D - cardR R - 1 = k := by omega
        have hsup_eq : worstBad A hη_pos (k + 1) R = stepVal k R (chooseStar R) := by
          simp only [worstBad]
          apply le_antisymm
          · refine Finset.sup'_le _ _ fun opt hopt ↦ ?_
            have hle := hchooseStar_max R opt hopt
            rwa [hrem] at hle
          · exact Finset.le_sup' (f := stepVal k R) (hchooseStar_mem R)
        rw [hsup_eq]
        cases hch : chooseStar R with
        | none =>
          have hreg := hchooseStar_none R hch
          have hleaf : ∀ y : Fin N → Bool,
              slotGreedyLeaf chooseStar R (k + 1) (restrictInput R y) = R := fun y ↦ by
            rw [slotGreedyLeaf_succ, hch]
          simp_rw [hleaf]
          simp [stepVal, hreg]
        | some i =>
          have hi_none : R i = none := (hchooseStar_some R i hch).1
          have hcard_upd : ∀ b : Bool, cardR (Function.update R i (some b)) = cardR R + 1 :=
            fun b ↦ by
              dsimp only [cardR]
              have hne : i ∉ Finset.univ.filter (fun j : Fin N ↦ (R j).isSome = true) := by
                simp [hi_none]
              have heq : Finset.univ.filter
                    (fun j : Fin N ↦ (Function.update R i (some b) j).isSome = true) =
                  insert i (Finset.univ.filter fun j : Fin N ↦ (R j).isSome = true) := by
                ext j
                by_cases hj : j = i
                · subst hj; simp
                · simp [hj]
              rw [heq, Finset.card_insert_of_notMem hne]
          have hihF := ih (Function.update R i (some false)) (by rw [hcard_upd false]; omega)
          have hihT := ih (Function.update R i (some true)) (by rw [hcard_upd true]; omega)
          dsimp only [stepVal]
          rw [hihF, hihT]
          -- Split `𝔼 y` on the RHS over `y i ∈ {false, true}` via `sum_restrictInput_split_ennreal`
          let ind (z : Fin N → Bool) : ℝ :=
            if ∀ j : Fin N, A.restrictSlotWeight (slotGreedyLeaf chooseStar R (k + 1) z) j ≤ η
            then 0 else 1
          have hind_nn : ∀ z, 0 ≤ ind z := fun z ↦ by dsimp only [ind]; split_ifs <;> norm_num
          have hstep_b : ∀ b : Bool, ∀ y : Fin N → Bool,
              ind (restrictInput (Function.update R i (some b)) y) =
                if ∀ j : Fin N, A.restrictSlotWeight
                    (slotGreedyLeaf chooseStar (Function.update R i (some b)) k
                      (restrictInput (Function.update R i (some b)) y)) j ≤ η
                then 0 else 1 := fun b y ↦ by
            dsimp only [ind]
            rw [slotGreedyLeaf_succ, hch]
            dsimp only
            have hb_eq : restrictInput (Function.update R i (some b)) y i = b :=
              restrictInput_eq_of_some (b := b) (by simp)
            simp_rw [hb_eq]
          have henn := sum_restrictInput_split_ennreal R hi_none (fun z ↦ ENNReal.ofReal (ind z))
          have hreal := congrArg ENNReal.toReal henn
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_add
              (ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top)
              (ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top)] at hreal
          simp_rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top),
            ENNReal.toReal_ofReal (hind_nn _)] at hreal
          simp_rw [hstep_b] at hreal
          rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
            Finset.expect_eq_sum_div_card, Finset.card_univ]
          have hcard_pos : (0 : ℝ) < (Fintype.card (Fin N → Bool) : ℝ) :=
            Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ ↦ false⟩)
          have hreal' : 2 * ∑ y : Fin N → Bool, ind (restrictInput R y) =
              (∑ y : Fin N → Bool, if ∀ j, A.restrictSlotWeight
                  (slotGreedyLeaf chooseStar (Function.update R i (some false)) k
                    (restrictInput (Function.update R i (some false)) y)) j ≤ η then 0 else 1) +
              (∑ y : Fin N → Bool, if ∀ j, A.restrictSlotWeight
                  (slotGreedyLeaf chooseStar (Function.update R i (some true)) k
                    (restrictInput (Function.update R i (some true)) y)) j ≤ η then 0 else 1) :=
            hreal
          field_simp [hcard_pos.ne']
          linarith
    -- Step B: `worstBad A hη_pos D (fun _ ↦ none) ≤ (1 / 2) ^ (conf + 1)`.
    have hworst_le : worstBad A hη_pos D (fun _ ↦ none) ≤ (1 / 2 : ℝ) ^ (conf + 1) := by
      have hcard0 : cardR (fun _ : Fin N ↦ none) = 0 := by simp [cardR]
      rw [hworst_eq_greedy D (fun _ ↦ none) (by omega)]
      have hR_pos : 1 ≤ C.effectiveRounds := by rw [C.effectiveRounds_eq]; omega
      have hT_pos : 1 ≤ C.effectiveSlots := by rw [C.effectiveSlots_eq]; omega
      let δ : ℝ := Real.exp (-((conf : ℝ) + 3))
      have hδ_pos : 0 < δ := Real.exp_pos _
      have hrob := A.robust_slot_regularity_lemma hR_pos hT_pos hη_pos hδ_pos (c := 1 / 2)
        (by norm_num) chooseStar hchooseStar_none hchooseStar_some
      have hD_eq : Nat.ceil (8 * ((C.effectiveRounds : ℝ) * (C.effectiveSlots : ℝ)) ^ 2 *
            max 1 (Real.log (1 / δ)) / ((1 / 2 : ℝ) * η) ^ 2) +
          Nat.ceil (2 * ((C.effectiveRounds : ℝ) * (C.effectiveSlots : ℝ)) /
            ((1 / 2 : ℝ) * η)) + 1 = D := by
        have hlog : Real.log (1 / δ) = (conf : ℝ) + 3 := by
          dsimp only [δ]; rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
        have hmax : max (1 : ℝ) (Real.log (1 / δ)) = (conf : ℝ) + 3 := by
          rw [hlog, max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) conf])]
        have hterm1 : 8 * ((C.effectiveRounds : ℝ) * (C.effectiveSlots : ℝ)) ^ 2 *
            max 1 (Real.log (1 / δ)) / ((1 / 2 : ℝ) * η) ^ 2 =
            ((32 * (C.effectiveRounds * C.effectiveSlots) ^ 2 * (conf + 3) * invEta ^ 2 : ℕ) :
              ℝ) := by
          rw [hmax]; dsimp only [η]; push_cast; field_simp [hinvR.ne']; ring
        have hterm2 : 2 * ((C.effectiveRounds : ℝ) * (C.effectiveSlots : ℝ)) / ((1 / 2 : ℝ) * η) =
            ((4 * (C.effectiveRounds * C.effectiveSlots) * invEta : ℕ) : ℝ) := by
          dsimp only [η]; push_cast; field_simp [hinvR.ne']; ring
        rw [hterm1, hterm2, Nat.ceil_natCast, Nat.ceil_natCast]
        dsimp only [D, regStepBound]; rw [max_eq_left hinv]
      dsimp only at hrob
      rw [hD_eq] at hrob
      have hδ_le : δ ≤ (1 / 2 : ℝ) ^ (conf + 1) := by
        have he1 : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
          linarith [Real.add_one_le_exp (1 : ℝ)]
        have hrew : -((conf : ℝ) + 3) = ((conf + 3 : ℕ) : ℝ) * (-1) := by push_cast; ring
        dsimp only [δ]
        rw [hrew, Real.exp_nat_mul]
        calc (Real.exp (-1)) ^ (conf + 3)
            ≤ (1 / 2 : ℝ) ^ (conf + 3) := pow_le_pow_left₀ (Real.exp_pos _).le he1 _
          _ ≤ (1 / 2 : ℝ) ^ (conf + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      -- Match `𝔼 y, if Regular then 0 else 1` with `unifProbPred (¬ Regular)`.
      have hmatch : (𝔼 y : Fin N → Bool,
            if ∀ j : Fin N,
                A.restrictSlotWeight (slotGreedyLeaf chooseStar (fun _ ↦ none) D
                  (restrictInput (fun _ ↦ none) y)) j ≤ η
            then (0 : ℝ) else 1) =
          unifProbPred (fun y : Fin N → Bool ↦
            ¬ ∀ j : Fin N, A.restrictSlotWeight (slotGreedyLeaf chooseStar (fun _ ↦ none) D y) j ≤
              η) := by
        have hri : ∀ y : Fin N → Bool, restrictInput (fun _ : Fin N ↦ none) y = y := fun y ↦ by
          funext i; exact restrictInput_eq_of_none rfl
        rw [Finset.expect_congr rfl fun y _ ↦ by rw [hri y]]
        rw [unifProbPred_eq_expect]
        refine Finset.expect_congr rfl fun y _ ↦ ?_
        by_cases h : ∀ j : Fin N,
            A.restrictSlotWeight (slotGreedyLeaf chooseStar (fun _ ↦ none) D y) j ≤ η <;> simp [h]
      rw [hmatch]
      exact hrob.trans hδ_le
    -- Step C: Induct on remaining iterations `k` to bound the randomized oracle failure probability
    -- by `worstBad A hη_pos k (restrictionOfList m π) + k * (1 / 2) ^ confStep`.
    let stepP := regStep dec ((C, x), (invEta, conf, budget))
    let GoodOut (y : Fin N → Bool) (st : RegState) : Prop :=
      st.1.length ≤ D ∧ (st.1.map Prod.fst).Nodup ∧
      (∀ entry ∈ st.1, entry.1.length ≤ m ∧ entry.2 = oracleOfFinVec m y entry.1) ∧
      ∀ j : Fin N, A.restrictSlotWeight (restrictionOfList m st.1) j ≤ η
    let BadSum (k : ℕ) (π : List (List Bool × Bool)) : ℝ≥0∞ :=
      ∑ y : Fin N → Bool,
        ((ProbOracleComp.runWith (oracleHandler (oracleOfFinVec m (restrictInput
            (restrictionOfList m π) y)))
          (OracleComp.iterate k stepP (π, false)) ()).map Prod.fst).toOuterMeasure
          {st | ¬ GoodOut (restrictInput (restrictionOfList m π) y) st}
    let cardBool : ℝ≥0∞ := (Fintype.card (Fin N → Bool) : ℝ≥0∞)
    have hcardBool_eq : cardBool = ENNReal.ofReal (Fintype.card (Fin N → Bool) : ℝ) := by
      simp [cardBool]
    have hBad_ind : ∀ k (π : List (List Bool × Bool)),
        π.length + k ≤ D →
        (π.map Prod.fst).Nodup →
        (∀ entry ∈ π, entry.1.length ≤ m) →
        BadSum k π ≤
          ENNReal.ofReal (worstBad A hη_pos k (restrictionOfList m π) +
              (k : ℝ) * (1 / 2 : ℝ) ^ confStep) * cardBool := by
      intro k
      induction k with
      | zero =>
        intro π hlen hnd heach
        dsimp only [BadSum]
        simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, PMF.pure_map,
          Nat.cast_zero, zero_mul, add_zero]
        have hcons : ∀ (y : Fin N → Bool) (entry : List Bool × Bool), entry ∈ π →
            entry.2 = oracleOfFinVec m (restrictInput (restrictionOfList m π) y) entry.1 := by
          intro y entry hentry
          have hwl : entry.1.length ≤ m := heach entry hentry
          have hpos := encodeQueryNat_pos entry.1
          have hlt := encodeQueryNat_lt_of_length_le hwl
          set i : Fin N := ⟨encodeQueryNat entry.1 - 1, by omega⟩
          have hqi : queryWordOfFin m i = entry.1 := by
            have hd := decodeQueryNat_succ_eq_some m i
            have heq : i.val + 1 = encodeQueryNat entry.1 := by dsimp only [i]; omega
            rw [heq, decodeQueryNat_encodeQueryNat] at hd
            exact (Option.some.inj hd).symm
          have hfind : π.find? (fun p ↦ p.1 == queryWordOfFin m i) = some entry := by
            rw [hqi]
            cases hf : π.find? (fun p ↦ p.1 == entry.1) with
            | none =>
              exfalso; exact List.find?_eq_none.mp hf entry hentry (by simp)
            | some q =>
              have hq_mem := List.mem_of_find?_eq_some hf
              have hq_eq : q.1 = entry.1 := by simpa using List.find?_some hf
              obtain ⟨idx₁, hi₁, rfl⟩ := List.getElem_of_mem hq_mem
              obtain ⟨idx₂, hi₂, rfl⟩ := List.getElem_of_mem hentry
              have hm_eq : (π.map Prod.fst)[idx₁]'(by simpa using hi₁) =
                  (π.map Prod.fst)[idx₂]'(by simpa using hi₂) := by simp [hq_eq]
              have hij := (List.Nodup.getElem_inj_iff hnd).mp hm_eq
              subst hij; rfl
          have hri : restrictionOfList m π i = some entry.2 := by
            simp [restrictionOfList_apply, hfind]
          have ho := congrFun (oracleFinVec_oracleOfFinVec m
            (restrictInput (restrictionOfList m π) y)) i
          rw [oracleFinVec_apply, hqi, restrictInput_eq_of_some hri] at ho
          exact ho.symm
        by_cases hreg : ∀ j : Fin N, A.restrictSlotWeight (restrictionOfList m π) j ≤ η
        · have hterm : ∀ y : Fin N → Bool,
              (PMF.pure (π, false)).toOuterMeasure
                {st : RegState | ¬ GoodOut (restrictInput (restrictionOfList m π) y) st} = 0 :=
            fun y ↦ by
              rw [PMF.toOuterMeasure_pure_apply, ite_eq_right]
              intro hnot
              exact hnot ⟨by omega, hnd, fun e he ↦ ⟨heach e he, hcons y e he⟩, hreg⟩
          simp_rw [hterm, Finset.sum_const_zero]
          exact bot_le
        · have hwb : worstBad A hη_pos 0 (restrictionOfList m π) = 1 := by
            simp only [worstBad]; exact ite_eq_right hreg
          rw [hwb, ENNReal.ofReal_one, one_mul]
          calc ∑ y : Fin N → Bool,
                  (PMF.pure (π, false)).toOuterMeasure
                    {st : RegState | ¬ GoodOut (restrictInput (restrictionOfList m π) y) st}
              ≤ ∑ _y : Fin N → Bool, (1 : ℝ≥0∞) :=
                Finset.sum_le_sum fun _ _ ↦ Cslib.Probability.PMF.toOuterMeasure_le_one _ _
            _ = cardBool := by simp [cardBool]
      | succ k ih =>
        intro π hlen hnd heach
        set R := restrictionOfList m π
        let hhProg : ProbComp (Option (List Bool)) :=
          heavyHitterProg dec ((restrictCircuit C π, x), (invEta, confStep, budget))
        -- For each fixed `y`, unroll the first iteration of `OracleComp.iterate (k + 1)`.
        let afterHH (y : Fin N → Bool) (optW : Option (List Bool)) : PMF RegState :=
          (ProbOracleComp.runWith (oracleHandler (oracleOfFinVec m (restrictInput R y)))
            ((if optW.isSome then
                let w := optW.getD []
                if π.any (fun entry ↦ entry.1 == w) then pure (π, true)
                else do
                  let ans ← List.take 1 <$>
                    ProbOracleComp.query (spec := fun _ : Unit × List Bool ↦ List Bool) ((), w)
                  pure (π ++ [(w, ans.headD false)], false)
              else pure (π, true)) >>= OracleComp.iterate k stepP) ()).map Prod.fst
        have hunroll : ∀ y : Fin N → Bool,
            (ProbOracleComp.runWith (oracleHandler (oracleOfFinVec m (restrictInput R y)))
              (OracleComp.iterate (k + 1) stepP (π, false)) ()).map Prod.fst =
            (ProbComp.eval hhProg).bind (afterHH y) := fun y ↦ by
          rw [OracleComp.iterate_succ_bind]
          dsimp only [stepP, regStep]
          simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]
          rw [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
        have hBad_eq : BadSum (k + 1) π =
            ∑' optW : Option (List Bool), ProbComp.eval hhProg optW *
              ∑ y : Fin N → Bool, (afterHH y optW).toOuterMeasure
                {st | ¬ GoodOut (restrictInput R y) st} := by
          dsimp only [BadSum]
          have hsum_rw : (∑ y : Fin N → Bool,
              ((ProbOracleComp.runWith (oracleHandler (oracleOfFinVec m (restrictInput
                  (restrictionOfList m π) y)))
                (OracleComp.iterate (k + 1) stepP (π, false)) ()).map Prod.fst).toOuterMeasure
                {st | ¬ GoodOut (restrictInput (restrictionOfList m π) y) st}) =
              ∑ y : Fin N → Bool, ∑' optW : Option (List Bool), ProbComp.eval hhProg optW *
                (afterHH y optW).toOuterMeasure {st | ¬ GoodOut (restrictInput R y) st} :=
            Finset.sum_congr rfl fun y _ ↦ by
              change ((ProbOracleComp.runWith (oracleHandler (oracleOfFinVec m (restrictInput R y)))
                (OracleComp.iterate (k + 1) stepP (π, false)) ()).map Prod.fst).toOuterMeasure
                {st | ¬ GoodOut (restrictInput R y) st} = _
              rw [hunroll y, PMF.toOuterMeasure_bind_apply]
          rw [hsum_rw, ennreal_sum_tsum]
          refine tsum_congr fun optW ↦ ?_
          rw [Finset.mul_sum]
        rw [hBad_eq]
        -- Partition `optW` into `GoodHH optW` vs `¬ GoodHH optW`.
        let GoodHH (optW : Option (List Bool)) : Prop :=
          (∀ w, optW = some w → ∃ i : Fin N,
            w = queryWordOfFin m i ∧ (1 : ℝ) / (2 * (invEta : ℝ)) < A.restrictSlotWeight R i) ∧
          (optW = none → ∀ i : Fin N, A.restrictSlotWeight R i < η)
        -- Good branch bound: for every `optW` with `GoodHH optW`, bound the inner `y`-sum by
        -- `ENNReal.ofReal (worstBad A hη_pos (k + 1) R + k * (1/2)^confStep) * cardBool`.
        have hgood_inner : ∀ optW, GoodHH optW →
            (∑ y : Fin N → Bool, (afterHH y optW).toOuterMeasure
              {st | ¬ GoodOut (restrictInput R y) st}) ≤
            ENNReal.ofReal (worstBad A hη_pos (k + 1) R + (k : ℝ) * (1 / 2 : ℝ) ^ confStep) *
              cardBool := by
          intro optW ⟨hsome_hh, hnone_hh⟩
          cases optW with
          | none =>
            have hreg : ∀ j : Fin N, A.restrictSlotWeight R j ≤ η := fun j ↦ (hnone_hh rfl j).le
            have hstay : ∀ y : Fin N → Bool, afterHH y none = PMF.pure (π, true) := fun y ↦ by
              dsimp only [afterHH]
              simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, pure_bind]
              have hfix : OracleComp.iterate k stepP (π, true) = pure (π, true) :=
                OracleComp.iterate_eq_pure k stepP (π, true) (by unfold stepP regStep; simp)
              rw [hfix, ProbOracleComp.runWith_pure, PMF.pure_map]
            have hzero : ∀ y : Fin N → Bool, (afterHH y none).toOuterMeasure
                {st | ¬ GoodOut (restrictInput R y) st} = 0 := fun y ↦ by
              rw [hstay y, PMF.toOuterMeasure_pure_apply, ite_eq_right]
              simp only [Set.mem_ofPred_eq, not_not, GoodOut]
              refine ⟨by omega, hnd, fun entry hentry ↦ ⟨heach entry hentry, ?_⟩, hreg⟩
              have hwl := heach entry hentry
              have hpos := encodeQueryNat_pos entry.1
              have hlt := encodeQueryNat_lt_of_length_le hwl
              set i : Fin N := ⟨encodeQueryNat entry.1 - 1, by omega⟩
              have hqi : queryWordOfFin m i = entry.1 := by
                have hd := decodeQueryNat_succ_eq_some m i
                have heq : i.val + 1 = encodeQueryNat entry.1 := by dsimp only [i]; omega
                rw [heq, decodeQueryNat_encodeQueryNat] at hd
                exact (Option.some.inj hd).symm
              have hfind : π.find? (fun p ↦ p.1 == queryWordOfFin m i) = some entry := by
                rw [hqi]
                cases hf : π.find? (fun p ↦ p.1 == entry.1) with
                | none => exfalso; exact List.find?_eq_none.mp hf entry hentry (by simp)
                | some q =>
                  have hq_mem := List.mem_of_find?_eq_some hf
                  have hq_eq : q.1 = entry.1 := by simpa using List.find?_some hf
                  obtain ⟨idx₁, hi₁, rfl⟩ := List.getElem_of_mem hq_mem
                  obtain ⟨idx₂, hi₂, rfl⟩ := List.getElem_of_mem hentry
                  have hm_eq : (π.map Prod.fst)[idx₁]'(by simpa using hi₁) =
                      (π.map Prod.fst)[idx₂]'(by simpa using hi₂) := by simp [hq_eq]
                  have hij := (List.Nodup.getElem_inj_iff hnd).mp hm_eq
                  subst hij; rfl
              have hri : R i = some entry.2 := by simp [R, restrictionOfList_apply, hfind]
              have ho := congrFun (oracleFinVec_oracleOfFinVec m (restrictInput R y)) i
              rw [oracleFinVec_apply, hqi, restrictInput_eq_of_some hri] at ho
              exact ho.symm
            simp_rw [hzero, Finset.sum_const_zero]
            exact bot_le
          | some w =>
            obtain ⟨i, rfl, hwt_gt⟩ := hsome_hh w rfl
            have hi_none : R i = none := by
              by_contra hne
              have hs : (R i).isSome = true := Option.isSome_iff_ne_none.mpr hne
              have hw0 : A.restrictSlotWeight R i = 0 := by
                rw [ParallelQuantumAlg.restrictSlotWeight_eq, hs]; simp
              linarith [show (0 : ℝ) < 1 / (2 * (invEta : ℝ)) by positivity]
            have hnot_dup : (π.any fun entry ↦ entry.1 == queryWordOfFin m i) = false :=
              any_eq_false_of_restrictionOfList_none hi_none
            have hi_allow : some i ∈ allowedChoice A η R := by
              have hhalf : (1 / 2 : ℝ) * η = 1 / (2 * (invEta : ℝ)) := by dsimp only [η]; ring
              simp only [allowedChoice, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hi_none, by linarith⟩
            have hafter_eq : ∀ y : Fin N → Bool,
                afterHH y (some (queryWordOfFin m i)) =
                  (ProbOracleComp.runWith (oracleHandler (oracleOfFinVec m (restrictInput R y)))
                    (OracleComp.iterate k stepP
                      (π ++ [(queryWordOfFin m i, (restrictInput R y) i)], false)) ()).map
                    Prod.fst := fun y ↦ by
              dsimp only [afterHH]
              simp only [Option.isSome_some, ↓reduceIte, Option.getD_some, hnot_dup,
                Bool.false_eq_true, bind_assoc]
              rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
                ProbOracleComp.runWith_query, oracleHandler_apply]
              simp only [PMF.pure_map, PMF.pure_bind, Prod.map_apply, id_eq]
              have ho := congrFun (oracleFinVec_oracleOfFinVec m (restrictInput R y)) i
              rw [oracleFinVec_apply] at ho
              rw [ho]
              simp only [List.take_succ_cons, List.take_zero, List.headD_cons, pure_bind]
            -- Split `∑ y` using `sum_restrictInput_split_ennreal`.
            let f_z (z : Fin N → Bool) : ℝ≥0∞ :=
              ((ProbOracleComp.runWith (oracleHandler (oracleOfFinVec m z))
                (OracleComp.iterate k stepP (π ++ [(queryWordOfFin m i, z i)], false)) ()).map
                Prod.fst).toOuterMeasure {st | ¬ GoodOut z st}
            have hsum_eq : (∑ y : Fin N → Bool,
                (afterHH y (some (queryWordOfFin m i))).toOuterMeasure
                  {st | ¬ GoodOut (restrictInput R y) st}) =
                ∑ y : Fin N → Bool, f_z (restrictInput R y) := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [hafter_eq y]
            have hsplit := sum_restrictInput_split_ennreal R hi_none f_z
            have hbranch_eq : ∀ b : Bool,
                (∑ y : Fin N → Bool, f_z (restrictInput (Function.update R i (some b)) y)) =
                  BadSum k (π ++ [(queryWordOfFin m i, b)]) := fun b ↦ by
              dsimp only [BadSum, f_z]
              have hupd : restrictionOfList m (π ++ [(queryWordOfFin m i, b)]) =
                  Function.update R i (some b) := restrictionOfList_append_new hi_none b
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [hupd, restrictInput_eq_of_some (b := b) (by simp)]
            have hnd_new : ∀ b : Bool, ((π ++ [(queryWordOfFin m i, b)]).map Prod.fst).Nodup :=
              fun b ↦ by
                rw [List.map_append, List.map_singleton, List.nodup_append]
                refine ⟨hnd, List.nodup_singleton _, fun a ha x hx ↦ ?_⟩
                simp only [List.mem_singleton] at hx; subst hx
                intro heq; subst heq
                obtain ⟨e, he, heq'⟩ := List.mem_map.mp ha
                have := List.any_eq_false.mp hnot_dup e he
                simp [heq'] at this
            have heach_new : ∀ b : Bool, ∀ e ∈ π ++ [(queryWordOfFin m i, b)], e.1.length ≤ m :=
              fun b e he ↦ by
                simp only [List.mem_append, List.mem_singleton] at he
                rcases he with h1 | rfl
                · exact heach e h1
                · exact length_queryWordOfFin_le m i
            have hihF := ih (π ++ [(queryWordOfFin m i, false)]) (by simp; omega)
              (hnd_new false) (heach_new false)
            have hihT := ih (π ++ [(queryWordOfFin m i, true)]) (by simp; omega)
              (hnd_new true) (heach_new true)
            rw [restrictionOfList_append_new hi_none false] at hihF
            rw [restrictionOfList_append_new hi_none true] at hihT
            have hsup_ge : (worstBad A hη_pos k (Function.update R i (some false)) +
                  worstBad A hη_pos k (Function.update R i (some true))) / 2 ≤
                  worstBad A hη_pos (k + 1) R := by
              simp only [worstBad]
              exact Finset.le_sup' (f := fun opt ↦ match opt with
                | none => 0
                | some i => (worstBad A hη_pos k (Function.update R i (some false)) +
                    worstBad A hη_pos k (Function.update R i (some true))) / 2) hi_allow
            have h2mul : (2 : ℝ≥0∞) * ∑ y : Fin N → Bool, f_z (restrictInput R y) ≤
                (2 : ℝ≥0∞) * (ENNReal.ofReal
                  (worstBad A hη_pos (k + 1) R + (k : ℝ) * (1 / 2 : ℝ) ^ confStep) * cardBool) := by
              rw [hsplit, hbranch_eq false, hbranch_eq true]
              have hnnF := worstBad_nonneg A hη_pos k (Function.update R i (some false))
              have hnnT := worstBad_nonneg A hη_pos k (Function.update R i (some true))
              have hnnk : 0 ≤ (k : ℝ) * (1 / 2 : ℝ) ^ confStep := by positivity
              calc BadSum k (π ++ [(queryWordOfFin m i, false)]) +
                      BadSum k (π ++ [(queryWordOfFin m i, true)])
                  ≤ ENNReal.ofReal (worstBad A hη_pos k (Function.update R i (some false)) +
                        (k : ℝ) * (1 / 2 : ℝ) ^ confStep) * cardBool +
                      ENNReal.ofReal (worstBad A hη_pos k (Function.update R i (some true)) +
                        (k : ℝ) * (1 / 2 : ℝ) ^ confStep) * cardBool := add_le_add hihF hihT
                _ = ENNReal.ofReal ((worstBad A hη_pos k (Function.update R i (some false)) +
                        worstBad A hη_pos k (Function.update R i (some true))) +
                        2 * ((k : ℝ) * (1 / 2 : ℝ) ^ confStep)) * cardBool := by
                    rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by linarith)]
                    congr 2; ring
                _ ≤ ENNReal.ofReal (2 * (worstBad A hη_pos (k + 1) R +
                        (k : ℝ) * (1 / 2 : ℝ) ^ confStep)) * cardBool := by
                    gcongr; linarith
                _ = (2 : ℝ≥0∞) * (ENNReal.ofReal (worstBad A hη_pos (k + 1) R +
                        (k : ℝ) * (1 / 2 : ℝ) ^ confStep) * cardBool) := by
                    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_assoc]
            rw [hsum_eq]
            exact (ENNReal.mul_le_mul_iff_right (by norm_num) ENNReal.ofNat_ne_top).mp h2mul
        -- Bad branch bound: `ProbComp.eval hhProg` fails `GoodHH` with probability
        -- `≤ (1 / 2) ^ confStep`.
        have hhh_bad : (ProbComp.eval hhProg).toOuterMeasure {optW | ¬ GoodHH optW} ≤
            ENNReal.ofReal ((1 / 2 : ℝ) ^ confStep) := by
          rw [ENNReal.le_ofReal_iff_toReal_le (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (by positivity)]
          have hR_wf : (restrictCircuit C π).WellFormed x.length := wellFormed_restrictCircuit hC π
          have hhh := heavyHitterProg_correct hR_wf hinv (conf := confStep) (budget := budget)
            (hdec_ok (Nat.pos_of_ne_zero hmax0) π (by omega) hnd heach)
          refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun optW hbad ↦ ?_).trans hhh
          simp only [Set.mem_ofPred_eq, GoodHH] at hbad ⊢
          intro hgood_R
          apply hbad
          have hmR : (restrictCircuit C π).queryWidth = m := queryWidth_restrictCircuit C π
          have hq_cast : ∀ (iR : Fin (2 ^ ((restrictCircuit C π).queryWidth + 1) - 1)),
              queryWordOfFin (restrictCircuit C π).queryWidth iR =
                queryWordOfFin m (Fin.cast (by rw [hmR]) iR) := fun iR ↦ by
            have hgen : ∀ m' (hm' : m' = m) (j : Fin (2 ^ (m' + 1) - 1)),
                queryWordOfFin m' j = queryWordOfFin m (Fin.cast (by rw [hm']) j) := by
              intro m' hm' j; subst hm'; rfl
            exact hgen _ hmR iR
          have hwt_eq : ∀ (i : Fin N),
              (𝔼 y : Fin (2 ^ ((restrictCircuit C π).queryWidth + 1) - 1) → Bool,
                ((restrictCircuit C π).toParallelQuantumAlg x).slotTotalIndexWeight y
                  (Fin.cast (by rw [hmR]) i)) = A.restrictSlotWeight R i := fun i ↦
            expect_slotTotalIndexWeight_restrictCircuit hC hnd i
          constructor
          · intro w hw
            obtain ⟨iR, hw_eq, hgt⟩ := hgood_R.1 w hw
            set i : Fin N := Fin.cast (by rw [hmR]) iR
            refine ⟨i, hw_eq.trans (hq_cast iR), ?_⟩
            have hcast_back : Fin.cast (by rw [hmR]) i = iR := by ext; rfl
            rw [← hwt_eq i, hcast_back]; exact hgt
          · intro hnone i
            have := hgood_R.2 hnone (Fin.cast (by rw [hmR]) i)
            rwa [hwt_eq i] at this
        -- Split the `tsum` over `GoodHH` vs `¬ GoodHH`.
        have hterm_le : ∀ optW : Option (List Bool),
            ProbComp.eval hhProg optW *
              (∑ y : Fin N → Bool, (afterHH y optW).toOuterMeasure
                {st | ¬ GoodOut (restrictInput R y) st}) ≤
            ProbComp.eval hhProg optW *
              (ENNReal.ofReal (worstBad A hη_pos (k + 1) R + (k : ℝ) * (1 / 2 : ℝ) ^ confStep) *
                cardBool) +
            Set.indicator {o | ¬ GoodHH o} (ProbComp.eval hhProg) optW * cardBool := by
          intro optW
          by_cases hg : GoodHH optW
          · rw [Set.indicator_of_notMem (by simp [hg]), zero_mul, add_zero]
            exact mul_le_mul_right (hgood_inner optW hg) _
          · rw [Set.indicator_of_mem hg]
            have hsum_le_card : (∑ y : Fin N → Bool, (afterHH y optW).toOuterMeasure
                {st | ¬ GoodOut (restrictInput R y) st}) ≤ cardBool :=
              calc (∑ y : Fin N → Bool, (afterHH y optW).toOuterMeasure
                      {st | ¬ GoodOut (restrictInput R y) st})
                  ≤ ∑ _y : Fin N → Bool, (1 : ℝ≥0∞) := Finset.sum_le_sum fun y _ ↦
                      Cslib.Probability.PMF.toOuterMeasure_le_one _ _
                _ = cardBool := by simp [cardBool]
            exact (mul_le_mul_right hsum_le_card _).trans le_add_self
        calc (∑' optW, ProbComp.eval hhProg optW *
                ∑ y : Fin N → Bool, (afterHH y optW).toOuterMeasure
                  {st | ¬ GoodOut (restrictInput R y) st})
            ≤ ∑' optW, (ProbComp.eval hhProg optW *
                (ENNReal.ofReal (worstBad A hη_pos (k + 1) R + (k : ℝ) * (1 / 2 : ℝ) ^ confStep) *
                  cardBool) +
                Set.indicator {o | ¬ GoodHH o} (ProbComp.eval hhProg) optW * cardBool) :=
              tsum_le_tsum hterm_le
          _ = (∑' optW, ProbComp.eval hhProg optW) *
                (ENNReal.ofReal (worstBad A hη_pos (k + 1) R + (k : ℝ) * (1 / 2 : ℝ) ^ confStep) *
                  cardBool) +
                (ProbComp.eval hhProg).toOuterMeasure {o | ¬ GoodHH o} * cardBool := by
              rw [tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right,
                PMF.toOuterMeasure_apply]
          _ = ENNReal.ofReal (worstBad A hη_pos (k + 1) R + (k : ℝ) * (1 / 2 : ℝ) ^ confStep) *
                cardBool +
                (ProbComp.eval hhProg).toOuterMeasure {o | ¬ GoodHH o} * cardBool := by
              rw [(ProbComp.eval hhProg).tsum_coe, one_mul]
          _ ≤ ENNReal.ofReal (worstBad A hη_pos (k + 1) R + (k : ℝ) * (1 / 2 : ℝ) ^ confStep) *
                cardBool +
                ENNReal.ofReal ((1 / 2 : ℝ) ^ confStep) * cardBool := by
              gcongr
          _ = ENNReal.ofReal (worstBad A hη_pos (k + 1) R +
                ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ confStep) * cardBool := by
              have hnnW := worstBad_nonneg A hη_pos (k + 1) R
              have hnnk : 0 ≤ (k : ℝ) * (1 / 2 : ℝ) ^ confStep := by positivity
              rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by positivity)]
              congr 2; push_cast; ring
    -- Instantiate `hBad_ind` at `k = D`, `π = []`, divide by `cardBool`, and finish.
    have hD_ind := hBad_ind D [] (by simp) (by simp) (by simp)
    have hri0 : ∀ y : Fin N → Bool, restrictInput (restrictionOfList m []) y = y := fun y ↦ by
      funext i; exact restrictInput_eq_of_none (by simp [restrictionOfList_apply])
    have hR0 : restrictionOfList m [] = (fun _ : Fin N ↦ none) := by
      funext i; simp [restrictionOfList_apply]
    rw [hR0] at hD_ind
    have hmap_fst : ∀ y : Fin N → Bool,
        (((ProbOracleComp.runWith (oracleHandler (oracleOfFinVec m y))
          (algorithmicRegularityProg dec ((C, x), (invEta, conf, budget))) ()).map
          Prod.fst).toOuterMeasure
          {π | ¬ (π.length ≤ D ∧ (π.map Prod.fst).Nodup ∧
                  (∀ entry ∈ π, entry.1.length ≤ m ∧ entry.2 = oracleOfFinVec m y entry.1) ∧
                  ∀ j : Fin N, A.restrictSlotWeight (restrictionOfList m π) j ≤ η)}) =
        ((ProbOracleComp.runWith (oracleHandler (oracleOfFinVec m (restrictInput
            (restrictionOfList m []) y)))
          (OracleComp.iterate D stepP ([], false)) ()).map Prod.fst).toOuterMeasure
          {st | ¬ GoodOut (restrictInput (restrictionOfList m []) y) st} := fun y ↦ by
      rw [hprog, hri0 y, ProbOracleComp.runWith_map, PMF.map_comp]
      have hfn : ((Prod.fst : List (List Bool × Bool) × Unit → List (List Bool × Bool)) ∘
          Prod.map (Prod.fst : RegState → List (List Bool × Bool)) (id : Unit → Unit)) =
          (Prod.fst : RegState → List (List Bool × Bool)) ∘
            (Prod.fst : RegState × Unit → RegState) :=
        rfl
      rw [hfn, ← PMF.map_comp, PMF.toOuterMeasure_map_apply]
      rfl
    have hsum_real : (∑ y : Fin N → Bool,
        (((ProbOracleComp.runWith (oracleHandler (oracleOfFinVec m y))
          (algorithmicRegularityProg dec ((C, x), (invEta, conf, budget))) ()).map
          Prod.fst).toOuterMeasure
          {π | ¬ (π.length ≤ D ∧ (π.map Prod.fst).Nodup ∧
                  (∀ entry ∈ π, entry.1.length ≤ m ∧ entry.2 = oracleOfFinVec m y entry.1) ∧
                  ∀ j : Fin N, A.restrictSlotWeight (restrictionOfList m π) j ≤ η)}).toReal) ≤
        (worstBad A hη_pos D (fun _ ↦ none) + (D : ℝ) * (1 / 2 : ℝ) ^ confStep) *
          (Fintype.card (Fin N → Bool) : ℝ) := by
      have hne_top : ∀ y : Fin N → Bool,
          ((ProbOracleComp.runWith (oracleHandler (oracleOfFinVec m (restrictInput
              (restrictionOfList m []) y)))
            (OracleComp.iterate D stepP ([], false)) ()).map Prod.fst).toOuterMeasure
            {st | ¬ GoodOut (restrictInput (restrictionOfList m []) y) st} ≠ ⊤ := fun _ ↦
        Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
      have htoR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (by simp [cardBool])) hD_ind
      have hnnW := worstBad_nonneg A hη_pos D (fun _ ↦ none)
      have hnnD : 0 ≤ (D : ℝ) * (1 / 2 : ℝ) ^ confStep := by positivity
      rw [ENNReal.toReal_sum (fun y _ ↦ hne_top y), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by linarith)] at htoR
      have hcR : cardBool.toReal = (Fintype.card (Fin N → Bool) : ℝ) := by
        rw [hcardBool_eq, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
      rw [hcR] at htoR
      simpa only [hmap_fst] using htoR
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
    have hcard_pos : (0 : ℝ) < (Fintype.card (Fin N → Bool) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ ↦ false⟩)
    have hdiv_le : (∑ y : Fin N → Bool,
        (((ProbOracleComp.runWith (oracleHandler (oracleOfFinVec m y))
          (algorithmicRegularityProg dec ((C, x), (invEta, conf, budget))) ()).map
          Prod.fst).toOuterMeasure
          {π | ¬ (π.length ≤ D ∧ (π.map Prod.fst).Nodup ∧
                  (∀ entry ∈ π, entry.1.length ≤ m ∧ entry.2 = oracleOfFinVec m y entry.1) ∧
                  ∀ j : Fin N, A.restrictSlotWeight (restrictionOfList m π) j ≤ η)}).toReal) /
          (Fintype.card (Fin N → Bool) : ℝ) ≤
        worstBad A hη_pos D (fun _ ↦ none) + (D : ℝ) * (1 / 2 : ℝ) ^ confStep := by
      rw [div_le_iff₀ hcard_pos]; exact hsum_real
    have hD_err : (D : ℝ) * (1 / 2 : ℝ) ^ confStep ≤ (1 / 2 : ℝ) ^ (conf + 1) := by
      have h1 : confStep = (conf + 1) + Nat.clog 2 D := by
        dsimp only [confStep, regStepConf, D]; omega
      rw [h1]; exact nat_mul_half_pow_clog_le D (conf + 1)
    have hpow : (1 / 2 : ℝ) ^ (conf + 1) + (1 / 2 : ℝ) ^ (conf + 1) = (1 / 2 : ℝ) ^ conf := by
      rw [pow_succ]; ring
    linarith

/-- **Corollary (`cor:algorithmic_regularity_lemma`, `oracle-implications.tex:131-143`)**:
assuming `PromiseBPP = PromiseBQP`, there is a strict oracle PPT algorithm `alg` taking `(C, x)`
and unary `(invEta, conf)` with oracle access to `O` that outputs a restriction list `π` of length
at most `regStepBound C invEta conf`, duplicate-free, consistent with `O`, and making
`(C.toParallelQuantumAlg x).restrictAlg (restrictionOfList C.queryWidth π)` `(1 / invEta)`-regular,
except with joint probability at most `(1 / 2) ^ conf` over a uniform random oracle and internal
randomness. -/
theorem cor_algorithmic_regularity_lemma (hEq : PromiseBPP = PromiseBQP) :
    ∃ alg : (LayeredOracleCircuit × List Bool) × (ℕ × ℕ) →
        WordOracleComp Unit (List (List Bool × Bool)),
      IsOraclePPTOn (Operation := Unit)
        (encPair (encPair encLayeredOracleCircuit encBits) (encPair encUnary encUnary))
        (encList (encPair encBits encBool)) alg ∧
      ∀ C x invEta conf, C.WellFormed x.length → 1 ≤ invEta →
        let m := C.queryWidth
        let N := 2 ^ (m + 1) - 1
        let D := regStepBound C invEta conf
        (𝔼 y : Fin N → Bool,
          (((ProbOracleComp.runWith (oracleHandler (oracleOfFinVec m y))
              (alg ((C, x), (invEta, conf))) ()).map Prod.fst).toOuterMeasure
            {π | ¬ (π.length ≤ D ∧ (π.map Prod.fst).Nodup ∧
                    (∀ entry ∈ π, entry.1.length ≤ m ∧ entry.2 = oracleOfFinVec m y entry.1) ∧
                    ((C.toParallelQuantumAlg x).restrictAlg
                      (restrictionOfList m π)).IsRegular ((1 : ℝ) / invEta))}).toReal) ≤
          (1 / 2 : ℝ) ^ conf := by
  have hmem : CircuitAcceptPromise ∈ PromiseBPP := hEq.symm ▸ circuitAcceptPromise_mem_PromiseBQP
  obtain ⟨M, hM, hMyes, hMno⟩ := (mem_PromiseBPP_iff_exists_isPPTOn).mp hmem
  let dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool :=
    fun p ↦ M (encodeBQPCircuit p.1.1 p.1.2)
  have hdec : IsPPTOn (encPair (encPair encLayeredCircuit encBits) encUnary) encBool dec :=
    hM.preprocess (computableInPolyTime_encodeBQPCircuit.comp ComputableInPolyTime.id'.fst')
  let alg : (LayeredOracleCircuit × List Bool) × (ℕ × ℕ) →
      WordOracleComp Unit (List (List Bool × Bool)) :=
    fun p ↦ algorithmicRegularityProg dec (p.1, (p.2.1, p.2.2, 0))
  have halg : IsOraclePPTOn (Operation := Unit)
      (encPair (encPair encLayeredOracleCircuit encBits) (encPair encUnary encUnary))
      (encList (encPair encBits encBool)) alg :=
    (isOraclePPTOn_algorithmicRegularityProg hdec).preprocess
      (ComputableInPolyTime.id'.fst'.prod
        (ComputableInPolyTime.id'.snd'.fst'.prod
          (ComputableInPolyTime.id'.snd'.snd'.prod (ComputableInPolyTime.const 0))))
  have hdec_all : ∀ (A : LayeredCircuit), A.WellFormed 0 →
      (2 / 3 ≤ A.acceptProb [] → 2 / 3 ≤ Pr[dec ((A, []), 0)]) ∧
      (A.acceptProb [] ≤ 1 / 3 → Pr[dec ((A, []), 0)] ≤ 1 / 3) := fun A hAwf ↦ by
    constructor
    · intro hyes
      exact hMyes (encodeBQPCircuit A [])
        (mem_CircuitAcceptPromise_yes.mpr ⟨A, [], hAwf, rfl, hyes⟩)
    · intro hno
      have hnot := hMno (encodeBQPCircuit A [])
        (mem_CircuitAcceptPromise_no.mpr ⟨A, [], hAwf, rfl, hno⟩)
      rw [ProbComp.probability_not] at hnot
      linarith
  refine ⟨alg, halg, fun C x invEta conf hC hinv ↦ ?_⟩
  have hcorr := algorithmicRegularityProg_correct (dec := dec) hC hinv (conf := conf) (budget := 0)
    fun _ π _ _ _ aBits bBits r j words idx _ ↦ by
      have hRwf : (restrictCircuit C π).WellFormed x.length := wellFormed_restrictCircuit hC π
      have hPwf : (prefixIntervalCircuit (restrictCircuit C π) x r.val j.val aBits bBits).WellFormed
          0 := wellFormed_prefixIntervalCircuit hRwf r.val j.val aBits bBits
      have hHwf : (substHashCircuit
          (prefixIntervalCircuit (restrictCircuit C π) x r.val j.val aBits bBits)
          (trinomialLimb
            (prefixIntervalCircuit (restrictCircuit C π) x r.val j.val aBits bBits).queryWidth)
          ((List.ofFn words).map List.ofFn)).WellFormed ([] : List Bool).length :=
        wellFormed_substHashCircuit hPwf
          (trinomialLimb_pos (prefixIntervalCircuit (restrictCircuit C π) x r.val j.val aBits
            bBits).queryWidth)
          (le_two_mul_trinomialLimb (prefixIntervalCircuit (restrictCircuit C π) x r.val j.val aBits
            bBits).queryWidth) _
      exact hdec_all _ (wellFormed_qncAmplify (x := []) hHwf _ _)
  dsimp only at hcorr ⊢
  refine (Finset.expect_le_expect fun y _ ↦ ?_).trans hcorr
  refine Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun π hbad ↦ ?_
  simp only [Set.mem_ofPred_eq] at hbad ⊢
  intro ⟨hlen, hnd, hcons, hwt⟩
  exact hbad ⟨hlen, hnd, hcons,
    ParallelQuantumAlg.isRegular_of_restrictSlotWeight_le (C.toParallelQuantumAlg x)
      (restrictionOfList C.queryWidth π) hwt⟩

end Papers.arxiv_2608_19158
