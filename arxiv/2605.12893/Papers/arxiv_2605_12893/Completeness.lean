module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Glover, Jan Hoffmann, "LFPL:
   Revisited and Mechanized", arXiv:2605.12893, https://arxiv.org/abs/2605.12893. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12893.TapeSim
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic

/-!
# LFPL Polynomial-Time Completeness Theorems (Section 3.1 & Section 3.4)

This module completes Section 3 (`sec:completeness`) of Glover and Hoffmann, *"LFPL: Revisited and
Mechanized"* (`arXiv:2605.12893`), directly against `Cslib.Turing.SingleTapeTM` under standard Lean
axioms:

* End-to-end simulation pipeline (`simCoreTyped`, `simCoreTyped_spec`) preserving all `n` input
  diamonds across chunked loading, polynomial iteration, and output-tape finalization.
* Output-stack unloading (`popTupleUnary`, `popChunksUnary`, `popRemUnary`, `filterInrTyped`,
  `unloadOutputUnary`).
* Theorem 3.13 (`completeness_general`): general
  polynomial-time completeness into a correct `(k + 1)`-stack implementation for any polynomial
  `P` of degree `≤ k`, plus `completeness_general_polyTime` directly for
  `Cslib.Turing.SingleTapeTM.PolyTimeComputable`.
* Theorem 3.1 (`completeness_concrete`): size-restricted
  polynomial-time completeness `L(A) ⊸ L(A)` directly for
  `Cslib.Turing.SingleTapeTM.PolyTimeComputable`, derived as a corollary of `simCoreTyped`,
  together with a non-degenerate binary-alphabet witness (`completeness_concrete_nonvacuous`).
-/

public section

namespace Papers.arxiv_2605_12893

namespace LFPL

open Polynomial

/-! ## Section 1: Core Simulation Pipeline -/

/-- Finalizing `SimState = unitListPow d ⊗ ((1 + StateTy) ⊗ (S ⊗ (TapeSym A ⊗ S)))` after halting:
drops the state and left stack, and pushes `head` onto `s_right` via `normPushUnary`, producing
`(m_q, s_out) : unitListPow d ⊗ S` with items `biTapeOutput tape_end`. -/
noncomputable def finalizeTapeUnary {d : ℕ} {A StateTy : Ty}
    (impl : BoundedStackImpl d (TapeSym A)) :
    TypedTerm [] (.arrow
      (.tensor (unitListPow d) (.tensor (.sum .unit StateTy) (TapeCarrier A impl.S)))
      (.tensor (unitListPow d) impl.S)) :=
  let M := unitListPow d
  let S := impl.S
  let OptQ := Ty.sum .unit StateTy
  let TC := TapeCarrier A S
  TypedTerm.lam (.tensor M (.tensor OptQ TC)) <|
    TypedTerm.letp (SplitBy.allLeft [Ty.tensor M (.tensor OptQ TC)])
      (TypedTerm.var0 (.tensor M (.tensor OptQ TC)) [])
      (TypedTerm.letp (.keepRight (.keepLeft .nil))
        (TypedTerm.var0 (.tensor OptQ TC) [])
        (TypedTerm.dropHead OptQ
          (TypedTerm.letp (.keepLeft (.keepRight .nil))
            (TypedTerm.var0 TC [])
            (TypedTerm.dropHead S
              (TypedTerm.appClosed (normPushUnary impl)
                (TypedTerm.pair (.keepRight (.keepLeft .nil))
                  (TypedTerm.var0 M [])
                  (TypedTerm.var0 (.tensor (TapeSym A) S) [])))))))

theorem finalizeTapeUnary_spec {d : ℕ} {A StateTy : Ty} {impl : BoundedStackImpl d (TapeSym A)}
    {Bq q : ℕ} {Vq : tpSem impl.S → Prop} {Iq : tpSem impl.S → List (tpSem (TapeSym A))}
    (hSpec : impl.SpecAt Bq q Vq Iq) (optQ : tpSem (.sum .unit StateTy))
    (t : Cslib.Turing.BiTape (tpSem A)) (tv : tpSem (TapeCarrier A impl.S))
    (hValid : ValidBiTape Vq Iq t tv) (hSpace : t.spaceUsed < Bq) :
    ∃ sOut : tpSem impl.S,
      (finalizeTapeUnary (StateTy := StateTy) impl).sem () (mVal q d, (optQ, tv)) =
        (mVal q d, sOut) ∧
      Vq sOut ∧ Iq sOut = biTapeOutput t := by
  rcases tv with ⟨sL, ⟨hSym, sR⟩⟩
  rcases hValid with ⟨_, _, hHead, hvR, hiR⟩
  dsimp only at hHead hvR hiR
  have hRightLt : t.right.length < Bq := by
    simp only [Cslib.Turing.BiTape.spaceUsed] at hSpace
    omega
  obtain ⟨sOut, hPush, hvOut, hiOut⟩ :=
    normPushUnary_stackTape_spec hSpec t.head sR t.right hvR hiR hRightLt
  refine ⟨sOut, ?_, hvOut, hiOut⟩
  simp [finalizeTapeUnary, hHead, hPush]

/-- Diamond pool carrier `(unitListPow d ⊗ (L(1) ⊗ L(1)))` preserving all `n = q*(d+1) + r`
diamonds across the simulation. -/
@[reducible, expose] def DiamondPool (d : ℕ) : Ty :=
  .tensor (unitListPow d) (.tensor (.list .unit) (.list .unit))

/-- Canonical equivalence embedding `tm.State` into `tpSem (finTy (card tm.State - 1))`. -/
private noncomputable def stateEquivFinTy {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]
    (tm : Cslib.Turing.SingleTapeTM Symbol) :
    tm.State ≃ tpSem (finTy (@Fintype.card tm.State tm.stateFintype - 1)) :=
  let hPos : 0 < @Fintype.card tm.State tm.stateFintype :=
    (@Fintype.card_pos_iff tm.State tm.stateFintype).mpr ⟨tm.q₀⟩
  (@Fintype.equivFinOfCardEq tm.State tm.stateFintype _
    (Nat.sub_add_cancel hPos).symm).trans (finEquivSem _)

/-- Full end-to-end simulation term `L(A) ⊸ DiamondPool d ⊗ impl.S` returning both the preserved
`n` diamonds `(mVal q d, (replicate q (), replicate r ()))` and the output stack `sOut`. -/
noncomputable def simCoreTyped {d : ℕ} {A : Ty} (hA : DiamFree A)
    (impl : BoundedStackImpl d (TapeSym A))
    [Inhabited (tpSem A)] [Fintype (tpSem A)]
    (tm : Cslib.Turing.SingleTapeTM (tpSem A)) (Q : Polynomial ℕ) :
    TypedTerm [] (.arrow (.list A) (.tensor (DiamondPool d) impl.S)) :=
  let mState := @Fintype.card tm.State tm.stateFintype - 1
  let eState : tm.State ≃ tpSem (finTy mState) := stateEquivFinTy tm
  let StateTy := finTy mState
  let OptQ := Ty.sum .unit StateTy
  let TrIn := Ty.tensor StateTy (TapeSym A)
  let TrOut := Ty.tensor OptQ (.tensor (TapeSym A) MoveTy)
  let hTrIn : DiamFree TrIn := .tensor (diamFree_finTy mState) (diamFree_tapeSym hA)
  let hTrOut : DiamFree TrOut :=
    .tensor (.sum .unit (diamFree_finTy mState)) (.tensor (diamFree_tapeSym hA) diamFree_moveTy)
  let trSem : tpSem TrIn → tpSem TrOut := fun p =>
    let res := tm.tr (eState.symm p.1) (sumToOpt p.2)
    (encodeOptState eState res.2, (optToSum res.1.symbol, optDirToSem res.1.movement))
  let trTyped := diamFreeFunTyped hTrIn (diamFreeValTyped hTrOut) trSem
  let initStateTyped : TypedTerm [] OptQ :=
    TypedTerm.inj2 .unit (diamFreeValTyped (diamFree_finTy mState) (eState tm.q₀))
  let iterTyped := polyIterTyped (tmStepLiftTyped impl trTyped) Q
  let M := unitListPow d
  let S := impl.S
  let Tup := tuplePow (d + 1) A
  let TC := TapeCarrier A S
  let SimState := Ty.tensor M (.tensor OptQ TC)
  let loadAll : TypedTerm [] (.arrow (.list A)
      (.tensor (.tensor M TC) (.tensor (.list .unit) (.list .unit)))) :=
    TypedTerm.lam (.list A) <|
      TypedTerm.letp (SplitBy.allLeft [Ty.list A])
        (TypedTerm.appClosed (chunkSplitTyped d A) (TypedTerm.var0 (.list A) []))
        (TypedTerm.letp (.keepRight (.keepLeft .nil))
          (TypedTerm.var0 (.tensor (.list Tup) M) [])
          (TypedTerm.letp (.keepLeft (.keepLeft (.keepRight .nil)))
            (TypedTerm.appClosed (pushChunksUnary impl)
              (TypedTerm.pair (.keepRight (.keepLeft .nil))
                (TypedTerm.var0 M [])
                (TypedTerm.var0 (.list Tup) [])))
            (TypedTerm.letp (.keepRight (.keepLeft (.keepRight .nil)))
              (TypedTerm.var0 (.tensor S (.list .unit)) [])
              (TypedTerm.letp
                (.keepLeft (.keepRight (.keepLeft (.keepLeft .nil))))
                (TypedTerm.appClosed (pushRemUnary impl)
                  (TypedTerm.pair (.keepRight (.keepLeft (.keepRight .nil)))
                    (TypedTerm.var0 M [])
                    (TypedTerm.pair (.keepLeft (.keepRight .nil))
                      (TypedTerm.var0 S [])
                      (TypedTerm.var0 (.list A) []))))
                (TypedTerm.letp (.keepRight (.keepLeft (.keepRight .nil)))
                  (TypedTerm.var0 (.tensor S (.list .unit)) [])
                  (TypedTerm.pair
                    (.keepLeft (.keepRight (.keepLeft (.keepRight .nil))))
                    (TypedTerm.appClosed (initTapeFromStackUnary impl)
                      (TypedTerm.pair (.keepRight (.keepLeft .nil))
                        (TypedTerm.var0 M [])
                        (TypedTerm.var0 S [])))
                    (TypedTerm.pair (.keepRight (.keepLeft .nil))
                      (TypedTerm.var0 (.list .unit) [])
                      (TypedTerm.var0 (.list .unit) []))))))))
  let runAndFinalize : TypedTerm [] (.arrow
      (.tensor (.tensor M TC) (.tensor (.list .unit) (.list .unit)))
      (.tensor (DiamondPool d) S)) :=
    TypedTerm.lam (.tensor (.tensor M TC) (.tensor (.list .unit) (.list .unit))) <|
      TypedTerm.letp
        (SplitBy.allLeft [Ty.tensor (.tensor M TC) (.tensor (.list .unit) (.list .unit))])
        (TypedTerm.var0 (.tensor (.tensor M TC) (.tensor (.list .unit) (.list .unit))) [])
        (TypedTerm.letp (.keepLeft (.keepRight .nil))
          (TypedTerm.var0 (.tensor M TC) [])
          (TypedTerm.letp (.keepRight (.keepRight (.keepLeft .nil)))
            (TypedTerm.var0 (.tensor (.list .unit) (.list .unit)) [])
            (TypedTerm.letp (.keepLeft (.keepRight (.keepLeft (.keepLeft .nil))))
              (TypedTerm.appClosed iterTyped
                (TypedTerm.pair (.keepRight (.keepLeft (.keepLeft .nil)))
                  (TypedTerm.pair (.keepLeft (.keepRight .nil))
                    (TypedTerm.var0 M [])
                    (TypedTerm.pair (SplitBy.allRight [TC])
                      initStateTyped
                      (TypedTerm.var0 TC [])))
                  (TypedTerm.var0 (.list .unit) [])))
              (TypedTerm.letp (.keepLeft (.keepRight (.keepRight .nil)))
                (TypedTerm.appClosed (finalizeTapeUnary impl)
                  (TypedTerm.var0 SimState []))
                (TypedTerm.pair
                  (.keepLeft (.keepRight (.keepLeft (.keepLeft .nil))))
                  (TypedTerm.pair (.keepLeft (.keepRight (.keepRight .nil)))
                    (TypedTerm.var0 M [])
                    (TypedTerm.pair (.keepLeft (.keepRight .nil))
                      (TypedTerm.var0 (.list .unit) [])
                      (TypedTerm.var0 (.list .unit) [])))
                  (TypedTerm.var0 S []))))))
  compTyped runAndFinalize loadAll

theorem simCoreTyped_spec {d : ℕ} {A : Ty} (hA : DiamFree A)
    {impl : BoundedStackImpl d (TapeSym A)}
    [Inhabited (tpSem A)] [Fintype (tpSem A)]
    (tm : Cslib.Turing.SingleTapeTM (tpSem A)) (Q : Polynomial ℕ)
    (xs : List (tpSem A))
    {Bq : ℕ} {Vq : tpSem impl.S → Prop} {Iq : tpSem impl.S → List (tpSem (TapeSym A))}
    (hSpec : impl.SpecAt Bq (xs.length / (d + 1)) Vq Iq)
    (hCap : max 1 xs.length + Q.eval (xs.length / (d + 1)) < Bq)
    {tHalt : Cslib.Turing.BiTape (tpSem A)} {stepsBound : ℕ}
    (hHalt : Relation.RelatesWithinSteps tm.TransitionRelation
      (tm.initCfg xs) ⟨none, tHalt⟩ stepsBound)
    (hStepsLe : stepsBound ≤ Q.eval (xs.length / (d + 1))) :
    let q := xs.length / (d + 1)
    let r := xs.length % (d + 1)
    ∃ sOut : tpSem impl.S,
      (simCoreTyped hA impl tm Q).sem () xs =
        ((mVal q d, (List.replicate q (), List.replicate r ())), sOut) ∧
      Vq sOut ∧ Iq sOut = biTapeOutput tHalt := by
  have hChunk := chunkSplitTyped_spec d A xs
  rcases hChunk with ⟨hRemLen, hChLen, hMVal, hFlat⟩
  set sp := (chunkSplitTyped d A).sem () xs
  have hDivMod : xs.length % (d + 1) + (xs.length / (d + 1)) * (d + 1) = xs.length := by
    have hdm := Nat.div_add_mod' xs.length (d + 1)
    omega
  have hCapCh : sp.2.1.length * (d + 1) ≤ Bq := by
    rw [hChLen]
    omega
  obtain ⟨sCh, hPushCh, hvCh, hiCh⟩ := pushChunksUnary_spec hSpec sp.2.1 hCapCh
  have hCapRem : sp.1.length + (Iq sCh).length ≤ Bq := by
    rw [hRemLen, hiCh, List.length_map]
    have hFlatLen : sp.1.length + ((sp.2.1.map tupleToList).flatten).length = xs.length := by
      have := congrArg List.length hFlat
      simpa [List.length_append] using this
    omega
  obtain ⟨sAll, hPushRem, hvAll, hiAll⟩ := pushRemUnary_spec hSpec sCh hvCh sp.1 hCapRem
  have hiAllEq : Iq sAll = xs.map Sum.inr := by
    rw [hiAll, hiCh, ← List.map_append, hFlat]
  obtain ⟨tv₀, hInitT, hValid₀⟩ := initTapeFromStackUnary_spec hSpec xs sAll hvAll hiAllEq
  let mState := @Fintype.card tm.State tm.stateFintype - 1
  let eState : tm.State ≃ tpSem (finTy mState) := stateEquivFinTy tm
  have hSpaceInit : (tm.initCfg xs).spaceUsed + Q.eval (xs.length / (d + 1)) < Bq := by
    rw [Cslib.Turing.SingleTapeTM.Cfg.spaceUsed_initCfg]
    exact hCap
  obtain ⟨tvEnd, hIter, hValidEnd⟩ :=
    polyIter_tmStepLiftTyped_spec hA hSpec tm eState Q (tm.initCfg xs) tv₀ hValid₀ hSpaceInit
  have hEndEq : (totalStep tm)^[Q.eval (xs.length / (d + 1))] (tm.initCfg xs) = ⟨none, tHalt⟩ :=
    iterate_totalStep_eq_of_relatesWithinSteps hHalt hStepsLe
  have hValidHalt : ValidBiTape Vq Iq tHalt tvEnd := by
    rw [hEndEq] at hValidEnd
    exact hValidEnd
  have hSpaceHalt : tHalt.spaceUsed < Bq := by
    have hSpBound :=
      iterate_totalStep_spaceUsed_le tm (tm.initCfg xs) (Q.eval (xs.length / (d + 1)))
    rw [hEndEq, Cslib.Turing.SingleTapeTM.Cfg.spaceUsed_initCfg] at hSpBound
    exact lt_of_le_of_lt hSpBound hCap
  obtain ⟨sOut, hFin, hvOut, hiOut⟩ :=
    finalizeTapeUnary_spec hSpec (StateTy := finTy mState) (Sum.inl ()) tHalt tvEnd
      hValidHalt hSpaceHalt
  refine ⟨sOut, ?_, hvOut, hiOut⟩
  simp only [simCoreTyped, compTyped_sem, TypedTerm.sem_lam, TypedTerm.sem_letp,
    TypedTerm.sem_pair, TypedTerm.sem_var0, TypedTerm.sem_appClosed, TypedTerm.sem_inj2,
    diamFreeValTyped_sem, ctxSemSplit_cons_false, ctxSemSplit_cons_true, ctxSemSplit_empty]
  have hSp : (chunkSplitTyped d A).sem () xs = sp := rfl
  rw [hSp, hMVal, hPushCh, hChLen, hPushRem, hRemLen, hInitT]
  have hInitState : (Sum.inr (eState tm.q₀) : tpSem (.sum .unit (finTy mState))) =
      encodeOptState eState (tm.initCfg xs).state := rfl
  rw [hInitState, hIter, hEndEq]
  simp only [encodeOptState_none, hFin]

/-! ## Section 2: Unloading Output Stacks into `L(A)` -/

/-- Popping a `j`-tuple of `TapeSym A` elements from `impl.S` in forward order. -/
noncomputable def popTupleUnary {d : ℕ} {A : Ty} (impl : BoundedStackImpl d (TapeSym A)) :
    ∀ j : ℕ, TypedTerm [] (.arrow (.tensor (unitListPow d) impl.S)
      (.tensor (unitListPow d) (.tensor impl.S (tuplePow j (TapeSym A)))))
  | 0 =>
      let M := unitListPow d
      let S := impl.S
      TypedTerm.lam (.tensor M S) <|
        TypedTerm.letp (SplitBy.allLeft [Ty.tensor M S])
          (TypedTerm.var0 (.tensor M S) [])
          (TypedTerm.pair (.keepLeft (.keepRight .nil))
            (TypedTerm.var0 M [])
            (TypedTerm.pair (SplitBy.allLeft [S])
              (TypedTerm.var0 S [])
              (TypedTerm.null [])))
  | j + 1 =>
      let M := unitListPow d
      let S := impl.S
      let TS := TapeSym A
      let recPop := popTupleUnary impl j
      TypedTerm.lam (.tensor M S) <|
        TypedTerm.letp (SplitBy.allLeft [Ty.tensor M S])
          (TypedTerm.appClosed (normPopUnary impl) (TypedTerm.var0 (.tensor M S) []))
          (TypedTerm.letp (.keepRight (.keepLeft .nil))
            (TypedTerm.var0 (.tensor S TS) [])
            (TypedTerm.letp (.keepLeft (.keepRight (.keepLeft .nil)))
              (TypedTerm.appClosed recPop
                (TypedTerm.pair (.keepRight (.keepLeft .nil))
                  (TypedTerm.var0 M [])
                  (TypedTerm.var0 S [])))
              (TypedTerm.letp (.keepRight (.keepLeft (.keepRight .nil)))
                (TypedTerm.var0 (.tensor S (tuplePow j TS)) [])
                (TypedTerm.pair (.keepRight (.keepRight (.keepLeft (.keepRight .nil))))
                  (TypedTerm.var0 M [])
                  (TypedTerm.pair (.keepLeft (.keepRight (.keepRight .nil)))
                    (TypedTerm.var0 S [])
                    (TypedTerm.pair (.keepRight (.keepLeft .nil))
                      (TypedTerm.var0 TS [])
                      (TypedTerm.var0 (tuplePow j TS) [])))))))

theorem popTupleUnary_spec {d : ℕ} {A : Ty} {impl : BoundedStackImpl d (TapeSym A)}
    {Bq q : ℕ} {Vq : tpSem impl.S → Prop} {Iq : tpSem impl.S → List (tpSem (TapeSym A))}
    (hSpec : impl.SpecAt Bq q Vq Iq) :
    ∀ (j : ℕ) (s : tpSem impl.S), Vq s →
      ∃ (s' : tpSem impl.S) (tup : tpSem (tuplePow j (TapeSym A))),
        (popTupleUnary impl j).sem () (mVal q d, s) = (mVal q d, (s', tup)) ∧
        Vq s' ∧ tupleToList tup = (padPop j (Iq s)).1 ∧ Iq s' = (padPop j (Iq s)).2
  | 0, s, hv =>
      ⟨s, (), by simp [popTupleUnary], hv, by simp [tupleToList], by simp⟩
  | j + 1, s, hv => by
      obtain ⟨s₁, hPop1, hv₁, hi₁⟩ := normPopUnary_list_spec hSpec s hv
      obtain ⟨s₂, tupRest, hPopJ, hv₂, hListJ, hi₂⟩ := popTupleUnary_spec hSpec j s₁ hv₁
      refine ⟨s₂, (headOrBlank (Iq s), tupRest), ?_, hv₂, ?_, ?_⟩
      · simp [popTupleUnary, hPop1, hPopJ]
      · have hOne := padPop_one (Iq s)
        have hEq1 : (padPop 1 (Iq s)).1 = [headOrBlank (Iq s)] := congrArg Prod.fst hOne
        have hEq2 : (padPop 1 (Iq s)).2 = Iq s₁ := by
          rw [hi₁]
          exact congrArg Prod.snd hOne
        have hComb : [headOrBlank (Iq s)] ++ tupleToList tupRest = (padPop (1 + j) (Iq s)).1 := by
          rw [hListJ, ← hEq2, ← hEq1]
          exact padPop_add_fst 1 j (Iq s)
        have hComm : 1 + j = j + 1 := Nat.add_comm 1 j
        rw [hComm] at hComb
        exact hComb
      · have hOne := padPop_one (Iq s)
        have hEq2 : (padPop 1 (Iq s)).2 = Iq s₁ := by
          rw [hi₁]
          exact congrArg Prod.snd hOne
        rw [hi₂, ← hEq2, padPop_add_snd, Nat.add_comm 1 j]

/-- Popping `|u|` chunks of size `d + 1` from `impl.S` and reversing into forward chunk order. -/
noncomputable def popChunksUnary {d : ℕ} {A : Ty} (impl : BoundedStackImpl d (TapeSym A)) :
    TypedTerm [] (.arrow (.tensor (.tensor (unitListPow d) impl.S) (.list .unit))
      (.tensor (.tensor (unitListPow d) impl.S) (.list (tuplePow (d + 1) (TapeSym A))))) :=
  let M := unitListPow d
  let S := impl.S
  let Tup := tuplePow (d + 1) (TapeSym A)
  let MS := Ty.tensor M S
  let Acc := Ty.tensor MS (.list Tup)
  have hsp3 : Split3By ⟨[true, true, false], [false, true]⟩
      ([Tup, Ty.list Tup, Ty.diam] : Ctx) [Ty.diam] [Tup] [Ty.list Tup] :=
    ⟨[Tup, Ty.list Tup], .keepRight (.keepRight (.keepLeft .nil)), .keepLeft (.keepRight .nil)⟩
  let stepPop : TypedTerm [.diam, .unit, Acc] Acc :=
    TypedTerm.weakenSplit (.keepRight (.keepLeft (.keepRight .nil)))
      (TypedTerm.letp (.keepRight (.keepLeft .nil))
        (TypedTerm.var0 Acc [])
        (TypedTerm.letp (.keepLeft (.keepRight (.keepRight .nil)))
          (TypedTerm.appClosed (popTupleUnary impl (d + 1)) (TypedTerm.var0 MS []))
          (TypedTerm.letp (.keepRight (.keepLeft (.keepRight (.keepRight .nil))))
            (TypedTerm.var0 (.tensor S Tup) [])
            (TypedTerm.pair (.keepLeft (.keepRight (.keepLeft (.keepRight (.keepRight .nil)))))
              (TypedTerm.pair (.keepRight (.keepLeft .nil))
                (TypedTerm.var0 M [])
                (TypedTerm.var0 S []))
              (TypedTerm.cons hsp3
                (TypedTerm.var0 .diam [])
                (TypedTerm.var0 Tup [])
                (TypedTerm.var0 (.list Tup) []))))))
  TypedTerm.lam (.tensor MS (.list .unit)) <|
    TypedTerm.letp (SplitBy.allLeft [Ty.tensor MS (.list .unit)])
      (TypedTerm.var0 (.tensor MS (.list .unit)) [])
      (TypedTerm.letp (SplitBy.allLeft [MS, Ty.list .unit])
        (TypedTerm.lrec (.keepRight (.keepLeft .nil))
          (TypedTerm.var0 (.list .unit) [])
          (TypedTerm.pair (SplitBy.allLeft [MS])
            (TypedTerm.var0 MS [])
            (TypedTerm.nil Tup []))
          stepPop)
        (TypedTerm.pair (.keepLeft (.keepRight .nil))
          (TypedTerm.var0 MS [])
          (TypedTerm.appClosed (reverseTyped Tup) (TypedTerm.var0 (.list Tup) []))))

theorem popChunksUnary_spec {d : ℕ} {A : Ty} {impl : BoundedStackImpl d (TapeSym A)}
    {Bq q : ℕ} {Vq : tpSem impl.S → Prop} {Iq : tpSem impl.S → List (tpSem (TapeSym A))}
    (hSpec : impl.SpecAt Bq q Vq Iq) (m : ℕ) (s₀ : tpSem impl.S) (hv₀ : Vq s₀) :
    ∃ (s' : tpSem impl.S) (chunks : List (tpSem (tuplePow (d + 1) (TapeSym A)))),
      (popChunksUnary impl).sem () ((mVal q d, s₀), List.replicate m ()) =
        ((mVal q d, s'), chunks) ∧
      Vq s' ∧ chunks.length = m ∧
      (chunks.map tupleToList).flatten = (padPop (m * (d + 1)) (Iq s₀)).1 ∧
      Iq s' = (padPop (m * (d + 1)) (Iq s₀)).2 := by
  let M := unitListPow d
  let Tup := tuplePow (d + 1) (TapeSym A)
  let AccSem := (tpSem M × tpSem impl.S) × List (tpSem Tup)
  let stepFn : Unit → AccSem → AccSem := fun _ acc =>
    let res := (popTupleUnary impl (d + 1)).sem () acc.1
    ((res.1, res.2.1), res.2.2 :: acc.2)
  have hSem : ∀ u : List Unit,
      (popChunksUnary impl).sem () ((mVal q d, s₀), u) =
        let res := listIter u ((mVal q d, s₀), []) stepFn
        (res.1, res.2.reverse) := by
    intro u
    simp only [popChunksUnary, TypedTerm.sem_lam, TypedTerm.sem_letp, TypedTerm.sem_lrec,
      TypedTerm.sem_pair, TypedTerm.sem_var0, TypedTerm.sem_nil, TypedTerm.sem_weakenSplit,
      TypedTerm.sem_appClosed, TypedTerm.sem_cons, reverseTyped_sem,
      ctxSemSplit_cons_false, ctxSemSplit_cons_true, ctxSemSplit_empty,
      ctxSemSplit3_mk_simp]
    refine congrArg (fun res : AccSem => (res.1, res.2.reverse)) ?_
    induction u with
    | nil => rfl
    | cons _ us ih => simp only [listIter_cons, ih, stepFn]
  rw [hSem (List.replicate m ())]
  suffices ∃ (s' : tpSem impl.S) (revChunks : List (tpSem Tup)),
      listIter (List.replicate m ()) ((mVal q d, s₀), []) stepFn =
        ((mVal q d, s'), revChunks) ∧
      Vq s' ∧ revChunks.length = m ∧
      ((revChunks.reverse).map tupleToList).flatten = (padPop (m * (d + 1)) (Iq s₀)).1 ∧
      Iq s' = (padPop (m * (d + 1)) (Iq s₀)).2 by
    obtain ⟨s', revChunks, hIt, hv', hLen, hFl, hi'⟩ := this
    exact ⟨s', revChunks.reverse, by rw [hIt], hv', by simp [hLen], hFl, hi'⟩
  induction m with
  | zero =>
    exact ⟨s₀, [], rfl, hv₀, rfl, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨s₁, rev₁, hIt₁, hv₁, hLen₁, hFl₁, hi₁⟩ := ih
    obtain ⟨s₂, tup, hPopT, hv₂, hListT, hi₂⟩ := popTupleUnary_spec hSpec (d + 1) s₁ hv₁
    refine ⟨s₂, tup :: rev₁, ?_, hv₂, by simp [hLen₁], ?_, ?_⟩
    · rw [List.replicate_succ, listIter_cons, hIt₁]
      simp [stepFn, hPopT]
    · rw [List.reverse_cons, List.map_append, List.flatten_append, hFl₁]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, hListT]
      rw [hi₁, padPop_add_fst]
      have hMul : m * (d + 1) + (d + 1) = (m + 1) * (d + 1) := by ring
      rw [hMul]
    · rw [hi₂, hi₁, padPop_add_snd]
      have hMul : m * (d + 1) + (d + 1) = (m + 1) * (d + 1) := by ring
      rw [hMul]

/-- Popping `|u|` single elements of `TapeSym A` from `impl.S`, reversing into forward order, and
discarding the final stack `S`. -/
noncomputable def popRemUnary {d : ℕ} {A : Ty} (impl : BoundedStackImpl d (TapeSym A)) :
    TypedTerm [] (.arrow (.tensor (.tensor (unitListPow d) impl.S) (.list .unit))
      (.tensor (unitListPow d) (.list (TapeSym A)))) :=
  let M := unitListPow d
  let S := impl.S
  let TS := TapeSym A
  let MS := Ty.tensor M S
  let Acc := Ty.tensor MS (.list TS)
  have hsp3 : Split3By ⟨[true, true, false], [false, true]⟩
      ([TS, Ty.list TS, Ty.diam] : Ctx) [Ty.diam] [TS] [Ty.list TS] :=
    ⟨[TS, Ty.list TS], .keepRight (.keepRight (.keepLeft .nil)), .keepLeft (.keepRight .nil)⟩
  let stepPop : TypedTerm [.diam, .unit, Acc] Acc :=
    TypedTerm.weakenSplit (.keepRight (.keepLeft (.keepRight .nil)))
      (TypedTerm.letp (.keepRight (.keepLeft .nil))
        (TypedTerm.var0 Acc [])
        (TypedTerm.letp (.keepLeft (.keepRight (.keepRight .nil)))
          (TypedTerm.appClosed (normPopUnary impl) (TypedTerm.var0 MS []))
          (TypedTerm.letp (.keepRight (.keepLeft (.keepRight (.keepRight .nil))))
            (TypedTerm.var0 (.tensor S TS) [])
            (TypedTerm.pair (.keepLeft (.keepRight (.keepLeft (.keepRight (.keepRight .nil)))))
              (TypedTerm.pair (.keepRight (.keepLeft .nil))
                (TypedTerm.var0 M [])
                (TypedTerm.var0 S []))
              (TypedTerm.cons hsp3
                (TypedTerm.var0 .diam [])
                (TypedTerm.var0 TS [])
                (TypedTerm.var0 (.list TS) []))))))
  TypedTerm.lam (.tensor MS (.list .unit)) <|
    TypedTerm.letp (SplitBy.allLeft [Ty.tensor MS (.list .unit)])
      (TypedTerm.var0 (.tensor MS (.list .unit)) [])
      (TypedTerm.letp (SplitBy.allLeft [MS, Ty.list .unit])
        (TypedTerm.lrec (.keepRight (.keepLeft .nil))
          (TypedTerm.var0 (.list .unit) [])
          (TypedTerm.pair (SplitBy.allLeft [MS])
            (TypedTerm.var0 MS [])
            (TypedTerm.nil TS []))
          stepPop)
        (TypedTerm.letp (.keepLeft (.keepRight .nil))
          (TypedTerm.var0 MS [])
          (TypedTerm.weakenSplit (.keepRight (.keepLeft (.keepRight .nil)))
            (TypedTerm.pair (.keepLeft (.keepRight .nil))
              (TypedTerm.var0 M [])
              (TypedTerm.appClosed (reverseTyped TS) (TypedTerm.var0 (.list TS) []))))))

theorem popRemUnary_spec {d : ℕ} {A : Ty} {impl : BoundedStackImpl d (TapeSym A)}
    {Bq q : ℕ} {Vq : tpSem impl.S → Prop} {Iq : tpSem impl.S → List (tpSem (TapeSym A))}
    (hSpec : impl.SpecAt Bq q Vq Iq) (r : ℕ) (s₀ : tpSem impl.S) (hv₀ : Vq s₀) :
    (popRemUnary impl).sem () ((mVal q d, s₀), List.replicate r ()) =
      (mVal q d, (padPop r (Iq s₀)).1) := by
  let M := unitListPow d
  let TS := TapeSym A
  let AccSem := (tpSem M × tpSem impl.S) × List (tpSem TS)
  let stepFn : Unit → AccSem → AccSem := fun _ acc =>
    let res := (normPopUnary impl).sem () acc.1
    ((res.1, res.2.1), res.2.2 :: acc.2)
  have hSem : ∀ u : List Unit,
      (popRemUnary impl).sem () ((mVal q d, s₀), u) =
        let res := listIter u ((mVal q d, s₀), []) stepFn
        (res.1.1, res.2.reverse) := by
    intro u
    simp only [popRemUnary, TypedTerm.sem_lam, TypedTerm.sem_letp, TypedTerm.sem_lrec,
      TypedTerm.sem_pair, TypedTerm.sem_var0, TypedTerm.sem_nil,
      TypedTerm.sem_appClosed, TypedTerm.sem_cons, TypedTerm.sem_weakenSplit, reverseTyped_sem,
      ctxSemSplit_cons_false, ctxSemSplit_cons_true, ctxSemSplit_empty,
      ctxSemSplit3_mk_simp]
    refine congrArg (fun res : AccSem => (res.1.1, res.2.reverse)) ?_
    induction u with
    | nil => rfl
    | cons _ us ih => simp only [listIter_cons, ih, stepFn]
  rw [hSem (List.replicate r ())]
  suffices ∃ (s' : tpSem impl.S) (revRem : List (tpSem TS)),
      listIter (List.replicate r ()) ((mVal q d, s₀), []) stepFn =
        ((mVal q d, s'), revRem) ∧
      Vq s' ∧ revRem.reverse = (padPop r (Iq s₀)).1 ∧ Iq s' = (padPop r (Iq s₀)).2 by
    obtain ⟨s', revRem, hIt, _, hRev, _⟩ := this
    simp only [hIt, hRev]
  induction r with
  | zero =>
    exact ⟨s₀, [], rfl, hv₀, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨s₁, rev₁, hIt₁, hv₁, hRev₁, hi₁⟩ := ih
    obtain ⟨s₂, hPop1, hv₂, hi₂⟩ := normPopUnary_list_spec hSpec s₁ hv₁
    refine ⟨s₂, headOrBlank (Iq s₁) :: rev₁, ?_, hv₂, ?_, ?_⟩
    · rw [List.replicate_succ, listIter_cons, hIt₁]
      simp [stepFn, hPop1]
    · rw [List.reverse_cons, hRev₁]
      have hOne := padPop_one (Iq s₁)
      have hEq1 : [headOrBlank (Iq s₁)] = (padPop 1 (Iq s₁)).1 := (congrArg Prod.fst hOne).symm
      rw [hEq1, hi₁, padPop_add_fst]
    · rw [hi₂]
      have hOne := padPop_one (Iq s₁)
      have hEq2 : (Iq s₁).tail = (padPop 1 (Iq s₁)).2 := (congrArg Prod.snd hOne).symm
      rw [hEq2, hi₁, padPop_add_snd]

/-- Filtering `L(1 + A) ⊸ L(A)` by discarding blank symbols `Sum.inl ()` (along with their list
diamonds) and keeping `Sum.inr a` (`sections/completeness.tex:268`). -/
def filterInrTyped (A : Ty) : TypedTerm [] (.arrow (.list (TapeSym A)) (.list A)) :=
  let TS := TapeSym A
  have hsp3 : Split3By ⟨[true, false, true], [false, true]⟩
      ([A, Ty.diam, Ty.list A] : Ctx) [Ty.diam] [A] [Ty.list A] :=
    ⟨[A, Ty.list A], .keepRight (.keepLeft (.keepRight .nil)), .keepLeft (.keepRight .nil)⟩
  TypedTerm.lam (.list TS) <|
    TypedTerm.lrec (SplitBy.allLeft [Ty.list TS])
      (TypedTerm.var0 (.list TS) [])
      (TypedTerm.nil A [])
      (TypedTerm.case (.keepRight (.keepLeft (.keepRight .nil)))
        (TypedTerm.var0 TS [])
        (TypedTerm.weakenSplit (.keepLeft (.keepLeft (.keepRight .nil)))
          (TypedTerm.var0 (.list A) []))
        (TypedTerm.cons hsp3
          (TypedTerm.var0 .diam [])
          (TypedTerm.var0 A [])
          (TypedTerm.var0 (.list A) [])))

/-- Semantic blank-filtering map on `List (Unit ⊕ α)`. -/
@[expose] def filterInr {α : Type*} : List (Unit ⊕ α) → List α
  | [] => []
  | Sum.inl () :: xs => filterInr xs
  | Sum.inr a :: xs => a :: filterInr xs

theorem filterInr_append {α : Type*} (xs ys : List (Unit ⊕ α)) :
    filterInr (xs ++ ys) = filterInr xs ++ filterInr ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨⟩ | a <;> simp [filterInr, ih]

@[simp]
theorem filterInr_map_inr {α : Type*} (ys : List α) :
    filterInr (ys.map Sum.inr) = ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [filterInr, ih]

@[simp]
theorem filterInr_replicate_inl {α : Type*} (m : ℕ) :
    filterInr (List.replicate m (Sum.inl () : Unit ⊕ α)) = [] := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, filterInr, ih]

theorem filterInrTyped_sem (A : Ty) (xs : List (tpSem (TapeSym A))) :
    (filterInrTyped A).sem () xs = filterInr xs := by
  simp only [filterInrTyped, TypedTerm.sem_lam, TypedTerm.sem_lrec, TypedTerm.sem_var0,
    TypedTerm.sem_nil, ctxSemSplit_cons_false, ctxSemSplit_empty]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [listIter_cons, ih]
    rcases x with ⟨⟩ | a <;> simp [filterInr]

/-- Unloading `(DiamondPool d ⊗ impl.S) ⊸ L(A)`: pops `q` `(d + 1)`-chunks, pops `r` remainder
items, unpacks the chunks via `chunkUnpackTyped`, appends the remainder, and filters blanks via
`filterInrTyped`. -/
noncomputable def unloadOutputUnary {d : ℕ} {A : Ty} (impl : BoundedStackImpl d (TapeSym A)) :
    TypedTerm [] (.arrow (.tensor (DiamondPool d) impl.S) (.list A)) :=
  let M := unitListPow d
  let S := impl.S
  let TS := TapeSym A
  let Tup := tuplePow (d + 1) TS
  TypedTerm.lam (.tensor (DiamondPool d) S) <|
    TypedTerm.letp (SplitBy.allLeft [Ty.tensor (DiamondPool d) S])
      (TypedTerm.var0 (.tensor (DiamondPool d) S) [])
      (TypedTerm.letp (.keepLeft (.keepRight .nil))
        (TypedTerm.var0 (DiamondPool d) [])
        (TypedTerm.letp (.keepRight (.keepLeft (.keepRight .nil)))
          (TypedTerm.var0 (.tensor (.list .unit) (.list .unit)) [])
          (TypedTerm.letp (.keepLeft (.keepRight (.keepLeft (.keepLeft .nil))))
            (TypedTerm.appClosed (popChunksUnary impl)
              (TypedTerm.pair (.keepRight (.keepLeft (.keepLeft .nil)))
                (TypedTerm.pair (.keepLeft (.keepRight .nil))
                  (TypedTerm.var0 M [])
                  (TypedTerm.var0 S []))
                (TypedTerm.var0 (.list .unit) [])))
            (TypedTerm.letp (.keepLeft (.keepRight (.keepLeft .nil)))
              (TypedTerm.appClosed (popRemUnary impl)
                (TypedTerm.pair (.keepLeft (.keepRight .nil))
                  (TypedTerm.var0 (.tensor M S) [])
                  (TypedTerm.var0 (.list .unit) [])))
              (TypedTerm.appClosed (filterInrTyped A)
                (TypedTerm.app (.keepLeft (.keepRight (.keepLeft .nil)))
                  (TypedTerm.appClosed (appendTyped TS)
                    (TypedTerm.appClosed (chunkUnpackTyped d TS)
                      (TypedTerm.pair (.keepRight (.keepLeft .nil))
                        (TypedTerm.var0 (.list Tup) [])
                        (TypedTerm.var0 M []))))
                  (TypedTerm.var0 (.list TS) [])))))))

theorem unloadOutputUnary_spec {d : ℕ} {A : Ty} {impl : BoundedStackImpl d (TapeSym A)}
    {Bq q : ℕ} {Vq : tpSem impl.S → Prop} {Iq : tpSem impl.S → List (tpSem (TapeSym A))}
    (hSpec : impl.SpecAt Bq q Vq Iq) (r : ℕ) (sOut : tpSem impl.S) (hvOut : Vq sOut)
    (ys : List (tpSem A)) (hiOut : Iq sOut = ys.map Sum.inr)
    (hLenLe : ys.length ≤ q * (d + 1) + r) :
    (unloadOutputUnary impl).sem ()
        ((mVal q d, (List.replicate q (), List.replicate r ())), sOut) = ys := by
  obtain ⟨s₁, chunks, hPopCh, hv₁, hChLen, hChFlat, hi₁⟩ := popChunksUnary_spec hSpec q sOut hvOut
  have hPopR := popRemUnary_spec hSpec r s₁ hv₁
  have hUnpack : (chunkUnpackTyped d (TapeSym A)).sem () (chunks, mVal q d) =
      (chunks.map tupleToList).flatten := by
    rw [← hChLen]
    exact chunkUnpackTyped_spec d (TapeSym A) chunks
  simp only [unloadOutputUnary, TypedTerm.sem_lam, TypedTerm.sem_letp, TypedTerm.sem_pair,
    TypedTerm.sem_var0, TypedTerm.sem_appClosed, TypedTerm.sem_app,
    ctxSemSplit_cons_false, ctxSemSplit_cons_true, ctxSemSplit_empty]
  rw [hPopCh, hPopR, hUnpack, append_sem, filterInrTyped_sem, hChFlat, hi₁, padPop_add_fst, hiOut,
    padPop_fst]
  simp only [List.length_map]
  rw [List.take_of_length_le (by simpa using hLenLe), filterInr_append, filterInr_map_inr,
    filterInr_replicate_inl, List.append_nil]

/-! ## Section 3: Polynomial Capacity Bounds & Headline Completeness Theorems -/

private noncomputable def scalePoly (k : ℕ) : Polynomial ℕ :=
  C (k + 2) * (X + 1)

private noncomputable def iterPoly (P : Polynomial ℕ) (k : ℕ) : Polynomial ℕ :=
  P.comp (scalePoly k)

private noncomputable def capPoly (P : Polynomial ℕ) (k : ℕ) : Polynomial ℕ :=
  scalePoly k + iterPoly P k + C 2

private theorem scalePoly_natDegree_le (k : ℕ) : (scalePoly k).natDegree ≤ 1 := by
  unfold scalePoly
  have hC : (C (k + 2) : Polynomial ℕ).natDegree ≤ 0 := (Polynomial.natDegree_C (k + 2)).le
  have hX1 : (X + 1 : Polynomial ℕ).natDegree ≤ 1 := by
    refine Polynomial.natDegree_add_le_of_degree_le Polynomial.natDegree_X_le ?_
    simp
  simpa using Polynomial.natDegree_mul_le_of_le hC hX1

private theorem capPoly_natDegree_le (P : Polynomial ℕ) (k : ℕ) (hdeg : P.natDegree ≤ k) :
    (capPoly P k).natDegree ≤ k + 1 := by
  have hScale : (scalePoly k).natDegree ≤ k + 1 :=
    (scalePoly_natDegree_le k).trans (by omega)
  have hIter : (iterPoly P k).natDegree ≤ k + 1 := by
    unfold iterPoly
    calc
      (P.comp (scalePoly k)).natDegree ≤ P.natDegree * (scalePoly k).natDegree :=
        Polynomial.natDegree_comp_le
      _ ≤ k * 1 := Nat.mul_le_mul hdeg (scalePoly_natDegree_le k)
      _ ≤ k + 1 := by omega
  unfold capPoly
  refine Polynomial.natDegree_add_le_of_degree_le ?_ (by simp)
  exact Polynomial.natDegree_add_le_of_degree_le hScale hIter

private theorem scalePoly_eval_gt (k n : ℕ) :
    max 1 n ≤ (scalePoly k).eval (n / (k + 2)) := by
  simp only [scalePoly, eval_mul, eval_C, eval_add, eval_X, eval_one]
  have hdm := Nat.div_add_mod n (k + 2)
  have hmod : n % (k + 2) < k + 2 := Nat.mod_lt n (by omega)
  have hmul : (k + 2) * (n / (k + 2) + 1) = (k + 2) * (n / (k + 2)) + (k + 2) := by ring
  omega

private theorem iterPoly_eval_ge (P : Polynomial ℕ) (k n : ℕ) :
    P.eval n ≤ (iterPoly P k).eval (n / (k + 2)) := by
  simp only [iterPoly, eval_comp]
  exact P.monotone_eval ((le_max_right 1 n).trans (scalePoly_eval_gt k n))

private theorem capPoly_eval_gt (P : Polynomial ℕ) (k n : ℕ) :
    max 1 n + (iterPoly P k).eval (n / (k + 2)) < (capPoly P k).eval (n / (k + 2)) := by
  have hSc := scalePoly_eval_gt k n
  simp only [capPoly, eval_add, eval_C]
  omega

/-- Transporting `Cslib.Turing.SingleTapeTM.PolyTimeComputable f` across any two pairs of
`Inhabited` and `Fintype` instances on `Symbol` (none of the machine, transition, or runtime fields
depend on those instances). -/
@[expose] def reindexPolyTimeComputable {Symbol : Type} (i₁ i₂ : Inhabited Symbol)
    (f₁ f₂ : Fintype Symbol) {f : List Symbol → List Symbol}
    (hf : @Cslib.Turing.SingleTapeTM.PolyTimeComputable Symbol i₁ f₁ f) :
    @Cslib.Turing.SingleTapeTM.PolyTimeComputable Symbol i₂ f₂ f :=
  let tc₁ := @Cslib.Turing.SingleTapeTM.PolyTimeComputable.toTimeComputable Symbol i₁ f₁ f hf
  let tm₁ := @Cslib.Turing.SingleTapeTM.TimeComputable.tm Symbol i₁ f₁ f tc₁
  let tm₂ : @Cslib.Turing.SingleTapeTM Symbol i₂ f₂ :=
    @Cslib.Turing.SingleTapeTM.mk Symbol i₂ f₂
      (@Cslib.Turing.SingleTapeTM.State Symbol i₁ f₁ tm₁)
      (@Cslib.Turing.SingleTapeTM.stateFintype Symbol i₁ f₁ tm₁)
      (@Cslib.Turing.SingleTapeTM.q₀ Symbol i₁ f₁ tm₁)
      (@Cslib.Turing.SingleTapeTM.tr Symbol i₁ f₁ tm₁)
  let mapCfg : @Cslib.Turing.SingleTapeTM.Cfg Symbol i₁ f₁ tm₁ →
      @Cslib.Turing.SingleTapeTM.Cfg Symbol i₂ f₂ tm₂ := fun c =>
    @Cslib.Turing.SingleTapeTM.Cfg.mk Symbol i₂ f₂ tm₂
      (@Cslib.Turing.SingleTapeTM.Cfg.state Symbol i₁ f₁ tm₁ c)
      (@Cslib.Turing.SingleTapeTM.Cfg.BiTape Symbol i₁ f₁ tm₁ c)
  let tc₂ : @Cslib.Turing.SingleTapeTM.TimeComputable Symbol i₂ f₂ f :=
    @Cslib.Turing.SingleTapeTM.TimeComputable.mk Symbol i₂ f₂ f
      tm₂
      (@Cslib.Turing.SingleTapeTM.TimeComputable.timeBound Symbol i₁ f₁ f tc₁)
      (fun a =>
        @Relation.RelatesWithinSteps.map _ _
          (@Cslib.Turing.SingleTapeTM.TransitionRelation Symbol i₁ f₁ tm₁)
          (@Cslib.Turing.SingleTapeTM.TransitionRelation Symbol i₂ f₂ tm₂)
          mapCfg
          (fun c₁ c₂ hstep => by
            cases c₁ with
            | mk st bt =>
              cases st with
              | none => cases hstep
              | some q =>
                let r := @Cslib.Turing.SingleTapeTM.tr Symbol i₁ f₁ tm₁ q bt.head
                change some (@Cslib.Turing.SingleTapeTM.Cfg.mk Symbol i₁ f₁ tm₁ r.2
                  ((bt.write r.1.symbol).optionMove r.1.movement)) = some c₂ at hstep
                cases hstep
                rfl)
          _ _ _
          (@Cslib.Turing.SingleTapeTM.TimeComputable.outputsFunInTime Symbol i₁ f₁ f tc₁ a))
  @Cslib.Turing.SingleTapeTM.PolyTimeComputable.mk Symbol i₂ f₂ f tc₂
    (@Cslib.Turing.SingleTapeTM.PolyTimeComputable.poly Symbol i₁ f₁ f hf)
    (@Cslib.Turing.SingleTapeTM.PolyTimeComputable.bounds Symbol i₁ f₁ f hf)

/-- `P`-time tape computability (`sections/completeness.tex:243, 260`): `f : ⟦A⟧^* → ⟦1 + A⟧^*` is
computable in time bounded by `P : Polynomial ℕ` by a deterministic single-tape Turing machine
(`Cslib.Turing.SingleTapeTM (tpSem A)`) if for every input `x : List (tpSem A)`, the machine halts
within `P.eval x.length` steps at a configuration whose output tape equals `f x`. -/
def PTimeTapeComputable {A : Ty} (hA : DiamFree A) (P : Polynomial ℕ)
    (f : List (tpSem A) → List (tpSem (.sum .unit A))) : Prop :=
  ∃ tm : @Cslib.Turing.SingleTapeTM (tpSem A) hA.inhabitedTpSem hA.fintypeTpSem,
    ∀ x : List (tpSem A),
      ∃ tHalt : Cslib.Turing.BiTape (tpSem A),
        Relation.RelatesWithinSteps
          (@Cslib.Turing.SingleTapeTM.TransitionRelation (tpSem A)
            hA.inhabitedTpSem hA.fintypeTpSem tm)
          (@Cslib.Turing.SingleTapeTM.initCfg (tpSem A)
            hA.inhabitedTpSem hA.fintypeTpSem tm x)
          (@Cslib.Turing.SingleTapeTM.Cfg.mk (tpSem A)
            hA.inhabitedTpSem hA.fintypeTpSem tm none tHalt)
          (P.eval x.length) ∧
        biTapeOutput tHalt = f x

/-- Every `Cslib.Turing.SingleTapeTM.PolyTimeComputable f₀` with bounding polynomial `hf₀.poly`
induces `PTimeTapeComputable hA hf₀.poly (fun x => (f₀ x).map Sum.inr)`. -/
theorem polyTimeComputable_toPTimeTapeComputable {A : Ty} (hA : DiamFree A)
    [iA : Inhabited (tpSem A)] [fA : Fintype (tpSem A)]
    {f₀ : List (tpSem A) → List (tpSem A)}
    (hf₀ : Cslib.Turing.SingleTapeTM.PolyTimeComputable f₀) :
    PTimeTapeComputable hA hf₀.poly (fun x => (f₀ x).map Sum.inr) := by
  let hf' := reindexPolyTimeComputable iA hA.inhabitedTpSem fA hA.fintypeTpSem hf₀
  let _ : Inhabited (tpSem A) := hA.inhabitedTpSem
  let _ : Fintype (tpSem A) := hA.fintypeTpSem
  refine ⟨hf'.tm, fun x => ⟨Cslib.Turing.BiTape.mk₁ (f₀ x), ?_, biTapeOutput_mk₁ (f₀ x)⟩⟩
  exact Relation.RelatesWithinSteps.mono (hf'.bounds x.length) (hf'.outputsFunInTime x)

/-- Theorem 3.13 (`sections/completeness.tex:258-263`):
**Polynomial-Time Completeness (General Stack-Output Form).**
Let `A` be a diamond-free `LFPL` type and `P : Polynomial ℕ` be a polynomial of degree `≤ k`. For
every `P`-time computable function `f : ⟦A⟧^* → ⟦1 + A⟧^*`, there exist a `(k + 1)`-stack
implementation `impl` with element type `1 + A`, a capacity bound `B : ℕ → ℕ`, validity predicates
`Vn` and item functions `In : ⟦impl.S⟧ → ⟦1 + A⟧^*` witnessing `impl.SpecAt (B n) n (Vn n) (In n)`
for all `n` (hence `impl.IsCorrect B`), and a closed term `M : L(A) ⊸ impl.S` such that for every
`x ∈ ⟦A⟧^*`, `Vn |x| (⟦M⟧(·) x)` holds and `f x = In |x| (⟦M⟧(·) x)`. -/
theorem completeness_general {A : Ty} (hA : DiamFree A) (P : Polynomial ℕ) (k : ℕ)
    (hdeg : P.natDegree ≤ k)
    (f : List (tpSem A) → List (tpSem (.sum .unit A)))
    (hf : PTimeTapeComputable hA P f) :
    ∃ (impl : BoundedStackImpl (k + 1) (.sum .unit A))
      (B : ℕ → ℕ)
      (Vn : ℕ → tpSem impl.S → Prop)
      (In : ℕ → tpSem impl.S → List (tpSem (.sum .unit A)))
      (_hSpec : ∀ n, impl.SpecAt (B n) n (Vn n) (In n))
      (M : Term)
      (hM : HasType [] M (.arrow (.list A) impl.S)),
      impl.IsCorrect B ∧
      ∀ x : List (tpSem A),
        Vn x.length (termSem hM () x) ∧ f x = In x.length (termSem hM () x) := by
  let _ : Inhabited (tpSem A) := hA.inhabitedTpSem
  let _ : Fintype (tpSem A) := hA.fintypeTpSem
  obtain ⟨tm, htm⟩ := hf
  obtain ⟨implRaw, hRawCorr⟩ :=
    stack_polynomial_of_natDegree_le (TapeSym A) (capPoly P k) (k + 1)
      (capPoly_natDegree_le P k hdeg)
  let Vraw : ℕ → tpSem implRaw.S → Prop := fun q => Classical.choose (hRawCorr q)
  let Iraw : ℕ → tpSem implRaw.S → List (tpSem (TapeSym A)) :=
    fun q => Classical.choose (Classical.choose_spec (hRawCorr q))
  have hRawSpec : ∀ q, implRaw.SpecAt ((capPoly P k).eval q) q (Vraw q) (Iraw q) :=
    fun q => Classical.choose_spec (Classical.choose_spec (hRawCorr q))
  let implScaled : BoundedStackImpl (k + 1) (TapeSym A) := scaleStack (k + 1) implRaw
  let B : ℕ → ℕ := fun n => (capPoly P k).eval (n / (k + 2))
  let Vn : ℕ → tpSem implScaled.S → Prop := fun n => Vraw (n / (k + 2))
  let In : ℕ → tpSem implScaled.S → List (tpSem (TapeSym A)) := fun n => Iraw (n / (k + 2))
  have hScaledSpec : ∀ n, implScaled.SpecAt (B n) n (Vn n) (In n) :=
    fun n => scaleStack_specAt (k + 1) n (hRawSpec (n / (k + 2)))
  let coreT := simCoreTyped hA implRaw tm (iterPoly P k)
  let dropPoolT : TypedTerm [] (.arrow (.tensor (DiamondPool (k + 1)) implRaw.S) implRaw.S) :=
    TypedTerm.lam (.tensor (DiamondPool (k + 1)) implRaw.S) <|
      TypedTerm.letp (SplitBy.allLeft [Ty.tensor (DiamondPool (k + 1)) implRaw.S])
        (TypedTerm.var0 (.tensor (DiamondPool (k + 1)) implRaw.S) [])
        (TypedTerm.dropHead (DiamondPool (k + 1)) (TypedTerm.var0 implRaw.S []))
  let mTyped : TypedTerm [] (.arrow (.list A) implScaled.S) := compTyped dropPoolT coreT
  refine ⟨implScaled, B, Vn, In, hScaledSpec, mTyped.term, mTyped.hasType,
    fun n => ⟨Vn n, In n, hScaledSpec n⟩, fun x => ?_⟩
  rw [TypedTerm.termSem_eq]
  obtain ⟨tHalt, hRel, hOutEq⟩ := htm x
  have hStepsLe : P.eval x.length ≤ (iterPoly P k).eval (x.length / (k + 2)) :=
    iterPoly_eval_ge P k x.length
  obtain ⟨sOut, hSim, hvOut, hiOut⟩ :=
    simCoreTyped_spec hA tm (iterPoly P k) x (hRawSpec (x.length / (k + 2)))
      (capPoly_eval_gt P k x.length) hRel hStepsLe
  have hEvalM : mTyped.sem () x = sOut := by
    dsimp only [mTyped, coreT]
    rw [compTyped_sem, hSim]
    simp [dropPoolT]
  rw [hEvalM]
  refine ⟨hvOut, ?_⟩
  dsimp only [In]
  rw [← hOutEq, hiOut]

/-- Specialization of Theorem 3.13 (`completeness_general`) directly to
`Cslib.Turing.SingleTapeTM.PolyTimeComputable f`. -/
theorem completeness_general_polyTime {A : Ty} (hA : DiamFree A)
    [Inhabited (tpSem A)] [Fintype (tpSem A)]
    (f : List (tpSem A) → List (tpSem A))
    (hf : Cslib.Turing.SingleTapeTM.PolyTimeComputable f) :
    ∃ (impl : BoundedStackImpl (hf.poly.natDegree + 1) (.sum .unit A))
      (B : ℕ → ℕ)
      (Vn : ℕ → tpSem impl.S → Prop)
      (In : ℕ → tpSem impl.S → List (tpSem (.sum .unit A)))
      (_hSpec : ∀ n, impl.SpecAt (B n) n (Vn n) (In n))
      (M : Term)
      (hM : HasType [] M (.arrow (.list A) impl.S)),
      impl.IsCorrect B ∧
      ∀ x : List (tpSem A),
        Vn x.length (termSem hM () x) ∧
        (f x).map Sum.inr = In x.length (termSem hM () x) :=
  completeness_general hA hf.poly hf.poly.natDegree le_rfl (fun x => (f x).map Sum.inr)
    (polyTimeComputable_toPTimeTapeComputable hA hf)

/-- Theorem 3.1 (`sections/completeness.tex:13-16`):
**Size-Restricted Polynomial-Time Completeness.**
Suppose `DiamFree A`. Then for every polynomial-time computable function `f : ⟦A⟧^* → ⟦A⟧^*`
(`Cslib.Turing.SingleTapeTM.PolyTimeComputable f`) such that `|f(x)| ≤ |x|` for all `x ∈ ⟦A⟧^*`,
there exists a closed `LFPL` term `M : L(A) ⊸ L(A)` such that `⟦M⟧(·) = f`. -/
theorem completeness_concrete {A : Ty} (hA : DiamFree A)
    (f : List (tpSem A) → List (tpSem A))
    (hf : @Cslib.Turing.SingleTapeTM.PolyTimeComputable (tpSem A)
      hA.inhabitedTpSem hA.fintypeTpSem f)
    (hsize : ∀ x : List (tpSem A), (f x).length ≤ x.length) :
    ∃ (M : Term) (hM : HasType [] M (.arrow (.list A) (.list A))),
      termSem hM () = f := by
  let _ : Inhabited (tpSem A) := hA.inhabitedTpSem
  let _ : Fintype (tpSem A) := hA.fintypeTpSem
  let P := hf.poly
  let k := P.natDegree
  obtain ⟨implRaw, hRawCorr⟩ :=
    stack_polynomial_of_natDegree_le (TapeSym A) (capPoly P k) (k + 1)
      (capPoly_natDegree_le P k le_rfl)
  let Vraw : ℕ → tpSem implRaw.S → Prop := fun q => Classical.choose (hRawCorr q)
  let Iraw : ℕ → tpSem implRaw.S → List (tpSem (TapeSym A)) :=
    fun q => Classical.choose (Classical.choose_spec (hRawCorr q))
  have hRawSpec : ∀ q, implRaw.SpecAt ((capPoly P k).eval q) q (Vraw q) (Iraw q) :=
    fun q => Classical.choose_spec (Classical.choose_spec (hRawCorr q))
  let coreT := simCoreTyped hA implRaw hf.tm (iterPoly P k)
  let fullT : TypedTerm [] (.arrow (.list A) (.list A)) :=
    compTyped (unloadOutputUnary implRaw) coreT
  refine ⟨fullT.term, fullT.hasType, ?_⟩
  rw [TypedTerm.termSem_eq]
  funext x
  have hRel : Relation.RelatesWithinSteps hf.tm.TransitionRelation
      (hf.tm.initCfg x) ⟨none, Cslib.Turing.BiTape.mk₁ (f x)⟩ (P.eval x.length) :=
    Relation.RelatesWithinSteps.mono (hf.bounds x.length) (hf.outputsFunInTime x)
  have hStepsLe : P.eval x.length ≤ (iterPoly P k).eval (x.length / (k + 2)) :=
    iterPoly_eval_ge P k x.length
  obtain ⟨sOut, hSim, hvOut, hiOut⟩ :=
    simCoreTyped_spec hA hf.tm (iterPoly P k) x (hRawSpec (x.length / (k + 2)))
      (capPoly_eval_gt P k x.length) hRel hStepsLe
  rw [biTapeOutput_mk₁] at hiOut
  have hLenQR : (f x).length ≤ (x.length / (k + 2)) * (k + 2) + x.length % (k + 2) := by
    have hdm := Nat.div_add_mod' x.length (k + 2)
    have hx := hsize x
    omega
  simp only [fullT, compTyped_sem]
  rw [hSim]
  exact unloadOutputUnary_spec (hRawSpec (x.length / (k + 2))) (x.length % (k + 2))
    sOut hvOut (f x) hiOut hLenQR

/-- Convenience wrapper for `completeness_concrete` accepting arbitrary ambient `Inhabited` and
`Fintype` instances on `tpSem A`. -/
theorem completeness_concrete_of_polyTime {A : Ty} (hA : DiamFree A)
    [iA : Inhabited (tpSem A)] [fA : Fintype (tpSem A)]
    (f : List (tpSem A) → List (tpSem A))
    (hf : Cslib.Turing.SingleTapeTM.PolyTimeComputable f)
    (hsize : ∀ x : List (tpSem A), (f x).length ≤ x.length) :
    ∃ (M : Term) (hM : HasType [] M (.arrow (.list A) (.list A))),
      termSem hM () = f :=
  completeness_concrete hA f
    (reindexPolyTimeComputable iA hA.inhabitedTpSem fA hA.fintypeTpSem hf) hsize

/-! ## Section 4: Non-Vacuity Witness on Binary Lists -/

/-- Binary bit negation on `tpSem (.sum .unit .unit) = Unit ⊕ Unit`. -/
private def flipBit : Unit ⊕ Unit → Unit ⊕ Unit
  | Sum.inl () => Sum.inr ()
  | Sum.inr () => Sum.inl ()

/-- Non-identity length-preserving function flipping the leading bit of a binary string. -/
def flipHeadBits : List (Unit ⊕ Unit) → List (Unit ⊕ Unit)
  | [] => []
  | b :: bs => flipBit b :: bs

/-- Explicit 1-step `SingleTapeTM` computing `flipHeadBits` over the 2-element binary alphabet. -/
private def flipHeadTM : Cslib.Turing.SingleTapeTM (Unit ⊕ Unit) where
  State := PUnit
  q₀ := PUnit.unit
  tr _ sym :=
    match sym with
    | none => (⟨none, none⟩, none)
    | some b => (⟨some (flipBit b), none⟩, none)

/-- `flipHeadBits` is polynomial-time computable
(`Cslib.Turing.SingleTapeTM.PolyTimeComputable`). -/
noncomputable def flipHeadBits_polyTime :
    Cslib.Turing.SingleTapeTM.PolyTimeComputable flipHeadBits where
  tm := flipHeadTM
  timeBound _ := 1
  outputsFunInTime xs := by
    refine ⟨1, le_rfl, Relation.RelatesInSteps.single ?_⟩
    cases xs <;> rfl
  poly := 1
  bounds _ := by simp

/-- Joint non-vacuity witness for `completeness_concrete`: synthesizes a closed `LFPL` program
`M : L(1 + 1) ⊸ L(1 + 1)` from `flipHeadBits_polyTime` and evaluates it on the 3-bit input
`[0, 1, 0]` to `[1, 1, 0]`. -/
theorem completeness_concrete_nonvacuous :
    ∃ (M : Term)
      (hM : HasType [] M (.arrow (.list (.sum .unit .unit)) (.list (.sum .unit .unit)))),
      termSem hM () [Sum.inl (), Sum.inr (), Sum.inl ()] =
        [Sum.inr (), Sum.inr (), Sum.inl ()] := by
  have hDF : DiamFree (.sum .unit .unit) := .sum .unit .unit
  have hSize : ∀ xs : List (Unit ⊕ Unit), (flipHeadBits xs).length ≤ xs.length := by
    intro xs
    cases xs <;> simp [flipHeadBits]
  obtain ⟨M, hM, hSem⟩ :=
    completeness_concrete_of_polyTime hDF flipHeadBits flipHeadBits_polyTime hSize
  refine ⟨M, hM, ?_⟩
  rw [hSem]
  rfl

end LFPL

end Papers.arxiv_2605_12893
