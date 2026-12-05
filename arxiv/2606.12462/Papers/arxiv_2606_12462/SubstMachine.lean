module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Coquand, "Auto formalisation of
   Chaitin and of the surprise incompleteness Theorem", arXiv:2606.12462,
   https://arxiv.org/abs/2606.12462. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12462.WellFormed

/-!
# Strict Two-Stack Substitution Machine and Compositional Run Builders

Defines the strict two-stack substitution transition `substStepComb`, proves single-step framing
`dSubstStepFrame` via `dAppendAssoc`, and constructs compositional run derivations
`dSubstRunZero`..`dSubstRunImp` for every `Term` and `Formula` constructor inside `T`.

## Main definitions

- `subCmd*`, `substInitState`, `substDoneState`
- `substStepComb`, `substFrameComb`

## Main results

- `dSubstStepErr`, `dSubstStepEmpty`, `dSubstStepFrame`
- `dSubstRunZero`, `dSubstRunVarEq`, `dSubstRunVarNe`, `dSubstRunSucc`, `dSubstRunPair`,
  `dSubstRunApp`, `dSubstRunEq`, `dSubstRunNeg`, `dSubstRunImp`
-/

public section

namespace Papers.arxiv_2606_12462

/-! ### Section 1: Substitution Stack Commands and Strict Transition -/

/-- Work-stack command: substitute in term code `ct`. -/
@[expose] public def subCmdTerm (ct : Term) : Term := tagTerm 0 ct
/-- Work-stack command: substitute in formula code `cA`. -/
@[expose] public def subCmdForm (cA : Term) : Term := tagTerm 1 cA
/-- Work-stack command: pop `r`, push `codeTermSuccTerm r`. -/
@[expose] public def subCmdMkSucc : Term := tagTerm 2 .zero
/-- Work-stack command: pop `r₂, r₁`, push `codeTermPairTerm r₁ r₂`. -/
@[expose] public def subCmdMkPair : Term := tagTerm 3 .zero
/-- Work-stack command: pop `r`, push `codeTermAppTerm cf r`. -/
@[expose] public def subCmdMkApp (cf : Term) : Term := tagTerm 4 cf
/-- Work-stack command: pop `r₂, r₁`, push `codeFormEqTerm r₁ r₂`. -/
@[expose] public def subCmdMkEq : Term := tagTerm 5 .zero
/-- Work-stack command: pop `r`, push `codeFormNegTerm r`. -/
@[expose] public def subCmdMkNeg : Term := tagTerm 6 .zero
/-- Work-stack command: pop `r₂, r₁`, push `codeFormImpTerm r₁ r₂`. -/
@[expose] public def subCmdMkImp : Term := tagTerm 7 .zero

/-- Initial substitution machine state for a single command `cmd` with binding `v ↦ u`. -/
@[expose]
public def substInitState (v u cmd : Term) : Term :=
  .succ (.pair (.pair v u) (.pair (consTerm cmd .zero) .zero))

/-- Terminal substitution machine state with empty work stack and single result `res`. -/
@[expose]
public def substDoneState (v u res : Term) : Term :=
  .succ (.pair (.pair v u) (.pair .zero (consTerm res .zero)))

/-- Term-command expansion `substTermActComb ⟨⟨v, u⟩, ct⟩`: returns `O` on error or
`s ⟨deltaW, deltaV⟩` (mode-0 pushes onto work and value stacks). -/
public def substTermActComb : Fun :=
  let v : Term := .app .left (.var 0)
  let u : Term := .app .right (.var 0)
  let tag : Term := .app headComb (.var 1)
  let body : Term := .app tailComb (.var 1)
  abstract2 (.app ifZeroComb (.pair
    (.pair .zero
      (.app ifZeroComb (.pair
        (.pair (.succ (.pair .zero (consTerm codeTermZeroTerm .zero)))
          (.app ifZeroComb (.pair
            (.pair (.succ (.pair .zero
              (consTerm (.app ifZeroComb (.pair (.pair u (.var 1)) (.app eq0Comb (.pair body v))))
                .zero)))
              (.app ifZeroComb (.pair
                (.pair (.succ (.pair (consTerm (subCmdTerm body) (consTerm subCmdMkSucc .zero))
                  .zero))
                  (.app ifZeroComb (.pair
                    (.pair (.succ (.pair
                      (consTerm (subCmdTerm (.app .left body))
                        (consTerm (subCmdTerm (.app .right body)) (consTerm subCmdMkPair .zero)))
                      .zero))
                      (.app ifZeroComb (.pair
                        (.pair (.succ (.pair
                          (consTerm (subCmdTerm (.app .right body))
                            (consTerm (subCmdMkApp (.app .left body)) .zero))
                          .zero))
                          .zero)
                        (.app eq0Comb (.pair tag (numeral 4))))))
                    (.app eq0Comb (.pair tag (numeral 3))))))
                (.app eq0Comb (.pair tag (numeral 2))))))
            (.app eq0Comb (.pair tag (numeral 1))))))
        tag)))
    (.var 1)))

/-- Formula-command expansion `substFormActComb · cA`: returns `O` on error or `s ⟨deltaW, O⟩`. -/
public def substFormActComb : Fun :=
  let tag : Term := .app headComb (.var 0)
  let body : Term := .app tailComb (.var 0)
  abstract (.app ifZeroComb (.pair
    (.pair .zero
      (.app ifZeroComb (.pair
        (.pair (.succ (.pair
          (consTerm (subCmdTerm (.app .left body))
            (consTerm (subCmdTerm (.app .right body)) (consTerm subCmdMkEq .zero)))
          .zero))
          (.app ifZeroComb (.pair
            (.pair (.succ (.pair (consTerm (subCmdForm body) (consTerm subCmdMkNeg .zero)) .zero))
              (.app ifZeroComb (.pair
                (.pair (.succ (.pair
                  (consTerm (subCmdForm (.app .left body))
                    (consTerm (subCmdForm (.app .right body)) (consTerm subCmdMkImp .zero)))
                  .zero))
                  .zero)
                (.app eq0Comb (.pair tag (numeral 4))))))
            (.app eq0Comb (.pair tag (numeral 3))))))
        (.app eq0Comb (.pair tag (numeral 2))))))
    (.var 0)))

/-- Mode-classified command decoder `substActionComb ⟨⟨v, u⟩, cmd⟩`: returns `O` on error or
`s ⟨mode, payload⟩`, where `mode = 0` pushes `⟨deltaW, deltaV⟩`, `mode = 1` pops 1 value and
applies unary builder `payload`, and `mode =
  2` pops 2 values and applies binary builder `payload`. -/
public def substActionComb : Fun :=
  let ctag : Term := .app headComb (.var 1)
  let cbody : Term := .app tailComb (.var 1)
  let m0Term : Term := .app substTermActComb (.pair (.var 0) cbody)
  let m0Form : Term := .app substFormActComb cbody
  abstract2 (.app ifZeroComb (.pair
    (.pair .zero
      (.app ifZeroComb (.pair
        (.pair (.app ifZeroComb (.pair (.pair .zero (.succ (.pair .zero (.app predComb m0Term))))
          m0Term))
          (.app ifZeroComb (.pair
            (.pair (.app ifZeroComb (.pair
              (.pair .zero (.succ (.pair .zero (.app predComb m0Form)))) m0Form))
              (.app ifZeroComb (.pair
                (.pair (.succ (.pair (numeral 1) (.pair .zero .zero)))
                  (.app ifZeroComb (.pair
                    (.pair (.succ (.pair (numeral 2) .zero))
                      (.app ifZeroComb (.pair
                        (.pair (.succ (.pair (numeral 1) (.pair (numeral 2) cbody)))
                          (.app ifZeroComb (.pair
                            (.pair (.succ (.pair (numeral 2) (numeral 1)))
                              (.app ifZeroComb (.pair
                                (.pair (.succ (.pair (numeral 1) (.pair (numeral 1) .zero)))
                                  (.app ifZeroComb (.pair
                                    (.pair (.succ (.pair (numeral 2) (numeral 2))) .zero)
                                    (.app eq0Comb (.pair ctag (numeral 7))))))
                                (.app eq0Comb (.pair ctag (numeral 6))))))
                            (.app eq0Comb (.pair ctag (numeral 5))))))
                        (.app eq0Comb (.pair ctag (numeral 4))))))
                    (.app eq0Comb (.pair ctag (numeral 3))))))
                (.app eq0Comb (.pair ctag (numeral 2))))))
            (.app eq0Comb (.pair ctag (numeral 1))))))
        ctag)))
    (.var 1)))

/-- Unary AST builder for mode-1 substitution commands `substApply1Comb ⟨payload, r⟩`. -/
public def substApply1Comb : Fun :=
  let k : Term := .app .left (.var 0)
  let extra : Term := .app .right (.var 0)
  abstract2 (.app ifZeroComb (.pair
    (.pair (codeTermSuccTerm (.var 1))
      (.app ifZeroComb (.pair
        (.pair (codeFormNegTerm (.var 1)) (codeTermAppTerm extra (.var 1)))
        (.app eq0Comb (.pair k (numeral 1))))))
    k))

/-- Binary AST builder for mode-2 substitution commands `substApply2Comb ⟨k, ⟨r₁, r₂⟩⟩`. -/
public def substApply2Comb : Fun :=
  let r₁ : Term := .app .left (.var 1)
  let r₂ : Term := .app .right (.var 1)
  abstract2 (.app ifZeroComb (.pair
    (.pair (codeTermPairTerm r₁ r₂)
      (.app ifZeroComb (.pair
        (.pair (codeFormEqTerm r₁ r₂) (codeFormImpTerm r₁ r₂))
        (.app eq0Comb (.pair (.var 0) (numeral 1))))))
    (.var 0)))

/-- Strict one-step transition of the substitution stack machine `substStepComb`. -/
public def substStepComb : Fun :=
  let inner : Term := .app predComb (.var 0)
  let env : Term := .app .left inner
  let stacks : Term := .app .right inner
  let w : Term := .app .left stacks
  let vs : Term := .app .right stacks
  let cmd : Term := .app headComb w
  let rest : Term := .app tailComb w
  let act : Term := .app substActionComb (.pair env cmd)
  let mode : Term := .app .left (.app predComb act)
  let pay : Term := .app .right (.app predComb act)
  let mode0 : Term :=
    .succ (.pair env (.pair (.app appendComb (.pair (.app .left pay) rest))
      (.app appendComb (.pair (.app .right pay) vs))))
  let mode1 : Term :=
    .app ifZeroComb (.pair
      (.pair .zero (.succ (.pair env (.pair rest
        (consTerm (.app substApply1Comb (.pair pay (.app headComb vs))) (.app tailComb vs))))))
      vs)
  let vs1 : Term := .app tailComb vs
  let mode2 : Term :=
    .app ifZeroComb (.pair
      (.pair .zero (.app ifZeroComb (.pair
        (.pair .zero (.succ (.pair env (.pair rest
          (consTerm (.app substApply2Comb
            (.pair pay (.pair (.app headComb vs1) (.app headComb vs))))
            (.app tailComb vs1))))))
        vs1)))
      vs)
  abstract (.app ifZeroComb (.pair
    (.pair .zero (.app ifZeroComb (.pair
      (.pair .zero (.app ifZeroComb (.pair
        (.pair .zero (.app ifZeroComb (.pair
          (.pair mode0 (.app ifZeroComb (.pair (.pair mode1 mode2)
            (.app eq0Comb (.pair mode (numeral 1))))))
          mode)))
        act)))
      w)))
    (.var 0)))

/-- `substStepComb · O = O` in `T`. -/
public def dSubstStepErr : Deriv (.eq (.app substStepComb .zero) .zero) :=
  dEqTrans (dAbstract _ rfl .zero) (dIfZeroZero _ _)

/-- `substStepComb` fails strictly when the work stack is empty (`w = O`). -/
public def dSubstStepEmpty (env vs : Term) :
    Deriv (.eq (.app substStepComb (.succ (.pair env (.pair .zero vs)))) .zero) := by
  let st := Term.succ (.pair env (.pair .zero vs))
  have hw : Deriv (.eq (.app .left (.app .right (.app predComb st))) .zero) :=
    dEqTrans3 (dCongApp .left (dCongApp .right (dPredSucc _)))
      (dCongApp .left (.axRightPair env _)) (.axLeftPair .zero vs)
  exact dEqTrans4 (dAbstract _ rfl st) (dIfZeroSucc _ _ _)
    (dCongApp ifZeroComb (dCongPair (.axRefl _) hw)) (dIfZeroZero _ _)

/-- Two-stack framing combinator `substFrameComb ⟨st, ⟨wCtx, vCtx⟩⟩`. -/
public def substFrameComb : Fun :=
  let inner : Term := .app predComb (.var 0)
  let env : Term := .app .left inner
  let stacks : Term := .app .right inner
  let w : Term := .app .left stacks
  let vs : Term := .app .right stacks
  let wCtx : Term := .app .left (.var 1)
  let vCtx : Term := .app .right (.var 1)
  abstract2 (.app ifZeroComb (.pair
    (.pair .zero (.succ (.pair env (.pair (.app appendComb (.pair w wCtx))
      (.app appendComb (.pair vs vCtx))))))
    (.var 0)))

/-- `substFrameComb ⟨s ⟨env, ⟨w, vs⟩⟩, ⟨wCtx, vCtx⟩⟩` unfolds cleanly in `T`. -/
public def dSubstFrameState (env w vs wCtx vCtx : Term) :
    Deriv (.eq (.app substFrameComb (.pair (.succ (.pair env (.pair w vs))) (.pair wCtx vCtx)))
      (.succ (.pair env (.pair (.app appendComb (.pair w wCtx))
        (.app appendComb (.pair vs vCtx)))))) := by
  let st := Term.succ (.pair env (.pair w vs))
  have hIn : Deriv (.eq (.app predComb st) (.pair env (.pair w vs))) := dPredSucc _
  have hEnv : Deriv (.eq (.app .left (.app predComb st)) env) :=
    dEqTrans (dCongApp .left hIn) (.axLeftPair env _)
  have hStk : Deriv (.eq (.app .right (.app predComb st)) (.pair w vs)) :=
    dEqTrans (dCongApp .right hIn) (.axRightPair env _)
  have hW : Deriv (.eq (.app .left (.app .right (.app predComb st))) w) :=
    dEqTrans (dCongApp .left hStk) (.axLeftPair w vs)
  have hVs : Deriv (.eq (.app .right (.app .right (.app predComb st))) vs) :=
    dEqTrans (dCongApp .right hStk) (.axRightPair w vs)
  exact dEqTrans3 (dAbstract2 _ rfl st (.pair wCtx vCtx)) (dIfZeroSucc _ _ _)
    (dCongSucc (dCongPair hEnv (dCongPair
      (dCongApp appendComb (dCongPair hW (.axLeftPair wCtx vCtx)))
      (dCongApp appendComb (dCongPair hVs (.axRightPair wCtx vCtx))))))

private def dSubstStepMode0 {Γ : List Formula} (env cmd rest vs deltaW deltaV : Term)
    (hAct : DerivCtx Γ (.eq (.app substActionComb (.pair env cmd))
      (.succ (.pair .zero (.pair deltaW deltaV))))) :
    DerivCtx Γ (.eq (.app substStepComb (.succ (.pair env (.pair (consTerm cmd rest) vs))))
      (.succ (.pair env (.pair (.app appendComb (.pair deltaW rest))
        (.app appendComb (.pair deltaV vs)))))) := by
  let st := Term.succ (.pair env (.pair (consTerm cmd rest) vs))
  have hIn : Deriv (.eq (.app predComb st) (.pair env (.pair (consTerm cmd rest) vs))) :=
    dPredSucc _
  have hEnv : Deriv (.eq (.app .left (.app predComb st)) env) :=
    dEqTrans (dCongApp .left hIn) (.axLeftPair env _)
  have hStk : Deriv (.eq (.app .right (.app predComb st)) (.pair (consTerm cmd rest) vs)) :=
    dEqTrans (dCongApp .right hIn) (.axRightPair env _)
  have hW : Deriv (.eq (.app .left (.app .right (.app predComb st))) (consTerm cmd rest)) :=
    dEqTrans (dCongApp .left hStk) (.axLeftPair _ vs)
  have hVs : Deriv (.eq (.app .right (.app .right (.app predComb st))) vs) :=
    dEqTrans (dCongApp .right hStk) (.axRightPair _ vs)
  have hCmd : Deriv (.eq (.app headComb (.app .left (.app .right (.app predComb st)))) cmd) :=
    dEqTrans (dCongApp headComb hW) (dHeadCons cmd rest)
  have hRest : Deriv (.eq (.app tailComb (.app .left (.app .right (.app predComb st)))) rest) :=
    dEqTrans (dCongApp tailComb hW) (dTailCons cmd rest)
  have hAct' : DerivCtx Γ (.eq (.app substActionComb
      (.pair (.app .left (.app predComb st))
        (.app headComb (.app .left (.app .right (.app predComb st))))))
      (.succ (.pair .zero (.pair deltaW deltaV)))) :=
    DerivCtx.eqTrans (DerivCtx.congApp substActionComb
      (DerivCtx.congPair (.ofDeriv hEnv) (.ofDeriv hCmd))) hAct
  have hPredAct : DerivCtx Γ (.eq (.app predComb (.app substActionComb
      (.pair (.app .left (.app predComb st))
        (.app headComb (.app .left (.app .right (.app predComb st)))))))
      (.pair .zero (.pair deltaW deltaV))) :=
    DerivCtx.eqTrans (DerivCtx.congApp predComb hAct') (.ofDeriv (dPredSucc _))
  have hMode : DerivCtx Γ (.eq (.app .left (.app predComb (.app substActionComb
      (.pair (.app .left (.app predComb st))
        (.app headComb (.app .left (.app .right (.app predComb st)))))))) .zero) :=
    DerivCtx.eqTrans (DerivCtx.congApp .left hPredAct) (.ofDeriv (.axLeftPair .zero _))
  have hPay : DerivCtx Γ (.eq (.app .right (.app predComb (.app substActionComb
      (.pair (.app .left (.app predComb st))
        (.app headComb (.app .left (.app .right (.app predComb st))))))))
      (.pair deltaW deltaV)) :=
    DerivCtx.eqTrans (DerivCtx.congApp .right hPredAct) (.ofDeriv (.axRightPair .zero _))
  exact DerivCtx.eqTrans4 (.ofDeriv (dAbstract _ rfl st)) (.ofDeriv (dIfZeroSucc _ _ _))
    (DerivCtx.eqTrans4
      (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) (.ofDeriv hW)))
      (.ofDeriv (dIfZeroSucc _ _ _))
      (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hAct'))
      (.ofDeriv (dIfZeroSucc _ _ _)))
    (DerivCtx.eqTrans3
      (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hMode))
      (.ofDeriv (dIfZeroZero _ _))
      (DerivCtx.congSucc (DerivCtx.congPair (.ofDeriv hEnv) (DerivCtx.congPair
        (DerivCtx.congApp appendComb (DerivCtx.congPair
          (DerivCtx.eqTrans (DerivCtx.congApp .left hPay) (.ofDeriv (.axLeftPair deltaW deltaV)))
          (.ofDeriv hRest)))
        (DerivCtx.congApp appendComb (DerivCtx.congPair
          (DerivCtx.eqTrans (DerivCtx.congApp .right hPay) (.ofDeriv (.axRightPair deltaW deltaV)))
          (.ofDeriv hVs)))))))

private def dSubstStepMode1 {Γ : List Formula} (env cmd rest r vs' pay : Term)
    (hAct : DerivCtx Γ (.eq (.app substActionComb (.pair env cmd))
      (.succ (.pair (numeral 1) pay)))) :
    DerivCtx Γ (.eq (.app substStepComb
        (.succ (.pair env (.pair (consTerm cmd rest) (consTerm r vs')))))
      (.succ (.pair env (.pair rest (consTerm (.app substApply1Comb (.pair pay r)) vs'))))) := by
  let vs := consTerm r vs'
  let st := Term.succ (.pair env (.pair (consTerm cmd rest) vs))
  have hIn : Deriv (.eq (.app predComb st) (.pair env (.pair (consTerm cmd rest) vs))) :=
    dPredSucc _
  have hEnv : Deriv (.eq (.app .left (.app predComb st)) env) :=
    dEqTrans (dCongApp .left hIn) (.axLeftPair env _)
  have hStk : Deriv (.eq (.app .right (.app predComb st)) (.pair (consTerm cmd rest) vs)) :=
    dEqTrans (dCongApp .right hIn) (.axRightPair env _)
  have hW : Deriv (.eq (.app .left (.app .right (.app predComb st))) (consTerm cmd rest)) :=
    dEqTrans (dCongApp .left hStk) (.axLeftPair _ vs)
  have hVs : Deriv (.eq (.app .right (.app .right (.app predComb st))) vs) :=
    dEqTrans (dCongApp .right hStk) (.axRightPair _ vs)
  have hCmd : Deriv (.eq (.app headComb (.app .left (.app .right (.app predComb st)))) cmd) :=
    dEqTrans (dCongApp headComb hW) (dHeadCons cmd rest)
  have hRest : Deriv (.eq (.app tailComb (.app .left (.app .right (.app predComb st)))) rest) :=
    dEqTrans (dCongApp tailComb hW) (dTailCons cmd rest)
  have hAct' : DerivCtx Γ (.eq (.app substActionComb
      (.pair (.app .left (.app predComb st))
        (.app headComb (.app .left (.app .right (.app predComb st))))))
      (.succ (.pair (numeral 1) pay))) :=
    DerivCtx.eqTrans (DerivCtx.congApp substActionComb
      (DerivCtx.congPair (.ofDeriv hEnv) (.ofDeriv hCmd))) hAct
  have hPredAct : DerivCtx Γ (.eq (.app predComb (.app substActionComb
      (.pair (.app .left (.app predComb st))
        (.app headComb (.app .left (.app .right (.app predComb st)))))))
      (.pair (numeral 1) pay)) :=
    DerivCtx.eqTrans (DerivCtx.congApp predComb hAct') (.ofDeriv (dPredSucc _))
  have hMode : DerivCtx Γ (.eq (.app .left (.app predComb (.app substActionComb
      (.pair (.app .left (.app predComb st))
        (.app headComb (.app .left (.app .right (.app predComb st)))))))) (numeral 1)) :=
    DerivCtx.eqTrans (DerivCtx.congApp .left hPredAct) (.ofDeriv (.axLeftPair (numeral 1) pay))
  have hPay : DerivCtx Γ (.eq (.app .right (.app predComb (.app substActionComb
      (.pair (.app .left (.app predComb st))
        (.app headComb (.app .left (.app .right (.app predComb st)))))))) pay) :=
    DerivCtx.eqTrans (DerivCtx.congApp .right hPredAct) (.ofDeriv (.axRightPair (numeral 1) pay))
  exact DerivCtx.eqTrans4 (.ofDeriv (dAbstract _ rfl st)) (.ofDeriv (dIfZeroSucc _ _ _))
    (DerivCtx.eqTrans4
      (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) (.ofDeriv hW)))
      (.ofDeriv (dIfZeroSucc _ _ _))
      (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hAct'))
      (.ofDeriv (dIfZeroSucc _ _ _)))
    (DerivCtx.eqTrans4
      (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hMode))
      (.ofDeriv (dIfZeroSucc _ _ .zero))
      (DerivCtx.ifEqTrue hMode _ _)
      (DerivCtx.eqTrans3
        (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) (.ofDeriv hVs)))
        (.ofDeriv (dIfZeroSucc _ _ _))
        (DerivCtx.congSucc (DerivCtx.congPair (.ofDeriv hEnv) (DerivCtx.congPair (.ofDeriv hRest)
          (DerivCtx.congSucc (DerivCtx.congPair
            (DerivCtx.congApp substApply1Comb (DerivCtx.congPair hPay
              (DerivCtx.eqTrans (DerivCtx.congApp headComb (.ofDeriv hVs))
                (.ofDeriv (dHeadCons r vs')))))
            (DerivCtx.eqTrans (DerivCtx.congApp tailComb (.ofDeriv hVs))
              (.ofDeriv (dTailCons r vs'))))))))))

private def dSubstStepMode2 {Γ : List Formula} (env cmd rest r₂ r₁ vs'' pay : Term)
    (hAct : DerivCtx Γ (.eq (.app substActionComb (.pair env cmd))
      (.succ (.pair (numeral 2) pay)))) :
    DerivCtx Γ (.eq (.app substStepComb
        (.succ (.pair env (.pair (consTerm cmd rest) (consTerm r₂ (consTerm r₁ vs''))))))
      (.succ (.pair env (.pair rest
        (consTerm (.app substApply2Comb (.pair pay (.pair r₁ r₂))) vs''))))) := by
  let vs := consTerm r₂ (consTerm r₁ vs'')
  let st := Term.succ (.pair env (.pair (consTerm cmd rest) vs))
  have hIn : Deriv (.eq (.app predComb st) (.pair env (.pair (consTerm cmd rest) vs))) :=
    dPredSucc _
  have hEnv : Deriv (.eq (.app .left (.app predComb st)) env) :=
    dEqTrans (dCongApp .left hIn) (.axLeftPair env _)
  have hStk : Deriv (.eq (.app .right (.app predComb st)) (.pair (consTerm cmd rest) vs)) :=
    dEqTrans (dCongApp .right hIn) (.axRightPair env _)
  have hW : Deriv (.eq (.app .left (.app .right (.app predComb st))) (consTerm cmd rest)) :=
    dEqTrans (dCongApp .left hStk) (.axLeftPair _ vs)
  have hVs : Deriv (.eq (.app .right (.app .right (.app predComb st))) vs) :=
    dEqTrans (dCongApp .right hStk) (.axRightPair _ vs)
  have hCmd : Deriv (.eq (.app headComb (.app .left (.app .right (.app predComb st)))) cmd) :=
    dEqTrans (dCongApp headComb hW) (dHeadCons cmd rest)
  have hRest : Deriv (.eq (.app tailComb (.app .left (.app .right (.app predComb st)))) rest) :=
    dEqTrans (dCongApp tailComb hW) (dTailCons cmd rest)
  have hAct' : DerivCtx Γ (.eq (.app substActionComb
      (.pair (.app .left (.app predComb st))
        (.app headComb (.app .left (.app .right (.app predComb st))))))
      (.succ (.pair (numeral 2) pay))) :=
    DerivCtx.eqTrans (DerivCtx.congApp substActionComb
      (DerivCtx.congPair (.ofDeriv hEnv) (.ofDeriv hCmd))) hAct
  have hPredAct : DerivCtx Γ (.eq (.app predComb (.app substActionComb
      (.pair (.app .left (.app predComb st))
        (.app headComb (.app .left (.app .right (.app predComb st)))))))
      (.pair (numeral 2) pay)) :=
    DerivCtx.eqTrans (DerivCtx.congApp predComb hAct') (.ofDeriv (dPredSucc _))
  have hMode : DerivCtx Γ (.eq (.app .left (.app predComb (.app substActionComb
      (.pair (.app .left (.app predComb st))
        (.app headComb (.app .left (.app .right (.app predComb st)))))))) (numeral 2)) :=
    DerivCtx.eqTrans (DerivCtx.congApp .left hPredAct) (.ofDeriv (.axLeftPair (numeral 2) pay))
  have hModeNe1 : DerivCtx Γ (.neg (.eq (.app .left (.app predComb (.app substActionComb
      (.pair (.app .left (.app predComb st))
        (.app headComb (.app .left (.app .right (.app predComb st)))))))) (numeral 1))) :=
    DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm hMode.shift) .hyp0)
      (.ofDeriv (dNumeralNe (by decide : (2 : Nat) ≠ 1)))
  have hPay : DerivCtx Γ (.eq (.app .right (.app predComb (.app substActionComb
      (.pair (.app .left (.app predComb st))
        (.app headComb (.app .left (.app .right (.app predComb st)))))))) pay) :=
    DerivCtx.eqTrans (DerivCtx.congApp .right hPredAct) (.ofDeriv (.axRightPair (numeral 2) pay))
  have hVs1 : Deriv (.eq (.app tailComb (.app .right (.app .right (.app predComb st))))
      (consTerm r₁ vs'')) :=
    dEqTrans (dCongApp tailComb hVs) (dTailCons r₂ (consTerm r₁ vs''))
  have hHeadVs : Deriv (.eq (.app headComb (.app .right (.app .right (.app predComb st)))) r₂) :=
    dEqTrans (dCongApp headComb hVs) (dHeadCons r₂ (consTerm r₁ vs''))
  have hHeadVs1 : Deriv (.eq (.app headComb
      (.app tailComb (.app .right (.app .right (.app predComb st))))) r₁) :=
    dEqTrans (dCongApp headComb hVs1) (dHeadCons r₁ vs'')
  have hTailVs1 : Deriv (.eq (.app tailComb
      (.app tailComb (.app .right (.app .right (.app predComb st))))) vs'') :=
    dEqTrans (dCongApp tailComb hVs1) (dTailCons r₁ vs'')
  exact DerivCtx.eqTrans4 (.ofDeriv (dAbstract _ rfl st)) (.ofDeriv (dIfZeroSucc _ _ _))
    (DerivCtx.eqTrans4
      (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) (.ofDeriv hW)))
      (.ofDeriv (dIfZeroSucc _ _ _))
      (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hAct'))
      (.ofDeriv (dIfZeroSucc _ _ _)))
    (DerivCtx.eqTrans4
      (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hMode))
      (.ofDeriv (dIfZeroSucc _ _ (numeral 1)))
      (DerivCtx.ifEqFalse hModeNe1 _ _)
      (DerivCtx.eqTrans4
        (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) (.ofDeriv hVs)))
        (.ofDeriv (dIfZeroSucc _ _ _))
        (DerivCtx.eqTrans
          (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) (.ofDeriv hVs1)))
          (.ofDeriv (dIfZeroSucc _ _ _)))
        (DerivCtx.congSucc (DerivCtx.congPair (.ofDeriv hEnv) (DerivCtx.congPair (.ofDeriv hRest)
          (DerivCtx.congSucc (DerivCtx.congPair
            (DerivCtx.congApp substApply2Comb (DerivCtx.congPair hPay
              (DerivCtx.congPair (.ofDeriv hHeadVs1) (.ofDeriv hHeadVs))))
            (.ofDeriv hTailVs1))))))))

/-- Single-step two-stack framing for `substStepComb` (dispatches only on the 3 modes). -/
public def dSubstStepFrame (s ctx : Term) :
    Deriv (.imp (.neg (.eq (.app substStepComb s) .zero))
      (.eq (.app substStepComb (.app substFrameComb (.pair s ctx)))
        (.app substFrameComb (.pair (.app substStepComb s) ctx)))) := by
  let Γ : List Formula := [.neg (.eq (.app substStepComb s) .zero)]
  have hsNe0 : DerivCtx Γ (.neg (.eq s .zero)) :=
    DerivCtx.negIntro
      (DerivCtx.eqTrans (DerivCtx.congApp substStepComb .hyp0) (.ofDeriv dSubstStepErr)) .hyp1
  let inner : Term := .app pred2Comb (.pair .zero s)
  have hsEq : DerivCtx Γ (.eq s (.succ inner)) := .mp (.ofDeriv (dZeroOrSucc s)) hsNe0
  let env : Term := .app .left inner
  let stacks : Term := .app .right inner
  let w : Term := .app .left stacks
  let vs : Term := .app .right stacks
  let wCtx : Term := .app .left ctx
  let vCtx : Term := .app .right ctx
  have hCtxEq : Deriv (.eq ctx (.pair wCtx vCtx)) := dEqSymm (dPairLeftRight ctx)
  have hsUnp : DerivCtx Γ (.eq s (.succ (.pair env (.pair w vs)))) :=
    DerivCtx.eqTrans hsEq (DerivCtx.congSucc (DerivCtx.eqTrans
      (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight inner)))
      (DerivCtx.congPair (.eqRefl env) (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight stacks))))))
  have hwNe0 : DerivCtx Γ (.neg (.eq w .zero)) :=
    DerivCtx.negIntro
      (DerivCtx.eqTrans3 (DerivCtx.congApp substStepComb hsUnp.shift)
        (DerivCtx.congApp substStepComb
          (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl env)
            (DerivCtx.congPair .hyp0 (.eqRefl vs)))))
        (.ofDeriv (dSubstStepEmpty env vs)))
      .hyp1
  let pw : Term := .app pred2Comb (.pair .zero w)
  have hwEq : DerivCtx Γ (.eq w (.succ pw)) := .mp (.ofDeriv (dZeroOrSucc w)) hwNe0
  let cmd : Term := .app .left pw
  let rest : Term := .app .right pw
  have hwCons : DerivCtx Γ (.eq w (consTerm cmd rest)) :=
    DerivCtx.eqTrans hwEq (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight pw))))
  have hsCons : DerivCtx Γ (.eq s (.succ (.pair env (.pair (consTerm cmd rest) vs)))) :=
    DerivCtx.eqTrans hsUnp (DerivCtx.congSucc
      (DerivCtx.congPair (.eqRefl env) (DerivCtx.congPair hwCons (.eqRefl vs))))
  -- Show `substActionComb ⟨env, cmd⟩ ≠ O`
  let stC := Term.succ (.pair env (.pair (consTerm cmd rest) vs))
  have hInC : Deriv (.eq (.app predComb stC) (.pair env (.pair (consTerm cmd rest) vs))) :=
    dPredSucc _
  have hEnvC : Deriv (.eq (.app .left (.app predComb stC)) env) :=
    dEqTrans (dCongApp .left hInC) (.axLeftPair env _)
  have hStkC : Deriv (.eq (.app .right (.app predComb stC)) (.pair (consTerm cmd rest) vs)) :=
    dEqTrans (dCongApp .right hInC) (.axRightPair env _)
  have hWC : Deriv (.eq (.app .left (.app .right (.app predComb stC))) (consTerm cmd rest)) :=
    dEqTrans (dCongApp .left hStkC) (.axLeftPair _ vs)
  have hVsC : Deriv (.eq (.app .right (.app .right (.app predComb stC))) vs) :=
    dEqTrans (dCongApp .right hStkC) (.axRightPair _ vs)
  have hCmdC : Deriv (.eq (.app headComb (.app .left (.app .right (.app predComb stC)))) cmd) :=
    dEqTrans (dCongApp headComb hWC) (dHeadCons cmd rest)
  have hActNe0 : DerivCtx Γ (.neg (.eq (.app substActionComb (.pair env cmd)) .zero)) := by
    refine DerivCtx.negIntro ?_ .hyp1
    have hA0 : DerivCtx (.eq (.app substActionComb (.pair env cmd)) .zero :: Γ)
        (.eq (.app substActionComb (.pair (.app .left (.app predComb stC))
          (.app headComb (.app .left (.app .right (.app predComb stC)))))) .zero) :=
      DerivCtx.eqTrans (DerivCtx.congApp substActionComb
        (DerivCtx.congPair (.ofDeriv hEnvC) (.ofDeriv hCmdC))) .hyp0
    exact DerivCtx.eqTrans4 (DerivCtx.congApp substStepComb hsCons.shift)
      (.ofDeriv (dAbstract _ rfl stC)) (.ofDeriv (dIfZeroSucc _ _ _))
      (DerivCtx.eqTrans4
        (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) (.ofDeriv hWC)))
        (.ofDeriv (dIfZeroSucc _ _ _))
        (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hA0))
        (.ofDeriv (dIfZeroZero _ _)))
  let pact : Term := .app pred2Comb (.pair .zero (.app substActionComb (.pair env cmd)))
  have hActEq : DerivCtx Γ (.eq (.app substActionComb (.pair env cmd)) (.succ pact)) :=
    .mp (.ofDeriv (dZeroOrSucc _)) hActNe0
  let mode : Term := .app .left pact
  let pay : Term := .app .right pact
  have hActPair : DerivCtx Γ (.eq (.app substActionComb (.pair env cmd)) (.succ (.pair mode pay)))
    :=
    DerivCtx.eqTrans hActEq (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight pact))))
  let rest' : Term := .app appendComb (.pair rest wCtx)
  let vs' : Term := .app appendComb (.pair vs vCtx)
  have hFrameS : DerivCtx Γ (.eq (.app substFrameComb (.pair s ctx))
      (.succ (.pair env (.pair (consTerm cmd rest') vs')))) :=
    DerivCtx.eqTrans3
      (DerivCtx.congApp substFrameComb (DerivCtx.congPair hsCons (.ofDeriv hCtxEq)))
      (.ofDeriv (dSubstFrameState env (consTerm cmd rest) vs wCtx vCtx))
      (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl env)
        (DerivCtx.congPair (.ofDeriv (dAppendCons cmd rest wCtx)) (.eqRefl vs'))))
  -- Split on `mode = 0`, `mode = 1`, else (`mode ≥ 2`, i.e., mode 2 branch)
  refine (DerivCtx.byCases (P := .eq mode .zero) ?_ ?_).deduct.toDeriv
  · let Γ0 : List Formula := [.eq mode .zero] ++ Γ
    let dW : Term := .app .left pay
    let dV : Term := .app .right pay
    have hAct0 : DerivCtx Γ0 (.eq (.app substActionComb (.pair env cmd))
        (.succ (.pair .zero (.pair dW dV)))) :=
      DerivCtx.eqTrans hActPair.shift (DerivCtx.congSucc (DerivCtx.congPair .hyp0
        (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight pay)))))
    have hStepS : DerivCtx Γ0 (.eq (.app substStepComb s)
        (.succ (.pair env (.pair (.app appendComb (.pair dW rest))
          (.app appendComb (.pair dV vs)))))) :=
      DerivCtx.eqTrans (DerivCtx.congApp substStepComb hsCons.shift)
        (dSubstStepMode0 env cmd rest vs dW dV hAct0)
    have hStepF : DerivCtx Γ0 (.eq (.app substStepComb (.app substFrameComb (.pair s ctx)))
        (.succ (.pair env (.pair (.app appendComb (.pair dW rest'))
          (.app appendComb (.pair dV vs')))))) :=
      DerivCtx.eqTrans (DerivCtx.congApp substStepComb hFrameS.shift)
        (dSubstStepMode0 env cmd rest' vs' dW dV hAct0)
    have hRHS : DerivCtx Γ0 (.eq (.app substFrameComb (.pair (.app substStepComb s) ctx))
        (.succ (.pair env (.pair (.app appendComb (.pair dW rest'))
          (.app appendComb (.pair dV vs')))))) :=
      DerivCtx.eqTrans3
        (DerivCtx.congApp substFrameComb (DerivCtx.congPair hStepS (.ofDeriv hCtxEq)))
        (.ofDeriv (dSubstFrameState env _ _ wCtx vCtx))
        (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl env)
          (DerivCtx.congPair (.ofDeriv (dAppendAssoc dW rest wCtx))
            (.ofDeriv (dAppendAssoc dV vs vCtx)))))
    exact DerivCtx.eqTrans hStepF (DerivCtx.eqSymm hRHS)
  · refine DerivCtx.byCases (P := .eq mode (numeral 1)) ?_ ?_
    · let Γ1 : List Formula := [.eq mode (numeral 1), .neg (.eq mode .zero)] ++ Γ
      have hAct1 : DerivCtx Γ1 (.eq (.app substActionComb (.pair env cmd))
          (.succ (.pair (numeral 1) pay))) :=
        DerivCtx.eqTrans hActPair.shift.shift
          (DerivCtx.congSucc (DerivCtx.congPair .hyp0 (.eqRefl pay)))
      -- Show `vs ≠ O` because otherwise `substStepComb s = O`
      have hVsNe0 : DerivCtx Γ1 (.neg (.eq vs .zero)) := by
        refine DerivCtx.negIntro ?_ .hyp3
        let Γ1z := Formula.eq vs .zero :: Γ1
        have hAct1' : DerivCtx Γ1z (.eq (.app substActionComb
            (.pair (.app .left (.app predComb stC))
              (.app headComb (.app .left (.app .right (.app predComb stC))))))
            (.succ (.pair (numeral 1) pay))) :=
          DerivCtx.eqTrans (DerivCtx.congApp substActionComb
            (DerivCtx.congPair (.ofDeriv hEnvC) (.ofDeriv hCmdC))) hAct1.shift
        have hM1 : DerivCtx Γ1z (.eq (.app .left (.app predComb (.app substActionComb
            (.pair (.app .left (.app predComb stC))
              (.app headComb (.app .left (.app .right (.app predComb stC)))))))) (numeral 1)) :=
          DerivCtx.eqTrans3 (DerivCtx.congApp .left (DerivCtx.congApp predComb hAct1'))
            (DerivCtx.congApp .left (.ofDeriv (dPredSucc _))) (.ofDeriv (.axLeftPair _ _))
        exact DerivCtx.eqTrans4 (DerivCtx.congApp substStepComb hsCons.shift.shift.shift)
          (.ofDeriv (dAbstract _ rfl stC)) (.ofDeriv (dIfZeroSucc _ _ _))
          (DerivCtx.eqTrans4
            (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) (.ofDeriv hWC)))
            (.ofDeriv (dIfZeroSucc _ _ _))
            (DerivCtx.eqTrans
              (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hAct1'))
              (.ofDeriv (dIfZeroSucc _ _ _)))
            (DerivCtx.eqTrans4
              (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hM1))
              (.ofDeriv (dIfZeroSucc _ _ .zero))
              (DerivCtx.ifEqTrue hM1 _ _)
              (DerivCtx.eqTrans
                (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _)
                  (DerivCtx.eqTrans (.ofDeriv hVsC) .hyp0)))
                (.ofDeriv (dIfZeroZero _ _)))))
      let pv : Term := .app pred2Comb (.pair .zero vs)
      let r : Term := .app .left pv
      let vt : Term := .app .right pv
      have hVsCons : DerivCtx Γ1 (.eq vs (consTerm r vt)) :=
        DerivCtx.eqTrans (.mp (.ofDeriv (dZeroOrSucc vs)) hVsNe0)
          (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight pv))))
      have hStepS : DerivCtx Γ1 (.eq (.app substStepComb s)
          (.succ (.pair env (.pair rest (consTerm (.app substApply1Comb (.pair pay r)) vt))))) :=
        DerivCtx.eqTrans (DerivCtx.congApp substStepComb
          (DerivCtx.eqTrans hsCons.shift.shift (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl env)
            (DerivCtx.congPair (.eqRefl _) hVsCons)))))
          (dSubstStepMode1 env cmd rest r vt pay hAct1)
      have hVs'Cons : DerivCtx Γ1 (.eq vs' (consTerm r (.app appendComb (.pair vt vCtx)))) :=
        DerivCtx.eqTrans (DerivCtx.congApp appendComb (DerivCtx.congPair hVsCons (.eqRefl vCtx)))
          (.ofDeriv (dAppendCons r vt vCtx))
      have hStepF : DerivCtx Γ1 (.eq (.app substStepComb (.app substFrameComb (.pair s ctx)))
          (.succ (.pair env (.pair rest'
            (consTerm (.app substApply1Comb (.pair pay r)) (.app appendComb (.pair vt vCtx))))))) :=
        DerivCtx.eqTrans (DerivCtx.congApp substStepComb
          (DerivCtx.eqTrans hFrameS.shift.shift (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl env)
            (DerivCtx.congPair (.eqRefl (consTerm cmd rest')) hVs'Cons)))))
          (dSubstStepMode1 env cmd rest' r (.app appendComb (.pair vt vCtx)) pay hAct1)
      have hRHS : DerivCtx Γ1 (.eq (.app substFrameComb (.pair (.app substStepComb s) ctx))
          (.succ (.pair env (.pair rest'
            (consTerm (.app substApply1Comb (.pair pay r)) (.app appendComb (.pair vt vCtx))))))) :=
        DerivCtx.eqTrans3
          (DerivCtx.congApp substFrameComb (DerivCtx.congPair hStepS (.ofDeriv hCtxEq)))
          (.ofDeriv (dSubstFrameState env rest _ wCtx vCtx))
          (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl env)
            (DerivCtx.congPair (.eqRefl rest') (.ofDeriv (dAppendCons _ vt vCtx)))))
      exact DerivCtx.eqTrans hStepF (DerivCtx.eqSymm hRHS)
    · -- Mode 2 branch (`mode ≠ 0 ∧ mode ≠ 1`)
      let Γ2 : List Formula := [.neg (.eq mode (numeral 1)), .neg (.eq mode .zero)] ++ Γ
      have hModeNe0 : DerivCtx Γ2 (.neg (.eq mode .zero)) := .hyp1
      have hModeNe1 : DerivCtx Γ2 (.neg (.eq mode (numeral 1))) := .hyp0
      -- Helper to unpack the mode-2 branch for any `(rst, vsk)` with `vsk = cons r₂ (cons r₁
      -- tailv)`
      have hBranch2 : ∀ (Δ : List Formula) (hM0 : DerivCtx Δ (.neg (.eq mode .zero)))
          (hM1 : DerivCtx Δ (.neg (.eq mode (numeral 1))))
          (hAP : DerivCtx Δ (.eq (.app substActionComb (.pair env cmd)) (.succ (.pair mode pay))))
          (rst vsk : Term),
          DerivCtx Δ (.eq (.app substStepComb (.succ (.pair env (.pair (consTerm cmd rst) vsk))))
            (.app ifZeroComb (.pair
              (.pair .zero (.app ifZeroComb (.pair
                (.pair .zero (.succ (.pair env (.pair rst
                  (consTerm (.app substApply2Comb
                    (.pair pay (.pair (.app headComb (.app tailComb vsk)) (.app headComb vsk))))
                    (.app tailComb (.app tailComb vsk)))))))
                (.app tailComb vsk))))
              vsk))) := by
        intro Δ hM0 hM1 hAP rst vsk
        let st := Term.succ (.pair env (.pair (consTerm cmd rst) vsk))
        have hIn : Deriv (.eq (.app predComb st) (.pair env (.pair (consTerm cmd rst) vsk))) :=
          dPredSucc _
        have hEnv' : Deriv (.eq (.app .left (.app predComb st)) env) :=
          dEqTrans (dCongApp .left hIn) (.axLeftPair env _)
        have hStk' : Deriv (.eq (.app .right (.app predComb st)) (.pair (consTerm cmd rst) vsk)) :=
          dEqTrans (dCongApp .right hIn) (.axRightPair env _)
        have hW' : Deriv (.eq (.app .left (.app .right (.app predComb st))) (consTerm cmd rst)) :=
          dEqTrans (dCongApp .left hStk') (.axLeftPair _ vsk)
        have hVs' : Deriv (.eq (.app .right (.app .right (.app predComb st))) vsk) :=
          dEqTrans (dCongApp .right hStk') (.axRightPair _ vsk)
        have hCmd' : Deriv (.eq (.app headComb (.app .left (.app .right (.app predComb st)))) cmd)
          :=
          dEqTrans (dCongApp headComb hW') (dHeadCons cmd rst)
        have hRest' : Deriv (.eq (.app tailComb (.app .left (.app .right (.app predComb st)))) rst)
          :=
          dEqTrans (dCongApp tailComb hW') (dTailCons cmd rst)
        have hA' : DerivCtx Δ (.eq (.app substActionComb (.pair (.app .left (.app predComb st))
            (.app headComb (.app .left (.app .right (.app predComb st))))))
            (.succ (.pair mode pay))) :=
          DerivCtx.eqTrans (DerivCtx.congApp substActionComb
            (DerivCtx.congPair (.ofDeriv hEnv') (.ofDeriv hCmd'))) hAP
        have hPA' : DerivCtx Δ (.eq (.app predComb (.app substActionComb
            (.pair (.app .left (.app predComb st))
              (.app headComb (.app .left (.app .right (.app predComb st)))))))
            (.pair mode pay)) :=
          DerivCtx.eqTrans (DerivCtx.congApp predComb hA') (.ofDeriv (dPredSucc _))
        have hMd' : DerivCtx Δ (.eq (.app .left (.app predComb (.app substActionComb
            (.pair (.app .left (.app predComb st))
              (.app headComb (.app .left (.app .right (.app predComb st)))))))) mode) :=
          DerivCtx.eqTrans (DerivCtx.congApp .left hPA') (.ofDeriv (.axLeftPair mode pay))
        have hPy' : DerivCtx Δ (.eq (.app .right (.app predComb (.app substActionComb
            (.pair (.app .left (.app predComb st))
              (.app headComb (.app .left (.app .right (.app predComb st)))))))) pay) :=
          DerivCtx.eqTrans (DerivCtx.congApp .right hPA') (.ofDeriv (.axRightPair mode pay))
        have hMdNe0 : DerivCtx Δ (.neg (.eq (.app .left (.app predComb (.app substActionComb
            (.pair (.app .left (.app predComb st))
              (.app headComb (.app .left (.app .right (.app predComb st)))))))) .zero)) :=
          DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm hMd'.shift) .hyp0) hM0.shift
        have hMdNe1 : DerivCtx Δ (.neg (.eq (.app .left (.app predComb (.app substActionComb
            (.pair (.app .left (.app predComb st))
              (.app headComb (.app .left (.app .right (.app predComb st)))))))) (numeral 1))) :=
          DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm hMd'.shift) .hyp0) hM1.shift
        exact DerivCtx.eqTrans4 (.ofDeriv (dAbstract _ rfl st)) (.ofDeriv (dIfZeroSucc _ _ _))
          (DerivCtx.eqTrans4
            (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) (.ofDeriv hW')))
            (.ofDeriv (dIfZeroSucc _ _ _))
            (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hA'))
            (.ofDeriv (dIfZeroSucc _ _ _)))
          (DerivCtx.eqTrans3
            (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) hMdNe0)
            (DerivCtx.ifEqFalse hMdNe1 _ _)
            (DerivCtx.congApp ifZeroComb (DerivCtx.congPair
              (DerivCtx.congPair (.eqRefl .zero) (DerivCtx.congApp ifZeroComb (DerivCtx.congPair
                (DerivCtx.congPair (.eqRefl .zero) (DerivCtx.congSucc (DerivCtx.congPair
                  (.ofDeriv hEnv') (DerivCtx.congPair (.ofDeriv hRest')
                    (DerivCtx.congSucc (DerivCtx.congPair
                      (DerivCtx.congApp substApply2Comb (DerivCtx.congPair hPy'
                        (DerivCtx.congPair
                          (DerivCtx.congApp headComb (DerivCtx.congApp tailComb (.ofDeriv hVs')))
                          (DerivCtx.congApp headComb (.ofDeriv hVs')))))
                      (DerivCtx.congApp tailComb (DerivCtx.congApp tailComb (.ofDeriv hVs')))))))))
                (DerivCtx.congApp tailComb (.ofDeriv hVs')))))
              (.ofDeriv hVs'))))
      have hB2S := hBranch2 Γ2 hModeNe0 hModeNe1 hActPair.shift.shift rest vs
      have hVsNe0 : DerivCtx Γ2 (.neg (.eq vs .zero)) :=
        DerivCtx.negIntro
          (DerivCtx.eqTrans4 (DerivCtx.congApp substStepComb hsCons.shift.shift.shift)
            hB2S.shift
            (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
            (.ofDeriv (dIfZeroZero _ _)))
          .hyp3
      let pv2 : Term := .app pred2Comb (.pair .zero vs)
      let r₂ : Term := .app .left pv2
      let vt1 : Term := .app .right pv2
      have hVsCons : DerivCtx Γ2 (.eq vs (consTerm r₂ vt1)) :=
        DerivCtx.eqTrans (.mp (.ofDeriv (dZeroOrSucc vs)) hVsNe0)
          (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight pv2))))
      have hVt1Ne0 : DerivCtx Γ2 (.neg (.eq vt1 .zero)) := by
        refine DerivCtx.negIntro ?_ .hyp3
        have hTv : DerivCtx (.eq vt1 .zero :: Γ2) (.eq (.app tailComb vs) .zero) :=
          DerivCtx.eqTrans3 (DerivCtx.congApp tailComb hVsCons.shift)
            (.ofDeriv (dTailCons r₂ vt1)) .hyp0
        exact DerivCtx.eqTrans4 (DerivCtx.congApp substStepComb hsCons.shift.shift.shift)
          hB2S.shift
          (DerivCtx.eqTrans
            (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hVsCons.shift))
            (.ofDeriv (dIfZeroSucc _ _ _)))
          (DerivCtx.eqTrans (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hTv))
            (.ofDeriv (dIfZeroZero _ _)))
      let pv1 : Term := .app pred2Comb (.pair .zero vt1)
      let r₁ : Term := .app .left pv1
      let vt2 : Term := .app .right pv1
      have hVt1Cons : DerivCtx Γ2 (.eq vt1 (consTerm r₁ vt2)) :=
        DerivCtx.eqTrans (.mp (.ofDeriv (dZeroOrSucc vt1)) hVt1Ne0)
          (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight pv1))))
      have hVs2 : DerivCtx Γ2 (.eq vs (consTerm r₂ (consTerm r₁ vt2))) :=
        DerivCtx.eqTrans hVsCons (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl r₂) hVt1Cons))
      have hStepS : DerivCtx Γ2 (.eq (.app substStepComb s)
          (.succ (.pair env (.pair rest
            (consTerm (.app substApply2Comb (.pair pay (.pair r₁ r₂))) vt2))))) :=
        DerivCtx.eqTrans4 (DerivCtx.congApp substStepComb hsCons.shift.shift) hB2S
          (DerivCtx.eqTrans
            (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hVs2))
            (.ofDeriv (dIfZeroSucc _ _ _)))
          (DerivCtx.eqTrans3
            (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _)
              (DerivCtx.eqTrans (DerivCtx.congApp tailComb hVs2) (.ofDeriv (dTailCons r₂ _)))))
            (.ofDeriv (dIfZeroSucc _ _ _))
            (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl env) (DerivCtx.congPair (.eqRefl rest)
              (DerivCtx.congSucc (DerivCtx.congPair
                (DerivCtx.congApp substApply2Comb (DerivCtx.congPair (.eqRefl pay)
                  (DerivCtx.congPair
                    (DerivCtx.eqTrans3
                      (DerivCtx.congApp headComb (DerivCtx.congApp tailComb hVs2))
                      (DerivCtx.congApp headComb (.ofDeriv (dTailCons r₂ _)))
                      (.ofDeriv (dHeadCons r₁ vt2)))
                    (DerivCtx.eqTrans (DerivCtx.congApp headComb hVs2)
                      (.ofDeriv (dHeadCons r₂ _))))))
                (DerivCtx.eqTrans3
                  (DerivCtx.congApp tailComb (DerivCtx.congApp tailComb hVs2))
                  (DerivCtx.congApp tailComb (.ofDeriv (dTailCons r₂ _)))
                  (.ofDeriv (dTailCons r₁ vt2)))))))))
      have hVs'2 : DerivCtx Γ2
          (.eq vs' (consTerm r₂ (consTerm r₁ (.app appendComb (.pair vt2 vCtx))))) :=
        DerivCtx.eqTrans3
          (DerivCtx.congApp appendComb (DerivCtx.congPair hVs2 (.eqRefl vCtx)))
          (.ofDeriv (dAppendCons r₂ (consTerm r₁ vt2) vCtx))
          (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl r₂) (.ofDeriv (dAppendCons r₁ vt2 vCtx))))
      have hB2F := hBranch2 Γ2 hModeNe0 hModeNe1 hActPair.shift.shift rest' vs'
      have hStepF : DerivCtx Γ2 (.eq (.app substStepComb (.app substFrameComb (.pair s ctx)))
          (.succ (.pair env (.pair rest'
            (consTerm (.app substApply2Comb (.pair pay (.pair r₁ r₂)))
              (.app appendComb (.pair vt2 vCtx))))))) :=
        DerivCtx.eqTrans4 (DerivCtx.congApp substStepComb hFrameS.shift.shift) hB2F
          (DerivCtx.eqTrans
            (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hVs'2))
            (.ofDeriv (dIfZeroSucc _ _ _)))
          (DerivCtx.eqTrans3
            (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _)
              (DerivCtx.eqTrans (DerivCtx.congApp tailComb hVs'2) (.ofDeriv (dTailCons r₂ _)))))
            (.ofDeriv (dIfZeroSucc _ _ _))
            (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl env) (DerivCtx.congPair (.eqRefl rest')
              (DerivCtx.congSucc (DerivCtx.congPair
                (DerivCtx.congApp substApply2Comb (DerivCtx.congPair (.eqRefl pay)
                  (DerivCtx.congPair
                    (DerivCtx.eqTrans3
                      (DerivCtx.congApp headComb (DerivCtx.congApp tailComb hVs'2))
                      (DerivCtx.congApp headComb (.ofDeriv (dTailCons r₂ _)))
                      (.ofDeriv (dHeadCons r₁ _)))
                    (DerivCtx.eqTrans (DerivCtx.congApp headComb hVs'2)
                      (.ofDeriv (dHeadCons r₂ _))))))
                (DerivCtx.eqTrans3
                  (DerivCtx.congApp tailComb (DerivCtx.congApp tailComb hVs'2))
                  (DerivCtx.congApp tailComb (.ofDeriv (dTailCons r₂ _)))
                  (.ofDeriv (dTailCons r₁ _)))))))))
      have hRHS : DerivCtx Γ2 (.eq (.app substFrameComb (.pair (.app substStepComb s) ctx))
          (.succ (.pair env (.pair rest'
            (consTerm (.app substApply2Comb (.pair pay (.pair r₁ r₂)))
              (.app appendComb (.pair vt2 vCtx))))))) :=
        DerivCtx.eqTrans3
          (DerivCtx.congApp substFrameComb (DerivCtx.congPair hStepS (.ofDeriv hCtxEq)))
          (.ofDeriv (dSubstFrameState env rest _ wCtx vCtx))
          (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl env)
            (DerivCtx.congPair (.eqRefl rest') (.ofDeriv (dAppendCons _ vt2 vCtx)))))
      exact DerivCtx.eqTrans hStepF (DerivCtx.eqSymm hRHS)

/-! ### Section 3: Compositional Substitution Run Builders -/

private def dSubstActionTerm (v u ct : Term) :
    Deriv (.eq (.app substActionComb (.pair (.pair v u) (subCmdTerm ct)))
      (.app ifZeroComb (.pair
        (.pair .zero (.succ (.pair .zero (.app predComb
          (.app substTermActComb (.pair (.pair v u) ct))))))
        (.app substTermActComb (.pair (.pair v u) ct))))) :=
  dEqTrans4 (dAbstract2 _ rfl (.pair v u) (subCmdTerm ct))
    (dIfZeroSucc _ _ _)
    (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _) (dHeadTagTerm 0 ct))) (dIfZeroZero _ _))
    (dCongApp ifZeroComb (dCongPair
      (dCongPair (.axRefl .zero) (dCongSucc (dCongPair (.axRefl .zero)
        (dCongApp predComb
          (dCongApp substTermActComb (dCongPair (.axRefl _) (dTailTagTerm 0 ct)))))))
      (dCongApp substTermActComb (dCongPair (.axRefl _) (dTailTagTerm 0 ct)))))

private def dSubstActionForm (v u cA : Term) :
    Deriv (.eq (.app substActionComb (.pair (.pair v u) (subCmdForm cA)))
      (.app ifZeroComb (.pair
        (.pair .zero (.succ (.pair .zero (.app predComb (.app substFormActComb cA)))))
        (.app substFormActComb cA)))) := by
  have hH : Deriv (.eq (.app headComb (subCmdForm cA)) (numeral 1)) := dHeadTagTerm 1 cA
  exact dEqTrans4 (dAbstract2 _ rfl (.pair v u) (subCmdForm cA))
    (dIfZeroSucc _ _ _)
    (dEqTrans3 (dCongApp ifZeroComb (dCongPair (.axRefl _) hH)) (dIfZeroSucc _ _ .zero)
      (dIfEqTrue hH _ _))
    (dCongApp ifZeroComb (dCongPair
      (dCongPair (.axRefl .zero) (dCongSucc (dCongPair (.axRefl .zero)
        (dCongApp predComb (dCongApp substFormActComb (dTailTagTerm 1 cA))))))
      (dCongApp substFormActComb (dTailTagTerm 1 cA))))

private def dSubstRunFrame {Γ : List Formula} (v u cmd res t wCtx vCtx : Term)
    (hRun : DerivCtx Γ (.eq (.app (iterComb substStepComb) (.pair (substInitState v u cmd) t))
      (substDoneState v u res))) :
    DerivCtx Γ (.eq (.app (iterComb substStepComb)
      (.pair (.succ (.pair (.pair v u) (.pair (consTerm cmd wCtx) vCtx))) t))
      (.succ (.pair (.pair v u) (.pair wCtx (consTerm res vCtx))))) := by
  have hNe0 : DerivCtx Γ (.neg (.eq (.app (iterComb substStepComb)
      (.pair (substInitState v u cmd) t)) .zero)) :=
    DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm hRun.shift) .hyp0) (.succNeZero _)
  have hInitF : Deriv (.eq (.app substFrameComb (.pair (substInitState v u cmd) (.pair wCtx vCtx)))
      (.succ (.pair (.pair v u) (.pair (consTerm cmd wCtx) vCtx)))) :=
    dEqTrans (dSubstFrameState (.pair v u) (consTerm cmd .zero) .zero wCtx vCtx)
      (dCongSucc (dCongPair (.axRefl _) (dCongPair
        (dEqTrans (dAppendCons cmd .zero wCtx)
          (dCongSucc (dCongPair (.axRefl cmd) (dAppendNil wCtx))))
        (dAppendNil vCtx))))
  have hDoneF : Deriv (.eq (.app substFrameComb (.pair (substDoneState v u res) (.pair wCtx vCtx)))
      (.succ (.pair (.pair v u) (.pair wCtx (consTerm res vCtx))))) :=
    dEqTrans (dSubstFrameState (.pair v u) .zero (consTerm res .zero) wCtx vCtx)
      (dCongSucc (dCongPair (.axRefl _) (dCongPair (dAppendNil wCtx)
        (dEqTrans (dAppendCons res .zero vCtx)
          (dCongSucc (dCongPair (.axRefl res) (dAppendNil vCtx)))))))
  exact DerivCtx.eqTrans4
    (DerivCtx.congApp (iterComb substStepComb)
      (DerivCtx.congPair (DerivCtx.eqSymm (.ofDeriv hInitF)) (.eqRefl t)))
    (.mp (.ofDeriv (dStrictFrame substStepComb substFrameComb dSubstStepErr dSubstStepFrame
      (substInitState v u cmd) (.pair wCtx vCtx) t)) hNe0)
    (DerivCtx.congApp substFrameComb (DerivCtx.congPair hRun (.eqRefl (.pair wCtx vCtx))))
    (.ofDeriv hDoneF)

/-- 1-step run for `codeTermZeroTerm`. -/
public def dSubstRunZero (v u : Term) :
    Deriv (.eq (.app (iterComb substStepComb)
      (.pair (substInitState v u (subCmdTerm codeTermZeroTerm)) (.succ .zero)))
      (substDoneState v u codeTermZeroTerm)) := by
  have hTA : Deriv (.eq (.app substTermActComb (.pair (.pair v u) codeTermZeroTerm))
      (.succ (.pair .zero (consTerm codeTermZeroTerm .zero)))) :=
    dEqTrans4 (dAbstract2 _ rfl (.pair v u) codeTermZeroTerm) (dIfZeroSucc _ _ _)
      (dCongApp ifZeroComb (dCongPair (.axRefl _) (dHeadTagTerm 0 .zero)))
      (dIfZeroZero _ _)
  have hAct : Deriv (.eq (.app substActionComb (.pair (.pair v u) (subCmdTerm codeTermZeroTerm)))
      (.succ (.pair .zero (.pair .zero (consTerm codeTermZeroTerm .zero))))) :=
    dEqTrans4 (dSubstActionTerm v u codeTermZeroTerm)
      (dCongApp ifZeroComb (dCongPair (.axRefl _) hTA)) (dIfZeroSucc _ _ _)
      (dCongSucc (dCongPair (.axRefl .zero) (dEqTrans (dCongApp predComb hTA) (dPredSucc _))))
  have hStep : Deriv (.eq (.app substStepComb (substInitState v u (subCmdTerm codeTermZeroTerm)))
      (substDoneState v u codeTermZeroTerm)) :=
    dEqTrans (dSubstStepMode0 (Γ := []) (.pair v u) (subCmdTerm codeTermZeroTerm) .zero .zero
      .zero (consTerm codeTermZeroTerm .zero) (.ofDeriv hAct)).toDeriv
      (dCongSucc (dCongPair (.axRefl _) (dCongPair (dAppendNil .zero)
        (dEqTrans (dAppendCons codeTermZeroTerm .zero .zero)
          (dCongSucc (dCongPair (.axRefl _) (dAppendNil .zero)))))))
  exact dEqTrans3 (dIterSuccLeft substStepComb _ .zero)
    (dCongApp (iterComb substStepComb) (dCongPair hStep (.axRefl .zero)))
    (dIterZero substStepComb _)

/-- 1-step run for `codeTermVarTerm i` when `i = v`. -/
public def dSubstRunVarEq (v u : Term) :
    Deriv (.eq (.app (iterComb substStepComb)
      (.pair (substInitState v u (subCmdTerm (codeTermVarTerm v))) (.succ .zero)))
      (substDoneState v u u)) := by
  have hH : Deriv (.eq (.app headComb (codeTermVarTerm v)) (numeral 1)) := dHeadTagTerm 1 v
  have hT : Deriv (.eq (.app tailComb (codeTermVarTerm v)) v) := dTailTagTerm 1 v
  have hTA : Deriv (.eq (.app substTermActComb (.pair (.pair v u) (codeTermVarTerm v)))
      (.succ (.pair .zero (consTerm u .zero)))) :=
    dEqTrans4 (dAbstract2 _ rfl (.pair v u) (codeTermVarTerm v)) (dIfZeroSucc _ _ _)
      (dEqTrans3 (dCongApp ifZeroComb (dCongPair (.axRefl _) hH)) (dIfZeroSucc _ _ .zero)
        (dIfEqTrue hH _ _))
      (dCongSucc (dCongPair (.axRefl .zero) (dCongSucc (dCongPair
        (dEqTrans (dIfEqTrue (dEqTrans hT (dEqSymm (.axLeftPair v u))) _ _) (.axRightPair v u))
        (.axRefl .zero)))))
  have hAct : Deriv (.eq (.app substActionComb (.pair (.pair v u) (subCmdTerm (codeTermVarTerm v))))
      (.succ (.pair .zero (.pair .zero (consTerm u .zero))))) :=
    dEqTrans4 (dSubstActionTerm v u (codeTermVarTerm v))
      (dCongApp ifZeroComb (dCongPair (.axRefl _) hTA)) (dIfZeroSucc _ _ _)
      (dCongSucc (dCongPair (.axRefl .zero) (dEqTrans (dCongApp predComb hTA) (dPredSucc _))))
  have hStep : Deriv (.eq (.app substStepComb (substInitState v u (subCmdTerm (codeTermVarTerm v))))
      (substDoneState v u u)) :=
    dEqTrans (dSubstStepMode0 (Γ := []) (.pair v u) (subCmdTerm (codeTermVarTerm v)) .zero .zero
      .zero (consTerm u .zero) (.ofDeriv hAct)).toDeriv
      (dCongSucc (dCongPair (.axRefl _) (dCongPair (dAppendNil .zero)
        (dEqTrans (dAppendCons u .zero .zero)
          (dCongSucc (dCongPair (.axRefl u) (dAppendNil .zero)))))))
  exact dEqTrans3 (dIterSuccLeft substStepComb _ .zero)
    (dCongApp (iterComb substStepComb) (dCongPair hStep (.axRefl .zero)))
    (dIterZero substStepComb _)

/-- 1-step run for `codeTermVarTerm i` when `i ≠ v`. -/
public def dSubstRunVarNe (i v u : Term) (hne : Deriv (.neg (.eq i v))) :
    Deriv (.eq (.app (iterComb substStepComb)
      (.pair (substInitState v u (subCmdTerm (codeTermVarTerm i))) (.succ .zero)))
      (substDoneState v u (codeTermVarTerm i))) := by
  have hH : Deriv (.eq (.app headComb (codeTermVarTerm i)) (numeral 1)) := dHeadTagTerm 1 i
  have hT : Deriv (.eq (.app tailComb (codeTermVarTerm i)) i) := dTailTagTerm 1 i
  have hNe' : Deriv (.neg (.eq (.app tailComb (codeTermVarTerm i)) (.app .left (.pair v u)))) :=
    (DerivCtx.negIntro
      (DerivCtx.eqTrans3 (DerivCtx.eqSymm (.ofDeriv hT)) .hyp0 (.ofDeriv (.axLeftPair v u)))
      (.ofDeriv hne)).toDeriv
  have hTA : Deriv (.eq (.app substTermActComb (.pair (.pair v u) (codeTermVarTerm i)))
      (.succ (.pair .zero (consTerm (codeTermVarTerm i) .zero)))) :=
    dEqTrans4 (dAbstract2 _ rfl (.pair v u) (codeTermVarTerm i)) (dIfZeroSucc _ _ _)
      (dEqTrans3 (dCongApp ifZeroComb (dCongPair (.axRefl _) hH)) (dIfZeroSucc _ _ .zero)
        (dIfEqTrue hH _ _))
      (dCongSucc (dCongPair (.axRefl .zero) (dCongSucc (dCongPair (dIfEqFalse hNe' _ _)
        (.axRefl .zero)))))
  have hAct : Deriv (.eq (.app substActionComb (.pair (.pair v u) (subCmdTerm (codeTermVarTerm i))))
      (.succ (.pair .zero (.pair .zero (consTerm (codeTermVarTerm i) .zero))))) :=
    dEqTrans4 (dSubstActionTerm v u (codeTermVarTerm i))
      (dCongApp ifZeroComb (dCongPair (.axRefl _) hTA)) (dIfZeroSucc _ _ _)
      (dCongSucc (dCongPair (.axRefl .zero) (dEqTrans (dCongApp predComb hTA) (dPredSucc _))))
  have hStep : Deriv (.eq (.app substStepComb (substInitState v u (subCmdTerm (codeTermVarTerm i))))
      (substDoneState v u (codeTermVarTerm i))) :=
    dEqTrans (dSubstStepMode0 (Γ := []) (.pair v u) (subCmdTerm (codeTermVarTerm i)) .zero .zero
      .zero (consTerm (codeTermVarTerm i) .zero) (.ofDeriv hAct)).toDeriv
      (dCongSucc (dCongPair (.axRefl _) (dCongPair (dAppendNil .zero)
        (dEqTrans (dAppendCons _ .zero .zero)
          (dCongSucc (dCongPair (.axRefl _) (dAppendNil .zero)))))))
  exact dEqTrans3 (dIterSuccLeft substStepComb _ .zero)
    (dCongApp (iterComb substStepComb) (dCongPair hStep (.axRefl .zero)))
    (dIterZero substStepComb _)

private def dSubstRunUnary {Γ : List Formula}
    (v u cmdParent cmdChild cmdMk resChild resParent t pay : Term)
    (hActP : Deriv (.eq (.app substActionComb (.pair (.pair v u) cmdParent))
      (.succ (.pair .zero (.pair (consTerm cmdChild (consTerm cmdMk .zero)) .zero)))))
    (hActMk : Deriv (.eq (.app substActionComb (.pair (.pair v u) cmdMk))
      (.succ (.pair (numeral 1) pay))))
    (hApply : Deriv (.eq (.app substApply1Comb (.pair pay resChild)) resParent))
    (hChild : DerivCtx Γ (.eq (.app (iterComb substStepComb)
      (.pair (substInitState v u cmdChild) t)) (substDoneState v u resChild))) :
    DerivCtx Γ (.eq (.app (iterComb substStepComb)
      (.pair (substInitState v u cmdParent) (.succ (.succ t))))
      (substDoneState v u resParent)) := by
  have hS1 : Deriv (.eq (.app substStepComb (substInitState v u cmdParent))
      (.succ (.pair (.pair v u) (.pair (consTerm cmdChild (consTerm cmdMk .zero)) .zero)))) :=
    dEqTrans (dSubstStepMode0 (Γ := []) (.pair v u) cmdParent .zero .zero
      (consTerm cmdChild (consTerm cmdMk .zero)) .zero (.ofDeriv hActP)).toDeriv
      (dCongSucc (dCongPair (.axRefl _) (dCongPair
        (dEqTrans (dAppendCons cmdChild (consTerm cmdMk .zero) .zero)
          (dCongSucc (dCongPair (.axRefl cmdChild)
            (dEqTrans (dAppendCons cmdMk .zero .zero)
              (dCongSucc (dCongPair (.axRefl cmdMk) (dAppendNil .zero)))))))
        (dAppendNil .zero))))
  have hMid := dSubstRunFrame v u cmdChild resChild t (consTerm cmdMk .zero) .zero hChild
  have hS2 : Deriv (.eq (.app substStepComb
      (.succ (.pair (.pair v u) (.pair (consTerm cmdMk .zero) (consTerm resChild .zero)))))
      (substDoneState v u resParent)) :=
    dEqTrans (dSubstStepMode1 (Γ := []) (.pair v u) cmdMk .zero resChild .zero pay
      (.ofDeriv hActMk)).toDeriv
      (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axRefl .zero)
        (dCongSucc (dCongPair hApply (.axRefl .zero))))))
  exact DerivCtx.eqTrans4 (.ofDeriv (dIterSuccLeft substStepComb _ (.succ t)))
    (DerivCtx.congApp (iterComb substStepComb)
      (DerivCtx.congPair (.ofDeriv hS1) (.eqRefl (.succ t))))
    (.ofDeriv (dIterSucc substStepComb _ t))
    (DerivCtx.eqTrans (DerivCtx.congApp substStepComb hMid) (.ofDeriv hS2))

private def dSubstRunBinary (v u cmdParent cmd1 cmd2 cmdMk r1 r2 rP t1 t2 pay : Term)
    (hActP : Deriv (.eq (.app substActionComb (.pair (.pair v u) cmdParent))
      (.succ (.pair .zero (.pair (consTerm cmd1 (consTerm cmd2 (consTerm cmdMk .zero))) .zero)))))
    (hActMk : Deriv (.eq (.app substActionComb (.pair (.pair v u) cmdMk))
      (.succ (.pair (numeral 2) pay))))
    (hApply : Deriv (.eq (.app substApply2Comb (.pair pay (.pair r1 r2))) rP))
    (hC1 : Deriv (.eq (.app (iterComb substStepComb) (.pair (substInitState v u cmd1) t1))
      (substDoneState v u r1)))
    (hC2 : Deriv (.eq (.app (iterComb substStepComb) (.pair (substInitState v u cmd2) t2))
      (substDoneState v u r2))) :
    Deriv (.eq (.app (iterComb substStepComb)
      (.pair (substInitState v u cmdParent) (.succ (.succ (.app addComb (.pair t1 t2))))))
      (substDoneState v u rP)) := by
  let w0 : Term := consTerm cmd1 (consTerm cmd2 (consTerm cmdMk .zero))
  have hS1 : Deriv (.eq (.app substStepComb (substInitState v u cmdParent))
      (.succ (.pair (.pair v u) (.pair w0 .zero)))) :=
    dEqTrans (dSubstStepMode0 (Γ := []) (.pair v u) cmdParent .zero .zero w0 .zero
      (.ofDeriv hActP)).toDeriv
      (dCongSucc (dCongPair (.axRefl _) (dCongPair
        (dEqTrans (dAppendCons cmd1 _ .zero) (dCongSucc (dCongPair (.axRefl cmd1)
          (dEqTrans (dAppendCons cmd2 _ .zero) (dCongSucc (dCongPair (.axRefl cmd2)
            (dEqTrans (dAppendCons cmdMk .zero .zero)
              (dCongSucc (dCongPair (.axRefl cmdMk) (dAppendNil .zero))))))))))
        (dAppendNil .zero))))
  have hM1 := (dSubstRunFrame (Γ := []) v u cmd1 r1 t1
    (consTerm cmd2 (consTerm cmdMk .zero)) .zero (.ofDeriv hC1)).toDeriv
  have hM2 := (dSubstRunFrame (Γ := []) v u cmd2 r2 t2
    (consTerm cmdMk .zero) (consTerm r1 .zero) (.ofDeriv hC2)).toDeriv
  have hMid : Deriv (.eq (.app (iterComb substStepComb)
      (.pair (.succ (.pair (.pair v u) (.pair w0 .zero))) (.app addComb (.pair t1 t2))))
      (.succ (.pair (.pair v u)
        (.pair (consTerm cmdMk .zero) (consTerm r2 (consTerm r1 .zero)))))) :=
    dEqTrans3 (dIterAdd substStepComb _ t1 t2)
      (dCongApp (iterComb substStepComb) (dCongPair hM1 (.axRefl t2))) hM2
  have hS2 : Deriv (.eq (.app substStepComb
      (.succ (.pair (.pair v u) (.pair (consTerm cmdMk .zero) (consTerm r2 (consTerm r1 .zero))))))
      (substDoneState v u rP)) :=
    dEqTrans (dSubstStepMode2 (Γ := []) (.pair v u) cmdMk .zero r2 r1 .zero pay
      (.ofDeriv hActMk)).toDeriv
      (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axRefl .zero)
        (dCongSucc (dCongPair hApply (.axRefl .zero))))))
  exact dEqTrans4 (dIterSuccLeft substStepComb _ (.succ (.app addComb (.pair t1 t2))))
    (dCongApp (iterComb substStepComb) (dCongPair hS1 (.axRefl _)))
    (dIterSucc substStepComb _ (.app addComb (.pair t1 t2)))
    (dEqTrans (dCongApp substStepComb hMid) hS2)

private def dSubstActionMkSucc (v u : Term) :
    Deriv (.eq (.app substActionComb (.pair (.pair v u) subCmdMkSucc))
      (.succ (.pair (numeral 1) (.pair .zero .zero)))) := by
  have hH := dHeadTagTerm 2 .zero
  have hNe1 : Deriv (.neg (.eq (.app headComb subCmdMkSucc) (numeral 1))) :=
    (DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv hH)) .hyp0)
      (.ofDeriv (dNumeralNe (by decide : (2 : Nat) ≠ 1)))).toDeriv
  exact dEqTrans4 (dAbstract2 _ rfl (.pair v u) subCmdMkSucc) (dIfZeroSucc _ _ _)
    (dEqTrans3 (dCongApp ifZeroComb (dCongPair (.axRefl _) hH)) (dIfZeroSucc _ _ (numeral 1))
      (dIfEqFalse hNe1 _ _))
    (dIfEqTrue hH _ _)

private def dSubstActionMkPair (v u : Term) :
    Deriv (.eq (.app substActionComb (.pair (.pair v u) subCmdMkPair))
      (.succ (.pair (numeral 2) .zero))) := by
  have hH := dHeadTagTerm 3 .zero
  have hNe1 : Deriv (.neg (.eq (.app headComb subCmdMkPair) (numeral 1))) :=
    (DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv hH)) .hyp0)
      (.ofDeriv (dNumeralNe (by decide : (3 : Nat) ≠ 1)))).toDeriv
  have hNe2 : Deriv (.neg (.eq (.app headComb subCmdMkPair) (numeral 2))) :=
    (DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv hH)) .hyp0)
      (.ofDeriv (dNumeralNe (by decide : (3 : Nat) ≠ 2)))).toDeriv
  exact dEqTrans4 (dAbstract2 _ rfl (.pair v u) subCmdMkPair) (dIfZeroSucc _ _ _)
    (dEqTrans4 (dCongApp ifZeroComb (dCongPair (.axRefl _) hH)) (dIfZeroSucc _ _ (numeral 2))
      (dIfEqFalse hNe1 _ _) (dIfEqFalse hNe2 _ _))
    (dIfEqTrue hH _ _)

private def dSubstActionMkApp (v u cf : Term) :
    Deriv (.eq (.app substActionComb (.pair (.pair v u) (subCmdMkApp cf)))
      (.succ (.pair (numeral 1) (.pair (numeral 2) cf)))) := by
  have hH := dHeadTagTerm 4 cf
  have hNe1 : Deriv (.neg (.eq (.app headComb (subCmdMkApp cf)) (numeral 1))) :=
    (DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv hH)) .hyp0)
      (.ofDeriv (dNumeralNe (by decide : (4 : Nat) ≠ 1)))).toDeriv
  have hNe2 : Deriv (.neg (.eq (.app headComb (subCmdMkApp cf)) (numeral 2))) :=
    (DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv hH)) .hyp0)
      (.ofDeriv (dNumeralNe (by decide : (4 : Nat) ≠ 2)))).toDeriv
  have hNe3 : Deriv (.neg (.eq (.app headComb (subCmdMkApp cf)) (numeral 3))) :=
    (DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv hH)) .hyp0)
      (.ofDeriv (dNumeralNe (by decide : (4 : Nat) ≠ 3)))).toDeriv
  exact dEqTrans4 (dAbstract2 _ rfl (.pair v u) (subCmdMkApp cf)) (dIfZeroSucc _ _ _)
    (dEqTrans4 (dCongApp ifZeroComb (dCongPair (.axRefl _) hH)) (dIfZeroSucc _ _ (numeral 3))
      (dIfEqFalse hNe1 _ _) (dEqTrans (dIfEqFalse hNe2 _ _) (dIfEqFalse hNe3 _ _)))
    (dEqTrans (dIfEqTrue hH _ _)
      (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axRefl _) (dTailTagTerm 4 cf)))))

private def dSubstActionMkEq (v u : Term) :
    Deriv (.eq (.app substActionComb (.pair (.pair v u) subCmdMkEq))
      (.succ (.pair (numeral 2) (numeral 1)))) := by
  have hH := dHeadTagTerm 5 .zero
  have hNe : ∀ k : Nat, 5 ≠ k → Deriv (.neg (.eq (.app headComb subCmdMkEq) (numeral k))) :=
    fun k hk ↦ (DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv hH)) .hyp0)
      (.ofDeriv (dNumeralNe hk))).toDeriv
  exact dEqTrans4 (dAbstract2 _ rfl (.pair v u) subCmdMkEq) (dIfZeroSucc _ _ _)
    (dEqTrans4 (dCongApp ifZeroComb (dCongPair (.axRefl _) hH)) (dIfZeroSucc _ _ (numeral 4))
      (dIfEqFalse (hNe 1 (by decide)) _ _)
      (dEqTrans3 (dIfEqFalse (hNe 2 (by decide)) _ _) (dIfEqFalse (hNe 3 (by decide)) _ _)
        (dIfEqFalse (hNe 4 (by decide)) _ _)))
    (dIfEqTrue hH _ _)

private def dSubstActionMkNeg (v u : Term) :
    Deriv (.eq (.app substActionComb (.pair (.pair v u) subCmdMkNeg))
      (.succ (.pair (numeral 1) (.pair (numeral 1) .zero)))) := by
  have hH := dHeadTagTerm 6 .zero
  have hNe : ∀ k : Nat, 6 ≠ k → Deriv (.neg (.eq (.app headComb subCmdMkNeg) (numeral k))) :=
    fun k hk ↦ (DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv hH)) .hyp0)
      (.ofDeriv (dNumeralNe hk))).toDeriv
  exact dEqTrans4 (dAbstract2 _ rfl (.pair v u) subCmdMkNeg) (dIfZeroSucc _ _ _)
    (dEqTrans4 (dCongApp ifZeroComb (dCongPair (.axRefl _) hH)) (dIfZeroSucc _ _ (numeral 5))
      (dEqTrans (dIfEqFalse (hNe 1 (by decide)) _ _) (dIfEqFalse (hNe 2 (by decide)) _ _))
      (dEqTrans3 (dIfEqFalse (hNe 3 (by decide)) _ _) (dIfEqFalse (hNe 4 (by decide)) _ _)
        (dIfEqFalse (hNe 5 (by decide)) _ _)))
    (dIfEqTrue hH _ _)

private def dSubstActionMkImp (v u : Term) :
    Deriv (.eq (.app substActionComb (.pair (.pair v u) subCmdMkImp))
      (.succ (.pair (numeral 2) (numeral 2)))) := by
  have hH := dHeadTagTerm 7 .zero
  have hNe : ∀ k : Nat, 7 ≠ k → Deriv (.neg (.eq (.app headComb subCmdMkImp) (numeral k))) :=
    fun k hk ↦ (DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv hH)) .hyp0)
      (.ofDeriv (dNumeralNe hk))).toDeriv
  exact dEqTrans4 (dAbstract2 _ rfl (.pair v u) subCmdMkImp) (dIfZeroSucc _ _ _)
    (dEqTrans4 (dCongApp ifZeroComb (dCongPair (.axRefl _) hH)) (dIfZeroSucc _ _ (numeral 6))
      (dEqTrans3 (dIfEqFalse (hNe 1 (by decide)) _ _) (dIfEqFalse (hNe 2 (by decide)) _ _)
        (dIfEqFalse (hNe 3 (by decide)) _ _))
      (dEqTrans3 (dIfEqFalse (hNe 4 (by decide)) _ _) (dIfEqFalse (hNe 5 (by decide)) _ _)
        (dIfEqFalse (hNe 6 (by decide)) _ _)))
    (dIfEqTrue hH _ _)

/-- Compositional contextual run for `codeTermSuccTerm ct`. -/
public def dSubstRunSuccCtx {Γ : List Formula} (ct r t v u : Term)
    (hChild : DerivCtx Γ (.eq (.app (iterComb substStepComb)
      (.pair (substInitState v u (subCmdTerm ct)) t)) (substDoneState v u r))) :
    DerivCtx Γ (.eq (.app (iterComb substStepComb)
      (.pair (substInitState v u (subCmdTerm (codeTermSuccTerm ct))) (.succ (.succ t))))
      (substDoneState v u (codeTermSuccTerm r))) := by
  have hH := dHeadTagTerm 2 ct
  have hNe1 : Deriv (.neg (.eq (.app headComb (codeTermSuccTerm ct)) (numeral 1))) :=
    (DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv hH)) .hyp0)
      (.ofDeriv (dNumeralNe (by decide : (2 : Nat) ≠ 1)))).toDeriv
  have hTA : Deriv (.eq (.app substTermActComb (.pair (.pair v u) (codeTermSuccTerm ct)))
      (.succ (.pair (consTerm (subCmdTerm ct) (consTerm subCmdMkSucc .zero)) .zero))) :=
    dEqTrans4 (dAbstract2 _ rfl (.pair v u) (codeTermSuccTerm ct)) (dIfZeroSucc _ _ _)
      (dEqTrans3 (dCongApp ifZeroComb (dCongPair (.axRefl _) hH)) (dIfZeroSucc _ _ (numeral 1))
        (dIfEqFalse hNe1 _ _))
      (dEqTrans (dIfEqTrue hH _ _)
        (dCongSucc (dCongPair (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _)
          (dTailTagTerm 2 ct))) (.axRefl _))) (.axRefl .zero))))
  have hActP : Deriv (.eq (.app substActionComb (.pair (.pair v u)
      (subCmdTerm (codeTermSuccTerm ct))))
      (.succ (.pair .zero (.pair (consTerm (subCmdTerm ct) (consTerm subCmdMkSucc .zero)) .zero))))
        :=
    dEqTrans4 (dSubstActionTerm v u (codeTermSuccTerm ct))
      (dCongApp ifZeroComb (dCongPair (.axRefl _) hTA)) (dIfZeroSucc _ _ _)
      (dCongSucc (dCongPair (.axRefl .zero) (dEqTrans (dCongApp predComb hTA) (dPredSucc _))))
  have hApp : Deriv (.eq (.app substApply1Comb (.pair (.pair .zero .zero) r))
      (codeTermSuccTerm r)) :=
    dEqTrans3 (dAbstract2 _ rfl (.pair .zero .zero) r)
      (dCongApp ifZeroComb (dCongPair (.axRefl _) (.axLeftPair .zero .zero)))
      (dIfZeroZero _ _)
  exact dSubstRunUnary v u (subCmdTerm (codeTermSuccTerm ct)) (subCmdTerm ct) subCmdMkSucc
    r (codeTermSuccTerm r) t (.pair .zero .zero) hActP (dSubstActionMkSucc v u) hApp hChild

/-- Compositional run for `codeTermSuccTerm ct`. -/
public def dSubstRunSucc (ct r t v u : Term)
    (hChild : Deriv (.eq (.app (iterComb substStepComb)
      (.pair (substInitState v u (subCmdTerm ct)) t)) (substDoneState v u r))) :
    Deriv (.eq (.app (iterComb substStepComb)
      (.pair (substInitState v u (subCmdTerm (codeTermSuccTerm ct))) (.succ (.succ t))))
      (substDoneState v u (codeTermSuccTerm r))) :=
  (dSubstRunSuccCtx (Γ := []) ct r t v u (.ofDeriv hChild)).toDeriv

/-- Compositional run for `codeTermPairTerm c₁ c₂`. -/
public def dSubstRunPair (c₁ r₁ t₁ c₂ r₂ t₂ v u : Term)
    (h1 : Deriv (.eq (.app (iterComb substStepComb) (.pair (substInitState v u (subCmdTerm c₁)) t₁))
      (substDoneState v u r₁)))
    (h2 : Deriv (.eq (.app (iterComb substStepComb) (.pair (substInitState v u (subCmdTerm c₂)) t₂))
      (substDoneState v u r₂))) :
    Deriv (.eq (.app (iterComb substStepComb)
      (.pair (substInitState v u (subCmdTerm (codeTermPairTerm c₁ c₂)))
        (.succ (.succ (.app addComb (.pair t₁ t₂))))))
      (substDoneState v u (codeTermPairTerm r₁ r₂))) := by
  have hH := dHeadTagTerm 3 (.pair c₁ c₂)
  have hNe : ∀ k : Nat, 3 ≠ k →
      Deriv (.neg (.eq (.app headComb (codeTermPairTerm c₁ c₂)) (numeral k))) :=
    fun k hk ↦ (DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv hH)) .hyp0)
      (.ofDeriv (dNumeralNe hk))).toDeriv
  have hTL : Deriv (.eq (.app .left (.app tailComb (codeTermPairTerm c₁ c₂))) c₁) :=
    dEqTrans (dCongApp .left (dTailTagTerm 3 (.pair c₁ c₂))) (.axLeftPair c₁ c₂)
  have hTR : Deriv (.eq (.app .right (.app tailComb (codeTermPairTerm c₁ c₂))) c₂) :=
    dEqTrans (dCongApp .right (dTailTagTerm 3 (.pair c₁ c₂))) (.axRightPair c₁ c₂)
  have hTA : Deriv (.eq (.app substTermActComb (.pair (.pair v u) (codeTermPairTerm c₁ c₂)))
      (.succ (.pair (consTerm (subCmdTerm c₁) (consTerm (subCmdTerm c₂)
        (consTerm subCmdMkPair .zero))) .zero))) :=
    dEqTrans4 (dAbstract2 _ rfl (.pair v u) (codeTermPairTerm c₁ c₂)) (dIfZeroSucc _ _ _)
      (dEqTrans4 (dCongApp ifZeroComb (dCongPair (.axRefl _) hH)) (dIfZeroSucc _ _ (numeral 2))
        (dIfEqFalse (hNe 1 (by decide)) _ _) (dIfEqFalse (hNe 2 (by decide)) _ _))
      (dEqTrans (dIfEqTrue hH _ _)
        (dCongSucc (dCongPair (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _) hTL))
          (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _) hTR)) (.axRefl _)))))
          (.axRefl .zero))))
  have hActP : Deriv (.eq (.app substActionComb (.pair (.pair v u)
      (subCmdTerm (codeTermPairTerm c₁ c₂))))
      (.succ (.pair .zero (.pair (consTerm (subCmdTerm c₁) (consTerm (subCmdTerm c₂)
        (consTerm subCmdMkPair .zero))) .zero)))) :=
    dEqTrans4 (dSubstActionTerm v u (codeTermPairTerm c₁ c₂))
      (dCongApp ifZeroComb (dCongPair (.axRefl _) hTA)) (dIfZeroSucc _ _ _)
      (dCongSucc (dCongPair (.axRefl .zero) (dEqTrans (dCongApp predComb hTA) (dPredSucc _))))
  have hApp : Deriv (.eq (.app substApply2Comb (.pair .zero (.pair r₁ r₂)))
      (codeTermPairTerm r₁ r₂)) :=
    dEqTrans3 (dAbstract2 _ rfl .zero (.pair r₁ r₂)) (dIfZeroZero _ _)
      (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axLeftPair r₁ r₂) (.axRightPair r₁ r₂))))
  exact dSubstRunBinary v u (subCmdTerm (codeTermPairTerm c₁ c₂)) (subCmdTerm c₁) (subCmdTerm c₂)
    subCmdMkPair r₁ r₂ (codeTermPairTerm r₁ r₂) t₁ t₂ .zero hActP (dSubstActionMkPair v u)
    hApp h1 h2

/-- Compositional run for `codeTermAppTerm cf ct`. -/
public def dSubstRunApp (cf ct r t v u : Term)
    (hChild : Deriv (.eq (.app (iterComb substStepComb)
      (.pair (substInitState v u (subCmdTerm ct)) t)) (substDoneState v u r))) :
    Deriv (.eq (.app (iterComb substStepComb)
      (.pair (substInitState v u (subCmdTerm (codeTermAppTerm cf ct))) (.succ (.succ t))))
      (substDoneState v u (codeTermAppTerm cf r))) := by
  have hH := dHeadTagTerm 4 (.pair cf ct)
  have hNe : ∀ k : Nat, 4 ≠ k →
      Deriv (.neg (.eq (.app headComb (codeTermAppTerm cf ct)) (numeral k))) :=
    fun k hk ↦ (DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv hH)) .hyp0)
      (.ofDeriv (dNumeralNe hk))).toDeriv
  have hTL : Deriv (.eq (.app .left (.app tailComb (codeTermAppTerm cf ct))) cf) :=
    dEqTrans (dCongApp .left (dTailTagTerm 4 (.pair cf ct))) (.axLeftPair cf ct)
  have hTR : Deriv (.eq (.app .right (.app tailComb (codeTermAppTerm cf ct))) ct) :=
    dEqTrans (dCongApp .right (dTailTagTerm 4 (.pair cf ct))) (.axRightPair cf ct)
  have hTA : Deriv (.eq (.app substTermActComb (.pair (.pair v u) (codeTermAppTerm cf ct)))
      (.succ (.pair (consTerm (subCmdTerm ct) (consTerm (subCmdMkApp cf) .zero)) .zero))) :=
    dEqTrans4 (dAbstract2 _ rfl (.pair v u) (codeTermAppTerm cf ct)) (dIfZeroSucc _ _ _)
      (dEqTrans4 (dCongApp ifZeroComb (dCongPair (.axRefl _) hH)) (dIfZeroSucc _ _ (numeral 3))
        (dIfEqFalse (hNe 1 (by decide)) _ _)
        (dEqTrans (dIfEqFalse (hNe 2 (by decide)) _ _) (dIfEqFalse (hNe 3 (by decide)) _ _)))
      (dEqTrans (dIfEqTrue hH _ _)
        (dCongSucc (dCongPair (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _) hTR))
          (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _) hTL)) (.axRefl .zero)))))
          (.axRefl .zero))))
  have hActP : Deriv (.eq (.app substActionComb (.pair (.pair v u)
      (subCmdTerm (codeTermAppTerm cf ct))))
      (.succ (.pair .zero (.pair (consTerm (subCmdTerm ct)
        (consTerm (subCmdMkApp cf) .zero)) .zero)))) :=
    dEqTrans4 (dSubstActionTerm v u (codeTermAppTerm cf ct))
      (dCongApp ifZeroComb (dCongPair (.axRefl _) hTA)) (dIfZeroSucc _ _ _)
      (dCongSucc (dCongPair (.axRefl .zero) (dEqTrans (dCongApp predComb hTA) (dPredSucc _))))
  have hK : Deriv (.eq (.app .left (.pair (numeral 2) cf)) (numeral 2)) :=
    .axLeftPair (numeral 2) cf
  have hKNe1 : Deriv (.neg (.eq (.app .left (.pair (numeral 2) cf)) (numeral 1))) :=
    (DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv hK)) .hyp0)
      (.ofDeriv (dNumeralNe (by decide : (2 : Nat) ≠ 1)))).toDeriv
  have hApp : Deriv (.eq (.app substApply1Comb (.pair (.pair (numeral 2) cf) r))
      (codeTermAppTerm cf r)) :=
    dEqTrans4 (dAbstract2 _ rfl (.pair (numeral 2) cf) r)
      (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _) hK)) (dIfZeroSucc _ _ (numeral 1)))
      (dIfEqFalse hKNe1 _ _)
      (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axRightPair (numeral 2) cf) (.axRefl r))))
  exact (dSubstRunUnary (Γ := []) v u (subCmdTerm (codeTermAppTerm cf ct)) (subCmdTerm ct)
    (subCmdMkApp cf) r (codeTermAppTerm cf r) t (.pair (numeral 2) cf) hActP
    (dSubstActionMkApp v u cf) hApp (.ofDeriv hChild)).toDeriv

/-- Compositional run for `codeFormEqTerm c₁ c₂`. -/
public def dSubstRunEq (c₁ r₁ t₁ c₂ r₂ t₂ v u : Term)
    (h1 : Deriv (.eq (.app (iterComb substStepComb) (.pair (substInitState v u (subCmdTerm c₁)) t₁))
      (substDoneState v u r₁)))
    (h2 : Deriv (.eq (.app (iterComb substStepComb) (.pair (substInitState v u (subCmdTerm c₂)) t₂))
      (substDoneState v u r₂))) :
    Deriv (.eq (.app (iterComb substStepComb)
      (.pair (substInitState v u (subCmdForm (codeFormEqTerm c₁ c₂)))
        (.succ (.succ (.app addComb (.pair t₁ t₂))))))
      (substDoneState v u (codeFormEqTerm r₁ r₂))) := by
  have hH := dHeadTagTerm 2 (.pair c₁ c₂)
  have hTL : Deriv (.eq (.app .left (.app tailComb (codeFormEqTerm c₁ c₂))) c₁) :=
    dEqTrans (dCongApp .left (dTailTagTerm 2 (.pair c₁ c₂))) (.axLeftPair c₁ c₂)
  have hTR : Deriv (.eq (.app .right (.app tailComb (codeFormEqTerm c₁ c₂))) c₂) :=
    dEqTrans (dCongApp .right (dTailTagTerm 2 (.pair c₁ c₂))) (.axRightPair c₁ c₂)
  have hFA : Deriv (.eq (.app substFormActComb (codeFormEqTerm c₁ c₂))
      (.succ (.pair (consTerm (subCmdTerm c₁) (consTerm (subCmdTerm c₂)
        (consTerm subCmdMkEq .zero))) .zero))) :=
    dEqTrans4 (dAbstract _ rfl (codeFormEqTerm c₁ c₂)) (dIfZeroSucc _ _ _) (dIfEqTrue hH _ _)
      (dCongSucc (dCongPair (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _) hTL))
        (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _) hTR)) (.axRefl _)))))
        (.axRefl .zero)))
  have hActP : Deriv (.eq (.app substActionComb (.pair (.pair v u)
      (subCmdForm (codeFormEqTerm c₁ c₂))))
      (.succ (.pair .zero (.pair (consTerm (subCmdTerm c₁) (consTerm (subCmdTerm c₂)
        (consTerm subCmdMkEq .zero))) .zero)))) :=
    dEqTrans4 (dSubstActionForm v u (codeFormEqTerm c₁ c₂))
      (dCongApp ifZeroComb (dCongPair (.axRefl _) hFA)) (dIfZeroSucc _ _ _)
      (dCongSucc (dCongPair (.axRefl .zero) (dEqTrans (dCongApp predComb hFA) (dPredSucc _))))
  have hApp : Deriv (.eq (.app substApply2Comb (.pair (numeral 1) (.pair r₁ r₂)))
      (codeFormEqTerm r₁ r₂)) :=
    dEqTrans4 (dAbstract2 _ rfl (numeral 1) (.pair r₁ r₂)) (dIfZeroSucc _ _ .zero)
      (dIfEqTrue (.axRefl (numeral 1)) _ _)
      (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axLeftPair r₁ r₂) (.axRightPair r₁ r₂))))
  exact dSubstRunBinary v u (subCmdForm (codeFormEqTerm c₁ c₂)) (subCmdTerm c₁) (subCmdTerm c₂)
    subCmdMkEq r₁ r₂ (codeFormEqTerm r₁ r₂) t₁ t₂ (numeral 1) hActP (dSubstActionMkEq v u)
    hApp h1 h2

/-- Compositional run for `codeFormNegTerm cA`. -/
public def dSubstRunNeg (cA r t v u : Term)
    (hChild : Deriv (.eq (.app (iterComb substStepComb)
      (.pair (substInitState v u (subCmdForm cA)) t)) (substDoneState v u r))) :
    Deriv (.eq (.app (iterComb substStepComb)
      (.pair (substInitState v u (subCmdForm (codeFormNegTerm cA))) (.succ (.succ t))))
      (substDoneState v u (codeFormNegTerm r))) := by
  have hH := dHeadTagTerm 3 cA
  have hNe2 : Deriv (.neg (.eq (.app headComb (codeFormNegTerm cA)) (numeral 2))) :=
    (DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv hH)) .hyp0)
      (.ofDeriv (dNumeralNe (by decide : (3 : Nat) ≠ 2)))).toDeriv
  have hFA : Deriv (.eq (.app substFormActComb (codeFormNegTerm cA))
      (.succ (.pair (consTerm (subCmdForm cA) (consTerm subCmdMkNeg .zero)) .zero))) :=
    dEqTrans4 (dAbstract _ rfl (codeFormNegTerm cA)) (dIfZeroSucc _ _ _)
      (dIfEqFalse hNe2 _ _)
      (dEqTrans (dIfEqTrue hH _ _)
        (dCongSucc (dCongPair (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _)
          (dTailTagTerm 3 cA))) (.axRefl _))) (.axRefl .zero))))
  have hActP : Deriv (.eq (.app substActionComb (.pair (.pair v u)
      (subCmdForm (codeFormNegTerm cA))))
      (.succ (.pair .zero (.pair (consTerm (subCmdForm cA) (consTerm subCmdMkNeg .zero)) .zero))))
        :=
    dEqTrans4 (dSubstActionForm v u (codeFormNegTerm cA))
      (dCongApp ifZeroComb (dCongPair (.axRefl _) hFA)) (dIfZeroSucc _ _ _)
      (dCongSucc (dCongPair (.axRefl .zero) (dEqTrans (dCongApp predComb hFA) (dPredSucc _))))
  have hK : Deriv (.eq (.app .left (.pair (numeral 1) .zero)) (numeral 1)) :=
    .axLeftPair (numeral 1) .zero
  have hApp : Deriv (.eq (.app substApply1Comb (.pair (.pair (numeral 1) .zero) r))
      (codeFormNegTerm r)) :=
    dEqTrans3 (dAbstract2 _ rfl (.pair (numeral 1) .zero) r)
      (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _) hK)) (dIfZeroSucc _ _ .zero))
      (dIfEqTrue hK _ _)
  exact (dSubstRunUnary (Γ := []) v u (subCmdForm (codeFormNegTerm cA)) (subCmdForm cA) subCmdMkNeg
    r (codeFormNegTerm r) t (.pair (numeral 1) .zero) hActP (dSubstActionMkNeg v u) hApp
    (.ofDeriv hChild)).toDeriv

/-- Compositional run for `codeFormImpTerm cA cB`. -/
public def dSubstRunImp (cA rA tA cB rB tB v u : Term)
    (h1 : Deriv (.eq (.app (iterComb substStepComb) (.pair (substInitState v u (subCmdForm cA)) tA))
      (substDoneState v u rA)))
    (h2 : Deriv (.eq (.app (iterComb substStepComb) (.pair (substInitState v u (subCmdForm cB)) tB))
      (substDoneState v u rB))) :
    Deriv (.eq (.app (iterComb substStepComb)
      (.pair (substInitState v u (subCmdForm (codeFormImpTerm cA cB)))
        (.succ (.succ (.app addComb (.pair tA tB))))))
      (substDoneState v u (codeFormImpTerm rA rB))) := by
  have hH := dHeadTagTerm 4 (.pair cA cB)
  have hNe2 : Deriv (.neg (.eq (.app headComb (codeFormImpTerm cA cB)) (numeral 2))) :=
    (DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv hH)) .hyp0)
      (.ofDeriv (dNumeralNe (by decide : (4 : Nat) ≠ 2)))).toDeriv
  have hNe3 : Deriv (.neg (.eq (.app headComb (codeFormImpTerm cA cB)) (numeral 3))) :=
    (DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv hH)) .hyp0)
      (.ofDeriv (dNumeralNe (by decide : (4 : Nat) ≠ 3)))).toDeriv
  have hTL : Deriv (.eq (.app .left (.app tailComb (codeFormImpTerm cA cB))) cA) :=
    dEqTrans (dCongApp .left (dTailTagTerm 4 (.pair cA cB))) (.axLeftPair cA cB)
  have hTR : Deriv (.eq (.app .right (.app tailComb (codeFormImpTerm cA cB))) cB) :=
    dEqTrans (dCongApp .right (dTailTagTerm 4 (.pair cA cB))) (.axRightPair cA cB)
  have hFA : Deriv (.eq (.app substFormActComb (codeFormImpTerm cA cB))
      (.succ (.pair (consTerm (subCmdForm cA) (consTerm (subCmdForm cB)
        (consTerm subCmdMkImp .zero))) .zero))) :=
    dEqTrans4 (dAbstract _ rfl (codeFormImpTerm cA cB)) (dIfZeroSucc _ _ _)
      (dEqTrans (dIfEqFalse hNe2 _ _) (dIfEqFalse hNe3 _ _))
      (dEqTrans (dIfEqTrue hH _ _)
        (dCongSucc (dCongPair (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _) hTL))
          (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _) hTR)) (.axRefl _)))))
          (.axRefl .zero))))
  have hActP : Deriv (.eq (.app substActionComb (.pair (.pair v u)
      (subCmdForm (codeFormImpTerm cA cB))))
      (.succ (.pair .zero (.pair (consTerm (subCmdForm cA) (consTerm (subCmdForm cB)
        (consTerm subCmdMkImp .zero))) .zero)))) :=
    dEqTrans4 (dSubstActionForm v u (codeFormImpTerm cA cB))
      (dCongApp ifZeroComb (dCongPair (.axRefl _) hFA)) (dIfZeroSucc _ _ _)
      (dCongSucc (dCongPair (.axRefl .zero) (dEqTrans (dCongApp predComb hFA) (dPredSucc _))))
  have hApp : Deriv (.eq (.app substApply2Comb (.pair (numeral 2) (.pair rA rB)))
      (codeFormImpTerm rA rB)) :=
    dEqTrans4 (dAbstract2 _ rfl (numeral 2) (.pair rA rB)) (dIfZeroSucc _ _ (numeral 1))
      (dIfEqFalse (dNumeralNe (by decide : (2 : Nat) ≠ 1)) _ _)
      (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axLeftPair rA rB) (.axRightPair rA rB))))
  exact dSubstRunBinary v u (subCmdForm (codeFormImpTerm cA cB)) (subCmdForm cA) (subCmdForm cB)
    subCmdMkImp rA rB (codeFormImpTerm rA rB) tA tB (numeral 2) hActP (dSubstActionMkImp v u)
    hApp h1 h2

end Papers.arxiv_2606_12462
