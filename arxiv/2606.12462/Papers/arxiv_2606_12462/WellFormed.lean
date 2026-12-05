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

public import Papers.arxiv_2606_12462.Coding

/-!
# Strict Stack-Machine Well-Formedness Recognizers for AST Codes

Builds the strict stack-machine well-formedness recognizers `isFunComb`, `isTermComb`, and
`isFormulaComb` inside Guard's Basic Recursive Arithmetic `T`, proves internal closure under all
constructors (including `numComb`) via `dStrictFrame`, and proves meta-level soundness and
completeness (`evalFun isFunComb c = 0 ↔ ∃ f, codeFun f = c`, and similarly for `Term` and
`Formula`).

## Main definitions

- `wfTaskTerm`, `wfExpandComb`, `wfStepComb`, `wfFrameComb`
- `isFunComb`, `isTermComb`, `isFormulaComb`

## Main results

- `dWfStepFrame`
- `dIsFunZero`, `dIsFunSucc`, `dIsFunLeft`, `dIsFunRight`, `dIsFunPair`, `dIsFunComp`, `dIsFunPrec`
- `dIsTermZero`, `dIsTermVar`, `dIsTermSucc`, `dIsTermPair`, `dIsTermApp`, `dIsTermNum`
- `dIsFormEq`, `dIsFormNeg`, `dIsFormImp`
- `evalFun_isFunComb_eq_zero_iff`, `evalFun_isTermComb_eq_zero_iff`,
  `evalFun_isFormulaComb_eq_zero_iff`
-/

public section

namespace Papers.arxiv_2606_12462

/-! ### Section 3: Strict Stack Machine for Well-Formed AST Codes -/

/-- Task code for the well-formedness stack: `0` = `Fun`, `1` = `Term`, `2` = `Formula`. -/
@[expose]
public def wfTaskTerm (kind : Nat) (c : Term) : Term :=
  consTerm (numeral kind) c

/-- Child-task expansion for `Fun` codes `⟨tag, body⟩`: returns `O` on error or `s delta`. -/
public def wfFunExpandComb : Fun :=
  abstract2 (.app ifZeroComb (.pair
    (.pair (.app ifZeroComb (.pair (.pair (.succ .zero) .zero) (.var 1)))
      (.app ifZeroComb (.pair
        (.pair (.succ (consTerm (wfTaskTerm 0 (.app .left (.var 1)))
          (consTerm (wfTaskTerm 0 (.app .right (.var 1))) .zero))) .zero)
        (.app subComb (.pair (.var 0) (numeral 6))))))
    (.app subComb (.pair (.var 0) (numeral 3)))))

/-- Child-task expansion for `Term` codes `⟨tag, body⟩`: returns `O` on error or `s delta`. -/
public def wfTermExpandComb : Fun :=
  abstract2 (.app ifZeroComb (.pair
    (.pair (.app ifZeroComb (.pair (.pair (.succ .zero) .zero) (.var 1)))
      (.app ifZeroComb (.pair
        (.pair (.succ .zero)
          (.app ifZeroComb (.pair
            (.pair (.succ (consTerm (wfTaskTerm 1 (.var 1)) .zero))
              (.app ifZeroComb (.pair
                (.pair (.succ (consTerm (wfTaskTerm 1 (.app .left (.var 1)))
                  (consTerm (wfTaskTerm 1 (.app .right (.var 1))) .zero)))
                  (.app ifZeroComb (.pair
                    (.pair (.succ (consTerm (wfTaskTerm 0 (.app .left (.var 1)))
                      (consTerm (wfTaskTerm 1 (.app .right (.var 1))) .zero))) .zero)
                    (.app eq0Comb (.pair (.var 0) (numeral 4))))))
                (.app eq0Comb (.pair (.var 0) (numeral 3))))))
            (.app eq0Comb (.pair (.var 0) (numeral 2))))))
        (.app eq0Comb (.pair (.var 0) (numeral 1))))))
    (.var 0)))

/-- Child-task expansion for `Formula` codes `⟨tag, body⟩`: returns `O` on error or `s delta`. -/
public def wfFormExpandComb : Fun :=
  abstract2 (.app ifZeroComb (.pair
    (.pair (.succ (consTerm (wfTaskTerm 1 (.app .left (.var 1)))
      (consTerm (wfTaskTerm 1 (.app .right (.var 1))) .zero)))
      (.app ifZeroComb (.pair
        (.pair (.succ (consTerm (wfTaskTerm 2 (.var 1)) .zero))
          (.app ifZeroComb (.pair
            (.pair (.succ (consTerm (wfTaskTerm 2 (.app .left (.var 1)))
              (consTerm (wfTaskTerm 2 (.app .right (.var 1))) .zero))) .zero)
            (.app eq0Comb (.pair (.var 0) (numeral 4))))))
        (.app eq0Comb (.pair (.var 0) (numeral 3))))))
    (.app eq0Comb (.pair (.var 0) (numeral 2)))))

/-- Single-task expansion combinator `wfExpandComb · task`: returns `O` on error or `s delta`. -/
public def wfExpandComb : Fun :=
  let kind : Term := .app headComb (.var 0)
  let c : Term := .app tailComb (.var 0)
  let tb : Term := .pair (.app headComb c) (.app tailComb c)
  abstract (.app ifZeroComb (.pair
    (.pair .zero
      (.app ifZeroComb (.pair
        (.pair (.app wfFunExpandComb tb)
          (.app ifZeroComb (.pair
            (.pair (.app wfTermExpandComb tb)
              (.app ifZeroComb (.pair (.pair (.app wfFormExpandComb tb) .zero)
                (.app eq0Comb (.pair kind (numeral 2))))))
            (.app eq0Comb (.pair kind (numeral 1))))))
        kind)))
    c))

/-- Helper: `wfExpandComb (wfTaskTerm 0 (tagTerm tag body)) = wfFunExpandComb ⟨k_tag, body⟩`. -/
public def dWfExpandFun (tag : Nat) (body : Term) :
    Deriv (.eq (.app wfExpandComb (wfTaskTerm 0 (tagTerm tag body)))
      (.app wfFunExpandComb (.pair (numeral tag) body))) := by
  let task := wfTaskTerm 0 (tagTerm tag body)
  have hK : Deriv (.eq (.app headComb task) .zero) := dHeadCons .zero (tagTerm tag body)
  have hC : Deriv (.eq (.app tailComb task) (tagTerm tag body)) :=
    dTailCons .zero (tagTerm tag body)
  have hTB : Deriv (.eq (.pair (.app headComb (.app tailComb task))
      (.app tailComb (.app tailComb task))) (.pair (numeral tag) body)) :=
    dCongPair (dEqTrans (dCongApp headComb hC) (dHeadTagTerm tag body))
      (dEqTrans (dCongApp tailComb hC) (dTailTagTerm tag body))
  exact dEqTrans4 (dAbstract _ rfl task)
    (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _) hC)) (dIfZeroSucc _ _ _))
    (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _) hK)) (dIfZeroZero _ _))
    (dCongApp wfFunExpandComb hTB)

/-- Helper: `wfExpandComb (wfTaskTerm 1 (tagTerm tag body)) = wfTermExpandComb ⟨k_tag, body⟩`. -/
public def dWfExpandTerm (tag : Nat) (body : Term) :
    Deriv (.eq (.app wfExpandComb (wfTaskTerm 1 (tagTerm tag body)))
      (.app wfTermExpandComb (.pair (numeral tag) body))) := by
  let task := wfTaskTerm 1 (tagTerm tag body)
  have hK : Deriv (.eq (.app headComb task) (.succ .zero)) :=
    dHeadCons (.succ .zero) (tagTerm tag body)
  have hC : Deriv (.eq (.app tailComb task) (tagTerm tag body)) :=
    dTailCons (.succ .zero) (tagTerm tag body)
  have hTB : Deriv (.eq (.pair (.app headComb (.app tailComb task))
      (.app tailComb (.app tailComb task))) (.pair (numeral tag) body)) :=
    dCongPair (dEqTrans (dCongApp headComb hC) (dHeadTagTerm tag body))
      (dEqTrans (dCongApp tailComb hC) (dTailTagTerm tag body))
  exact dEqTrans4 (dAbstract _ rfl task)
    (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _) hC)) (dIfZeroSucc _ _ _))
    (dEqTrans3 (dCongApp ifZeroComb (dCongPair (.axRefl _) hK)) (dIfZeroSucc _ _ .zero)
      (dIfEqTrue hK _ _))
    (dCongApp wfTermExpandComb hTB)

/-- Helper: `wfExpandComb (wfTaskTerm 2 (tagTerm tag body)) = wfFormExpandComb ⟨k_tag, body⟩`. -/
public def dWfExpandForm (tag : Nat) (body : Term) :
    Deriv (.eq (.app wfExpandComb (wfTaskTerm 2 (tagTerm tag body)))
      (.app wfFormExpandComb (.pair (numeral tag) body))) := by
  let task := wfTaskTerm 2 (tagTerm tag body)
  have hK : Deriv (.eq (.app headComb task) (numeral 2)) :=
    dHeadCons (numeral 2) (tagTerm tag body)
  have hC : Deriv (.eq (.app tailComb task) (tagTerm tag body)) :=
    dTailCons (numeral 2) (tagTerm tag body)
  have hTB : Deriv (.eq (.pair (.app headComb (.app tailComb task))
      (.app tailComb (.app tailComb task))) (.pair (numeral tag) body)) :=
    dCongPair (dEqTrans (dCongApp headComb hC) (dHeadTagTerm tag body))
      (dEqTrans (dCongApp tailComb hC) (dTailTagTerm tag body))
  have hKNe1 : Deriv (.neg (.eq (.app headComb task) (numeral 1))) :=
    (DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv hK)) .hyp0)
      (.ofDeriv (dNumeralNe (by decide : (2 : Nat) ≠ 1)))).toDeriv
  exact dEqTrans4 (dAbstract _ rfl task)
    (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _) hC)) (dIfZeroSucc _ _ _))
    (dEqTrans4 (dCongApp ifZeroComb (dCongPair (.axRefl _) hK)) (dIfZeroSucc _ _ (.succ .zero))
      (dIfEqFalse hKNe1 _ _) (dIfEqTrue hK _ _))
    (dCongApp wfFormExpandComb hTB)

/-- Strict one-step transition `wfStepComb`:
maps `O ↦ O`, `s O ↦ O`, and `s (cons task rest) ↦ if wfExpand task = O then O
else s (append (pred (wfExpand task)) rest)`. -/
public def wfStepComb : Fun :=
  let w : Term := .app predComb (.var 0)
  let res : Term := .app wfExpandComb (.app headComb w)
  abstract (.app ifZeroComb (.pair
    (.pair .zero
      (.app ifZeroComb (.pair
        (.pair .zero
          (.app ifZeroComb (.pair
            (.pair .zero (.succ (.app appendComb (.pair (.app predComb res) (.app tailComb w)))))
            res)))
        w)))
    (.var 0)))

/-- `wfStepComb · O = O` in `T`. -/
public def dWfStepErr : Deriv (.eq (.app wfStepComb .zero) .zero) :=
  dEqTrans (dAbstract _ rfl .zero) (dIfZeroZero _ _)

/-- `wfStepComb · (s O) = O` in `T`. -/
public def dWfStepDone : Deriv (.eq (.app wfStepComb (.succ .zero)) .zero) :=
  dEqTrans4 (dAbstract _ rfl (.succ .zero))
    (dIfZeroSucc _ _ .zero)
    (dCongApp ifZeroComb (dCongPair (.axRefl _) (dPredSucc .zero)))
    (dIfZeroZero _ _)

/-- One-step reduction of `wfStepComb` on `s (cons task rest)` when
`wfExpandComb task = s delta`. -/
public def dWfStepCons (task rest delta : Term)
    (hExp : Deriv (.eq (.app wfExpandComb task) (.succ delta))) :
    Deriv (.eq (.app wfStepComb (.succ (consTerm task rest)))
      (.succ (.app appendComb (.pair delta rest)))) := by
  let w : Term := .app predComb (.succ (consTerm task rest))
  have hw : Deriv (.eq w (consTerm task rest)) := dPredSucc (consTerm task rest)
  have hHd : Deriv (.eq (.app headComb w) task) :=
    dEqTrans (dCongApp headComb hw) (dHeadCons task rest)
  have hTl : Deriv (.eq (.app tailComb w) rest) :=
    dEqTrans (dCongApp tailComb hw) (dTailCons task rest)
  have hRes : Deriv (.eq (.app wfExpandComb (.app headComb w)) (.succ delta)) :=
    dEqTrans (dCongApp wfExpandComb hHd) hExp
  exact dEqTrans4 (dAbstract _ rfl (.succ (consTerm task rest)))
    (dIfZeroSucc _ _ (consTerm task rest))
    (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _) hw)) (dIfZeroSucc _ _ _))
    (dEqTrans3 (dCongApp ifZeroComb (dCongPair (.axRefl _) hRes))
      (dIfZeroSucc _ _ delta)
      (dCongSucc (dCongApp appendComb (dCongPair
        (dEqTrans (dCongApp predComb hRes) (dPredSucc delta)) hTl))))

/-- Stack-framing combinator `wfFrameComb ⟨st, ctx⟩`: appends `ctx` to the work stack. -/
public def wfFrameComb : Fun :=
  abstract2 (.app ifZeroComb (.pair
    (.pair .zero (.succ (.app appendComb (.pair (.app predComb (.var 0)) (.var 1)))))
    (.var 0)))

/-- `wfFrameComb ⟨s w, ctx⟩ = s (appendComb ⟨w, ctx⟩)` in `T`. -/
public def dWfFrameState (w ctx : Term) :
    Deriv (.eq (.app wfFrameComb (.pair (.succ w) ctx))
      (.succ (.app appendComb (.pair w ctx)))) :=
  dEqTrans3 (dAbstract2 _ rfl (.succ w) ctx)
    (dIfZeroSucc _ _ w)
    (dCongSucc (dCongApp appendComb (dCongPair (dPredSucc w) (.axRefl ctx))))

/-- Single-step framing property for `wfStepComb` (zero AST case-splitting via `dAppendAssoc`). -/
public def dWfStepFrame (s ctx : Term) :
    Deriv (.imp (.neg (.eq (.app wfStepComb s) .zero))
      (.eq (.app wfStepComb (.app wfFrameComb (.pair s ctx)))
        (.app wfFrameComb (.pair (.app wfStepComb s) ctx)))) := by
  let Γ : List Formula := [.neg (.eq (.app wfStepComb s) .zero)]
  have hsNe0 : DerivCtx Γ (.neg (.eq s .zero)) :=
    DerivCtx.negIntro
      (DerivCtx.eqTrans (DerivCtx.congApp wfStepComb .hyp0) (.ofDeriv dWfStepErr)) .hyp1
  let w : Term := .app pred2Comb (.pair .zero s)
  have hsEq : DerivCtx Γ (.eq s (.succ w)) := .mp (.ofDeriv (dZeroOrSucc s)) hsNe0
  have hwNe0 : DerivCtx Γ (.neg (.eq w .zero)) :=
    DerivCtx.negIntro
      (DerivCtx.eqTrans3 (DerivCtx.congApp wfStepComb hsEq.shift)
        (DerivCtx.congApp wfStepComb (DerivCtx.congSucc .hyp0)) (.ofDeriv dWfStepDone))
      .hyp1
  let p : Term := .app pred2Comb (.pair .zero w)
  have hwEq : DerivCtx Γ (.eq w (.succ p)) := .mp (.ofDeriv (dZeroOrSucc w)) hwNe0
  let task : Term := .app .left p
  let rest : Term := .app .right p
  have hwCons : DerivCtx Γ (.eq w (consTerm task rest)) :=
    DerivCtx.eqTrans hwEq (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight p))))
  have hsCons : DerivCtx Γ (.eq s (.succ (consTerm task rest))) :=
    DerivCtx.eqTrans hsEq (DerivCtx.congSucc hwCons)
  -- Unfold `wfStepComb` on `s = s (cons task rest)`
  let wS : Term := .app predComb (.succ (consTerm task rest))
  have hwS : Deriv (.eq wS (consTerm task rest)) := dPredSucc (consTerm task rest)
  have hHdS : Deriv (.eq (.app headComb wS) task) :=
    dEqTrans (dCongApp headComb hwS) (dHeadCons task rest)
  have hTlS : Deriv (.eq (.app tailComb wS) rest) :=
    dEqTrans (dCongApp tailComb hwS) (dTailCons task rest)
  have hExpNe0 : DerivCtx Γ (.neg (.eq (.app wfExpandComb task) .zero)) := by
    refine DerivCtx.negIntro ?_ .hyp1
    have hRes0 : DerivCtx (.eq (.app wfExpandComb task) .zero :: Γ)
        (.eq (.app wfExpandComb (.app headComb wS)) .zero) :=
      DerivCtx.eqTrans (DerivCtx.congApp wfExpandComb (.ofDeriv hHdS)) .hyp0
    exact DerivCtx.eqTrans4 (DerivCtx.congApp wfStepComb hsCons.shift)
      (.ofDeriv (dAbstract _ rfl (.succ (consTerm task rest))))
      (DerivCtx.eqTrans (.ofDeriv (dIfZeroSucc _ _ (consTerm task rest)))
        (DerivCtx.eqTrans
          (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) (.ofDeriv hwS)))
          (.ofDeriv (dIfZeroSucc _ _ _))))
      (DerivCtx.eqTrans (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hRes0))
        (.ofDeriv (dIfZeroZero _ _)))
  let delta : Term := .app pred2Comb (.pair .zero (.app wfExpandComb task))
  have hExpS : DerivCtx Γ (.eq (.app wfExpandComb task) (.succ delta)) :=
    .mp (.ofDeriv (dZeroOrSucc _)) hExpNe0
  have hResS : DerivCtx Γ (.eq (.app wfExpandComb (.app headComb wS)) (.succ delta)) :=
    DerivCtx.eqTrans (DerivCtx.congApp wfExpandComb (.ofDeriv hHdS)) hExpS
  have hStepS : DerivCtx Γ
      (.eq (.app wfStepComb s) (.succ (.app appendComb (.pair delta rest)))) :=
    DerivCtx.eqTrans4 (DerivCtx.congApp wfStepComb hsCons)
      (.ofDeriv (dAbstract _ rfl (.succ (consTerm task rest))))
      (DerivCtx.eqTrans (.ofDeriv (dIfZeroSucc _ _ (consTerm task rest)))
        (DerivCtx.eqTrans
          (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) (.ofDeriv hwS)))
          (.ofDeriv (dIfZeroSucc _ _ _))))
      (DerivCtx.eqTrans3 (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hResS))
        (.ofDeriv (dIfZeroSucc _ _ delta))
        (DerivCtx.congSucc (DerivCtx.congApp appendComb (DerivCtx.congPair
          (DerivCtx.eqTrans (DerivCtx.congApp predComb hResS) (.ofDeriv (dPredSucc delta)))
          (.ofDeriv hTlS)))))
  -- Now evaluate `wfStepComb (wfFrameComb ⟨s, ctx⟩)`
  let rest' : Term := .app appendComb (.pair rest ctx)
  have hFrameS : DerivCtx Γ
      (.eq (.app wfFrameComb (.pair s ctx)) (.succ (consTerm task rest'))) :=
    DerivCtx.eqTrans3 (DerivCtx.congApp wfFrameComb (DerivCtx.congPair hsCons (.eqRefl ctx)))
      (.ofDeriv (dWfFrameState (consTerm task rest) ctx))
      (DerivCtx.congSucc (.ofDeriv (dAppendCons task rest ctx)))
  let wF : Term := .app predComb (.succ (consTerm task rest'))
  have hwF : Deriv (.eq wF (consTerm task rest')) := dPredSucc (consTerm task rest')
  have hHdF : Deriv (.eq (.app headComb wF) task) :=
    dEqTrans (dCongApp headComb hwF) (dHeadCons task rest')
  have hTlF : Deriv (.eq (.app tailComb wF) rest') :=
    dEqTrans (dCongApp tailComb hwF) (dTailCons task rest')
  have hResF : DerivCtx Γ (.eq (.app wfExpandComb (.app headComb wF)) (.succ delta)) :=
    DerivCtx.eqTrans (DerivCtx.congApp wfExpandComb (.ofDeriv hHdF)) hExpS
  have hStepF : DerivCtx Γ
      (.eq (.app wfStepComb (.app wfFrameComb (.pair s ctx)))
        (.succ (.app appendComb (.pair delta rest')))) :=
    DerivCtx.eqTrans4 (DerivCtx.congApp wfStepComb hFrameS)
      (.ofDeriv (dAbstract _ rfl (.succ (consTerm task rest'))))
      (DerivCtx.eqTrans (.ofDeriv (dIfZeroSucc _ _ (consTerm task rest')))
        (DerivCtx.eqTrans
          (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) (.ofDeriv hwF)))
          (.ofDeriv (dIfZeroSucc _ _ _))))
      (DerivCtx.eqTrans3 (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hResF))
        (.ofDeriv (dIfZeroSucc _ _ delta))
        (DerivCtx.congSucc (DerivCtx.congApp appendComb (DerivCtx.congPair
          (DerivCtx.eqTrans (DerivCtx.congApp predComb hResF) (.ofDeriv (dPredSucc delta)))
          (.ofDeriv hTlF)))))
  have hRHS : DerivCtx Γ
      (.eq (.app wfFrameComb (.pair (.app wfStepComb s) ctx))
        (.succ (.app appendComb (.pair delta rest')))) :=
    DerivCtx.eqTrans3 (DerivCtx.congApp wfFrameComb (DerivCtx.congPair hStepS (.eqRefl ctx)))
      (.ofDeriv (dWfFrameState (.app appendComb (.pair delta rest)) ctx))
      (DerivCtx.congSucc (.ofDeriv (dAppendAssoc delta rest ctx)))
  exact (DerivCtx.eqTrans hStepF (DerivCtx.eqSymm hRHS)).deduct.toDeriv

/-- Well-formedness completion predicate: `iter wfStepComb ⟨init, t⟩ = s O`. -/
public def wfDonePred : Fun :=
  abstract2 (.app eq0Comb (.pair (.app (iterComb wfStepComb) (.pair (.var 0) (.var 1)))
    (.succ .zero)))

/-- Witness time `wfTimeComb kind c`: least `t < s c` with `iter wfStepComb ⟨s [task], t⟩ = s O`. -/
public def wfTimeComb (kind : Nat) : Fun :=
  abstract (.app (firstHitComb wfDonePred)
    (.pair (.succ (consTerm (wfTaskTerm kind (.var 0)) .zero)) (.succ (.var 0))))

/-- Helper: `a ≤ b ⊃ a ≠ s b` in `T`. -/
public def dNeSuccOfLe (a b : Term) :
    Deriv (.imp (.eq (.app subComb (.pair a b)) .zero) (.neg (.eq a (.succ b)))) := by
  let Γ : List Formula := [.eq a (.succ b), .eq (.app subComb (.pair a b)) .zero]
  have hSCLe : DerivCtx Γ (.eq (.app subComb (.pair (.succ b) b)) .zero) :=
    DerivCtx.eqTrans (DerivCtx.congApp subComb (DerivCtx.congPair (DerivCtx.eqSymm .hyp0)
      (.eqRefl b))) .hyp1
  have hOne : Deriv (.eq (.app subComb (.pair (.succ b) b)) (.succ .zero)) :=
    dEqTrans (.mp (dSuccSubOfLe b b) (dSubSelf b)) (dCongSucc (dSubSelf b))
  exact (DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv hOne)) hSCLe)
    (.succNeZero .zero)).deduct.toDeriv

/-- Parametric AST well-formedness recognizer `isWfComb kind · c` (`O` iff `wfTimeComb kind c ≤ c`,
equivalently `∃ t ≤ c, iter wfStepComb ⟨s [task kind c], t⟩ = s O`). -/
public def isWfComb (kind : Nat) : Fun :=
  abstract (.app subComb (.pair (.app (wfTimeComb kind) (.var 0)) (.var 0)))

/-- Well-formed `Fun` code recognizer (`O` iff `∃ f, codeFun f = c`). -/
public def isFunComb : Fun := isWfComb 0

/-- Well-formed `Term` code recognizer (`O` iff `∃ t, codeTerm t = c`). -/
public def isTermComb : Fun := isWfComb 1

/-- Well-formed `Formula` code recognizer (`O` iff `∃ A, codeFormula A = c`). -/
public def isFormulaComb : Fun := isWfComb 2

private theorem numeral_onlyVar0 (n : Nat) : (numeral n).onlyVar0 = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem numeral_subst (n v : Nat) (u : Term) : (numeral n).subst v u = numeral n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [numeral_succ, Term.subst_succ, ih]

private theorem numeral_subst2 (n : Nat) (u₀ u₁ : Term) :
    (numeral n).subst2 u₀ u₁ = numeral n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [numeral_succ, Term.subst2_succ, ih]

private def dWfTimeUnfold (kind : Nat) (c : Term) :
    Deriv (.eq (.app (wfTimeComb kind) c)
      (.app (firstHitComb wfDonePred)
        (.pair (.succ (consTerm (wfTaskTerm kind c) .zero)) (.succ c)))) := by
  have hOnly : (Term.app (firstHitComb wfDonePred)
      (.pair (.succ (consTerm (wfTaskTerm kind (.var 0)) .zero)) (.succ (.var 0)))).onlyVar0 =
      true := by
    simp only [Term.onlyVar0_zero, Term.onlyVar0_var, Term.onlyVar0_succ, Term.onlyVar0_pair,
      Term.onlyVar0_app, consTerm_onlyVar0, wfTaskTerm, numeral_onlyVar0]; rfl
  have hSub : (Term.app (firstHitComb wfDonePred)
      (.pair (.succ (consTerm (wfTaskTerm kind (.var 0)) .zero)) (.succ (.var 0)))).subst 0 c =
      .app (firstHitComb wfDonePred)
        (.pair (.succ (consTerm (wfTaskTerm kind c) .zero)) (.succ c)) := by
    simp only [Term.subst_app, Term.subst_pair, Term.subst_succ, consTerm_subst, wfTaskTerm,
      Term.subst_zero, Term.subst_var, ↓reduceIte, numeral_subst]
  exact hSub ▸ dAbstract _ hOnly c

private def dIsWfIntro {Γ : List Formula} (kind : Nat) (c t : Term)
    (htLe : DerivCtx Γ (.eq (.app subComb (.pair t c)) .zero))
    (hRun : DerivCtx Γ (.eq (.app (iterComb wfStepComb)
      (.pair (.succ (consTerm (wfTaskTerm kind c) .zero)) t)) (.succ .zero))) :
    DerivCtx Γ (.eq (.app (isWfComb kind) c) .zero) := by
  let init : Term := .succ (consTerm (wfTaskTerm kind c) .zero)
  have hPredT : DerivCtx Γ (.eq (.app wfDonePred (.pair init t)) .zero) :=
    DerivCtx.eqTrans (.ofDeriv (dAbstract2 _ rfl init t))
      (.mp (.ofDeriv (dEq0True _ (.succ .zero))) hRun)
  have hFhLeT : DerivCtx Γ (.eq (.app subComb
      (.pair (.app (firstHitComb wfDonePred) (.pair init (.succ c))) t)) .zero) :=
    .mp (.ofDeriv (dFirstHitComplete wfDonePred init (.succ c) t)) hPredT
  have hFhLeC : DerivCtx Γ (.eq (.app subComb
      (.pair (.app (firstHitComb wfDonePred) (.pair init (.succ c))) c)) .zero) :=
    .mp (.mp (.ofDeriv (dLeTrans _ t c)) hFhLeT) htLe
  exact DerivCtx.eqTrans (.ofDeriv (dAbstract _ rfl c))
    (DerivCtx.eqTrans
      (DerivCtx.congApp subComb (DerivCtx.congPair (.ofDeriv (dWfTimeUnfold kind c)) (.eqRefl c)))
      hFhLeC)

private def dIsWfTimeLe {Γ : List Formula} (kind : Nat) (c : Term)
    (hWf : DerivCtx Γ (.eq (.app (isWfComb kind) c) .zero)) :
    DerivCtx Γ (.eq (.app subComb (.pair (.app (wfTimeComb kind) c) c)) .zero) :=
  DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv (dAbstract _ rfl c))) hWf

private def dIsWfRun {Γ : List Formula} (kind : Nat) (c : Term)
    (hWf : DerivCtx Γ (.eq (.app (isWfComb kind) c) .zero)) :
    DerivCtx Γ (.eq (.app (iterComb wfStepComb)
      (.pair (.succ (consTerm (wfTaskTerm kind c) .zero)) (.app (wfTimeComb kind) c)))
      (.succ .zero)) := by
  let init : Term := .succ (consTerm (wfTaskTerm kind c) .zero)
  have hLe : DerivCtx Γ (.eq (.app subComb
      (.pair (.app (firstHitComb wfDonePred) (.pair init (.succ c))) c)) .zero) :=
    DerivCtx.eqTrans
      (DerivCtx.congApp subComb
        (DerivCtx.congPair (DerivCtx.eqSymm (.ofDeriv (dWfTimeUnfold kind c))) (.eqRefl c)))
      (dIsWfTimeLe kind c hWf)
  have hNe : DerivCtx Γ
      (.neg (.eq (.app (firstHitComb wfDonePred) (.pair init (.succ c))) (.succ c))) :=
    .mp (.ofDeriv (dNeSuccOfLe _ c)) hLe
  have hPred : DerivCtx Γ (.eq (.app wfDonePred (.pair init (.app (wfTimeComb kind) c))) .zero) :=
    DerivCtx.eqTrans
      (DerivCtx.congApp wfDonePred
        (DerivCtx.congPair (.eqRefl init) (.ofDeriv (dWfTimeUnfold kind c))))
      (.mp (.ofDeriv (dFirstHitSound wfDonePred init (.succ c))) hNe)
  exact .mp (.ofDeriv (dEq0False _ (.succ .zero)))
    (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv (dAbstract2 _ rfl init _))) hPred)

private def dIsWfLeaf (kind : Nat) (c c' : Term) (hc : c = .succ c')
    (hExp : Deriv (.eq (.app wfExpandComb (wfTaskTerm kind c)) (.succ .zero))) :
    Deriv (.eq (.app (isWfComb kind) c) .zero) := by
  have hStep : Deriv (.eq (.app wfStepComb (.succ (consTerm (wfTaskTerm kind c) .zero)))
      (.succ .zero)) :=
    dEqTrans (dWfStepCons (wfTaskTerm kind c) .zero .zero hExp) (dCongSucc (dAppendNil .zero))
  have hRun : Deriv (.eq (.app (iterComb wfStepComb)
      (.pair (.succ (consTerm (wfTaskTerm kind c) .zero)) (.succ .zero))) (.succ .zero)) :=
    dEqTrans3 (dIterSuccLeft wfStepComb _ .zero)
      (dCongApp (iterComb wfStepComb) (dCongPair hStep (.axRefl .zero)))
      (dIterZero wfStepComb (.succ .zero))
  have hLe : Deriv (.eq (.app subComb (.pair (.succ .zero) c)) .zero) := by
    rw [hc]
    exact dEqTrans (dSuccSubSucc .zero c') (dZeroSub c')
  exact (dIsWfIntro (Γ := []) kind c (.succ .zero) (.ofDeriv hLe) (.ofDeriv hRun)).toDeriv

private def dIsWfUnary (kind k₁ : Nat) (c c₁ : Term)
    (hLeC : Deriv (.eq (.app subComb (.pair (.succ c₁) c)) .zero))
    (hExp : Deriv (.eq (.app wfExpandComb (wfTaskTerm kind c))
      (.succ (consTerm (wfTaskTerm k₁ c₁) .zero)))) :
    Deriv (.imp (.eq (.app (isWfComb k₁) c₁) .zero) (.eq (.app (isWfComb kind) c) .zero)) := by
  let Γ : List Formula := [.eq (.app (isWfComb k₁) c₁) .zero]
  let t₁ : Term := .app (wfTimeComb k₁) c₁
  have ht₁Le : DerivCtx Γ (.eq (.app subComb (.pair t₁ c₁)) .zero) := dIsWfTimeLe k₁ c₁ .hyp0
  have hRun₁ : DerivCtx Γ (.eq (.app (iterComb wfStepComb)
      (.pair (.succ (consTerm (wfTaskTerm k₁ c₁) .zero)) t₁)) (.succ .zero)) :=
    dIsWfRun k₁ c₁ .hyp0
  have hStep : Deriv (.eq (.app wfStepComb (.succ (consTerm (wfTaskTerm kind c) .zero)))
      (.succ (consTerm (wfTaskTerm k₁ c₁) .zero))) :=
    dEqTrans3 (dWfStepCons (wfTaskTerm kind c) .zero (consTerm (wfTaskTerm k₁ c₁) .zero) hExp)
      (dCongSucc (dAppendCons (wfTaskTerm k₁ c₁) .zero .zero))
      (dCongSucc (dCongSucc (dCongPair (.axRefl _) (dAppendNil .zero))))
  have hRun : DerivCtx Γ (.eq (.app (iterComb wfStepComb)
      (.pair (.succ (consTerm (wfTaskTerm kind c) .zero)) (.succ t₁))) (.succ .zero)) :=
    DerivCtx.eqTrans3 (.ofDeriv (dIterSuccLeft wfStepComb _ t₁))
      (DerivCtx.congApp (iterComb wfStepComb) (DerivCtx.congPair (.ofDeriv hStep) (.eqRefl t₁)))
      hRun₁
  have hStLe : DerivCtx Γ (.eq (.app subComb (.pair (.succ t₁) c)) .zero) :=
    .mp (.mp (.ofDeriv (dLeTrans (.succ t₁) (.succ c₁) c))
      (DerivCtx.eqTrans (.ofDeriv (dSuccSubSucc t₁ c₁)) ht₁Le))
      (.ofDeriv hLeC)
  exact (dIsWfIntro kind c (.succ t₁) hStLe hRun).deduct.toDeriv

private def dIsWfBinary (kind k₁ k₂ : Nat) (c c₁ c₂ : Term)
    (hLeC : Deriv (.eq (.app subComb (.pair (.succ (.app addComb (.pair c₁ c₂))) c)) .zero))
    (hExp : Deriv (.eq (.app wfExpandComb (wfTaskTerm kind c))
      (.succ (consTerm (wfTaskTerm k₁ c₁) (consTerm (wfTaskTerm k₂ c₂) .zero))))) :
    Deriv (.imp (.eq (.app (isWfComb k₁) c₁) .zero)
      (.imp (.eq (.app (isWfComb k₂) c₂) .zero) (.eq (.app (isWfComb kind) c) .zero))) := by
  let Γ : List Formula :=
    [.eq (.app (isWfComb k₂) c₂) .zero, .eq (.app (isWfComb k₁) c₁) .zero]
  let t₁ : Term := .app (wfTimeComb k₁) c₁
  let t₂ : Term := .app (wfTimeComb k₂) c₂
  let ctx : Term := consTerm (wfTaskTerm k₂ c₂) .zero
  have ht₁Le : DerivCtx Γ (.eq (.app subComb (.pair t₁ c₁)) .zero) := dIsWfTimeLe k₁ c₁ .hyp1
  have ht₂Le : DerivCtx Γ (.eq (.app subComb (.pair t₂ c₂)) .zero) := dIsWfTimeLe k₂ c₂ .hyp0
  have hRun₁ : DerivCtx Γ (.eq (.app (iterComb wfStepComb)
      (.pair (.succ (consTerm (wfTaskTerm k₁ c₁) .zero)) t₁)) (.succ .zero)) :=
    dIsWfRun k₁ c₁ .hyp1
  have hRun₂ : DerivCtx Γ (.eq (.app (iterComb wfStepComb)
      (.pair (.succ ctx) t₂)) (.succ .zero)) :=
    dIsWfRun k₂ c₂ .hyp0
  have hRun₁Ne0 : DerivCtx Γ (.neg (.eq (.app (iterComb wfStepComb)
      (.pair (.succ (consTerm (wfTaskTerm k₁ c₁) .zero)) t₁)) .zero)) :=
    DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm hRun₁.shift) .hyp0) (.succNeZero .zero)
  have hInitFrame : Deriv (.eq (.app wfFrameComb
      (.pair (.succ (consTerm (wfTaskTerm k₁ c₁) .zero)) ctx))
      (.succ (consTerm (wfTaskTerm k₁ c₁) ctx))) :=
    dEqTrans3 (dWfFrameState (consTerm (wfTaskTerm k₁ c₁) .zero) ctx)
      (dCongSucc (dAppendCons (wfTaskTerm k₁ c₁) .zero ctx))
      (dCongSucc (dCongSucc (dCongPair (.axRefl _) (dAppendNil ctx))))
  have hRun12 : DerivCtx Γ (.eq (.app (iterComb wfStepComb)
      (.pair (.succ (consTerm (wfTaskTerm k₁ c₁) ctx)) t₁)) (.succ ctx)) :=
    DerivCtx.eqTrans4
      (DerivCtx.congApp (iterComb wfStepComb)
        (DerivCtx.congPair (DerivCtx.eqSymm (.ofDeriv hInitFrame)) (.eqRefl t₁)))
      (.mp (.ofDeriv (dStrictFrame wfStepComb wfFrameComb dWfStepErr dWfStepFrame
        (.succ (consTerm (wfTaskTerm k₁ c₁) .zero)) ctx t₁)) hRun₁Ne0)
      (DerivCtx.congApp wfFrameComb (DerivCtx.congPair hRun₁ (.eqRefl ctx)))
      (DerivCtx.eqTrans (.ofDeriv (dWfFrameState .zero ctx))
        (DerivCtx.congSucc (.ofDeriv (dAppendNil ctx))))
  have hRunPair : DerivCtx Γ (.eq (.app (iterComb wfStepComb)
      (.pair (.succ (consTerm (wfTaskTerm k₁ c₁) ctx)) (.app addComb (.pair t₁ t₂))))
      (.succ .zero)) :=
    DerivCtx.eqTrans3 (.ofDeriv (dIterAdd wfStepComb _ t₁ t₂))
      (DerivCtx.congApp (iterComb wfStepComb) (DerivCtx.congPair hRun12 (.eqRefl t₂)))
      hRun₂
  have hStep : Deriv (.eq (.app wfStepComb (.succ (consTerm (wfTaskTerm kind c) .zero)))
      (.succ (consTerm (wfTaskTerm k₁ c₁) ctx))) :=
    dEqTrans4 (dWfStepCons (wfTaskTerm kind c) .zero (consTerm (wfTaskTerm k₁ c₁) ctx) hExp)
      (dCongSucc (dAppendCons (wfTaskTerm k₁ c₁) ctx .zero))
      (dCongSucc (dCongSucc (dCongPair (.axRefl _) (dAppendCons (wfTaskTerm k₂ c₂) .zero .zero))))
      (dCongSucc (dCongSucc (dCongPair (.axRefl _)
        (dCongSucc (dCongPair (.axRefl _) (dAppendNil .zero))))))
  have hRun : DerivCtx Γ (.eq (.app (iterComb wfStepComb)
      (.pair (.succ (consTerm (wfTaskTerm kind c) .zero)) (.succ (.app addComb (.pair t₁ t₂)))))
      (.succ .zero)) :=
    DerivCtx.eqTrans3 (.ofDeriv (dIterSuccLeft wfStepComb _ (.app addComb (.pair t₁ t₂))))
      (DerivCtx.congApp (iterComb wfStepComb) (DerivCtx.congPair (.ofDeriv hStep) (.eqRefl _)))
      hRunPair
  have hSumLe : DerivCtx Γ
      (.eq (.app subComb (.pair (.app addComb (.pair t₁ t₂)) (.app addComb (.pair c₁ c₂))))
        .zero) :=
    .mp (.mp (.ofDeriv (dLeTrans (.app addComb (.pair t₁ t₂)) (.app addComb (.pair c₁ t₂))
        (.app addComb (.pair c₁ c₂))))
      (.mp (.ofDeriv (dLeAddRight t₁ c₁ t₂)) ht₁Le))
      (.mp (.ofDeriv (dLeAddLeft c₁ t₂ c₂)) ht₂Le)
  have hStLe : DerivCtx Γ (.eq (.app subComb (.pair (.succ (.app addComb (.pair t₁ t₂))) c))
      .zero) :=
    .mp (.mp (.ofDeriv (dLeTrans _ (.succ (.app addComb (.pair c₁ c₂))) c))
      (DerivCtx.eqTrans (.ofDeriv (dSuccSubSucc _ _)) hSumLe))
      (.ofDeriv hLeC)
  exact (dIsWfIntro kind c (.succ (.app addComb (.pair t₁ t₂))) hStLe hRun).deduct.deduct.toDeriv

private def dIsFunBase (tag : Nat) (htag : tag ≤ 3) :
    Deriv (.eq (.app isFunComb (tagTerm tag .zero)) .zero) := by
  have hExp : Deriv (.eq (.app wfExpandComb (wfTaskTerm 0 (tagTerm tag .zero))) (.succ .zero)) :=
    dEqTrans4 (dWfExpandFun tag .zero)
      (dAbstract2 _ rfl (numeral tag) .zero)
      (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _) (dLeNumeral htag))) (dIfZeroZero _ _))
      (dIfZeroZero (.succ .zero) .zero)
  exact dIsWfLeaf 0 (tagTerm tag .zero) (.pair (numeral tag) .zero) rfl hExp

private def dIsFunBin (tag : Nat) (hlo : 3 < tag) (hhi : tag ≤ 6) (cf cg : Term) :
    Deriv (.imp (.eq (.app isFunComb cf) .zero)
      (.imp (.eq (.app isFunComb cg) .zero)
        (.eq (.app isFunComb (tagTerm tag (.pair cf cg))) .zero))) := by
  have hExp : Deriv (.eq (.app wfExpandComb (wfTaskTerm 0 (tagTerm tag (.pair cf cg))))
      (.succ (consTerm (wfTaskTerm 0 cf) (consTerm (wfTaskTerm 0 cg) .zero)))) :=
    dEqTrans4 (dWfExpandFun tag (.pair cf cg))
      (dAbstract2 _ rfl (numeral tag) (.pair cf cg))
      (dEqTrans (.mp (dIfZeroNeZero _ _ _) (dNotLeNumeral hlo))
        (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _) (dLeNumeral hhi)))
          (dIfZeroZero _ _)))
      (dCongSucc (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _) (.axLeftPair cf cg)))
        (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _) (.axRightPair cf cg)))
          (.axRefl .zero))))))
  exact dIsWfBinary 0 0 0 (tagTerm tag (.pair cf cg)) cf cg (dSuccAddLeTagPair tag cf cg) hExp

/-- `isFunComb · codeFunZeroTerm = O` in `T`. -/
public def dIsFunZero : Deriv (.eq (.app isFunComb codeFunZeroTerm) .zero) :=
  dIsFunBase 0 (by decide)
/-- `isFunComb · codeFunSuccTerm = O` in `T`. -/
public def dIsFunSucc : Deriv (.eq (.app isFunComb codeFunSuccTerm) .zero) :=
  dIsFunBase 1 (by decide)
/-- `isFunComb · codeFunLeftTerm = O` in `T`. -/
public def dIsFunLeft : Deriv (.eq (.app isFunComb codeFunLeftTerm) .zero) :=
  dIsFunBase 2 (by decide)
/-- `isFunComb · codeFunRightTerm = O` in `T`. -/
public def dIsFunRight : Deriv (.eq (.app isFunComb codeFunRightTerm) .zero) :=
  dIsFunBase 3 (by decide)
/-- `isFunComb cf = O ⊃ isFunComb cg = O ⊃ isFunComb (codeFunPairTerm cf cg) = O` in `T`. -/
public def dIsFunPair (cf cg : Term) :
    Deriv (.imp (.eq (.app isFunComb cf) .zero)
      (.imp (.eq (.app isFunComb cg) .zero) (.eq (.app isFunComb (codeFunPairTerm cf cg)) .zero)))
        :=
  dIsFunBin 4 (by decide) (by decide) cf cg
/-- `isFunComb cf = O ⊃ isFunComb cg = O ⊃ isFunComb (codeFunCompTerm cf cg) = O` in `T`. -/
public def dIsFunComp (cf cg : Term) :
    Deriv (.imp (.eq (.app isFunComb cf) .zero)
      (.imp (.eq (.app isFunComb cg) .zero) (.eq (.app isFunComb (codeFunCompTerm cf cg)) .zero)))
        :=
  dIsFunBin 5 (by decide) (by decide) cf cg
/-- `isFunComb cf = O ⊃ isFunComb cg = O ⊃ isFunComb (codeFunPrecTerm cf cg) = O` in `T`. -/
public def dIsFunPrec (cf cg : Term) :
    Deriv (.imp (.eq (.app isFunComb cf) .zero)
      (.imp (.eq (.app isFunComb cg) .zero) (.eq (.app isFunComb (codeFunPrecTerm cf cg)) .zero)))
        :=
  dIsFunBin 6 (by decide) (by decide) cf cg

/-- `isTermComb · codeTermZeroTerm = O` in `T`. -/
public def dIsTermZero : Deriv (.eq (.app isTermComb codeTermZeroTerm) .zero) := by
  have hExp : Deriv (.eq (.app wfExpandComb (wfTaskTerm 1 codeTermZeroTerm)) (.succ .zero)) :=
    dEqTrans4 (dWfExpandTerm 0 .zero) (dAbstract2 _ rfl .zero .zero)
      (dIfZeroZero _ _) (dIfZeroZero (.succ .zero) .zero)
  exact dIsWfLeaf 1 codeTermZeroTerm (.pair .zero .zero) rfl hExp

/-- `isTermComb · (codeTermVarTerm v) = O` in `T`. -/
public def dIsTermVar (v : Term) : Deriv (.eq (.app isTermComb (codeTermVarTerm v)) .zero) := by
  have hExp : Deriv (.eq (.app wfExpandComb (wfTaskTerm 1 (codeTermVarTerm v))) (.succ .zero)) :=
    dEqTrans4 (dWfExpandTerm 1 v) (dAbstract2 _ rfl (numeral 1) v)
      (dIfZeroSucc _ _ .zero) (dIfEqTrue (.axRefl (numeral 1)) _ _)
  exact dIsWfLeaf 1 (codeTermVarTerm v) (.pair (numeral 1) v) rfl hExp

/-- `isTermComb ct = O ⊃ isTermComb (codeTermSuccTerm ct) = O` in `T`. -/
public def dIsTermSucc (ct : Term) :
    Deriv (.imp (.eq (.app isTermComb ct) .zero)
      (.eq (.app isTermComb (codeTermSuccTerm ct)) .zero)) := by
  have hExp : Deriv (.eq (.app wfExpandComb (wfTaskTerm 1 (codeTermSuccTerm ct)))
      (.succ (consTerm (wfTaskTerm 1 ct) .zero))) :=
    dEqTrans4 (dWfExpandTerm 2 ct) (dAbstract2 _ rfl (numeral 2) ct)
      (dEqTrans (dIfZeroSucc _ _ (.succ .zero))
        (dIfEqFalse (dNumeralNe (by decide : (2 : Nat) ≠ 1)) _ _))
      (dIfEqTrue (.axRefl (numeral 2)) _ _)
  exact dIsWfUnary 1 1 (codeTermSuccTerm ct) ct (dSuccLeTagTerm 2 ct) hExp

/-- `isTermComb c₁ = O ⊃ isTermComb c₂ = O ⊃ isTermComb (codeTermPairTerm c₁ c₂) = O` in `T`. -/
public def dIsTermPair (c₁ c₂ : Term) :
    Deriv (.imp (.eq (.app isTermComb c₁) .zero)
      (.imp (.eq (.app isTermComb c₂) .zero)
        (.eq (.app isTermComb (codeTermPairTerm c₁ c₂)) .zero))) := by
  have hExp : Deriv (.eq (.app wfExpandComb (wfTaskTerm 1 (codeTermPairTerm c₁ c₂)))
      (.succ (consTerm (wfTaskTerm 1 c₁) (consTerm (wfTaskTerm 1 c₂) .zero)))) :=
    dEqTrans4 (dWfExpandTerm 3 (.pair c₁ c₂)) (dAbstract2 _ rfl (numeral 3) (.pair c₁ c₂))
      (dEqTrans3 (dIfZeroSucc _ _ (numeral 2))
        (dIfEqFalse (dNumeralNe (by decide : (3 : Nat) ≠ 1)) _ _)
        (dIfEqFalse (dNumeralNe (by decide : (3 : Nat) ≠ 2)) _ _))
      (dEqTrans (dIfEqTrue (.axRefl (numeral 3)) _ _)
        (dCongSucc (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _) (.axLeftPair c₁ c₂)))
          (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _) (.axRightPair c₁ c₂)))
            (.axRefl .zero)))))))
  exact dIsWfBinary 1 1 1 (codeTermPairTerm c₁ c₂) c₁ c₂ (dSuccAddLeTagPair 3 c₁ c₂) hExp

/-- `isFunComb cf = O ⊃ isTermComb ct = O ⊃ isTermComb (codeTermAppTerm cf ct) = O` in `T`. -/
public def dIsTermApp (cf ct : Term) :
    Deriv (.imp (.eq (.app isFunComb cf) .zero)
      (.imp (.eq (.app isTermComb ct) .zero)
        (.eq (.app isTermComb (codeTermAppTerm cf ct)) .zero))) := by
  have hExp : Deriv (.eq (.app wfExpandComb (wfTaskTerm 1 (codeTermAppTerm cf ct)))
      (.succ (consTerm (wfTaskTerm 0 cf) (consTerm (wfTaskTerm 1 ct) .zero)))) :=
    dEqTrans4 (dWfExpandTerm 4 (.pair cf ct)) (dAbstract2 _ rfl (numeral 4) (.pair cf ct))
      (dEqTrans4 (dIfZeroSucc _ _ (numeral 3))
        (dIfEqFalse (dNumeralNe (by decide : (4 : Nat) ≠ 1)) _ _)
        (dIfEqFalse (dNumeralNe (by decide : (4 : Nat) ≠ 2)) _ _)
        (dIfEqFalse (dNumeralNe (by decide : (4 : Nat) ≠ 3)) _ _))
      (dEqTrans (dIfEqTrue (.axRefl (numeral 4)) _ _)
        (dCongSucc (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _) (.axLeftPair cf ct)))
          (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _) (.axRightPair cf ct)))
            (.axRefl .zero)))))))
  exact dIsWfBinary 1 0 1 (codeTermAppTerm cf ct) cf ct (dSuccAddLeTagPair 4 cf ct) hExp

/-- Every numeral code `numComb · x` is a well-formed term code inside `T`. -/
public def dIsTermNum (x : Term) :
    Deriv (.eq (.app isTermComb (.app numComb x)) .zero) := by
  let A : Formula := .eq (.app isTermComb (.app numComb (.var 0))) .zero
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · exact dEqTrans (dCongApp isTermComb dNumZero) dIsTermZero
    · exact DerivCtx.eqTrans (DerivCtx.congApp isTermComb (.ofDeriv (dNumSucc (.var 0))))
        (.mp (.ofDeriv (dIsTermSucc (.app numComb (.var 0)))) .hyp0)
  exact hInd.subst 0 x

/-- `isTermComb c₁ = O ⊃ isTermComb c₂ = O ⊃ isFormulaComb (codeFormEqTerm c₁ c₂) = O` in `T`. -/
public def dIsFormEq (c₁ c₂ : Term) :
    Deriv (.imp (.eq (.app isTermComb c₁) .zero)
      (.imp (.eq (.app isTermComb c₂) .zero)
        (.eq (.app isFormulaComb (codeFormEqTerm c₁ c₂)) .zero))) := by
  have hExp : Deriv (.eq (.app wfExpandComb (wfTaskTerm 2 (codeFormEqTerm c₁ c₂)))
      (.succ (consTerm (wfTaskTerm 1 c₁) (consTerm (wfTaskTerm 1 c₂) .zero)))) :=
    dEqTrans3 (dWfExpandForm 2 (.pair c₁ c₂)) (dAbstract2 _ rfl (numeral 2) (.pair c₁ c₂))
      (dEqTrans (dIfEqTrue (.axRefl (numeral 2)) _ _)
        (dCongSucc (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _) (.axLeftPair c₁ c₂)))
          (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _) (.axRightPair c₁ c₂)))
            (.axRefl .zero)))))))
  exact dIsWfBinary 2 1 1 (codeFormEqTerm c₁ c₂) c₁ c₂ (dSuccAddLeTagPair 2 c₁ c₂) hExp

/-- `isFormulaComb cA = O ⊃ isFormulaComb (codeFormNegTerm cA) = O` in `T`. -/
public def dIsFormNeg (cA : Term) :
    Deriv (.imp (.eq (.app isFormulaComb cA) .zero)
      (.eq (.app isFormulaComb (codeFormNegTerm cA)) .zero)) := by
  have hExp : Deriv (.eq (.app wfExpandComb (wfTaskTerm 2 (codeFormNegTerm cA)))
      (.succ (consTerm (wfTaskTerm 2 cA) .zero))) :=
    dEqTrans4 (dWfExpandForm 3 cA) (dAbstract2 _ rfl (numeral 3) cA)
      (dIfEqFalse (dNumeralNe (by decide : (3 : Nat) ≠ 2)) _ _)
      (dIfEqTrue (.axRefl (numeral 3)) _ _)
  exact dIsWfUnary 2 2 (codeFormNegTerm cA) cA (dSuccLeTagTerm 3 cA) hExp

/-- `isFormulaComb cA = O ⊃ isFormulaComb cB = O ⊃ isFormulaComb (codeFormImpTerm cA cB) = O`. -/
public def dIsFormImp (cA cB : Term) :
    Deriv (.imp (.eq (.app isFormulaComb cA) .zero)
      (.imp (.eq (.app isFormulaComb cB) .zero)
        (.eq (.app isFormulaComb (codeFormImpTerm cA cB)) .zero))) := by
  have hExp : Deriv (.eq (.app wfExpandComb (wfTaskTerm 2 (codeFormImpTerm cA cB)))
      (.succ (consTerm (wfTaskTerm 2 cA) (consTerm (wfTaskTerm 2 cB) .zero)))) :=
    dEqTrans4 (dWfExpandForm 4 (.pair cA cB)) (dAbstract2 _ rfl (numeral 4) (.pair cA cB))
      (dEqTrans (dIfEqFalse (dNumeralNe (by decide : (4 : Nat) ≠ 2)) _ _)
        (dIfEqFalse (dNumeralNe (by decide : (4 : Nat) ≠ 3)) _ _))
      (dEqTrans (dIfEqTrue (.axRefl (numeral 4)) _ _)
        (dCongSucc (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _) (.axLeftPair cA cB)))
          (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _) (.axRightPair cA cB)))
            (.axRefl .zero)))))))
  exact dIsWfBinary 2 2 2 (codeFormImpTerm cA cB) cA cB (dSuccAddLeTagPair 4 cA cB) hExp

/-! ### Section 4: Meta-Level Soundness & Completeness of AST Recognizers -/

/-- Every valid `Fun` code is accepted by `isFunComb`. -/
public theorem evalFun_isFunComb_codeFun (f : Fun) :
    evalFun isFunComb (codeFun f) = 0 := by
  induction f with
  | zero =>
    simpa only [evalForm_eq, evalTerm_app, evalTerm_zero, evalTerm_codeFunZeroTerm,
      codeFun_zero, tagCode_eq] using dIsFunZero.sound (fun _ ↦ 0)
  | succ =>
    simpa only [evalForm_eq, evalTerm_app, evalTerm_zero, evalTerm_codeFunSuccTerm,
      codeFun_succ, tagCode_eq] using dIsFunSucc.sound (fun _ ↦ 0)
  | left =>
    simpa only [evalForm_eq, evalTerm_app, evalTerm_zero, evalTerm_codeFunLeftTerm,
      codeFun_left, tagCode_eq] using dIsFunLeft.sound (fun _ ↦ 0)
  | right =>
    simpa only [evalForm_eq, evalTerm_app, evalTerm_zero, evalTerm_codeFunRightTerm,
      codeFun_right, tagCode_eq] using dIsFunRight.sound (fun _ ↦ 0)
  | pair f g ihf ihg =>
    have h := (dIsFunPair (numeral (codeFun f)) (numeral (codeFun g))).sound (fun _ ↦ 0)
    simp only [evalForm_imp, evalForm_eq, evalTerm_app, evalTerm_numeral, evalTerm_zero,
      evalTerm_codeFunPairTerm] at h
    rw [codeFun_pair, tagCode_eq]
    exact h ihf ihg
  | comp f g ihf ihg =>
    have h := (dIsFunComp (numeral (codeFun f)) (numeral (codeFun g))).sound (fun _ ↦ 0)
    simp only [evalForm_imp, evalForm_eq, evalTerm_app, evalTerm_numeral, evalTerm_zero,
      evalTerm_codeFunCompTerm] at h
    rw [codeFun_comp, tagCode_eq]
    exact h ihf ihg
  | prec f g ihf ihg =>
    have h := (dIsFunPrec (numeral (codeFun f)) (numeral (codeFun g))).sound (fun _ ↦ 0)
    simp only [evalForm_imp, evalForm_eq, evalTerm_app, evalTerm_numeral, evalTerm_zero,
      evalTerm_codeFunPrecTerm] at h
    rw [codeFun_prec, tagCode_eq]
    exact h ihf ihg

/-- Every valid `Term` code is accepted by `isTermComb`. -/
public theorem evalFun_isTermComb_codeTerm (t : Term) :
    evalFun isTermComb (codeTerm t) = 0 := by
  induction t with
  | zero =>
    simpa only [evalForm_eq, evalTerm_app, evalTerm_zero, evalTerm_codeTermZeroTerm,
      codeTerm_zero, tagCode_eq] using dIsTermZero.sound (fun _ ↦ 0)
  | var i =>
    simpa only [evalForm_eq, evalTerm_app, evalTerm_zero, evalTerm_codeTermVarTerm,
      evalTerm_numeral, codeTerm_var, tagCode_eq] using
      (dIsTermVar (numeral i)).sound (fun _ ↦ 0)
  | succ t ih =>
    have h := (dIsTermSucc (numeral (codeTerm t))).sound (fun _ ↦ 0)
    simp only [evalForm_imp, evalForm_eq, evalTerm_app, evalTerm_numeral, evalTerm_zero,
      evalTerm_codeTermSuccTerm] at h
    rw [codeTerm_succ, tagCode_eq]
    exact h ih
  | pair t₁ t₂ ih₁ ih₂ =>
    have h := (dIsTermPair (numeral (codeTerm t₁)) (numeral (codeTerm t₂))).sound (fun _ ↦ 0)
    simp only [evalForm_imp, evalForm_eq, evalTerm_app, evalTerm_numeral, evalTerm_zero,
      evalTerm_codeTermPairTerm] at h
    rw [codeTerm_pair, tagCode_eq]
    exact h ih₁ ih₂
  | app f t ih =>
    have h := (dIsTermApp (numeral (codeFun f)) (numeral (codeTerm t))).sound (fun _ ↦ 0)
    simp only [evalForm_imp, evalForm_eq, evalTerm_app, evalTerm_numeral, evalTerm_zero,
      evalTerm_codeTermAppTerm] at h
    rw [codeTerm_app, tagCode_eq]
    exact h (evalFun_isFunComb_codeFun f) ih

/-- Every valid `Formula` code is accepted by `isFormulaComb`. -/
public theorem evalFun_isFormulaComb_codeFormula (A : Formula) :
    evalFun isFormulaComb (codeFormula A) = 0 := by
  induction A with
  | eq t₁ t₂ =>
    have h := (dIsFormEq (numeral (codeTerm t₁)) (numeral (codeTerm t₂))).sound (fun _ ↦ 0)
    simp only [evalForm_imp, evalForm_eq, evalTerm_app, evalTerm_numeral, evalTerm_zero,
      evalTerm_codeFormEqTerm] at h
    rw [codeFormula_eq, tagCode_eq]
    exact h (evalFun_isTermComb_codeTerm t₁) (evalFun_isTermComb_codeTerm t₂)
  | neg A ih =>
    have h := (dIsFormNeg (numeral (codeFormula A))).sound (fun _ ↦ 0)
    simp only [evalForm_imp, evalForm_eq, evalTerm_app, evalTerm_numeral, evalTerm_zero,
      evalTerm_codeFormNegTerm] at h
    rw [codeFormula_neg, tagCode_eq]
    exact h ih
  | imp A B ihA ihB =>
    have h := (dIsFormImp (numeral (codeFormula A)) (numeral (codeFormula B))).sound (fun _ ↦ 0)
    simp only [evalForm_imp, evalForm_eq, evalTerm_app, evalTerm_numeral, evalTerm_zero,
      evalTerm_codeFormImpTerm] at h
    rw [codeFormula_imp, tagCode_eq]
    exact h ihA ihB

private def ValidTask (task : Nat) : Prop :=
  (∃ f, task = consCode 0 (codeFun f)) ∨
  (∃ t, task = consCode 1 (codeTerm t)) ∨
  (∃ A, task = consCode 2 (codeFormula A))

private theorem wfStep_zero : evalFun wfStepComb 0 = 0 := by
  simpa only [evalForm_eq, evalTerm_app, evalTerm_zero] using dWfStepErr.sound (fun _ ↦ 0)

private theorem natIter_wfStep_zero (t : Nat) : natIter (evalFun wfStepComb) t 0 = 0 := by
  induction t with
  | zero => exact natIter_zero _ _
  | succ t ih => rw [natIter_succ, ih, wfStep_zero]

private theorem wfStep_succ_zero : evalFun wfStepComb 1 = 0 := by
  simpa only [evalForm_eq, evalTerm_app, evalTerm_succ, evalTerm_zero] using
    dWfStepDone.sound (fun _ ↦ 0)

private theorem wfExpand_sound (task delta : Nat)
    (hExp : evalFun wfExpandComb task = delta + 1) :
    ∃ l : List Nat, delta = encodeList l ∧ ((∀ x ∈ l, ValidTask x) → ValidTask task) := by
  have hUnf := (dAbstract (.app ifZeroComb (.pair
    (.pair .zero
      (.app ifZeroComb (.pair
        (.pair (.app wfFunExpandComb (.pair (.app headComb (.app tailComb (.var 0)))
            (.app tailComb (.app tailComb (.var 0)))))
          (.app ifZeroComb (.pair
            (.pair (.app wfTermExpandComb (.pair (.app headComb (.app tailComb (.var 0)))
                (.app tailComb (.app tailComb (.var 0)))))
              (.app ifZeroComb (.pair
                (.pair (.app wfFormExpandComb (.pair (.app headComb (.app tailComb (.var 0)))
                    (.app tailComb (.app tailComb (.var 0))))) .zero)
                (.app eq0Comb (.pair (.app headComb (.var 0)) (numeral 2))))))
            (.app eq0Comb (.pair (.app headComb (.var 0)) (numeral 1))))))
        (.app headComb (.var 0)))))
    (.app tailComb (.var 0)))) rfl (numeral task)).sound (fun _ ↦ 0)
  simp only [evalForm_eq, Term.subst_app, Term.subst_pair, Term.subst_zero, Term.subst_var,
    ↓reduceIte, numeral_subst, evalTerm_app, evalTerm_pair, evalTerm_zero, evalTerm_numeral,
    evalFun_ifZeroComb, evalFun_eq0Comb] at hUnf
  change evalFun wfExpandComb task = _ at hUnf
  rw [hExp] at hUnf
  generalize hkEq : evalFun headComb task = kind at hUnf
  generalize hcDef : evalFun tailComb task = c at hUnf
  have hcNe0 : c ≠ 0 := by
    intro h0; rw [h0] at hUnf; simp only [↓reduceIte] at hUnf; omega
  have hTaskNe0 : task ≠ 0 := by
    intro h0; rw [h0, evalFun_tailComb_zero] at hcDef; exact hcNe0 hcDef.symm
  have hTaskEq : task = consCode kind c := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hTaskNe0
    have hmEq : m.succ = consCode (cantorLeft m) (cantorRight m) := by
      rw [consCode_eq, cantorPair_cantorLeft_cantorRight]
    rw [hmEq, evalFun_headComb_cons] at hkEq
    rw [hmEq, evalFun_tailComb_cons] at hcDef
    rw [← hkEq, ← hcDef, hmEq]
  generalize htEq : evalFun headComb c = tag at hUnf
  generalize hbEq : evalFun tailComb c = body at hUnf
  have hcEq : c = tagCode tag body := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hcNe0
    have hmEq : m.succ = consCode (cantorLeft m) (cantorRight m) := by
      rw [consCode_eq, cantorPair_cantorLeft_cantorRight]
    rw [hmEq, evalFun_headComb_cons] at htEq
    rw [hmEq, evalFun_tailComb_cons] at hbEq
    rw [tagCode_eq, ← htEq, ← hbEq, cantorPair_cantorLeft_cantorRight]
  simp only [hcNe0, ↓reduceIte] at hUnf
  by_cases hk0 : kind = 0
  · simp only [hk0, ↓reduceIte] at hUnf
    have hF := (dAbstract2 (.app ifZeroComb (.pair
      (.pair (.app ifZeroComb (.pair (.pair (.succ .zero) .zero) (.var 1)))
        (.app ifZeroComb (.pair
          (.pair (.succ (consTerm (wfTaskTerm 0 (.app .left (.var 1)))
            (consTerm (wfTaskTerm 0 (.app .right (.var 1))) .zero))) .zero)
          (.app subComb (.pair (.var 0) (numeral 6))))))
      (.app subComb (.pair (.var 0) (numeral 3))))) rfl (numeral tag) (numeral body)).sound
        (fun _ ↦ 0)
    simp only [evalForm_eq, Term.subst2_zero, Term.subst2_var0, Term.subst2_var1, Term.subst2_succ,
      Term.subst2_pair, Term.subst2_app, consTerm_subst2, evalTerm_consTerm, wfTaskTerm,
        numeral_subst2, evalTerm_app, evalTerm_pair, evalTerm_zero, evalTerm_succ, evalTerm_numeral,
          evalFun_ifZeroComb, evalFun_subComb, evalFun_left, evalFun_right] at hF
    change evalFun wfFunExpandComb (cantorPair tag body) = _ at hF
    rw [hF] at hUnf
    by_cases ht3 : tag ≤ 3
    · have hsub3 : tag - 3 = 0 := by omega
      simp only [hsub3, ↓reduceIte] at hUnf
      by_cases hb0 : body = 0
      · simp only [hb0, ↓reduceIte] at hUnf
        refine ⟨[], by rw [encodeList_nil]; omega, fun _ ↦ Or.inl ?_⟩
        rw [hTaskEq, hk0, hcEq, hb0]
        match tag, ht3 with
        | 0, _ => exact ⟨.zero, by rw [codeFun_zero]⟩
        | 1, _ => exact ⟨.succ, by rw [codeFun_succ]⟩
        | 2, _ => exact ⟨.left, by rw [codeFun_left]⟩
        | 3, _ => exact ⟨.right, by rw [codeFun_right]⟩
      · simp only [hb0, ↓reduceIte] at hUnf; omega
    · have hsub3 : tag - 3 ≠ 0 := by omega
      simp only [hsub3, ↓reduceIte] at hUnf
      by_cases ht6 : tag ≤ 6
      · have hsub6 : tag - 6 = 0 := by omega
        simp only [hsub6, ↓reduceIte] at hUnf
        refine ⟨[consCode 0 (cantorLeft body), consCode 0 (cantorRight body)], ?_, ?_⟩
        · simp only [encodeList_cons, encodeList_nil, consCode_eq]
          omega
        · intro hall
          have h1 := hall (consCode 0 (cantorLeft body)) (by simp)
          have h2 := hall (consCode 0 (cantorRight body)) (by simp)
          rcases h1 with ⟨f, hf⟩ | ⟨t, ht⟩ | ⟨A, hA⟩
          · rcases h2 with ⟨g, hg⟩ | ⟨t, ht⟩ | ⟨A, hA⟩
            · have hf' : cantorLeft body = codeFun f := (consCode_inj hf).2
              have hg' : cantorRight body = codeFun g := (consCode_inj hg).2
              have hbEq : body = cantorPair (codeFun f) (codeFun g) := by
                rw [← hf', ← hg', cantorPair_cantorLeft_cantorRight]
              refine Or.inl ?_
              rw [hTaskEq, hk0, hcEq, hbEq]
              match tag, ht3, ht6 with
              | 4, _, _ => exact ⟨.pair f g, by rw [codeFun_pair]⟩
              | 5, _, _ => exact ⟨.comp f g, by rw [codeFun_comp]⟩
              | 6, _, _ => exact ⟨.prec f g, by rw [codeFun_prec]⟩
            · have := (consCode_inj ht).1; omega
            · have := (consCode_inj hA).1; omega
          · have := (consCode_inj ht).1; omega
          · have := (consCode_inj hA).1; omega
      · have hsub6 : tag - 6 ≠ 0 := by omega
        simp only [hsub6, ↓reduceIte] at hUnf; omega
  · simp only [hk0, ↓reduceIte] at hUnf
    by_cases hk1 : kind = 1
    · have h10 : (kind - 1) + (1 - kind) = 0 := by omega
      simp only [h10, ↓reduceIte] at hUnf
      have hT := (dAbstract2 (.app ifZeroComb (.pair
        (.pair (.app ifZeroComb (.pair (.pair (.succ .zero) .zero) (.var 1)))
          (.app ifZeroComb (.pair
            (.pair (.succ .zero)
              (.app ifZeroComb (.pair
                (.pair (.succ (consTerm (wfTaskTerm 1 (.var 1)) .zero))
                  (.app ifZeroComb (.pair
                    (.pair (.succ (consTerm (wfTaskTerm 1 (.app .left (.var 1)))
                      (consTerm (wfTaskTerm 1 (.app .right (.var 1))) .zero)))
                      (.app ifZeroComb (.pair
                        (.pair (.succ (consTerm (wfTaskTerm 0 (.app .left (.var 1)))
                          (consTerm (wfTaskTerm 1 (.app .right (.var 1))) .zero))) .zero)
                        (.app eq0Comb (.pair (.var 0) (numeral 4))))))
                    (.app eq0Comb (.pair (.var 0) (numeral 3))))))
                (.app eq0Comb (.pair (.var 0) (numeral 2))))))
            (.app eq0Comb (.pair (.var 0) (numeral 1))))))
        (.var 0))) rfl (numeral tag) (numeral body)).sound (fun _ ↦ 0)
      simp only [evalForm_eq, Term.subst2_zero, Term.subst2_var0, Term.subst2_var1,
        Term.subst2_succ, Term.subst2_pair, Term.subst2_app, consTerm_subst2, evalTerm_consTerm,
          wfTaskTerm, numeral_subst2, evalTerm_app, evalTerm_pair, evalTerm_zero, evalTerm_succ,
            evalTerm_numeral, evalFun_ifZeroComb, evalFun_eq0Comb, evalFun_left,
              evalFun_right] at hT
      change evalFun wfTermExpandComb (cantorPair tag body) = _ at hT
      rw [hT] at hUnf
      match tag with
      | 0 =>
        simp only [↓reduceIte] at hUnf
        by_cases hb0 : body = 0
        · simp only [hb0, ↓reduceIte] at hUnf
          refine ⟨[], by rw [encodeList_nil]; omega, fun _ ↦ Or.inr (Or.inl ⟨.zero, ?_⟩)⟩
          rw [hTaskEq, hk1, hcEq, hb0, codeTerm_zero]
        · simp only [hb0, ↓reduceIte] at hUnf; omega
      | 1 =>
        simp only [show (1 : Nat) ≠ 0 by omega, ↓reduceIte, Nat.sub_self, Nat.add_zero] at hUnf
        refine ⟨[], by rw [encodeList_nil]; omega, fun _ ↦ Or.inr (Or.inl ⟨.var body, ?_⟩)⟩
        rw [hTaskEq, hk1, hcEq, codeTerm_var]
      | 2 =>
        simp only [show (2 : Nat) ≠ 0 by omega, show (2 - 1) + (1 - 2) ≠ 0 by omega,
          Nat.sub_self, Nat.add_zero, ↓reduceIte] at hUnf
        refine ⟨[consCode 1 body],
          by simp only [encodeList_cons, encodeList_nil, consCode_eq]; omega,
          fun hall ↦ ?_⟩
        rcases hall (consCode 1 body) (by simp) with ⟨f, hf⟩ | ⟨t, ht⟩ | ⟨A, hA⟩
        · have := (consCode_inj hf).1; omega
        · refine Or.inr (Or.inl ⟨.succ t, ?_⟩)
          rw [hTaskEq, hk1, hcEq, (consCode_inj ht).2, codeTerm_succ]
        · have := (consCode_inj hA).1; omega
      | 3 =>
        simp only [show (3 : Nat) ≠ 0 by omega, show (3 - 1) + (1 - 3) ≠ 0 by omega,
          show (3 - 2) + (2 - 3) ≠ 0 by omega, Nat.sub_self, Nat.add_zero, ↓reduceIte] at hUnf
        refine ⟨[consCode 1 (cantorLeft body), consCode 1 (cantorRight body)],
          by simp only [encodeList_cons, encodeList_nil, consCode_eq]; omega, fun hall ↦ ?_⟩
        rcases hall (consCode 1 (cantorLeft body)) (by simp) with ⟨f, hf⟩ | ⟨t₁, ht₁⟩ | ⟨A, hA⟩
        · have := (consCode_inj hf).1; omega
        · rcases hall (consCode 1 (cantorRight body)) (by simp) with ⟨f, hf⟩ | ⟨t₂, ht₂⟩ | ⟨A, hA⟩
          · have := (consCode_inj hf).1; omega
          · refine Or.inr (Or.inl ⟨.pair t₁ t₂, ?_⟩)
            rw [hTaskEq, hk1, hcEq]
            have hbEq : body = cantorPair (codeTerm t₁) (codeTerm t₂) := by
              rw [← (consCode_inj ht₁).2, ← (consCode_inj ht₂).2, cantorPair_cantorLeft_cantorRight]
            rw [hbEq, codeTerm_pair]
          · have := (consCode_inj hA).1; omega
        · have := (consCode_inj hA).1; omega
      | 4 =>
        simp only [show (4 : Nat) ≠ 0 by omega, show (4 - 1) + (1 - 4) ≠ 0 by omega,
          show (4 - 2) + (2 - 4) ≠ 0 by omega, show (4 - 3) + (3 - 4) ≠ 0 by omega,
          Nat.sub_self, Nat.add_zero, ↓reduceIte] at hUnf
        refine ⟨[consCode 0 (cantorLeft body), consCode 1 (cantorRight body)],
          by simp only [encodeList_cons, encodeList_nil, consCode_eq]; omega, fun hall ↦ ?_⟩
        rcases hall (consCode 0 (cantorLeft body)) (by simp) with ⟨f, hf⟩ | ⟨t₁, ht₁⟩ | ⟨A, hA⟩
        · rcases hall (consCode 1 (cantorRight body)) (by simp) with ⟨g, hg⟩ | ⟨t₂, ht₂⟩ | ⟨A, hA⟩
          · have := (consCode_inj hg).1; omega
          · refine Or.inr (Or.inl ⟨.app f t₂, ?_⟩)
            rw [hTaskEq, hk1, hcEq]
            have hbEq : body = cantorPair (codeFun f) (codeTerm t₂) := by
              rw [← (consCode_inj hf).2, ← (consCode_inj ht₂).2, cantorPair_cantorLeft_cantorRight]
            rw [hbEq, codeTerm_app]
          · have := (consCode_inj hA).1; omega
        · have := (consCode_inj ht₁).1; omega
        · have := (consCode_inj hA).1; omega
      | n + 5 =>
        have h0 : n + 5 ≠ 0 := by omega
        have h1 : (n + 5 - 1) + (1 - (n + 5)) ≠ 0 := by omega
        have h2 : (n + 5 - 2) + (2 - (n + 5)) ≠ 0 := by omega
        have h3 : (n + 5 - 3) + (3 - (n + 5)) ≠ 0 := by omega
        have h4 : (n + 5 - 4) + (4 - (n + 5)) ≠ 0 := by omega
        simp only [h0, h1, h2, h3, h4, ↓reduceIte] at hUnf
        omega
    · have h1ne : (kind - 1) + (1 - kind) ≠ 0 := by omega
      simp only [h1ne, ↓reduceIte] at hUnf
      by_cases hk2 : kind = 2
      · have h20 : (kind - 2) + (2 - kind) = 0 := by omega
        simp only [h20, ↓reduceIte] at hUnf
        have hFm := (dAbstract2 (.app ifZeroComb (.pair
          (.pair (.succ (consTerm (wfTaskTerm 1 (.app .left (.var 1)))
            (consTerm (wfTaskTerm 1 (.app .right (.var 1))) .zero)))
            (.app ifZeroComb (.pair
              (.pair (.succ (consTerm (wfTaskTerm 2 (.var 1)) .zero))
                (.app ifZeroComb (.pair
                  (.pair (.succ (consTerm (wfTaskTerm 2 (.app .left (.var 1)))
                    (consTerm (wfTaskTerm 2 (.app .right (.var 1))) .zero))) .zero)
                  (.app eq0Comb (.pair (.var 0) (numeral 4))))))
              (.app eq0Comb (.pair (.var 0) (numeral 3))))))
          (.app eq0Comb (.pair (.var 0) (numeral 2))))) rfl (numeral tag) (numeral body)).sound
            (fun _ ↦ 0)
        simp only [evalForm_eq, Term.subst2_zero, Term.subst2_var0, Term.subst2_var1,
          Term.subst2_succ, Term.subst2_pair, Term.subst2_app, consTerm_subst2, evalTerm_consTerm,
            wfTaskTerm, numeral_subst2, evalTerm_app, evalTerm_pair, evalTerm_zero, evalTerm_succ,
              evalTerm_numeral, evalFun_ifZeroComb, evalFun_eq0Comb, evalFun_left,
                evalFun_right] at hFm
        change evalFun wfFormExpandComb (cantorPair tag body) = _ at hFm
        rw [hFm] at hUnf
        match tag with
        | 2 =>
          simp only [Nat.sub_self, Nat.add_zero, ↓reduceIte] at hUnf
          refine ⟨[consCode 1 (cantorLeft body), consCode 1 (cantorRight body)],
            by simp only [encodeList_cons, encodeList_nil, consCode_eq]; omega, fun hall ↦ ?_⟩
          rcases hall (consCode 1 (cantorLeft body)) (by simp) with ⟨f, hf⟩ | ⟨t₁, ht₁⟩ | ⟨A, hA⟩
          · have := (consCode_inj hf).1; omega
          · rcases hall (consCode 1 (cantorRight body)) (by simp) with ⟨f, hf⟩ | ⟨t₂, ht₂⟩ | ⟨A, hA⟩
            · have := (consCode_inj hf).1; omega
            · refine Or.inr (Or.inr ⟨.eq t₁ t₂, ?_⟩)
              rw [hTaskEq, hk2, hcEq]
              have hbEq : body = cantorPair (codeTerm t₁) (codeTerm t₂) := by
                rw [← (consCode_inj ht₁).2, ← (consCode_inj ht₂).2,
                  cantorPair_cantorLeft_cantorRight]
              rw [hbEq, codeFormula_eq]
            · have := (consCode_inj hA).1; omega
          · have := (consCode_inj hA).1; omega
        | 3 =>
          simp only [show (3 - 2) + (2 - 3) ≠ 0 by omega, Nat.sub_self, Nat.add_zero, ↓reduceIte]
            at hUnf
          refine ⟨[consCode 2 body],
            by simp only [encodeList_cons, encodeList_nil, consCode_eq]; omega, fun hall ↦ ?_⟩
          rcases hall (consCode 2 body) (by simp) with ⟨f, hf⟩ | ⟨t, ht⟩ | ⟨A, hA⟩
          · have := (consCode_inj hf).1; omega
          · have := (consCode_inj ht).1; omega
          · refine Or.inr (Or.inr ⟨.neg A, ?_⟩)
            rw [hTaskEq, hk2, hcEq, (consCode_inj hA).2, codeFormula_neg]
        | 4 =>
          simp only [show (4 - 2) + (2 - 4) ≠ 0 by omega, show (4 - 3) + (3 - 4) ≠ 0 by omega,
            Nat.sub_self, Nat.add_zero, ↓reduceIte] at hUnf
          refine ⟨[consCode 2 (cantorLeft body), consCode 2 (cantorRight body)],
            by simp only [encodeList_cons, encodeList_nil, consCode_eq]; omega, fun hall ↦ ?_⟩
          rcases hall (consCode 2 (cantorLeft body)) (by simp) with ⟨f, hf⟩ | ⟨t, ht⟩ | ⟨A, hA⟩
          · have := (consCode_inj hf).1; omega
          · have := (consCode_inj ht).1; omega
          · rcases hall (consCode 2 (cantorRight body)) (by simp) with ⟨f, hf⟩ | ⟨t, ht⟩ | ⟨B, hB⟩
            · have := (consCode_inj hf).1; omega
            · have := (consCode_inj ht).1; omega
            · refine Or.inr (Or.inr ⟨.imp A B, ?_⟩)
              rw [hTaskEq, hk2, hcEq]
              have hbEq : body = cantorPair (codeFormula A) (codeFormula B) := by
                rw [← (consCode_inj hA).2, ← (consCode_inj hB).2,
                  cantorPair_cantorLeft_cantorRight]
              rw [hbEq, codeFormula_imp]
        | 0 =>
          simp only [show (0 - 2) + (2 - 0) ≠ 0 by omega, show (0 - 3) + (3 - 0) ≠ 0 by omega,
            show (0 - 4) + (4 - 0) ≠ 0 by omega, ↓reduceIte] at hUnf; omega
        | 1 =>
          simp only [show (1 - 2) + (2 - 1) ≠ 0 by omega, show (1 - 3) + (3 - 1) ≠ 0 by omega,
            show (1 - 4) + (4 - 1) ≠ 0 by omega, ↓reduceIte] at hUnf; omega
        | n + 5 =>
          have h2 : (n + 5 - 2) + (2 - (n + 5)) ≠ 0 := by omega
          have h3 : (n + 5 - 3) + (3 - (n + 5)) ≠ 0 := by omega
          have h4 : (n + 5 - 4) + (4 - (n + 5)) ≠ 0 := by omega
          simp only [h2, h3, h4, ↓reduceIte] at hUnf; omega
      · have h2ne : (kind - 2) + (2 - kind) ≠ 0 := by omega
        simp only [h2ne, ↓reduceIte] at hUnf; omega

private theorem wfIter_sound : ∀ (t : Nat) (l : List Nat),
    natIter (evalFun wfStepComb) t (encodeList l + 1) = 1 → ∀ x ∈ l, ValidTask x := by
  intro t
  induction t with
  | zero =>
    intro l h
    simp only [natIter_zero] at h
    cases l with
    | nil => intro x hx; cases hx
    | cons a as => simp only [encodeList_cons, consCode_eq] at h; omega
  | succ t ih =>
    intro l h
    rw [natIter_succ_left] at h
    cases l with
    | nil =>
      rw [encodeList_nil, wfStep_succ_zero, natIter_wfStep_zero] at h
      omega
    | cons task rest =>
      have hExpNe0 : evalFun wfExpandComb task ≠ 0 := by
        intro h0
        have hUnf := (dAbstract (.app ifZeroComb (.pair
          (.pair .zero
            (.app ifZeroComb (.pair
              (.pair .zero
                (.app ifZeroComb (.pair
                  (.pair .zero (.succ (.app appendComb
                    (.pair (.app predComb (.app wfExpandComb
                      (.app headComb (.app predComb (.var 0)))))
                      (.app tailComb (.app predComb (.var 0)))))))
                  (.app wfExpandComb (.app headComb (.app predComb (.var 0)))))))
              (.app predComb (.var 0)))))
          (.var 0))) rfl (numeral (encodeList (task :: rest) + 1))).sound (fun _ ↦ 0)
        simp only [evalForm_eq, Term.subst_app, Term.subst_pair, Term.subst_zero, Term.subst_succ,
          Term.subst_var, ↓reduceIte, evalTerm_app, evalTerm_pair, evalTerm_zero, evalTerm_succ,
          evalTerm_numeral, evalFun_ifZeroComb, evalFun_predComb, Nat.add_sub_cancel] at hUnf
        change evalFun wfStepComb (encodeList (task :: rest) + 1) = _ at hUnf
        rw [encodeList_cons] at hUnf h
        have hCne : consCode task (encodeList rest) ≠ 0 := by rw [consCode_eq]; omega
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, hCne,
          evalFun_headComb_cons, h0] at hUnf
        rw [hUnf, natIter_wfStep_zero] at h
        omega
      obtain ⟨delta, hExp⟩ := Nat.exists_eq_succ_of_ne_zero hExpNe0
      obtain ⟨lDelta, rfl, hValidTask⟩ := wfExpand_sound task delta hExp
      have hStep : evalFun wfStepComb (encodeList (task :: rest) + 1) =
          encodeList (lDelta ++ rest) + 1 := by
        have hD := (dWfStepCons (numeral task) (numeral (encodeList rest))
          (numeral (encodeList lDelta)) (by
            have hE := evalFun_numeral wfExpandComb task
            rw [hExp] at hE
            simpa only [numeral_succ] using hE)).sound (fun _ ↦ 0)
        simp only [evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_succ, evalTerm_numeral,
          evalTerm_consTerm, evalFun_appendComb] at hD
        simpa only [encodeList_cons, consCode_eq] using hD
      rw [hStep] at h
      have hAll := ih (lDelta ++ rest) h
      intro x hx
      cases hx with
      | head => exact hValidTask (fun y hy ↦ hAll y (List.mem_append_left rest hy))
      | tail _ hmem => exact hAll x (List.mem_append_right lDelta hmem)

private theorem isWfComb_sound (kind c : Nat) (h : evalFun (isWfComb kind) c = 0) :
    ValidTask (consCode kind c) := by
  have hRun := (dIsWfRun (Γ := []) kind (numeral c) (by
    have hE := evalFun_numeral (isWfComb kind) c
    rw [h] at hE
    exact .ofDeriv hE)).toDeriv.sound (fun _ ↦ 0)
  simp only [evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_succ, evalTerm_zero,
    evalTerm_numeral, evalTerm_consTerm, wfTaskTerm, evalFun_iterComb] at hRun
  have hRun' : natIter (evalFun wfStepComb) (evalFun (wfTimeComb kind) c)
      (encodeList [consCode kind c] + 1) = 1 := by
    simpa only [encodeList_cons, encodeList_nil, consCode_eq] using hRun
  exact wfIter_sound _ [consCode kind c] hRun' (consCode kind c) (by simp)

/-- Meta-level exact characterization of `isFunComb`. -/
public theorem evalFun_isFunComb_eq_zero_iff (c : Nat) :
    evalFun isFunComb c = 0 ↔ ∃ f : Fun, codeFun f = c := by
  constructor
  · intro h
    rcases isWfComb_sound 0 c h with ⟨f, hf⟩ | ⟨t, ht⟩ | ⟨A, hA⟩
    · exact ⟨f, (consCode_inj hf).2.symm⟩
    · have := (consCode_inj ht).1; omega
    · have := (consCode_inj hA).1; omega
  · rintro ⟨f, rfl⟩
    exact evalFun_isFunComb_codeFun f

/-- Meta-level exact characterization of `isTermComb`. -/
public theorem evalFun_isTermComb_eq_zero_iff (c : Nat) :
    evalFun isTermComb c = 0 ↔ ∃ t : Term, codeTerm t = c := by
  constructor
  · intro h
    rcases isWfComb_sound 1 c h with ⟨f, hf⟩ | ⟨t, ht⟩ | ⟨A, hA⟩
    · have := (consCode_inj hf).1; omega
    · exact ⟨t, (consCode_inj ht).2.symm⟩
    · have := (consCode_inj hA).1; omega
  · rintro ⟨t, rfl⟩
    exact evalFun_isTermComb_codeTerm t

/-- Meta-level exact characterization of `isFormulaComb`. -/
public theorem evalFun_isFormulaComb_eq_zero_iff (c : Nat) :
    evalFun isFormulaComb c = 0 ↔ ∃ A : Formula, codeFormula A = c := by
  constructor
  · intro h
    rcases isWfComb_sound 2 c h with ⟨f, hf⟩ | ⟨t, ht⟩ | ⟨A, hA⟩
    · have := (consCode_inj hf).1; omega
    · have := (consCode_inj ht).1; omega
    · exact ⟨A, (consCode_inj hA).2.symm⟩
  · rintro ⟨A, rfl⟩
    exact evalFun_isFormulaComb_codeFormula A

end Papers.arxiv_2606_12462
