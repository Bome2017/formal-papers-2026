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

public import Papers.arxiv_2606_12462.Parser

/-!
# Strict Landin CK Machine and Gandy–Howard Term-Valued Fuel Majorant

This module formalizes Sections 7.2–7.3 of `arXiv:2606.12462`:
1. Strict 4-frame Landin CK abstract machine `ckStepComb` (`KComp`, `KPair1`, `KPair2`, `KPrec`,
   absorbing error `O` and strict on `⟨Val v, []⟩`) with stack-framing theorem `dCKRunFrame`.
2. Gandy–Howard term-valued step counter `fuelComb : Fun → Fun` (`\fuelG`) and internal
   completeness theorem `dCKComplete (f : Fun) (x : Term)` inside `T`.
-/

namespace Papers.arxiv_2606_12462

public section

/-! ### Section 1: Strict 4-Frame Landin CK Machine -/

/-- Control constructor: evaluate combinator code `cf` on value `v` (tag 0). -/
@[expose] public def ckEvalTerm (cf v : Term) : Term := tagTerm 0 (cf.pair v)
/-- Control constructor: return value `v` to continuation stack (tag 1). -/
@[expose] public def ckValTerm (v : Term) : Term := tagTerm 1 v

/-- Continuation frame `KComp cf` (tag 0): apply `cf` to the returned value. -/
@[expose] public def ckKCompTerm (cf : Term) : Term := tagTerm 0 cf
/-- Continuation frame `KPair1 cg x` (tag 1): save `v₁`, evaluate `cg` on `x`. -/
@[expose] public def ckKPair1Term (cg x : Term) : Term := tagTerm 1 (cg.pair x)
/-- Continuation frame `KPair2 v₁` (tag 2): return `⟨v₁, v₂⟩`. -/
@[expose] public def ckKPair2Term (v₁ : Term) : Term := tagTerm 2 v₁
/-- Continuation frame `KPrec cg a m` (tag 3): evaluate `cg` on `⟨a, ⟨m, r⟩⟩`. -/
@[expose] public def ckKPrecTerm (cg a m : Term) : Term := tagTerm 3 (cg.pair (a.pair m))

/-- Initial CK machine configuration `s ⟨Eval cf x, []⟩`. -/
@[expose] public def ckInitTerm (cf x : Term) : Term :=
  .succ (.pair (ckEvalTerm cf x) .zero)

/-- Halted CK machine configuration `s ⟨Val v, []⟩`. -/
@[expose] public def ckHaltTerm (v : Term) : Term :=
  .succ (.pair (ckValTerm v) .zero)

@[simp] public theorem ckEvalTerm_subst (cf x : Term) (v : Nat) (u : Term) :
    (ckEvalTerm cf x).subst v u = ckEvalTerm (cf.subst v u) (x.subst v u) :=
  tagTerm_subst 0 (.pair cf x) v u
@[simp] public theorem ckEvalTerm_subst2 (cf x u₀ u₁ : Term) :
    (ckEvalTerm cf x).subst2 u₀ u₁ = ckEvalTerm (cf.subst2 u₀ u₁) (x.subst2 u₀ u₁) :=
  tagTerm_subst2 0 (.pair cf x) u₀ u₁
@[simp] public theorem ckEvalTerm_subst3 (cf x u₀ u₁ u₂ : Term) :
    (ckEvalTerm cf x).subst3 u₀ u₁ u₂ = ckEvalTerm (cf.subst3 u₀ u₁ u₂) (x.subst3 u₀ u₁ u₂) :=
  tagTerm_subst3 0 (.pair cf x) u₀ u₁ u₂
@[simp] public theorem ckInitTerm_subst (cf x : Term) (v : Nat) (u : Term) :
    (ckInitTerm cf x).subst v u = ckInitTerm (cf.subst v u) (x.subst v u) := by
  simp only [ckInitTerm, Term.subst_succ, Term.subst_pair, Term.subst_zero, ckEvalTerm_subst]
@[simp] public theorem ckInitTerm_subst2 (cf x u₀ u₁ : Term) :
    (ckInitTerm cf x).subst2 u₀ u₁ = ckInitTerm (cf.subst2 u₀ u₁) (x.subst2 u₀ u₁) := by
  simp only [ckInitTerm, Term.subst2_succ, Term.subst2_pair, Term.subst2_zero, ckEvalTerm_subst2]
@[simp] public theorem ckInitTerm_subst3 (cf x u₀ u₁ u₂ : Term) :
    (ckInitTerm cf x).subst3 u₀ u₁ u₂ = ckInitTerm (cf.subst3 u₀ u₁ u₂) (x.subst3 u₀ u₁ u₂) := by
  simp only [ckInitTerm, Term.subst3_succ, Term.subst3_pair, Term.subst3_zero, ckEvalTerm_subst3]

private def ckEvalStepDispatch (cf v k : Term) : Term :=
  let fb := Term.app predComb cf
  let tag := Term.app .left fb
  let args := Term.app .right fb
  let b0 := Term.succ (.pair (ckValTerm .zero) k)
  let b1 := Term.succ (.pair (ckValTerm (.succ v)) k)
  let b2 := Term.succ (.pair (ckValTerm (.app .left v)) k)
  let b3 := Term.succ (.pair (ckValTerm (.app .right v)) k)
  let b4 := Term.succ (.pair (ckEvalTerm (.app .left args) v)
    (consTerm (ckKPair1Term (.app .right args) v) k))
  let b5 := Term.succ (.pair (ckEvalTerm (.app .right args) v)
    (consTerm (ckKCompTerm (.app .left args)) k))
  let a := Term.app .left v
  let n := Term.app .right v
  let m := Term.app predComb n
  let b6 := Term.app ifZeroComb (.pair (.pair
    (.succ (.pair (ckEvalTerm (.app .left args) a) k))
    (.succ (.pair (ckEvalTerm cf (.pair a m))
      (consTerm (ckKPrecTerm (.app .right args) a m) k)))) n)
  let body := Term.app ifZeroComb (.pair (.pair b0
    (.app ifZeroComb (.pair (.pair b1
      (.app ifZeroComb (.pair (.pair b2
        (.app ifZeroComb (.pair (.pair b3
          (.app ifZeroComb (.pair (.pair b4
            (.app ifZeroComb (.pair (.pair b5
              (.app ifZeroComb (.pair (.pair b6 .zero) (.app eq0Comb (.pair tag (numeral 6))))))
              (.app eq0Comb (.pair tag (numeral 5))))))
            (.app eq0Comb (.pair tag (numeral 4))))))
          (.app eq0Comb (.pair tag (numeral 3))))))
        (.app eq0Comb (.pair tag (numeral 2))))))
      (.app eq0Comb (.pair tag (numeral 1))))))
    tag)
  Term.app ifZeroComb (.pair (.pair .zero body) cf)

private def ckValStepDispatch (v fr kRest : Term) : Term :=
  let fb := Term.app predComb fr
  let tag := Term.app .left fb
  let args := Term.app .right fb
  let b0 := Term.succ (.pair (ckEvalTerm args v) kRest)
  let b1 := Term.succ (.pair (ckEvalTerm (.app .left args) (.app .right args))
    (consTerm (ckKPair2Term v) kRest))
  let b2 := Term.succ (.pair (ckValTerm (.pair args v)) kRest)
  let b3 := Term.succ (.pair (ckEvalTerm (.app .left args)
    (.pair (.app .left (.app .right args)) (.pair (.app .right (.app .right args)) v))) kRest)
  let body := Term.app ifZeroComb (.pair (.pair b0
    (.app ifZeroComb (.pair (.pair b1
      (.app ifZeroComb (.pair (.pair b2
        (.app ifZeroComb (.pair (.pair b3 .zero) (.app eq0Comb (.pair tag (numeral 3))))))
        (.app eq0Comb (.pair tag (numeral 2))))))
      (.app eq0Comb (.pair tag (numeral 1))))))
    tag)
  Term.app ifZeroComb (.pair (.pair .zero body) fr)

/-- Eval-control transition helper `⟨cf, ⟨v, k⟩⟩ ↦ nextState`. -/
public def ckEvalStepComb : Fun :=
  abstract3 (ckEvalStepDispatch (.var 0) (.var 1) (.var 2))

/-- Value-return transition helper `⟨v, ⟨fr, kRest⟩⟩ ↦ nextState`. -/
public def ckValStepComb : Fun :=
  abstract3 (ckValStepDispatch (.var 0) (.var 1) (.var 2))

private def ckStepBody : Term :=
  let st := Term.var 0
  let body := Term.app predComb st
  let ctrl := Term.app .left body
  let k := Term.app .right body
  let cb := Term.app predComb ctrl
  let ctag := Term.app .left cb
  let cargs := Term.app .right cb
  let kb := Term.app predComb k
  let onEval := Term.app ckEvalStepComb (.pair (.app .left cargs) (.pair (.app .right cargs) k))
  let onVal := Term.app ifZeroComb (.pair (.pair .zero
    (.app ckValStepComb (.pair cargs (.pair (.app .left kb) (.app .right kb))))) k)
  let onCtrl := Term.app ifZeroComb (.pair (.pair onEval
    (.app ifZeroComb (.pair (.pair onVal .zero) (.app eq0Comb (.pair ctag (numeral 1)))))) ctag)
  Term.app ifZeroComb (.pair (.pair .zero
    (.app ifZeroComb (.pair (.pair .zero onCtrl) ctrl))) st)

/-- Strict single-step Landin CK machine transition:
- `O ↦ O` (absorbing error)
- `s ⟨Eval cf v, k⟩ ↦ ckEvalStepComb ⟨cf, ⟨v, k⟩⟩`
- `s ⟨Val v, O⟩ ↦ O` (strict on empty stack!)
- `s ⟨Val v, cons fr kRest⟩ ↦ ckValStepComb ⟨v, ⟨fr, kRest⟩⟩`. -/
public def ckStepComb : Fun := abstract ckStepBody

/-- Continuation-stack framing combinator: appends `kCtx` to the continuation stack while
preserving `O`. -/
public def ckFrameComb : Fun :=
  let st := Term.var 0
  let kCtx := Term.var 1
  let body := Term.app predComb st
  abstract2 (.app ifZeroComb (.pair (.pair .zero
    (.succ (.pair (.app .left body) (.app appendComb (.pair (.app .right body) kCtx))))) st))

/-! ### Section 2: Unfolding and Strict Stack-Framing Laws for `ckStepComb` -/

private theorem eval_numeral_subst (n v : Nat) (u : Term) :
    (numeral n).subst v u = numeral n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Term.succ ih

private theorem eval_numeral_subst2 (n : Nat) (t₀ t₁ : Term) :
    (numeral n).subst2 t₀ t₁ = numeral n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Term.succ ih

private theorem eval_numeral_subst3 (n : Nat) (t₀ t₁ t₂ : Term) :
    (numeral n).subst3 t₀ t₁ t₂ = numeral n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Term.succ ih

/-- `ckFrameComb ⟨O, kCtx⟩ = O` in `T`. -/
public def dCKFrameZero (kCtx : Term) :
    Deriv (.eq (.app ckFrameComb (.pair .zero kCtx)) .zero) := by
  have h := dAbstract2 (Term.app ifZeroComb (.pair (.pair .zero
    (.succ (.pair (.app .left (.app predComb (.var 0)))
      (.app appendComb (.pair (.app .right (.app predComb (.var 0))) (.var 1))))))
    (.var 0))) rfl .zero kCtx
  exact dEqTrans h (dIfZeroZero _ _)

/-- `ckFrameComb ⟨s ⟨ctrl, k⟩, kCtx⟩ = s ⟨ctrl, append k kCtx⟩` in `T`. -/
public def dCKFrameSucc (ctrl k kCtx : Term) :
    Deriv (.eq (.app ckFrameComb (.pair (.succ (.pair ctrl k)) kCtx))
      (.succ (.pair ctrl (.app appendComb (.pair k kCtx))))) := by
  have h := dAbstract2 (Term.app ifZeroComb (.pair (.pair .zero
    (.succ (.pair (.app .left (.app predComb (.var 0)))
      (.app appendComb (.pair (.app .right (.app predComb (.var 0))) (.var 1))))))
    (.var 0))) rfl (.succ (.pair ctrl k)) kCtx
  have hP := dPredSucc (.pair ctrl k)
  exact dEqTrans3 h (dIfZeroSucc _ _ _)
    (dCongSucc (dCongPair (dEqTrans (dCongApp .left hP) (.axLeftPair ctrl k))
      (dCongApp appendComb (dCongPair (dEqTrans (dCongApp .right hP) (.axRightPair ctrl k))
        (.axRefl kCtx)))))

/-- `ckStepComb · O = O` in `T`. -/
public def dCKStepErr : Deriv (.eq (.app ckStepComb .zero) .zero) := by
  have h := dAbstract ckStepBody rfl .zero
  change Deriv (.eq (.app ckStepComb .zero) _) at h
  simp only [ckStepBody, Term.subst_zero, Term.subst_var, Term.subst_pair, Term.subst_app,
    ↓reduceIte, eval_numeral_subst] at h
  exact dEqTrans h (dIfZeroZero _ _)

/-- `ckStepComb · (s ⟨Eval cf v, k⟩) = ckEvalStepComb ⟨cf, ⟨v, k⟩⟩` in `T`. -/
public def dCKStepEval (cf v k : Term) :
    Deriv (.eq (.app ckStepComb (.succ (.pair (ckEvalTerm cf v) k)))
      (.app ckEvalStepComb (.pair cf (.pair v k)))) := by
  have h := dAbstract ckStepBody rfl (.succ (.pair (ckEvalTerm cf v) k))
  change Deriv (.eq (.app ckStepComb (.succ (.pair (ckEvalTerm cf v) k))) _) at h
  simp only [ckStepBody, Term.subst_zero, Term.subst_var, Term.subst_pair, Term.subst_app,
    ↓reduceIte, eval_numeral_subst] at h
  have hB := dPredSucc (.pair (ckEvalTerm cf v) k)
  have hCtrl : Deriv (.eq (.app .left (.app predComb (.succ (.pair (ckEvalTerm cf v) k))))
      (ckEvalTerm cf v)) := dEqTrans (dCongApp .left hB) (.axLeftPair _ _)
  have hK : Deriv (.eq (.app .right (.app predComb (.succ (.pair (ckEvalTerm cf v) k)))) k) :=
    dEqTrans (dCongApp .right hB) (.axRightPair _ _)
  have hCb : Deriv (.eq (.app predComb (.app .left (.app predComb
      (.succ (.pair (ckEvalTerm cf v) k))))) (.pair .zero (.pair cf v))) :=
    dEqTrans (dCongApp predComb hCtrl) (dPredSucc (.pair .zero (.pair cf v)))
  have hTag : Deriv (.eq (.app .left (.app predComb (.app .left (.app predComb
      (.succ (.pair (ckEvalTerm cf v) k)))))) .zero) :=
    dEqTrans (dCongApp .left hCb) (.axLeftPair .zero (.pair cf v))
  have hArgs : Deriv (.eq (.app .right (.app predComb (.app .left (.app predComb
      (.succ (.pair (ckEvalTerm cf v) k)))))) (.pair cf v)) :=
    dEqTrans (dCongApp .right hCb) (.axRightPair .zero (.pair cf v))
  exact dEqTrans4 h (dIfZeroSucc _ _ _)
    (dEqTrans3 (dCongApp ifZeroComb (dCongPair (.axRefl _) hCtrl))
      (dIfZeroSucc _ _ _)
      (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _) hTag)) (dIfZeroZero _ _)))
    (dCongApp ckEvalStepComb (dCongPair (dEqTrans (dCongApp .left hArgs) (.axLeftPair cf v))
      (dCongPair (dEqTrans (dCongApp .right hArgs) (.axRightPair cf v)) hK)))

/-- `ckStepComb · (s ⟨Val v, O⟩) = O` in `T` (strict on halted states!). -/
public def dCKStepValNil (v : Term) :
    Deriv (.eq (.app ckStepComb (ckHaltTerm v)) .zero) := by
  have h := dAbstract ckStepBody rfl (ckHaltTerm v)
  change Deriv (.eq (.app ckStepComb (ckHaltTerm v)) _) at h
  simp only [ckStepBody, Term.subst_zero, Term.subst_var, Term.subst_pair, Term.subst_app,
    ↓reduceIte, eval_numeral_subst] at h
  have hB := dPredSucc (.pair (ckValTerm v) .zero)
  have hCtrl : Deriv (.eq (.app .left (.app predComb (ckHaltTerm v))) (ckValTerm v)) :=
    dEqTrans (dCongApp .left hB) (.axLeftPair _ _)
  have hK : Deriv (.eq (.app .right (.app predComb (ckHaltTerm v))) .zero) :=
    dEqTrans (dCongApp .right hB) (.axRightPair _ _)
  have hCb : Deriv (.eq (.app predComb (.app .left (.app predComb (ckHaltTerm v))))
      (.pair (numeral 1) v)) :=
    dEqTrans (dCongApp predComb hCtrl) (dPredSucc (.pair (numeral 1) v))
  have hTag : Deriv (.eq (.app .left (.app predComb (.app .left (.app predComb (ckHaltTerm v)))))
      (numeral 1)) :=
    dEqTrans (dCongApp .left hCb) (.axLeftPair (numeral 1) v)
  exact dEqTrans4 h (dIfZeroSucc _ _ _)
    (dEqTrans4 (dCongApp ifZeroComb (dCongPair (.axRefl _) hCtrl)) (dIfZeroSucc _ _ _)
      (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _) hTag)) (dIfZeroSucc _ _ .zero))
      (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _)
        (dEqTrans (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 1))))
          (.mp (dEq0True _ _) (.axRefl _)))))
        (dIfZeroZero _ _)))
    (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _) hK)) (dIfZeroZero _ _))

/-- `ckStepComb · (s ⟨Val v, cons fr kRest⟩) = ckValStepComb ⟨v, ⟨fr, kRest⟩⟩` in `T`. -/
public def dCKStepValCons (v fr kRest : Term) :
    Deriv (.eq (.app ckStepComb (.succ (.pair (ckValTerm v) (consTerm fr kRest))))
      (.app ckValStepComb (.pair v (.pair fr kRest)))) := by
  have h := dAbstract ckStepBody rfl (.succ (.pair (ckValTerm v) (consTerm fr kRest)))
  change Deriv (.eq (.app ckStepComb (.succ (.pair (ckValTerm v) (consTerm fr kRest)))) _) at h
  simp only [ckStepBody, Term.subst_zero, Term.subst_var, Term.subst_pair, Term.subst_app,
    ↓reduceIte, eval_numeral_subst] at h
  have hB := dPredSucc (.pair (ckValTerm v) (consTerm fr kRest))
  have hCtrl : Deriv (.eq (.app .left (.app predComb
      (.succ (.pair (ckValTerm v) (consTerm fr kRest)))))
      (ckValTerm v)) := dEqTrans (dCongApp .left hB) (.axLeftPair _ _)
  have hK : Deriv (.eq (.app .right (.app predComb
      (.succ (.pair (ckValTerm v) (consTerm fr kRest)))))
      (consTerm fr kRest)) := dEqTrans (dCongApp .right hB) (.axRightPair _ _)
  have hCb : Deriv (.eq (.app predComb (.app .left (.app predComb
      (.succ (.pair (ckValTerm v) (consTerm fr kRest)))))) (.pair (numeral 1) v)) :=
    dEqTrans (dCongApp predComb hCtrl) (dPredSucc (.pair (numeral 1) v))
  have hTag : Deriv (.eq (.app .left (.app predComb (.app .left (.app predComb
      (.succ (.pair (ckValTerm v) (consTerm fr kRest))))))) (numeral 1)) :=
    dEqTrans (dCongApp .left hCb) (.axLeftPair (numeral 1) v)
  have hVal : Deriv (.eq (.app .right (.app predComb (.app .left (.app predComb
      (.succ (.pair (ckValTerm v) (consTerm fr kRest))))))) v) :=
    dEqTrans (dCongApp .right hCb) (.axRightPair (numeral 1) v)
  have hKb : Deriv (.eq (.app predComb (.app .right (.app predComb
      (.succ (.pair (ckValTerm v) (consTerm fr kRest)))))) (.pair fr kRest)) :=
    dEqTrans (dCongApp predComb hK) (dPredSucc (.pair fr kRest))
  exact dEqTrans4 h (dIfZeroSucc _ _ _)
    (dEqTrans4 (dCongApp ifZeroComb (dCongPair (.axRefl _) hCtrl)) (dIfZeroSucc _ _ _)
      (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _) hTag)) (dIfZeroSucc _ _ .zero))
      (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _)
        (dEqTrans (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 1))))
          (.mp (dEq0True _ _) (.axRefl _)))))
        (dIfZeroZero _ _)))
    (dEqTrans3 (dCongApp ifZeroComb (dCongPair (.axRefl _) hK)) (dIfZeroSucc _ _ _)
      (dCongApp ckValStepComb (dCongPair hVal
        (dCongPair (dEqTrans (dCongApp .left hKb) (.axLeftPair fr kRest))
          (dEqTrans (dCongApp .right hKb) (.axRightPair fr kRest))))))

private def dCKEvalZero (v k : Term) :
    Deriv (.eq (.app ckEvalStepComb (.pair .zero (.pair v k))) .zero) := by
  have h := dAbstract3 (ckEvalStepDispatch (.var 0) (.var 1) (.var 2)) rfl .zero v k
  change Deriv (.eq (.app ckEvalStepComb (.pair .zero (.pair v k))) _) at h
  simp only [ckEvalStepDispatch, ckEvalTerm, ckValTerm, ckKCompTerm, ckKPair1Term, ckKPrecTerm,
    tagTerm_subst3, consTerm_subst3, Term.subst3_zero, Term.subst3_var0, Term.subst3_var1,
      Term.subst3_var2, Term.subst3_succ, Term.subst3_pair, Term.subst3_app,
        eval_numeral_subst3] at h
  exact dEqTrans h (dIfZeroZero _ _)

private def dCKValZero (v kRest : Term) :
    Deriv (.eq (.app ckValStepComb (.pair v (.pair .zero kRest))) .zero) := by
  have h := dAbstract3 (ckValStepDispatch (.var 0) (.var 1) (.var 2)) rfl v .zero kRest
  change Deriv (.eq (.app ckValStepComb (.pair v (.pair .zero kRest))) _) at h
  simp only [ckValStepDispatch, ckEvalTerm, ckValTerm, ckKPair2Term, tagTerm_subst3,
    consTerm_subst3, Term.subst3_zero, Term.subst3_var0, Term.subst3_var1, Term.subst3_var2,
      Term.subst3_succ, Term.subst3_pair, Term.subst3_app, eval_numeral_subst3] at h
  exact dEqTrans h (dIfZeroZero _ _)

private def dCKEvalUnfold (cf v k : Term) :
    Deriv (.eq (.app ckEvalStepComb (.pair cf (.pair v k))) (ckEvalStepDispatch cf v k)) := by
  have h := dAbstract3 (ckEvalStepDispatch (.var 0) (.var 1) (.var 2)) rfl cf v k
  change Deriv (.eq (.app ckEvalStepComb (.pair cf (.pair v k))) _) at h
  simpa only [ckEvalStepDispatch, ckEvalTerm, ckValTerm, ckKCompTerm, ckKPair1Term, ckKPrecTerm,
    tagTerm_subst3, consTerm_subst3, Term.subst3_zero, Term.subst3_var0, Term.subst3_var1,
      Term.subst3_var2, Term.subst3_var_ge3, Term.subst3_succ, Term.subst3_pair, Term.subst3_app,
        ↓reduceIte, eval_numeral_subst3] using h

private def dCKValUnfold (v fr kRest : Term) :
    Deriv (.eq (.app ckValStepComb (.pair v (.pair fr kRest))) (ckValStepDispatch v fr kRest)) := by
  have h := dAbstract3 (ckValStepDispatch (.var 0) (.var 1) (.var 2)) rfl v fr kRest
  change Deriv (.eq (.app ckValStepComb (.pair v (.pair fr kRest))) _) at h
  simpa only [ckValStepDispatch, ckEvalTerm, ckValTerm, ckKPair2Term, tagTerm_subst3,
    consTerm_subst3, Term.subst3_zero, Term.subst3_var0, Term.subst3_var1, Term.subst3_var2,
      Term.subst3_var_ge3, Term.subst3_succ, Term.subst3_pair, Term.subst3_app, ↓reduceIte,
        eval_numeral_subst3] using h

private def dCKEvalStepFrame (cf v k kCtx : Term) :
    Deriv (.imp (.neg (.eq (.app ckEvalStepComb (.pair cf (.pair v k))) .zero))
      (.eq (.app ckEvalStepComb (.pair cf (.pair v (.app appendComb (.pair k kCtx)))))
        (.app ckFrameComb (.pair (.app ckEvalStepComb (.pair cf (.pair v k))) kCtx)))) := by
  let k' := Term.app appendComb (.pair k kCtx)
  let s0 := Term.app ckEvalStepComb (.pair cf (.pair v k))
  let s1 := Term.app ckEvalStepComb (.pair cf (.pair v k'))
  let goal : Formula := .eq s1 (.app ckFrameComb (.pair s0 kCtx))
  let fb := Term.app predComb cf
  let tag := Term.app .left fb
  let args := Term.app .right fb
  have finish {c0 rK rK' : Term} {Γ : List Formula}
      (h0 : DerivCtx Γ (.eq s0 (.succ (.pair c0 rK))))
      (h1 : DerivCtx Γ (.eq s1 (.succ (.pair c0 rK'))))
      (hK : DerivCtx Γ (.eq rK' (.app appendComb (.pair rK kCtx)))) :
      DerivCtx Γ goal :=
    DerivCtx.eqTrans3 h1 (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl c0) hK))
      (DerivCtx.eqSymm (DerivCtx.eqTrans
        (DerivCtx.congApp ckFrameComb (DerivCtx.congPair h0 (.eqRefl kCtx)))
        (.ofDeriv (dCKFrameSucc c0 rK kCtx))))
  refine (DerivCtx.casesZeroSucc cf (Q := goal) ?_ ?_).deduct.toDeriv
  · exact DerivCtx.exFalso _ .hyp1
      (DerivCtx.eqTrans (DerivCtx.congApp ckEvalStepComb (DerivCtx.congPair .hyp0 (.eqRefl _)))
        (.ofDeriv (dCKEvalZero v k)))
  · let fb2 := Term.app pred2Comb (.pair .zero cf)
    let Γc : List Formula := [.eq cf (.succ fb2), .neg (.eq s0 .zero)]
    have h0D : DerivCtx Γc (.eq s0
        (.app ifZeroComb (.pair (.pair (.succ (.pair (ckValTerm .zero) k))
          (.app ifZeroComb (.pair (.pair (.succ (.pair (ckValTerm (.succ v)) k))
            (.app ifZeroComb (.pair (.pair (.succ (.pair (ckValTerm (.app .left v)) k))
              (.app ifZeroComb (.pair (.pair (.succ (.pair (ckValTerm (.app .right v)) k))
                (.app ifZeroComb (.pair (.pair
                  (.succ (.pair (ckEvalTerm (.app .left args) v)
                    (consTerm (ckKPair1Term (.app .right args) v) k)))
                  (.app ifZeroComb (.pair (.pair
                    (.succ (.pair (ckEvalTerm (.app .right args) v)
                      (consTerm (ckKCompTerm (.app .left args)) k)))
                    (.app ifZeroComb (.pair (.pair
                      (.app ifZeroComb (.pair (.pair
                        (.succ (.pair (ckEvalTerm (.app .left args) (.app .left v)) k))
                        (.succ (.pair (ckEvalTerm cf
                          (.pair (.app .left v) (.app predComb (.app .right v))))
                          (consTerm (ckKPrecTerm (.app .right args) (.app .left v)
                            (.app predComb (.app .right v))) k))))
                        (.app .right v))) .zero)
                      (.app eq0Comb (.pair tag (numeral 6))))))
                    (.app eq0Comb (.pair tag (numeral 5))))))
                  (.app eq0Comb (.pair tag (numeral 4))))))
                (.app eq0Comb (.pair tag (numeral 3))))))
              (.app eq0Comb (.pair tag (numeral 2))))))
            (.app eq0Comb (.pair tag (numeral 1)))))) tag))) :=
      DerivCtx.eqTrans3 (.ofDeriv (dCKEvalUnfold cf v k))
        (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
        (.ofDeriv (dIfZeroSucc _ _ _))
    have h1D : DerivCtx Γc (.eq s1
        (.app ifZeroComb (.pair (.pair (.succ (.pair (ckValTerm .zero) k'))
          (.app ifZeroComb (.pair (.pair (.succ (.pair (ckValTerm (.succ v)) k'))
            (.app ifZeroComb (.pair (.pair (.succ (.pair (ckValTerm (.app .left v)) k'))
              (.app ifZeroComb (.pair (.pair (.succ (.pair (ckValTerm (.app .right v)) k'))
                (.app ifZeroComb (.pair (.pair
                  (.succ (.pair (ckEvalTerm (.app .left args) v)
                    (consTerm (ckKPair1Term (.app .right args) v) k')))
                  (.app ifZeroComb (.pair (.pair
                    (.succ (.pair (ckEvalTerm (.app .right args) v)
                      (consTerm (ckKCompTerm (.app .left args)) k')))
                    (.app ifZeroComb (.pair (.pair
                      (.app ifZeroComb (.pair (.pair
                        (.succ (.pair (ckEvalTerm (.app .left args) (.app .left v)) k'))
                        (.succ (.pair (ckEvalTerm cf
                          (.pair (.app .left v) (.app predComb (.app .right v))))
                          (consTerm (ckKPrecTerm (.app .right args) (.app .left v)
                            (.app predComb (.app .right v))) k'))))
                        (.app .right v))) .zero)
                      (.app eq0Comb (.pair tag (numeral 6))))))
                    (.app eq0Comb (.pair tag (numeral 5))))))
                  (.app eq0Comb (.pair tag (numeral 4))))))
                (.app eq0Comb (.pair tag (numeral 3))))))
              (.app eq0Comb (.pair tag (numeral 2))))))
            (.app eq0Comb (.pair tag (numeral 1)))))) tag))) :=
      DerivCtx.eqTrans3 (.ofDeriv (dCKEvalUnfold cf v k'))
        (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
        (.ofDeriv (dIfZeroSucc _ _ _))
    refine DerivCtx.byCases (P := .eq tag .zero) ?_ ?_
    · exact finish
        (DerivCtx.eqTrans3 h0D.shift
          (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
          (.ofDeriv (dIfZeroZero _ _)))
        (DerivCtx.eqTrans3 h1D.shift
          (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
          (.ofDeriv (dIfZeroZero _ _)))
        (.eqRefl k')
    · have h0_1 := DerivCtx.eqTrans h0D.shift (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp0)
      have h1_1 := DerivCtx.eqTrans h1D.shift (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp0)
      refine DerivCtx.byCases (P := .eq (.app eq0Comb (.pair tag (numeral 1))) .zero) ?_ ?_
      · exact finish
          (DerivCtx.eqTrans3 h0_1.shift
            (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
            (.ofDeriv (dIfZeroZero _ _)))
          (DerivCtx.eqTrans3 h1_1.shift
            (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
            (.ofDeriv (dIfZeroZero _ _)))
          (.eqRefl k')
      · have h0_2 := DerivCtx.eqTrans h0_1.shift (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp0)
        have h1_2 := DerivCtx.eqTrans h1_1.shift (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp0)
        refine DerivCtx.byCases (P := .eq (.app eq0Comb (.pair tag (numeral 2))) .zero) ?_ ?_
        · exact finish
            (DerivCtx.eqTrans3 h0_2.shift
              (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
              (.ofDeriv (dIfZeroZero _ _)))
            (DerivCtx.eqTrans3 h1_2.shift
              (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
              (.ofDeriv (dIfZeroZero _ _)))
            (.eqRefl k')
        · have h0_3 := DerivCtx.eqTrans h0_2.shift (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp0)
          have h1_3 := DerivCtx.eqTrans h1_2.shift (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp0)
          refine DerivCtx.byCases (P := .eq (.app eq0Comb (.pair tag (numeral 3))) .zero) ?_ ?_
          · exact finish
              (DerivCtx.eqTrans3 h0_3.shift
                (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
                (.ofDeriv (dIfZeroZero _ _)))
              (DerivCtx.eqTrans3 h1_3.shift
                (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
                (.ofDeriv (dIfZeroZero _ _)))
              (.eqRefl k')
          · have h0_4 := DerivCtx.eqTrans h0_3.shift (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp0)
            have h1_4 := DerivCtx.eqTrans h1_3.shift (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp0)
            refine DerivCtx.byCases (P := .eq (.app eq0Comb (.pair tag (numeral 4))) .zero) ?_ ?_
            · exact finish
                (DerivCtx.eqTrans3 h0_4.shift
                  (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
                  (.ofDeriv (dIfZeroZero _ _)))
                (DerivCtx.eqTrans3 h1_4.shift
                  (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
                  (.ofDeriv (dIfZeroZero _ _)))
                (DerivCtx.eqSymm (.ofDeriv (dAppendCons _ k kCtx)))
            · have h0_5 := DerivCtx.eqTrans h0_4.shift (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp0)
              have h1_5 := DerivCtx.eqTrans h1_4.shift (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp0)
              refine DerivCtx.byCases (P := .eq (.app eq0Comb (.pair tag (numeral 5))) .zero) ?_ ?_
              · exact finish
                  (DerivCtx.eqTrans3 h0_5.shift
                    (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
                    (.ofDeriv (dIfZeroZero _ _)))
                  (DerivCtx.eqTrans3 h1_5.shift
                    (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
                    (.ofDeriv (dIfZeroZero _ _)))
                  (DerivCtx.eqSymm (.ofDeriv (dAppendCons _ k kCtx)))
              · have h0_6 :=
                  DerivCtx.eqTrans h0_5.shift (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp0)
                have h1_6 :=
                  DerivCtx.eqTrans h1_5.shift (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp0)
                refine DerivCtx.byCases (P :=
                  .eq (.app eq0Comb (.pair tag (numeral 6))) .zero) ?_ ?_
                · have h0B6 := DerivCtx.eqTrans3 h0_6.shift
                    (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
                    (.ofDeriv (dIfZeroZero _ _))
                  have h1B6 := DerivCtx.eqTrans3 h1_6.shift
                    (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
                    (.ofDeriv (dIfZeroZero _ _))
                  refine DerivCtx.byCases (P := .eq (.app .right v) .zero) ?_ ?_
                  · exact finish
                      (DerivCtx.eqTrans3 h0B6.shift
                        (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
                        (.ofDeriv (dIfZeroZero _ _)))
                      (DerivCtx.eqTrans3 h1B6.shift
                        (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
                        (.ofDeriv (dIfZeroZero _ _)))
                      (.eqRefl k')
                  · exact finish
                      (DerivCtx.eqTrans h0B6.shift (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp0))
                      (DerivCtx.eqTrans h1B6.shift (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp0))
                      (DerivCtx.eqSymm (.ofDeriv (dAppendCons _ k kCtx)))
                · have hZero := DerivCtx.eqTrans h0_6.shift
                    (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp0)
                  exact DerivCtx.exFalso _
                    DerivCtx.hyp3.shift.shift.shift.shift.shift hZero

private def dCKValStepFrame (v fr kRest kCtx : Term) :
    Deriv (.imp (.neg (.eq (.app ckValStepComb (.pair v (.pair fr kRest))) .zero))
      (.eq (.app ckValStepComb (.pair v (.pair fr (.app appendComb (.pair kRest kCtx)))))
        (.app ckFrameComb (.pair (.app ckValStepComb (.pair v (.pair fr kRest))) kCtx)))) := by
  let k' := Term.app appendComb (.pair kRest kCtx)
  let s0 := Term.app ckValStepComb (.pair v (.pair fr kRest))
  let s1 := Term.app ckValStepComb (.pair v (.pair fr k'))
  let goal : Formula := .eq s1 (.app ckFrameComb (.pair s0 kCtx))
  let fb := Term.app predComb fr
  let tag := Term.app .left fb
  let args := Term.app .right fb
  have finish {c0 rK rK' : Term} {Γ : List Formula}
      (h0 : DerivCtx Γ (.eq s0 (.succ (.pair c0 rK))))
      (h1 : DerivCtx Γ (.eq s1 (.succ (.pair c0 rK'))))
      (hK : DerivCtx Γ (.eq rK' (.app appendComb (.pair rK kCtx)))) :
      DerivCtx Γ goal :=
    DerivCtx.eqTrans3 h1 (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl c0) hK))
      (DerivCtx.eqSymm (DerivCtx.eqTrans
        (DerivCtx.congApp ckFrameComb (DerivCtx.congPair h0 (.eqRefl kCtx)))
        (.ofDeriv (dCKFrameSucc c0 rK kCtx))))
  refine (DerivCtx.casesZeroSucc fr (Q := goal) ?_ ?_).deduct.toDeriv
  · exact DerivCtx.exFalso _ .hyp1
      (DerivCtx.eqTrans (DerivCtx.congApp ckValStepComb
        (DerivCtx.congPair (.eqRefl v) (DerivCtx.congPair .hyp0 (.eqRefl _))))
        (.ofDeriv (dCKValZero v kRest)))
  · let fb2 := Term.app pred2Comb (.pair .zero fr)
    let Γc : List Formula := [.eq fr (.succ fb2), .neg (.eq s0 .zero)]
    have h0D : DerivCtx Γc (.eq s0
        (.app ifZeroComb (.pair (.pair (.succ (.pair (ckEvalTerm args v) kRest))
          (.app ifZeroComb (.pair (.pair
            (.succ (.pair (ckEvalTerm (.app .left args) (.app .right args))
              (consTerm (ckKPair2Term v) kRest)))
            (.app ifZeroComb (.pair (.pair (.succ (.pair (ckValTerm (.pair args v)) kRest))
              (.app ifZeroComb (.pair (.pair
                (.succ (.pair (ckEvalTerm (.app .left args)
                  (.pair (.app .left (.app .right args))
                    (.pair (.app .right (.app .right args)) v))) kRest)) .zero)
                (.app eq0Comb (.pair tag (numeral 3))))))
              (.app eq0Comb (.pair tag (numeral 2))))))
            (.app eq0Comb (.pair tag (numeral 1)))))) tag))) :=
      DerivCtx.eqTrans3 (.ofDeriv (dCKValUnfold v fr kRest))
        (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
        (.ofDeriv (dIfZeroSucc _ _ _))
    have h1D : DerivCtx Γc (.eq s1
        (.app ifZeroComb (.pair (.pair (.succ (.pair (ckEvalTerm args v) k'))
          (.app ifZeroComb (.pair (.pair
            (.succ (.pair (ckEvalTerm (.app .left args) (.app .right args))
              (consTerm (ckKPair2Term v) k')))
            (.app ifZeroComb (.pair (.pair (.succ (.pair (ckValTerm (.pair args v)) k'))
              (.app ifZeroComb (.pair (.pair
                (.succ (.pair (ckEvalTerm (.app .left args)
                  (.pair (.app .left (.app .right args))
                    (.pair (.app .right (.app .right args)) v))) k')) .zero)
                (.app eq0Comb (.pair tag (numeral 3))))))
              (.app eq0Comb (.pair tag (numeral 2))))))
            (.app eq0Comb (.pair tag (numeral 1)))))) tag))) :=
      DerivCtx.eqTrans3 (.ofDeriv (dCKValUnfold v fr k'))
        (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
        (.ofDeriv (dIfZeroSucc _ _ _))
    refine DerivCtx.byCases (P := .eq tag .zero) ?_ ?_
    · exact finish
        (DerivCtx.eqTrans3 h0D.shift
          (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
          (.ofDeriv (dIfZeroZero _ _)))
        (DerivCtx.eqTrans3 h1D.shift
          (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
          (.ofDeriv (dIfZeroZero _ _)))
        (.eqRefl k')
    · have h0_1 := DerivCtx.eqTrans h0D.shift (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp0)
      have h1_1 := DerivCtx.eqTrans h1D.shift (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp0)
      refine DerivCtx.byCases (P := .eq (.app eq0Comb (.pair tag (numeral 1))) .zero) ?_ ?_
      · exact finish
          (DerivCtx.eqTrans3 h0_1.shift
            (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
            (.ofDeriv (dIfZeroZero _ _)))
          (DerivCtx.eqTrans3 h1_1.shift
            (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
            (.ofDeriv (dIfZeroZero _ _)))
          (DerivCtx.eqSymm (.ofDeriv (dAppendCons _ kRest kCtx)))
      · have h0_2 := DerivCtx.eqTrans h0_1.shift (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp0)
        have h1_2 := DerivCtx.eqTrans h1_1.shift (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp0)
        refine DerivCtx.byCases (P := .eq (.app eq0Comb (.pair tag (numeral 2))) .zero) ?_ ?_
        · exact finish
            (DerivCtx.eqTrans3 h0_2.shift
              (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
              (.ofDeriv (dIfZeroZero _ _)))
            (DerivCtx.eqTrans3 h1_2.shift
              (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
              (.ofDeriv (dIfZeroZero _ _)))
            (.eqRefl k')
        · have h0_3 := DerivCtx.eqTrans h0_2.shift (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp0)
          have h1_3 := DerivCtx.eqTrans h1_2.shift (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp0)
          refine DerivCtx.byCases (P := .eq (.app eq0Comb (.pair tag (numeral 3))) .zero) ?_ ?_
          · exact finish
              (DerivCtx.eqTrans3 h0_3.shift
                (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
                (.ofDeriv (dIfZeroZero _ _)))
              (DerivCtx.eqTrans3 h1_3.shift
                (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
                (.ofDeriv (dIfZeroZero _ _)))
              (.eqRefl k')
          · have hZero := DerivCtx.eqTrans h0_3.shift
              (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp0)
            exact DerivCtx.exFalso _ DerivCtx.hyp3.shift.shift hZero

/-- Single-step strict stack-framing for `ckStepComb` inside `T`. -/
public def dCKStepFrame (st kCtx : Term) :
    Deriv (.imp (.neg (.eq (.app ckStepComb st) .zero))
      (.eq (.app ckStepComb (.app ckFrameComb (.pair st kCtx)))
        (.app ckFrameComb (.pair (.app ckStepComb st) kCtx)))) := by
  let goal : Formula :=
    .eq (.app ckStepComb (.app ckFrameComb (.pair st kCtx)))
      (.app ckFrameComb (.pair (.app ckStepComb st) kCtx))
  refine (DerivCtx.casesZeroSucc st (Q := goal) ?_ ?_).deduct.toDeriv
  · exact DerivCtx.exFalso _ .hyp1
      (DerivCtx.eqTrans (DerivCtx.congApp ckStepComb .hyp0) (.ofDeriv dCKStepErr))
  · let b := Term.app pred2Comb (.pair .zero st)
    let ctrl := Term.app .left b
    let k := Term.app .right b
    let Γs : List Formula := [.eq st (.succ b), .neg (.eq (.app ckStepComb st) .zero)]
    have hStEq : DerivCtx Γs (.eq st (.succ (.pair ctrl k))) :=
      DerivCtx.eqTrans .hyp0 (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight b))))
    have hFrameSt : DerivCtx Γs (.eq (.app ckFrameComb (.pair st kCtx))
        (.succ (.pair ctrl (.app appendComb (.pair k kCtx))))) :=
      DerivCtx.eqTrans (DerivCtx.congApp ckFrameComb (DerivCtx.congPair hStEq (.eqRefl kCtx)))
        (.ofDeriv (dCKFrameSucc ctrl k kCtx))
    refine DerivCtx.casesZeroSucc ctrl (Q := goal) ?_ ?_
    · have hUnf : Deriv (.eq (.app ckStepComb (.succ (.pair .zero k))) .zero) := by
        have h := dAbstract ckStepBody rfl (.succ (.pair .zero k))
        change Deriv (.eq (.app ckStepComb (.succ (.pair .zero k))) _) at h
        simp only [ckStepBody, Term.subst_zero, Term.subst_var, Term.subst_pair, Term.subst_app,
          ↓reduceIte, eval_numeral_subst] at h
        have hC : Deriv (.eq (.app .left (.app predComb (.succ (.pair .zero k)))) .zero) :=
          dEqTrans (dCongApp .left (dPredSucc _)) (.axLeftPair .zero k)
        exact dEqTrans4 h (dIfZeroSucc _ _ _)
          (dCongApp ifZeroComb (dCongPair (.axRefl _) hC)) (dIfZeroZero _ _)
      exact DerivCtx.exFalso _ .hyp2
        (DerivCtx.eqTrans (DerivCtx.congApp ckStepComb
          (DerivCtx.eqTrans hStEq.shift (DerivCtx.congSucc (DerivCtx.congPair .hyp0 (.eqRefl k)))))
          (.ofDeriv hUnf))
    · let cb := Term.app pred2Comb (.pair .zero ctrl)
      let ctag := Term.app .left cb
      let cargs := Term.app .right cb
      let Γc : List Formula :=
        [.eq ctrl (.succ cb), .eq st (.succ b), .neg (.eq (.app ckStepComb st) .zero)]
      have hCtrlEq : DerivCtx Γc (.eq ctrl (.succ (.pair ctag cargs))) :=
        DerivCtx.eqTrans .hyp0
          (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight cb))))
      refine DerivCtx.byCases (P := .eq ctag .zero) ?_ ?_
      · let cf := Term.app .left cargs
        let v := Term.app .right cargs
        let Γe : List Formula := .eq ctag .zero :: Γc
        have hCtrlE : DerivCtx Γe (.eq ctrl (ckEvalTerm cf v)) :=
          DerivCtx.eqTrans hCtrlEq.shift (DerivCtx.congSucc (DerivCtx.congPair .hyp0
            (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight cargs)))))
        have hStep0 : DerivCtx Γe (.eq (.app ckStepComb st)
            (.app ckEvalStepComb (.pair cf (.pair v k)))) :=
          DerivCtx.eqTrans (DerivCtx.congApp ckStepComb
            (DerivCtx.eqTrans hStEq.shift.shift
              (DerivCtx.congSucc (DerivCtx.congPair hCtrlE (.eqRefl k)))))
            (.ofDeriv (dCKStepEval cf v k))
        have hStep0Ne : DerivCtx Γe
            (.neg (.eq (.app ckEvalStepComb (.pair cf (.pair v k))) .zero)) :=
          DerivCtx.negIntro (DerivCtx.eqTrans hStep0.shift .hyp0) DerivCtx.hyp3.shift
        exact DerivCtx.eqTrans4
          (DerivCtx.congApp ckStepComb (DerivCtx.eqTrans hFrameSt.shift.shift
            (DerivCtx.congSucc (DerivCtx.congPair hCtrlE (.eqRefl _)))))
          (.ofDeriv (dCKStepEval cf v (.app appendComb (.pair k kCtx))))
          (.mp (.ofDeriv (dCKEvalStepFrame cf v k kCtx)) hStep0Ne)
          (DerivCtx.congApp ckFrameComb (DerivCtx.congPair (DerivCtx.eqSymm hStep0) (.eqRefl kCtx)))
      · refine DerivCtx.byCases (P := .eq ctag (numeral 1)) ?_ ?_
        · let Γv : List Formula := .eq ctag (numeral 1) :: .neg (.eq ctag .zero) :: Γc
          have hCtrlV : DerivCtx Γv (.eq ctrl (ckValTerm cargs)) :=
            DerivCtx.eqTrans hCtrlEq.shift.shift
              (DerivCtx.congSucc (DerivCtx.congPair .hyp0 (.eqRefl _)))
          refine DerivCtx.casesZeroSucc k (Q := goal) ?_ ?_
          · exact DerivCtx.exFalso _ DerivCtx.hyp3.shift.shift
              (DerivCtx.eqTrans (DerivCtx.congApp ckStepComb
                (DerivCtx.eqTrans hStEq.shift.shift.shift.shift
                  (DerivCtx.congSucc (DerivCtx.congPair hCtrlV.shift .hyp0))))
                (.ofDeriv (dCKStepValNil cargs)))
          · let kb := Term.app pred2Comb (.pair .zero k)
            let fr := Term.app .left kb
            let kRest := Term.app .right kb
            let Γk : List Formula := .eq k (.succ kb) :: Γv
            have hKEq : DerivCtx Γk (.eq k (consTerm fr kRest)) :=
              DerivCtx.eqTrans .hyp0
                (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight kb))))
            have hStep0 : DerivCtx Γk (.eq (.app ckStepComb st)
                (.app ckValStepComb (.pair cargs (.pair fr kRest)))) :=
              DerivCtx.eqTrans (DerivCtx.congApp ckStepComb
                (DerivCtx.eqTrans hStEq.shift.shift.shift.shift
                  (DerivCtx.congSucc (DerivCtx.congPair hCtrlV.shift hKEq))))
                (.ofDeriv (dCKStepValCons cargs fr kRest))
            have hStep0Ne : DerivCtx Γk
                (.neg (.eq (.app ckValStepComb (.pair cargs (.pair fr kRest))) .zero)) :=
              DerivCtx.negIntro (DerivCtx.eqTrans hStep0.shift .hyp0)
                DerivCtx.hyp3.shift.shift.shift
            have hFrK : DerivCtx Γk (.eq (.app ckFrameComb (.pair st kCtx))
                (.succ (.pair (ckValTerm cargs)
                  (consTerm fr (.app appendComb (.pair kRest kCtx)))))) :=
              DerivCtx.eqTrans hFrameSt.shift.shift.shift.shift
                (DerivCtx.congSucc (DerivCtx.congPair hCtrlV.shift
                  (DerivCtx.eqTrans
                    (DerivCtx.congApp appendComb (DerivCtx.congPair hKEq (.eqRefl kCtx)))
                    (.ofDeriv (dAppendCons fr kRest kCtx)))))
            exact DerivCtx.eqTrans4 (DerivCtx.congApp ckStepComb hFrK)
              (.ofDeriv (dCKStepValCons cargs fr (.app appendComb (.pair kRest kCtx))))
              (.mp (.ofDeriv (dCKValStepFrame cargs fr kRest kCtx)) hStep0Ne)
              (DerivCtx.congApp ckFrameComb
                (DerivCtx.congPair (DerivCtx.eqSymm hStep0) (.eqRefl kCtx)))
        · let Γo : List Formula := .neg (.eq ctag (numeral 1)) :: .neg (.eq ctag .zero) :: Γc
          have hUnf : DerivCtx Γo (.eq (.app ckStepComb st) .zero) := by
            have h := dAbstract ckStepBody rfl (.succ (.pair (.succ (.pair ctag cargs)) k))
            change Deriv (.eq (.app ckStepComb (.succ (.pair (.succ (.pair ctag cargs)) k))) _) at h
            simp only [ckStepBody, Term.subst_zero, Term.subst_var, Term.subst_pair, Term.subst_app,
              ↓reduceIte, eval_numeral_subst] at h
            have hB := dPredSucc (.pair (.succ (.pair ctag cargs)) k)
            have hCtrl : Deriv (.eq (.app .left (.app predComb
                (.succ (.pair (.succ (.pair ctag cargs)) k)))) (.succ (.pair ctag cargs))) :=
              dEqTrans (dCongApp .left hB) (.axLeftPair _ _)
            have hCb : Deriv (.eq (.app predComb (.app .left (.app predComb
                (.succ (.pair (.succ (.pair ctag cargs)) k))))) (.pair ctag cargs)) :=
              dEqTrans (dCongApp predComb hCtrl) (dPredSucc (.pair ctag cargs))
            have hTag : Deriv (.eq (.app .left (.app predComb (.app .left (.app predComb
                (.succ (.pair (.succ (.pair ctag cargs)) k)))))) ctag) :=
              dEqTrans (dCongApp .left hCb) (.axLeftPair ctag cargs)
            have hNe1 : DerivCtx Γo (.neg (.eq (.app eq0Comb (.pair ctag (numeral 1))) .zero)) :=
              DerivCtx.negIntro (.mp (.ofDeriv (dEq0False ctag (numeral 1))) .hyp0) .hyp1
            exact DerivCtx.eqTrans4
              (DerivCtx.congApp ckStepComb (DerivCtx.eqTrans hStEq.shift.shift.shift
                (DerivCtx.congSucc (DerivCtx.congPair hCtrlEq.shift.shift (.eqRefl k)))))
              (DerivCtx.eqTrans (.ofDeriv h) (.ofDeriv (dIfZeroSucc _ _ _)))
              (DerivCtx.eqTrans3 (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _)
                (.ofDeriv hCtrl))) (.ofDeriv (dIfZeroSucc _ _ _))
                (DerivCtx.eqTrans (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _)
                  (.ofDeriv hTag))) (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp1)))
              (DerivCtx.eqTrans
                (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _)
                  (DerivCtx.congApp eq0Comb (DerivCtx.congPair (.ofDeriv hTag)
                    (.eqRefl (numeral 1))))))
                (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) hNe1))
          exact DerivCtx.exFalso _ DerivCtx.hyp3.shift hUnf

/-- Multi-step strict continuation-stack framing for `ckStepComb` via `dStrictFrame`. -/
public def dCKRunFrame (st kCtx t : Term) :
    Deriv (.imp (.neg (.eq (.app (iterComb ckStepComb) (.pair st t)) .zero))
      (.eq (.app (iterComb ckStepComb) (.pair (.app ckFrameComb (.pair st kCtx)) t))
        (.app ckFrameComb (.pair (.app (iterComb ckStepComb) (.pair st t)) kCtx)))) :=
  dStrictFrame ckStepComb ckFrameComb dCKStepErr dCKStepFrame st kCtx t

/-! ### Section 3: Concrete CK Step Rules & Gandy–Howard Majorant `\fuelG` -/

private def dCKEvalTagRule (tag : Nat) (args v k : Term) :
    Deriv (.eq (.app ckEvalStepComb (.pair (tagTerm tag args) (.pair v k)))
      (let a := Term.app .left v
       let n := Term.app .right v
       let m := Term.app predComb n
       if tag = 0 then .succ (.pair (ckValTerm .zero) k)
       else if tag = 1 then .succ (.pair (ckValTerm (.succ v)) k)
       else if tag = 2 then .succ (.pair (ckValTerm (.app .left v)) k)
       else if tag = 3 then .succ (.pair (ckValTerm (.app .right v)) k)
       else if tag = 4 then
         .succ (.pair (ckEvalTerm (.app .left args) v)
           (consTerm (ckKPair1Term (.app .right args) v) k))
       else if tag = 5 then
         .succ (.pair (ckEvalTerm (.app .right args) v)
           (consTerm (ckKCompTerm (.app .left args)) k))
       else if tag = 6 then
         .app ifZeroComb (.pair (.pair
           (.succ (.pair (ckEvalTerm (.app .left args) a) k))
           (.succ (.pair (ckEvalTerm (tagTerm 6 args) (.pair a m))
             (consTerm (ckKPrecTerm (.app .right args) a m) k)))) n)
       else .zero)) := by
  have hP := dPredSucc (.pair (numeral tag) args)
  have hTag : Deriv (.eq (.app .left (.app predComb (tagTerm tag args))) (numeral tag)) :=
    dEqTrans (dCongApp .left hP) (.axLeftPair _ _)
  have hArgs : Deriv (.eq (.app .right (.app predComb (tagTerm tag args))) args) :=
    dEqTrans (dCongApp .right hP) (.axRightPair _ _)
  have h0 := dEqTrans (dCKEvalUnfold (tagTerm tag args) v k) (dIfZeroSucc _ _ _)
  match tag with
  | 0 =>
    exact dEqTrans3 h0 (dCongApp ifZeroComb (dCongPair (.axRefl _) hTag)) (dIfZeroZero _ _)
  | 1 =>
    exact dEqTrans4 h0 (dCongApp ifZeroComb (dCongPair (.axRefl _) hTag))
      (dIfZeroSucc _ _ .zero)
      (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _)
        (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 1))))))
        (dIfEqTrue (.axRefl (numeral 1)) _ _))
  | 2 =>
    exact dEqTrans4 h0 (dCongApp ifZeroComb (dCongPair (.axRefl _) hTag))
      (dEqTrans (dIfZeroSucc _ _ (numeral 1))
        (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _)
          (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 1))))))
          (dIfEqFalse (dNumeralNe (by decide)) _ _)))
      (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _)
        (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 2))))))
        (dIfEqTrue (.axRefl (numeral 2)) _ _))
  | 3 =>
    exact dEqTrans4 h0 (dCongApp ifZeroComb (dCongPair (.axRefl _) hTag))
      (dEqTrans3 (dIfZeroSucc _ _ (numeral 2))
        (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _)
          (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 1))))))
          (dIfEqFalse (dNumeralNe (by decide)) _ _))
        (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _)
          (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 2))))))
          (dIfEqFalse (dNumeralNe (by decide)) _ _)))
      (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _)
        (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 3))))))
        (dIfEqTrue (.axRefl (numeral 3)) _ _))
  | 4 =>
    exact dEqTrans4 h0 (dCongApp ifZeroComb (dCongPair (.axRefl _) hTag))
      (dEqTrans4 (dIfZeroSucc _ _ (numeral 3))
        (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _)
          (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 1))))))
          (dIfEqFalse (dNumeralNe (by decide)) _ _))
        (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _)
          (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 2))))))
          (dIfEqFalse (dNumeralNe (by decide)) _ _))
        (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _)
          (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 3))))))
          (dIfEqFalse (dNumeralNe (by decide)) _ _)))
      (dEqTrans3 (dCongApp ifZeroComb (dCongPair (.axRefl _)
        (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 4))))))
        (dIfEqTrue (.axRefl (numeral 4)) _ _)
        (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _)
          (dCongPair (dCongApp .left hArgs) (.axRefl v))))
          (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _)
            (dCongPair (dCongApp .right hArgs) (.axRefl v)))) (.axRefl k))))))
  | 5 =>
    exact dEqTrans4 h0 (dCongApp ifZeroComb (dCongPair (.axRefl _) hTag))
      (dEqTrans4 (dIfZeroSucc _ _ (numeral 4))
        (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _)
          (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 1))))))
          (dIfEqFalse (dNumeralNe (by decide)) _ _))
        (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _)
          (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 2))))))
          (dIfEqFalse (dNumeralNe (by decide)) _ _))
        (dEqTrans3 (dCongApp ifZeroComb (dCongPair (.axRefl _)
          (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 3))))))
          (dIfEqFalse (dNumeralNe (by decide)) _ _)
          (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _)
            (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 4))))))
            (dIfEqFalse (dNumeralNe (by decide)) _ _))))
      (dEqTrans3 (dCongApp ifZeroComb (dCongPair (.axRefl _)
        (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 5))))))
        (dIfEqTrue (.axRefl (numeral 5)) _ _)
        (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _)
          (dCongPair (dCongApp .right hArgs) (.axRefl v))))
          (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _) (dCongApp .left hArgs)))
            (.axRefl k))))))
  | 6 =>
    exact dEqTrans4 h0 (dCongApp ifZeroComb (dCongPair (.axRefl _) hTag))
      (dEqTrans4 (dIfZeroSucc _ _ (numeral 5))
        (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _)
          (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 1))))))
          (dIfEqFalse (dNumeralNe (by decide)) _ _))
        (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _)
          (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 2))))))
          (dIfEqFalse (dNumeralNe (by decide)) _ _))
        (dEqTrans4 (dCongApp ifZeroComb (dCongPair (.axRefl _)
          (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 3))))))
          (dIfEqFalse (dNumeralNe (by decide)) _ _)
          (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _)
            (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 4))))))
            (dIfEqFalse (dNumeralNe (by decide)) _ _))
          (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _)
            (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 5))))))
            (dIfEqFalse (dNumeralNe (by decide)) _ _))))
      (dEqTrans3 (dCongApp ifZeroComb (dCongPair (.axRefl _)
        (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 6))))))
        (dIfEqTrue (.axRefl (numeral 6)) _ _)
        (dCongApp ifZeroComb (dCongPair (dCongPair
          (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _)
            (dCongPair (dCongApp .left hArgs) (.axRefl _)))) (.axRefl k)))
          (dCongSucc (dCongPair (.axRefl _) (dCongSucc (dCongPair
            (dCongSucc (dCongPair (.axRefl _)
              (dCongPair (dCongApp .right hArgs) (.axRefl _)))) (.axRefl k))))))
          (.axRefl _))))
  | k + 7 =>
    have h1 : k + 7 ≠ 1 := by omega
    have h2 : k + 7 ≠ 2 := by omega
    have h3 : k + 7 ≠ 3 := by omega
    have h4 : k + 7 ≠ 4 := by omega
    have h5 : k + 7 ≠ 5 := by omega
    have h6 : k + 7 ≠ 6 := by omega
    exact dEqTrans4 h0 (dCongApp ifZeroComb (dCongPair (.axRefl _) hTag))
      (dEqTrans4 (dIfZeroSucc _ _ (numeral (k + 6)))
        (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _)
          (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 1))))))
          (dIfEqFalse (dNumeralNe h1) _ _))
        (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _)
          (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 2))))))
          (dIfEqFalse (dNumeralNe h2) _ _))
        (dEqTrans4 (dCongApp ifZeroComb (dCongPair (.axRefl _)
          (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 3))))))
          (dIfEqFalse (dNumeralNe h3) _ _)
          (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _)
            (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 4))))))
            (dIfEqFalse (dNumeralNe h4) _ _))
          (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _)
            (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 5))))))
            (dIfEqFalse (dNumeralNe h5) _ _))))
      (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _)
        (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 6))))))
        (dIfEqFalse (dNumeralNe h6) _ _))

private def dCKValKComp (v cf kRest : Term) :
    Deriv (.eq (.app ckValStepComb (.pair v (.pair (ckKCompTerm cf) kRest)))
      (.succ (.pair (ckEvalTerm cf v) kRest))) := by
  have hP := dPredSucc (.pair .zero cf)
  have hTag := dEqTrans (dCongApp .left hP) (.axLeftPair .zero cf)
  have hArgs := dEqTrans (dCongApp .right hP) (.axRightPair .zero cf)
  exact dEqTrans4 (dCKValUnfold v (ckKCompTerm cf) kRest) (dIfZeroSucc _ _ _)
    (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _) hTag)) (dIfZeroZero _ _))
    (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _) (dCongPair hArgs (.axRefl v))))
      (.axRefl kRest)))

private def dCKValKPair1 (v cg x kRest : Term) :
    Deriv (.eq (.app ckValStepComb (.pair v (.pair (ckKPair1Term cg x) kRest)))
      (.succ (.pair (ckEvalTerm cg x) (consTerm (ckKPair2Term v) kRest)))) := by
  have hP := dPredSucc (.pair (numeral 1) (.pair cg x))
  have hTag := dEqTrans (dCongApp .left hP) (.axLeftPair (numeral 1) (.pair cg x))
  have hArgs := dEqTrans (dCongApp .right hP) (.axRightPair (numeral 1) (.pair cg x))
  exact dEqTrans4 (dCKValUnfold v (ckKPair1Term cg x) kRest) (dIfZeroSucc _ _ _)
    (dEqTrans3 (dCongApp ifZeroComb (dCongPair (.axRefl _) hTag)) (dIfZeroSucc _ _ .zero)
      (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _)
        (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 1))))))
        (dIfEqTrue (.axRefl (numeral 1)) _ _)))
    (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _)
      (dCongPair (dEqTrans (dCongApp .left hArgs) (.axLeftPair cg x))
        (dEqTrans (dCongApp .right hArgs) (.axRightPair cg x)))))
      (.axRefl _)))

private def dCKValKPair2 (v₂ v₁ kRest : Term) :
    Deriv (.eq (.app ckValStepComb (.pair v₂ (.pair (ckKPair2Term v₁) kRest)))
      (.succ (.pair (ckValTerm (.pair v₁ v₂)) kRest))) := by
  have hP := dPredSucc (.pair (numeral 2) v₁)
  have hTag := dEqTrans (dCongApp .left hP) (.axLeftPair (numeral 2) v₁)
  have hArgs := dEqTrans (dCongApp .right hP) (.axRightPair (numeral 2) v₁)
  exact dEqTrans4 (dCKValUnfold v₂ (ckKPair2Term v₁) kRest) (dIfZeroSucc _ _ _)
    (dEqTrans4 (dCongApp ifZeroComb (dCongPair (.axRefl _) hTag)) (dIfZeroSucc _ _ (numeral 1))
      (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _)
        (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 1))))))
        (dIfEqFalse (dNumeralNe (by decide)) _ _))
      (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _)
        (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 2))))))
        (dIfEqTrue (.axRefl (numeral 2)) _ _)))
    (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _) (dCongPair hArgs (.axRefl v₂))))
      (.axRefl kRest)))

private def dCKValKPrec (r cg a m kRest : Term) :
    Deriv (.eq (.app ckValStepComb (.pair r (.pair (ckKPrecTerm cg a m) kRest)))
      (.succ (.pair (ckEvalTerm cg (.pair a (.pair m r))) kRest))) := by
  have hP := dPredSucc (.pair (numeral 3) (.pair cg (.pair a m)))
  have hTag := dEqTrans (dCongApp .left hP) (.axLeftPair (numeral 3) (.pair cg (.pair a m)))
  have hArgs := dEqTrans (dCongApp .right hP) (.axRightPair (numeral 3) (.pair cg (.pair a m)))
  have hCG := dEqTrans (dCongApp .left hArgs) (.axLeftPair cg (.pair a m))
  have hAM := dEqTrans (dCongApp .right hArgs) (.axRightPair cg (.pair a m))
  exact dEqTrans4 (dCKValUnfold r (ckKPrecTerm cg a m) kRest) (dIfZeroSucc _ _ _)
    (dEqTrans4 (dCongApp ifZeroComb (dCongPair (.axRefl _) hTag)) (dIfZeroSucc _ _ (numeral 2))
      (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _)
        (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 1))))))
        (dIfEqFalse (dNumeralNe (by decide)) _ _))
      (dEqTrans3 (dCongApp ifZeroComb (dCongPair (.axRefl _)
        (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 2))))))
        (dIfEqFalse (dNumeralNe (by decide)) _ _)
        (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _)
          (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 3))))))
          (dIfEqTrue (.axRefl (numeral 3)) _ _))))
    (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _) (dCongPair hCG
      (dCongPair (dEqTrans (dCongApp .left hAM) (.axLeftPair a m))
        (dCongPair (dEqTrans (dCongApp .right hAM) (.axRightPair a m)) (.axRefl r))))))
      (.axRefl kRest)))

/-- Gandy–Howard exact term-valued step counter `\fuelG : Fun → Fun` (`arXiv:2606.12462`, §7.3):
computes the exact number of `ckStepComb` steps taken by `f` on input `x`. -/
public def fuelComb : Fun → Fun
  | .zero => abstract (numeral 1)
  | .succ => abstract (numeral 1)
  | .left => abstract (numeral 1)
  | .right => abstract (numeral 1)
  | .comp f g =>
      abstract (.app addComb (.pair (.succ (.app (fuelComb g) (.var 0)))
        (.succ (.app (fuelComb f) (.app g (.var 0))))))
  | .pair f g =>
      abstract (.succ (.app addComb (.pair (.succ (.app (fuelComb f) (.var 0)))
        (.succ (.app (fuelComb g) (.var 0))))))
  | .prec f g =>
      .prec
        (abstract (.succ (.app (fuelComb f) (.var 0))))
        (abstract3 (.app addComb (.pair (.succ (.var 2))
          (.succ (.app (fuelComb g)
            (.pair (.var 0) (.pair (.var 1) (.app (.prec f g) (.pair (.var 0) (.var 1))))))))))

private def dCodeFunZeroCK : Deriv (.eq (numeral (codeFun .zero)) codeFunZeroTerm) := by
  rw [codeFun_zero]; exact dEqSymm (dTagTermNumeral 0 0)
private def dCodeFunSuccCK : Deriv (.eq (numeral (codeFun .succ)) codeFunSuccTerm) := by
  rw [codeFun_succ]; exact dEqSymm (dTagTermNumeral 1 0)
private def dCodeFunLeftCK : Deriv (.eq (numeral (codeFun .left)) codeFunLeftTerm) := by
  rw [codeFun_left]; exact dEqSymm (dTagTermNumeral 2 0)
private def dCodeFunRightCK : Deriv (.eq (numeral (codeFun .right)) codeFunRightTerm) := by
  rw [codeFun_right]; exact dEqSymm (dTagTermNumeral 3 0)
private def dCodeFunPairCK (f g : Fun) :
    Deriv (.eq (numeral (codeFun (.pair f g)))
      (codeFunPairTerm (numeral (codeFun f)) (numeral (codeFun g)))) := by
  rw [codeFun_pair]
  exact dEqTrans (dEqSymm (dTagTermNumeral 4 (cantorPair (codeFun f) (codeFun g))))
    (dCongSucc (dCongPair (.axRefl _) (dEqSymm (dPairNumeral (codeFun f) (codeFun g)))))
private def dCodeFunCompCK (f g : Fun) :
    Deriv (.eq (numeral (codeFun (.comp f g)))
      (codeFunCompTerm (numeral (codeFun f)) (numeral (codeFun g)))) := by
  rw [codeFun_comp]
  exact dEqTrans (dEqSymm (dTagTermNumeral 5 (cantorPair (codeFun f) (codeFun g))))
    (dCongSucc (dCongPair (.axRefl _) (dEqSymm (dPairNumeral (codeFun f) (codeFun g)))))
private def dCodeFunPrecCK (f g : Fun) :
    Deriv (.eq (numeral (codeFun (.prec f g)))
      (codeFunPrecTerm (numeral (codeFun f)) (numeral (codeFun g)))) := by
  rw [codeFun_prec]
  exact dEqTrans (dEqSymm (dTagTermNumeral 6 (cantorPair (codeFun f) (codeFun g))))
    (dCongSucc (dCongPair (.axRefl _) (dEqSymm (dPairNumeral (codeFun f) (codeFun g)))))

private def dCKStepOne (cf x res : Term)
    (hStep : Deriv (.eq (.app ckStepComb (ckInitTerm cf x)) (ckHaltTerm res))) :
    Deriv (.eq (.app (iterComb ckStepComb) (.pair (ckInitTerm cf x) (numeral 1)))
      (ckHaltTerm res)) :=
  dEqTrans3 (dIterSucc ckStepComb _ .zero)
    (dCongApp ckStepComb (dIterZero ckStepComb _)) hStep

/-- Internal completeness of the Landin CK machine with Gandy–Howard term-valued fuel
(`arXiv:2606.12462`, Section 7.3):
for every combinator `f : Fun` and term `x`,
`T ⊢ iter ckStepComb ⟨init (codeFun f) x, fuelComb f · x⟩ = halt (f · x)`. -/
public def dCKComplete : (f : Fun) → (x : Term) →
    Deriv (.eq (.app (iterComb ckStepComb)
      (.pair (ckInitTerm (numeral (codeFun f)) x) (.app (fuelComb f) x)))
      (ckHaltTerm (.app f x)))
  | .zero, x => by
    have hF : Deriv (.eq (.app (fuelComb .zero) x) (numeral 1)) := by
      have h := dAbstract (numeral 1) rfl x
      simpa only [fuelComb, eval_numeral_subst] using h
    have hStep : Deriv (.eq (.app ckStepComb (ckInitTerm (numeral (codeFun .zero)) x))
        (ckHaltTerm (.app .zero x))) :=
      dEqTrans4 (dCKStepEval _ x .zero)
        (dCongApp ckEvalStepComb (dCongPair dCodeFunZeroCK (.axRefl _)))
        (dCKEvalTagRule 0 .zero x .zero)
        (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _) (dEqSymm (.axZero x))))
          (.axRefl _)))
    exact dEqTrans (dCongApp (iterComb ckStepComb) (dCongPair (.axRefl _) hF))
      (dCKStepOne _ x _ hStep)
  | .succ, x => by
    have hF : Deriv (.eq (.app (fuelComb .succ) x) (numeral 1)) := by
      have h := dAbstract (numeral 1) rfl x
      simpa only [fuelComb, eval_numeral_subst] using h
    have hStep : Deriv (.eq (.app ckStepComb (ckInitTerm (numeral (codeFun .succ)) x))
        (ckHaltTerm (.app .succ x))) :=
      dEqTrans4 (dCKStepEval _ x .zero)
        (dCongApp ckEvalStepComb (dCongPair dCodeFunSuccCK (.axRefl _)))
        (dCKEvalTagRule 1 .zero x .zero)
        (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _) (dEqSymm (.axSucc x))))
          (.axRefl _)))
    exact dEqTrans (dCongApp (iterComb ckStepComb) (dCongPair (.axRefl _) hF))
      (dCKStepOne _ x _ hStep)
  | .left, x => by
    have hF : Deriv (.eq (.app (fuelComb .left) x) (numeral 1)) := by
      have h := dAbstract (numeral 1) rfl x
      simpa only [fuelComb, eval_numeral_subst] using h
    have hStep : Deriv (.eq (.app ckStepComb (ckInitTerm (numeral (codeFun .left)) x))
        (ckHaltTerm (.app .left x))) :=
      dEqTrans3 (dCKStepEval _ x .zero)
        (dCongApp ckEvalStepComb (dCongPair dCodeFunLeftCK (.axRefl _)))
        (dCKEvalTagRule 2 .zero x .zero)
    exact dEqTrans (dCongApp (iterComb ckStepComb) (dCongPair (.axRefl _) hF))
      (dCKStepOne _ x _ hStep)
  | .right, x => by
    have hF : Deriv (.eq (.app (fuelComb .right) x) (numeral 1)) := by
      have h := dAbstract (numeral 1) rfl x
      simpa only [fuelComb, eval_numeral_subst] using h
    have hStep : Deriv (.eq (.app ckStepComb (ckInitTerm (numeral (codeFun .right)) x))
        (ckHaltTerm (.app .right x))) :=
      dEqTrans3 (dCKStepEval _ x .zero)
        (dCongApp ckEvalStepComb (dCongPair dCodeFunRightCK (.axRefl _)))
        (dCKEvalTagRule 3 .zero x .zero)
    exact dEqTrans (dCongApp (iterComb ckStepComb) (dCongPair (.axRefl _) hF))
      (dCKStepOne _ x _ hStep)
  | .comp f g, x => by
    have ihf := dCKComplete f
    have ihg := dCKComplete g
    let cf := numeral (codeFun f)
    let cg := numeral (codeFun g)
    let kCtx := consTerm (ckKCompTerm cf) .zero
    have hF : Deriv (.eq (.app (fuelComb (.comp f g)) x)
        (.app addComb (.pair (.succ (.app (fuelComb g) x))
          (.succ (.app (fuelComb f) (.app g x)))))) := by
      have h := dAbstract (.app addComb (.pair (.succ (.app (fuelComb g) (.var 0)))
        (.succ (.app (fuelComb f) (.app g (.var 0)))))) rfl x
      simpa only [fuelComb, Term.subst_zero, Term.subst_var, Term.subst_succ, Term.subst_pair,
        Term.subst_app, ↓reduceIte] using h
    have hStep1 : Deriv (.eq (.app ckStepComb (ckInitTerm (numeral (codeFun (.comp f g))) x))
        (.app ckFrameComb (.pair (ckInitTerm cg x) kCtx))) :=
      dEqTrans4 (dCKStepEval _ x .zero)
        (dCongApp ckEvalStepComb (dCongPair (dCodeFunCompCK f g) (.axRefl _)))
        (dEqTrans (dCKEvalTagRule 5 (.pair cf cg) x .zero)
          (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _)
            (dCongPair (.axRightPair cf cg) (.axRefl x))))
            (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _) (.axLeftPair cf cg)))
              (.axRefl .zero))))))
        (dEqSymm (dEqTrans (dCKFrameSucc (ckEvalTerm cg x) .zero kCtx)
          (dCongSucc (dCongPair (.axRefl _) (dAppendNil kCtx)))))
    have hGNe : Deriv (.neg (.eq (.app (iterComb ckStepComb)
        (.pair (ckInitTerm cg x) (.app (fuelComb g) x))) .zero)) :=
      (DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv (ihg x))) .hyp0)
        (.succNeZero _)).toDeriv
    have hPhase1 : Deriv (.eq (.app (iterComb ckStepComb)
        (.pair (ckInitTerm (numeral (codeFun (.comp f g))) x) (.succ (.app (fuelComb g) x))))
        (.succ (.pair (ckValTerm (.app g x)) kCtx))) :=
      dEqTrans4
        (dIterSuccLeft ckStepComb _ (.app (fuelComb g) x))
        (dCongApp (iterComb ckStepComb) (dCongPair hStep1 (.axRefl _)))
        (.mp (dCKRunFrame (ckInitTerm cg x) kCtx (.app (fuelComb g) x)) hGNe)
        (dEqTrans3 (dCongApp ckFrameComb (dCongPair (ihg x) (.axRefl kCtx)))
          (dCKFrameSucc (ckValTerm (.app g x)) .zero kCtx)
          (dCongSucc (dCongPair (.axRefl _) (dAppendNil kCtx))))
    have hPop : Deriv (.eq (.app ckStepComb (.succ (.pair (ckValTerm (.app g x)) kCtx)))
        (ckInitTerm cf (.app g x))) :=
      dEqTrans (dCKStepValCons (.app g x) (ckKCompTerm cf) .zero)
        (dCKValKComp (.app g x) cf .zero)
    exact dEqTrans4
      (dCongApp (iterComb ckStepComb) (dCongPair (.axRefl _) hF))
      (dIterAdd ckStepComb _ (.succ (.app (fuelComb g) x)) (.succ (.app (fuelComb f) (.app g x))))
      (dEqTrans3
        (dCongApp (iterComb ckStepComb) (dCongPair hPhase1 (.axRefl _)))
        (dIterSuccLeft ckStepComb _ (.app (fuelComb f) (.app g x)))
        (dCongApp (iterComb ckStepComb) (dCongPair hPop (.axRefl _))))
      (dEqTrans (ihf (.app g x))
        (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _) (dEqSymm (.axComp f g x))))
          (.axRefl _))))
  | .pair f g, x => by
    have ihf := dCKComplete f
    have ihg := dCKComplete g
    let cf := numeral (codeFun f)
    let cg := numeral (codeFun g)
    let k1 := consTerm (ckKPair1Term cg x) .zero
    let k2 := consTerm (ckKPair2Term (.app f x)) .zero
    have hF : Deriv (.eq (.app (fuelComb (.pair f g)) x)
        (.succ (.app addComb (.pair (.succ (.app (fuelComb f) x))
          (.succ (.app (fuelComb g) x)))))) := by
      have h := dAbstract (.succ (.app addComb (.pair (.succ (.app (fuelComb f) (.var 0)))
        (.succ (.app (fuelComb g) (.var 0)))))) rfl x
      simpa only [fuelComb, Term.subst_zero, Term.subst_var, Term.subst_succ, Term.subst_pair,
        Term.subst_app, ↓reduceIte] using h
    have hStep1 : Deriv (.eq (.app ckStepComb (ckInitTerm (numeral (codeFun (.pair f g))) x))
        (.app ckFrameComb (.pair (ckInitTerm cf x) k1))) :=
      dEqTrans4 (dCKStepEval _ x .zero)
        (dCongApp ckEvalStepComb (dCongPair (dCodeFunPairCK f g) (.axRefl _)))
        (dEqTrans (dCKEvalTagRule 4 (.pair cf cg) x .zero)
          (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _)
            (dCongPair (.axLeftPair cf cg) (.axRefl x))))
            (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _)
              (dCongPair (.axRightPair cf cg) (.axRefl x)))) (.axRefl .zero))))))
        (dEqSymm (dEqTrans (dCKFrameSucc (ckEvalTerm cf x) .zero k1)
          (dCongSucc (dCongPair (.axRefl _) (dAppendNil k1)))))
    have hFNe : Deriv (.neg (.eq (.app (iterComb ckStepComb)
        (.pair (ckInitTerm cf x) (.app (fuelComb f) x))) .zero)) :=
      (DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv (ihf x))) .hyp0)
        (.succNeZero _)).toDeriv
    have hGNe : Deriv (.neg (.eq (.app (iterComb ckStepComb)
        (.pair (ckInitTerm cg x) (.app (fuelComb g) x))) .zero)) :=
      (DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv (ihg x))) .hyp0)
        (.succNeZero _)).toDeriv
    have hPhase1 : Deriv (.eq (.app (iterComb ckStepComb)
        (.pair (ckInitTerm (numeral (codeFun (.pair f g))) x) (.succ (.app (fuelComb f) x))))
        (.succ (.pair (ckValTerm (.app f x)) k1))) :=
      dEqTrans4 (dIterSuccLeft ckStepComb _ (.app (fuelComb f) x))
        (dCongApp (iterComb ckStepComb) (dCongPair hStep1 (.axRefl _)))
        (.mp (dCKRunFrame (ckInitTerm cf x) k1 (.app (fuelComb f) x)) hFNe)
        (dEqTrans3 (dCongApp ckFrameComb (dCongPair (ihf x) (.axRefl k1)))
          (dCKFrameSucc (ckValTerm (.app f x)) .zero k1)
          (dCongSucc (dCongPair (.axRefl _) (dAppendNil k1))))
    have hPop1 : Deriv (.eq (.app ckStepComb (.succ (.pair (ckValTerm (.app f x)) k1)))
        (.app ckFrameComb (.pair (ckInitTerm cg x) k2))) :=
      dEqTrans3 (dCKStepValCons (.app f x) (ckKPair1Term cg x) .zero)
        (dCKValKPair1 (.app f x) cg x .zero)
        (dEqSymm (dEqTrans (dCKFrameSucc (ckEvalTerm cg x) .zero k2)
          (dCongSucc (dCongPair (.axRefl _) (dAppendNil k2)))))
    have hPhase2 : Deriv (.eq (.app (iterComb ckStepComb)
        (.pair (.succ (.pair (ckValTerm (.app f x)) k1)) (.succ (.app (fuelComb g) x))))
        (.succ (.pair (ckValTerm (.app g x)) k2))) :=
      dEqTrans4 (dIterSuccLeft ckStepComb _ (.app (fuelComb g) x))
        (dCongApp (iterComb ckStepComb) (dCongPair hPop1 (.axRefl _)))
        (.mp (dCKRunFrame (ckInitTerm cg x) k2 (.app (fuelComb g) x)) hGNe)
        (dEqTrans3 (dCongApp ckFrameComb (dCongPair (ihg x) (.axRefl k2)))
          (dCKFrameSucc (ckValTerm (.app g x)) .zero k2)
          (dCongSucc (dCongPair (.axRefl _) (dAppendNil k2))))
    have hPop2 : Deriv (.eq (.app ckStepComb (.succ (.pair (ckValTerm (.app g x)) k2)))
        (ckHaltTerm (.app (.pair f g) x))) :=
      dEqTrans3 (dCKStepValCons (.app g x) (ckKPair2Term (.app f x)) .zero)
        (dCKValKPair2 (.app g x) (.app f x) .zero)
        (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _) (dEqSymm (.axPair f g x))))
          (.axRefl _)))
    exact dEqTrans4
      (dCongApp (iterComb ckStepComb) (dCongPair (.axRefl _) hF))
      (dIterSucc ckStepComb _ _)
      (dCongApp ckStepComb (dEqTrans3
        (dIterAdd ckStepComb _ (.succ (.app (fuelComb f) x)) (.succ (.app (fuelComb g) x)))
        (dCongApp (iterComb ckStepComb) (dCongPair hPhase1 (.axRefl _)))
        hPhase2))
      hPop2
  | .prec f g, x => by
    have ihf := dCKComplete f
    have ihg := dCKComplete g
    let cf := numeral (codeFun f)
    let cg := numeral (codeFun g)
    let cp := numeral (codeFun (.prec f g))
    have hRec : ∀ a n : Term,
        Deriv (.eq (.app (iterComb ckStepComb)
          (.pair (ckInitTerm cp (.pair a n)) (.app (fuelComb (.prec f g)) (.pair a n))))
          (ckHaltTerm (.app (.prec f g) (.pair a n)))) := by
      let nV := Term.var 0
      let aV := Term.var 1
      let Q : Formula :=
        .eq (.app (iterComb ckStepComb)
          (.pair (ckInitTerm cp (.pair aV nV)) (.app (fuelComb (.prec f g)) (.pair aV nV))))
          (ckHaltTerm (.app (.prec f g) (.pair aV nV)))
      have hCpSub : ∀ v u, cp.subst v u = cp := fun v u ↦ eval_numeral_subst _ v u
      have hCpSub2 : ∀ u₀ u₁, cp.subst2 u₀ u₁ = cp := fun u₀ u₁ ↦ eval_numeral_subst2 _ u₀ u₁
      have hInd : Deriv Q := by
        refine dInd 0 ?_ ?_
        · simp only [Q, aV, nV, Formula.subst_eq, ckInitTerm, ckHaltTerm, ckEvalTerm, ckValTerm,
          tagTerm_subst, Term.subst_zero, Term.subst_var, Term.subst_succ, Term.subst_pair,
            Term.subst_app, ↓reduceIte, hCpSub]
          have hF0 : Deriv (.eq (.app (fuelComb (.prec f g)) (.pair aV .zero))
              (.succ (.app (fuelComb f) aV))) := by
            have h : Deriv (.eq (.app (fuelComb (.prec f g)) (.pair aV .zero)) _) :=
              dEqTrans (.axPrecZero _ _ aV)
                (dAbstract (.succ (.app (fuelComb f) (.var 0))) rfl aV)
            simpa only [fuelComb, Term.subst_zero, Term.subst_var, Term.subst_succ, Term.subst_pair,
              Term.subst_app, ↓reduceIte] using h
          have hStep0 : Deriv (.eq (.app ckStepComb (ckInitTerm cp (.pair aV .zero)))
              (ckInitTerm cf aV)) :=
            dEqTrans4 (dCKStepEval cp (.pair aV .zero) .zero)
              (dCongApp ckEvalStepComb (dCongPair (dCodeFunPrecCK f g) (.axRefl _)))
              (dEqTrans3 (dCKEvalTagRule 6 (.pair cf cg) (.pair aV .zero) .zero)
                (dCongApp ifZeroComb (dCongPair (.axRefl _) (.axRightPair aV .zero)))
                (dIfZeroZero _ _))
              (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _)
                (dCongPair (.axLeftPair cf cg) (.axLeftPair aV .zero)))) (.axRefl .zero)))
          exact dEqTrans4
            (dCongApp (iterComb ckStepComb) (dCongPair (.axRefl _) hF0))
            (dIterSuccLeft ckStepComb _ (.app (fuelComb f) aV))
            (dCongApp (iterComb ckStepComb) (dCongPair hStep0 (.axRefl _)))
            (dEqTrans (ihf aV) (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _)
              (dEqSymm (.axPrecZero f g aV)))) (.axRefl .zero))))
        · simp only [Q, aV, nV, Formula.subst_eq, ckInitTerm, ckHaltTerm, ckEvalTerm, ckValTerm,
          tagTerm_subst, Term.subst_zero, Term.subst_var, Term.subst_succ, Term.subst_pair,
            Term.subst_app, ↓reduceIte, hCpSub]
          let r := Term.app (.prec f g) (.pair aV nV)
          let fn := Term.app (fuelComb (.prec f g)) (.pair aV nV)
          let fg := Term.app (fuelComb g) (.pair aV (.pair nV r))
          let kCtx := consTerm (ckKPrecTerm cg aV nV) .zero
          have hFS : Deriv (.eq (.app (fuelComb (.prec f g)) (.pair aV (.succ nV)))
              (.app addComb (.pair (.succ fn) (.succ fg)))) := by
            have h : Deriv (.eq (.app (fuelComb (.prec f g)) (.pair aV (.succ nV))) _) :=
              dEqTrans (.axPrecSucc _ _ aV nV)
                (dAbstract3 (.app addComb (.pair (.succ (.var 2))
                  (.succ (.app (fuelComb g) (.pair (.var 0) (.pair (.var 1)
                    (.app (.prec f g) (.pair (.var 0) (.var 1))))))))) rfl aV nV fn)
            simpa only [fuelComb, fn, fg, r, Term.subst3_zero, Term.subst3_var0, Term.subst3_var1,
              Term.subst3_var2, Term.subst3_var_ge3, Term.subst3_succ, Term.subst3_pair,
                Term.subst3_app, ↓reduceIte] using h
          have hStepS : Deriv (.eq (.app ckStepComb (ckInitTerm cp (.pair aV (.succ nV))))
              (.app ckFrameComb (.pair (ckInitTerm cp (.pair aV nV)) kCtx))) :=
            dEqTrans4 (dCKStepEval cp (.pair aV (.succ nV)) .zero)
              (dCongApp ckEvalStepComb (dCongPair (dCodeFunPrecCK f g) (.axRefl _)))
              (dEqTrans4 (dCKEvalTagRule 6 (.pair cf cg) (.pair aV (.succ nV)) .zero)
                (dCongApp ifZeroComb (dCongPair (.axRefl _) (.axRightPair aV (.succ nV))))
                (dIfZeroSucc _ _ _)
                (dCongSucc (dCongPair
                  (dCongSucc (dCongPair (.axRefl _) (dCongPair (dEqSymm (dCodeFunPrecCK f g))
                    (dCongPair (.axLeftPair aV (.succ nV))
                      (dEqTrans (dCongApp predComb (.axRightPair aV (.succ nV))) (dPredSucc nV))))))
                  (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _) (dCongPair
                    (.axRightPair cf cg) (dCongPair (.axLeftPair aV (.succ nV))
                      (dEqTrans (dCongApp predComb (.axRightPair aV (.succ nV))) (dPredSucc nV))))))
                    (.axRefl .zero))))))
              (dEqSymm (dEqTrans (dCKFrameSucc (ckEvalTerm cp (.pair aV nV)) .zero kCtx)
                (dCongSucc (dCongPair (.axRefl _) (dAppendNil kCtx)))))
          let Γ : List Formula := [Q]
          have hIHNe : DerivCtx Γ (.neg (.eq (.app (iterComb ckStepComb)
              (.pair (ckInitTerm cp (.pair aV nV)) fn)) .zero)) :=
            DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm .hyp1) .hyp0) (.succNeZero _)
          have hPhase1 : DerivCtx Γ (.eq (.app (iterComb ckStepComb)
              (.pair (ckInitTerm cp (.pair aV (.succ nV))) (.succ fn)))
              (.succ (.pair (ckValTerm r) kCtx))) :=
            DerivCtx.eqTrans4
              (.ofDeriv (dIterSuccLeft ckStepComb _ fn))
              (DerivCtx.congApp (iterComb ckStepComb)
                (DerivCtx.congPair (.ofDeriv hStepS) (.eqRefl fn)))
              (.mp (.ofDeriv (dCKRunFrame (ckInitTerm cp (.pair aV nV)) kCtx fn)) hIHNe)
              (DerivCtx.eqTrans3
                (DerivCtx.congApp ckFrameComb (DerivCtx.congPair .hyp0 (.eqRefl kCtx)))
                (.ofDeriv (dCKFrameSucc (ckValTerm r) .zero kCtx))
                (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _) (.ofDeriv (dAppendNil kCtx)))))
          have hPop : Deriv (.eq (.app ckStepComb (.succ (.pair (ckValTerm r) kCtx)))
              (ckInitTerm cg (.pair aV (.pair nV r)))) :=
            dEqTrans (dCKStepValCons r (ckKPrecTerm cg aV nV) .zero)
              (dCKValKPrec r cg aV nV .zero)
          exact DerivCtx.eqTrans4
            (DerivCtx.congApp (iterComb ckStepComb) (DerivCtx.congPair (.eqRefl _) (.ofDeriv hFS)))
            (.ofDeriv (dIterAdd ckStepComb _ (.succ fn) (.succ fg)))
            (DerivCtx.eqTrans3
              (DerivCtx.congApp (iterComb ckStepComb) (DerivCtx.congPair hPhase1 (.eqRefl _)))
              (.ofDeriv (dIterSuccLeft ckStepComb _ fg))
              (DerivCtx.congApp (iterComb ckStepComb)
                (DerivCtx.congPair (.ofDeriv hPop) (.eqRefl _))))
            (DerivCtx.eqTrans (.ofDeriv (ihg (.pair aV (.pair nV r))))
              (DerivCtx.congSucc (DerivCtx.congPair (DerivCtx.congSucc (DerivCtx.congPair
                (.eqRefl _) (DerivCtx.eqSymm (.ofDeriv (.axPrecSucc f g aV nV)))))
                  (.eqRefl .zero))))
      intro a n
      have hInst := hInd.subst2 n a
      simpa only [Q, aV, nV, Formula.subst2_eq, Formula.subst2_neg, Formula.subst2_imp, ckInitTerm,
        ckHaltTerm, ckEvalTerm, ckValTerm, tagTerm_subst2, Term.subst2_zero, Term.subst2_var0,
          Term.subst2_var1, Term.subst2_var_ge2, Term.subst2_succ, Term.subst2_pair,
            Term.subst2_app, ↓reduceIte, eval_numeral_subst2, hCpSub2] using hInst
    have hX := dPairLeftRight x
    exact dEqTrans3
      (dCongApp (iterComb ckStepComb) (dCongPair
        (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axRefl _)
          (dEqSymm hX)))) (.axRefl .zero)))
        (dCongApp (fuelComb (.prec f g)) (dEqSymm hX))))
      (hRec (.app .left x) (.app .right x))
      (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl _)
        (dCongApp (.prec f g) hX))) (.axRefl .zero)))

end

end Papers.arxiv_2606_12462
