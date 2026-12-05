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

public import Papers.arxiv_2606_12462.CKMachine

/-!
# Universal Bounded Interpreter `\evalU`, Outer `\fuelMu`, and Kolmogorov Predicate `\CK`

This module formalizes the outer `μ`-search universal evaluator and bounded Kolmogorov predicate
of `arXiv:2606.12462`, Sections 7.2–7.3:
- `stepUComb` (`\stepU`) and `evalUComb` (`\evalU`) wrapping `ckStepComb` in an absorbing
  bounded `μ`-search loop.
- Run-monotonicity `dEvalUMono` (Step 1 of the sorites descent).
- Outer Gandy–Howard majorant `fuelMuComb` (`\fuelMu`) and first-hit completeness
  `dEvalUFirstHitComplete` using fuel `\fuelMu(f) · w₀ + \fuelG(f) · w₀ + 1`.
- `\defp_p` (`defComb`), bounded disjunction `ckUptoComb`, fixed universal `ckUnivComb`,
  `ckComb` (`\CK`), and `kolmGtFormula` (`K(r) > L`), with both introduction (`dCKUnivIntro`) and
  meta-recursive bounded folding (`foldCKUniv`).
-/

namespace Papers.arxiv_2606_12462

public section

/-! ### Section 1: Outer `μ`-Search Universal Evaluator `\stepU` and `\evalU` -/

/-- Absorbing halted state of the outer universal interpreter (tag 0, output `y = u + 1`). -/
@[expose] public def muHaltTerm (y : Term) : Term := tagTerm 0 y

/-- Running state of the outer universal interpreter (tag 1): combinator code `cf`, search counter
`k`, and inner Landin CK machine configuration `ckSt`. -/
@[expose] public def muRunTerm (cf k ckSt : Term) : Term := tagTerm 1 (cf.pair (k.pair ckSt))

private def ckIsHaltBody : Term :=
  let st := Term.var 0
  let b := Term.app predComb st
  let ctrl := Term.app .left b
  let k := Term.app .right b
  let ctag := Term.app .left (.app predComb ctrl)
  Term.app ifZeroComb (.pair (.pair (.succ .zero)
    (.app ifZeroComb (.pair (.pair (.succ .zero)
      (.app andComb (.pair k (.app eq0Comb (.pair ctag (numeral 1)))))) ctrl))) st)

/-- Recognizer returning `O` iff `ckSt` is a halted CK configuration `s ⟨Val v, O⟩`. -/
public def ckIsHaltComb : Fun := abstract ckIsHaltBody

private def ckReadValTerm (ckSt : Term) : Term :=
  .app .right (.app predComb (.app .left (.app predComb ckSt)))

private def stepUBody : Term :=
  let ust := Term.var 0
  let ub := Term.app predComb ust
  let tag := Term.app .left ub
  let args := Term.app .right ub
  let cf := Term.app .left args
  let k := Term.app .left (.app .right args)
  let ckSt := Term.app .right (.app .right args)
  let v := ckReadValTerm ckSt
  let onHalt := Term.app ifZeroComb (.pair (.pair
    (muRunTerm cf (.succ k) (ckInitTerm cf (.succ k)))
    (muHaltTerm v)) v)
  let onRun := Term.app ifZeroComb (.pair (.pair onHalt
    (muRunTerm cf k (.app ckStepComb ckSt))) (.app ckIsHaltComb ckSt))
  let body := Term.app ifZeroComb (.pair (.pair ust
    (.app ifZeroComb (.pair (.pair onRun .zero) (.app eq0Comb (.pair tag (numeral 1)))))) tag)
  Term.app ifZeroComb (.pair (.pair .zero body) ust)

/-- Single-step transition `\stepU ∈ Fun_1` of the universal interpreter with absorbing halt. -/
public def stepUComb : Fun := abstract stepUBody

private def initUBody : Term :=
  let cf := Term.app parseComb (.var 0)
  Term.app ifZeroComb (.pair (.pair .zero (muRunTerm cf .zero (ckInitTerm cf .zero))) cf)

/-- Initial universal interpreter configuration for program code `p`. -/
public def initUComb : Fun := abstract initUBody

private def readUBody : Term :=
  let ust := Term.var 0
  let ub := Term.app predComb ust
  Term.app ifZeroComb (.pair (.pair .zero
    (.app ifZeroComb (.pair (.pair (.app .right ub) .zero) (.app .left ub)))) ust)

/-- Extract output `y` (`u + 1` on halt, `O` if still running or invalid) from an outer state. -/
public def readUComb : Fun := abstract readUBody

/-- Universal bounded interpreter `\evalU ∈ Fun_2`: runs program `p` for `l` outer steps and
returns `u + 1` if halted with output `u`, or `O` otherwise. -/
public def evalUComb : Fun :=
  abstract2 (.app readUComb (.app (iterComb stepUComb)
    (.pair (.app initUComb (.var 0)) (.var 1))))

/-! ### Section 2: Unfolding Laws and Run-Monotonicity (`dEvalUMono`) -/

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

private theorem numeral_onlyVar0 (n : Nat) : (numeral n).onlyVar0 = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem numeral_varsLt (k n : Nat) : (numeral n).varsLt k = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- `ckIsHaltComb (ckHaltTerm v) = O` in `T`. -/
public def dCKIsHaltVal (v : Term) :
    Deriv (.eq (.app ckIsHaltComb (ckHaltTerm v)) .zero) := by
  have h := dAbstract ckIsHaltBody rfl (ckHaltTerm v)
  change Deriv (.eq (.app ckIsHaltComb (ckHaltTerm v)) _) at h
  simp only [ckIsHaltBody, Term.subst_zero, Term.subst_var, Term.subst_succ, Term.subst_pair,
    Term.subst_app, ↓reduceIte, eval_numeral_subst] at h
  have hB := dPredSucc (.pair (ckValTerm v) .zero)
  have hCtrl : Deriv (.eq (.app .left (.app predComb (ckHaltTerm v))) (ckValTerm v)) :=
    dEqTrans (dCongApp .left hB) (.axLeftPair _ _)
  have hK : Deriv (.eq (.app .right (.app predComb (ckHaltTerm v))) .zero) :=
    dEqTrans (dCongApp .right hB) (.axRightPair _ _)
  have hTag : Deriv (.eq (.app .left (.app predComb (.app .left (.app predComb (ckHaltTerm v)))))
      (numeral 1)) :=
    dEqTrans3 (dCongApp .left (dCongApp predComb hCtrl))
      (dCongApp .left (dPredSucc (.pair (numeral 1) v))) (.axLeftPair (numeral 1) v)
  exact dEqTrans4 h (dIfZeroSucc _ _ _)
    (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _) hCtrl)) (dIfZeroSucc _ _ _))
    (.mp (.mp (dAndIntro _ _) hK)
      (dEqTrans (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 1))))
        (.mp (dEq0True _ _) (.axRefl _))))

/-- Strictness bridge: if `ckStepComb ckSt ≠ O`, then `ckIsHaltComb ckSt ≠ O` in `T`. -/
public def dCKIsHaltOfStepNe (ckSt : Term) :
    Deriv (.imp (.neg (.eq (.app ckStepComb ckSt) .zero))
      (.neg (.eq (.app ckIsHaltComb ckSt) .zero))) := by
  have hUnf := dAbstract ckIsHaltBody rfl ckSt
  change Deriv (.eq (.app ckIsHaltComb ckSt) _) at hUnf
  simp only [ckIsHaltBody, Term.subst_zero, Term.subst_var, Term.subst_succ, Term.subst_pair,
    Term.subst_app, ↓reduceIte, eval_numeral_subst] at hUnf
  let goal : Formula := .neg (.eq (.app ckIsHaltComb ckSt) .zero)
  refine (DerivCtx.casesZeroSucc ckSt (Q := goal) ?_ ?_).deduct.toDeriv
  · exact DerivCtx.exFalso _ .hyp1
      (DerivCtx.eqTrans (DerivCtx.congApp ckStepComb .hyp0) (.ofDeriv dCKStepErr))
  · let b := Term.app pred2Comb (.pair .zero ckSt)
    let ctrl := Term.app .left b
    let k := Term.app .right b
    let Γs : List Formula := [.eq ckSt (.succ b), .neg (.eq (.app ckStepComb ckSt) .zero)]
    have hPred : DerivCtx Γs (.eq (.app predComb ckSt) b) :=
      DerivCtx.eqTrans (DerivCtx.congApp predComb .hyp0) (.ofDeriv (dPredSucc b))
    have hCtrlEq : DerivCtx Γs (.eq (.app .left (.app predComb ckSt)) ctrl) :=
      DerivCtx.congApp .left hPred
    have hKEq : DerivCtx Γs (.eq (.app .right (.app predComb ckSt)) k) :=
      DerivCtx.congApp .right hPred
    have hStPair : DerivCtx Γs (.eq ckSt (.succ (.pair ctrl k))) :=
      DerivCtx.eqTrans .hyp0 (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight b))))
    refine DerivCtx.casesZeroSucc ctrl (Q := goal) ?_ ?_
    · exact DerivCtx.negIntro (DerivCtx.eqTrans4
        (DerivCtx.eqSymm .hyp0) (.ofDeriv hUnf)
        (DerivCtx.eqTrans (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp2))
          (.ofDeriv (dIfZeroSucc _ _ _)))
        (DerivCtx.eqTrans (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _)
          (DerivCtx.eqTrans hCtrlEq.shift.shift .hyp1))) (.ofDeriv (dIfZeroZero _ _))))
        (.zeroNeSucc .zero)
    · let cb := Term.app pred2Comb (.pair .zero ctrl)
      let ctag := Term.app .left cb
      let cargs := Term.app .right cb
      let Γc : List Formula :=
        [.eq ctrl (.succ cb), .eq ckSt (.succ b), .neg (.eq (.app ckStepComb ckSt) .zero)]
      have hCtrlS : DerivCtx Γc (.eq (.app .left (.app predComb ckSt)) (.succ cb)) :=
        DerivCtx.eqTrans hCtrlEq.shift .hyp0
      have hTagEq : DerivCtx Γc (.eq (.app .left (.app predComb (.app .left (.app predComb ckSt))))
          ctag) :=
        DerivCtx.congApp .left (DerivCtx.eqTrans (DerivCtx.congApp predComb hCtrlS)
          (.ofDeriv (dPredSucc cb)))
      have hHaltAnd : DerivCtx Γc (.eq (.app ckIsHaltComb ckSt)
          (.app andComb (.pair k (.app eq0Comb (.pair ctag (numeral 1)))))) :=
        DerivCtx.eqTrans4 (.ofDeriv hUnf)
          (DerivCtx.eqTrans (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp1))
            (.ofDeriv (dIfZeroSucc _ _ _)))
          (DerivCtx.eqTrans (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hCtrlS))
            (.ofDeriv (dIfZeroSucc _ _ _)))
          (DerivCtx.congApp andComb (DerivCtx.congPair hKEq.shift
            (DerivCtx.congApp eq0Comb (DerivCtx.congPair hTagEq (.eqRefl (numeral 1))))))
      -- If `ckIsHaltComb ckSt = O`, then `k = O` and `ctag = 1`, so `ckSt = ckHaltTerm cargs`,
      -- contradicting `ckStepComb ckSt ≠ O`.
      let Γh : List Formula := .eq (.app ckIsHaltComb ckSt) .zero :: Γc
      have hAnd0 : DerivCtx Γh (.eq (.app andComb (.pair k (.app eq0Comb (.pair ctag (numeral 1)))))
          .zero) :=
        DerivCtx.eqTrans (DerivCtx.eqSymm hHaltAnd.shift) .hyp0
      have hK0 : DerivCtx Γh (.eq k .zero) := .mp (.ofDeriv (dAndLeft _ _)) hAnd0
      have hTag1 : DerivCtx Γh (.eq ctag (numeral 1)) :=
        .mp (.ofDeriv (dEq0False ctag (numeral 1))) (.mp (.ofDeriv (dAndRight _ _)) hAnd0)
      have hStHalt : DerivCtx Γh (.eq ckSt (ckHaltTerm cargs)) :=
        DerivCtx.eqTrans hStPair.shift.shift (DerivCtx.congSucc (DerivCtx.congPair
          (DerivCtx.eqTrans3 .hyp1
            (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight cb))))
            (DerivCtx.congSucc (DerivCtx.congPair hTag1 (.eqRefl cargs))))
          hK0))
      exact DerivCtx.negIntro
        (DerivCtx.eqTrans (DerivCtx.congApp ckStepComb hStHalt)
          (.ofDeriv (dCKStepValNil cargs)))
        .hyp3

/-- `stepUComb · O = O` in `T`. -/
public def dStepUZero : Deriv (.eq (.app stepUComb .zero) .zero) := by
  have h := dAbstract stepUBody rfl .zero
  change Deriv (.eq (.app stepUComb .zero) _) at h
  simp only [stepUBody, Term.subst_zero, Term.subst_var, Term.subst_pair, Term.subst_app,
    ↓reduceIte, eval_numeral_subst] at h
  exact dEqTrans h (dIfZeroZero _ _)

/-- Absorbing halt: `stepUComb · (muHaltTerm y) = muHaltTerm y` in `T`. -/
public def dStepUHalt (y : Term) :
    Deriv (.eq (.app stepUComb (muHaltTerm y)) (muHaltTerm y)) := by
  have h := dAbstract stepUBody rfl (muHaltTerm y)
  change Deriv (.eq (.app stepUComb (muHaltTerm y)) _) at h
  simp only [stepUBody, ckReadValTerm, muHaltTerm, muRunTerm, ckInitTerm_subst, tagTerm_subst,
    Term.subst_zero, Term.subst_var, Term.subst_succ, Term.subst_pair, Term.subst_app, ↓reduceIte,
      eval_numeral_subst] at h
  have hTag : Deriv (.eq (.app .left (.app predComb (muHaltTerm y))) .zero) :=
    dEqTrans (dCongApp .left (dPredSucc (.pair .zero y))) (.axLeftPair .zero y)
  exact dEqTrans4 h (dIfZeroSucc _ _ _)
    (dCongApp ifZeroComb (dCongPair (.axRefl _) hTag)) (dIfZeroZero _ _)

private def dStepURunUnfold (cf k ckSt : Term) :
    Deriv (.eq (.app stepUComb (muRunTerm cf k ckSt))
      (.app ifZeroComb (.pair (.pair
        (.app ifZeroComb (.pair (.pair (muRunTerm cf (.succ k) (ckInitTerm cf (.succ k)))
          (muHaltTerm (ckReadValTerm ckSt))) (ckReadValTerm ckSt)))
        (muRunTerm cf k (.app ckStepComb ckSt))) (.app ckIsHaltComb ckSt)))) := by
  have h := dAbstract stepUBody rfl (muRunTerm cf k ckSt)
  change Deriv (.eq (.app stepUComb (muRunTerm cf k ckSt)) _) at h
  simp only [stepUBody, ckReadValTerm, muHaltTerm, muRunTerm, ckInitTerm_subst, tagTerm_subst,
    Term.subst_zero, Term.subst_var, Term.subst_succ, Term.subst_pair, Term.subst_app, ↓reduceIte,
      eval_numeral_subst] at h
  have hUb := dPredSucc (.pair (numeral 1) (.pair cf (.pair k ckSt)))
  have hTag : Deriv (.eq (.app .left (.app predComb (muRunTerm cf k ckSt))) (numeral 1)) :=
    dEqTrans (dCongApp .left hUb) (.axLeftPair _ _)
  have hArgs : Deriv (.eq (.app .right (.app predComb (muRunTerm cf k ckSt)))
      (.pair cf (.pair k ckSt))) :=
    dEqTrans (dCongApp .right hUb) (.axRightPair _ _)
  have hCF : Deriv (.eq (.app .left (.app .right (.app predComb (muRunTerm cf k ckSt)))) cf) :=
    dEqTrans (dCongApp .left hArgs) (.axLeftPair cf (.pair k ckSt))
  have hR : Deriv (.eq (.app .right (.app .right (.app predComb (muRunTerm cf k ckSt))))
      (.pair k ckSt)) :=
    dEqTrans (dCongApp .right hArgs) (.axRightPair cf (.pair k ckSt))
  have hK : Deriv (.eq (.app .left (.app .right (.app .right
      (.app predComb (muRunTerm cf k ckSt)))))
      k) := dEqTrans (dCongApp .left hR) (.axLeftPair k ckSt)
  have hCK : Deriv (.eq (.app .right (.app .right (.app .right
      (.app predComb (muRunTerm cf k ckSt)))))
      ckSt) := dEqTrans (dCongApp .right hR) (.axRightPair k ckSt)
  have hV := dCongApp .right (dCongApp predComb (dCongApp .left (dCongApp predComb hCK)))
  have hRunNext := dCongSucc (dCongPair (.axRefl (numeral 1)) (dCongPair hCF
    (dCongPair (dCongSucc hK) (dCongSucc (dCongPair
      (dCongSucc (dCongPair (.axRefl .zero) (dCongPair hCF (dCongSucc hK)))) (.axRefl .zero))))))
  exact dEqTrans4 h (dIfZeroSucc _ _ _)
    (dEqTrans4 (dCongApp ifZeroComb (dCongPair (.axRefl _) hTag)) (dIfZeroSucc _ _ .zero)
      (dCongApp ifZeroComb (dCongPair (.axRefl _)
        (dCongApp eq0Comb (dCongPair hTag (.axRefl (numeral 1))))))
      (dIfEqTrue (.axRefl (numeral 1)) _ _))
    (dCongApp ifZeroComb (dCongPair (dCongPair
      (dCongApp ifZeroComb (dCongPair (dCongPair hRunNext
        (dCongSucc (dCongPair (.axRefl .zero) hV))) hV))
      (dCongSucc (dCongPair (.axRefl (numeral 1)) (dCongPair hCF
        (dCongPair hK (dCongApp ckStepComb hCK))))))
      (dCongApp ckIsHaltComb hCK)))

/-- Outer step advances the inner CK machine whenever `ckStepComb ckSt ≠ O`. -/
public def dStepURunInner (cf k ckSt : Term) :
    Deriv (.imp (.neg (.eq (.app ckStepComb ckSt) .zero))
      (.eq (.app stepUComb (muRunTerm cf k ckSt)) (muRunTerm cf k (.app ckStepComb ckSt)))) :=
  (DerivCtx.eqTrans (.ofDeriv (dStepURunUnfold cf k ckSt))
    (.mp (.ofDeriv (dIfZeroNeZero _ _ (.app ckIsHaltComb ckSt)))
      (.mp (.ofDeriv (dCKIsHaltOfStepNe ckSt)) .hyp0))).deduct.toDeriv

private def dCKReadValHalt (v : Term) :
    Deriv (.eq (ckReadValTerm (ckHaltTerm v)) v) :=
  dEqTrans3 (dCongApp .right (dCongApp predComb (dEqTrans
    (dCongApp .left (dPredSucc (.pair (ckValTerm v) .zero))) (.axLeftPair _ _))))
    (dCongApp .right (dPredSucc (.pair (numeral 1) v))) (.axRightPair (numeral 1) v)

/-- Outer step advances search index `k ↦ s k` when inner CK halts with value `O`. -/
public def dStepURunHaltZero (cf k : Term) :
    Deriv (.eq (.app stepUComb (muRunTerm cf k (ckHaltTerm .zero)))
      (muRunTerm cf (.succ k) (ckInitTerm cf (.succ k)))) :=
  dEqTrans4 (dStepURunUnfold cf k (ckHaltTerm .zero))
    (dCongApp ifZeroComb (dCongPair (.axRefl _) (dCKIsHaltVal .zero)))
    (dIfZeroZero _ _)
    (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _) (dCKReadValHalt .zero)))
      (dIfZeroZero _ _))

/-- Outer step transitions to `muHaltTerm v` when inner CK halts with `v ≠ O`. -/
public def dStepURunHaltNeZero (cf k v : Term) :
    Deriv (.imp (.neg (.eq v .zero))
      (.eq (.app stepUComb (muRunTerm cf k (ckHaltTerm v))) (muHaltTerm v))) := by
  let Γ : List Formula := [.neg (.eq v .zero)]
  have hVNe : DerivCtx Γ (.neg (.eq (ckReadValTerm (ckHaltTerm v)) .zero)) :=
    DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv (dCKReadValHalt v))) .hyp0) .hyp1
  exact (DerivCtx.eqTrans4 (.ofDeriv (dStepURunUnfold cf k (ckHaltTerm v)))
    (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) (.ofDeriv (dCKIsHaltVal v))))
    (.ofDeriv (dIfZeroZero _ _))
    (DerivCtx.eqTrans (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) hVNe)
      (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl .zero)
        (.ofDeriv (dCKReadValHalt v)))))).deduct.toDeriv

/-- `readUComb (muHaltTerm y) = y` in `T`. -/
public def dReadUHalt (y : Term) :
    Deriv (.eq (.app readUComb (muHaltTerm y)) y) := by
  have h := dAbstract readUBody rfl (muHaltTerm y)
  change Deriv (.eq (.app readUComb (muHaltTerm y)) _) at h
  simp only [readUBody, Term.subst_zero, Term.subst_var, Term.subst_pair, Term.subst_app,
    ↓reduceIte] at h
  have hP := dPredSucc (.pair .zero y)
  exact dEqTrans4 h (dIfZeroSucc _ _ _)
    (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _) (dEqTrans (dCongApp .left hP)
      (.axLeftPair .zero y)))) (dIfZeroZero _ _))
    (dEqTrans (dCongApp .right hP) (.axRightPair .zero y))

/-- Unpacking a nonzero `readUComb`: `readUComb ust ≠ O ⊃ ust = muHaltTerm (readUComb ust)`. -/
public def dHaltOfReadUNeZero (ust : Term) :
    Deriv (.imp (.neg (.eq (.app readUComb ust) .zero))
      (.eq ust (muHaltTerm (.app readUComb ust)))) := by
  have hUnf := dAbstract readUBody rfl ust
  change Deriv (.eq (.app readUComb ust) _) at hUnf
  simp only [readUBody, Term.subst_zero, Term.subst_var, Term.subst_pair, Term.subst_app,
    ↓reduceIte] at hUnf
  let goal : Formula := .eq ust (muHaltTerm (.app readUComb ust))
  refine (DerivCtx.casesZeroSucc ust (Q := goal) ?_ ?_).deduct.toDeriv
  · exact DerivCtx.exFalso _ .hyp1
      (DerivCtx.eqTrans3 (.ofDeriv hUnf)
        (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
        (.ofDeriv (dIfZeroZero _ _)))
  · let ub := Term.app pred2Comb (.pair .zero ust)
    let Γs : List Formula := [.eq ust (.succ ub), .neg (.eq (.app readUComb ust) .zero)]
    have hPred : DerivCtx Γs (.eq (.app predComb ust) ub) :=
      DerivCtx.eqTrans (DerivCtx.congApp predComb .hyp0) (.ofDeriv (dPredSucc ub))
    have hR1 : DerivCtx Γs (.eq (.app readUComb ust)
        (.app ifZeroComb (.pair (.pair (.app .right ub) .zero) (.app .left ub)))) :=
      DerivCtx.eqTrans4 (.ofDeriv hUnf)
        (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
        (.ofDeriv (dIfZeroSucc _ _ _))
        (DerivCtx.congApp ifZeroComb (DerivCtx.congPair
          (DerivCtx.congPair (DerivCtx.congApp .right hPred) (.eqRefl .zero))
          (DerivCtx.congApp .left hPred)))
    have hTag0 : DerivCtx Γs (.eq (.app .left ub) .zero) := by
      refine DerivCtx.byCases (P := .eq (.app .left ub) .zero) .hyp0 ?_
      exact DerivCtx.exFalso _ .hyp2
        (DerivCtx.eqTrans hR1.shift (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp0))
    have hReadEq : DerivCtx Γs (.eq (.app readUComb ust) (.app .right ub)) :=
      DerivCtx.eqTrans3 hR1
        (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hTag0))
        (.ofDeriv (dIfZeroZero _ _))
    exact DerivCtx.eqTrans3 .hyp0
      (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight ub))))
      (DerivCtx.congSucc (DerivCtx.congPair hTag0 (DerivCtx.eqSymm hReadEq)))

/-- Unfolding `evalUComb ⟨p, l⟩` in `T`. -/
public def dEvalUUnfold (p l : Term) :
    Deriv (.eq (.app evalUComb (.pair p l))
      (.app readUComb (.app (iterComb stepUComb) (.pair (.app initUComb p) l)))) :=
  dAbstract2 _ rfl p l

/-- Run-monotonicity of `\evalU` in `T` (Step 1 of the sorites descent, `arXiv:2606.12462`, §8.2):
running longer never unsays a halt. -/
public def dEvalUMono (p l m : Term) :
    Deriv (.imp (.neg (.eq (.app evalUComb (.pair p l)) .zero))
      (.imp (.eq (.app subComb (.pair l m)) .zero)
        (.eq (.app evalUComb (.pair p m)) (.app evalUComb (.pair p l))))) := by
  let st := Term.app (iterComb stepUComb) (.pair (.app initUComb p) l)
  let y := Term.app evalUComb (.pair p l)
  let Γ : List Formula := [.eq (.app subComb (.pair l m)) .zero, .neg (.eq y .zero)]
  have hReadNe : DerivCtx Γ (.neg (.eq (.app readUComb st) .zero)) :=
    DerivCtx.negIntro (DerivCtx.eqTrans (.ofDeriv (dEvalUUnfold p l)) .hyp0) .hyp2
  have hStHalt : DerivCtx Γ (.eq st (muHaltTerm y)) :=
    DerivCtx.eqTrans (.mp (.ofDeriv (dHaltOfReadUNeZero st)) hReadNe)
      (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl .zero)
        (DerivCtx.eqSymm (.ofDeriv (dEvalUUnfold p l)))))
  have hM : DerivCtx Γ (.eq (.app addComb (.pair l (.app subComb (.pair m l)))) m) :=
    .mp (.ofDeriv (dLeAddSub l m)) .hyp0
  have hIterM : DerivCtx Γ (.eq (.app (iterComb stepUComb) (.pair (.app initUComb p) m))
      (muHaltTerm y)) :=
    DerivCtx.eqTrans4
      (DerivCtx.congApp (iterComb stepUComb) (DerivCtx.congPair (.eqRefl _) (DerivCtx.eqSymm hM)))
      (.ofDeriv (dIterAdd stepUComb (.app initUComb p) l (.app subComb (.pair m l))))
      (DerivCtx.congApp (iterComb stepUComb) (DerivCtx.congPair hStHalt (.eqRefl _)))
      (.ofDeriv (.mp (dIterFixed stepUComb (muHaltTerm y) (.app subComb (.pair m l)))
        (dStepUHalt y)))
  exact (DerivCtx.eqTrans3 (.ofDeriv (dEvalUUnfold p m))
    (DerivCtx.congApp readUComb hIterM) (.ofDeriv (dReadUHalt y))).deduct.deduct.toDeriv

/-! ### Section 3: Outer Majorant `\fuelMu` and Completeness of `\evalU` -/

/-- Lifting a non-failing inner CK run of length `t` to `t` outer `stepUComb` steps inside `T`. -/
public def dMuInnerLift (cf k ckSt t : Term) :
    Deriv (.imp (.neg (.eq (.app (iterComb ckStepComb) (.pair ckSt t)) .zero))
      (.eq (.app (iterComb stepUComb) (.pair (muRunTerm cf k ckSt) t))
        (muRunTerm cf k (.app (iterComb ckStepComb) (.pair ckSt t))))) := by
  let tV := Term.var 0
  let cfV := Term.var 1
  let kV := Term.var 2
  let sV := Term.var 3
  let runCK (n : Term) := Term.app (iterComb ckStepComb) (.pair sV n)
  let Q : Formula :=
    .imp (.neg (.eq (runCK tV) .zero))
      (.eq (.app (iterComb stepUComb) (.pair (muRunTerm cfV kV sV) tV))
        (muRunTerm cfV kV (runCK tV)))
  have hInd : Deriv Q := by
    refine dInd 0 ?_ ?_
    · exact (DerivCtx.eqTrans (.ofDeriv (dIterZero stepUComb _))
        (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _) (DerivCtx.congPair (.eqRefl _)
          (DerivCtx.congPair (.eqRefl _)
            (DerivCtx.eqSymm (.ofDeriv (dIterZero ckStepComb sV)))))))).deduct.toDeriv
    · let Γ : List Formula := [.neg (.eq (runCK (.succ tV)) .zero), Q]
      have hStepNe : DerivCtx Γ (.neg (.eq (.app ckStepComb (runCK tV)) .zero)) :=
        DerivCtx.negIntro (DerivCtx.eqTrans (.ofDeriv (dIterSucc ckStepComb sV tV)) .hyp0) .hyp1
      have hPrevNe : DerivCtx Γ (.neg (.eq (runCK tV) .zero)) :=
        DerivCtx.negIntro
          (DerivCtx.eqTrans (DerivCtx.congApp ckStepComb .hyp0) (.ofDeriv dCKStepErr))
          hStepNe.shift
      have hIH := DerivCtx.mp .hyp1 hPrevNe
      exact (DerivCtx.eqTrans4
        (.ofDeriv (dIterSucc stepUComb (muRunTerm cfV kV sV) tV))
        (DerivCtx.congApp stepUComb hIH)
        (.mp (.ofDeriv (dStepURunInner cfV kV (runCK tV))) hStepNe)
        (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _) (DerivCtx.congPair (.eqRefl _)
          (DerivCtx.congPair (.eqRefl _)
            (DerivCtx.eqSymm (.ofDeriv (dIterSucc ckStepComb sV tV)))))))).deduct
  exact hInd.subst4 t cf k ckSt

/-- Outer Gandy–Howard `μ`-search fuel majorant `\fuelMu(f) ∈ Fun_1` (`arXiv:2606.12462`, §7.3):
`fuelMuComb f · k = ∑_{j < k} (fuelComb f · j + 1)`. -/
public def fuelMuComb (f : Fun) : Fun :=
  .comp (.prec .zero (abstract3 (.app addComb
    (.pair (.var 2) (.succ (.app (fuelComb f) (.var 1)))))))
    (.pair .zero idComb)

/-- `fuelMuComb f · O = O` in `T`. -/
public def dFuelMuZero (f : Fun) : Deriv (.eq (.app (fuelMuComb f) .zero) .zero) :=
  dEqTrans4 (.axComp _ _ .zero)
    (dCongApp _ (dEqTrans (.axPair .zero idComb .zero) (dCongPair (.axZero .zero) (dIdComb .zero))))
    (.axPrecZero _ _ .zero) (.axZero .zero)

/-- `fuelMuComb f · (s k) = fuelMuComb f · k + s (fuelComb f · k)` in `T`. -/
public def dFuelMuSucc (f : Fun) (k : Term) :
    Deriv (.eq (.app (fuelMuComb f) (.succ k))
      (.app addComb (.pair (.app (fuelMuComb f) k) (.succ (.app (fuelComb f) k))))) := by
  have hPair : ∀ t : Term, Deriv (.eq (.app (.pair .zero idComb) t) (.pair .zero t)) := fun t ↦
    dEqTrans (.axPair .zero idComb t) (dCongPair (.axZero t) (dIdComb t))
  have hStep := dAbstract3 (.app addComb (.pair (.var 2) (.succ (.app (fuelComb f) (.var 1)))))
    rfl .zero k (.app (fuelMuComb f) k)
  exact dEqTrans4 (.axComp _ _ (.succ k)) (dCongApp _ (hPair (.succ k)))
    (.axPrecSucc _ _ .zero k)
    (dEqTrans (dCongApp _ (dCongPair (.axRefl .zero) (dCongPair (.axRefl k)
      (dEqSymm (dEqTrans (.axComp _ _ k) (dCongApp _ (hPair k))))))) hStep)

/-- Predicate `notComb (f · (right ⟨_, k⟩))` for `firstHitComb`: `O` iff `f · k ≠ O`. -/
public def nonZeroPred (f : Fun) : Fun := .comp notComb (.comp f .right)

/-- Combinator finding the least `k ≤ w` such that `f · k ≠ O` (or `s w` if none). -/
public def firstNonZeroComb (f : Fun) : Fun :=
  abstract (.app (firstHitComb (nonZeroPred f)) (.pair .zero (.succ (.var 0))))

private def dNonZeroPred (f : Fun) (p k : Term) :
    Deriv (.eq (.app (nonZeroPred f) (.pair p k)) (.app notComb (.app f k))) :=
  dEqTrans (.axComp notComb (.comp f .right) (.pair p k))
    (dCongApp notComb (dEqTrans (.axComp f .right (.pair p k))
      (dCongApp f (.axRightPair p k))))

/-- If `f · w ≠ O`, then `f · (firstNonZeroComb f · w) ≠ O` inside `T`. -/
public def dFirstNonZeroHit (f : Fun) (w : Term) :
    Deriv (.imp (.neg (.eq (.app f w) .zero))
      (.neg (.eq (.app f (.app (firstNonZeroComb f) w)) .zero))) := by
  let w0 := Term.app (firstNonZeroComb f) w
  let fh := Term.app (firstHitComb (nonZeroPred f)) (.pair .zero (.succ w))
  have hAbs : Deriv (.eq w0 fh) := dAbstract _ rfl w
  let Γ : List Formula := [.neg (.eq (.app f w) .zero)]
  have hPredW : DerivCtx Γ (.eq (.app (nonZeroPred f) (.pair .zero w)) .zero) :=
    DerivCtx.eqTrans (.ofDeriv (dNonZeroPred f .zero w))
      (.mp (.ofDeriv (dNotOfNeZero (.app f w))) .hyp0)
  have hFhLeW : DerivCtx Γ (.eq (.app subComb (.pair fh w)) .zero) :=
    .mp (.ofDeriv (dFirstHitComplete (nonZeroPred f) .zero (.succ w) w)) hPredW
  have hSuccSubSelf : Deriv (.eq (.app subComb (.pair (.succ w) w)) (.succ .zero)) := by
    let Q : Formula := .eq (.app subComb (.pair (.succ (.var 0)) (.var 0))) (.succ .zero)
    have hInd : Deriv Q :=
      dInd 0 (dSubZero (.succ .zero))
        (DerivCtx.eqTrans (.ofDeriv (dSuccSubSucc (.succ (.var 0)) (.var 0))) .hyp0)
    exact hInd.subst 0 w
  have hFhNeSucc : DerivCtx Γ (.neg (.eq fh (.succ w))) :=
    DerivCtx.negIntro
      (DerivCtx.eqTrans (DerivCtx.eqSymm (DerivCtx.congApp subComb
        (DerivCtx.congPair .hyp0 (.eqRefl w)))) hFhLeW.shift)
      (DerivCtx.negIntro
        (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv hSuccSubSelf)) .hyp0)
        (.succNeZero .zero))
  have hPredFh : DerivCtx Γ (.eq (.app (nonZeroPred f) (.pair .zero fh)) .zero) :=
    .mp (.ofDeriv (dFirstHitSound (nonZeroPred f) .zero (.succ w))) hFhNeSucc
  have hNotFh : DerivCtx Γ (.eq (.app notComb (.app f w0)) .zero) :=
    DerivCtx.eqTrans3 (DerivCtx.congApp notComb (DerivCtx.congApp f (.ofDeriv hAbs)))
      (DerivCtx.eqSymm (.ofDeriv (dNonZeroPred f .zero fh))) hPredFh
  exact (DerivCtx.mp (.ofDeriv (dNeZeroOfNot (.app f w0))) hNotFh).deduct.toDeriv

/-- Minimality of `firstNonZeroComb f · w`: every `k < firstNonZeroComb f · w` has `f · k = O`. -/
public def dFirstNonZeroMin (f : Fun) (w k : Term) :
    Deriv (.imp (.eq (.app subComb (.pair (.succ k) (.app (firstNonZeroComb f) w))) .zero)
      (.eq (.app f k) .zero)) := by
  let fh := Term.app (firstHitComb (nonZeroPred f)) (.pair .zero (.succ w))
  have hAbs : Deriv (.eq (.app (firstNonZeroComb f) w) fh) := dAbstract _ rfl w
  let Γ : List Formula := [.eq (.app subComb (.pair (.succ k) (.app (firstNonZeroComb f) w))) .zero]
  have hLt : DerivCtx Γ (.eq (.app subComb (.pair (.succ k) fh)) .zero) :=
    DerivCtx.eqTrans (DerivCtx.congApp subComb (DerivCtx.congPair (.eqRefl _)
      (DerivCtx.eqSymm (.ofDeriv hAbs)))) .hyp0
  have hPredNe : DerivCtx Γ (.neg (.eq (.app (nonZeroPred f) (.pair .zero k)) .zero)) :=
    .mp (.ofDeriv (dFirstHitMinimal (nonZeroPred f) .zero (.succ w) k)) hLt
  refine (DerivCtx.byCases (P := .eq (.app f k) .zero) .hyp0 ?_).deduct.toDeriv
  exact DerivCtx.exFalso _ hPredNe.shift
    (DerivCtx.eqTrans (.ofDeriv (dNonZeroPred f .zero k))
      (.mp (.ofDeriv (dNotOfNeZero (.app f k))) .hyp0))

/-- Completeness of `\evalU` on `encodeProg f` with term-valued fuel
`\fuelMu(f) · w₀ + \fuelG(f) · w₀ + 1` (`arXiv:2606.12462`, Section 7.3):
whenever `f · w ≠ O`, running `encodeProg f` for `fuelMuComb f · w₀ + (fuelComb f · w₀ + 1)`
steps halts with output `f · w₀` (where `w₀ = firstNonZeroComb f · w`). -/
public def dEvalUFirstHitComplete (f : Fun) (w : Term) :
    Deriv (.imp (.neg (.eq (.app f w) .zero))
      (.eq (.app evalUComb (.pair (numeral (encodeProg f))
        (.app addComb (.pair (.app (fuelMuComb f) (.app (firstNonZeroComb f) w))
          (.succ (.app (fuelComb f) (.app (firstNonZeroComb f) w)))))))
        (.app f (.app (firstNonZeroComb f) w)))) := by
  let p := numeral (encodeProg f)
  let cf := numeral (codeFun f)
  have hParse : Deriv (.eq (.app parseComb p) cf) := dParseEncodeProg f
  have hCfNe : Deriv (.neg (.eq cf .zero)) := by
    have hne : codeFun f ≠ 0 := by
      cases f <;> simp only [codeFun_zero, codeFun_succ, codeFun_left, codeFun_right, codeFun_pair,
        codeFun_comp, codeFun_prec, tagCode_eq] <;> omega
    exact dNumeralNe hne
  have hInit : Deriv (.eq (.app initUComb p) (muRunTerm cf .zero (ckInitTerm cf .zero))) := by
    have h := dAbstract initUBody rfl p
    change Deriv (.eq (.app initUComb p) _) at h
    simp only [initUBody, muRunTerm, ckInitTerm_subst, tagTerm_subst, Term.subst_zero,
      Term.subst_var, Term.subst_pair, Term.subst_app, ↓reduceIte] at h
    have hPNe : Deriv (.neg (.eq (.app parseComb p) .zero)) :=
      (DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv hParse)) .hyp0)
        (.ofDeriv hCfNe)).toDeriv
    exact dEqTrans3 h (.mp (dIfZeroNeZero _ _ _) hPNe)
      (dCongSucc (dCongPair (.axRefl _) (dCongPair hParse (dCongPair (.axRefl .zero)
        (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRefl .zero)
          (dCongPair hParse (.axRefl .zero)))) (.axRefl .zero)))))))
  -- Induction on `k = x₀` with `w = x₁`:
  -- `k ≤ firstNonZeroComb f · w ⊃ iter stepU ⟨initU p, fuelMu f · k⟩ = muRun cf k (ckInit cf k)`
  have hLoop : ∀ k w' : Term,
      Deriv (.imp (.eq (.app subComb (.pair k (.app (firstNonZeroComb f) w'))) .zero)
        (.eq (.app (iterComb stepUComb) (.pair (.app initUComb p) (.app (fuelMuComb f) k)))
          (muRunTerm cf k (ckInitTerm cf k)))) := by
    let kV := Term.var 0
    let wV := Term.var 1
    let Q : Formula :=
      .imp (.eq (.app subComb (.pair kV (.app (firstNonZeroComb f) wV))) .zero)
        (.eq (.app (iterComb stepUComb) (.pair (.app initUComb p) (.app (fuelMuComb f) kV)))
          (muRunTerm cf kV (ckInitTerm cf kV)))
    have hpSub : ∀ v u, p.subst v u = p := fun v u ↦ eval_numeral_subst _ v u
    have hcfSub : ∀ v u, cf.subst v u = cf := fun v u ↦ eval_numeral_subst _ v u
    have hpSub2 : ∀ u₀ u₁, p.subst2 u₀ u₁ = p := fun u₀ u₁ ↦ eval_numeral_subst2 _ u₀ u₁
    have hcfSub2 : ∀ u₀ u₁, cf.subst2 u₀ u₁ = cf := fun u₀ u₁ ↦ eval_numeral_subst2 _ u₀ u₁
    have hInd : Deriv Q := by
      refine dInd 0 ?_ ?_
      · simp only [Q, kV, wV, Formula.subst_eq, Formula.subst_imp, muRunTerm, ckInitTerm_subst,
        tagTerm_subst, Term.subst_zero, Term.subst_var, Term.subst_pair, Term.subst_app, ↓reduceIte,
          hpSub, hcfSub]
        exact (DerivCtx.eqTrans3
          (DerivCtx.congApp (iterComb stepUComb)
            (DerivCtx.congPair (.eqRefl _) (.ofDeriv (dFuelMuZero f))))
          (.ofDeriv (dIterZero stepUComb _)) (.ofDeriv hInit)).deduct.toDeriv
      · simp only [Q, kV, wV, Formula.subst_eq, Formula.subst_imp, muRunTerm, ckInitTerm_subst,
        tagTerm_subst, Term.subst_zero, Term.subst_var, Term.subst_pair, Term.subst_app, ↓reduceIte,
          hpSub, hcfSub]
        let Γ : List Formula :=
          [.eq (.app subComb (.pair (.succ kV) (.app (firstNonZeroComb f) wV))) .zero, Q]
        have hkLe : DerivCtx Γ (.eq (.app subComb (.pair kV (.app (firstNonZeroComb f) wV))) .zero)
          :=
          .mp (.ofDeriv (dLeOfLt kV (.app (firstNonZeroComb f) wV))) .hyp0
        have hIH : DerivCtx Γ (.eq (.app (iterComb stepUComb)
            (.pair (.app initUComb p) (.app (fuelMuComb f) kV)))
            (muRunTerm cf kV (ckInitTerm cf kV))) := .mp .hyp1 hkLe
        have hfk0 : DerivCtx Γ (.eq (.app f kV) .zero) :=
          .mp (.ofDeriv (dFirstNonZeroMin f wV kV)) .hyp0
        have hCK := dCKComplete f kV
        have hCKNe : Deriv (.neg (.eq (.app (iterComb ckStepComb)
            (.pair (ckInitTerm cf kV) (.app (fuelComb f) kV))) .zero)) :=
          (DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv hCK)) .hyp0)
            (.succNeZero _)).toDeriv
        have hLift := Deriv.mp (dMuInnerLift cf kV (ckInitTerm cf kV) (.app (fuelComb f) kV)) hCKNe
        have hAfterCK : DerivCtx Γ (.eq (.app (iterComb stepUComb)
            (.pair (muRunTerm cf kV (ckInitTerm cf kV)) (.app (fuelComb f) kV)))
            (muRunTerm cf kV (ckHaltTerm .zero))) :=
          DerivCtx.eqTrans (.ofDeriv hLift) (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _)
            (DerivCtx.congPair (.eqRefl _) (DerivCtx.congPair (.eqRefl _)
              (DerivCtx.eqTrans (.ofDeriv hCK) (DerivCtx.congSucc (DerivCtx.congPair
                (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _) hfk0)) (.eqRefl .zero))))))))
        exact (DerivCtx.eqTrans4
          (DerivCtx.congApp (iterComb stepUComb)
            (DerivCtx.congPair (.eqRefl _) (.ofDeriv (dFuelMuSucc f kV))))
          (.ofDeriv (dIterAdd stepUComb (.app initUComb p) (.app (fuelMuComb f) kV)
            (.succ (.app (fuelComb f) kV))))
          (DerivCtx.eqTrans3
            (DerivCtx.congApp (iterComb stepUComb) (DerivCtx.congPair hIH (.eqRefl _)))
            (.ofDeriv (dIterSucc stepUComb _ (.app (fuelComb f) kV)))
            (DerivCtx.congApp stepUComb hAfterCK))
          (.ofDeriv (dStepURunHaltZero cf kV))).deduct
    intro k w'
    have hInst := hInd.subst2 k w'
    simpa only [Q, kV, wV, Formula.subst2_eq, Formula.subst2_neg, Formula.subst2_imp, muRunTerm,
      ckInitTerm_subst2, ckEvalTerm_subst2, tagTerm_subst2, Term.subst2_zero, Term.subst2_var0,
        Term.subst2_var1, Term.subst2_var_ge2, Term.subst2_succ, Term.subst2_pair, Term.subst2_app,
          ↓reduceIte, eval_numeral_subst2, hpSub2, hcfSub2] using hInst
  -- Now instantiate at `k = w₀ = firstNonZeroComb f · w` and run `fuelComb f · w₀ + 1` more steps!
  let w0 := Term.app (firstNonZeroComb f) w
  let Γ : List Formula := [.neg (.eq (.app f w) .zero)]
  have hAtW0 : Deriv (.eq (.app (iterComb stepUComb)
      (.pair (.app initUComb p) (.app (fuelMuComb f) w0)))
      (muRunTerm cf w0 (ckInitTerm cf w0))) :=
    .mp (hLoop w0 w) (dSubSelf w0)
  have hCK := dCKComplete f w0
  have hCKNe : Deriv (.neg (.eq (.app (iterComb ckStepComb)
      (.pair (ckInitTerm cf w0) (.app (fuelComb f) w0))) .zero)) :=
    (DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv hCK)) .hyp0)
      (.succNeZero _)).toDeriv
  have hLift : Deriv (.eq (.app (iterComb stepUComb)
      (.pair (muRunTerm cf w0 (ckInitTerm cf w0)) (.app (fuelComb f) w0)))
      (muRunTerm cf w0 (ckHaltTerm (.app f w0)))) :=
    dEqTrans (.mp (dMuInnerLift cf w0 (ckInitTerm cf w0) (.app (fuelComb f) w0)) hCKNe)
      (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axRefl _) (dCongPair (.axRefl _) hCK))))
  have hFw0Ne : DerivCtx Γ (.neg (.eq (.app f w0) .zero)) :=
    .mp (.ofDeriv (dFirstNonZeroHit f w)) .hyp0
  have hRunTot : DerivCtx Γ (.eq (.app (iterComb stepUComb)
      (.pair (.app initUComb p) (.app addComb (.pair (.app (fuelMuComb f) w0)
        (.succ (.app (fuelComb f) w0))))))
      (muHaltTerm (.app f w0))) :=
    DerivCtx.eqTrans4
      (.ofDeriv (dIterAdd stepUComb (.app initUComb p) (.app (fuelMuComb f) w0)
        (.succ (.app (fuelComb f) w0))))
      (DerivCtx.congApp (iterComb stepUComb) (DerivCtx.congPair (.ofDeriv hAtW0) (.eqRefl _)))
      (DerivCtx.eqTrans (.ofDeriv (dIterSucc stepUComb _ (.app (fuelComb f) w0)))
        (DerivCtx.congApp stepUComb (.ofDeriv hLift)))
      (.mp (.ofDeriv (dStepURunHaltNeZero cf w0 (.app f w0))) hFw0Ne)
  exact (DerivCtx.eqTrans3 (.ofDeriv (dEvalUUnfold p _))
    (DerivCtx.congApp readUComb hRunTot) (.ofDeriv (dReadUHalt (.app f w0)))).deduct.toDeriv

/-! ### Section 4: `\defp_p`, `\CK`, and `kolmGtFormula` -/

/-- Object predicate `\defp_p(l, u) = O ⟺ evalUComb ⟨k_p, l⟩ = s u` (`arXiv:2606.12462`, §7.2). -/
public def defComb (p : Nat) : Fun :=
  abstract2 (.app eq0Comb (.pair (.app evalUComb (.pair (numeral p) (.var 0))) (.succ (.var 1))))

/-- Unfolding `defComb p · ⟨l, u⟩` in `T`. -/
public def dDefUnfold (p : Nat) (l u : Term) :
    Deriv (.eq (.app (defComb p) (.pair l u))
      (.app eq0Comb (.pair (.app evalUComb (.pair (numeral p) l)) (.succ u)))) := by
  have hVars : (Term.app eq0Comb (.pair (.app evalUComb (.pair (numeral p) (.var 0)))
      (.succ (.var 1)))).varsLt 2 = true := by
    simp only [Term.varsLt_var, Term.varsLt_succ, Term.varsLt_pair, Term.varsLt_app,
      numeral_varsLt]; rfl
  have h := dAbstract2 _ hVars l u
  simpa only [defComb, Term.subst2_zero, Term.subst2_var0, Term.subst2_var1, Term.subst2_var_ge2,
    Term.subst2_succ, Term.subst2_pair, Term.subst2_app, ↓reduceIte, eval_numeral_subst2] using h

/-- Bounded disjunction over `{p < n}`: `ckUptoComb ⟨⟨u, x⟩, n⟩ = O` iff some `p < n` run for `x`
steps outputs `u + 1`. -/
public def ckUptoComb : Fun :=
  .prec
    (abstract (.succ .zero))
    (abstract3 (.app orComb (.pair
      (.app eq0Comb (.pair (.app evalUComb (.pair (.var 1) (.app .right (.var 0))))
        (.succ (.app .left (.var 0)))))
      (.var 2))))

/-- `ckUptoComb ⟨⟨u, x⟩, O⟩ = s O` in `T`. -/
public def dCKUptoZero (u x : Term) :
    Deriv (.eq (.app ckUptoComb (.pair (.pair u x) .zero)) (.succ .zero)) :=
  dEqTrans (.axPrecZero _ _ (.pair u x)) (dAbstract (.succ .zero) rfl (.pair u x))

/-- `ckUptoComb ⟨⟨u, x⟩, s p⟩` equals `orComb` of `eq0Comb ⟨evalUComb ⟨p, x⟩, s u⟩` and
`ckUptoComb ⟨⟨u, x⟩, p⟩`. -/
public def dCKUptoSucc (u x p : Term) :
    Deriv (.eq (.app ckUptoComb (.pair (.pair u x) (.succ p)))
      (.app orComb (.pair
        (.app eq0Comb (.pair (.app evalUComb (.pair p x)) (.succ u)))
        (.app ckUptoComb (.pair (.pair u x) p))))) :=
  dEqTrans3 (.axPrecSucc _ _ (.pair u x) p)
    (dAbstract3 _ rfl (.pair u x) p (.app ckUptoComb (.pair (.pair u x) p)))
    (dCongApp orComb (dCongPair (dCongApp eq0Comb (dCongPair
      (dCongApp evalUComb (dCongPair (.axRefl p) (.axRightPair u x)))
      (dCongSucc (.axLeftPair u x)))) (.axRefl _)))

/-- Witness introduction for `ckUptoComb` in `T`:
if `p < n` and `evalUComb ⟨p, x⟩ = s u`, then `ckUptoComb ⟨⟨u, x⟩, n⟩ = O`. -/
public def dCKUptoIntro (p n u x : Term) :
    Deriv (.imp (.eq (.app subComb (.pair (.succ p) n)) .zero)
      (.imp (.eq (.app evalUComb (.pair p x)) (.succ u))
        (.eq (.app ckUptoComb (.pair (.pair u x) n)) .zero))) := by
  let nV := Term.var 0
  let pV := Term.var 1
  let uV := Term.var 2
  let xV := Term.var 3
  let Q : Formula :=
    .imp (.eq (.app subComb (.pair (.succ pV) nV)) .zero)
      (.imp (.eq (.app evalUComb (.pair pV xV)) (.succ uV))
        (.eq (.app ckUptoComb (.pair (.pair uV xV) nV)) .zero))
  have hInd : Deriv Q := by
    refine dInd 0 ?_ ?_
    · exact (DerivCtx.exFalso _ (.succNeZero pV)
        (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv (dSubZero (.succ pV))))
          .hyp1)).deduct.deduct.toDeriv
    · let Γ : List Formula :=
        [.eq (.app evalUComb (.pair pV xV)) (.succ uV),
         .eq (.app subComb (.pair (.succ pV) (.succ nV))) .zero, Q]
      have hpLeN : DerivCtx Γ (.eq (.app subComb (.pair pV nV)) .zero) :=
        DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv (dSuccSubSucc pV nV))) .hyp1
      refine (DerivCtx.byCases (P := .eq pV nV) ?_ ?_).deduct.deduct
      · have hEq : DerivCtx (.eq pV nV :: Γ) (.eq (.app evalUComb (.pair nV xV)) (.succ uV)) :=
          DerivCtx.eqTrans (DerivCtx.congApp evalUComb (DerivCtx.congPair (DerivCtx.eqSymm .hyp0)
            (.eqRefl xV))) .hyp1
        exact DerivCtx.eqTrans (.ofDeriv (dCKUptoSucc uV xV nV))
          (.mp (.ofDeriv (dOrLeft _ _)) (.mp (.ofDeriv (dEq0True _ _)) hEq))
      · let Γ2 : List Formula := .neg (.eq pV nV) :: Γ
        have hpLtN : DerivCtx Γ2 (.eq (.app subComb (.pair (.succ pV) nV)) .zero) := by
          refine DerivCtx.byCases (P := .eq (.app subComb (.pair nV pV)) .zero) ?_ ?_
          · exact DerivCtx.exFalso _ .hyp1
              (.mp (.mp (.ofDeriv (dLeAntisymm pV nV)) hpLeN.shift.shift) .hyp0)
          · exact .mp (.ofDeriv (dGtOfNotLe nV pV)) .hyp0
        exact DerivCtx.eqTrans (.ofDeriv (dCKUptoSucc uV xV nV))
          (.mp (.ofDeriv (dOrRight _ _)) (.mp (.mp .hyp3 hpLtN) .hyp1))
  exact hInd.subst4 n p u x

/-- Single fixed universal Kolmogorov predicate `ckUnivComb ⟨⟨L, u⟩, x⟩`:
equals `ckUptoComb ⟨⟨u, x⟩, 3^(L+1)⟩`, independent of `L` to avoid code blowup in Chaitin's
diagonal program. -/
public def ckUnivComb : Fun :=
  abstract2 (.app ckUptoComb (.pair (.pair (.app .right (.var 0)) (.var 1))
    (.app pow3Comb (.succ (.app .left (.var 0))))))

/-- Parameterized `\CK_L ∈ Fun_2` (`arXiv:2606.12462`, §7.2):
`ckComb L ⟨u, x⟩ = ckUnivComb ⟨⟨L, u⟩, x⟩`. -/
public def ckComb (L : Nat) : Fun :=
  abstract2 (.app ckUnivComb (.pair (.pair (numeral L) (.var 0)) (.var 1)))

/-- Open formula `K(r) > L` with free run-length variable `x₁` (`arXiv:2606.12462`, §7.2 & §8.2):
`¬ (ckUnivComb · ⟨⟨k_L, k_r⟩, x₁⟩ = O)`. -/
@[expose]
public def kolmGtFormula (L r : Nat) : Formula :=
  .neg (.eq (.app ckUnivComb (.pair (.pair (numeral L) (numeral r)) (.var 1))) .zero)

/-- Gödel code of `kolmGtFormula L r`. -/
public theorem codeFormula_kolmGtFormula (L r : Nat) :
    codeFormula (kolmGtFormula L r) =
      tagCode 3 (codeFormula (.eq (.app ckUnivComb
        (.pair (.pair (numeral L) (numeral r)) (.var 1))) .zero)) := by
  rw [kolmGtFormula, codeFormula_neg]

/-- Encoded substitution into `kolmGtFormula L r` at variable `0` leaves the formula inert
(its only free variable is `x₁`). -/
public theorem codeFormWithSubst_kolmGtFormula (L r : Nat) (u : Term) :
    codeFormWithSubst (kolmGtFormula L r) 0 u =
      codeFormNegTerm (codeFormEqTerm
        (codeTermAppTerm (numeral (codeFun ckUnivComb))
          (codeTermPairTerm
            (codeTermPairTerm (codeTermWithSubst (numeral L) 0 u)
              (codeTermWithSubst (numeral r) 0 u))
            (codeTermVarTerm (numeral 1))))
        codeTermZeroTerm) := by
  simp only [kolmGtFormula, codeFormWithSubst_neg, codeFormWithSubst_eq, codeTermWithSubst_app,
    codeTermWithSubst_pair, codeTermWithSubst_var, codeTermWithSubst_zero, Nat.one_ne_zero,
    ↓reduceIte]

/-- Unfolding `ckUnivComb ⟨⟨L, u⟩, x⟩` in `T`. -/
public def dCKUnivUnfold (L u x : Term) :
    Deriv (.eq (.app ckUnivComb (.pair (.pair L u) x))
      (.app ckUptoComb (.pair (.pair u x) (.app pow3Comb (.succ L))))) :=
  dEqTrans (dAbstract2 _ rfl (.pair L u) x)
    (dCongApp ckUptoComb (dCongPair (dCongPair (.axRightPair L u) (.axRefl x))
      (dCongApp pow3Comb (dCongSucc (.axLeftPair L u)))))

/-- Witness introduction for `ckUnivComb` in `T`:
if `p < pow3Comb (s L)` and `evalUComb ⟨p, x⟩ = s u`, then `ckUnivComb ⟨⟨L, u⟩, x⟩ = O`. -/
public def dCKUnivIntro (L p u x : Term) :
    Deriv (.imp (.eq (.app subComb (.pair (.succ p) (.app pow3Comb (.succ L)))) .zero)
      (.imp (.eq (.app evalUComb (.pair p x)) (.succ u))
        (.eq (.app ckUnivComb (.pair (.pair L u) x)) .zero))) :=
  (DerivCtx.eqTrans (.ofDeriv (dCKUnivUnfold L u x))
    (.mp (.mp (.ofDeriv (dCKUptoIntro p (.app pow3Comb (.succ L)) u x)) .hyp1)
      .hyp0)).deduct.deduct.toDeriv

/-- Symbolic base-3 power equation in `T`: `pow3Comb · k_n = k_{3 ^ n}` (never reduces `3 ^ n`!). -/
public def dPow3Numeral (n : Nat) :
    Deriv (.eq (.app pow3Comb (numeral n)) (numeral (3 ^ n))) :=
  dEqTrans (evalFun_numeral pow3Comb n) (by rw [evalFun_pow3Comb n]; exact .axRefl _)

/-- Meta-recursive bounded folding over `{p < n}` (Step 1 of the sorites descent):
if `Ant ⊃ evalUComb ⟨k_p, x₁⟩ ≠ s k_r` for every `p < n`, then
`Ant ⊃ ckUptoComb ⟨⟨k_r, x₁⟩, k_n⟩ ≠ O`. -/
public def foldCKUpto (Ant : Formula) (r : Nat) (x₁ : Term) : (n : Nat) →
    (∀ p, p < n → Deriv (.imp Ant (.neg (.eq (.app evalUComb (.pair (numeral p) x₁))
      (.succ (numeral r)))))) →
    Deriv (.imp Ant (.neg (.eq (.app ckUptoComb (.pair (.pair (numeral r) x₁) (numeral n))) .zero)))
  | 0, _ =>
    (DerivCtx.negIntro
      (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv (dCKUptoZero (numeral r) x₁))) .hyp0)
      (.succNeZero .zero)).deduct.toDeriv
  | n + 1, h => by
    have hIH := foldCKUpto Ant r x₁ n (fun p hp ↦ h p (Nat.lt_succ_of_lt hp))
    have hN := h n (Nat.lt_succ_self n)
    let Γ : List Formula :=
      [.eq (.app ckUptoComb (.pair (.pair (numeral r) x₁) (.succ (numeral n)))) .zero, Ant]
    have hOr : DerivCtx Γ (.eq (.app orComb (.pair
        (.app eq0Comb (.pair (.app evalUComb (.pair (numeral n) x₁)) (.succ (numeral r))))
        (.app ckUptoComb (.pair (.pair (numeral r) x₁) (numeral n))))) .zero) :=
      DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv (dCKUptoSucc (numeral r) x₁ (numeral n)))) .hyp0
    have hLeftNe : DerivCtx Γ
        (.neg (.eq (.app eq0Comb
          (.pair (.app evalUComb (.pair (numeral n) x₁)) (.succ (numeral r))))
          .zero)) :=
      DerivCtx.negIntro (.mp (.ofDeriv (dEq0False _ _)) .hyp0) (.mp (.ofDeriv hN) .hyp2)
    have hRight0 : DerivCtx Γ (.eq (.app ckUptoComb (.pair (.pair (numeral r) x₁) (numeral n)))
        .zero) :=
      .mp (.mp (.ofDeriv (dOrElim _ _)) hOr) hLeftNe
    exact (DerivCtx.negIntro hRight0 (.mp (.ofDeriv hIH) .hyp1)).deduct.toDeriv

/-- Meta-recursive bounded folding to `kolmGtFormula L r` (`K(r) > L`):
if `Ant ⊃ evalUComb ⟨k_p, x₁⟩ ≠ s k_r` for every `p < 3 ^ (L + 1)`, then
`Ant ⊃ kolmGtFormula L r`. -/
public def foldCKUniv (Ant : Formula) (L r : Nat)
    (h : ∀ p, p < 3 ^ (L + 1) →
      Deriv (.imp Ant (.neg (.eq (.app evalUComb (.pair (numeral p) (.var 1)))
        (.succ (numeral r)))))) :
    Deriv (.imp Ant (kolmGtFormula L r)) := by
  have hFold := foldCKUpto Ant r (.var 1) (3 ^ (L + 1)) h
  have hPow : Deriv (.eq (.app ckUnivComb (.pair (.pair (numeral L) (numeral r)) (.var 1)))
      (.app ckUptoComb (.pair (.pair (numeral r) (.var 1)) (numeral (3 ^ (L + 1)))))) :=
    dEqTrans (dCKUnivUnfold (numeral L) (numeral r) (.var 1))
      (dCongApp ckUptoComb (dCongPair (.axRefl _) (dPow3Numeral (L + 1))))
  exact (DerivCtx.negIntro
    (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv hPow)) .hyp0)
    (.mp (.ofDeriv hFold) .hyp1)).deduct.toDeriv

/-- Semantic specification of `defComb` (`arXiv:2606.12462`, §7.2):
`defComb p ⟨l, u⟩ = 0` iff running program `p` for `l` steps outputs `u + 1`. -/
public theorem evalFun_defComb_eq_zero_iff (p l u : Nat) :
    evalFun (defComb p) (cantorPair l u) = 0 ↔
      evalFun evalUComb (cantorPair p l) = u + 1 := by
  have hU := (dDefUnfold p (numeral l) (numeral u)).sound (fun _ ↦ 0)
  have hT := (dEq0True (.app evalUComb (.pair (numeral p) (numeral l)))
    (.succ (numeral u))).sound (fun _ ↦ 0)
  have hF := (dEq0False (.app evalUComb (.pair (numeral p) (numeral l)))
    (.succ (numeral u))).sound (fun _ ↦ 0)
  simp only [evalForm_eq, evalForm_imp, evalTerm_app, evalTerm_pair, evalTerm_succ,
    evalTerm_zero, evalTerm_numeral] at hU hT hF
  exact ⟨fun h ↦ hF (hU.symm.trans h), fun h ↦ hU.trans (hT h)⟩

/-- Semantic specification of `ckUptoComb` (`arXiv:2606.12462`, §7.2):
`ckUptoComb ⟨⟨u, x⟩, n⟩ = 0` iff some program `p < n` run for `x` steps outputs `u + 1`. -/
public theorem evalFun_ckUptoComb_eq_zero_iff (u x : Nat) :
    ∀ n : Nat,
      evalFun ckUptoComb (cantorPair (cantorPair u x) n) = 0 ↔
        ∃ p < n, evalFun evalUComb (cantorPair p x) = u + 1
  | 0 => by
    have h0 := (dCKUptoZero (numeral u) (numeral x)).sound (fun _ ↦ 0)
    simp only [evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_zero, evalTerm_succ,
      evalTerm_numeral] at h0
    constructor
    · intro h; rw [h0] at h; omega
    · rintro ⟨p, hp, _⟩; omega
  | n + 1 => by
    have hS := (dCKUptoSucc (numeral u) (numeral x) (numeral n)).sound (fun _ ↦ 0)
    have hOrL := (dOrLeft (.app eq0Comb (.pair (.app evalUComb (.pair (numeral n) (numeral x)))
      (.succ (numeral u)))) (.app ckUptoComb (.pair (.pair (numeral u) (numeral x))
      (numeral n)))).sound (fun _ ↦ 0)
    have hOrR := (dOrRight (.app eq0Comb (.pair (.app evalUComb (.pair (numeral n) (numeral x)))
      (.succ (numeral u)))) (.app ckUptoComb (.pair (.pair (numeral u) (numeral x))
      (numeral n)))).sound (fun _ ↦ 0)
    have hOrE := (dOrElim (.app eq0Comb (.pair (.app evalUComb (.pair (numeral n) (numeral x)))
      (.succ (numeral u)))) (.app ckUptoComb (.pair (.pair (numeral u) (numeral x))
      (numeral n)))).sound (fun _ ↦ 0)
    have hEqT := (dEq0True (.app evalUComb (.pair (numeral n) (numeral x)))
      (.succ (numeral u))).sound (fun _ ↦ 0)
    have hEqF := (dEq0False (.app evalUComb (.pair (numeral n) (numeral x)))
      (.succ (numeral u))).sound (fun _ ↦ 0)
    simp only [evalForm_eq, evalForm_imp, evalForm_neg, evalTerm_app, evalTerm_pair,
      evalTerm_zero, evalTerm_succ, evalTerm_numeral] at hS hOrL hOrR hOrE hEqT hEqF
    have ih := evalFun_ckUptoComb_eq_zero_iff u x n
    constructor
    · intro h
      have hOr : evalFun orComb (cantorPair
          (evalFun eq0Comb (cantorPair (evalFun evalUComb (cantorPair n x)) (u + 1)))
          (evalFun ckUptoComb (cantorPair (cantorPair u x) n))) = 0 := hS.symm.trans h
      by_cases hn : evalFun eq0Comb (cantorPair (evalFun evalUComb (cantorPair n x)) (u + 1)) = 0
      · exact ⟨n, Nat.lt_succ_self n, hEqF hn⟩
      · obtain ⟨p, hp, hev⟩ := ih.1 (hOrE hOr hn)
        exact ⟨p, Nat.lt_succ_of_lt hp, hev⟩
    · rintro ⟨p, hp, hev⟩
      by_cases hpn : p = n
      · subst hpn; exact hS.trans (hOrL (hEqT hev))
      · exact hS.trans (hOrR (ih.2 ⟨p, by omega, hev⟩))

/-- Semantic specification of `ckUnivComb` (`arXiv:2606.12462`, §7.2):
`ckUnivComb ⟨⟨L, u⟩, x⟩ = 0` iff some program `p < 3 ^ (L + 1)` outputs `u + 1` in `x` steps. -/
public theorem evalFun_ckUnivComb_eq_zero_iff (L u x : Nat) :
    evalFun ckUnivComb (cantorPair (cantorPair L u) x) = 0 ↔
      ∃ p < 3 ^ (L + 1), evalFun evalUComb (cantorPair p x) = u + 1 := by
  have hU := (dCKUnivUnfold (numeral L) (numeral u) (numeral x)).sound (fun _ ↦ 0)
  simp only [evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_succ, evalTerm_numeral,
    evalFun_pow3Comb] at hU
  rw [hU]
  exact evalFun_ckUptoComb_eq_zero_iff u x (3 ^ (L + 1))

/-- Semantic specification of `kolmGtFormula L r` (`arXiv:2606.12462`, §7.2):
holds at run-length `ρ 1` iff no program `p < 3 ^ (L + 1)` outputs `r + 1` in `ρ 1` steps. -/
public theorem evalForm_kolmGtFormula_iff (L r : Nat) (ρ : Nat → Nat) :
    evalForm ρ (kolmGtFormula L r) ↔
      ∀ p < 3 ^ (L + 1), evalFun evalUComb (cantorPair p (ρ 1)) ≠ r + 1 := by
  simp only [kolmGtFormula, evalForm_neg, evalForm_eq, evalTerm_app, evalTerm_pair,
    evalTerm_numeral, evalTerm_var, evalTerm_zero, evalFun_ckUnivComb_eq_zero_iff]
  constructor
  · intro h p hp hev; exact h ⟨p, hp, hev⟩
  · rintro h ⟨p, hp, hev⟩; exact h p hp hev

end

end Papers.arxiv_2606_12462
