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

public import Papers.arxiv_2606_12462.SubstMachine

/-!
# Object-Level Substitution Combinators, Concrete Equations, and Meta-Level Exactness

Defines `substTermComb` and `substFormComb` via `firstHitComb` over `substStepComb`, proves
exact completion-time uniqueness (`dSubstUnique`), establishes concrete object-level substitution
equations (`dSubstTermConcrete`, `dSubstFormConcrete`) and dynamic numeral invariance
(`dSubstTermNum`), and derives meta-level exact evaluation (`evalFun_substTermComb`,
`evalFun_substFormComb`).

## Main definitions

- `substDonePred`, `substTermComb`, `substFormComb`
- `codeTermWithSubst`, `codeFormWithSubst`

## Main results

- `dSubstUnique`, `dSubstTermOfRun`, `dSubstFormOfRun`
- `dSubstTermConcrete`, `dSubstFormConcrete`, `dSubstTermNum`
- `evalFun_substTermComb`, `evalFun_substFormComb`
-/

public section

namespace Papers.arxiv_2606_12462

/-! ### Section 2: `substTermComb`, `substFormComb`, and Exact Time Uniqueness -/

/-- Completion predicate `substDonePred ⟨init, t⟩`: `O` iff `iter substStepComb ⟨init, t⟩` is
nonzero with empty work stack `w = O`. -/
public def substDonePred : Fun :=
  let st : Term := .app (iterComb substStepComb) (.pair (.var 0) (.var 1))
  abstract2 (.app andComb (.pair (.app notComb st)
    (.app .left (.app .right (.app predComb st)))))

/-- Object-level term substitution combinator `substTermComb ⟨ct, ⟨v, u⟩⟩`. -/
public def substTermComb : Fun :=
  let ct : Term := .var 0
  let v : Term := .app .left (.var 1)
  let u : Term := .app .right (.var 1)
  let init : Term := substInitState v u (subCmdTerm ct)
  let tStar : Term := .app (firstHitComb substDonePred) (.pair init (.succ (.app doubleComb ct)))
  abstract2 (.app headComb (.app .right (.app .right (.app predComb
    (.app (iterComb substStepComb) (.pair init tStar))))))

/-- Object-level formula substitution combinator `substFormComb ⟨cA, ⟨v, u⟩⟩`. -/
public def substFormComb : Fun :=
  let cA : Term := .var 0
  let v : Term := .app .left (.var 1)
  let u : Term := .app .right (.var 1)
  let init : Term := substInitState v u (subCmdForm cA)
  let tStar : Term := .app (firstHitComb substDonePred) (.pair init (.succ (.app doubleComb cA)))
  abstract2 (.app headComb (.app .right (.app .right (.app predComb
    (.app (iterComb substStepComb) (.pair init tStar))))))

/-- Exact completion-time uniqueness lemma in `T`:
if `iter substStepComb ⟨init, t⟩ = substDoneState v u res` and `t ≤ bound`, then
`firstHitComb substDonePred ⟨init, s bound⟩ = t`. -/
public def dSubstUnique (init v u res t bound : Term)
    (htLe : Deriv (.eq (.app subComb (.pair t bound)) .zero))
    (hRun : Deriv (.eq (.app (iterComb substStepComb) (.pair init t)) (substDoneState v u res))) :
    Deriv (.eq (.app (firstHitComb substDonePred) (.pair init (.succ bound))) t) := by
  let fh : Term := .app (firstHitComb substDonePred) (.pair init (.succ bound))
  have hDoneT : Deriv (.eq (.app substDonePred (.pair init t)) .zero) := by
    have hNot : Deriv (.eq (.app notComb (.app (iterComb substStepComb) (.pair init t))) .zero) :=
      dEqTrans (dCongApp notComb hRun) (dNotSucc _)
    have hW0 : Deriv (.eq (.app .left (.app .right (.app predComb
        (.app (iterComb substStepComb) (.pair init t))))) .zero) :=
      dEqTrans4 (dCongApp .left (dCongApp .right (dCongApp predComb hRun)))
        (dCongApp .left (dCongApp .right (dPredSucc _)))
        (dCongApp .left (.axRightPair (.pair v u) _))
        (.axLeftPair .zero (consTerm res .zero))
    exact dEqTrans (dAbstract2 _ rfl init t) (.mp (.mp (dAndIntro _ _) hNot) hW0)
  have hFhLeT : Deriv (.eq (.app subComb (.pair fh t)) .zero) :=
    .mp (dFirstHitComplete substDonePred init (.succ bound) t) hDoneT
  -- Show `t ≤ fh` by contradiction: if `fh < t`, then `substDonePred ⟨init, fh⟩ = O`, so step
  -- `s fh ≤ t` hits `O` and stays `O` through `t`, contradicting `hRun`!
  have hTLeFh : Deriv (.eq (.app subComb (.pair t fh)) .zero) := by
    refine (DerivCtx.byCases (P := .eq (.app subComb (.pair t fh)) .zero) .hyp0 ?_).toDeriv
    let Γ : List Formula := [.neg (.eq (.app subComb (.pair t fh)) .zero)]
    have hSfhLeT : DerivCtx Γ (.eq (.app subComb (.pair (.succ fh) t)) .zero) :=
      .mp (.ofDeriv (dGtOfNotLe t fh)) .hyp0
    have hFhLeB : Deriv (.eq (.app subComb (.pair fh bound)) .zero) :=
      .mp (.mp (dLeTrans fh t bound) hFhLeT) htLe
    have hFhNeSB : Deriv (.neg (.eq fh (.succ bound))) := .mp (dNeSuccOfLe fh bound) hFhLeB
    have hDoneFh : Deriv (.eq (.app substDonePred (.pair init fh)) .zero) :=
      .mp (dFirstHitSound substDonePred init (.succ bound)) hFhNeSB
    have hUnfFh : Deriv (.eq (.app andComb (.pair
        (.app notComb (.app (iterComb substStepComb) (.pair init fh)))
        (.app .left (.app .right (.app predComb
          (.app (iterComb substStepComb) (.pair init fh))))))) .zero) :=
      dEqTrans (dEqSymm (dAbstract2 _ rfl init fh)) hDoneFh
    let stFh : Term := .app (iterComb substStepComb) (.pair init fh)
    have hStFhNe0 : Deriv (.neg (.eq stFh .zero)) :=
      .mp (dNeZeroOfNot stFh) (.mp (dAndLeft _ _) hUnfFh)
    have hWFh0 : Deriv (.eq (.app .left (.app .right (.app predComb stFh))) .zero) :=
      .mp (dAndRight _ _) hUnfFh
    let pFh : Term := .app pred2Comb (.pair .zero stFh)
    have hStFhS : Deriv (.eq stFh (.succ pFh)) := .mp (dZeroOrSucc stFh) hStFhNe0
    have hStepFh0 : Deriv (.eq (.app substStepComb stFh) .zero) := by
      have hUnp : Deriv (.eq stFh (.succ (.pair (.app .left pFh)
          (.pair (.app .left (.app .right pFh)) (.app .right (.app .right pFh)))))) :=
        dEqTrans hStFhS (dCongSucc (dEqTrans (dEqSymm (dPairLeftRight pFh))
          (dCongPair (.axRefl _) (dEqSymm (dPairLeftRight (.app .right pFh))))))
      have hWL : Deriv (.eq (.app .left (.app .right pFh)) .zero) :=
        dEqTrans3
          (dEqSymm (dCongApp .left (dCongApp .right (dEqTrans (dCongApp predComb hStFhS)
            (dPredSucc pFh)))))
          (.axRefl _) hWFh0
      exact dEqTrans (dCongApp substStepComb (dEqTrans hUnp
        (dCongSucc (dCongPair (.axRefl _) (dCongPair hWL (.axRefl _))))))
        (dSubstStepEmpty _ _)
    have hSfh0 : Deriv (.eq (.app (iterComb substStepComb) (.pair init (.succ fh))) .zero) :=
      dEqTrans (dIterSucc substStepComb init fh) hStepFh0
    have hTEq : DerivCtx Γ
        (.eq (.app addComb (.pair (.succ fh) (.app subComb (.pair t (.succ fh))))) t) :=
      .mp (.ofDeriv (dLeAddSub (.succ fh) t)) hSfhLeT
    have hRunT0 : DerivCtx Γ (.eq (.app (iterComb substStepComb) (.pair init t)) .zero) :=
      DerivCtx.eqTrans4
        (DerivCtx.congApp (iterComb substStepComb)
          (DerivCtx.congPair (.eqRefl init) (DerivCtx.eqSymm hTEq)))
        (.ofDeriv (dIterAdd substStepComb init (.succ fh) _))
        (DerivCtx.congApp (iterComb substStepComb)
          (DerivCtx.congPair (.ofDeriv hSfh0) (.eqRefl _)))
        (.mp (.ofDeriv (dIterFixed substStepComb .zero _)) (.ofDeriv dSubstStepErr))
    exact DerivCtx.exFalso _ (.succNeZero _)
      (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv hRun)) hRunT0)
  exact .mp (.mp (dLeAntisymm fh t) hFhLeT) hTLeFh

/-- Extracting `substTermComb` from a terminating run within `2 * ct` steps. -/
public def dSubstTermOfRun (ct v u res t : Term)
    (htLe : Deriv (.eq (.app subComb (.pair t (.app doubleComb ct))) .zero))
    (hRun : Deriv (.eq (.app (iterComb substStepComb)
      (.pair (substInitState v u (subCmdTerm ct)) t)) (substDoneState v u res))) :
    Deriv (.eq (.app substTermComb (.pair ct (.pair v u))) res) := by
  let init := substInitState v u (subCmdTerm ct)
  have hUniq := dSubstUnique init v u res t (.app doubleComb ct) htLe hRun
  have hInitEq : Deriv (.eq (substInitState (.app .left (.pair v u)) (.app .right (.pair v u))
      (subCmdTerm ct)) init) :=
    dCongSucc (dCongPair (dCongPair (.axLeftPair v u) (.axRightPair v u)) (.axRefl _))
  have hEnd : Deriv (.eq (.app (iterComb substStepComb)
      (.pair (substInitState (.app .left (.pair v u)) (.app .right (.pair v u)) (subCmdTerm ct))
        (.app (firstHitComb substDonePred) (.pair
          (substInitState (.app .left (.pair v u)) (.app .right (.pair v u)) (subCmdTerm ct))
          (.succ (.app doubleComb ct))))))
      (substDoneState v u res)) :=
    dEqTrans3
      (dCongApp (iterComb substStepComb) (dCongPair hInitEq
        (dEqTrans (dCongApp (firstHitComb substDonePred) (dCongPair hInitEq (.axRefl _))) hUniq)))
      hRun (.axRefl _)
  exact dEqTrans4 (dAbstract2 _ rfl ct (.pair v u))
    (dCongApp headComb (dCongApp .right (dCongApp .right (dCongApp predComb hEnd))))
    (dCongApp headComb (dCongApp .right (dCongApp .right (dPredSucc _))))
    (dEqTrans3 (dCongApp headComb (dCongApp .right (.axRightPair (.pair v u) _)))
      (dCongApp headComb (.axRightPair .zero (consTerm res .zero)))
      (dHeadCons res .zero))

/-- Extracting `substFormComb` from a terminating run within `2 * cA` steps. -/
public def dSubstFormOfRun (cA v u res t : Term)
    (htLe : Deriv (.eq (.app subComb (.pair t (.app doubleComb cA))) .zero))
    (hRun : Deriv (.eq (.app (iterComb substStepComb)
      (.pair (substInitState v u (subCmdForm cA)) t)) (substDoneState v u res))) :
    Deriv (.eq (.app substFormComb (.pair cA (.pair v u))) res) := by
  let init := substInitState v u (subCmdForm cA)
  have hUniq := dSubstUnique init v u res t (.app doubleComb cA) htLe hRun
  have hInitEq : Deriv (.eq (substInitState (.app .left (.pair v u)) (.app .right (.pair v u))
      (subCmdForm cA)) init) :=
    dCongSucc (dCongPair (dCongPair (.axLeftPair v u) (.axRightPair v u)) (.axRefl _))
  have hEnd : Deriv (.eq (.app (iterComb substStepComb)
      (.pair (substInitState (.app .left (.pair v u)) (.app .right (.pair v u)) (subCmdForm cA))
        (.app (firstHitComb substDonePred) (.pair
          (substInitState (.app .left (.pair v u)) (.app .right (.pair v u)) (subCmdForm cA))
          (.succ (.app doubleComb cA))))))
      (substDoneState v u res)) :=
    dEqTrans3
      (dCongApp (iterComb substStepComb) (dCongPair hInitEq
        (dEqTrans (dCongApp (firstHitComb substDonePred) (dCongPair hInitEq (.axRefl _))) hUniq)))
      hRun (.axRefl _)
  exact dEqTrans4 (dAbstract2 _ rfl cA (.pair v u))
    (dCongApp headComb (dCongApp .right (dCongApp .right (dCongApp predComb hEnd))))
    (dCongApp headComb (dCongApp .right (dCongApp .right (dPredSucc _))))
    (dEqTrans3 (dCongApp headComb (dCongApp .right (.axRightPair (.pair v u) _)))
      (dCongApp headComb (.axRightPair .zero (consTerm res .zero)))
      (dHeadCons res .zero))

/-! ### Section 4: Concrete Substitution Equations, `dSubstTermNum`, and Meta-Level Exactness -/

/-- Object-level code term representing `t.subst v u` where `u` is an arbitrary term code. -/
@[expose]
public def codeTermWithSubst : Term → Nat → Term → Term
  | .zero, _, _ => codeTermZeroTerm
  | .var i, v, u => if i = v then u else codeTermVarTerm (numeral i)
  | .succ t, v, u => codeTermSuccTerm (codeTermWithSubst t v u)
  | .pair t₁ t₂, v, u => codeTermPairTerm (codeTermWithSubst t₁ v u) (codeTermWithSubst t₂ v u)
  | .app f t, v, u => codeTermAppTerm (numeral (codeFun f)) (codeTermWithSubst t v u)

@[simp] public theorem codeTermWithSubst_zero (v : Nat) (u : Term) :
    codeTermWithSubst .zero v u = codeTermZeroTerm := rfl
@[simp] public theorem codeTermWithSubst_var (i v : Nat) (u : Term) :
    codeTermWithSubst (.var i) v u = if i = v then u else codeTermVarTerm (numeral i) := rfl
@[simp] public theorem codeTermWithSubst_succ (t : Term) (v : Nat) (u : Term) :
    codeTermWithSubst (.succ t) v u = codeTermSuccTerm (codeTermWithSubst t v u) := rfl
@[simp] public theorem codeTermWithSubst_pair (t₁ t₂ : Term) (v : Nat) (u : Term) :
    codeTermWithSubst (.pair t₁ t₂) v u =
      codeTermPairTerm (codeTermWithSubst t₁ v u) (codeTermWithSubst t₂ v u) := rfl
@[simp] public theorem codeTermWithSubst_app (f : Fun) (t : Term) (v : Nat) (u : Term) :
    codeTermWithSubst (.app f t) v u =
      codeTermAppTerm (numeral (codeFun f)) (codeTermWithSubst t v u) := rfl

/-- Object-level code term representing `A.subst v u` where `u` is an arbitrary term code. -/
@[expose]
public def codeFormWithSubst : Formula → Nat → Term → Term
  | .eq t₁ t₂, v, u => codeFormEqTerm (codeTermWithSubst t₁ v u) (codeTermWithSubst t₂ v u)
  | .neg A, v, u => codeFormNegTerm (codeFormWithSubst A v u)
  | .imp A B, v, u => codeFormImpTerm (codeFormWithSubst A v u) (codeFormWithSubst B v u)

@[simp] public theorem codeFormWithSubst_eq (t₁ t₂ : Term) (v : Nat) (u : Term) :
    codeFormWithSubst (.eq t₁ t₂) v u =
      codeFormEqTerm (codeTermWithSubst t₁ v u) (codeTermWithSubst t₂ v u) := rfl
@[simp] public theorem codeFormWithSubst_neg (A : Formula) (v : Nat) (u : Term) :
    codeFormWithSubst (.neg A) v u = codeFormNegTerm (codeFormWithSubst A v u) := rfl
@[simp] public theorem codeFormWithSubst_imp (A B : Formula) (v : Nat) (u : Term) :
    codeFormWithSubst (.imp A B) v u =
      codeFormImpTerm (codeFormWithSubst A v u) (codeFormWithSubst B v u) := rfl

/-- Exact step count of `substStepComb` on a concrete `Term`. -/
public def substTermSteps : Term → Nat
  | .zero => 1
  | .var _ => 1
  | .succ t => substTermSteps t + 2
  | .pair t₁ t₂ => substTermSteps t₁ + substTermSteps t₂ + 2
  | .app _ t => substTermSteps t + 2

/-- Exact step count of `substStepComb` on a concrete `Formula`. -/
public def substFormSteps : Formula → Nat
  | .eq t₁ t₂ => substTermSteps t₁ + substTermSteps t₂ + 2
  | .neg A => substFormSteps A + 2
  | .imp A B => substFormSteps A + substFormSteps B + 2

private theorem substTermSteps_le (t : Term) : substTermSteps t ≤ 2 * codeTerm t := by
  induction t with
  | zero => simp only [substTermSteps, codeTerm_zero, tagCode_eq]; omega
  | var i => simp only [substTermSteps, codeTerm_var, tagCode_eq]; omega
  | succ t ih =>
    simp only [substTermSteps, codeTerm_succ, tagCode_eq]
    have h := right_le_cantorPair 2 (codeTerm t)
    omega
  | pair t₁ t₂ ih₁ ih₂ =>
    simp only [substTermSteps, codeTerm_pair, tagCode_eq]
    have h1 := add_le_cantorPair (codeTerm t₁) (codeTerm t₂)
    have h2 := right_le_cantorPair 3 (cantorPair (codeTerm t₁) (codeTerm t₂))
    omega
  | app f t ih =>
    simp only [substTermSteps, codeTerm_app, tagCode_eq]
    have h1 := right_le_cantorPair (codeFun f) (codeTerm t)
    have h2 := right_le_cantorPair 4 (cantorPair (codeFun f) (codeTerm t))
    omega

private theorem substFormSteps_le (A : Formula) : substFormSteps A ≤ 2 * codeFormula A := by
  induction A with
  | eq t₁ t₂ =>
    simp only [substFormSteps, codeFormula_eq, tagCode_eq]
    have h1 := substTermSteps_le t₁
    have h2 := substTermSteps_le t₂
    have h3 := add_le_cantorPair (codeTerm t₁) (codeTerm t₂)
    have h4 := right_le_cantorPair 2 (cantorPair (codeTerm t₁) (codeTerm t₂))
    omega
  | neg A ih =>
    simp only [substFormSteps, codeFormula_neg, tagCode_eq]
    have h := right_le_cantorPair 3 (codeFormula A)
    omega
  | imp A B ihA ihB =>
    simp only [substFormSteps, codeFormula_imp, tagCode_eq]
    have h1 := add_le_cantorPair (codeFormula A) (codeFormula B)
    have h2 := right_le_cantorPair 4 (cantorPair (codeFormula A) (codeFormula B))
    omega

private def dAddNumeral (a b : Nat) :
    Deriv (.eq (.app addComb (.pair (numeral a) (numeral b))) (numeral (a + b))) := by
  have h := evalFun_numeral addComb (cantorPair a b)
  rw [evalFun_addComb] at h
  exact dEqTrans (dCongApp addComb (dPairNumeral a b)) h

private def dDoubleNumeral (a : Nat) :
    Deriv (.eq (.app doubleComb (numeral a)) (numeral (2 * a))) := by
  have h := evalFun_numeral doubleComb a
  rw [evalFun_doubleComb] at h
  exact h

private def dSubstRunConcreteTerm : (t : Term) → (v : Nat) → (u : Term) →
    Deriv (.eq (.app (iterComb substStepComb)
      (.pair (substInitState (numeral v) u (subCmdTerm (numeral (codeTerm t))))
        (numeral (substTermSteps t))))
      (substDoneState (numeral v) u (codeTermWithSubst t v u)))
  | .zero, v, u => by
    have hC : Deriv (.eq (numeral (codeTerm .zero)) codeTermZeroTerm) := by
      rw [codeTerm_zero]; exact dEqSymm (dTagTermNumeral 0 0)
    exact dEqTrans (dCongApp (iterComb substStepComb) (dCongPair
      (dCongSucc (dCongPair (.axRefl _) (dCongPair (dCongSucc (dCongPair
        (dCongSucc (dCongPair (.axRefl _) hC)) (.axRefl .zero))) (.axRefl .zero))))
      (.axRefl _))) (dSubstRunZero (numeral v) u)
  | .var i, v, u => by
    have hC : Deriv (.eq (numeral (codeTerm (.var i))) (codeTermVarTerm (numeral i))) := by
      rw [codeTerm_var]; exact dEqSymm (dTagTermNumeral 1 i)
    have hInit : Deriv (.eq (.app (iterComb substStepComb)
        (.pair (substInitState (numeral v) u (subCmdTerm (numeral (codeTerm (.var i)))))
          (.succ .zero)))
        (.app (iterComb substStepComb)
          (.pair (substInitState (numeral v) u (subCmdTerm (codeTermVarTerm (numeral i))))
            (.succ .zero)))) :=
      dCongApp (iterComb substStepComb) (dCongPair
        (dCongSucc (dCongPair (.axRefl (.pair (numeral v) u)) (dCongPair (dCongSucc (dCongPair
          (dCongSucc (dCongPair (.axRefl (numeral 0)) hC)) (.axRefl .zero))) (.axRefl .zero))))
        (.axRefl (.succ .zero)))
    by_cases hiv : i = v
    · subst hiv
      simpa only [codeTermWithSubst, substTermSteps, numeral_succ, numeral_zero, ↓reduceIte] using
        dEqTrans hInit (dSubstRunVarEq (numeral i) u)
    · simpa only [codeTermWithSubst, substTermSteps, numeral_succ, numeral_zero, hiv,
        ↓reduceIte] using
        dEqTrans hInit (dSubstRunVarNe (numeral i) (numeral v) u (dNumeralNe hiv))
  | .succ t, v, u => by
    have hC : Deriv (.eq (numeral (codeTerm (.succ t)))
        (codeTermSuccTerm (numeral (codeTerm t)))) := by
      rw [codeTerm_succ]; exact dEqSymm (dTagTermNumeral 2 (codeTerm t))
    have ih := dSubstRunConcreteTerm t v u
    exact dEqTrans (dCongApp (iterComb substStepComb) (dCongPair
      (dCongSucc (dCongPair (.axRefl _) (dCongPair (dCongSucc (dCongPair
        (dCongSucc (dCongPair (.axRefl _) hC)) (.axRefl .zero))) (.axRefl .zero))))
      (.axRefl _))) (dSubstRunSucc (numeral (codeTerm t)) (codeTermWithSubst t v u)
        (numeral (substTermSteps t)) (numeral v) u ih)
  | .pair t₁ t₂, v, u => by
    have hC : Deriv (.eq (numeral (codeTerm (.pair t₁ t₂)))
        (codeTermPairTerm (numeral (codeTerm t₁)) (numeral (codeTerm t₂)))) := by
      rw [codeTerm_pair]
      exact dEqTrans (dEqSymm (dTagTermNumeral 3 _))
        (dCongSucc (dCongPair (.axRefl _) (dEqSymm (dPairNumeral (codeTerm t₁) (codeTerm t₂)))))
    have ih1 := dSubstRunConcreteTerm t₁ v u
    have ih2 := dSubstRunConcreteTerm t₂ v u
    have hAdd := dAddNumeral (substTermSteps t₁) (substTermSteps t₂)
    exact dEqTrans (dCongApp (iterComb substStepComb) (dCongPair
      (dCongSucc (dCongPair (.axRefl _) (dCongPair (dCongSucc (dCongPair
        (dCongSucc (dCongPair (.axRefl _) hC)) (.axRefl .zero))) (.axRefl .zero))))
      (dCongSucc (dCongSucc (dEqSymm hAdd)))))
      (dSubstRunPair (numeral (codeTerm t₁)) (codeTermWithSubst t₁ v u)
        (numeral (substTermSteps t₁)) (numeral (codeTerm t₂)) (codeTermWithSubst t₂ v u)
        (numeral (substTermSteps t₂)) (numeral v) u ih1 ih2)
  | .app f t, v, u => by
    have hC : Deriv (.eq (numeral (codeTerm (.app f t)))
        (codeTermAppTerm (numeral (codeFun f)) (numeral (codeTerm t)))) := by
      rw [codeTerm_app]
      exact dEqTrans (dEqSymm (dTagTermNumeral 4 _))
        (dCongSucc (dCongPair (.axRefl _) (dEqSymm (dPairNumeral (codeFun f) (codeTerm t)))))
    have ih := dSubstRunConcreteTerm t v u
    exact dEqTrans (dCongApp (iterComb substStepComb) (dCongPair
      (dCongSucc (dCongPair (.axRefl _) (dCongPair (dCongSucc (dCongPair
        (dCongSucc (dCongPair (.axRefl _) hC)) (.axRefl .zero))) (.axRefl .zero))))
      (.axRefl _))) (dSubstRunApp (numeral (codeFun f)) (numeral (codeTerm t))
        (codeTermWithSubst t v u) (numeral (substTermSteps t)) (numeral v) u ih)

private def dSubstRunConcreteForm : (A : Formula) → (v : Nat) → (u : Term) →
    Deriv (.eq (.app (iterComb substStepComb)
      (.pair (substInitState (numeral v) u (subCmdForm (numeral (codeFormula A))))
        (numeral (substFormSteps A))))
      (substDoneState (numeral v) u (codeFormWithSubst A v u)))
  | .eq t₁ t₂, v, u => by
    have hC : Deriv (.eq (numeral (codeFormula (.eq t₁ t₂)))
        (codeFormEqTerm (numeral (codeTerm t₁)) (numeral (codeTerm t₂)))) := by
      rw [codeFormula_eq]
      exact dEqTrans (dEqSymm (dTagTermNumeral 2 _))
        (dCongSucc (dCongPair (.axRefl _) (dEqSymm (dPairNumeral (codeTerm t₁) (codeTerm t₂)))))
    have ih1 := dSubstRunConcreteTerm t₁ v u
    have ih2 := dSubstRunConcreteTerm t₂ v u
    have hAdd := dAddNumeral (substTermSteps t₁) (substTermSteps t₂)
    exact dEqTrans (dCongApp (iterComb substStepComb) (dCongPair
      (dCongSucc (dCongPair (.axRefl _) (dCongPair (dCongSucc (dCongPair
        (dCongSucc (dCongPair (.axRefl _) hC)) (.axRefl .zero))) (.axRefl .zero))))
      (dCongSucc (dCongSucc (dEqSymm hAdd)))))
      (dSubstRunEq (numeral (codeTerm t₁)) (codeTermWithSubst t₁ v u)
        (numeral (substTermSteps t₁)) (numeral (codeTerm t₂)) (codeTermWithSubst t₂ v u)
        (numeral (substTermSteps t₂)) (numeral v) u ih1 ih2)
  | .neg A, v, u => by
    have hC : Deriv (.eq (numeral (codeFormula (.neg A)))
        (codeFormNegTerm (numeral (codeFormula A)))) := by
      rw [codeFormula_neg]; exact dEqSymm (dTagTermNumeral 3 (codeFormula A))
    have ih := dSubstRunConcreteForm A v u
    exact dEqTrans (dCongApp (iterComb substStepComb) (dCongPair
      (dCongSucc (dCongPair (.axRefl _) (dCongPair (dCongSucc (dCongPair
        (dCongSucc (dCongPair (.axRefl _) hC)) (.axRefl .zero))) (.axRefl .zero))))
      (.axRefl _))) (dSubstRunNeg (numeral (codeFormula A)) (codeFormWithSubst A v u)
        (numeral (substFormSteps A)) (numeral v) u ih)
  | .imp A B, v, u => by
    have hC : Deriv (.eq (numeral (codeFormula (.imp A B)))
        (codeFormImpTerm (numeral (codeFormula A)) (numeral (codeFormula B)))) := by
      rw [codeFormula_imp]
      exact dEqTrans (dEqSymm (dTagTermNumeral 4 _))
        (dCongSucc (dCongPair (.axRefl _) (dEqSymm (dPairNumeral (codeFormula A) (codeFormula B)))))
    have ihA := dSubstRunConcreteForm A v u
    have ihB := dSubstRunConcreteForm B v u
    have hAdd := dAddNumeral (substFormSteps A) (substFormSteps B)
    exact dEqTrans (dCongApp (iterComb substStepComb) (dCongPair
      (dCongSucc (dCongPair (.axRefl _) (dCongPair (dCongSucc (dCongPair
        (dCongSucc (dCongPair (.axRefl _) hC)) (.axRefl .zero))) (.axRefl .zero))))
      (dCongSucc (dCongSucc (dEqSymm hAdd)))))
      (dSubstRunImp (numeral (codeFormula A)) (codeFormWithSubst A v u)
        (numeral (substFormSteps A)) (numeral (codeFormula B)) (codeFormWithSubst B v u)
        (numeral (substFormSteps B)) (numeral v) u ihA ihB)

/-- Exact object-level term substitution inside `T` for any concrete `t : Term`, `v : Nat`, and
arbitrary term code `u : Term`. -/
public def dSubstTermConcrete (t : Term) (v : Nat) (u : Term) :
    Deriv (.eq (.app substTermComb (.pair (numeral (codeTerm t)) (.pair (numeral v) u)))
      (codeTermWithSubst t v u)) :=
  dSubstTermOfRun (numeral (codeTerm t)) (numeral v) u (codeTermWithSubst t v u)
    (numeral (substTermSteps t))
    (dEqTrans (dCongApp subComb (dCongPair (.axRefl _) (dDoubleNumeral (codeTerm t))))
      (dLeNumeral (substTermSteps_le t)))
    (dSubstRunConcreteTerm t v u)

/-- Exact object-level formula substitution inside `T` for any concrete `A : Formula`, `v : Nat`,
and arbitrary term code `u : Term`. -/
public def dSubstFormConcrete (A : Formula) (v : Nat) (u : Term) :
    Deriv (.eq (.app substFormComb (.pair (numeral (codeFormula A)) (.pair (numeral v) u)))
      (codeFormWithSubst A v u)) :=
  dSubstFormOfRun (numeral (codeFormula A)) (numeral v) u (codeFormWithSubst A v u)
    (numeral (substFormSteps A))
    (dEqTrans (dCongApp subComb (dCongPair (.axRefl _) (dDoubleNumeral (codeFormula A))))
      (dLeNumeral (substFormSteps_le A)))
    (dSubstRunConcreteForm A v u)

/-- Substitution machine run for an encoded numeral `numComb · x` in `s (doubleComb x)` steps. -/
public def dSubstRunNum (x v u : Term) :
    Deriv (.eq (.app (iterComb substStepComb)
      (.pair (substInitState v u (subCmdTerm (.app numComb x))) (.succ (.app doubleComb x))))
      (substDoneState v u (.app numComb x))) := by
  let xV := Term.var 0
  let vV := Term.var 1
  let uV := Term.var 2
  let A : Formula :=
    .eq (.app (iterComb substStepComb)
      (.pair (substInitState vV uV (subCmdTerm (.app numComb xV)))
        (.succ (.app doubleComb xV))))
      (substDoneState vV uV (.app numComb xV))
  have hRunInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · exact dEqTrans3
        (dCongApp (iterComb substStepComb) (dCongPair
          (dCongSucc (dCongPair (.axRefl _) (dCongPair (dCongSucc (dCongPair
            (dCongSucc (dCongPair (.axRefl _) dNumZero)) (.axRefl .zero))) (.axRefl .zero))))
          (dCongSucc dDoubleZero)))
        (dSubstRunZero vV uV)
        (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axRefl .zero)
          (dCongSucc (dCongPair (dEqSymm dNumZero) (.axRefl .zero))))))
    · have hStepCtx : DerivCtx [A]
          (.eq (.app (iterComb substStepComb)
            (.pair (substInitState vV uV (subCmdTerm (codeTermSuccTerm (.app numComb xV))))
              (.succ (.succ (.succ (.app doubleComb xV))))))
            (substDoneState vV uV (codeTermSuccTerm (.app numComb xV)))) :=
        dSubstRunSuccCtx (.app numComb xV) (.app numComb xV) (.succ (.app doubleComb xV))
          vV uV .hyp0
      exact DerivCtx.eqTrans3
        (DerivCtx.congApp (iterComb substStepComb) (DerivCtx.congPair
          (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _) (DerivCtx.congPair
            (DerivCtx.congSucc (DerivCtx.congPair
              (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _) (.ofDeriv (dNumSucc xV))))
              (.eqRefl .zero)))
            (.eqRefl .zero))))
          (DerivCtx.congSucc (.ofDeriv (dDoubleSucc xV)))))
        hStepCtx
        (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _) (DerivCtx.congPair (.eqRefl .zero)
          (DerivCtx.congSucc (DerivCtx.congPair (DerivCtx.eqSymm (.ofDeriv (dNumSucc xV)))
            (.eqRefl .zero))))))
  exact hRunInd.subst3 x v u

/-- Bound `s (doubleComb x) ≤ doubleComb (numComb x)` inside `T`. -/
public def dSuccDoubleLeDoubleNum (x : Term) :
    Deriv (.eq (.app subComb (.pair (.succ (.app doubleComb x))
      (.app doubleComb (.app numComb x)))) .zero) := by
  let B : Formula :=
    .eq (.app subComb (.pair (.succ (.app doubleComb (.var 0)))
      (.app doubleComb (.app numComb (.var 0))))) .zero
  have hB : Deriv B := by
    refine dInd 0 ?_ ?_
    · have h0 : Deriv (.eq (.app numComb .zero) (.succ .zero)) :=
        dEqTrans dNumZero (dCongSucc (.axPairZeroZero))
      exact dEqTrans4
        (dCongApp subComb (dCongPair (dCongSucc dDoubleZero)
          (dEqTrans3 (dCongApp doubleComb h0) (dDoubleSucc .zero)
            (dCongSucc (dCongSucc dDoubleZero)))))
        (dSuccSubSucc .zero (.succ .zero)) (dZeroSub (.succ .zero)) (.axRefl .zero)
    · have hLe1 : Deriv (.eq (.app subComb (.pair (.succ (.app numComb (.var 0)))
          (.app numComb (.succ (.var 0))))) .zero) :=
        dEqTrans (dCongApp subComb (dCongPair (.axRefl _) (dNumSucc (.var 0))))
          (dSuccLeTagTerm 2 (.app numComb (.var 0)))
      have hDblEq : ∀ t : Term, Deriv (.eq (.app doubleComb t) (.app addComb (.pair t t))) := by
        intro t
        let D : Formula := .eq (.app doubleComb (.var 0)) (.app addComb (.pair (.var 0) (.var 0)))
        have hD : Deriv D := by
          refine dInd 0 ?_ ?_
          · exact dEqTrans dDoubleZero (dEqSymm (dAddZero .zero))
          · exact DerivCtx.eqTrans4 (.ofDeriv (dDoubleSucc (.var 0)))
              (DerivCtx.congSucc (DerivCtx.congSucc .hyp0))
              (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dSuccAdd (.var 0) (.var 0)))))
              (DerivCtx.eqSymm (.ofDeriv (dAddSucc (.succ (.var 0)) (.var 0))))
        exact hD.subst 0 t
      have hDblMono : Deriv (.eq (.app subComb (.pair
          (.app doubleComb (.succ (.app numComb (.var 0))))
          (.app doubleComb (.app numComb (.succ (.var 0)))))) .zero) := by
        have haa := hDblEq (.succ (.app numComb (.var 0)))
        have hbb := hDblEq (.app numComb (.succ (.var 0)))
        exact dEqTrans (dCongApp subComb (dCongPair haa hbb))
          (.mp (.mp (dLeTrans _ (.app addComb (.pair (.app numComb (.succ (.var 0)))
              (.succ (.app numComb (.var 0))))) _)
            (.mp (dLeAddRight _ _ _) hLe1))
            (.mp (dLeAddLeft _ _ _) hLe1))
      have hStepB : DerivCtx [B]
          (.eq (.app subComb (.pair (.succ (.app doubleComb (.succ (.var 0))))
            (.app doubleComb (.succ (.app numComb (.var 0)))))) .zero) :=
        DerivCtx.eqTrans4
          (DerivCtx.congApp subComb (DerivCtx.congPair
            (DerivCtx.congSucc (.ofDeriv (dDoubleSucc (.var 0))))
            (.ofDeriv (dDoubleSucc (.app numComb (.var 0))))))
          (.ofDeriv (dSuccSubSucc _ _)) (.ofDeriv (dSuccSubSucc _ _)) .hyp0
      exact .mp (.mp (.ofDeriv (dLeTrans _ _ _)) hStepB) (.ofDeriv hDblMono)
  exact hB.subst 0 x

/-- Dynamic invariance of encoded numerals under substitution:
`substTermComb ⟨numComb · x, ⟨v, u⟩⟩ = numComb · x` in `T`. -/
public def dSubstTermNum (x v u : Term) :
    Deriv (.eq (.app substTermComb (.pair (.app numComb x) (.pair v u))) (.app numComb x)) :=
  dSubstTermOfRun (.app numComb x) v u (.app numComb x) (.succ (.app doubleComb x))
    (dSuccDoubleLeDoubleNum x) (dSubstRunNum x v u)

private theorem evalTerm_codeTermWithSubst (t : Term) (v : Nat) (u : Term) :
    evalTerm (fun _ ↦ 0) (codeTermWithSubst t v (numeral (codeTerm u))) =
      codeTerm (t.subst v u) := by
  induction t with
  | zero =>
    simp only [codeTermWithSubst, evalTerm_codeTermZeroTerm, Term.subst_zero, codeTerm_zero,
      tagCode_eq]
  | var i =>
    by_cases hiv : i = v
    · subst hiv
      simp only [codeTermWithSubst, ↓reduceIte, evalTerm_numeral, Term.subst_var]
    · simp only [codeTermWithSubst, hiv, ↓reduceIte, evalTerm_codeTermVarTerm,
        evalTerm_numeral, Term.subst_var, codeTerm_var, tagCode_eq]
  | succ t ih =>
    simp only [codeTermWithSubst, evalTerm_codeTermSuccTerm, Term.subst_succ, codeTerm_succ,
      tagCode_eq, ih]
  | pair t₁ t₂ ih₁ ih₂ =>
    simp only [codeTermWithSubst, evalTerm_codeTermPairTerm, Term.subst_pair, codeTerm_pair,
      tagCode_eq, ih₁, ih₂]
  | app f t ih =>
    simp only [codeTermWithSubst, evalTerm_codeTermAppTerm, evalTerm_numeral, Term.subst_app,
      codeTerm_app, tagCode_eq, ih]

private theorem evalTerm_codeFormWithSubst (A : Formula) (v : Nat) (u : Term) :
    evalTerm (fun _ ↦ 0) (codeFormWithSubst A v (numeral (codeTerm u))) =
      codeFormula (A.subst v u) := by
  induction A with
  | eq t₁ t₂ =>
    simp only [codeFormWithSubst, evalTerm_codeFormEqTerm, Formula.subst_eq, codeFormula_eq,
      tagCode_eq, evalTerm_codeTermWithSubst]
  | neg A ih =>
    simp only [codeFormWithSubst, evalTerm_codeFormNegTerm, Formula.subst_neg, codeFormula_neg,
      tagCode_eq, ih]
  | imp A B ihA ihB =>
    simp only [codeFormWithSubst, evalTerm_codeFormImpTerm, Formula.subst_imp, codeFormula_imp,
      tagCode_eq, ihA, ihB]

/-- Meta-level exact evaluation of `substTermComb`. -/
@[simp]
public theorem evalFun_substTermComb (t : Term) (v : Nat) (u : Term) :
    evalFun substTermComb (cantorPair (codeTerm t) (cantorPair v (codeTerm u))) =
      codeTerm (t.subst v u) := by
  have h := (dSubstTermConcrete t v (numeral (codeTerm u))).sound (fun _ ↦ 0)
  simp only [evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_numeral,
    evalTerm_codeTermWithSubst] at h
  exact h

/-- Meta-level exact evaluation of `substFormComb`. -/
@[simp]
public theorem evalFun_substFormComb (A : Formula) (v : Nat) (u : Term) :
    evalFun substFormComb (cantorPair (codeFormula A) (cantorPair v (codeTerm u))) =
      codeFormula (A.subst v u) := by
  have h := (dSubstFormConcrete A v (numeral (codeTerm u))).sound (fun _ ↦ 0)
  simp only [evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_numeral,
    evalTerm_codeFormWithSubst] at h
  exact h

end Papers.arxiv_2606_12462
