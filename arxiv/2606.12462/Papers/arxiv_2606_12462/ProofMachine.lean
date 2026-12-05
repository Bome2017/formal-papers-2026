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

public import Papers.arxiv_2606_12462.AxiomChecker

/-!
# Strict Tree-Stack Proof-Checker Machine for Basic Recursive Arithmetic `T`

This module defines the object-level proof commands (`pCmdAxTerm`, `pCmdSeqTerm`, `pCmdMPTerm`,
`pCmdSubstTerm`, `pCmdIndTerm`), the strict single-step proof checker `stepProofComb`, its stack
framing combinator `proofFrameComb`, the proof runner `runProofComb`, the verifier `thComb`
(`\thmT`), the open consistency formula `conFormula` (`\Con_T`), and the multi-step strict
stack-framing theorem `dRunProofFrame`.
-/

namespace Papers.arxiv_2606_12462

public section

/-! ### Section 1: Proof-Tree Commands and Strict Proof-Checker Machine -/

/-- Object-level axiom command (tag 0). -/
@[expose] public def pCmdAxTerm (spec : Term) : Term := tagTerm 0 spec
/-- Sequence command (tag 1): evaluate `p₁`, then `p₂`. -/
@[expose] public def pCmdSeqTerm (p₁ p₂ : Term) : Term := tagTerm 1 (p₁.pair p₂)
/-- Modus ponens command (tag 2): check `cA` and `cA ⊃ cB` in `proved`, push `cB`. -/
@[expose] public def pCmdMPTerm (cA cB : Term) : Term := tagTerm 2 (cA.pair cB)
/-- Substitution command (tag 3): check `cA` in `proved` and `isTerm ct`, push `cA[v:=ct]`. -/
@[expose] public def pCmdSubstTerm (cA v ct : Term) : Term := tagTerm 3 (cA.pair (v.pair ct))
/-- Induction command (tag 4): check `cA[v:=O]` and `cA ⊃ cA[v:=s v]` in `proved`, push `cA`. -/
@[expose] public def pCmdIndTerm (cA v : Term) : Term := tagTerm 4 (cA.pair v)

@[simp] public theorem pCmdAxTerm_subst (s : Term) (v : Nat) (u : Term) :
    (pCmdAxTerm s).subst v u = pCmdAxTerm (s.subst v u) := tagTerm_subst 0 s v u
@[simp] public theorem pCmdAxTerm_subst2 (s u₀ u₁ : Term) :
    (pCmdAxTerm s).subst2 u₀ u₁ = pCmdAxTerm (s.subst2 u₀ u₁) := tagTerm_subst2 0 s u₀ u₁
@[simp] public theorem pCmdAxTerm_subst3 (s u₀ u₁ u₂ : Term) :
    (pCmdAxTerm s).subst3 u₀ u₁ u₂ = pCmdAxTerm (s.subst3 u₀ u₁ u₂) := tagTerm_subst3 0 s u₀ u₁ u₂
@[simp] public theorem pCmdSeqTerm_subst (p₁ p₂ : Term) (v : Nat) (u : Term) :
    (pCmdSeqTerm p₁ p₂).subst v u = pCmdSeqTerm (p₁.subst v u) (p₂.subst v u) :=
  tagTerm_subst 1 (.pair p₁ p₂) v u
@[simp] public theorem pCmdSeqTerm_subst2 (p₁ p₂ u₀ u₁ : Term) :
    (pCmdSeqTerm p₁ p₂).subst2 u₀ u₁ = pCmdSeqTerm (p₁.subst2 u₀ u₁) (p₂.subst2 u₀ u₁) :=
  tagTerm_subst2 1 (.pair p₁ p₂) u₀ u₁
@[simp] public theorem pCmdSeqTerm_subst3 (p₁ p₂ u₀ u₁ u₂ : Term) :
    (pCmdSeqTerm p₁ p₂).subst3 u₀ u₁ u₂ =
      pCmdSeqTerm (p₁.subst3 u₀ u₁ u₂) (p₂.subst3 u₀ u₁ u₂) :=
  tagTerm_subst3 1 (.pair p₁ p₂) u₀ u₁ u₂
@[simp] public theorem pCmdMPTerm_subst (cA cB : Term) (v : Nat) (u : Term) :
    (pCmdMPTerm cA cB).subst v u = pCmdMPTerm (cA.subst v u) (cB.subst v u) :=
  tagTerm_subst 2 (.pair cA cB) v u
@[simp] public theorem pCmdMPTerm_subst2 (cA cB u₀ u₁ : Term) :
    (pCmdMPTerm cA cB).subst2 u₀ u₁ = pCmdMPTerm (cA.subst2 u₀ u₁) (cB.subst2 u₀ u₁) :=
  tagTerm_subst2 2 (.pair cA cB) u₀ u₁
@[simp] public theorem pCmdMPTerm_subst3 (cA cB u₀ u₁ u₂ : Term) :
    (pCmdMPTerm cA cB).subst3 u₀ u₁ u₂ =
      pCmdMPTerm (cA.subst3 u₀ u₁ u₂) (cB.subst3 u₀ u₁ u₂) :=
  tagTerm_subst3 2 (.pair cA cB) u₀ u₁ u₂
@[simp] public theorem pCmdSubstTerm_subst (cA x ct : Term) (v : Nat) (u : Term) :
    (pCmdSubstTerm cA x ct).subst v u =
      pCmdSubstTerm (cA.subst v u) (x.subst v u) (ct.subst v u) :=
  tagTerm_subst 3 (.pair cA (.pair x ct)) v u
@[simp] public theorem pCmdSubstTerm_subst2 (cA x ct u₀ u₁ : Term) :
    (pCmdSubstTerm cA x ct).subst2 u₀ u₁ =
      pCmdSubstTerm (cA.subst2 u₀ u₁) (x.subst2 u₀ u₁) (ct.subst2 u₀ u₁) :=
  tagTerm_subst2 3 (.pair cA (.pair x ct)) u₀ u₁
@[simp] public theorem pCmdSubstTerm_subst3 (cA x ct u₀ u₁ u₂ : Term) :
    (pCmdSubstTerm cA x ct).subst3 u₀ u₁ u₂ =
      pCmdSubstTerm (cA.subst3 u₀ u₁ u₂) (x.subst3 u₀ u₁ u₂) (ct.subst3 u₀ u₁ u₂) :=
  tagTerm_subst3 3 (.pair cA (.pair x ct)) u₀ u₁ u₂
@[simp] public theorem pCmdIndTerm_subst (cA x : Term) (v : Nat) (u : Term) :
    (pCmdIndTerm cA x).subst v u = pCmdIndTerm (cA.subst v u) (x.subst v u) :=
  tagTerm_subst 4 (.pair cA x) v u
@[simp] public theorem pCmdIndTerm_subst2 (cA x u₀ u₁ : Term) :
    (pCmdIndTerm cA x).subst2 u₀ u₁ = pCmdIndTerm (cA.subst2 u₀ u₁) (x.subst2 u₀ u₁) :=
  tagTerm_subst2 4 (.pair cA x) u₀ u₁
@[simp] public theorem pCmdIndTerm_subst3 (cA x u₀ u₁ u₂ : Term) :
    (pCmdIndTerm cA x).subst3 u₀ u₁ u₂ =
      pCmdIndTerm (cA.subst3 u₀ u₁ u₂) (x.subst3 u₀ u₁ u₂) :=
  tagTerm_subst3 4 (.pair cA x) u₀ u₁ u₂

/-- Meta-level axiom command code. -/
public def pCmdAxCode (spec : Nat) : Nat := tagCode 0 spec
/-- Meta-level sequence command code. -/
public def pCmdSeqCode (p₁ p₂ : Nat) : Nat := tagCode 1 (cantorPair p₁ p₂)
/-- Meta-level modus ponens command code. -/
public def pCmdMPCode (cA cB : Nat) : Nat := tagCode 2 (cantorPair cA cB)
/-- Meta-level substitution command code. -/
public def pCmdSubstCode (cA v ct : Nat) : Nat := tagCode 3 (cantorPair cA (cantorPair v ct))
/-- Meta-level induction command code. -/
public def pCmdIndCode (cA v : Nat) : Nat := tagCode 4 (cantorPair cA v)

private def proofCmdDispatchTerm (tag args w p : Term) : Term :=
  let axRes := Term.app axComb args
  let b0 := Term.app ifZeroComb (.pair (.pair .zero
    (.succ (.pair w (consTerm axRes p)))) axRes)
  let b1 := Term.succ (.pair (consTerm (.app .left args) (consTerm (.app .right args) w)) p)
  let mpA := Term.app .left args
  let mpB := Term.app .right args
  let mpCond := Term.app andComb (.pair (.app memComb (.pair mpA p))
    (.app memComb (.pair (codeFormImpTerm mpA mpB) p)))
  let b2 := Term.app ifZeroComb (.pair (.pair (.succ (.pair w (consTerm mpB p))) .zero) mpCond)
  let suA := Term.app .left args
  let suV := Term.app .left (.app .right args)
  let suT := Term.app .right (.app .right args)
  let suCond := Term.app andComb (.pair (.app memComb (.pair suA p)) (.app isTermComb suT))
  let suRes := Term.app substFormComb (.pair suA (.pair suV suT))
  let b3 := Term.app ifZeroComb (.pair (.pair (.succ (.pair w (consTerm suRes p))) .zero) suCond)
  let inA := Term.app .left args
  let inV := Term.app .right args
  let inBase := Term.app substFormComb (.pair inA (.pair inV codeTermZeroTerm))
  let inStep := codeFormImpTerm inA (.app substFormComb
    (.pair inA (.pair inV (codeTermSuccTerm (codeTermVarTerm inV)))))
  let inCond := Term.app andComb (.pair (.app memComb (.pair inBase p))
    (.app memComb (.pair inStep p)))
  let b4 := Term.app ifZeroComb (.pair (.pair (.succ (.pair w (consTerm inA p))) .zero) inCond)
  Term.app ifZeroComb (.pair (.pair b0
    (.app ifZeroComb (.pair (.pair b1
      (.app ifZeroComb (.pair (.pair b2
        (.app ifZeroComb (.pair (.pair b3
          (.app ifZeroComb (.pair (.pair b4 .zero) (.app eq0Comb (.pair tag (numeral 4))))))
          (.app eq0Comb (.pair tag (numeral 3))))))
        (.app eq0Comb (.pair tag (numeral 2))))))
      (.app eq0Comb (.pair tag (numeral 1))))))
    tag)

private def proofCmdStepBody : Term :=
  let cb := Term.app predComb (.var 0)
  Term.app ifZeroComb (.pair (.pair .zero
    (proofCmdDispatchTerm (.app .left cb) (.app .right cb) (.var 1) (.var 2))) (.var 0))

/-- Execute one proof command `cmd` against `(wRest, proved)`, returning `O` on error. -/
public def proofCmdStepComb : Fun :=
  abstract3 proofCmdStepBody

/-- Strict single-step proof checker: `O ↦ O`, `s ⟨O, p⟩ ↦ O`,
`s ⟨s ⟨cmd, w⟩, p⟩ ↦ proofCmdStepComb ⟨cmd, ⟨w, p⟩⟩`. -/
public def stepProofComb : Fun :=
  let st := Term.var 0
  let body := Term.app predComb st
  let work := Term.app .left body
  let proved := Term.app .right body
  let wb := Term.app predComb work
  abstract (.app ifZeroComb (.pair (.pair .zero
    (.app ifZeroComb (.pair (.pair .zero
      (.app proofCmdStepComb (.pair (.app .left wb) (.pair (.app .right wb) proved))))
      work)))
    st))

/-- Frame operator on proof-checker states: appends `wCtx` to the work stack and `pCtx` to the
proved-formula list while preserving `O`. -/
public def proofFrameComb : Fun :=
  let st := Term.var 0
  let wCtx := Term.var 1
  let pCtx := Term.var 2
  let body := Term.app predComb st
  abstract3 (.app ifZeroComb (.pair (.pair .zero
    (.succ (.pair (.app appendComb (.pair (.app .left body) wCtx))
      (.app appendComb (.pair (.app .right body) pCtx)))))
    st))

/-- Run a coded derivation `d = ⟨steps, tree⟩` from initial state `s ⟨[tree], []⟩`. -/
public def runProofComb : Fun :=
  abstract (.app (iterComb stepProofComb)
    (.pair (.succ (.pair (consTerm (.app .right (.var 0)) .zero) .zero))
      (.app .left (.var 0))))

/-- Object-level proof verifier `\thmT`: returns the head proved formula code when `runProofComb d`
terminates in a non-error state with empty work stack, and `O` otherwise. -/
public def thComb : Fun :=
  let st := Term.app runProofComb (.var 0)
  let body := Term.app predComb st
  abstract (.app ifZeroComb (.pair (.pair .zero
    (.app ifZeroComb (.pair (.pair (.app headComb (.app .right body)) .zero)
      (.app .left body))))
    st))

/-- Open consistency formula `\Con_T ≡ ¬ (thComb · x₀ = code (O = s O))`. -/
@[expose]
public def conFormula : Formula :=
  .neg (.eq (.app thComb (.var 0)) (numeral (codeFormula falseFormula)))

/-! ### Section 2: Unfolding and Strict Stack-Framing Laws -/

private theorem eval_numeral_subst3 (n : Nat) (t₀ t₁ t₂ : Term) :
    (numeral n).subst3 t₀ t₁ t₂ = numeral n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Term.succ ih

/-- `proofFrameComb ⟨O, ⟨wCtx, pCtx⟩⟩ = O` in `T`. -/
public def dProofFrameZero (wCtx pCtx : Term) :
    Deriv (.eq (.app proofFrameComb (.pair .zero (.pair wCtx pCtx))) .zero) := by
  have h := dAbstract3 (Term.app ifZeroComb (.pair (.pair .zero
    (.succ (.pair (.app appendComb (.pair (.app .left (.app predComb (.var 0))) (.var 1)))
      (.app appendComb (.pair (.app .right (.app predComb (.var 0))) (.var 2))))))
    (.var 0))) rfl .zero wCtx pCtx
  exact dEqTrans h (dIfZeroZero _ _)

/-- `proofFrameComb ⟨s ⟨w, p⟩, ⟨wCtx, pCtx⟩⟩ = s ⟨append w wCtx, append p pCtx⟩` in `T`. -/
public def dProofFrameSucc (w p wCtx pCtx : Term) :
    Deriv (.eq (.app proofFrameComb (.pair (.succ (.pair w p)) (.pair wCtx pCtx)))
      (.succ (.pair (.app appendComb (.pair w wCtx)) (.app appendComb (.pair p pCtx))))) := by
  have h := dAbstract3 (Term.app ifZeroComb (.pair (.pair .zero
    (.succ (.pair (.app appendComb (.pair (.app .left (.app predComb (.var 0))) (.var 1)))
      (.app appendComb (.pair (.app .right (.app predComb (.var 0))) (.var 2))))))
    (.var 0))) rfl (.succ (.pair w p)) wCtx pCtx
  have hPred := dPredSucc (.pair w p)
  exact dEqTrans3 h (dIfZeroSucc _ _ _)
    (dCongSucc (dCongPair
      (dCongApp appendComb (dCongPair (dEqTrans (dCongApp .left hPred) (.axLeftPair w p))
        (.axRefl wCtx)))
      (dCongApp appendComb (dCongPair (dEqTrans (dCongApp .right hPred) (.axRightPair w p))
        (.axRefl pCtx)))))

/-- `stepProofComb · O = O` in `T`. -/
public def dStepProofErr : Deriv (.eq (.app stepProofComb .zero) .zero) := by
  have h := dAbstract (Term.app ifZeroComb (.pair (.pair .zero
    (.app ifZeroComb (.pair (.pair .zero
      (.app proofCmdStepComb (.pair
        (.app .left (.app predComb (.app .left (.app predComb (.var 0)))))
        (.pair (.app .right (.app predComb (.app .left (.app predComb (.var 0)))))
          (.app .right (.app predComb (.var 0)))))))
      (.app .left (.app predComb (.var 0))))))
    (.var 0))) rfl .zero
  exact dEqTrans h (dIfZeroZero _ _)

/-- `stepProofComb · (s ⟨O, p⟩) = O` in `T`. -/
public def dStepProofEmpty (p : Term) :
    Deriv (.eq (.app stepProofComb (.succ (.pair .zero p))) .zero) := by
  have h := dAbstract (Term.app ifZeroComb (.pair (.pair .zero
    (.app ifZeroComb (.pair (.pair .zero
      (.app proofCmdStepComb (.pair
        (.app .left (.app predComb (.app .left (.app predComb (.var 0)))))
        (.pair (.app .right (.app predComb (.app .left (.app predComb (.var 0)))))
          (.app .right (.app predComb (.var 0)))))))
      (.app .left (.app predComb (.var 0))))))
    (.var 0))) rfl (.succ (.pair .zero p))
  have hWork : Deriv (.eq (.app .left (.app predComb (.succ (.pair .zero p)))) .zero) :=
    dEqTrans (dCongApp .left (dPredSucc (.pair .zero p))) (.axLeftPair .zero p)
  exact dEqTrans4 h (dIfZeroSucc _ _ _)
    (dCongApp ifZeroComb (dCongPair (.axRefl _) hWork)) (dIfZeroZero _ _)

/-- `stepProofComb · (s ⟨cons cmd w, p⟩) = proofCmdStepComb ⟨cmd, ⟨w, p⟩⟩` in `T`. -/
public def dStepProofCons (cmd w p : Term) :
    Deriv (.eq (.app stepProofComb (.succ (.pair (consTerm cmd w) p)))
      (.app proofCmdStepComb (.pair cmd (.pair w p)))) := by
  have h := dAbstract (Term.app ifZeroComb (.pair (.pair .zero
    (.app ifZeroComb (.pair (.pair .zero
      (.app proofCmdStepComb (.pair
        (.app .left (.app predComb (.app .left (.app predComb (.var 0)))))
        (.pair (.app .right (.app predComb (.app .left (.app predComb (.var 0)))))
          (.app .right (.app predComb (.var 0)))))))
      (.app .left (.app predComb (.var 0))))))
    (.var 0))) rfl (.succ (.pair (consTerm cmd w) p))
  have hBody := dPredSucc (.pair (consTerm cmd w) p)
  have hWork : Deriv (.eq (.app .left (.app predComb (.succ (.pair (consTerm cmd w) p))))
      (consTerm cmd w)) :=
    dEqTrans (dCongApp .left hBody) (.axLeftPair (consTerm cmd w) p)
  have hProv : Deriv (.eq (.app .right (.app predComb (.succ (.pair (consTerm cmd w) p)))) p) :=
    dEqTrans (dCongApp .right hBody) (.axRightPair (consTerm cmd w) p)
  have hWb : Deriv (.eq (.app predComb (.app .left (.app predComb
      (.succ (.pair (consTerm cmd w) p)))))
      (.pair cmd w)) :=
    dEqTrans (dCongApp predComb hWork) (dPredSucc (.pair cmd w))
  exact dEqTrans4 h (dIfZeroSucc _ _ _)
    (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _) hWork)) (dIfZeroSucc _ _ _))
    (dCongApp proofCmdStepComb (dCongPair
      (dEqTrans (dCongApp .left hWb) (.axLeftPair cmd w))
      (dCongPair (dEqTrans (dCongApp .right hWb) (.axRightPair cmd w)) hProv)))

/-- `proofCmdStepComb ⟨O, ⟨w, p⟩⟩ = O` in `T`. -/
public def dProofCmdZero (w p : Term) :
    Deriv (.eq (.app proofCmdStepComb (.pair .zero (.pair w p))) .zero) := by
  have h := dAbstract3 proofCmdStepBody rfl .zero w p
  change Deriv (.eq (.app proofCmdStepComb (.pair .zero (.pair w p))) _) at h
  simp only [proofCmdStepBody, proofCmdDispatchTerm, codeFormImpTerm_subst3,
    codeTermZeroTerm_subst3, codeTermSuccTerm_subst3, codeTermVarTerm_subst3, consTerm_subst3,
      Term.subst3_zero, Term.subst3_var0, Term.subst3_var1, Term.subst3_var2, Term.subst3_succ,
        Term.subst3_pair, Term.subst3_app, eval_numeral_subst3] at h
  exact dEqTrans h (dIfZeroZero _ _)

private def dProofCmdDispatchCong {t₁ t₂ a₁ a₂ : Term} (w p : Term)
    (ht : Deriv (.eq t₁ t₂)) (ha : Deriv (.eq a₁ a₂)) :
    Deriv (.eq (proofCmdDispatchTerm t₁ a₁ w p) (proofCmdDispatchTerm t₂ a₂ w p)) := by
  have hL := dCongApp .left ha
  have hR := dCongApp .right ha
  have hLR := dCongApp .left hR
  have hRR := dCongApp .right hR
  have hb0 := dCongApp ifZeroComb (dCongPair (dCongPair (.axRefl .zero)
    (dCongSucc (dCongPair (.axRefl w) (dCongSucc (dCongPair (dCongApp axComb ha) (.axRefl p))))))
    (dCongApp axComb ha))
  have hb1 := dCongSucc (dCongPair (dCongSucc (dCongPair hL
    (dCongSucc (dCongPair hR (.axRefl w))))) (.axRefl p))
  have hb2 := dCongApp ifZeroComb (dCongPair (dCongPair
    (dCongSucc (dCongPair (.axRefl w) (dCongSucc (dCongPair hR (.axRefl p))))) (.axRefl .zero))
    (dCongApp andComb (dCongPair (dCongApp memComb (dCongPair hL (.axRefl p)))
      (dCongApp memComb (dCongPair (dCongSucc (dCongPair (.axRefl (numeral 4)) (dCongPair hL hR)))
        (.axRefl p))))))
  have hb3 := dCongApp ifZeroComb (dCongPair (dCongPair
    (dCongSucc (dCongPair (.axRefl w) (dCongSucc (dCongPair
      (dCongApp substFormComb (dCongPair hL (dCongPair hLR hRR))) (.axRefl p))))) (.axRefl .zero))
    (dCongApp andComb (dCongPair (dCongApp memComb (dCongPair hL (.axRefl p)))
      (dCongApp isTermComb hRR))))
  have hInBase := dCongApp substFormComb (dCongPair hL (dCongPair hR (.axRefl codeTermZeroTerm)))
  have hInStep := dCongSucc (dCongPair (.axRefl (numeral 4)) (dCongPair hL
    (dCongApp substFormComb (dCongPair hL (dCongPair hR
      (dCongSucc (dCongPair (.axRefl (numeral 2))
        (dCongSucc (dCongPair (.axRefl (numeral 1)) hR)))))))))
  have hb4 := dCongApp ifZeroComb (dCongPair (dCongPair
    (dCongSucc (dCongPair (.axRefl w) (dCongSucc (dCongPair hL (.axRefl p))))) (.axRefl .zero))
    (dCongApp andComb (dCongPair (dCongApp memComb (dCongPair hInBase (.axRefl p)))
      (dCongApp memComb (dCongPair hInStep (.axRefl p))))))
  exact dCongApp ifZeroComb (dCongPair (dCongPair hb0
    (dCongApp ifZeroComb (dCongPair (dCongPair hb1
      (dCongApp ifZeroComb (dCongPair (dCongPair hb2
        (dCongApp ifZeroComb (dCongPair (dCongPair hb3
          (dCongApp ifZeroComb (dCongPair (dCongPair hb4 (.axRefl .zero))
            (dCongApp eq0Comb (dCongPair ht (.axRefl (numeral 4)))))))
          (dCongApp eq0Comb (dCongPair ht (.axRefl (numeral 3)))))))
        (dCongApp eq0Comb (dCongPair ht (.axRefl (numeral 2)))))))
      (dCongApp eq0Comb (dCongPair ht (.axRefl (numeral 1)))))))
    ht)

/-- Unfolding `proofCmdStepComb` on a tagged command `s ⟨tag, args⟩` in `T`. -/
public def dProofCmdTag (tag args w p : Term) :
    Deriv (.eq (.app proofCmdStepComb (.pair (.succ (.pair tag args)) (.pair w p)))
      (let axRes := Term.app axComb args
       let b0 := Term.app ifZeroComb (.pair (.pair .zero
         (.succ (.pair w (consTerm axRes p)))) axRes)
       let b1 := Term.succ (.pair (consTerm (.app .left args) (consTerm (.app .right args) w)) p)
       let mpA := Term.app .left args
       let mpB := Term.app .right args
       let mpCond := Term.app andComb (.pair (.app memComb (.pair mpA p))
         (.app memComb (.pair (codeFormImpTerm mpA mpB) p)))
       let b2 := Term.app ifZeroComb (.pair (.pair (.succ (.pair w (consTerm mpB p))) .zero)
         mpCond)
       let suA := Term.app .left args
       let suV := Term.app .left (.app .right args)
       let suT := Term.app .right (.app .right args)
       let suCond := Term.app andComb (.pair (.app memComb (.pair suA p))
         (.app isTermComb suT))
       let suRes := Term.app substFormComb (.pair suA (.pair suV suT))
       let b3 := Term.app ifZeroComb (.pair (.pair (.succ (.pair w (consTerm suRes p))) .zero)
         suCond)
       let inA := Term.app .left args
       let inV := Term.app .right args
       let inBase := Term.app substFormComb (.pair inA (.pair inV codeTermZeroTerm))
       let inStep := codeFormImpTerm inA (.app substFormComb
         (.pair inA (.pair inV (codeTermSuccTerm (codeTermVarTerm inV)))))
       let inCond := Term.app andComb (.pair (.app memComb (.pair inBase p))
         (.app memComb (.pair inStep p)))
       let b4 := Term.app ifZeroComb (.pair (.pair (.succ (.pair w (consTerm inA p))) .zero)
         inCond)
       Term.app ifZeroComb (.pair (.pair b0
         (.app ifZeroComb (.pair (.pair b1
           (.app ifZeroComb (.pair (.pair b2
             (.app ifZeroComb (.pair (.pair b3
               (.app ifZeroComb (.pair (.pair b4 .zero) (.app eq0Comb (.pair tag (numeral 4))))))
               (.app eq0Comb (.pair tag (numeral 3))))))
             (.app eq0Comb (.pair tag (numeral 2))))))
           (.app eq0Comb (.pair tag (numeral 1))))))
         tag))) := by
  have h := dAbstract3 proofCmdStepBody rfl (.succ (.pair tag args)) w p
  change Deriv (.eq (.app proofCmdStepComb (.pair (.succ (.pair tag args)) (.pair w p))) _) at h
  have hCb := dPredSucc (.pair tag args)
  have hTag : Deriv (.eq (.app .left (.app predComb (.succ (.pair tag args)))) tag) :=
    dEqTrans (dCongApp .left hCb) (.axLeftPair tag args)
  have hArgs : Deriv (.eq (.app .right (.app predComb (.succ (.pair tag args)))) args) :=
    dEqTrans (dCongApp .right hCb) (.axRightPair tag args)
  have h1 := dEqTrans h (dIfZeroSucc _ _ _)
  simp only [proofCmdDispatchTerm, codeFormImpTerm_subst3, codeTermZeroTerm_subst3,
    codeTermSuccTerm_subst3, codeTermVarTerm_subst3, consTerm_subst3, Term.subst3_zero,
      Term.subst3_var0, Term.subst3_var1, Term.subst3_var2, Term.subst3_succ, Term.subst3_pair,
        Term.subst3_app, eval_numeral_subst3] at h1
  exact dEqTrans h1 (dProofCmdDispatchCong w p hTag hArgs)

/-- Axiom command reduction in `T`. -/
public def dProofCmdAx (spec w p : Term) :
    Deriv (.imp (.neg (.eq (.app axComb spec) .zero))
      (.eq (.app proofCmdStepComb (.pair (pCmdAxTerm spec) (.pair w p)))
        (.succ (.pair w (consTerm (.app axComb spec) p))))) :=
  (DerivCtx.eqTrans3
    (.ofDeriv (dProofCmdTag .zero spec w p))
    (.ofDeriv (dIfZeroZero _ _))
    (.mp (.ofDeriv (dIfZeroNeZero .zero _ (.app axComb spec))) .hyp0)).deduct.toDeriv

/-- Sequence command reduction in `T`. -/
public def dProofCmdSeq (p₁ p₂ w p : Term) :
    Deriv (.eq (.app proofCmdStepComb (.pair (pCmdSeqTerm p₁ p₂) (.pair w p)))
      (.succ (.pair (consTerm p₁ (consTerm p₂ w)) p))) :=
  dEqTrans4
    (dProofCmdTag (numeral 1) (.pair p₁ p₂) w p)
    (dIfZeroSucc _ _ .zero)
    (dIfEqTrue (.axRefl (numeral 1)) _ _)
    (dCongSucc (dCongPair (dCongSucc (dCongPair (.axLeftPair p₁ p₂)
      (dCongSucc (dCongPair (.axRightPair p₁ p₂) (.axRefl w))))) (.axRefl p)))

/-- Modus ponens command reduction in `T`. -/
public def dProofCmdMP (cA cB w p : Term) :
    Deriv (.imp (.eq (.app memComb (.pair cA p)) .zero)
      (.imp (.eq (.app memComb (.pair (codeFormImpTerm cA cB) p)) .zero)
        (.eq (.app proofCmdStepComb (.pair (pCmdMPTerm cA cB) (.pair w p)))
          (.succ (.pair w (consTerm cB p)))))) := by
  let Γ : List Formula :=
    [.eq (.app memComb (.pair (codeFormImpTerm cA cB) p)) .zero,
     .eq (.app memComb (.pair cA p)) .zero]
  have hTag := dEqTrans4 (dProofCmdTag (numeral 2) (.pair cA cB) w p)
    (dIfZeroSucc _ _ (numeral 1))
    (dIfEqFalse (dNumeralNe (by decide)) _ _)
    (dIfEqTrue (.axRefl (numeral 2)) _ _)
  have hCond : DerivCtx Γ
      (.eq (.app andComb (.pair (.app memComb (.pair (.app .left (.pair cA cB)) p))
        (.app memComb (.pair (codeFormImpTerm (.app .left (.pair cA cB))
          (.app .right (.pair cA cB))) p)))) .zero) :=
    .mp (.mp (.ofDeriv (dAndIntro _ _))
      (DerivCtx.eqTrans (DerivCtx.congApp memComb
        (DerivCtx.congPair (.ofDeriv (.axLeftPair cA cB)) (.eqRefl p))) .hyp1))
      (DerivCtx.eqTrans (DerivCtx.congApp memComb
        (DerivCtx.congPair (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _)
          (DerivCtx.congPair (.ofDeriv (.axLeftPair cA cB)) (.ofDeriv (.axRightPair cA cB)))))
          (.eqRefl p))) .hyp0)
  exact (DerivCtx.eqTrans4 (.ofDeriv hTag)
    (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hCond))
    (.ofDeriv (dIfZeroZero _ _))
    (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl w)
      (DerivCtx.congSucc (DerivCtx.congPair (.ofDeriv (.axRightPair cA cB))
        (.eqRefl p)))))).deduct.deduct.toDeriv

/-- Substitution command reduction in `T`. -/
public def dProofCmdSubst (cA v ct w p : Term) :
    Deriv (.imp (.eq (.app memComb (.pair cA p)) .zero)
      (.imp (.eq (.app isTermComb ct) .zero)
        (.eq (.app proofCmdStepComb (.pair (pCmdSubstTerm cA v ct) (.pair w p)))
          (.succ (.pair w (consTerm (.app substFormComb (.pair cA (.pair v ct))) p)))))) := by
  let args := Term.pair cA (.pair v ct)
  let Γ : List Formula :=
    [.eq (.app isTermComb ct) .zero, .eq (.app memComb (.pair cA p)) .zero]
  have hA : Deriv (.eq (.app .left args) cA) := .axLeftPair cA (.pair v ct)
  have hR : Deriv (.eq (.app .right args) (.pair v ct)) := .axRightPair cA (.pair v ct)
  have hV : Deriv (.eq (.app .left (.app .right args)) v) :=
    dEqTrans (dCongApp .left hR) (.axLeftPair v ct)
  have hT : Deriv (.eq (.app .right (.app .right args)) ct) :=
    dEqTrans (dCongApp .right hR) (.axRightPair v ct)
  have hTag := dEqTrans4 (dProofCmdTag (numeral 3) args w p)
    (dIfZeroSucc _ _ (numeral 2))
    (dIfEqFalse (dNumeralNe (by decide)) _ _)
    (dEqTrans (dIfEqFalse (dNumeralNe (by decide)) _ _) (dIfEqTrue (.axRefl (numeral 3)) _ _))
  have hCond : DerivCtx Γ
      (.eq (.app andComb (.pair (.app memComb (.pair (.app .left args) p))
        (.app isTermComb (.app .right (.app .right args))))) .zero) :=
    .mp (.mp (.ofDeriv (dAndIntro _ _))
      (DerivCtx.eqTrans (DerivCtx.congApp memComb
        (DerivCtx.congPair (.ofDeriv hA) (.eqRefl p))) .hyp1))
      (DerivCtx.eqTrans (DerivCtx.congApp isTermComb (.ofDeriv hT)) .hyp0)
  exact (DerivCtx.eqTrans4 (.ofDeriv hTag)
    (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hCond))
    (.ofDeriv (dIfZeroZero _ _))
    (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl w)
      (DerivCtx.congSucc (DerivCtx.congPair
        (DerivCtx.congApp substFormComb (DerivCtx.congPair (.ofDeriv hA)
          (DerivCtx.congPair (.ofDeriv hV) (.ofDeriv hT))))
        (.eqRefl p)))))).deduct.deduct.toDeriv

/-- Induction command reduction in `T`. -/
public def dProofCmdInd (cA v w p : Term) :
    Deriv (.imp
      (.eq (.app memComb (.pair (.app substFormComb (.pair cA (.pair v codeTermZeroTerm))) p))
        .zero)
      (.imp
        (.eq (.app memComb (.pair (codeFormImpTerm cA (.app substFormComb
          (.pair cA (.pair v (codeTermSuccTerm (codeTermVarTerm v)))))) p)) .zero)
        (.eq (.app proofCmdStepComb (.pair (pCmdIndTerm cA v) (.pair w p)))
          (.succ (.pair w (consTerm cA p)))))) := by
  let args := Term.pair cA v
  let cBase := Term.app substFormComb (.pair cA (.pair v codeTermZeroTerm))
  let cStep := codeFormImpTerm cA (.app substFormComb
    (.pair cA (.pair v (codeTermSuccTerm (codeTermVarTerm v)))))
  let Γ : List Formula :=
    [.eq (.app memComb (.pair cStep p)) .zero, .eq (.app memComb (.pair cBase p)) .zero]
  have hA : Deriv (.eq (.app .left args) cA) := .axLeftPair cA v
  have hV : Deriv (.eq (.app .right args) v) := .axRightPair cA v
  have hTag := dEqTrans4 (dProofCmdTag (numeral 4) args w p)
    (dIfZeroSucc _ _ (numeral 3))
    (dIfEqFalse (dNumeralNe (by decide)) _ _)
    (dEqTrans3 (dIfEqFalse (dNumeralNe (by decide)) _ _)
      (dIfEqFalse (dNumeralNe (by decide)) _ _) (dIfEqTrue (.axRefl (numeral 4)) _ _))
  have hBaseEq : Deriv (.eq (.app substFormComb
      (.pair (.app .left args) (.pair (.app .right args) codeTermZeroTerm))) cBase) :=
    dCongApp substFormComb (dCongPair hA (dCongPair hV (.axRefl _)))
  have hStepEq : Deriv (.eq (codeFormImpTerm (.app .left args) (.app substFormComb
      (.pair (.app .left args) (.pair (.app .right args)
        (codeTermSuccTerm (codeTermVarTerm (.app .right args))))))) cStep) :=
    dCongSucc (dCongPair (.axRefl _) (dCongPair hA
      (dCongApp substFormComb (dCongPair hA (dCongPair hV
        (dCongSucc (dCongPair (.axRefl _) (dCongSucc (dCongPair (.axRefl _) hV)))))))))
  have hCond : DerivCtx Γ (.eq (.app andComb
      (.pair (.app memComb (.pair (.app substFormComb
        (.pair (.app .left args) (.pair (.app .right args) codeTermZeroTerm))) p))
      (.app memComb (.pair (codeFormImpTerm (.app .left args) (.app substFormComb
        (.pair (.app .left args) (.pair (.app .right args)
          (codeTermSuccTerm (codeTermVarTerm (.app .right args))))))) p)))) .zero) :=
    .mp (.mp (.ofDeriv (dAndIntro _ _))
      (DerivCtx.eqTrans (DerivCtx.congApp memComb
        (DerivCtx.congPair (.ofDeriv hBaseEq) (.eqRefl p))) .hyp1))
      (DerivCtx.eqTrans (DerivCtx.congApp memComb
        (DerivCtx.congPair (.ofDeriv hStepEq) (.eqRefl p))) .hyp0)
  exact (DerivCtx.eqTrans4 (.ofDeriv hTag)
    (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hCond))
    (.ofDeriv (dIfZeroZero _ _))
    (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl w)
      (DerivCtx.congSucc (DerivCtx.congPair (.ofDeriv hA) (.eqRefl p)))))).deduct.deduct.toDeriv

private def dProofCmdFrame (cmd w p wCtx pCtx : Term) :
    Deriv (.imp (.neg (.eq (.app proofCmdStepComb (.pair cmd (.pair w p))) .zero))
      (.eq (.app proofCmdStepComb (.pair cmd
          (.pair (.app appendComb (.pair w wCtx)) (.app appendComb (.pair p pCtx)))))
        (.app proofFrameComb
          (.pair (.app proofCmdStepComb (.pair cmd (.pair w p))) (.pair wCtx pCtx))))) := by
  let w' := Term.app appendComb (.pair w wCtx)
  let p' := Term.app appendComb (.pair p pCtx)
  let step0 := Term.app proofCmdStepComb (.pair cmd (.pair w p))
  let step1 := Term.app proofCmdStepComb (.pair cmd (.pair w' p'))
  let goal : Formula := .eq step1 (.app proofFrameComb (.pair step0 (.pair wCtx pCtx)))
  refine (DerivCtx.casesZeroSucc cmd (Q := goal) ?_ ?_).deduct.toDeriv
  · exact DerivCtx.exFalso _ .hyp1
      (DerivCtx.eqTrans (DerivCtx.congApp proofCmdStepComb
        (DerivCtx.congPair .hyp0 (.eqRefl _))) (.ofDeriv (dProofCmdZero w p)))
  · let cb := Term.app pred2Comb (.pair .zero cmd)
    let tag := Term.app .left cb
    let args := Term.app .right cb
    let Γc : List Formula := [.eq cmd (.succ cb), .neg (.eq step0 .zero)]
    have hCmdEq : DerivCtx Γc (.eq cmd (.succ (.pair tag args))) :=
      DerivCtx.eqTrans .hyp0 (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight cb))))
    have hStep0Tag : DerivCtx Γc
        (.eq step0 (.app proofCmdStepComb (.pair (.succ (.pair tag args)) (.pair w p)))) :=
      DerivCtx.congApp proofCmdStepComb (DerivCtx.congPair hCmdEq (.eqRefl _))
    have hStep1Tag : DerivCtx Γc
        (.eq step1 (.app proofCmdStepComb (.pair (.succ (.pair tag args)) (.pair w' p')))) :=
      DerivCtx.congApp proofCmdStepComb (DerivCtx.congPair hCmdEq (.eqRefl _))
    have finish {rW rP rW' rP' : Term} {Γ : List Formula}
        (h0 : DerivCtx Γ (.eq step0 (.succ (.pair rW rP))))
        (h1 : DerivCtx Γ (.eq step1 (.succ (.pair rW' rP'))))
        (hW : DerivCtx Γ (.eq rW' (.app appendComb (.pair rW wCtx))))
        (hP : DerivCtx Γ (.eq rP' (.app appendComb (.pair rP pCtx)))) :
        DerivCtx Γ goal :=
      DerivCtx.eqTrans3 h1 (DerivCtx.congSucc (DerivCtx.congPair hW hP))
        (DerivCtx.eqSymm (DerivCtx.eqTrans
          (DerivCtx.congApp proofFrameComb (DerivCtx.congPair h0 (.eqRefl _)))
          (.ofDeriv (dProofFrameSucc rW rP wCtx pCtx))))
    refine DerivCtx.byCases (P := .eq tag .zero) ?_ ?_
    · -- tag = 0: Axiom
      let Γ0 : List Formula := [.eq tag .zero, .eq cmd (.succ cb), .neg (.eq step0 .zero)]
      have h0If : DerivCtx Γ0 (.eq step0 (.app ifZeroComb (.pair (.pair .zero
          (.succ (.pair w (consTerm (.app axComb args) p)))) (.app axComb args)))) :=
        DerivCtx.eqTrans4 hStep0Tag.shift (.ofDeriv (dProofCmdTag tag args w p))
          (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
          (.ofDeriv (dIfZeroZero _ _))
      have h1If : DerivCtx Γ0 (.eq step1 (.app ifZeroComb (.pair (.pair .zero
          (.succ (.pair w' (consTerm (.app axComb args) p')))) (.app axComb args)))) :=
        DerivCtx.eqTrans4 hStep1Tag.shift (.ofDeriv (dProofCmdTag tag args w' p'))
          (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
          (.ofDeriv (dIfZeroZero _ _))
      have hAxNe : DerivCtx Γ0 (.neg (.eq (.app axComb args) .zero)) :=
        DerivCtx.negIntro
          (DerivCtx.eqTrans3 h0If.shift
            (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
            (.ofDeriv (dIfZeroZero _ _)))
          .hyp3
      exact finish
        (DerivCtx.eqTrans h0If (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) hAxNe))
        (DerivCtx.eqTrans h1If (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) hAxNe))
        (.eqRefl w')
        (DerivCtx.eqSymm (.ofDeriv (dAppendCons (.app axComb args) p pCtx)))
    · refine DerivCtx.byCases (P := .eq tag (numeral 1)) ?_ ?_
      · -- tag = 1: Seq
        let Γ1 : List Formula :=
          [.eq tag (numeral 1), .neg (.eq tag .zero), .eq cmd (.succ cb), .neg (.eq step0 .zero)]
        have hEq1 : DerivCtx Γ1 (.eq (.app eq0Comb (.pair tag (numeral 1))) .zero) :=
          DerivCtx.eqTrans (DerivCtx.congApp eq0Comb (DerivCtx.congPair .hyp0 (.eqRefl _)))
            (.ofDeriv (.mp (dEq0True _ _) (.axRefl _)))
        have h0 : DerivCtx Γ1 (.eq step0
            (.succ (.pair (consTerm (.app .left args) (consTerm (.app .right args) w)) p))) :=
          DerivCtx.eqTrans4 hStep0Tag.shift.shift (.ofDeriv (dProofCmdTag tag args w p))
            (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp1)
            (DerivCtx.eqTrans (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hEq1))
              (.ofDeriv (dIfZeroZero _ _)))
        have h1 : DerivCtx Γ1 (.eq step1
            (.succ (.pair (consTerm (.app .left args) (consTerm (.app .right args) w')) p'))) :=
          DerivCtx.eqTrans4 hStep1Tag.shift.shift (.ofDeriv (dProofCmdTag tag args w' p'))
            (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp1)
            (DerivCtx.eqTrans (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hEq1))
              (.ofDeriv (dIfZeroZero _ _)))
        have hW : DerivCtx Γ1
            (.eq (consTerm (.app .left args) (consTerm (.app .right args) w'))
              (.app appendComb (.pair
                (consTerm (.app .left args) (consTerm (.app .right args) w)) wCtx))) :=
          DerivCtx.eqSymm (DerivCtx.eqTrans
            (.ofDeriv (dAppendCons (.app .left args) (consTerm (.app .right args) w) wCtx))
            (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _)
              (.ofDeriv (dAppendCons (.app .right args) w wCtx)))))
        exact finish h0 h1 hW (.eqRefl p')
      · refine DerivCtx.byCases (P := .eq tag (numeral 2)) ?_ ?_
        · -- tag = 2: MP
          let Γ2 : List Formula :=
            [.eq tag (numeral 2), .neg (.eq tag (numeral 1)), .neg (.eq tag .zero),
             .eq cmd (.succ cb), .neg (.eq step0 .zero)]
          have hNe1 : DerivCtx Γ2 (.neg (.eq (.app eq0Comb (.pair tag (numeral 1))) .zero)) :=
            DerivCtx.negIntro (.mp (.ofDeriv (dEq0False tag (numeral 1))) .hyp0) .hyp2
          have hEq2 : DerivCtx Γ2 (.eq (.app eq0Comb (.pair tag (numeral 2))) .zero) :=
            DerivCtx.eqTrans (DerivCtx.congApp eq0Comb (DerivCtx.congPair .hyp0 (.eqRefl _)))
              (.ofDeriv (.mp (dEq0True _ _) (.axRefl _)))
          let mpA := Term.app .left args
          let mpB := Term.app .right args
          let cond0 := Term.app andComb (.pair (.app memComb (.pair mpA p))
            (.app memComb (.pair (codeFormImpTerm mpA mpB) p)))
          let cond1 := Term.app andComb (.pair (.app memComb (.pair mpA p'))
            (.app memComb (.pair (codeFormImpTerm mpA mpB) p')))
          have h0If : DerivCtx Γ2
              (.eq step0 (.app ifZeroComb (.pair (.pair (.succ (.pair w (consTerm mpB p))) .zero)
                cond0))) :=
            DerivCtx.eqTrans4 hStep0Tag.shift.shift.shift (.ofDeriv (dProofCmdTag tag args w p))
              (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp2)
              (DerivCtx.eqTrans3 (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) hNe1)
                (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hEq2))
                (.ofDeriv (dIfZeroZero _ _)))
          have h1If : DerivCtx Γ2
              (.eq step1 (.app ifZeroComb (.pair (.pair (.succ (.pair w' (consTerm mpB p'))) .zero)
                cond1))) :=
            DerivCtx.eqTrans4 hStep1Tag.shift.shift.shift (.ofDeriv (dProofCmdTag tag args w' p'))
              (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp2)
              (DerivCtx.eqTrans3 (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) hNe1)
                (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hEq2))
                (.ofDeriv (dIfZeroZero _ _)))
          have hCond0 : DerivCtx Γ2 (.eq cond0 .zero) := by
            refine DerivCtx.byCases (P := .eq cond0 .zero) .hyp0 ?_
            exact DerivCtx.exFalso _ DerivCtx.hyp3.shift.shift
              (DerivCtx.eqTrans h0If.shift (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp0))
          have hCond1 : DerivCtx Γ2 (.eq cond1 .zero) :=
            .mp (.mp (.ofDeriv (dAndIntro _ _))
              (.mp (.ofDeriv (dMemAppendLeft mpA p pCtx))
                (.mp (.ofDeriv (dAndLeft _ _)) hCond0)))
              (.mp (.ofDeriv (dMemAppendLeft (codeFormImpTerm mpA mpB) p pCtx))
                (.mp (.ofDeriv (dAndRight _ _)) hCond0))
          exact finish
            (DerivCtx.eqTrans3 h0If
              (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hCond0))
              (.ofDeriv (dIfZeroZero _ _)))
            (DerivCtx.eqTrans3 h1If
              (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hCond1))
              (.ofDeriv (dIfZeroZero _ _)))
            (.eqRefl w') (DerivCtx.eqSymm (.ofDeriv (dAppendCons mpB p pCtx)))
        · refine DerivCtx.byCases (P := .eq tag (numeral 3)) ?_ ?_
          · -- tag = 3: Subst
            let Γ3 : List Formula :=
              [.eq tag (numeral 3), .neg (.eq tag (numeral 2)), .neg (.eq tag (numeral 1)),
               .neg (.eq tag .zero), .eq cmd (.succ cb), .neg (.eq step0 .zero)]
            have hNe1 : DerivCtx Γ3 (.neg (.eq (.app eq0Comb (.pair tag (numeral 1))) .zero)) :=
              DerivCtx.negIntro (.mp (.ofDeriv (dEq0False tag (numeral 1))) .hyp0) .hyp3
            have hNe2 : DerivCtx Γ3 (.neg (.eq (.app eq0Comb (.pair tag (numeral 2))) .zero)) :=
              DerivCtx.negIntro (.mp (.ofDeriv (dEq0False tag (numeral 2))) .hyp0) .hyp2
            have hEq3 : DerivCtx Γ3 (.eq (.app eq0Comb (.pair tag (numeral 3))) .zero) :=
              DerivCtx.eqTrans (DerivCtx.congApp eq0Comb (DerivCtx.congPair .hyp0 (.eqRefl _)))
                (.ofDeriv (.mp (dEq0True _ _) (.axRefl _)))
            let suA := Term.app .left args
            let suV := Term.app .left (.app .right args)
            let suT := Term.app .right (.app .right args)
            let suRes := Term.app substFormComb (.pair suA (.pair suV suT))
            let cond0 := Term.app andComb (.pair (.app memComb (.pair suA p))
              (.app isTermComb suT))
            let cond1 := Term.app andComb (.pair (.app memComb (.pair suA p'))
              (.app isTermComb suT))
            have h0If : DerivCtx Γ3
                (.eq step0 (.app ifZeroComb (.pair
                  (.pair (.succ (.pair w (consTerm suRes p))) .zero) cond0))) :=
              DerivCtx.eqTrans4 hStep0Tag.shift.shift.shift.shift
                (.ofDeriv (dProofCmdTag tag args w p))
                (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp3)
                (DerivCtx.eqTrans4 (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) hNe1)
                  (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) hNe2)
                  (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hEq3))
                  (.ofDeriv (dIfZeroZero _ _)))
            have h1If : DerivCtx Γ3
                (.eq step1 (.app ifZeroComb (.pair
                  (.pair (.succ (.pair w' (consTerm suRes p'))) .zero) cond1))) :=
              DerivCtx.eqTrans4 hStep1Tag.shift.shift.shift.shift
                (.ofDeriv (dProofCmdTag tag args w' p'))
                (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp3)
                (DerivCtx.eqTrans4 (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) hNe1)
                  (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) hNe2)
                  (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hEq3))
                  (.ofDeriv (dIfZeroZero _ _)))
            have hCond0 : DerivCtx Γ3 (.eq cond0 .zero) := by
              refine DerivCtx.byCases (P := .eq cond0 .zero) .hyp0 ?_
              exact DerivCtx.exFalso _ DerivCtx.hyp3.shift.shift.shift
                (DerivCtx.eqTrans h0If.shift (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp0))
            have hCond1 : DerivCtx Γ3 (.eq cond1 .zero) :=
              .mp (.mp (.ofDeriv (dAndIntro _ _))
                (.mp (.ofDeriv (dMemAppendLeft suA p pCtx))
                  (.mp (.ofDeriv (dAndLeft _ _)) hCond0)))
                (.mp (.ofDeriv (dAndRight _ _)) hCond0)
            exact finish
              (DerivCtx.eqTrans3 h0If
                (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hCond0))
                (.ofDeriv (dIfZeroZero _ _)))
              (DerivCtx.eqTrans3 h1If
                (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hCond1))
                (.ofDeriv (dIfZeroZero _ _)))
              (.eqRefl w') (DerivCtx.eqSymm (.ofDeriv (dAppendCons suRes p pCtx)))
          · refine DerivCtx.byCases (P := .eq tag (numeral 4)) ?_ ?_
            · -- tag = 4: Ind
              let Γ4 : List Formula :=
                [.eq tag (numeral 4), .neg (.eq tag (numeral 3)), .neg (.eq tag (numeral 2)),
                 .neg (.eq tag (numeral 1)), .neg (.eq tag .zero),
                 .eq cmd (.succ cb), .neg (.eq step0 .zero)]
              have hNe1 : DerivCtx Γ4 (.neg (.eq (.app eq0Comb (.pair tag (numeral 1))) .zero)) :=
                DerivCtx.negIntro
                  (.mp (.ofDeriv (dEq0False tag (numeral 1))) .hyp0) DerivCtx.hyp3.shift
              have hNe2 : DerivCtx Γ4 (.neg (.eq (.app eq0Comb (.pair tag (numeral 2))) .zero)) :=
                DerivCtx.negIntro (.mp (.ofDeriv (dEq0False tag (numeral 2))) .hyp0) .hyp3
              have hNe3 : DerivCtx Γ4 (.neg (.eq (.app eq0Comb (.pair tag (numeral 3))) .zero)) :=
                DerivCtx.negIntro (.mp (.ofDeriv (dEq0False tag (numeral 3))) .hyp0) .hyp2
              have hEq4 : DerivCtx Γ4 (.eq (.app eq0Comb (.pair tag (numeral 4))) .zero) :=
                DerivCtx.eqTrans (DerivCtx.congApp eq0Comb (DerivCtx.congPair .hyp0 (.eqRefl _)))
                  (.ofDeriv (.mp (dEq0True _ _) (.axRefl _)))
              let inA := Term.app .left args
              let inV := Term.app .right args
              let inBase := Term.app substFormComb (.pair inA (.pair inV codeTermZeroTerm))
              let inStep := codeFormImpTerm inA (.app substFormComb
                (.pair inA (.pair inV (codeTermSuccTerm (codeTermVarTerm inV)))))
              let cond0 := Term.app andComb (.pair (.app memComb (.pair inBase p))
                (.app memComb (.pair inStep p)))
              let cond1 := Term.app andComb (.pair (.app memComb (.pair inBase p'))
                (.app memComb (.pair inStep p')))
              have h0If : DerivCtx Γ4
                  (.eq step0 (.app ifZeroComb (.pair
                    (.pair (.succ (.pair w (consTerm inA p))) .zero) cond0))) :=
                DerivCtx.eqTrans4 hStep0Tag.shift.shift.shift.shift.shift
                  (.ofDeriv (dProofCmdTag tag args w p))
                  (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) DerivCtx.hyp3.shift)
                  (DerivCtx.eqTrans4 (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) hNe1)
                    (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) hNe2)
                    (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) hNe3)
                    (DerivCtx.eqTrans
                      (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hEq4))
                      (.ofDeriv (dIfZeroZero _ _))))
              have h1If : DerivCtx Γ4
                  (.eq step1 (.app ifZeroComb (.pair
                    (.pair (.succ (.pair w' (consTerm inA p'))) .zero) cond1))) :=
                DerivCtx.eqTrans4 hStep1Tag.shift.shift.shift.shift.shift
                  (.ofDeriv (dProofCmdTag tag args w' p'))
                  (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) DerivCtx.hyp3.shift)
                  (DerivCtx.eqTrans4 (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) hNe1)
                    (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) hNe2)
                    (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) hNe3)
                    (DerivCtx.eqTrans
                      (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hEq4))
                      (.ofDeriv (dIfZeroZero _ _))))
              have hCond0 : DerivCtx Γ4 (.eq cond0 .zero) := by
                refine DerivCtx.byCases (P := .eq cond0 .zero) .hyp0 ?_
                exact DerivCtx.exFalso _ DerivCtx.hyp3.shift.shift.shift.shift
                  (DerivCtx.eqTrans h0If.shift (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp0))
              have hCond1 : DerivCtx Γ4 (.eq cond1 .zero) :=
                .mp (.mp (.ofDeriv (dAndIntro _ _))
                  (.mp (.ofDeriv (dMemAppendLeft inBase p pCtx))
                    (.mp (.ofDeriv (dAndLeft _ _)) hCond0)))
                  (.mp (.ofDeriv (dMemAppendLeft inStep p pCtx))
                    (.mp (.ofDeriv (dAndRight _ _)) hCond0))
              exact finish
                (DerivCtx.eqTrans3 h0If
                  (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hCond0))
                  (.ofDeriv (dIfZeroZero _ _)))
                (DerivCtx.eqTrans3 h1If
                  (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hCond1))
                  (.ofDeriv (dIfZeroZero _ _)))
                (.eqRefl w') (DerivCtx.eqSymm (.ofDeriv (dAppendCons inA p pCtx)))
            · -- tag ≥ 5: contradiction with `step0 ≠ O`
              let Γ5 : List Formula :=
                [.neg (.eq tag (numeral 4)), .neg (.eq tag (numeral 3)),
                 .neg (.eq tag (numeral 2)), .neg (.eq tag (numeral 1)), .neg (.eq tag .zero),
                 .eq cmd (.succ cb), .neg (.eq step0 .zero)]
              have hNe1 : DerivCtx Γ5 (.neg (.eq (.app eq0Comb (.pair tag (numeral 1))) .zero)) :=
                DerivCtx.negIntro
                  (.mp (.ofDeriv (dEq0False tag (numeral 1))) .hyp0) DerivCtx.hyp3.shift
              have hNe2 : DerivCtx Γ5 (.neg (.eq (.app eq0Comb (.pair tag (numeral 2))) .zero)) :=
                DerivCtx.negIntro (.mp (.ofDeriv (dEq0False tag (numeral 2))) .hyp0) .hyp3
              have hNe3 : DerivCtx Γ5 (.neg (.eq (.app eq0Comb (.pair tag (numeral 3))) .zero)) :=
                DerivCtx.negIntro (.mp (.ofDeriv (dEq0False tag (numeral 3))) .hyp0) .hyp2
              have hNe4 : DerivCtx Γ5 (.neg (.eq (.app eq0Comb (.pair tag (numeral 4))) .zero)) :=
                DerivCtx.negIntro (.mp (.ofDeriv (dEq0False tag (numeral 4))) .hyp0) .hyp1
              have hZero : DerivCtx Γ5 (.eq step0 .zero) :=
                DerivCtx.eqTrans4 hStep0Tag.shift.shift.shift.shift.shift
                  (.ofDeriv (dProofCmdTag tag args w p))
                  (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) DerivCtx.hyp3.shift)
                  (DerivCtx.eqTrans4 (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) hNe1)
                    (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) hNe2)
                    (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) hNe3)
                    (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) hNe4))
              exact DerivCtx.exFalso _ DerivCtx.hyp3.shift.shift.shift hZero

/-- Single-step strict stack-framing theorem for `stepProofComb` inside `T`. -/
public def dStepProofFrame (st ctx : Term) :
    Deriv (.imp (.neg (.eq (.app stepProofComb st) .zero))
      (.eq (.app stepProofComb (.app proofFrameComb (.pair st ctx)))
        (.app proofFrameComb (.pair (.app stepProofComb st) ctx)))) := by
  let wCtx := Term.app .left ctx
  let pCtx := Term.app .right ctx
  have hCtx : Deriv (.eq (.pair wCtx pCtx) ctx) := dPairLeftRight ctx
  let goal : Formula :=
    .eq (.app stepProofComb (.app proofFrameComb (.pair st ctx)))
      (.app proofFrameComb (.pair (.app stepProofComb st) ctx))
  refine (DerivCtx.casesZeroSucc st (Q := goal) ?_ ?_).deduct.toDeriv
  · exact DerivCtx.exFalso _ .hyp1
      (DerivCtx.eqTrans (DerivCtx.congApp stepProofComb .hyp0) (.ofDeriv dStepProofErr))
  · let b := Term.app pred2Comb (.pair .zero st)
    let work := Term.app .left b
    let proved := Term.app .right b
    let Γs : List Formula := [.eq st (.succ b), .neg (.eq (.app stepProofComb st) .zero)]
    have hStEq : DerivCtx Γs (.eq st (.succ (.pair work proved))) :=
      DerivCtx.eqTrans .hyp0 (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight b))))
    refine DerivCtx.casesZeroSucc work (Q := goal) ?_ ?_
    · exact DerivCtx.exFalso _ .hyp2
        (DerivCtx.eqTrans
          (DerivCtx.congApp stepProofComb (DerivCtx.eqTrans hStEq.shift
            (DerivCtx.congSucc (DerivCtx.congPair .hyp0 (.eqRefl proved)))))
          (.ofDeriv (dStepProofEmpty proved)))
    · let wb := Term.app pred2Comb (.pair .zero work)
      let cmd := Term.app .left wb
      let wRest := Term.app .right wb
      let Γw : List Formula :=
        [.eq work (.succ wb), .eq st (.succ b), .neg (.eq (.app stepProofComb st) .zero)]
      have hWorkEq : DerivCtx Γw (.eq work (consTerm cmd wRest)) :=
        DerivCtx.eqTrans .hyp0
          (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight wb))))
      have hStCons : DerivCtx Γw (.eq st (.succ (.pair (consTerm cmd wRest) proved))) :=
        DerivCtx.eqTrans hStEq.shift (DerivCtx.congSucc (DerivCtx.congPair hWorkEq (.eqRefl _)))
      have hStep0 : DerivCtx Γw (.eq (.app stepProofComb st)
          (.app proofCmdStepComb (.pair cmd (.pair wRest proved)))) :=
        DerivCtx.eqTrans (DerivCtx.congApp stepProofComb hStCons)
          (.ofDeriv (dStepProofCons cmd wRest proved))
      have hCmdNe : DerivCtx Γw
          (.neg (.eq (.app proofCmdStepComb (.pair cmd (.pair wRest proved))) .zero)) :=
        DerivCtx.negIntro (DerivCtx.eqTrans hStep0.shift .hyp0) .hyp3
      have hFrameSt : DerivCtx Γw (.eq (.app proofFrameComb (.pair st ctx))
          (.succ (.pair (consTerm cmd (.app appendComb (.pair wRest wCtx)))
            (.app appendComb (.pair proved pCtx))))) :=
        DerivCtx.eqTrans3
          (DerivCtx.congApp proofFrameComb
            (DerivCtx.congPair hStCons (DerivCtx.eqSymm (.ofDeriv hCtx))))
          (.ofDeriv (dProofFrameSucc (consTerm cmd wRest) proved wCtx pCtx))
          (DerivCtx.congSucc (DerivCtx.congPair
            (.ofDeriv (dAppendCons cmd wRest wCtx)) (.eqRefl _)))
      exact DerivCtx.eqTrans4
        (DerivCtx.congApp stepProofComb hFrameSt)
        (.ofDeriv (dStepProofCons cmd (.app appendComb (.pair wRest wCtx))
          (.app appendComb (.pair proved pCtx))))
        (.mp (.ofDeriv (dProofCmdFrame cmd wRest proved wCtx pCtx)) hCmdNe)
        (DerivCtx.congApp proofFrameComb
          (DerivCtx.congPair (DerivCtx.eqSymm hStep0) (.ofDeriv hCtx)))

/-- Multi-step strict stack-framing for `stepProofComb` via `dStrictFrame`. -/
public def dRunProofFrame (st ctx t : Term) :
    Deriv (.imp (.neg (.eq (.app (iterComb stepProofComb) (.pair st t)) .zero))
      (.eq (.app (iterComb stepProofComb) (.pair (.app proofFrameComb (.pair st ctx)) t))
        (.app proofFrameComb (.pair (.app (iterComb stepProofComb) (.pair st t)) ctx)))) :=
  dStrictFrame stepProofComb proofFrameComb dStepProofErr dStepProofFrame st ctx t

/-- Unfolding `runProofComb · ⟨steps, tree⟩` in `T`. -/
public def dRunProofUnfold (steps tree : Term) :
    Deriv (.eq (.app runProofComb (.pair steps tree))
      (.app (iterComb stepProofComb) (.pair (.succ (.pair (consTerm tree .zero) .zero)) steps))) :=
  dEqTrans (dAbstract _ rfl (.pair steps tree))
    (dCongApp (iterComb stepProofComb) (dCongPair
      (dCongSucc (dCongPair (dCongSucc (dCongPair (.axRightPair steps tree) (.axRefl .zero)))
        (.axRefl .zero)))
      (.axLeftPair steps tree)))

/-- Unfolding `thComb · d` in `T`. -/
public def dThUnfold (d : Term) :
    Deriv (.eq (.app thComb d)
      (.app ifZeroComb (.pair (.pair .zero
        (.app ifZeroComb (.pair (.pair (.app headComb (.app .right (.app predComb
          (.app runProofComb d)))) .zero)
          (.app .left (.app predComb (.app runProofComb d))))))
        (.app runProofComb d)))) :=
  dAbstract _ rfl d

@[simp] public theorem conFormula_subst (u : Term) :
    conFormula.subst 0 u =
      .neg (.eq (.app thComb u) (numeral (codeFormula falseFormula))) := by
  simp only [conFormula, Formula.subst_neg, Formula.subst_eq, Term.subst_app, Term.subst_var,
    ↓reduceIte, Term.subst_numeral]

end

end Papers.arxiv_2606_12462
