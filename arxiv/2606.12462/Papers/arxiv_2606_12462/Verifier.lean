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

public import Papers.arxiv_2606_12462.ProofMachine

/-!
# Proof Verifier Combinators, Theorem 13, and Soundness of `thComb`

This module proves the unfolding laws for `runProofComb` and `thComb`, constructs the proof-building
combinators `mkAxComb`, `mkMPComb`, `mkSubstComb`, and `mkIndComb` with their `T`-verified
soundness laws (including Carneiro-lifted modus ponens `dThMkMP`), compiles `Deriv A` to natural
numbers (`compileDeriv`, `evalFun_thComb_compileDeriv`, `dThDeriv`), proves Theorem 13
(`dTheorem13`), and proves meta-level soundness `thComb_sound`.
-/

namespace Papers.arxiv_2606_12462

public section

/-! ### Section 1: Unpacking `runProofComb` and `thComb` -/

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

private theorem numeral_onlyVar0 (n : Nat) : (numeral n).onlyVar0 = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- Unfolding `thComb` when `runProofComb d = s ⟨O, cons c p⟩` in `T`. -/
public def dThOfRun (d c p : Term) :
    Deriv (.imp (.eq (.app runProofComb d) (.succ (.pair .zero (consTerm c p))))
      (.eq (.app thComb d) c)) := by
  let Γ : List Formula := [.eq (.app runProofComb d) (.succ (.pair .zero (consTerm c p)))]
  have hBody : DerivCtx Γ (.eq (.app predComb (.app runProofComb d))
      (.pair .zero (consTerm c p))) :=
    DerivCtx.eqTrans (DerivCtx.congApp predComb .hyp0) (.ofDeriv (dPredSucc _))
  have hWork : DerivCtx Γ (.eq (.app .left (.app predComb (.app runProofComb d))) .zero) :=
    DerivCtx.eqTrans (DerivCtx.congApp .left hBody) (.ofDeriv (.axLeftPair _ _))
  have hProv : DerivCtx Γ
      (.eq (.app .right (.app predComb (.app runProofComb d))) (consTerm c p)) :=
    DerivCtx.eqTrans (DerivCtx.congApp .right hBody) (.ofDeriv (.axRightPair _ _))
  exact (DerivCtx.eqTrans4
    (DerivCtx.eqTrans (.ofDeriv (dThUnfold d))
      (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0)))
    (.ofDeriv (dIfZeroSucc _ _ _))
    (DerivCtx.eqTrans (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hWork))
      (.ofDeriv (dIfZeroZero _ _)))
    (DerivCtx.eqTrans (DerivCtx.congApp headComb hProv)
      (.ofDeriv (dHeadCons c p)))).deduct.toDeriv

/-- Unpacking a nonzero `thComb · d ≠ O`: `runProofComb · d` halted with empty work stack and
proved list `cons (thComb · d) (tail (right (pred (runProofComb · d))))`. -/
public def dRunOfThNeZero (d : Term) :
    Deriv (.imp (.neg (.eq (.app thComb d) .zero))
      (.eq (.app runProofComb d)
        (.succ (.pair .zero (consTerm (.app thComb d)
          (.app tailComb (.app .right (.app predComb (.app runProofComb d))))))))) := by
  let st := Term.app runProofComb d
  let body := Term.app predComb st
  let work := Term.app .left body
  let proved := Term.app .right body
  let goal : Formula :=
    .eq st (.succ (.pair .zero (consTerm (.app thComb d) (.app tailComb proved))))
  have hThUnf : Deriv (.eq (.app thComb d)
      (.app ifZeroComb (.pair (.pair .zero
        (.app ifZeroComb (.pair (.pair (.app headComb proved) .zero) work))) st))) :=
    dThUnfold d
  refine (DerivCtx.casesZeroSucc st (Q := goal) ?_ ?_).deduct.toDeriv
  · exact DerivCtx.exFalso _ .hyp1
      (DerivCtx.eqTrans3 (.ofDeriv hThUnf)
        (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
        (.ofDeriv (dIfZeroZero _ _)))
  · let body2 := Term.app pred2Comb (.pair .zero st)
    let Γs : List Formula := [.eq st (.succ body2), .neg (.eq (.app thComb d) .zero)]
    have hBodyEq : DerivCtx Γs (.eq body body2) :=
      DerivCtx.eqTrans (DerivCtx.congApp predComb .hyp0) (.ofDeriv (dPredSucc body2))
    have hStBody : DerivCtx Γs (.eq st (.succ body)) :=
      DerivCtx.eqTrans .hyp0 (DerivCtx.congSucc (DerivCtx.eqSymm hBodyEq))
    have hTh1 : DerivCtx Γs
        (.eq (.app thComb d) (.app ifZeroComb (.pair (.pair (.app headComb proved) .zero) work))) :=
      DerivCtx.eqTrans3 (.ofDeriv hThUnf)
        (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
        (.ofDeriv (dIfZeroSucc _ _ _))
    have hWork0 : DerivCtx Γs (.eq work .zero) := by
      refine DerivCtx.byCases (P := .eq work .zero) .hyp0 ?_
      exact DerivCtx.exFalso _ .hyp2
        (DerivCtx.eqTrans hTh1.shift (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp0))
    have hThHead : DerivCtx Γs (.eq (.app thComb d) (.app headComb proved)) :=
      DerivCtx.eqTrans3 hTh1
        (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hWork0))
        (.ofDeriv (dIfZeroZero _ _))
    refine DerivCtx.casesZeroSucc proved (Q := goal) ?_ ?_
    · have hHead0 : Deriv (.eq (.app headComb .zero) .zero) :=
        dEqTrans (evalFun_numeral headComb 0)
          (by rw [evalFun_headComb_zero]; exact .axRefl .zero)
      exact DerivCtx.exFalso _ .hyp2
        (DerivCtx.eqTrans3 hThHead.shift (DerivCtx.congApp headComb .hyp0) (.ofDeriv hHead0))
    · let p2 := Term.app pred2Comb (.pair .zero proved)
      let Γp : List Formula :=
        [.eq proved (.succ p2), .eq st (.succ body2), .neg (.eq (.app thComb d) .zero)]
      have hPr : DerivCtx Γp (.eq proved (consTerm (.app .left p2) (.app .right p2))) :=
        DerivCtx.eqTrans .hyp0 (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight p2))))
      have hHeadEq : DerivCtx Γp (.eq (.app headComb proved) (.app .left p2)) :=
        DerivCtx.eqTrans (DerivCtx.congApp headComb hPr) (.ofDeriv (dHeadCons _ _))
      have hTailEq : DerivCtx Γp (.eq (.app tailComb proved) (.app .right p2)) :=
        DerivCtx.eqTrans (DerivCtx.congApp tailComb hPr) (.ofDeriv (dTailCons _ _))
      have hProvCons : DerivCtx Γp (.eq proved (consTerm (.app thComb d) (.app tailComb proved))) :=
        DerivCtx.eqTrans3 .hyp0
          (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight p2))))
          (DerivCtx.congSucc (DerivCtx.congPair
            (DerivCtx.eqSymm (DerivCtx.eqTrans hThHead.shift hHeadEq))
            (DerivCtx.eqSymm hTailEq)))
      exact DerivCtx.eqTrans3 hStBody.shift
        (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight body))))
        (DerivCtx.congSucc (DerivCtx.congPair hWork0.shift hProvCons))

/-! ### Section 2: Proof-Combining Combinators and Internal Soundness -/

/-- Combinator constructing a 1-step axiom proof from an axiom spec. -/
public def mkAxComb : Fun :=
  abstract (.pair (numeral 1) (pCmdAxTerm (.var 0)))

/-- Combinator constructing an encoded modus ponens proof from `⟨⟨d₁, d₂⟩, ⟨cA, cB⟩⟩`. -/
public def mkMPComb : Fun :=
  let d₁ := Term.app .left (.var 0)
  let d₂ := Term.app .right (.var 0)
  let cA := Term.app .left (.var 1)
  let cB := Term.app .right (.var 1)
  let steps := Term.app addComb (.pair (.app addComb (.pair (.app .left d₁) (.app .left d₂)))
    (numeral 3))
  let tree := pCmdSeqTerm (.app .right d₁) (pCmdSeqTerm (.app .right d₂) (pCmdMPTerm cA cB))
  abstract2 (.pair steps tree)

/-- Combinator constructing an encoded substitution proof from `⟨d, ⟨cA, ⟨v, ct⟩⟩⟩`. -/
public def mkSubstComb : Fun :=
  let d := Term.var 0
  let cA := Term.app .left (.var 1)
  let v := Term.app .left (.app .right (.var 1))
  let ct := Term.app .right (.app .right (.var 1))
  let steps := Term.app addComb (.pair (.app .left d) (numeral 2))
  let tree := pCmdSeqTerm (.app .right d) (pCmdSubstTerm cA v ct)
  abstract2 (.pair steps tree)

/-- Combinator constructing an encoded induction proof from `⟨⟨dBase, dStep⟩, ⟨cA, v⟩⟩`. -/
public def mkIndComb : Fun :=
  let dBase := Term.app .left (.var 0)
  let dStep := Term.app .right (.var 0)
  let cA := Term.app .left (.var 1)
  let v := Term.app .right (.var 1)
  let steps := Term.app addComb (.pair (.app addComb (.pair (.app .left dBase) (.app .left dStep)))
    (numeral 3))
  let tree := pCmdSeqTerm (.app .right dBase) (pCmdSeqTerm (.app .right dStep) (pCmdIndTerm cA v))
  abstract2 (.pair steps tree)

/-- Internal soundness of `mkAxComb` in `T`. -/
public def dThMkAx (spec : Term) :
    Deriv (.imp (.neg (.eq (.app axComb spec) .zero))
      (.eq (.app thComb (.app mkAxComb spec)) (.app axComb spec))) := by
  let Γ : List Formula := [.neg (.eq (.app axComb spec) .zero)]
  have hMk : Deriv (.eq (.app mkAxComb spec) (.pair (numeral 1) (pCmdAxTerm spec))) := by
    have h := dAbstract (.pair (numeral 1) (pCmdAxTerm (.var 0))) rfl spec
    simpa only [mkAxComb, pCmdAxTerm_subst, tagTerm_subst, Term.subst_zero, Term.subst_var,
      Term.subst_succ, Term.subst_pair, Term.subst_app, ↓reduceIte, eval_numeral_subst] using h
  have hRun : DerivCtx Γ (.eq (.app runProofComb (.app mkAxComb spec))
      (.succ (.pair .zero (consTerm (.app axComb spec) .zero)))) :=
    DerivCtx.eqTrans4
      (DerivCtx.congApp runProofComb (.ofDeriv hMk))
      (.ofDeriv (dRunProofUnfold (numeral 1) (pCmdAxTerm spec)))
      (DerivCtx.eqTrans (.ofDeriv (dIterSucc stepProofComb _ .zero))
        (DerivCtx.congApp stepProofComb (.ofDeriv (dIterZero stepProofComb _))))
      (DerivCtx.eqTrans (.ofDeriv (dStepProofCons (pCmdAxTerm spec) .zero .zero))
        (.mp (.ofDeriv (dProofCmdAx spec .zero .zero)) .hyp0))
  exact (DerivCtx.mp (.ofDeriv (dThOfRun (.app mkAxComb spec) (.app axComb spec) .zero))
    hRun).deduct.toDeriv

/-- Internal Carneiro-lifted modus ponens in `T` (Step 3 of the sorites descent):
for arbitrary terms `d₁, d₂, cA, cB`, if `cA ≠ O`, `thComb d₁ = cA`, and
`thComb d₂ = codeFormImp cA cB`, then `thComb (mkMPComb ⟨⟨d₁, d₂⟩, ⟨cA, cB⟩⟩) = cB`. -/
public def dThMkMP (d₁ d₂ cA cB : Term) :
    Deriv (.imp (.neg (.eq cA .zero))
      (.imp (.eq (.app thComb d₁) cA)
        (.imp (.eq (.app thComb d₂) (codeFormImpTerm cA cB))
          (.eq (.app thComb (.app mkMPComb (.pair (.pair d₁ d₂) (.pair cA cB)))) cB)))) := by
  let Γ : List Formula :=
    [.eq (.app thComb d₂) (codeFormImpTerm cA cB),
     .eq (.app thComb d₁) cA,
     .neg (.eq cA .zero)]
  let s₁ := Term.app .left d₁
  let t₁ := Term.app .right d₁
  let s₂ := Term.app .left d₂
  let t₂ := Term.app .right d₂
  let p₁ := Term.app tailComb (.app .right (.app predComb (.app runProofComb d₁)))
  let p₂ := Term.app tailComb (.app .right (.app predComb (.app runProofComb d₂)))
  let mpCmd := pCmdMPTerm cA cB
  let seq2 := pCmdSeqTerm t₂ mpCmd
  let seq1 := pCmdSeqTerm t₁ seq2
  let init (tr : Term) : Term := .succ (.pair (consTerm tr .zero) .zero)
  have hTh1Ne : DerivCtx Γ (.neg (.eq (.app thComb d₁) .zero)) :=
    DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm .hyp2) .hyp0) .hyp3
  have hTh2Ne : DerivCtx Γ (.neg (.eq (.app thComb d₂) .zero)) :=
    DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm .hyp1) .hyp0) (.succNeZero _)
  have hRun1 : DerivCtx Γ (.eq (.app (iterComb stepProofComb) (.pair (init t₁) s₁))
      (.succ (.pair .zero (consTerm cA p₁)))) :=
    DerivCtx.eqTrans4
      (DerivCtx.eqSymm (.ofDeriv (dRunProofUnfold s₁ t₁)))
      (DerivCtx.congApp runProofComb (.ofDeriv (dPairLeftRight d₁)))
      (.mp (.ofDeriv (dRunOfThNeZero d₁)) hTh1Ne)
      (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl .zero)
        (DerivCtx.congSucc (DerivCtx.congPair .hyp1 (.eqRefl p₁)))))
  have hRun2 : DerivCtx Γ (.eq (.app (iterComb stepProofComb) (.pair (init t₂) s₂))
      (.succ (.pair .zero (consTerm (codeFormImpTerm cA cB) p₂)))) :=
    DerivCtx.eqTrans4
      (DerivCtx.eqSymm (.ofDeriv (dRunProofUnfold s₂ t₂)))
      (DerivCtx.congApp runProofComb (.ofDeriv (dPairLeftRight d₂)))
      (.mp (.ofDeriv (dRunOfThNeZero d₂)) hTh2Ne)
      (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl .zero)
        (DerivCtx.congSucc (DerivCtx.congPair .hyp0 (.eqRefl p₂)))))
  have hRun1Ne : DerivCtx Γ
      (.neg (.eq (.app (iterComb stepProofComb) (.pair (init t₁) s₁)) .zero)) :=
    DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm hRun1.shift) .hyp0) (.succNeZero _)
  have hRun2Ne : DerivCtx Γ
      (.neg (.eq (.app (iterComb stepProofComb) (.pair (init t₂) s₂)) .zero)) :=
    DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm hRun2.shift) .hyp0) (.succNeZero _)
  let p₁' : Term := .app appendComb (.pair (consTerm cA p₁) .zero)
  let stMid1 : Term := .succ (.pair (consTerm seq2 .zero) p₁')
  let pAll : Term := .app appendComb (.pair (consTerm (codeFormImpTerm cA cB) p₂) p₁')
  have hPhase1 : DerivCtx Γ
      (.eq (.app (iterComb stepProofComb) (.pair (init seq1) (.succ s₁))) stMid1) := by
    have h1 : Deriv (.eq (.app stepProofComb (init seq1))
        (.app proofFrameComb (.pair (init t₁) (.pair (consTerm seq2 .zero) .zero)))) :=
      dEqTrans3 (dStepProofCons seq1 .zero .zero) (dProofCmdSeq t₁ seq2 .zero .zero)
        (dEqSymm (dEqTrans (dProofFrameSucc (consTerm t₁ .zero) .zero (consTerm seq2 .zero) .zero)
          (dCongSucc (dCongPair (dEqTrans (dAppendCons t₁ .zero (consTerm seq2 .zero))
            (dCongSucc (dCongPair (.axRefl t₁) (dAppendNil _)))) (dAppendNil .zero)))))
    exact DerivCtx.eqTrans4
      (.ofDeriv (dIterSuccLeft stepProofComb (init seq1) s₁))
      (DerivCtx.congApp (iterComb stepProofComb) (DerivCtx.congPair (.ofDeriv h1) (.eqRefl s₁)))
      (.mp (.ofDeriv (dRunProofFrame (init t₁) (.pair (consTerm seq2 .zero) .zero) s₁)) hRun1Ne)
      (DerivCtx.eqTrans3
        (DerivCtx.congApp proofFrameComb (DerivCtx.congPair hRun1 (.eqRefl _)))
        (.ofDeriv (dProofFrameSucc .zero (consTerm cA p₁) (consTerm seq2 .zero) .zero))
        (DerivCtx.congSucc (DerivCtx.congPair (.ofDeriv (dAppendNil _)) (.eqRefl _))))
  have hPhase2 : DerivCtx Γ
      (.eq (.app (iterComb stepProofComb) (.pair stMid1 (.succ s₂)))
        (.succ (.pair (consTerm mpCmd .zero) pAll))) := by
    have h1 : Deriv (.eq (.app stepProofComb stMid1)
        (.app proofFrameComb (.pair (init t₂) (.pair (consTerm mpCmd .zero) p₁')))) :=
      dEqTrans3 (dStepProofCons seq2 .zero p₁') (dProofCmdSeq t₂ mpCmd .zero p₁')
        (dEqSymm (dEqTrans (dProofFrameSucc (consTerm t₂ .zero) .zero (consTerm mpCmd .zero) p₁')
          (dCongSucc (dCongPair (dEqTrans (dAppendCons t₂ .zero (consTerm mpCmd .zero))
            (dCongSucc (dCongPair (.axRefl t₂) (dAppendNil _)))) (dAppendNil p₁')))))
    exact DerivCtx.eqTrans4
      (.ofDeriv (dIterSuccLeft stepProofComb stMid1 s₂))
      (DerivCtx.congApp (iterComb stepProofComb) (DerivCtx.congPair (.ofDeriv h1) (.eqRefl s₂)))
      (.mp (.ofDeriv (dRunProofFrame (init t₂) (.pair (consTerm mpCmd .zero) p₁') s₂)) hRun2Ne)
      (DerivCtx.eqTrans3
        (DerivCtx.congApp proofFrameComb (DerivCtx.congPair hRun2 (.eqRefl _)))
        (.ofDeriv (dProofFrameSucc .zero (consTerm (codeFormImpTerm cA cB) p₂)
          (consTerm mpCmd .zero) p₁'))
        (DerivCtx.congSucc (DerivCtx.congPair (.ofDeriv (dAppendNil _)) (.eqRefl _))))
  have hMemA : Deriv (.eq (.app memComb (.pair cA pAll)) .zero) :=
    .mp (dMemAppendRight cA (consTerm (codeFormImpTerm cA cB) p₂) p₁')
      (dEqTrans (dCongApp memComb (dCongPair (.axRefl cA)
        (dAppendCons cA p₁ .zero))) (.mp (dMemHead cA cA _) (.axRefl cA)))
  have hMemImp : Deriv (.eq (.app memComb (.pair (codeFormImpTerm cA cB) pAll)) .zero) :=
    dEqTrans (dCongApp memComb (dCongPair (.axRefl _)
      (dAppendCons (codeFormImpTerm cA cB) p₂ p₁'))) (.mp (dMemHead _ _ _) (.axRefl _))
  have hPhase3 : Deriv (.eq (.app stepProofComb (.succ (.pair (consTerm mpCmd .zero) pAll)))
      (.succ (.pair .zero (consTerm cB pAll)))) :=
    dEqTrans (dStepProofCons mpCmd .zero pAll)
      (.mp (.mp (dProofCmdMP cA cB .zero pAll) hMemA) hMemImp)
  have hSteps : Deriv (.eq (.app addComb (.pair (.app addComb (.pair s₁ s₂)) (numeral 3)))
      (.succ (.app addComb (.pair (.succ s₁) (.succ s₂))))) :=
    dEqTrans4
      (dAddSucc _ (numeral 2))
      (dCongSucc (dAddSucc _ (numeral 1)))
      (dCongSucc (dCongSucc (dAddSucc _ .zero)))
      (dCongSucc (dEqTrans3 (dCongSucc (dCongSucc (dAddZero _)))
        (dCongSucc (dEqSymm (dAddSucc s₁ s₂)))
        (dEqSymm (dSuccAdd s₁ (.succ s₂)))))
  have hMk : Deriv (.eq (.app mkMPComb (.pair (.pair d₁ d₂) (.pair cA cB)))
      (.pair (.app addComb (.pair (.app addComb (.pair s₁ s₂)) (numeral 3))) seq1)) := by
    have h := dAbstract2 (.pair
      (.app addComb (.pair (.app addComb (.pair (.app .left (.app .left (.var 0)))
        (.app .left (.app .right (.var 0))))) (numeral 3)))
      (pCmdSeqTerm (.app .right (.app .left (.var 0)))
        (pCmdSeqTerm (.app .right (.app .right (.var 0)))
          (pCmdMPTerm (.app .left (.var 1)) (.app .right (.var 1)))))) rfl
      (.pair d₁ d₂) (.pair cA cB)
    change Deriv (.eq (.app mkMPComb (.pair (.pair d₁ d₂) (.pair cA cB))) _) at h
    simp only [pCmdSeqTerm_subst2, pCmdMPTerm_subst2, Term.subst2_var0, Term.subst2_var1,
      Term.subst2_pair, Term.subst2_app, eval_numeral_subst2] at h
    exact dEqTrans h (dCongPair
      (dCongApp addComb (dCongPair
        (dCongApp addComb (dCongPair (dCongApp .left (.axLeftPair d₁ d₂))
          (dCongApp .left (.axRightPair d₁ d₂)))) (.axRefl _)))
      (dCongSucc (dCongPair (.axRefl _) (dCongPair (dCongApp .right (.axLeftPair d₁ d₂))
        (dCongSucc (dCongPair (.axRefl _) (dCongPair (dCongApp .right (.axRightPair d₁ d₂))
          (dCongSucc (dCongPair (.axRefl _)
            (dCongPair (.axLeftPair cA cB) (.axRightPair cA cB)))))))))))
  have hRunTot : DerivCtx Γ
      (.eq (.app runProofComb (.app mkMPComb (.pair (.pair d₁ d₂) (.pair cA cB))))
        (.succ (.pair .zero (consTerm cB pAll)))) :=
    DerivCtx.eqTrans4
      (DerivCtx.eqTrans (DerivCtx.congApp runProofComb (.ofDeriv hMk))
        (.ofDeriv (dRunProofUnfold _ seq1)))
      (DerivCtx.congApp (iterComb stepProofComb) (DerivCtx.congPair (.eqRefl _) (.ofDeriv hSteps)))
      (DerivCtx.eqTrans3 (.ofDeriv (dIterSucc stepProofComb (init seq1) _))
        (DerivCtx.congApp stepProofComb
          (.ofDeriv (dIterAdd stepProofComb (init seq1) (.succ s₁) (.succ s₂))))
        (DerivCtx.congApp stepProofComb (DerivCtx.eqTrans
          (DerivCtx.congApp (iterComb stepProofComb) (DerivCtx.congPair hPhase1 (.eqRefl _)))
          hPhase2)))
      (.ofDeriv hPhase3)
  exact (DerivCtx.mp (.ofDeriv (dThOfRun _ cB pAll)) hRunTot).deduct.deduct.deduct.toDeriv

/-- Internal soundness of `mkSubstComb` in `T`. -/
public def dThMkSubst (d cA v ct : Term) :
    Deriv (.imp (.neg (.eq cA .zero))
      (.imp (.eq (.app thComb d) cA)
        (.imp (.eq (.app isTermComb ct) .zero)
          (.eq (.app thComb (.app mkSubstComb (.pair d (.pair cA (.pair v ct)))))
            (.app substFormComb (.pair cA (.pair v ct))))))) := by
  let Γ : List Formula :=
    [.eq (.app isTermComb ct) .zero, .eq (.app thComb d) cA, .neg (.eq cA .zero)]
  let s := Term.app .left d
  let tr := Term.app .right d
  let p := Term.app tailComb (.app .right (.app predComb (.app runProofComb d)))
  let suCmd := pCmdSubstTerm cA v ct
  let seq := pCmdSeqTerm tr suCmd
  let init (x : Term) : Term := .succ (.pair (consTerm x .zero) .zero)
  let p' : Term := .app appendComb (.pair (consTerm cA p) .zero)
  have hThNe : DerivCtx Γ (.neg (.eq (.app thComb d) .zero)) :=
    DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm .hyp2) .hyp0) .hyp3
  have hRun : DerivCtx Γ (.eq (.app (iterComb stepProofComb) (.pair (init tr) s))
      (.succ (.pair .zero (consTerm cA p)))) :=
    DerivCtx.eqTrans4
      (DerivCtx.eqSymm (.ofDeriv (dRunProofUnfold s tr)))
      (DerivCtx.congApp runProofComb (.ofDeriv (dPairLeftRight d)))
      (.mp (.ofDeriv (dRunOfThNeZero d)) hThNe)
      (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl .zero)
        (DerivCtx.congSucc (DerivCtx.congPair .hyp1 (.eqRefl p)))))
  have hRunNe : DerivCtx Γ
      (.neg (.eq (.app (iterComb stepProofComb) (.pair (init tr) s)) .zero)) :=
    DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm hRun.shift) .hyp0) (.succNeZero _)
  have hPhase1 : DerivCtx Γ
      (.eq (.app (iterComb stepProofComb) (.pair (init seq) (.succ s)))
        (.succ (.pair (consTerm suCmd .zero) p'))) := by
    have h1 : Deriv (.eq (.app stepProofComb (init seq))
        (.app proofFrameComb (.pair (init tr) (.pair (consTerm suCmd .zero) .zero)))) :=
      dEqTrans3 (dStepProofCons seq .zero .zero) (dProofCmdSeq tr suCmd .zero .zero)
        (dEqSymm (dEqTrans (dProofFrameSucc (consTerm tr .zero) .zero (consTerm suCmd .zero) .zero)
          (dCongSucc (dCongPair (dEqTrans (dAppendCons tr .zero (consTerm suCmd .zero))
            (dCongSucc (dCongPair (.axRefl tr) (dAppendNil _)))) (dAppendNil .zero)))))
    exact DerivCtx.eqTrans4
      (.ofDeriv (dIterSuccLeft stepProofComb (init seq) s))
      (DerivCtx.congApp (iterComb stepProofComb) (DerivCtx.congPair (.ofDeriv h1) (.eqRefl s)))
      (.mp (.ofDeriv (dRunProofFrame (init tr) (.pair (consTerm suCmd .zero) .zero) s)) hRunNe)
      (DerivCtx.eqTrans3
        (DerivCtx.congApp proofFrameComb (DerivCtx.congPair hRun (.eqRefl _)))
        (.ofDeriv (dProofFrameSucc .zero (consTerm cA p) (consTerm suCmd .zero) .zero))
        (DerivCtx.congSucc (DerivCtx.congPair (.ofDeriv (dAppendNil _)) (.eqRefl _))))
  have hMemA : Deriv (.eq (.app memComb (.pair cA p')) .zero) :=
    dEqTrans (dCongApp memComb (dCongPair (.axRefl cA) (dAppendCons cA p .zero)))
      (.mp (dMemHead cA cA _) (.axRefl cA))
  have hPhase2 : DerivCtx Γ
      (.eq (.app stepProofComb (.succ (.pair (consTerm suCmd .zero) p')))
        (.succ (.pair .zero (consTerm (.app substFormComb (.pair cA (.pair v ct))) p')))) :=
    DerivCtx.eqTrans (.ofDeriv (dStepProofCons suCmd .zero p'))
      (.mp (.mp (.ofDeriv (dProofCmdSubst cA v ct .zero p')) (.ofDeriv hMemA)) .hyp0)
  have hSteps : Deriv (.eq (.app addComb (.pair s (numeral 2))) (.succ (.succ s))) :=
    dEqTrans3 (dAddSucc s (numeral 1)) (dCongSucc (dAddSucc s .zero))
      (dCongSucc (dCongSucc (dAddZero s)))
  have hMk : Deriv (.eq (.app mkSubstComb (.pair d (.pair cA (.pair v ct))))
      (.pair (.app addComb (.pair s (numeral 2))) seq)) := by
    have h := dAbstract2 (.pair (.app addComb (.pair (.app .left (.var 0)) (numeral 2)))
      (pCmdSeqTerm (.app .right (.var 0))
        (pCmdSubstTerm (.app .left (.var 1)) (.app .left (.app .right (.var 1)))
          (.app .right (.app .right (.var 1)))))) rfl d (.pair cA (.pair v ct))
    change Deriv (.eq (.app mkSubstComb (.pair d (.pair cA (.pair v ct)))) _) at h
    simp only [pCmdSeqTerm_subst2, pCmdSubstTerm_subst2, Term.subst2_var0, Term.subst2_var1,
      Term.subst2_pair, Term.subst2_app, eval_numeral_subst2] at h
    have hR := Deriv.axRightPair cA (.pair v ct)
    exact dEqTrans h (dCongPair (.axRefl _)
      (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axRefl tr)
        (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axLeftPair cA (.pair v ct))
          (dCongPair (dEqTrans (dCongApp .left hR) (.axLeftPair v ct))
            (dEqTrans (dCongApp .right hR) (.axRightPair v ct))))))))))
  have hRunTot : DerivCtx Γ
      (.eq (.app runProofComb (.app mkSubstComb (.pair d (.pair cA (.pair v ct)))))
        (.succ (.pair .zero (consTerm (.app substFormComb (.pair cA (.pair v ct))) p')))) :=
    DerivCtx.eqTrans4
      (DerivCtx.eqTrans (DerivCtx.congApp runProofComb (.ofDeriv hMk))
        (.ofDeriv (dRunProofUnfold _ seq)))
      (DerivCtx.congApp (iterComb stepProofComb) (DerivCtx.congPair (.eqRefl _) (.ofDeriv hSteps)))
      (DerivCtx.eqTrans (.ofDeriv (dIterSucc stepProofComb (init seq) (.succ s)))
        (DerivCtx.congApp stepProofComb hPhase1))
      hPhase2
  exact (DerivCtx.mp (.ofDeriv (dThOfRun _ _ p')) hRunTot).deduct.deduct.deduct.toDeriv

/-- Internal soundness of `mkIndComb` in `T`. -/
public def dThMkInd (dBase dStep cA v : Term) :
    Deriv (.imp (.neg (.eq (.app substFormComb (.pair cA (.pair v codeTermZeroTerm))) .zero))
      (.imp (.eq (.app thComb dBase) (.app substFormComb (.pair cA (.pair v codeTermZeroTerm))))
        (.imp (.eq (.app thComb dStep) (codeFormImpTerm cA (.app substFormComb
            (.pair cA (.pair v (codeTermSuccTerm (codeTermVarTerm v)))))))
          (.eq (.app thComb (.app mkIndComb (.pair (.pair dBase dStep) (.pair cA v)))) cA)))) := by
  let cBase := Term.app substFormComb (.pair cA (.pair v codeTermZeroTerm))
  let cStep := codeFormImpTerm cA (.app substFormComb
    (.pair cA (.pair v (codeTermSuccTerm (codeTermVarTerm v)))))
  let Γ : List Formula :=
    [.eq (.app thComb dStep) cStep, .eq (.app thComb dBase) cBase, .neg (.eq cBase .zero)]
  let s₁ := Term.app .left dBase
  let t₁ := Term.app .right dBase
  let s₂ := Term.app .left dStep
  let t₂ := Term.app .right dStep
  let p₁ := Term.app tailComb (.app .right (.app predComb (.app runProofComb dBase)))
  let p₂ := Term.app tailComb (.app .right (.app predComb (.app runProofComb dStep)))
  let inCmd := pCmdIndTerm cA v
  let seq2 := pCmdSeqTerm t₂ inCmd
  let seq1 := pCmdSeqTerm t₁ seq2
  let init (tr : Term) : Term := .succ (.pair (consTerm tr .zero) .zero)
  have hTh1Ne : DerivCtx Γ (.neg (.eq (.app thComb dBase) .zero)) :=
    DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm .hyp2) .hyp0) .hyp3
  have hTh2Ne : DerivCtx Γ (.neg (.eq (.app thComb dStep) .zero)) :=
    DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm .hyp1) .hyp0) (.succNeZero _)
  have hRun1 : DerivCtx Γ (.eq (.app (iterComb stepProofComb) (.pair (init t₁) s₁))
      (.succ (.pair .zero (consTerm cBase p₁)))) :=
    DerivCtx.eqTrans4
      (DerivCtx.eqSymm (.ofDeriv (dRunProofUnfold s₁ t₁)))
      (DerivCtx.congApp runProofComb (.ofDeriv (dPairLeftRight dBase)))
      (.mp (.ofDeriv (dRunOfThNeZero dBase)) hTh1Ne)
      (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl .zero)
        (DerivCtx.congSucc (DerivCtx.congPair .hyp1 (.eqRefl p₁)))))
  have hRun2 : DerivCtx Γ (.eq (.app (iterComb stepProofComb) (.pair (init t₂) s₂))
      (.succ (.pair .zero (consTerm cStep p₂)))) :=
    DerivCtx.eqTrans4
      (DerivCtx.eqSymm (.ofDeriv (dRunProofUnfold s₂ t₂)))
      (DerivCtx.congApp runProofComb (.ofDeriv (dPairLeftRight dStep)))
      (.mp (.ofDeriv (dRunOfThNeZero dStep)) hTh2Ne)
      (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl .zero)
        (DerivCtx.congSucc (DerivCtx.congPair .hyp0 (.eqRefl p₂)))))
  have hRun1Ne : DerivCtx Γ
      (.neg (.eq (.app (iterComb stepProofComb) (.pair (init t₁) s₁)) .zero)) :=
    DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm hRun1.shift) .hyp0) (.succNeZero _)
  have hRun2Ne : DerivCtx Γ
      (.neg (.eq (.app (iterComb stepProofComb) (.pair (init t₂) s₂)) .zero)) :=
    DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm hRun2.shift) .hyp0) (.succNeZero _)
  let p₁' : Term := .app appendComb (.pair (consTerm cBase p₁) .zero)
  let stMid1 : Term := .succ (.pair (consTerm seq2 .zero) p₁')
  let pAll : Term := .app appendComb (.pair (consTerm cStep p₂) p₁')
  have hPhase1 : DerivCtx Γ
      (.eq (.app (iterComb stepProofComb) (.pair (init seq1) (.succ s₁))) stMid1) := by
    have h1 : Deriv (.eq (.app stepProofComb (init seq1))
        (.app proofFrameComb (.pair (init t₁) (.pair (consTerm seq2 .zero) .zero)))) :=
      dEqTrans3 (dStepProofCons seq1 .zero .zero) (dProofCmdSeq t₁ seq2 .zero .zero)
        (dEqSymm (dEqTrans (dProofFrameSucc (consTerm t₁ .zero) .zero (consTerm seq2 .zero) .zero)
          (dCongSucc (dCongPair (dEqTrans (dAppendCons t₁ .zero (consTerm seq2 .zero))
            (dCongSucc (dCongPair (.axRefl t₁) (dAppendNil _)))) (dAppendNil .zero)))))
    exact DerivCtx.eqTrans4
      (.ofDeriv (dIterSuccLeft stepProofComb (init seq1) s₁))
      (DerivCtx.congApp (iterComb stepProofComb) (DerivCtx.congPair (.ofDeriv h1) (.eqRefl s₁)))
      (.mp (.ofDeriv (dRunProofFrame (init t₁) (.pair (consTerm seq2 .zero) .zero) s₁)) hRun1Ne)
      (DerivCtx.eqTrans3
        (DerivCtx.congApp proofFrameComb (DerivCtx.congPair hRun1 (.eqRefl _)))
        (.ofDeriv (dProofFrameSucc .zero (consTerm cBase p₁) (consTerm seq2 .zero) .zero))
        (DerivCtx.congSucc (DerivCtx.congPair (.ofDeriv (dAppendNil _)) (.eqRefl _))))
  have hPhase2 : DerivCtx Γ
      (.eq (.app (iterComb stepProofComb) (.pair stMid1 (.succ s₂)))
        (.succ (.pair (consTerm inCmd .zero) pAll))) := by
    have h1 : Deriv (.eq (.app stepProofComb stMid1)
        (.app proofFrameComb (.pair (init t₂) (.pair (consTerm inCmd .zero) p₁')))) :=
      dEqTrans3 (dStepProofCons seq2 .zero p₁') (dProofCmdSeq t₂ inCmd .zero p₁')
        (dEqSymm (dEqTrans (dProofFrameSucc (consTerm t₂ .zero) .zero (consTerm inCmd .zero) p₁')
          (dCongSucc (dCongPair (dEqTrans (dAppendCons t₂ .zero (consTerm inCmd .zero))
            (dCongSucc (dCongPair (.axRefl t₂) (dAppendNil _)))) (dAppendNil p₁')))))
    exact DerivCtx.eqTrans4
      (.ofDeriv (dIterSuccLeft stepProofComb stMid1 s₂))
      (DerivCtx.congApp (iterComb stepProofComb) (DerivCtx.congPair (.ofDeriv h1) (.eqRefl s₂)))
      (.mp (.ofDeriv (dRunProofFrame (init t₂) (.pair (consTerm inCmd .zero) p₁') s₂)) hRun2Ne)
      (DerivCtx.eqTrans3
        (DerivCtx.congApp proofFrameComb (DerivCtx.congPair hRun2 (.eqRefl _)))
        (.ofDeriv (dProofFrameSucc .zero (consTerm cStep p₂) (consTerm inCmd .zero) p₁'))
        (DerivCtx.congSucc (DerivCtx.congPair (.ofDeriv (dAppendNil _)) (.eqRefl _))))
  have hMemBase : Deriv (.eq (.app memComb (.pair cBase pAll)) .zero) :=
    .mp (dMemAppendRight cBase (consTerm cStep p₂) p₁')
      (dEqTrans (dCongApp memComb (dCongPair (.axRefl cBase) (dAppendCons cBase p₁ .zero)))
        (.mp (dMemHead cBase cBase _) (.axRefl cBase)))
  have hMemStep : Deriv (.eq (.app memComb (.pair cStep pAll)) .zero) :=
    dEqTrans (dCongApp memComb (dCongPair (.axRefl _) (dAppendCons cStep p₂ p₁')))
      (.mp (dMemHead _ _ _) (.axRefl _))
  have hPhase3 : Deriv (.eq (.app stepProofComb (.succ (.pair (consTerm inCmd .zero) pAll)))
      (.succ (.pair .zero (consTerm cA pAll)))) :=
    dEqTrans (dStepProofCons inCmd .zero pAll)
      (.mp (.mp (dProofCmdInd cA v .zero pAll) hMemBase) hMemStep)
  have hSteps : Deriv (.eq (.app addComb (.pair (.app addComb (.pair s₁ s₂)) (numeral 3)))
      (.succ (.app addComb (.pair (.succ s₁) (.succ s₂))))) :=
    dEqTrans4
      (dAddSucc _ (numeral 2))
      (dCongSucc (dAddSucc _ (numeral 1)))
      (dCongSucc (dCongSucc (dAddSucc _ .zero)))
      (dCongSucc (dEqTrans3 (dCongSucc (dCongSucc (dAddZero _)))
        (dCongSucc (dEqSymm (dAddSucc s₁ s₂)))
        (dEqSymm (dSuccAdd s₁ (.succ s₂)))))
  have hMk : Deriv (.eq (.app mkIndComb (.pair (.pair dBase dStep) (.pair cA v)))
      (.pair (.app addComb (.pair (.app addComb (.pair s₁ s₂)) (numeral 3))) seq1)) := by
    have h := dAbstract2 (.pair
      (.app addComb (.pair (.app addComb (.pair (.app .left (.app .left (.var 0)))
        (.app .left (.app .right (.var 0))))) (numeral 3)))
      (pCmdSeqTerm (.app .right (.app .left (.var 0)))
        (pCmdSeqTerm (.app .right (.app .right (.var 0)))
          (pCmdIndTerm (.app .left (.var 1)) (.app .right (.var 1)))))) rfl
      (.pair dBase dStep) (.pair cA v)
    change Deriv (.eq (.app mkIndComb (.pair (.pair dBase dStep) (.pair cA v))) _) at h
    simp only [pCmdSeqTerm_subst2, pCmdIndTerm_subst2, Term.subst2_var0, Term.subst2_var1,
      Term.subst2_pair, Term.subst2_app, eval_numeral_subst2] at h
    exact dEqTrans h (dCongPair
      (dCongApp addComb (dCongPair
        (dCongApp addComb (dCongPair (dCongApp .left (.axLeftPair dBase dStep))
          (dCongApp .left (.axRightPair dBase dStep)))) (.axRefl _)))
      (dCongSucc (dCongPair (.axRefl _) (dCongPair (dCongApp .right (.axLeftPair dBase dStep))
        (dCongSucc (dCongPair (.axRefl _) (dCongPair (dCongApp .right (.axRightPair dBase dStep))
          (dCongSucc (dCongPair (.axRefl _)
            (dCongPair (.axLeftPair cA v) (.axRightPair cA v)))))))))))
  have hRunTot : DerivCtx Γ
      (.eq (.app runProofComb (.app mkIndComb (.pair (.pair dBase dStep) (.pair cA v))))
        (.succ (.pair .zero (consTerm cA pAll)))) :=
    DerivCtx.eqTrans4
      (DerivCtx.eqTrans (DerivCtx.congApp runProofComb (.ofDeriv hMk))
        (.ofDeriv (dRunProofUnfold _ seq1)))
      (DerivCtx.congApp (iterComb stepProofComb) (DerivCtx.congPair (.eqRefl _) (.ofDeriv hSteps)))
      (DerivCtx.eqTrans3 (.ofDeriv (dIterSucc stepProofComb (init seq1) _))
        (DerivCtx.congApp stepProofComb
          (.ofDeriv (dIterAdd stepProofComb (init seq1) (.succ s₁) (.succ s₂))))
        (DerivCtx.congApp stepProofComb (DerivCtx.eqTrans
          (DerivCtx.congApp (iterComb stepProofComb) (DerivCtx.congPair hPhase1 (.eqRefl _)))
          hPhase2)))
      (.ofDeriv hPhase3)
  exact (DerivCtx.mp (.ofDeriv (dThOfRun _ cA pAll)) hRunTot).deduct.deduct.deduct.toDeriv

/-! ### Section 3: Compiling Derivations, `dThDeriv`, and Theorem 13 -/

/-- Compile a Lean `Deriv A` derivation into its natural-number proof code `⟨steps, tree⟩`. -/
public def compileDeriv : {A : Formula} → Deriv A → Nat
  | _, .mp (A := A) (B := B) d₁ d₂ =>
      evalFun mkMPComb (cantorPair (cantorPair (compileDeriv d₂) (compileDeriv d₁))
        (cantorPair (codeFormula A) (codeFormula B)))
  | _, .subst (A := A) v t d =>
      evalFun mkSubstComb (cantorPair (compileDeriv d)
        (cantorPair (codeFormula A) (cantorPair v (codeTerm t))))
  | _, .ind (A := A) v dBase dStep =>
      evalFun mkIndComb (cantorPair (cantorPair (compileDeriv dBase) (compileDeriv dStep))
        (cantorPair (codeFormula A) v))
  | _, d =>
      match axSpecOf d with
      | some spec => evalFun mkAxComb spec
      | none => 0

private theorem compileDeriv_ax_eval {A : Formula} (d : Deriv A) (spec : Nat)
    (hspec : axSpecOf d = some spec) (hComp : compileDeriv d = evalFun mkAxComb spec) :
    evalFun thComb (compileDeriv d) = codeFormula A := by
  rw [hComp]
  have hAx := evalFun_axComb_axSpecOf d spec hspec
  have h := (dThMkAx (numeral spec)).sound (fun _ ↦ 0)
  simp only [evalForm_imp, evalForm_neg, evalForm_eq, evalTerm_app, evalTerm_numeral,
    evalTerm_zero] at h
  rw [hAx] at h
  exact h (codeFormula_ne_zero A)

/-- Completeness of `thComb` on compiled derivations: `thComb (compileDeriv d) = codeFormula A`. -/
public theorem evalFun_thComb_compileDeriv {A : Formula} (d : Deriv A) :
    evalFun thComb (compileDeriv d) = codeFormula A := by
  induction d with
  | mp d₁ d₂ ih₁ ih₂ =>
    rename_i A B
    have h := (dThMkMP (numeral (compileDeriv d₂)) (numeral (compileDeriv d₁))
      (numeral (codeFormula A)) (numeral (codeFormula B))).sound (fun _ ↦ 0)
    simp only [evalForm_imp, evalForm_neg, evalForm_eq, evalTerm_app, evalTerm_pair,
      evalTerm_numeral, evalTerm_zero, evalTerm_codeFormImpTerm] at h
    exact h (codeFormula_ne_zero A) ih₂ (by rw [ih₁, codeFormula_imp, tagCode_eq])
  | subst v t d ih =>
    rename_i A
    have h := (dThMkSubst (numeral (compileDeriv d)) (numeral (codeFormula A))
      (numeral v) (numeral (codeTerm t))).sound (fun _ ↦ 0)
    simp only [evalForm_imp, evalForm_neg, evalForm_eq, evalTerm_app, evalTerm_pair,
      evalTerm_numeral, evalTerm_zero] at h
    have hRes := h (codeFormula_ne_zero A) ih (evalFun_isTermComb_codeTerm t)
    simpa only [compileDeriv, evalFun_substFormComb] using hRes
  | ind v dBase dStep ihBase ihStep =>
    rename_i A
    have h := (dThMkInd (numeral (compileDeriv dBase)) (numeral (compileDeriv dStep))
      (numeral (codeFormula A)) (numeral v)).sound (fun _ ↦ 0)
    simp only [evalForm_imp, evalForm_neg, evalForm_eq, evalTerm_app, evalTerm_pair,
      evalTerm_numeral, evalTerm_zero, evalTerm_codeFormImpTerm, evalTerm_codeTermZeroTerm,
        evalTerm_codeTermSuccTerm, evalTerm_codeTermVarTerm] at h
    have hZero : cantorPair 0 0 + 1 = codeTerm .zero := by
      simp only [codeTerm_zero, tagCode_eq]
    have hSuccVar : cantorPair 2 (cantorPair 1 v + 1) + 1 = codeTerm (.succ (.var v)) := by
      simp only [codeTerm_succ, codeTerm_var, tagCode_eq]
    rw [hZero, hSuccVar, evalFun_substFormComb, evalFun_substFormComb] at h
    exact h (codeFormula_ne_zero _) ihBase (by rw [ihStep, codeFormula_imp, tagCode_eq])
  | _ => exact compileDeriv_ax_eval _ _ rfl rfl

/-- Internalized derivability fact: for every `d : Deriv A`,
`T ⊢ thComb (k_{compileDeriv d}) = k_{codeFormula A}`. -/
public def dThDeriv {A : Formula} (d : Deriv A) :
    Deriv (.eq (.app thComb (numeral (compileDeriv d))) (numeral (codeFormula A))) :=
  dEqTrans (evalFun_numeral thComb (compileDeriv d))
    (by rw [evalFun_thComb_compileDeriv d]; exact .axRefl _)

/-- Combinator realizing Theorem 13: maps `x` to a proof code of `A[v := num x]`. -/
public def substNumProofComb {A : Formula} (d : Deriv A) (v : Nat := 0) : Fun :=
  abstract (.app mkSubstComb (.pair (numeral (compileDeriv d))
    (.pair (numeral (codeFormula A)) (.pair (numeral v) (.app numComb (.var 0))))))

/-- Theorem 13 (Coquand / Guard): for every derivation `d : Deriv A`, variable `v`, and term `x`,
`T ⊢ thComb (substNumProofComb d v · x) = code (A[v := num x])`. -/
public def dTheorem13 {A : Formula} (d : Deriv A) (v : Nat) (x : Term) :
    Deriv (.eq (.app thComb (.app (substNumProofComb d v) x))
      (codeFormWithSubst A v (.app numComb x))) := by
  have hOnly : (Term.app mkSubstComb (.pair (numeral (compileDeriv d))
      (.pair (numeral (codeFormula A)) (.pair (numeral v) (.app numComb (.var 0)))))).onlyVar0 =
      true := by
    simp only [Term.onlyVar0_var, Term.onlyVar0_pair, Term.onlyVar0_app, numeral_onlyVar0]; rfl
  have hAbs : Deriv (.eq (.app (substNumProofComb d v) x)
      (.app mkSubstComb (.pair (numeral (compileDeriv d))
        (.pair (numeral (codeFormula A)) (.pair (numeral v) (.app numComb x)))))) := by
    have h := dAbstract _ hOnly x
    simpa only [substNumProofComb, Term.subst_zero, Term.subst_var, Term.subst_succ,
      Term.subst_pair, Term.subst_app, ↓reduceIte, eval_numeral_subst] using h
  have hSub := Deriv.mp (Deriv.mp (Deriv.mp
      (dThMkSubst (numeral (compileDeriv d)) (numeral (codeFormula A))
        (numeral v) (.app numComb x))
      (dNumeralNe (codeFormula_ne_zero A))) (dThDeriv d)) (dIsTermNum x)
  exact dEqTrans3 (dCongApp thComb hAbs) hSub (dSubstFormConcrete A v (.app numComb x))

/-! ### Section 4: Meta-Level Soundness of `thComb` -/

private theorem evalFun_andComb_eq_zero (a b : Nat) :
    evalFun andComb (cantorPair a b) = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hL := (dAndLeft (numeral a) (numeral b)).sound (fun _ ↦ 0)
    have hR := (dAndRight (numeral a) (numeral b)).sound (fun _ ↦ 0)
    simp only [evalForm_imp, evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_zero,
      evalTerm_numeral] at hL hR
    exact ⟨hL h, hR h⟩
  · rintro ⟨rfl, rfl⟩
    have hI := (dAndIntro .zero .zero).sound (fun _ ↦ 0)
    simp only [evalForm_imp, evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_zero] at hI
    exact hI trivial trivial

private def AllProved (p : Nat) : Prop :=
  ∀ c, evalFun memComb (cantorPair c p) = 0 → ∃ B : Formula, codeFormula B = c ∧ Thm B

private theorem evalFun_memComb_zero (c : Nat) :
    evalFun memComb (cantorPair c 0) = 1 := by
  have h := (dMemNil (numeral c)).sound (fun _ ↦ 0)
  simpa only [evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_zero, evalTerm_succ,
    evalTerm_numeral] using h

private theorem evalFun_memComb_cons_iff (c h t : Nat) :
    evalFun memComb (cantorPair c (consCode h t)) = 0 ↔
      c = h ∨ evalFun memComb (cantorPair c t) = 0 := by
  constructor
  · intro hm
    by_cases hch : c = h
    · exact Or.inl hch
    · right
      have hne := (dMemConsNe (numeral c) (numeral h) (numeral t)).sound (fun _ ↦ 0)
      simp only [evalForm_imp, evalForm_neg, evalForm_eq, evalTerm_app, evalTerm_pair,
        evalTerm_consTerm, evalTerm_numeral] at hne
      rw [← consCode_eq] at hne
      rw [← hne (Ne.symm hch), hm]
  · rintro (rfl | ht)
    · have hh := (dMemHead (numeral c) (numeral c) (numeral t)).sound (fun _ ↦ 0)
      simp only [evalForm_imp, evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_consTerm,
        evalTerm_zero, evalTerm_numeral] at hh
      simpa only [consCode_eq] using hh trivial
    · have htl := (dMemTail (numeral c) (numeral h) (numeral t)).sound (fun _ ↦ 0)
      simp only [evalForm_imp, evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_consTerm,
        evalTerm_zero, evalTerm_numeral] at htl
      simpa only [consCode_eq] using htl ht

private theorem allProved_zero : AllProved 0 := by
  intro c hc
  rw [evalFun_memComb_zero] at hc
  exact absurd hc (by decide)

private theorem allProved_cons {c p : Nat} (hp : AllProved p) {B : Formula}
    (hB : codeFormula B = c) (hThm : Thm B) : AllProved (consCode c p) := by
  intro x hx
  rcases (evalFun_memComb_cons_iff x c p).1 hx with rfl | htail
  · exact ⟨B, hB, hThm⟩
  · exact hp x htail

private theorem decode_imp_code {F : Formula} {cA cB : Nat}
    (hF : codeFormula F = tagCode 4 (cantorPair cA cB)) :
    ∃ A B : Formula, F = .imp A B ∧ codeFormula A = cA ∧ codeFormula B = cB := by
  cases F with
  | eq t₁ t₂ =>
    simp only [codeFormula_eq, tagCode_eq] at hF
    have h1 := congrArg (fun n ↦ cantorLeft (n - 1)) hF
    simp only [Nat.add_sub_cancel, cantorLeft_cantorPair] at h1
    omega
  | neg A =>
    simp only [codeFormula_neg, tagCode_eq] at hF
    have h1 := congrArg (fun n ↦ cantorLeft (n - 1)) hF
    simp only [Nat.add_sub_cancel, cantorLeft_cantorPair] at h1
    omega
  | imp A B =>
    simp only [codeFormula_imp, tagCode_eq] at hF
    have h1 := congrArg (fun n ↦ cantorRight (n - 1)) hF
    simp only [Nat.add_sub_cancel, cantorRight_cantorPair] at h1
    exact ⟨A, B, rfl,
      by simpa only [cantorLeft_cantorPair] using congrArg cantorLeft h1,
      by simpa only [cantorRight_cantorPair] using congrArg cantorRight h1⟩

private def StateSound (st : Nat) : Prop :=
  st = 0 ∨ AllProved (cantorRight (st - 1))

private theorem stateSound_stepProof {st : Nat} (h : StateSound st) :
    StateSound (evalFun stepProofComb st) := by
  rcases h with rfl | hp
  · left
    have h0 := dStepProofErr.sound (fun _ ↦ 0)
    simpa only [evalForm_eq, evalTerm_app, evalTerm_zero] using h0
  · cases st with
    | zero =>
      left
      have h0 := dStepProofErr.sound (fun _ ↦ 0)
      simpa only [evalForm_eq, evalTerm_app, evalTerm_zero] using h0
    | succ body =>
      simp only [Nat.add_sub_cancel] at hp
      have hPair : cantorPair (cantorLeft body) (cantorRight body) = body :=
        cantorPair_cantorLeft_cantorRight body
      generalize cantorLeft body = work at hPair
      generalize cantorRight body = p at hPair hp
      subst hPair
      cases work with
      | zero =>
        left
        have h0 := (dStepProofEmpty (numeral p)).sound (fun _ ↦ 0)
        simpa only [evalForm_eq, evalTerm_app, evalTerm_succ, evalTerm_pair, evalTerm_zero,
          evalTerm_numeral] using h0
      | succ wb =>
        have hWb : cantorPair (cantorLeft wb) (cantorRight wb) = wb :=
          cantorPair_cantorLeft_cantorRight wb
        generalize cantorLeft wb = cmd at hWb
        generalize cantorRight wb = w at hWb
        subst hWb
        have hCons := (dStepProofCons (numeral cmd) (numeral w) (numeral p)).sound (fun _ ↦ 0)
        simp only [evalForm_eq, evalTerm_app, evalTerm_succ, evalTerm_pair, evalTerm_consTerm,
          evalTerm_numeral] at hCons
        rw [hCons]
        cases cmd with
        | zero =>
          left
          have h0 := (dProofCmdZero (numeral w) (numeral p)).sound (fun _ ↦ 0)
          simpa only [evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_zero,
            evalTerm_numeral] using h0
        | succ cb =>
          have hCb : cantorPair (cantorLeft cb) (cantorRight cb) = cb :=
            cantorPair_cantorLeft_cantorRight cb
          generalize cantorLeft cb = tag at hCb
          generalize cantorRight cb = args at hCb
          subst hCb
          have hTag := (dProofCmdTag (numeral tag) (numeral args) (numeral w) (numeral p)).sound
            (fun _ ↦ 0)
          simp only [evalForm_eq, evalTerm_app, evalTerm_succ, evalTerm_pair, evalTerm_zero,
            evalTerm_numeral, evalTerm_consTerm, evalTerm_codeFormImpTerm,
              evalTerm_codeTermZeroTerm, evalTerm_codeTermSuccTerm, evalTerm_codeTermVarTerm,
                evalFun_ifZeroComb, evalFun_eq0Comb, evalFun_left, evalFun_right,
                  evalFun_andComb_eq_zero] at hTag
          rw [hTag]
          match tag with
          | 0 =>
            simp only [↓reduceIte]
            by_cases hax : evalFun axComb args = 0
            · left; simp only [hax, ↓reduceIte]
            · right
              simp only [hax, ↓reduceIte, Nat.add_sub_cancel, cantorRight_cantorPair]
              obtain ⟨A, hA, hThm⟩ := axComb_sound args hax
              rw [← consCode_eq]
              exact allProved_cons hp hA.symm hThm
          | 1 =>
            right
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.sub_self, Nat.add_zero,
              Nat.add_sub_cancel, cantorRight_cantorPair]
            exact hp
          | 2 =>
            have h1 : (2 - 1) + (1 - 2) ≠ 0 := by decide
            simp only [Nat.succ_ne_zero, ↓reduceIte, h1, Nat.sub_self, Nat.add_zero]
            by_cases hc : evalFun memComb (cantorPair (cantorLeft args) p) = 0 ∧
                evalFun memComb (cantorPair (cantorPair 4 (cantorPair (cantorLeft args)
                  (cantorRight args)) + 1) p) = 0
            · right
              rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
              simp only [Nat.add_sub_cancel, cantorRight_cantorPair]
              obtain ⟨A, hA, ⟨dA⟩⟩ := hp (cantorLeft args) hc.1
              obtain ⟨F, hF, ⟨dF⟩⟩ := hp _ hc.2
              rw [← tagCode_eq] at hF
              obtain ⟨A', B, rfl, hA', hB⟩ := decode_imp_code hF
              have hEqA : A' = A := codeFormula_injective (hA'.trans hA.symm)
              subst hEqA
              rw [← consCode_eq]
              exact allProved_cons hp hB ⟨.mp dF dA⟩
            · left; rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
          | 3 =>
            have h1 : (3 - 1) + (1 - 3) ≠ 0 := by decide
            have h2 : (3 - 2) + (2 - 3) ≠ 0 := by decide
            simp only [Nat.succ_ne_zero, ↓reduceIte, h1, h2, Nat.sub_self, Nat.add_zero]
            by_cases hc : evalFun memComb (cantorPair (cantorLeft args) p) = 0 ∧
                evalFun isTermComb (cantorRight (cantorRight args)) = 0
            · right
              rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
              simp only [Nat.add_sub_cancel, cantorRight_cantorPair]
              obtain ⟨A, hA, ⟨dA⟩⟩ := hp (cantorLeft args) hc.1
              obtain ⟨t, ht⟩ := (evalFun_isTermComb_eq_zero_iff _).1 hc.2
              have hSub : codeFormula (A.subst (cantorLeft (cantorRight args)) t) =
                  evalFun substFormComb (cantorPair (cantorLeft args)
                    (cantorPair (cantorLeft (cantorRight args)) (cantorRight (cantorRight args))))
                      := by
                rw [← hA, ← ht, evalFun_substFormComb]
              rw [← consCode_eq]
              exact allProved_cons hp hSub ⟨.subst _ t dA⟩
            · left; rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
          | 4 =>
            have h1 : (4 - 1) + (1 - 4) ≠ 0 := by decide
            have h2 : (4 - 2) + (2 - 4) ≠ 0 := by decide
            have h3 : (4 - 3) + (3 - 4) ≠ 0 := by decide
            simp only [Nat.succ_ne_zero, ↓reduceIte, h1, h2, h3, Nat.sub_self, Nat.add_zero]
            by_cases hc : evalFun memComb (cantorPair (evalFun substFormComb
                (cantorPair (cantorLeft args) (cantorPair (cantorRight args)
                  (cantorPair 0 0 + 1)))) p) = 0 ∧
                evalFun memComb (cantorPair (cantorPair 4 (cantorPair (cantorLeft args)
                  (evalFun substFormComb (cantorPair (cantorLeft args)
                    (cantorPair (cantorRight args)
                      (cantorPair 2 (cantorPair 1 (cantorRight args) + 1) + 1))))) + 1) p) = 0
            · right
              rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
              simp only [Nat.add_sub_cancel, cantorRight_cantorPair]
              obtain ⟨F, hF, ⟨dStep⟩⟩ := hp _ hc.2
              rw [← tagCode_eq] at hF
              obtain ⟨A, B, rfl, hA, hB⟩ := decode_imp_code hF
              have hSuccVar : cantorPair 2 (cantorPair 1 (cantorRight args) + 1) + 1 =
                  codeTerm (.succ (.var (cantorRight args))) := by
                simp only [codeTerm_succ, codeTerm_var, tagCode_eq]
              have hZero : cantorPair 0 0 + 1 = codeTerm .zero := by
                simp only [codeTerm_zero, tagCode_eq]
              rw [← hA, hSuccVar, evalFun_substFormComb] at hB
              have hEqB : B = A.subst (cantorRight args) (.succ (.var (cantorRight args))) :=
                codeFormula_injective hB
              subst hEqB
              obtain ⟨A₀, hA₀, ⟨dBase⟩⟩ := hp _ hc.1
              rw [← hA, hZero, evalFun_substFormComb] at hA₀
              have hEqA0 : A₀ = A.subst (cantorRight args) .zero := codeFormula_injective hA₀
              subst hEqA0
              rw [← consCode_eq]
              exact allProved_cons hp hA ⟨.ind (cantorRight args) dBase dStep⟩
            · left; rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
          | k + 5 =>
            have h1 : (k + 5 - 1) + (1 - (k + 5)) ≠ 0 := by omega
            have h2 : (k + 5 - 2) + (2 - (k + 5)) ≠ 0 := by omega
            have h3 : (k + 5 - 3) + (3 - (k + 5)) ≠ 0 := by omega
            have h4 : (k + 5 - 4) + (4 - (k + 5)) ≠ 0 := by omega
            left
            simp only [Nat.succ_ne_zero, ↓reduceIte, h1, h2, h3, h4]

/-- Meta-level soundness of `thComb`: whenever `evalFun thComb d = codeFormula A`, `A` is a
theorem of `T`. -/
public theorem thComb_sound (d : Nat) (A : Formula) (h : evalFun thComb d = codeFormula A) :
    Thm A := by
  have hUnf := (dThUnfold (numeral d)).sound (fun _ ↦ 0)
  simp only [evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_zero, evalTerm_numeral,
    evalFun_ifZeroComb, evalFun_predComb, evalFun_left, evalFun_right] at hUnf
  rw [hUnf] at h
  have hNe : codeFormula A ≠ 0 := codeFormula_ne_zero A
  generalize hStDef : evalFun runProofComb d = st at h
  have hSound : StateSound st := by
    rw [← hStDef]
    have hPair : cantorPair (cantorLeft d) (cantorRight d) = d :=
      cantorPair_cantorLeft_cantorRight d
    rw [← hPair]
    have hRun := (dRunProofUnfold (numeral (cantorLeft d)) (numeral (cantorRight d))).sound
      (fun _ ↦ 0)
    simp only [evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_succ, evalTerm_consTerm,
      evalTerm_zero, evalTerm_numeral, evalFun_iterComb] at hRun
    rw [hRun]
    have hInit : StateSound (cantorPair (cantorPair (cantorRight d) 0 + 1) 0 + 1) := by
      right
      simp only [Nat.add_sub_cancel, cantorRight_cantorPair]
      exact allProved_zero
    clear hRun hPair hStDef h
    induction (cantorLeft d) with
    | zero => simpa only [natIter_zero] using hInit
    | succ n ih =>
      rw [natIter_succ]
      exact stateSound_stepProof ih
  cases st with
  | zero =>
    simp only [↓reduceIte] at h
    exact absurd h.symm hNe
  | succ body =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h
    rcases hSound with h0 | hp
    · exact absurd h0 (Nat.succ_ne_zero _)
    · simp only [Nat.add_sub_cancel] at hp
      by_cases hw : cantorLeft body = 0
      · simp only [hw, ↓reduceIte] at h
        generalize hpDef : cantorRight body = p at h hp
        cases p with
        | zero =>
          rw [evalFun_headComb_zero] at h
          exact absurd h.symm hNe
        | succ pb =>
          have hPb : cantorPair (cantorLeft pb) (cantorRight pb) = pb :=
            cantorPair_cantorLeft_cantorRight pb
          have hHead := (dHeadCons (numeral (cantorLeft pb)) (numeral (cantorRight pb))).sound
            (fun _ ↦ 0)
          simp only [evalForm_eq, evalTerm_app, evalTerm_consTerm, evalTerm_numeral] at hHead
          rw [hPb] at hHead
          rw [hHead] at h
          have hMem : evalFun memComb (cantorPair (codeFormula A) (pb + 1)) = 0 := by
            rw [← h, ← hPb, ← consCode_eq]
            exact (evalFun_memComb_cons_iff _ _ _).2 (Or.inl (cantorLeft_cantorPair _ _))
          obtain ⟨B, hB, hThm⟩ := hp (codeFormula A) hMem
          have hEq : B = A := codeFormula_injective hB
          exact hEq ▸ hThm
      · simp only [hw, ↓reduceIte] at h
        exact absurd h.symm hNe

end

end Papers.arxiv_2606_12462
