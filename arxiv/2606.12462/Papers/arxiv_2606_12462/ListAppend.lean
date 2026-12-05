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

public import Papers.arxiv_2606_12462.Arithmetic

/-!
# Object-Level List Append, Membership Framing, First-Hit Search, and Strict Stack Framing

Constructs `dropComb`, `lenComb`, and `appendComb` inside Guard's Basic Recursive Arithmetic `T`
and proves their exact recursive laws `append O l₂ = l₂` and
`append (cons h t) l₂ = cons h (append t l₂)` without accumulator-varying induction.
Also establishes list-membership monotonicity under append (`dMemAppendLeft`, `dMemAppendRight`),
primitive recursive boolean connectives (`notComb`, `andComb`, `orComb`, `ltComb`),
the least-witness search combinator `firstHitComb`, and the generic strict stack-framing theorem
`dStrictFrame` reused by the AST well-formedness, substitution, proof-verifier, and CK-machine
evaluators.

## Main definitions

- `dropComb`, `lenComb`, `appendComb`
- `notComb`, `andComb`, `orComb`, `ltComb`
- `firstHitComb`

## Main results

- `dDropZero`, `dDropConsSucc`, `dLenNil`, `dLenCons`, `dLenDrop`
- `dAppendNil`, `dAppendCons`, `evalFun_appendComb`
- `dMemAppendLeft`, `dMemAppendRight`
- `dFirstHitLe`, `dFirstHitSound`, `dFirstHitMinimal`, `dFirstHitComplete`
- `dStrictFrame`
-/

public section

namespace Papers.arxiv_2606_12462

/-! ### Section 1: List Drop and Length Inside `T` -/

/-- One-step safe tail combinator: `O ↦ O`, `cons h t ↦ t`. -/
public def safeTailComb : Fun :=
  abstract (.app ifZeroComb (.pair (.pair .zero (.app tailComb (.var 0))) (.var 0)))

/-- `safeTailComb · O = O` in `T`. -/
public def dSafeTailNil : Deriv (.eq (.app safeTailComb .zero) .zero) :=
  dEqTrans (dAbstract _ rfl .zero) (dIfZeroZero _ _)

/-- `safeTailComb · (consTerm h t) = t` in `T`. -/
public def dSafeTailCons (h t : Term) :
    Deriv (.eq (.app safeTailComb (consTerm h t)) t) :=
  dEqTrans3 (dAbstract _ rfl (consTerm h t)) (dIfZeroSucc _ _ _) (dTailCons h t)

/-- `n`-fold drop combinator `dropComb ⟨l, n⟩`. -/
public def dropComb : Fun := iterComb safeTailComb

/-- `dropComb ⟨l, O⟩ = l` in `T`. -/
public def dDropZero (l : Term) : Deriv (.eq (.app dropComb (.pair l .zero)) l) :=
  dIterZero safeTailComb l

/-- `dropComb ⟨l, s n⟩ = safeTailComb (dropComb ⟨l, n⟩)` in `T`. -/
public def dDropSucc (l n : Term) :
    Deriv (.eq (.app dropComb (.pair l (.succ n)))
      (.app safeTailComb (.app dropComb (.pair l n)))) :=
  dIterSucc safeTailComb l n

/-- `dropComb ⟨cons h t, s n⟩ = dropComb ⟨t, n⟩` in `T`. -/
public def dDropConsSucc (h t n : Term) :
    Deriv (.eq (.app dropComb (.pair (consTerm h t) (.succ n))) (.app dropComb (.pair t n))) :=
  dEqTrans (dIterSuccLeft safeTailComb (consTerm h t) n)
    (dCongApp dropComb (dCongPair (dSafeTailCons h t) (.axRefl n)))

/-- One-step length scanner on state `⟨l, acc⟩`. -/
public def lenStepComb : Fun :=
  abstract2 (.app ifZeroComb (.pair
    (.pair (.pair .zero (.var 1)) (.pair (.app tailComb (.var 0)) (.succ (.var 1))))
    (.var 0)))

/-- `lenStepComb ⟨O, acc⟩ = ⟨O, acc⟩` in `T`. -/
public def dLenStepNil (acc : Term) :
    Deriv (.eq (.app lenStepComb (.pair .zero acc)) (.pair .zero acc)) :=
  dEqTrans (dAbstract2 _ rfl .zero acc) (dIfZeroZero _ _)

/-- `lenStepComb ⟨cons h t, acc⟩ = ⟨t, s acc⟩` in `T`. -/
public def dLenStepCons (h t acc : Term) :
    Deriv (.eq (.app lenStepComb (.pair (consTerm h t) acc)) (.pair t (.succ acc))) :=
  dEqTrans3 (dAbstract2 _ rfl (consTerm h t) acc) (dIfZeroSucc _ _ _)
    (dCongPair (dTailCons h t) (.axRefl (.succ acc)))

/-- List length combinator `lenComb · l`. -/
public def lenComb : Fun :=
  abstract (.app .right (.app (iterComb lenStepComb) (.pair (.pair (.var 0) .zero) (.var 0))))

/-- After `l` steps of `lenStepComb` from `⟨l, acc⟩`, the remaining list is `O`. -/
public def dLenIterEmpty (l acc : Term) :
    Deriv (.eq (.app .left (.app (iterComb lenStepComb) (.pair (.pair l acc) l))) .zero) := by
  let lV := Term.var 1
  let accV := Term.var 2
  let nV := Term.var 0
  let st (t : Term) : Term := .app (iterComb lenStepComb) (.pair (.pair lV accV) t)
  let lst (t : Term) : Term := .app .left (st t)
  let A : Formula := .eq (.app subComb (.pair (lst nV) (.app subComb (.pair lV nV)))) .zero
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · have h0 : Deriv (.eq (lst .zero) lV) :=
        dEqTrans (dCongApp .left (dIterZero lenStepComb _)) (.axLeftPair lV accV)
      exact dEqTrans (dCongApp subComb (dCongPair h0 (dSubZero lV))) (dSubSelf lV)
    · have hStepSt : Deriv (.eq (st (.succ nV)) (.app lenStepComb (st nV))) :=
        dIterSucc lenStepComb _ nV
      have hCurEq : Deriv (.eq (st nV) (.pair (lst nV) (.app .right (st nV)))) :=
        dEqSymm (dPairLeftRight (st nV))
      refine DerivCtx.casesZeroSucc (lst nV) ?_ ?_
      · let Γ1 : List Formula := [.eq (lst nV) .zero, A]
        have hNextL : DerivCtx Γ1 (.eq (lst (.succ nV)) .zero) :=
          DerivCtx.eqTrans3
            (DerivCtx.congApp .left (DerivCtx.eqTrans (.ofDeriv hStepSt)
              (DerivCtx.congApp lenStepComb
                (DerivCtx.eqTrans (.ofDeriv hCurEq) (DerivCtx.congPair .hyp0 (.eqRefl _))))))
            (DerivCtx.congApp .left (.ofDeriv (dLenStepNil _)))
            (.ofDeriv (.axLeftPair .zero _))
        exact DerivCtx.eqTrans
          (DerivCtx.congApp subComb (DerivCtx.congPair hNextL (.eqRefl _)))
          (.ofDeriv (dZeroSub _))
      · let p : Term := .app pred2Comb (.pair .zero (lst nV))
        let Γ2 : List Formula := [.eq (lst nV) (.succ p), A]
        have hCons : DerivCtx Γ2 (.eq (lst nV) (consTerm (.app .left p) (.app .right p))) :=
          DerivCtx.eqTrans .hyp0
            (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight p))))
        have hNextL : DerivCtx Γ2 (.eq (lst (.succ nV)) (.app .right p)) :=
          DerivCtx.eqTrans3
            (DerivCtx.congApp .left (DerivCtx.eqTrans (.ofDeriv hStepSt)
              (DerivCtx.congApp lenStepComb
                (DerivCtx.eqTrans (.ofDeriv hCurEq) (DerivCtx.congPair hCons (.eqRefl _))))))
            (DerivCtx.congApp .left (.ofDeriv (dLenStepCons _ _ _)))
            (.ofDeriv (.axLeftPair _ _))
        have hRpLeP : Deriv (.eq (.app subComb (.pair (.app .right p) p)) .zero) := by
          have h1 : Deriv (.eq (.app subComb (.pair (.app .right p)
              (.app addComb (.pair (.app .left p) (.app .right p))))) .zero) :=
            dEqTrans
              (dCongApp subComb (dCongPair (.axRefl _)
                (dAddComm (.app .left p) (.app .right p))))
              (dSubLeAdd (.app .right p) (.app .left p))
          exact .mp (.mp (dLeTrans _ _ p) h1) (dLeftAddRightLe p)
        have hSpLe : DerivCtx Γ2 (.eq (.app subComb (.pair (.succ p)
            (.app subComb (.pair lV nV)))) .zero) :=
          DerivCtx.eqTrans
            (DerivCtx.congApp subComb (DerivCtx.congPair (DerivCtx.eqSymm .hyp0) (.eqRefl _)))
            .hyp1
        have hDNe0 : DerivCtx Γ2 (.neg (.eq (.app subComb (.pair lV nV)) .zero)) :=
          DerivCtx.negIntro
            (DerivCtx.eqTrans3 (DerivCtx.eqSymm (.ofDeriv (dSubZero (.succ p))))
              (DerivCtx.congApp subComb
                (DerivCtx.congPair (.eqRefl _) (DerivCtx.eqSymm .hyp0)))
              hSpLe.shift)
            (.succNeZero p)
        have hDEq : DerivCtx Γ2 (.eq (.app subComb (.pair lV nV))
            (.succ (.app predComb (.app subComb (.pair lV nV))))) :=
          .mp (.ofDeriv (dZeroOrSuccPred _)) hDNe0
        have hPLePred : DerivCtx Γ2
            (.eq (.app subComb (.pair p (.app subComb (.pair lV (.succ nV))))) .zero) :=
          DerivCtx.eqTrans
            (DerivCtx.congApp subComb
              (DerivCtx.congPair (.eqRefl p) (.ofDeriv (dSubSucc lV nV))))
            (DerivCtx.eqTrans3
              (DerivCtx.eqSymm (.ofDeriv (dSuccSubSucc p _)))
              (DerivCtx.congApp subComb
                (DerivCtx.congPair (.eqRefl _) (DerivCtx.eqSymm hDEq)))
              hSpLe)
        exact DerivCtx.eqTrans
          (DerivCtx.congApp subComb (DerivCtx.congPair hNextL (.eqRefl _)))
          (.mp (.mp (.ofDeriv (dLeTrans _ p _)) (.ofDeriv hRpLeP)) hPLePred)
  exact dEqTrans (dEqSymm (dSubZero _))
    (dEqTrans (dCongApp subComb (dCongPair (.axRefl _) (dEqSymm (dSubSelf l))))
      (hInd.subst3 l l acc))

/-- Running `lenStepComb` for `l + m` steps yields the same state as `l` steps. -/
public def dLenIterExtra (l acc m : Term) :
    Deriv (.eq (.app (iterComb lenStepComb) (.pair (.pair l acc) (.app addComb (.pair l m))))
      (.app (iterComb lenStepComb) (.pair (.pair l acc) l))) := by
  let sEnd : Term := .app (iterComb lenStepComb) (.pair (.pair l acc) l)
  have hSplit : Deriv (.eq sEnd (.pair (.app .left sEnd) (.app .right sEnd))) :=
    dEqSymm (dPairLeftRight sEnd)
  have hFix : Deriv (.eq (.app lenStepComb sEnd) sEnd) :=
    dEqTrans4
      (dCongApp lenStepComb (dEqTrans hSplit (dCongPair (dLenIterEmpty l acc) (.axRefl _))))
      (dLenStepNil (.app .right sEnd))
      (dCongPair (dEqSymm (dLenIterEmpty l acc)) (.axRefl _))
      (dEqSymm hSplit)
  exact dEqTrans (dIterAdd lenStepComb _ l m) (.mp (dIterFixed lenStepComb sEnd m) hFix)

/-- Accumulator-shift invariant for `lenStepComb`:
`iter lenStepComb ⟨l, acc⟩ n = ⟨left (iter ⟨l, O⟩ n), acc + right (iter ⟨l, O⟩ n)⟩`. -/
public def dLenIterShift (l acc n : Term) :
    Deriv (.eq (.app (iterComb lenStepComb) (.pair (.pair l acc) n))
      (.pair (.app .left (.app (iterComb lenStepComb) (.pair (.pair l .zero) n)))
        (.app addComb (.pair acc
          (.app .right (.app (iterComb lenStepComb) (.pair (.pair l .zero) n))))))) := by
  let lV := Term.var 1
  let accV := Term.var 2
  let nV := Term.var 0
  let sA (t : Term) : Term := .app (iterComb lenStepComb) (.pair (.pair lV accV) t)
  let s0 (t : Term) : Term := .app (iterComb lenStepComb) (.pair (.pair lV .zero) t)
  let A : Formula :=
    .eq (sA nV) (.pair (.app .left (s0 nV)) (.app addComb (.pair accV (.app .right (s0 nV)))))
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · have hL0 : Deriv (.eq (.app .left (s0 .zero)) lV) :=
        dEqTrans (dCongApp .left (dIterZero lenStepComb _)) (.axLeftPair lV .zero)
      have hR0 : Deriv (.eq (.app .right (s0 .zero)) .zero) :=
        dEqTrans (dCongApp .right (dIterZero lenStepComb _)) (.axRightPair lV .zero)
      exact dEqTrans (dIterZero lenStepComb _)
        (dCongPair (dEqSymm hL0)
          (dEqTrans (dEqSymm (dAddZero accV))
            (dCongApp addComb (dCongPair (.axRefl accV) (dEqSymm hR0)))))
    · have h0Split : Deriv (.eq (s0 nV) (.pair (.app .left (s0 nV)) (.app .right (s0 nV)))) :=
        dEqSymm (dPairLeftRight (s0 nV))
      refine DerivCtx.casesZeroSucc (.app .left (s0 nV)) ?_ ?_
      · let Γ1 : List Formula := [.eq (.app .left (s0 nV)) .zero, A]
        have hS0 : DerivCtx Γ1 (.eq (s0 (.succ nV)) (.pair .zero (.app .right (s0 nV)))) :=
          DerivCtx.eqTrans3 (.ofDeriv (dIterSucc lenStepComb _ nV))
            (DerivCtx.congApp lenStepComb
              (DerivCtx.eqTrans (.ofDeriv h0Split) (DerivCtx.congPair .hyp0 (.eqRefl _))))
            (.ofDeriv (dLenStepNil _))
        have hSA : DerivCtx Γ1
            (.eq (sA (.succ nV))
              (.pair .zero (.app addComb (.pair accV (.app .right (s0 nV)))))) :=
          DerivCtx.eqTrans3 (.ofDeriv (dIterSucc lenStepComb _ nV))
            (DerivCtx.congApp lenStepComb
              (DerivCtx.eqTrans .hyp1 (DerivCtx.congPair .hyp0 (.eqRefl _))))
            (.ofDeriv (dLenStepNil _))
        have hL0 : DerivCtx Γ1 (.eq (.app .left (s0 (.succ nV))) .zero) :=
          DerivCtx.eqTrans (DerivCtx.congApp .left hS0) (.ofDeriv (.axLeftPair _ _))
        have hR0 : DerivCtx Γ1 (.eq (.app .right (s0 (.succ nV))) (.app .right (s0 nV))) :=
          DerivCtx.eqTrans (DerivCtx.congApp .right hS0) (.ofDeriv (.axRightPair _ _))
        exact DerivCtx.eqTrans hSA
          (DerivCtx.congPair (DerivCtx.eqSymm hL0)
            (DerivCtx.congApp addComb (DerivCtx.congPair (.eqRefl accV) (DerivCtx.eqSymm hR0))))
      · let p : Term := .app pred2Comb (.pair .zero (.app .left (s0 nV)))
        let Γ2 : List Formula := [.eq (.app .left (s0 nV)) (.succ p), A]
        have hCons : DerivCtx Γ2
            (.eq (.app .left (s0 nV)) (consTerm (.app .left p) (.app .right p))) :=
          DerivCtx.eqTrans .hyp0
            (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight p))))
        have hS0 : DerivCtx Γ2
            (.eq (s0 (.succ nV)) (.pair (.app .right p) (.succ (.app .right (s0 nV))))) :=
          DerivCtx.eqTrans3 (.ofDeriv (dIterSucc lenStepComb _ nV))
            (DerivCtx.congApp lenStepComb
              (DerivCtx.eqTrans (.ofDeriv h0Split) (DerivCtx.congPair hCons (.eqRefl _))))
            (.ofDeriv (dLenStepCons _ _ _))
        have hSA : DerivCtx Γ2
            (.eq (sA (.succ nV))
              (.pair (.app .right p)
                (.succ (.app addComb (.pair accV (.app .right (s0 nV))))))) :=
          DerivCtx.eqTrans3 (.ofDeriv (dIterSucc lenStepComb _ nV))
            (DerivCtx.congApp lenStepComb
              (DerivCtx.eqTrans .hyp1 (DerivCtx.congPair hCons (.eqRefl _))))
            (.ofDeriv (dLenStepCons _ _ _))
        have hL0 : DerivCtx Γ2 (.eq (.app .left (s0 (.succ nV))) (.app .right p)) :=
          DerivCtx.eqTrans (DerivCtx.congApp .left hS0) (.ofDeriv (.axLeftPair _ _))
        have hR0 : DerivCtx Γ2
            (.eq (.app .right (s0 (.succ nV))) (.succ (.app .right (s0 nV)))) :=
          DerivCtx.eqTrans (DerivCtx.congApp .right hS0) (.ofDeriv (.axRightPair _ _))
        exact DerivCtx.eqTrans hSA
          (DerivCtx.congPair (DerivCtx.eqSymm hL0)
            (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv (dAddSucc accV _)))
              (DerivCtx.congApp addComb
                (DerivCtx.congPair (.eqRefl accV) (DerivCtx.eqSymm hR0)))))
  exact hInd.subst3 n l acc

/-- `lenComb · O = O` in `T`. -/
public def dLenNil : Deriv (.eq (.app lenComb .zero) .zero) :=
  dEqTrans3 (dAbstract _ rfl .zero)
    (dCongApp .right (dIterZero lenStepComb _)) (.axRightPair .zero .zero)

/-- `lenComb · (consTerm h t) = s (lenComb · t)` in `T`. -/
public def dLenCons (h t : Term) :
    Deriv (.eq (.app lenComb (consTerm h t)) (.succ (.app lenComb t))) := by
  have htLe : Deriv (.eq (.app subComb (.pair t (.pair h t))) .zero) := by
    have h1 : Deriv (.eq (.app subComb (.pair t (.app addComb (.pair h t)))) .zero) :=
      dEqTrans (dCongApp subComb (dCongPair (.axRefl t) (dAddComm h t))) (dSubLeAdd t h)
    exact .mp (.mp (dLeTrans t (.app addComb (.pair h t)) (.pair h t)) h1) (dAddLePair h t)
  have hPairEq : Deriv (.eq (.app addComb (.pair t (.app subComb (.pair (.pair h t) t))))
      (.pair h t)) :=
    .mp (dLeAddSub t (.pair h t)) htLe
  have hStep : Deriv (.eq (.app (iterComb lenStepComb)
      (.pair (.pair (consTerm h t) .zero) (consTerm h t)))
      (.app (iterComb lenStepComb) (.pair (.pair t (.succ .zero)) t))) :=
    dEqTrans3
      (dIterSuccLeft lenStepComb _ (.pair h t))
      (dCongApp (iterComb lenStepComb) (dCongPair (dLenStepCons h t .zero) (dEqSymm hPairEq)))
      (dLenIterExtra t (.succ .zero) _)
  exact dEqTrans4 (dAbstract _ rfl (consTerm h t))
    (dCongApp .right (dEqTrans hStep (dLenIterShift t (.succ .zero) t)))
    (dEqTrans (.axRightPair _ _) (dEqTrans (dSuccAdd .zero _) (dCongSucc (dZeroAdd _))))
    (dCongSucc (dEqSymm (dAbstract _ rfl t)))

/-- `lenComb · l = O ⊃ l = O` in `T`. -/
public def dLenEqZero (l : Term) :
    Deriv (.imp (.eq (.app lenComb l) .zero) (.eq l .zero)) := by
  refine (DerivCtx.casesZeroSucc l ?_ ?_).deduct.toDeriv
  · exact .hyp0
  · let p : Term := .app pred2Comb (.pair .zero l)
    let Γ : List Formula := [.eq l (.succ p), .eq (.app lenComb l) .zero]
    have hCons : DerivCtx Γ (.eq l (consTerm (.app .left p) (.app .right p))) :=
      DerivCtx.eqTrans .hyp0
        (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight p))))
    have hLenS : DerivCtx Γ (.eq (.succ (.app lenComb (.app .right p))) .zero) :=
      DerivCtx.eqTrans3 (DerivCtx.eqSymm (.ofDeriv (dLenCons (.app .left p) (.app .right p))))
        (DerivCtx.congApp lenComb (DerivCtx.eqSymm hCons)) .hyp1
    exact DerivCtx.exFalso _ (.succNeZero _) hLenS

/-- Exact length of `dropComb`: `len (drop l n) = len l - n` in `T`. -/
public def dLenDrop (l n : Term) :
    Deriv (.eq (.app lenComb (.app dropComb (.pair l n)))
      (.app subComb (.pair (.app lenComb l) n))) := by
  let lV := Term.var 1
  let nV := Term.var 0
  let A : Formula :=
    .eq (.app lenComb (.app dropComb (.pair lV nV)))
      (.app subComb (.pair (.app lenComb lV) nV))
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · exact dEqTrans (dCongApp lenComb (dDropZero lV)) (dEqSymm (dSubZero (.app lenComb lV)))
    · refine DerivCtx.casesZeroSucc (.app dropComb (.pair lV nV)) ?_ ?_
      · let Γ1 : List Formula := [.eq (.app dropComb (.pair lV nV)) .zero, A]
        have hDropS : DerivCtx Γ1 (.eq (.app dropComb (.pair lV (.succ nV))) .zero) :=
          DerivCtx.eqTrans3 (.ofDeriv (dDropSucc lV nV))
            (DerivCtx.congApp safeTailComb .hyp0) (.ofDeriv dSafeTailNil)
        have hSub0 : DerivCtx Γ1 (.eq (.app subComb (.pair (.app lenComb lV) nV)) .zero) :=
          DerivCtx.eqTrans3 (DerivCtx.eqSymm .hyp1) (DerivCtx.congApp lenComb .hyp0)
            (.ofDeriv dLenNil)
        exact DerivCtx.eqTrans4 (DerivCtx.congApp lenComb hDropS) (.ofDeriv dLenNil)
          (DerivCtx.eqSymm (DerivCtx.eqTrans (DerivCtx.congApp predComb hSub0)
            (.ofDeriv dPredZero)))
          (DerivCtx.eqSymm (.ofDeriv (dSubSucc (.app lenComb lV) nV)))
      · let p : Term := .app pred2Comb (.pair .zero (.app dropComb (.pair lV nV)))
        let Γ2 : List Formula := [.eq (.app dropComb (.pair lV nV)) (.succ p), A]
        have hCons : DerivCtx Γ2
            (.eq (.app dropComb (.pair lV nV)) (consTerm (.app .left p) (.app .right p))) :=
          DerivCtx.eqTrans .hyp0
            (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight p))))
        have hDropS : DerivCtx Γ2
            (.eq (.app dropComb (.pair lV (.succ nV))) (.app .right p)) :=
          DerivCtx.eqTrans3 (.ofDeriv (dDropSucc lV nV))
            (DerivCtx.congApp safeTailComb hCons)
            (.ofDeriv (dSafeTailCons (.app .left p) (.app .right p)))
        have hSubS : DerivCtx Γ2 (.eq (.app subComb (.pair (.app lenComb lV) nV))
            (.succ (.app lenComb (.app .right p)))) :=
          DerivCtx.eqTrans3 (DerivCtx.eqSymm .hyp1) (DerivCtx.congApp lenComb hCons)
            (.ofDeriv (dLenCons (.app .left p) (.app .right p)))
        exact DerivCtx.eqTrans3 (DerivCtx.congApp lenComb hDropS)
          (DerivCtx.eqSymm (DerivCtx.eqTrans (DerivCtx.congApp predComb hSubS)
            (.ofDeriv (dPredSucc _))))
          (DerivCtx.eqSymm (.ofDeriv (dSubSucc (.app lenComb lV) nV)))
  exact hInd.subst2 n l

/-- Dropping `len l` elements empties `l`: `drop l (len l) = O` in `T`. -/
public def dDropLenZero (l : Term) :
    Deriv (.eq (.app dropComb (.pair l (.app lenComb l))) .zero) :=
  .mp (dLenEqZero _) (dEqTrans (dLenDrop l (.app lenComb l)) (dSubSelf (.app lenComb l)))

/-! ### Section 2: Object-Level List Append `appendComb` -/

/-- Auxiliary `prec`-based builder `buildAppendComb ⟨⟨l₁, l₂⟩, k⟩`:
prepends the last `k` elements of `l₁` onto `l₂`. -/
public def buildAppendComb : Fun :=
  .prec .right (abstract3
    (consTerm
      (.app headComb (.app dropComb (.pair (.app .left (.var 0))
        (.app subComb (.pair (.app lenComb (.app .left (.var 0))) (.succ (.var 1)))))))
      (.var 2)))

/-- `buildAppendComb ⟨⟨l₁, l₂⟩, O⟩ = l₂` in `T`. -/
public def dBuildAppendZero (l₁ l₂ : Term) :
    Deriv (.eq (.app buildAppendComb (.pair (.pair l₁ l₂) .zero)) l₂) :=
  dEqTrans (.axPrecZero .right _ (.pair l₁ l₂)) (.axRightPair l₁ l₂)

/-- `buildAppendComb ⟨⟨l₁, l₂⟩, s k⟩ = cons (head (drop l₁ (len l₁ - s k))) (buildAppend ... k)`. -/
public def dBuildAppendSucc (l₁ l₂ k : Term) :
    Deriv (.eq (.app buildAppendComb (.pair (.pair l₁ l₂) (.succ k)))
      (consTerm
        (.app headComb (.app dropComb (.pair l₁
          (.app subComb (.pair (.app lenComb l₁) (.succ k))))))
        (.app buildAppendComb (.pair (.pair l₁ l₂) k)))) := by
  let body : Term :=
    consTerm
      (.app headComb (.app dropComb (.pair (.app .left (.var 0))
        (.app subComb (.pair (.app lenComb (.app .left (.var 0))) (.succ (.var 1)))))))
      (.var 2)
  have h1 := Deriv.axPrecSucc .right (abstract3 body) (.pair l₁ l₂) k
  have h2 := dAbstract3 body rfl (.pair l₁ l₂) k (.app buildAppendComb (.pair (.pair l₁ l₂) k))
  have h3 := dCongSucc (dCongPair
    (dCongApp headComb (dCongApp dropComb (dCongPair (.axLeftPair l₁ l₂)
      (dCongApp subComb (dCongPair (dCongApp lenComb (.axLeftPair l₁ l₂)) (.axRefl (.succ k)))))))
    (.axRefl (.app buildAppendComb (.pair (.pair l₁ l₂) k))))
  exact dEqTrans3 h1 h2 h3

/-- Helper arithmetic lemma: `k ≤ m ⊃ s m - k = s (m - k)` in `T`. -/
public def dSuccSubOfLe (k m : Term) :
    Deriv (.imp (.eq (.app subComb (.pair k m)) .zero)
      (.eq (.app subComb (.pair (.succ m) k)) (.succ (.app subComb (.pair m k))))) := by
  let Γ : List Formula := [.eq (.app subComb (.pair k m)) .zero]
  have hM : DerivCtx Γ (.eq (.app addComb (.pair k (.app subComb (.pair m k)))) m) :=
    .mp (.ofDeriv (dLeAddSub k m)) .hyp0
  have hSM : DerivCtx Γ
      (.eq (.succ m) (.app addComb (.pair k (.succ (.app subComb (.pair m k)))))) :=
    DerivCtx.eqTrans (DerivCtx.congSucc (DerivCtx.eqSymm hM))
      (DerivCtx.eqSymm (.ofDeriv (dAddSucc k (.app subComb (.pair m k)))))
  exact (DerivCtx.eqTrans
    (DerivCtx.congApp subComb (DerivCtx.congPair hSM (.eqRefl k)))
    (.ofDeriv (dSubAddCancel k (.succ (.app subComb (.pair m k)))))).deduct.toDeriv

/-- Invariance of `buildAppend` on prefixes `k ≤ len t`:
`k ≤ len t ⊃ buildAppend ⟨⟨cons h t, l₂⟩, k⟩ = buildAppend ⟨⟨t, l₂⟩, k⟩`. -/
public def dBuildAppendConsPrefix (h t l₂ k : Term) :
    Deriv (.imp (.eq (.app subComb (.pair k (.app lenComb t))) .zero)
      (.eq (.app buildAppendComb (.pair (.pair (consTerm h t) l₂) k))
        (.app buildAppendComb (.pair (.pair t l₂) k)))) := by
  let hV := Term.var 1
  let tV := Term.var 2
  let lV := Term.var 3
  let kV := Term.var 0
  let A : Formula :=
    .imp (.eq (.app subComb (.pair kV (.app lenComb tV))) .zero)
      (.eq (.app buildAppendComb (.pair (.pair (consTerm hV tV) lV) kV))
        (.app buildAppendComb (.pair (.pair tV lV) kV)))
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · exact (DerivCtx.ofDeriv (dEqTrans (dBuildAppendZero (consTerm hV tV) lV)
        (dEqSymm (dBuildAppendZero tV lV)))).deduct.toDeriv
    · let Γ : List Formula := [.eq (.app subComb (.pair (.succ kV) (.app lenComb tV))) .zero, A]
      have hkLe : DerivCtx Γ (.eq (.app subComb (.pair kV (.app lenComb tV))) .zero) :=
        .mp (.ofDeriv (dLeOfLt kV (.app lenComb tV))) .hyp0
      have hIH : DerivCtx Γ (.eq (.app buildAppendComb (.pair (.pair (consTerm hV tV) lV) kV))
          (.app buildAppendComb (.pair (.pair tV lV) kV))) :=
        .mp .hyp1 hkLe
      have hSubEq : DerivCtx Γ
          (.eq (.app subComb (.pair (.app lenComb (consTerm hV tV)) (.succ kV)))
            (.succ (.app subComb (.pair (.app lenComb tV) (.succ kV))))) :=
        DerivCtx.eqTrans
          (DerivCtx.congApp subComb
            (DerivCtx.congPair (.ofDeriv (dLenCons hV tV)) (.eqRefl _)))
          (.mp (.ofDeriv (dSuccSubOfLe (.succ kV) (.app lenComb tV))) .hyp0)
      have hDropEq : DerivCtx Γ
          (.eq (.app dropComb (.pair (consTerm hV tV)
              (.app subComb (.pair (.app lenComb (consTerm hV tV)) (.succ kV)))))
            (.app dropComb (.pair tV (.app subComb (.pair (.app lenComb tV) (.succ kV)))))) :=
        DerivCtx.eqTrans
          (DerivCtx.congApp dropComb (DerivCtx.congPair (.eqRefl _) hSubEq))
          (.ofDeriv (dDropConsSucc hV tV _))
      exact (DerivCtx.eqTrans3
        (.ofDeriv (dBuildAppendSucc (consTerm hV tV) lV kV))
        (DerivCtx.congSucc (DerivCtx.congPair (DerivCtx.congApp headComb hDropEq) hIH))
        (DerivCtx.eqSymm (.ofDeriv (dBuildAppendSucc tV lV kV)))).deduct
  exact hInd.subst4 k h t l₂

/-- Object-level list append combinator `appendComb ⟨l₁, l₂⟩`. -/
public def appendComb : Fun :=
  abstract2 (.app buildAppendComb (.pair (.pair (.var 0) (.var 1)) (.app lenComb (.var 0))))

/-- Unfolding equation for `appendComb` in `T`. -/
public def dAppendUnfold (l₁ l₂ : Term) :
    Deriv (.eq (.app appendComb (.pair l₁ l₂))
      (.app buildAppendComb (.pair (.pair l₁ l₂) (.app lenComb l₁)))) :=
  dAbstract2 _ rfl l₁ l₂

/-- `appendComb ⟨O, l₂⟩ = l₂` in `T`. -/
public def dAppendNil (l₂ : Term) :
    Deriv (.eq (.app appendComb (.pair .zero l₂)) l₂) :=
  dEqTrans3 (dAppendUnfold .zero l₂)
    (dCongApp buildAppendComb (dCongPair (.axRefl _) dLenNil))
    (dBuildAppendZero .zero l₂)

/-- `appendComb ⟨cons h t, l₂⟩ = cons h (appendComb ⟨t, l₂⟩)` in `T`. -/
public def dAppendCons (h t l₂ : Term) :
    Deriv (.eq (.app appendComb (.pair (consTerm h t) l₂))
      (consTerm h (.app appendComb (.pair t l₂)))) := by
  have hUnf : Deriv (.eq (.app appendComb (.pair (consTerm h t) l₂))
      (.app buildAppendComb (.pair (.pair (consTerm h t) l₂) (.succ (.app lenComb t))))) :=
    dEqTrans (dAppendUnfold (consTerm h t) l₂)
      (dCongApp buildAppendComb (dCongPair (.axRefl _) (dLenCons h t)))
  have hHead : Deriv (.eq (.app headComb (.app dropComb (.pair (consTerm h t)
      (.app subComb (.pair (.app lenComb (consTerm h t)) (.succ (.app lenComb t))))))) h) :=
    dEqTrans4
      (dCongApp headComb (dCongApp dropComb (dCongPair (.axRefl _)
        (dEqTrans (dCongApp subComb (dCongPair (dLenCons h t) (.axRefl _)))
          (dSubSelf (.succ (.app lenComb t)))))))
      (dCongApp headComb (dDropZero (consTerm h t)))
      (dHeadCons h t)
      (.axRefl h)
  have hTail : Deriv (.eq (.app buildAppendComb (.pair (.pair (consTerm h t) l₂)
      (.app lenComb t))) (.app appendComb (.pair t l₂))) :=
    dEqTrans (.mp (dBuildAppendConsPrefix h t l₂ (.app lenComb t)) (dSubSelf (.app lenComb t)))
      (dEqSymm (dAppendUnfold t l₂))
  exact dEqTrans3 hUnf (dBuildAppendSucc (consTerm h t) l₂ (.app lenComb t))
    (dCongSucc (dCongPair hHead hTail))

/-- Associativity of `appendComb`: `append (append l₁ l₂) l₃ = append l₁ (append l₂ l₃)` in `T`. -/
public def dAppendAssoc (l₁ l₂ l₃ : Term) :
    Deriv (.eq (.app appendComb (.pair (.app appendComb (.pair l₁ l₂)) l₃))
      (.app appendComb (.pair l₁ (.app appendComb (.pair l₂ l₃))))) := by
  let l1V := Term.var 1
  let l2V := Term.var 2
  let l3V := Term.var 3
  let kV := Term.var 0
  let A : Formula :=
    .eq (.app appendComb (.pair (.app buildAppendComb (.pair (.pair l1V l2V) kV)) l3V))
      (.app buildAppendComb (.pair (.pair l1V (.app appendComb (.pair l2V l3V))) kV))
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · exact dEqTrans3
        (dCongApp appendComb (dCongPair (dBuildAppendZero l1V l2V) (.axRefl l3V)))
        (.axRefl _)
        (dEqSymm (dBuildAppendZero l1V (.app appendComb (.pair l2V l3V))))
    · exact DerivCtx.eqTrans4
        (DerivCtx.congApp appendComb
          (DerivCtx.congPair (.ofDeriv (dBuildAppendSucc l1V l2V kV)) (.eqRefl l3V)))
        (.ofDeriv (dAppendCons _ _ l3V))
        (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _) .hyp0))
        (DerivCtx.eqSymm (.ofDeriv (dBuildAppendSucc l1V (.app appendComb (.pair l2V l3V)) kV)))
  exact dEqTrans3
    (dCongApp appendComb (dCongPair (dAppendUnfold l1V l2V |> fun _ => dAppendUnfold l₁ l₂)
      (.axRefl l₃)))
    (hInd.subst4 (.app lenComb l₁) l₁ l₂ l₃)
    (dEqSymm (dAppendUnfold l₁ (.app appendComb (.pair l₂ l₃))))

/-- Meta-level exact evaluation of `appendComb` on encoded lists. -/
public theorem evalFun_appendComb (l₁ l₂ : List Nat) :
    evalFun appendComb (cantorPair (encodeList l₁) (encodeList l₂)) = encodeList (l₁ ++ l₂) := by
  induction l₁ with
  | nil =>
    have h := (dAppendNil (numeral (encodeList l₂))).sound (fun _ ↦ 0)
    simp only [evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_zero, evalTerm_numeral] at h
    simpa only [encodeList_nil, List.nil_append] using h
  | cons h t ih =>
    have hstep := (dAppendCons (numeral h) (numeral (encodeList t))
      (numeral (encodeList l₂))).sound (fun _ ↦ 0)
    simp only [evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_consTerm,
      evalTerm_numeral] at hstep
    simp only [encodeList_cons, consCode_eq, List.cons_append]
    rw [hstep, ih]

/-! ### Section 3: Membership Monotonicity Under Append -/

/-- Right-append membership monotonicity: `mem x l₂ = O ⊃ mem x (append l₁ l₂) = O` in `T`. -/
public def dMemAppendRight (x l₁ l₂ : Term) :
    Deriv (.imp (.eq (.app memComb (.pair x l₂)) .zero)
      (.eq (.app memComb (.pair x (.app appendComb (.pair l₁ l₂)))) .zero)) := by
  let xV := Term.var 1
  let l1V := Term.var 2
  let l2V := Term.var 3
  let kV := Term.var 0
  let A : Formula :=
    .imp (.eq (.app memComb (.pair xV l2V)) .zero)
      (.eq (.app memComb (.pair xV (.app buildAppendComb (.pair (.pair l1V l2V) kV)))) .zero)
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · exact (DerivCtx.eqTrans
        (DerivCtx.congApp memComb
          (DerivCtx.congPair (.eqRefl xV) (.ofDeriv (dBuildAppendZero l1V l2V))))
        .hyp0).deduct.toDeriv
    · exact (DerivCtx.eqTrans
        (DerivCtx.congApp memComb
          (DerivCtx.congPair (.eqRefl xV) (.ofDeriv (dBuildAppendSucc l1V l2V kV))))
        (.mp (.ofDeriv (dMemTail xV _ _)) (.mp .hyp1 .hyp0))).deduct
  have hInst := hInd.subst4 (.app lenComb l₁) x l₁ l₂
  exact (DerivCtx.eqTrans
    (DerivCtx.congApp memComb (DerivCtx.congPair (.eqRefl x) (.ofDeriv (dAppendUnfold l₁ l₂))))
    (.mp (.ofDeriv hInst) .hyp0)).deduct.toDeriv

/-- Left-append membership monotonicity: `mem x l₁ = O ⊃ mem x (append l₁ l₂) = O` in `T`. -/
public def dMemAppendLeft (x l₁ l₂ : Term) :
    Deriv (.imp (.eq (.app memComb (.pair x l₁)) .zero)
      (.eq (.app memComb (.pair x (.app appendComb (.pair l₁ l₂)))) .zero)) := by
  let xV := Term.var 1
  let l1V := Term.var 2
  let l2V := Term.var 3
  let kV := Term.var 0
  let suf (k : Term) : Term :=
    .app dropComb (.pair l1V (.app subComb (.pair (.app lenComb l1V) k)))
  let A : Formula :=
    .imp (.eq (.app subComb (.pair kV (.app lenComb l1V))) .zero)
      (.imp (.eq (.app memComb (.pair xV (suf kV))) .zero)
        (.eq (.app memComb (.pair xV (.app buildAppendComb (.pair (.pair l1V l2V) kV)))) .zero))
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · let Γ0 : List Formula :=
        [.eq (.app memComb (.pair xV (suf .zero))) .zero,
         .eq (.app subComb (.pair .zero (.app lenComb l1V))) .zero]
      have hSuf0 : Deriv (.eq (suf .zero) .zero) :=
        dEqTrans (dCongApp dropComb (dCongPair (.axRefl l1V) (dSubZero (.app lenComb l1V))))
          (dDropLenZero l1V)
      have hContra : DerivCtx Γ0 (.eq (.succ .zero) .zero) :=
        DerivCtx.eqTrans3 (DerivCtx.eqSymm (.ofDeriv (dMemNil xV)))
          (DerivCtx.congApp memComb (DerivCtx.congPair (.eqRefl xV)
            (DerivCtx.eqSymm (.ofDeriv hSuf0)))) .hyp0
      exact (DerivCtx.exFalso _ (.succNeZero .zero) hContra).deduct.deduct.toDeriv
    · let Γ : List Formula :=
        [.eq (.app memComb (.pair xV (suf (.succ kV)))) .zero,
         .eq (.app subComb (.pair (.succ kV) (.app lenComb l1V))) .zero, A]
      have hkLe : DerivCtx Γ (.eq (.app subComb (.pair kV (.app lenComb l1V))) .zero) :=
        .mp (.ofDeriv (dLeOfLt kV (.app lenComb l1V))) .hyp1
      have hSubStep : DerivCtx Γ
          (.eq (.app subComb (.pair (.app lenComb l1V) kV))
            (.succ (.app subComb (.pair (.app lenComb l1V) (.succ kV))))) := by
        have hAdd1 : DerivCtx Γ
            (.eq (.app addComb
                (.pair (.succ kV) (.app subComb (.pair (.app lenComb l1V) (.succ kV)))))
              (.app lenComb l1V)) :=
          .mp (.ofDeriv (dLeAddSub (.succ kV) (.app lenComb l1V))) .hyp1
        have hAdd2 : DerivCtx Γ
            (.eq (.app addComb
                (.pair kV (.succ (.app subComb (.pair (.app lenComb l1V) (.succ kV))))))
              (.app lenComb l1V)) :=
          DerivCtx.eqTrans3 (.ofDeriv (dAddSucc kV _))
            (DerivCtx.eqSymm (.ofDeriv (dSuccAdd kV _))) hAdd1
        exact DerivCtx.eqTrans
          (DerivCtx.congApp subComb (DerivCtx.congPair (DerivCtx.eqSymm hAdd2) (.eqRefl kV)))
          (.ofDeriv (dSubAddCancel kV _))
      have hSufNe0 : DerivCtx Γ (.neg (.eq (suf (.succ kV)) .zero)) := by
        have hLenSuf : DerivCtx Γ (.eq (.app lenComb (suf (.succ kV))) (.succ kV)) := by
          have hAdd1 : DerivCtx Γ
              (.eq (.app addComb (.pair (.app subComb (.pair (.app lenComb l1V) (.succ kV)))
                  (.succ kV))) (.app lenComb l1V)) :=
            DerivCtx.eqTrans (.ofDeriv (dAddComm _ (.succ kV)))
              (.mp (.ofDeriv (dLeAddSub (.succ kV) (.app lenComb l1V))) .hyp1)
          exact DerivCtx.eqTrans3 (.ofDeriv (dLenDrop l1V _))
            (DerivCtx.congApp subComb (DerivCtx.congPair (DerivCtx.eqSymm hAdd1) (.eqRefl _)))
            (.ofDeriv (dSubAddCancel _ (.succ kV)))
        exact DerivCtx.negIntro
          (DerivCtx.eqTrans3 (DerivCtx.eqSymm hLenSuf.shift)
            (DerivCtx.congApp lenComb .hyp0) (.ofDeriv dLenNil))
          (.succNeZero kV)
      let p : Term := .app pred2Comb (.pair .zero (suf (.succ kV)))
      have hSufEqS : DerivCtx Γ (.eq (suf (.succ kV)) (.succ p)) :=
        .mp (.ofDeriv (dZeroOrSucc _)) hSufNe0
      have hCons : DerivCtx Γ
          (.eq (suf (.succ kV)) (consTerm (.app .left p) (.app .right p))) :=
        DerivCtx.eqTrans hSufEqS
          (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight p))))
      have hHeadEq : DerivCtx Γ (.eq (.app headComb (suf (.succ kV))) (.app .left p)) :=
        DerivCtx.eqTrans (DerivCtx.congApp headComb hCons) (.ofDeriv (dHeadCons _ _))
      have hTailEq : DerivCtx Γ (.eq (suf kV) (.app .right p)) :=
        DerivCtx.eqTrans4
          (DerivCtx.congApp dropComb (DerivCtx.congPair (.eqRefl l1V) hSubStep))
          (.ofDeriv (dDropSucc l1V _))
          (DerivCtx.congApp safeTailComb hCons)
          (.ofDeriv (dSafeTailCons _ _))
      have hMemCons : DerivCtx Γ
          (.eq (.app memComb (.pair xV (consTerm (.app .left p) (.app .right p)))) .zero) :=
        DerivCtx.eqTrans
          (DerivCtx.congApp memComb (DerivCtx.congPair (.eqRefl xV) (DerivCtx.eqSymm hCons)))
          .hyp0
      refine (DerivCtx.byCases (P := .eq (.app .left p) xV) ?_ ?_).deduct.deduct
      · exact DerivCtx.eqTrans
          (DerivCtx.congApp memComb
            (DerivCtx.congPair (.eqRefl xV) (.ofDeriv (dBuildAppendSucc l1V l2V kV))))
          (.mp (.ofDeriv (dMemHead xV _ _)) (DerivCtx.eqTrans hHeadEq.shift .hyp0))
      · have hMemTail : DerivCtx (.neg (.eq (.app .left p) xV) :: Γ)
            (.eq (.app memComb (.pair xV (suf kV))) .zero) :=
          DerivCtx.eqTrans3
            (DerivCtx.congApp memComb (DerivCtx.congPair (.eqRefl xV) hTailEq.shift))
            (DerivCtx.eqSymm (.mp (.ofDeriv (dMemConsNe xV (.app .left p) (.app .right p))) .hyp0))
            hMemCons.shift
        have hIH : DerivCtx (.neg (.eq (.app .left p) xV) :: Γ)
            (.eq (.app memComb (.pair xV (.app buildAppendComb (.pair (.pair l1V l2V) kV))))
              .zero) :=
          .mp (.mp .hyp3 hkLe.shift) hMemTail
        exact DerivCtx.eqTrans
          (DerivCtx.congApp memComb
            (DerivCtx.congPair (.eqRefl xV) (.ofDeriv (dBuildAppendSucc l1V l2V kV))))
          (.mp (.ofDeriv (dMemTail xV _ _)) hIH)
  have hInst := hInd.subst4 (.app lenComb l₁) x l₁ l₂
  let Γ0 : List Formula := [.eq (.app memComb (.pair x l₁)) .zero]
  have hSufFull : Deriv (.eq (.app dropComb (.pair l₁
      (.app subComb (.pair (.app lenComb l₁) (.app lenComb l₁))))) l₁) :=
    dEqTrans (dCongApp dropComb (dCongPair (.axRefl l₁) (dSubSelf (.app lenComb l₁))))
      (dDropZero l₁)
  have hMemSuf : DerivCtx Γ0 (.eq (.app memComb (.pair x (.app dropComb (.pair l₁
      (.app subComb (.pair (.app lenComb l₁) (.app lenComb l₁))))))) .zero) :=
    DerivCtx.eqTrans
      (DerivCtx.congApp memComb (DerivCtx.congPair (.eqRefl x) (.ofDeriv hSufFull))) .hyp0
  exact (DerivCtx.eqTrans
    (DerivCtx.congApp memComb (DerivCtx.congPair (.eqRefl x) (.ofDeriv (dAppendUnfold l₁ l₂))))
    (.mp (.mp (.ofDeriv hInst) (.ofDeriv (dSubSelf (.app lenComb l₁)))) hMemSuf)).deduct.toDeriv

/-! ### Section 4: Primitive Recursive Boolean Connectives (`O` = true) -/

/-- Boolean negation combinator (`O ↦ s O`, `s _ ↦ O`). -/
public def notComb : Fun :=
  abstract (.app ifZeroComb (.pair (.pair (.succ .zero) .zero) (.var 0)))

/-- `notComb · O = s O` in `T`. -/
public def dNotZero : Deriv (.eq (.app notComb .zero) (.succ .zero)) :=
  dEqTrans (dAbstract _ rfl .zero) (dIfZeroZero (.succ .zero) .zero)

/-- `notComb · (s x) = O` in `T`. -/
public def dNotSucc (x : Term) : Deriv (.eq (.app notComb (.succ x)) .zero) :=
  dEqTrans (dAbstract _ rfl (.succ x)) (dIfZeroSucc (.succ .zero) .zero x)

/-- `x ≠ O ⊃ notComb · x = O` in `T`. -/
public def dNotOfNeZero (x : Term) :
    Deriv (.imp (.neg (.eq x .zero)) (.eq (.app notComb x) .zero)) :=
  (DerivCtx.eqTrans (.ofDeriv (dAbstract _ rfl x))
    (.mp (.ofDeriv (dIfZeroNeZero (.succ .zero) .zero x)) .hyp0)).deduct.toDeriv

/-- `notComb · x = O ⊃ x ≠ O` in `T`. -/
public def dNeZeroOfNot (x : Term) :
    Deriv (.imp (.eq (.app notComb x) .zero) (.neg (.eq x .zero))) :=
  (DerivCtx.negIntro
    (DerivCtx.eqTrans3 (DerivCtx.eqSymm (.ofDeriv dNotZero))
      (DerivCtx.congApp notComb (DerivCtx.eqSymm .hyp0)) .hyp1)
    (.succNeZero .zero)).deduct.toDeriv

/-- Boolean conjunction (`andComb ⟨a, b⟩ = a + b`; `O` iff `a = O ∧ b = O`). -/
public def andComb : Fun := addComb

/-- `a = O ⊃ b = O ⊃ andComb ⟨a, b⟩ = O` in `T`. -/
public def dAndIntro (a b : Term) :
    Deriv (.imp (.eq a .zero) (.imp (.eq b .zero) (.eq (.app andComb (.pair a b)) .zero))) :=
  (DerivCtx.eqTrans (DerivCtx.congApp addComb (DerivCtx.congPair .hyp1 .hyp0))
    (.ofDeriv (dAddZero .zero))).deduct.deduct.toDeriv

/-- `andComb ⟨a, b⟩ = O ⊃ a = O` in `T`. -/
public def dAndLeft (a b : Term) :
    Deriv (.imp (.eq (.app andComb (.pair a b)) .zero) (.eq a .zero)) :=
  dAddEqZeroLeft a b

/-- `andComb ⟨a, b⟩ = O ⊃ b = O` in `T`. -/
public def dAndRight (a b : Term) :
    Deriv (.imp (.eq (.app andComb (.pair a b)) .zero) (.eq b .zero)) :=
  dAddEqZeroRight a b

/-- Boolean disjunction (`orComb ⟨a, b⟩ = if a = O then O else b`). -/
public def orComb : Fun :=
  abstract2 (.app ifZeroComb (.pair (.pair .zero (.var 1)) (.var 0)))

/-- `a = O ⊃ orComb ⟨a, b⟩ = O` in `T`. -/
public def dOrLeft (a b : Term) :
    Deriv (.imp (.eq a .zero) (.eq (.app orComb (.pair a b)) .zero)) :=
  (DerivCtx.eqTrans3 (.ofDeriv (dAbstract2 _ rfl a b))
    (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
    (.ofDeriv (dIfZeroZero .zero b))).deduct.toDeriv

/-- `b = O ⊃ orComb ⟨a, b⟩ = O` in `T`. -/
public def dOrRight (a b : Term) :
    Deriv (.imp (.eq b .zero) (.eq (.app orComb (.pair a b)) .zero)) := by
  refine (DerivCtx.byCases (P := .eq a .zero) ?_ ?_).deduct.toDeriv
  · exact .mp (.ofDeriv (dOrLeft a b)) .hyp0
  · exact DerivCtx.eqTrans3 (.ofDeriv (dAbstract2 _ rfl a b))
      (.mp (.ofDeriv (dIfZeroNeZero .zero b a)) .hyp0) .hyp1

/-- `orComb ⟨a, b⟩ = O ⊃ a ≠ O ⊃ b = O` in `T`. -/
public def dOrElim (a b : Term) :
    Deriv (.imp (.eq (.app orComb (.pair a b)) .zero)
      (.imp (.neg (.eq a .zero)) (.eq b .zero))) :=
  (DerivCtx.eqTrans3
    (DerivCtx.eqSymm (.mp (.ofDeriv (dIfZeroNeZero .zero b a)) .hyp0))
    (DerivCtx.eqSymm (.ofDeriv (dAbstract2 _ rfl a b))) .hyp1).deduct.deduct.toDeriv

/-- Strict inequality combinator `ltComb ⟨a, b⟩ = s a - b` (`O` iff `a < b`). -/
public def ltComb : Fun :=
  abstract2 (.app subComb (.pair (.succ (.var 0)) (.var 1)))

/-- `ltComb ⟨a, b⟩ = s a - b` in `T`. -/
public def dLtComb (a b : Term) :
    Deriv (.eq (.app ltComb (.pair a b)) (.app subComb (.pair (.succ a) b))) :=
  dAbstract2 _ rfl a b

/-! ### Section 5: Least-Witness Search Combinator `firstHitComb` -/

/-- `firstHitComb P ⟨param, k⟩` returns the least `j < k` such that `P ⟨param, j⟩ = O`, or `k`
if no such `j < k` exists. -/
public def firstHitComb (P : Fun) : Fun :=
  .prec .zero (abstract3
    (.app ifZeroComb (.pair
      (.pair
        (.app ifZeroComb (.pair (.pair (.var 1) (.succ (.var 1)))
          (.app P (.pair (.var 0) (.var 1)))))
        (.var 2))
      (.app subComb (.pair (.var 1) (.var 2))))))

/-- `firstHitComb P ⟨param, O⟩ = O` in `T`. -/
public def dFirstHitZero (P : Fun) (param : Term) :
    Deriv (.eq (.app (firstHitComb P) (.pair param .zero)) .zero) :=
  dEqTrans (.axPrecZero .zero _ param) (.axZero param)

/-- Recursive step equation of `firstHitComb P` in `T`. -/
public def dFirstHitSucc (P : Fun) (param k : Term) :
    Deriv (.eq (.app (firstHitComb P) (.pair param (.succ k)))
      (.app ifZeroComb (.pair
        (.pair
          (.app ifZeroComb (.pair (.pair k (.succ k)) (.app P (.pair param k))))
          (.app (firstHitComb P) (.pair param k)))
        (.app subComb (.pair k (.app (firstHitComb P) (.pair param k))))))) :=
  dEqTrans (.axPrecSucc .zero _ param k)
    (dAbstract3 _ rfl param k (.app (firstHitComb P) (.pair param k)))

/-- `firstHitComb P ⟨param, k⟩ ≤ k` in `T`. -/
public def dFirstHitLe (P : Fun) (param k : Term) :
    Deriv (.eq (.app subComb (.pair (.app (firstHitComb P) (.pair param k)) k)) .zero) := by
  let pV := Term.var 1
  let kV := Term.var 0
  let fh (t : Term) : Term := .app (firstHitComb P) (.pair pV t)
  let A : Formula := .eq (.app subComb (.pair (fh kV) kV)) .zero
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · exact dEqTrans (dCongApp subComb (dCongPair (dFirstHitZero P pV) (.axRefl .zero)))
        (dSubZero .zero)
    · let c1 : Formula := .eq (.app subComb (.pair kV (fh kV))) .zero
      let c2 : Formula := .eq (.app P (.pair pV kV)) .zero
      refine DerivCtx.byCases (P := c1) ?_ ?_
      · refine DerivCtx.byCases (P := c2) ?_ ?_
        · let Γ1 : List Formula := [c2, c1, A]
          have hVal : DerivCtx Γ1 (.eq (fh (.succ kV)) kV) :=
            DerivCtx.eqTrans4 (.ofDeriv (dFirstHitSucc P pV kV))
              (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp1))
              (.ofDeriv (dIfZeroZero _ _))
              (DerivCtx.eqTrans
                (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
                (.ofDeriv (dIfZeroZero kV (.succ kV))))
          exact DerivCtx.eqTrans (DerivCtx.congApp subComb (DerivCtx.congPair hVal (.eqRefl _)))
            (.mp (.ofDeriv (dLeSuccRight kV kV)) (.ofDeriv (dSubSelf kV)))
        · let Γ2 : List Formula := [.neg c2, c1, A]
          have hVal : DerivCtx Γ2 (.eq (fh (.succ kV)) (.succ kV)) :=
            DerivCtx.eqTrans4 (.ofDeriv (dFirstHitSucc P pV kV))
              (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp1))
              (.ofDeriv (dIfZeroZero _ _))
              (.mp (.ofDeriv (dIfZeroNeZero kV (.succ kV) _)) .hyp0)
          exact DerivCtx.eqTrans (DerivCtx.congApp subComb (DerivCtx.congPair hVal (.eqRefl _)))
            (.ofDeriv (dSubSelf (.succ kV)))
      · let Γ3 : List Formula := [.neg c1, A]
        have hVal : DerivCtx Γ3 (.eq (fh (.succ kV)) (fh kV)) :=
          DerivCtx.eqTrans (.ofDeriv (dFirstHitSucc P pV kV))
            (.mp (.ofDeriv (dIfZeroNeZero _ (fh kV) _)) .hyp0)
        exact DerivCtx.eqTrans (DerivCtx.congApp subComb (DerivCtx.congPair hVal (.eqRefl _)))
          (.mp (.ofDeriv (dLeSuccRight (fh kV) kV)) .hyp1)
  exact hInd.subst2 k param

/-- Soundness of `firstHitComb`: if `firstHit P ⟨param, k⟩ ≠ k`, then `P ⟨param, firstHit⟩ = O`. -/
public def dFirstHitSound (P : Fun) (param k : Term) :
    Deriv (.imp (.neg (.eq (.app (firstHitComb P) (.pair param k)) k))
      (.eq (.app P (.pair param (.app (firstHitComb P) (.pair param k)))) .zero)) := by
  let pV := Term.var 1
  let kV := Term.var 0
  let fh (t : Term) : Term := .app (firstHitComb P) (.pair pV t)
  let A : Formula := .imp (.neg (.eq (fh kV) kV)) (.eq (.app P (.pair pV (fh kV))) .zero)
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · exact (DerivCtx.exFalso _ .hyp0 (.ofDeriv (dFirstHitZero P pV))).deduct.toDeriv
    · let c0 : Formula := .neg (.eq (fh (.succ kV)) (.succ kV))
      let c1 : Formula := .eq (.app subComb (.pair kV (fh kV))) .zero
      let c2 : Formula := .eq (.app P (.pair pV kV)) .zero
      refine (DerivCtx.byCases (P := c1) ?_ ?_).deduct
      · refine DerivCtx.byCases (P := c2) ?_ ?_
        · let Γ1 : List Formula := [c2, c1, c0, A]
          have hVal : DerivCtx Γ1 (.eq (fh (.succ kV)) kV) :=
            DerivCtx.eqTrans4 (.ofDeriv (dFirstHitSucc P pV kV))
              (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp1))
              (.ofDeriv (dIfZeroZero _ _))
              (DerivCtx.eqTrans
                (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
                (.ofDeriv (dIfZeroZero kV (.succ kV))))
          exact DerivCtx.eqTrans
            (DerivCtx.congApp P (DerivCtx.congPair (.eqRefl pV) hVal)) .hyp0
        · let Γ2 : List Formula := [.neg c2, c1, c0, A]
          have hVal : DerivCtx Γ2 (.eq (fh (.succ kV)) (.succ kV)) :=
            DerivCtx.eqTrans4 (.ofDeriv (dFirstHitSucc P pV kV))
              (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp1))
              (.ofDeriv (dIfZeroZero _ _))
              (.mp (.ofDeriv (dIfZeroNeZero kV (.succ kV) _)) .hyp0)
          exact DerivCtx.exFalso _ .hyp2 hVal
      · let Γ3 : List Formula := [.neg c1, c0, A]
        have hVal : DerivCtx Γ3 (.eq (fh (.succ kV)) (fh kV)) :=
          DerivCtx.eqTrans (.ofDeriv (dFirstHitSucc P pV kV))
            (.mp (.ofDeriv (dIfZeroNeZero _ (fh kV) _)) .hyp0)
        have hNeK : DerivCtx Γ3 (.neg (.eq (fh kV) kV)) :=
          DerivCtx.negIntro
            (DerivCtx.eqTrans (DerivCtx.congApp subComb (DerivCtx.congPair (.eqRefl kV) .hyp0))
              (.ofDeriv (dSubSelf kV))) .hyp1
        exact DerivCtx.eqTrans
          (DerivCtx.congApp P (DerivCtx.congPair (.eqRefl pV) hVal)) (.mp .hyp2 hNeK)
  exact hInd.subst2 k param

/-- Minimality of `firstHitComb`: if `j < firstHit P ⟨param, k⟩`, then `P ⟨param, j⟩ ≠ O`. -/
public def dFirstHitMinimal (P : Fun) (param k j : Term) :
    Deriv (.imp (.eq (.app subComb (.pair (.succ j) (.app (firstHitComb P) (.pair param k))))
        .zero)
      (.neg (.eq (.app P (.pair param j)) .zero))) := by
  let pV := Term.var 1
  let jV := Term.var 2
  let kV := Term.var 0
  let fh (t : Term) : Term := .app (firstHitComb P) (.pair pV t)
  let A : Formula :=
    .imp (.eq (.app subComb (.pair (.succ jV) (fh kV))) .zero)
      (.neg (.eq (.app P (.pair pV jV)) .zero))
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · exact (DerivCtx.exFalso _ (.succNeZero jV)
        (DerivCtx.eqTrans3 (DerivCtx.eqSymm (.ofDeriv (dSubZero (.succ jV))))
          (DerivCtx.congApp subComb
            (DerivCtx.congPair (.eqRefl _) (DerivCtx.eqSymm (.ofDeriv (dFirstHitZero P pV)))))
          .hyp0)).deduct.toDeriv
    · let c0 : Formula := .eq (.app subComb (.pair (.succ jV) (fh (.succ kV)))) .zero
      let c1 : Formula := .eq (.app subComb (.pair kV (fh kV))) .zero
      let c2 : Formula := .eq (.app P (.pair pV kV)) .zero
      refine (DerivCtx.byCases (P := c1) ?_ ?_).deduct
      · let Γc1 : List Formula := [c1, c0, A]
        have hFhEqK : DerivCtx Γc1 (.eq (fh kV) kV) :=
          .mp (.mp (.ofDeriv (dLeAntisymm (fh kV) kV)) (.ofDeriv (dFirstHitLe P pV kV))) .hyp0
        refine DerivCtx.byCases (P := c2) ?_ ?_
        · let Γ1 : List Formula := [c2, c1, c0, A]
          have hVal : DerivCtx Γ1 (.eq (fh (.succ kV)) kV) :=
            DerivCtx.eqTrans4 (.ofDeriv (dFirstHitSucc P pV kV))
              (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp1))
              (.ofDeriv (dIfZeroZero _ _))
              (DerivCtx.eqTrans
                (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
                (.ofDeriv (dIfZeroZero kV (.succ kV))))
          have hLt : DerivCtx Γ1 (.eq (.app subComb (.pair (.succ jV) (fh kV))) .zero) :=
            DerivCtx.eqTrans
              (DerivCtx.congApp subComb (DerivCtx.congPair (.eqRefl _)
                (DerivCtx.eqTrans hFhEqK.shift (DerivCtx.eqSymm hVal)))) .hyp2
          exact .mp .hyp3 hLt
        · let Γ2 : List Formula := [.neg c2, c1, c0, A]
          have hVal : DerivCtx Γ2 (.eq (fh (.succ kV)) (.succ kV)) :=
            DerivCtx.eqTrans4 (.ofDeriv (dFirstHitSucc P pV kV))
              (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp1))
              (.ofDeriv (dIfZeroZero _ _))
              (.mp (.ofDeriv (dIfZeroNeZero kV (.succ kV) _)) .hyp0)
          have hjLeK : DerivCtx Γ2 (.eq (.app subComb (.pair jV kV)) .zero) :=
            DerivCtx.eqTrans3 (DerivCtx.eqSymm (.ofDeriv (dSuccSubSucc jV kV)))
              (DerivCtx.congApp subComb (DerivCtx.congPair (.eqRefl _) (DerivCtx.eqSymm hVal)))
              .hyp2
          refine DerivCtx.byCases (P := .eq jV kV) ?_ ?_
          · exact DerivCtx.negIntro
              (DerivCtx.eqTrans (DerivCtx.congApp P (DerivCtx.congPair (.eqRefl pV)
                (DerivCtx.eqSymm .hyp1))) .hyp0) .hyp2
          · let Γ2b : List Formula := [.neg (.eq jV kV), .neg c2, c1, c0, A]
            have hjLtK : DerivCtx Γ2b (.eq (.app subComb (.pair (.succ jV) kV)) .zero) := by
              refine DerivCtx.byCases (P := .eq (.app subComb (.pair kV jV)) .zero) ?_ ?_
              · exact DerivCtx.exFalso _ .hyp1
                  (.mp (.mp (.ofDeriv (dLeAntisymm jV kV)) hjLeK.shift.shift) .hyp0)
              · exact .mp (.ofDeriv (dGtOfNotLe kV jV)) .hyp0
            have hLt : DerivCtx Γ2b (.eq (.app subComb (.pair (.succ jV) (fh kV))) .zero) :=
              DerivCtx.eqTrans
                (DerivCtx.congApp subComb
                  (DerivCtx.congPair (.eqRefl _) hFhEqK.shift.shift))
                hjLtK
            exact .mp DerivCtx.hyp3.shift hLt
      · let Γ3 : List Formula := [.neg c1, c0, A]
        have hVal : DerivCtx Γ3 (.eq (fh (.succ kV)) (fh kV)) :=
          DerivCtx.eqTrans (.ofDeriv (dFirstHitSucc P pV kV))
            (.mp (.ofDeriv (dIfZeroNeZero _ (fh kV) _)) .hyp0)
        exact .mp .hyp2 (DerivCtx.eqTrans
          (DerivCtx.congApp subComb (DerivCtx.congPair (.eqRefl _) (DerivCtx.eqSymm hVal))) .hyp1)
  exact hInd.subst3 k param j

/-- Completeness of `firstHitComb`: if `P ⟨param, j⟩ = O`, then `firstHit P ⟨param, k⟩ ≤ j`
(for any `k`). In particular, when `j < k`, `firstHit P ⟨param, k⟩ ≠ k`. -/
public def dFirstHitComplete (P : Fun) (param k j : Term) :
    Deriv (.imp (.eq (.app P (.pair param j)) .zero)
      (.eq (.app subComb (.pair (.app (firstHitComb P) (.pair param k)) j)) .zero)) := by
  let c : Formula := .eq (.app subComb (.pair (.app (firstHitComb P) (.pair param k)) j)) .zero
  refine (DerivCtx.byCases (P := c) ?_ ?_).deduct.toDeriv
  · exact .hyp0
  · let Γ : List Formula := [.neg c, .eq (.app P (.pair param j)) .zero]
    have hLt : DerivCtx Γ
        (.eq (.app subComb (.pair (.succ j) (.app (firstHitComb P) (.pair param k)))) .zero) :=
      .mp (.ofDeriv (dGtOfNotLe (.app (firstHitComb P) (.pair param k)) j)) .hyp0
    exact DerivCtx.exFalso _ (.mp (.ofDeriv (dFirstHitMinimal P param k j)) hLt) .hyp1

/-! ### Section 6: Universal Strict Stack-Framing Theorem -/

/-- Generic strict stack-framing theorem in `T`:
if `step · O = O` (absorbing error state `O`) and `step` commutes with `frame ⟨·, ctx⟩` on every
non-failing state (`step · s ≠ O`), then any `t`-step non-failing run `iter step ⟨s, t⟩ ≠ O`
commutes with `frame ⟨·, ctx⟩`. -/
public def dStrictFrame (step frame : Fun)
    (hErr : Deriv (.eq (.app step .zero) .zero))
    (hStep : (s ctx : Term) → Deriv (.imp (.neg (.eq (.app step s) .zero))
      (.eq (.app step (.app frame (.pair s ctx)))
        (.app frame (.pair (.app step s) ctx)))))
    (s ctx t : Term) :
    Deriv (.imp (.neg (.eq (.app (iterComb step) (.pair s t)) .zero))
      (.eq (.app (iterComb step) (.pair (.app frame (.pair s ctx)) t))
        (.app frame (.pair (.app (iterComb step) (.pair s t)) ctx)))) := by
  let sV := Term.var 1
  let cV := Term.var 2
  let tV := Term.var 0
  let run (x k : Term) : Term := .app (iterComb step) (.pair x k)
  let A : Formula :=
    .imp (.neg (.eq (run sV tV) .zero))
      (.eq (run (.app frame (.pair sV cV)) tV) (.app frame (.pair (run sV tV) cV)))
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · exact (DerivCtx.eqTrans (.ofDeriv (dIterZero step _))
        (DerivCtx.congApp frame
          (DerivCtx.congPair (DerivCtx.eqSymm (.ofDeriv (dIterZero step sV)))
            (.eqRefl cV)))).deduct.toDeriv
    · let Γ : List Formula := [.neg (.eq (run sV (.succ tV)) .zero), A]
      have hStepNe : DerivCtx Γ (.neg (.eq (.app step (run sV tV)) .zero)) :=
        DerivCtx.negIntro
          (DerivCtx.eqTrans (.ofDeriv (dIterSucc step sV tV)) .hyp0) .hyp1
      have hPrevNe : DerivCtx Γ (.neg (.eq (run sV tV) .zero)) :=
        DerivCtx.negIntro
          (DerivCtx.eqTrans (DerivCtx.congApp step .hyp0) (.ofDeriv hErr)) hStepNe.shift
      have hIH : DerivCtx Γ
          (.eq (run (.app frame (.pair sV cV)) tV) (.app frame (.pair (run sV tV) cV))) :=
        .mp .hyp1 hPrevNe
      exact (DerivCtx.eqTrans4
        (.ofDeriv (dIterSucc step (.app frame (.pair sV cV)) tV))
        (DerivCtx.congApp step hIH)
        (.mp (.ofDeriv (hStep (run sV tV) cV)) hStepNe)
        (DerivCtx.congApp frame
          (DerivCtx.congPair (DerivCtx.eqSymm (.ofDeriv (dIterSucc step sV tV)))
            (.eqRefl cV)))).deduct
  exact hInd.subst3 t s ctx

end Papers.arxiv_2606_12462
