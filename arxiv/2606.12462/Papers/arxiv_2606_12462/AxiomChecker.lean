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

public import Papers.arxiv_2606_12462.Substitution

/-!
# Object-Level Axiom Generator and Soundness for Basic Recursive Arithmetic `T`

Defines the primitive recursive axiom-instance generator `axComb : Fun` covering all 28 axiom
schemes of `Deriv` (propositional Hilbert axioms, equality axioms, Peano axioms, combinator
defining equations, and Cantor pairing equations). Proves internal object-level axiom evaluation
lemmas `dAx*` in `T` (used by Theorem 12) and meta-level soundness
`axComb_sound : evalFun axComb spec ≠ 0 → ∃ A, evalFun axComb spec = codeFormula A ∧ Thm A`.

## Main definitions

- `axComb0`, `axComb1`, `axComb2`, `axComb3`, `axComb`

## Main results

- `dAxRefl`, `dAxSymm`, `dAxTrans`, `dAxCongSucc`, `dAxCongPair`, `dAxCongApp`
- `dAxZero`, `dAxSucc`, `dAxComp`, `dAxPair`, `dAxPrecZero`, `dAxPrecSucc`
- `dAxLeftZero`, `dAxRightZero`, `dAxLeftSuccZero`, `dAxLeftSuccSucc`, `dAxRightSuccZero`,
  `dAxRightSuccSucc`, `dAxPairZeroZero`, `dAxPairSuccZero`, `dAxPairSucc`, `dAxLeftPair`,
  `dAxRightPair`
- `evalFun_axComb_deriv` (for all 28 axiom constructors)
- `axComb_sound`
-/

public section

namespace Papers.arxiv_2606_12462

/-! ### Section 1: Axiom Generator Combinators `axComb0`..`axComb3` and `axComb` -/

private def guard0 (cond body : Term) : Term :=
  .app ifZeroComb (.pair (.pair body .zero) cond)

private def and2T (a b : Term) : Term := .app andComb (.pair a b)
private def and3T (a b c : Term) : Term := and2T a (and2T b c)
private def and4T (a b c d : Term) : Term := and2T (and2T a b) (and2T c d)

private def switch7 (off : Term) (b0 b1 b2 b3 b4 b5 b6 : Term) : Term :=
  .app ifZeroComb (.pair (.pair b0
    (.app ifZeroComb (.pair (.pair b1
      (.app ifZeroComb (.pair (.pair b2
        (.app ifZeroComb (.pair (.pair b3
          (.app ifZeroComb (.pair (.pair b4
            (.app ifZeroComb (.pair (.pair b5
              (.app ifZeroComb (.pair (.pair b6 .zero) (.app eq0Comb (.pair off (numeral 6))))))
              (.app eq0Comb (.pair off (numeral 5))))))
            (.app eq0Comb (.pair off (numeral 4))))))
          (.app eq0Comb (.pair off (numeral 3))))))
        (.app eq0Comb (.pair off (numeral 2))))))
      (.app eq0Comb (.pair off (numeral 1))))))
    off)

/-- Axiom generator block 0 (tags `0..6`: `axK`, `axS`, `axContra`, `axRefl`, `axSymm`,
`axTrans`, `axCongSucc`). -/
public def axComb0 : Fun :=
  let off : Term := .var 0
  let a : Term := .var 1
  let a1 : Term := .app .left a
  let a2 : Term := .app .right a
  let a21 : Term := .app .left a2
  let a22 : Term := .app .right a2
  let b0 : Term := guard0 (and2T (.app isFormulaComb a1) (.app isFormulaComb a2))
    (codeFormImpTerm a1 (codeFormImpTerm a2 a1))
  let b1 : Term := guard0 (and3T (.app isFormulaComb a1) (.app isFormulaComb a21)
      (.app isFormulaComb a22))
    (codeFormImpTerm (codeFormImpTerm a1 (codeFormImpTerm a21 a22))
      (codeFormImpTerm (codeFormImpTerm a1 a21) (codeFormImpTerm a1 a22)))
  let b2 : Term := guard0 (and2T (.app isFormulaComb a1) (.app isFormulaComb a2))
    (codeFormImpTerm (codeFormImpTerm (codeFormNegTerm a2) (codeFormNegTerm a1))
      (codeFormImpTerm a1 a2))
  let b3 : Term := guard0 (.app isTermComb a) (codeFormEqTerm a a)
  let b4 : Term := guard0 (and2T (.app isTermComb a1) (.app isTermComb a2))
    (codeFormImpTerm (codeFormEqTerm a1 a2) (codeFormEqTerm a2 a1))
  let b5 : Term := guard0 (and3T (.app isTermComb a1) (.app isTermComb a21) (.app isTermComb a22))
    (codeFormImpTerm (codeFormEqTerm a1 a21)
      (codeFormImpTerm (codeFormEqTerm a21 a22) (codeFormEqTerm a1 a22)))
  let b6 : Term := guard0 (and2T (.app isTermComb a1) (.app isTermComb a2))
    (codeFormImpTerm (codeFormEqTerm a1 a2)
      (codeFormEqTerm (codeTermSuccTerm a1) (codeTermSuccTerm a2)))
  abstract2 (switch7 off b0 b1 b2 b3 b4 b5 b6)

/-- Axiom generator block 1 (tags `7..13`: `axCongPair`, `axCongApp`, `axSuccNeZero`,
`axSuccInj`, `axZero`, `axSucc`, `axComp`). -/
public def axComb1 : Fun :=
  let off : Term := .var 0
  let a : Term := .var 1
  let a1 : Term := .app .left a
  let a2 : Term := .app .right a
  let a11 : Term := .app .left a1
  let a12 : Term := .app .right a1
  let a21 : Term := .app .left a2
  let a22 : Term := .app .right a2
  let b0 : Term := guard0 (and4T (.app isTermComb a11) (.app isTermComb a12)
      (.app isTermComb a21) (.app isTermComb a22))
    (codeFormImpTerm (codeFormEqTerm a11 a12)
      (codeFormImpTerm (codeFormEqTerm a21 a22)
        (codeFormEqTerm (codeTermPairTerm a11 a21) (codeTermPairTerm a12 a22))))
  let b1 : Term := guard0 (and3T (.app isFunComb a1) (.app isTermComb a21) (.app isTermComb a22))
    (codeFormImpTerm (codeFormEqTerm a21 a22)
      (codeFormEqTerm (codeTermAppTerm a1 a21) (codeTermAppTerm a1 a22)))
  let b2 : Term := guard0 (.app isTermComb a)
    (codeFormNegTerm (codeFormEqTerm (codeTermSuccTerm a) codeTermZeroTerm))
  let b3 : Term := guard0 (and2T (.app isTermComb a1) (.app isTermComb a2))
    (codeFormImpTerm (codeFormEqTerm (codeTermSuccTerm a1) (codeTermSuccTerm a2))
      (codeFormEqTerm a1 a2))
  let b4 : Term := guard0 (.app isTermComb a)
    (codeFormEqTerm (codeTermAppTerm codeFunZeroTerm a) codeTermZeroTerm)
  let b5 : Term := guard0 (.app isTermComb a)
    (codeFormEqTerm (codeTermAppTerm codeFunSuccTerm a) (codeTermSuccTerm a))
  let b6 : Term := guard0 (and3T (.app isFunComb a1) (.app isFunComb a21) (.app isTermComb a22))
    (codeFormEqTerm (codeTermAppTerm (codeFunCompTerm a1 a21) a22)
      (codeTermAppTerm a1 (codeTermAppTerm a21 a22)))
  abstract2 (switch7 off b0 b1 b2 b3 b4 b5 b6)

/-- Axiom generator block 2 (tags `14..20`: `axPair`, `axPrecZero`, `axPrecSucc`, `axLeftZero`,
`axRightZero`, `axLeftSuccZero`, `axLeftSuccSucc`). -/
public def axComb2 : Fun :=
  let off : Term := .var 0
  let a : Term := .var 1
  let a1 : Term := .app .left a
  let a2 : Term := .app .right a
  let a11 : Term := .app .left a1
  let a12 : Term := .app .right a1
  let a21 : Term := .app .left a2
  let a22 : Term := .app .right a2
  let b0 : Term := guard0 (and3T (.app isFunComb a1) (.app isFunComb a21) (.app isTermComb a22))
    (codeFormEqTerm (codeTermAppTerm (codeFunPairTerm a1 a21) a22)
      (codeTermPairTerm (codeTermAppTerm a1 a22) (codeTermAppTerm a21 a22)))
  let b1 : Term := guard0 (and3T (.app isFunComb a1) (.app isFunComb a21) (.app isTermComb a22))
    (codeFormEqTerm (codeTermAppTerm (codeFunPrecTerm a1 a21)
      (codeTermPairTerm a22 codeTermZeroTerm)) (codeTermAppTerm a1 a22))
  let b2 : Term := guard0 (and4T (.app isFunComb a11) (.app isFunComb a12)
      (.app isTermComb a21) (.app isTermComb a22))
    (codeFormEqTerm (codeTermAppTerm (codeFunPrecTerm a11 a12)
        (codeTermPairTerm a21 (codeTermSuccTerm a22)))
      (codeTermAppTerm a12 (codeTermPairTerm a21 (codeTermPairTerm a22
        (codeTermAppTerm (codeFunPrecTerm a11 a12) (codeTermPairTerm a21 a22))))))
  let b3 : Term := codeFormEqTerm (codeTermAppTerm codeFunLeftTerm codeTermZeroTerm)
    codeTermZeroTerm
  let b4 : Term := codeFormEqTerm (codeTermAppTerm codeFunRightTerm codeTermZeroTerm)
    codeTermZeroTerm
  let b5 : Term := guard0 (.app isTermComb a)
    (codeFormImpTerm (codeFormEqTerm (codeTermAppTerm codeFunLeftTerm a) codeTermZeroTerm)
      (codeFormEqTerm (codeTermAppTerm codeFunLeftTerm (codeTermSuccTerm a))
        (codeTermSuccTerm (codeTermAppTerm codeFunRightTerm a))))
  let b6 : Term := guard0 (and2T (.app isTermComb a1) (.app isTermComb a2))
    (codeFormImpTerm (codeFormEqTerm (codeTermAppTerm codeFunLeftTerm a1) (codeTermSuccTerm a2))
      (codeFormEqTerm (codeTermAppTerm codeFunLeftTerm (codeTermSuccTerm a1)) a2))
  abstract2 (switch7 off b0 b1 b2 b3 b4 b5 b6)

/-- Axiom generator block 3 (tags `21..27`: `axRightSuccZero`, `axRightSuccSucc`,
`axPairZeroZero`, `axPairSuccZero`, `axPairSucc`, `axLeftPair`, `axRightPair`). -/
public def axComb3 : Fun :=
  let off : Term := .var 0
  let a : Term := .var 1
  let a1 : Term := .app .left a
  let a2 : Term := .app .right a
  let b0 : Term := guard0 (.app isTermComb a)
    (codeFormImpTerm (codeFormEqTerm (codeTermAppTerm codeFunLeftTerm a) codeTermZeroTerm)
      (codeFormEqTerm (codeTermAppTerm codeFunRightTerm (codeTermSuccTerm a)) codeTermZeroTerm))
  let b1 : Term := guard0 (and2T (.app isTermComb a1) (.app isTermComb a2))
    (codeFormImpTerm (codeFormEqTerm (codeTermAppTerm codeFunLeftTerm a1) (codeTermSuccTerm a2))
      (codeFormEqTerm (codeTermAppTerm codeFunRightTerm (codeTermSuccTerm a1))
        (codeTermSuccTerm (codeTermAppTerm codeFunRightTerm a1))))
  let b2 : Term := codeFormEqTerm (codeTermPairTerm codeTermZeroTerm codeTermZeroTerm)
    codeTermZeroTerm
  let b3 : Term := guard0 (.app isTermComb a)
    (codeFormEqTerm (codeTermPairTerm (codeTermSuccTerm a) codeTermZeroTerm)
      (codeTermSuccTerm (codeTermPairTerm codeTermZeroTerm a)))
  let b4 : Term := guard0 (and2T (.app isTermComb a1) (.app isTermComb a2))
    (codeFormEqTerm (codeTermPairTerm a1 (codeTermSuccTerm a2))
      (codeTermSuccTerm (codeTermPairTerm (codeTermSuccTerm a1) a2)))
  let b5 : Term := guard0 (and2T (.app isTermComb a1) (.app isTermComb a2))
    (codeFormEqTerm (codeTermAppTerm codeFunLeftTerm (codeTermPairTerm a1 a2)) a1)
  let b6 : Term := guard0 (and2T (.app isTermComb a1) (.app isTermComb a2))
    (codeFormEqTerm (codeTermAppTerm codeFunRightTerm (codeTermPairTerm a1 a2)) a2)
  abstract2 (switch7 off b0 b1 b2 b3 b4 b5 b6)

/-- Complete axiom generator `axComb ⟨tag, args⟩` for all 28 axiom schemes of `T`. -/
public def axComb : Fun :=
  let tag : Term := .var 0
  let args : Term := .var 1
  abstract2 (.app ifZeroComb (.pair
    (.pair (.app axComb0 (.pair tag args))
      (.app ifZeroComb (.pair
        (.pair (.app axComb1 (.pair (.app subComb (.pair tag (numeral 7))) args))
          (.app ifZeroComb (.pair
            (.pair (.app axComb2 (.pair (.app subComb (.pair tag (numeral 14))) args))
              (.app ifZeroComb (.pair
                (.pair (.app axComb3 (.pair (.app subComb (.pair tag (numeral 21))) args)) .zero)
                (.app subComb (.pair tag (numeral 27))))))
            (.app subComb (.pair tag (numeral 20))))))
        (.app subComb (.pair tag (numeral 13))))))
    (.app subComb (.pair tag (numeral 6)))))

/-! ### Section 2: Object-Level Axiom Evaluation Lemmas in `T` -/

private def dSubNumeral (a b : Nat) :
    Deriv (.eq (.app subComb (.pair (numeral a) (numeral b))) (numeral (a - b))) := by
  have h := evalFun_numeral subComb (cantorPair a b)
  rw [evalFun_subComb] at h
  exact dEqTrans (dCongApp subComb (dPairNumeral a b)) h

private def dSwitch7_0 (b0 b1 b2 b3 b4 b5 b6 : Term) :
    Deriv (.eq (switch7 (numeral 0) b0 b1 b2 b3 b4 b5 b6) b0) :=
  dIfZeroZero _ _

private def dSwitch7_1 (b0 b1 b2 b3 b4 b5 b6 : Term) :
    Deriv (.eq (switch7 (numeral 1) b0 b1 b2 b3 b4 b5 b6) b1) :=
  dEqTrans (dIfZeroSucc _ _ .zero) (dIfEqTrue (.axRefl (numeral 1)) _ _)

private def dSwitch7_2 (b0 b1 b2 b3 b4 b5 b6 : Term) :
    Deriv (.eq (switch7 (numeral 2) b0 b1 b2 b3 b4 b5 b6) b2) :=
  dEqTrans3 (dIfZeroSucc _ _ (numeral 1))
    (dIfEqFalse (dNumeralNe (by decide : (2 : Nat) ≠ 1)) _ _)
    (dIfEqTrue (.axRefl (numeral 2)) _ _)

private def dSwitch7_3 (b0 b1 b2 b3 b4 b5 b6 : Term) :
    Deriv (.eq (switch7 (numeral 3) b0 b1 b2 b3 b4 b5 b6) b3) :=
  dEqTrans4 (dIfZeroSucc _ _ (numeral 2))
    (dIfEqFalse (dNumeralNe (by decide : (3 : Nat) ≠ 1)) _ _)
    (dIfEqFalse (dNumeralNe (by decide : (3 : Nat) ≠ 2)) _ _)
    (dIfEqTrue (.axRefl (numeral 3)) _ _)

private def dSwitch7_4 (b0 b1 b2 b3 b4 b5 b6 : Term) :
    Deriv (.eq (switch7 (numeral 4) b0 b1 b2 b3 b4 b5 b6) b4) :=
  dEqTrans4 (dIfZeroSucc _ _ (numeral 3))
    (dIfEqFalse (dNumeralNe (by decide : (4 : Nat) ≠ 1)) _ _)
    (dEqTrans (dIfEqFalse (dNumeralNe (by decide : (4 : Nat) ≠ 2)) _ _)
      (dIfEqFalse (dNumeralNe (by decide : (4 : Nat) ≠ 3)) _ _))
    (dIfEqTrue (.axRefl (numeral 4)) _ _)

private def dSwitch7_5 (b0 b1 b2 b3 b4 b5 b6 : Term) :
    Deriv (.eq (switch7 (numeral 5) b0 b1 b2 b3 b4 b5 b6) b5) :=
  dEqTrans4 (dIfZeroSucc _ _ (numeral 4))
    (dEqTrans (dIfEqFalse (dNumeralNe (by decide : (5 : Nat) ≠ 1)) _ _)
      (dIfEqFalse (dNumeralNe (by decide : (5 : Nat) ≠ 2)) _ _))
    (dEqTrans (dIfEqFalse (dNumeralNe (by decide : (5 : Nat) ≠ 3)) _ _)
      (dIfEqFalse (dNumeralNe (by decide : (5 : Nat) ≠ 4)) _ _))
    (dIfEqTrue (.axRefl (numeral 5)) _ _)

private def dSwitch7_6 (b0 b1 b2 b3 b4 b5 b6 : Term) :
    Deriv (.eq (switch7 (numeral 6) b0 b1 b2 b3 b4 b5 b6) b6) :=
  dEqTrans4 (dIfZeroSucc _ _ (numeral 5))
    (dEqTrans3 (dIfEqFalse (dNumeralNe (by decide : (6 : Nat) ≠ 1)) _ _)
      (dIfEqFalse (dNumeralNe (by decide : (6 : Nat) ≠ 2)) _ _)
      (dIfEqFalse (dNumeralNe (by decide : (6 : Nat) ≠ 3)) _ _))
    (dEqTrans (dIfEqFalse (dNumeralNe (by decide : (6 : Nat) ≠ 4)) _ _)
      (dIfEqFalse (dNumeralNe (by decide : (6 : Nat) ≠ 5)) _ _))
    (dIfEqTrue (.axRefl (numeral 6)) _ _)

private theorem eval_numeral_subst2 (n : Nat) (u₀ u₁ : Term) :
    (numeral n).subst2 u₀ u₁ = numeral n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [numeral_succ, Term.subst2_succ, ih]

private def dAxUnfold (tag args : Term) :
    Deriv (.eq (.app axComb (.pair tag args))
      (.app ifZeroComb (.pair
        (.pair (.app axComb0 (.pair tag args))
          (.app ifZeroComb (.pair
            (.pair (.app axComb1 (.pair (.app subComb (.pair tag (numeral 7))) args))
              (.app ifZeroComb (.pair
                (.pair (.app axComb2 (.pair (.app subComb (.pair tag (numeral 14))) args))
                  (.app ifZeroComb (.pair
                    (.pair (.app axComb3
                      (.pair (.app subComb (.pair tag (numeral 21))) args)) .zero)
                    (.app subComb (.pair tag (numeral 27))))))
                (.app subComb (.pair tag (numeral 20))))))
            (.app subComb (.pair tag (numeral 13))))))
        (.app subComb (.pair tag (numeral 6)))))) := by
  have h := dAbstract2 (.app ifZeroComb (.pair
    (.pair (.app axComb0 (.pair (.var 0) (.var 1)))
      (.app ifZeroComb (.pair
        (.pair (.app axComb1 (.pair (.app subComb (.pair (.var 0) (numeral 7))) (.var 1)))
          (.app ifZeroComb (.pair
            (.pair (.app axComb2 (.pair (.app subComb (.pair (.var 0) (numeral 14))) (.var 1)))
              (.app ifZeroComb (.pair
                (.pair (.app axComb3 (.pair (.app subComb (.pair (.var 0) (numeral 21))) (.var 1)))
                  .zero)
                (.app subComb (.pair (.var 0) (numeral 27))))))
            (.app subComb (.pair (.var 0) (numeral 20))))))
        (.app subComb (.pair (.var 0) (numeral 13))))))
    (.app subComb (.pair (.var 0) (numeral 6))))) rfl tag args
  simpa only [axComb, Term.subst2_zero, Term.subst2_var0, Term.subst2_var1, Term.subst2_var_ge2,
    Term.subst2_succ, Term.subst2_pair, Term.subst2_app, ↓reduceIte, eval_numeral_subst2] using h

private def dAxBlock0 (tag : Nat) (ht : tag ≤ 6) (args : Term) :
    Deriv (.eq (.app axComb (.pair (numeral tag) args)) (.app axComb0 (.pair (numeral tag) args)))
      :=
  dEqTrans3 (dAxUnfold (numeral tag) args)
    (dCongApp ifZeroComb (dCongPair (.axRefl _) (dLeNumeral ht)))
    (dIfZeroZero _ _)

private def dAxBlock1 (tag : Nat) (hlo : 6 < tag) (hhi : tag ≤ 13) (args : Term) :
    Deriv (.eq (.app axComb (.pair (numeral tag) args))
      (.app axComb1 (.pair (numeral (tag - 7)) args))) :=
  dEqTrans4 (dAxUnfold (numeral tag) args)
    (.mp (dIfZeroNeZero _ _ _) (dNotLeNumeral hlo))
    (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _) (dLeNumeral hhi))) (dIfZeroZero _ _))
    (dCongApp axComb1 (dCongPair (dSubNumeral tag 7) (.axRefl args)))

private def dAxBlock2 (tag : Nat) (hlo : 13 < tag) (hhi : tag ≤ 20) (args : Term) :
    Deriv (.eq (.app axComb (.pair (numeral tag) args))
      (.app axComb2 (.pair (numeral (tag - 14)) args))) :=
  dEqTrans4 (dAxUnfold (numeral tag) args)
    (dEqTrans (.mp (dIfZeroNeZero _ _ _) (dNotLeNumeral (show 6 < tag by omega)))
      (.mp (dIfZeroNeZero _ _ _) (dNotLeNumeral hlo)))
    (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _) (dLeNumeral hhi))) (dIfZeroZero _ _))
    (dCongApp axComb2 (dCongPair (dSubNumeral tag 14) (.axRefl args)))

private def dAxBlock3 (tag : Nat) (hlo : 20 < tag) (hhi : tag ≤ 27) (args : Term) :
    Deriv (.eq (.app axComb (.pair (numeral tag) args))
      (.app axComb3 (.pair (numeral (tag - 21)) args))) :=
  dEqTrans4 (dAxUnfold (numeral tag) args)
    (dEqTrans3 (.mp (dIfZeroNeZero _ _ _) (dNotLeNumeral (show 6 < tag by omega)))
      (.mp (dIfZeroNeZero _ _ _) (dNotLeNumeral (show 13 < tag by omega)))
      (.mp (dIfZeroNeZero _ _ _) (dNotLeNumeral hlo)))
    (dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _) (dLeNumeral hhi))) (dIfZeroZero _ _))
    (dCongApp axComb3 (dCongPair (dSubNumeral tag 21) (.axRefl args)))

private def dGuard0 {cond body : Term} (hc : Deriv (.eq cond .zero)) :
    Deriv (.eq (guard0 cond body) body) :=
  dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _) hc)) (dIfZeroZero body .zero)

private def dAnd2 {a b : Term} (ha : Deriv (.eq a .zero)) (hb : Deriv (.eq b .zero)) :
    Deriv (.eq (and2T a b) .zero) :=
  .mp (.mp (dAndIntro a b) ha) hb

private def dAnd3 {a b c : Term} (ha : Deriv (.eq a .zero)) (hb : Deriv (.eq b .zero))
    (hc : Deriv (.eq c .zero)) : Deriv (.eq (and3T a b c) .zero) :=
  dAnd2 ha (dAnd2 hb hc)

private def dAnd4 {a b c d : Term} (ha : Deriv (.eq a .zero)) (hb : Deriv (.eq b .zero))
    (hc : Deriv (.eq c .zero)) (hd : Deriv (.eq d .zero)) : Deriv (.eq (and4T a b c d) .zero) :=
  dAnd2 (dAnd2 ha hb) (dAnd2 hc hd)

/-- Object-level `axK` evaluation inside `T`. -/
public def dAxK (cA cB : Term)
    (hA : Deriv (.eq (.app isFormulaComb cA) .zero))
    (hB : Deriv (.eq (.app isFormulaComb cB) .zero)) :
    Deriv (.eq (.app axComb (.pair .zero (.pair cA cB)))
      (codeFormImpTerm cA (codeFormImpTerm cB cA))) :=
  dEqTrans4 (dAxBlock0 0 (by decide) (.pair cA cB)) (dAbstract2 _ rfl .zero (.pair cA cB))
    (dSwitch7_0 _ _ _ _ _ _ _)
    (dEqTrans (dGuard0 (dAnd2 (dEqTrans (dCongApp isFormulaComb (.axLeftPair cA cB)) hA)
      (dEqTrans (dCongApp isFormulaComb (.axRightPair cA cB)) hB)))
      (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axLeftPair cA cB)
        (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axRightPair cA cB) (.axLeftPair cA cB))))))))

/-- Object-level `axContra` evaluation inside `T`. -/
public def dAxContra (cA cB : Term)
    (hA : Deriv (.eq (.app isFormulaComb cA) .zero))
    (hB : Deriv (.eq (.app isFormulaComb cB) .zero)) :
    Deriv (.eq (.app axComb (.pair (numeral 2) (.pair cA cB)))
      (codeFormImpTerm (codeFormImpTerm (codeFormNegTerm cB) (codeFormNegTerm cA))
        (codeFormImpTerm cA cB))) :=
  dEqTrans4 (dAxBlock0 2 (by decide) (.pair cA cB)) (dAbstract2 _ rfl (numeral 2) (.pair cA cB))
    (dSwitch7_2 _ _ _ _ _ _ _)
    (dEqTrans (dGuard0 (dAnd2 (dEqTrans (dCongApp isFormulaComb (.axLeftPair cA cB)) hA)
      (dEqTrans (dCongApp isFormulaComb (.axRightPair cA cB)) hB)))
      (dCongSucc (dCongPair (.axRefl _) (dCongPair
        (dCongSucc (dCongPair (.axRefl _) (dCongPair
          (dCongSucc (dCongPair (.axRefl _) (.axRightPair cA cB)))
          (dCongSucc (dCongPair (.axRefl _) (.axLeftPair cA cB))))))
        (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axLeftPair cA cB) (.axRightPair cA cB))))))))

/-- Object-level `axRefl` evaluation inside `T`. -/
public def dAxRefl (ct : Term) (ht : Deriv (.eq (.app isTermComb ct) .zero)) :
    Deriv (.eq (.app axComb (.pair (numeral 3) ct)) (codeFormEqTerm ct ct)) :=
  dEqTrans4 (dAxBlock0 3 (by decide) ct) (dAbstract2 _ rfl (numeral 3) ct)
    (dSwitch7_3 _ _ _ _ _ _ _) (dGuard0 ht)

/-- Object-level `axSymm` evaluation inside `T`. -/
public def dAxSymm (ct cu : Term) (ht : Deriv (.eq (.app isTermComb ct) .zero))
    (hu : Deriv (.eq (.app isTermComb cu) .zero)) :
    Deriv (.eq (.app axComb (.pair (numeral 4) (.pair ct cu)))
      (codeFormImpTerm (codeFormEqTerm ct cu) (codeFormEqTerm cu ct))) := by
  have h1 := dEqTrans (dCongApp isTermComb (.axLeftPair ct cu)) ht
  have h2 := dEqTrans (dCongApp isTermComb (.axRightPair ct cu)) hu
  exact dEqTrans4 (dAxBlock0 4 (by decide) (.pair ct cu))
    (dAbstract2 _ rfl (numeral 4) (.pair ct cu))
    (dSwitch7_4 _ _ _ _ _ _ _)
    (dEqTrans (dGuard0 (dAnd2 h1 h2))
      (dCongSucc (dCongPair (.axRefl _) (dCongPair
        (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axLeftPair ct cu) (.axRightPair ct cu))))
        (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axRightPair ct cu) (.axLeftPair ct cu))))))))

/-- Object-level `axTrans` evaluation inside `T`. -/
public def dAxTrans (ct cu cw : Term) (ht : Deriv (.eq (.app isTermComb ct) .zero))
    (hu : Deriv (.eq (.app isTermComb cu) .zero)) (hw : Deriv (.eq (.app isTermComb cw) .zero)) :
    Deriv (.eq (.app axComb (.pair (numeral 5) (.pair ct (.pair cu cw))))
      (codeFormImpTerm (codeFormEqTerm ct cu)
        (codeFormImpTerm (codeFormEqTerm cu cw) (codeFormEqTerm ct cw)))) := by
  let p := Term.pair ct (.pair cu cw)
  have hL : Deriv (.eq (.app .left p) ct) := .axLeftPair ct _
  have hRL : Deriv (.eq (.app .left (.app .right p)) cu) :=
    dEqTrans (dCongApp .left (.axRightPair ct _)) (.axLeftPair cu cw)
  have hRR : Deriv (.eq (.app .right (.app .right p)) cw) :=
    dEqTrans (dCongApp .right (.axRightPair ct _)) (.axRightPair cu cw)
  exact dEqTrans4 (dAxBlock0 5 (by decide) p) (dAbstract2 _ rfl (numeral 5) p)
    (dSwitch7_5 _ _ _ _ _ _ _)
    (dEqTrans (dGuard0 (dAnd3 (dEqTrans (dCongApp isTermComb hL) ht)
      (dEqTrans (dCongApp isTermComb hRL) hu) (dEqTrans (dCongApp isTermComb hRR) hw)))
      (dCongSucc (dCongPair (.axRefl _) (dCongPair
        (dCongSucc (dCongPair (.axRefl _) (dCongPair hL hRL)))
        (dCongSucc (dCongPair (.axRefl _) (dCongPair
          (dCongSucc (dCongPair (.axRefl _) (dCongPair hRL hRR)))
          (dCongSucc (dCongPair (.axRefl _) (dCongPair hL hRR))))))))))

/-- Object-level `axCongSucc` evaluation inside `T`. -/
public def dAxCongSucc (ct cu : Term) (ht : Deriv (.eq (.app isTermComb ct) .zero))
    (hu : Deriv (.eq (.app isTermComb cu) .zero)) :
    Deriv (.eq (.app axComb (.pair (numeral 6) (.pair ct cu)))
      (codeFormImpTerm (codeFormEqTerm ct cu)
        (codeFormEqTerm (codeTermSuccTerm ct) (codeTermSuccTerm cu)))) := by
  have h1 := dEqTrans (dCongApp isTermComb (.axLeftPair ct cu)) ht
  have h2 := dEqTrans (dCongApp isTermComb (.axRightPair ct cu)) hu
  exact dEqTrans4 (dAxBlock0 6 (by decide) (.pair ct cu))
    (dAbstract2 _ rfl (numeral 6) (.pair ct cu))
    (dSwitch7_6 _ _ _ _ _ _ _)
    (dEqTrans (dGuard0 (dAnd2 h1 h2))
      (dCongSucc (dCongPair (.axRefl _) (dCongPair
        (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axLeftPair ct cu) (.axRightPair ct cu))))
        (dCongSucc (dCongPair (.axRefl _) (dCongPair
          (dCongSucc (dCongPair (.axRefl _) (.axLeftPair ct cu)))
          (dCongSucc (dCongPair (.axRefl _) (.axRightPair ct cu))))))))))

/-- Object-level `axCongPair` evaluation inside `T`. -/
public def dAxCongPair (ct₁ cu₁ ct₂ cu₂ : Term)
    (h1 : Deriv (.eq (.app isTermComb ct₁) .zero)) (h2 : Deriv (.eq (.app isTermComb cu₁) .zero))
    (h3 : Deriv (.eq (.app isTermComb ct₂) .zero)) (h4 : Deriv (.eq (.app isTermComb cu₂) .zero)) :
    Deriv (.eq (.app axComb (.pair (numeral 7) (.pair (.pair ct₁ cu₁) (.pair ct₂ cu₂))))
      (codeFormImpTerm (codeFormEqTerm ct₁ cu₁)
        (codeFormImpTerm (codeFormEqTerm ct₂ cu₂)
          (codeFormEqTerm (codeTermPairTerm ct₁ ct₂) (codeTermPairTerm cu₁ cu₂))))) := by
  let p := Term.pair (.pair ct₁ cu₁) (.pair ct₂ cu₂)
  have hLL : Deriv (.eq (.app .left (.app .left p)) ct₁) :=
    dEqTrans (dCongApp .left (.axLeftPair _ _)) (.axLeftPair ct₁ cu₁)
  have hLR : Deriv (.eq (.app .right (.app .left p)) cu₁) :=
    dEqTrans (dCongApp .right (.axLeftPair _ _)) (.axRightPair ct₁ cu₁)
  have hRL : Deriv (.eq (.app .left (.app .right p)) ct₂) :=
    dEqTrans (dCongApp .left (.axRightPair _ _)) (.axLeftPair ct₂ cu₂)
  have hRR : Deriv (.eq (.app .right (.app .right p)) cu₂) :=
    dEqTrans (dCongApp .right (.axRightPair _ _)) (.axRightPair ct₂ cu₂)
  exact dEqTrans4 (dAxBlock1 7 (by decide) (by decide) p) (dAbstract2 _ rfl (numeral 0) p)
    (dSwitch7_0 _ _ _ _ _ _ _)
    (dEqTrans (dGuard0 (dAnd4 (dEqTrans (dCongApp isTermComb hLL) h1)
      (dEqTrans (dCongApp isTermComb hLR) h2) (dEqTrans (dCongApp isTermComb hRL) h3)
      (dEqTrans (dCongApp isTermComb hRR) h4)))
      (dCongSucc (dCongPair (.axRefl _) (dCongPair
        (dCongSucc (dCongPair (.axRefl _) (dCongPair hLL hLR)))
        (dCongSucc (dCongPair (.axRefl _) (dCongPair
          (dCongSucc (dCongPair (.axRefl _) (dCongPair hRL hRR)))
          (dCongSucc (dCongPair (.axRefl _) (dCongPair
            (dCongSucc (dCongPair (.axRefl _) (dCongPair hLL hRL)))
            (dCongSucc (dCongPair (.axRefl _) (dCongPair hLR hRR)))))))))))))

/-- Object-level `axCongApp` evaluation inside `T`. -/
public def dAxCongApp (cf ct cu : Term) (hf : Deriv (.eq (.app isFunComb cf) .zero))
    (ht : Deriv (.eq (.app isTermComb ct) .zero)) (hu : Deriv (.eq (.app isTermComb cu) .zero)) :
    Deriv (.eq (.app axComb (.pair (numeral 8) (.pair cf (.pair ct cu))))
      (codeFormImpTerm (codeFormEqTerm ct cu)
        (codeFormEqTerm (codeTermAppTerm cf ct) (codeTermAppTerm cf cu)))) := by
  let p := Term.pair cf (.pair ct cu)
  have hL : Deriv (.eq (.app .left p) cf) := .axLeftPair cf _
  have hRL : Deriv (.eq (.app .left (.app .right p)) ct) :=
    dEqTrans (dCongApp .left (.axRightPair cf _)) (.axLeftPair ct cu)
  have hRR : Deriv (.eq (.app .right (.app .right p)) cu) :=
    dEqTrans (dCongApp .right (.axRightPair cf _)) (.axRightPair ct cu)
  exact dEqTrans4 (dAxBlock1 8 (by decide) (by decide) p) (dAbstract2 _ rfl (numeral 1) p)
    (dSwitch7_1 _ _ _ _ _ _ _)
    (dEqTrans (dGuard0 (dAnd3 (dEqTrans (dCongApp isFunComb hL) hf)
      (dEqTrans (dCongApp isTermComb hRL) ht) (dEqTrans (dCongApp isTermComb hRR) hu)))
      (dCongSucc (dCongPair (.axRefl _) (dCongPair
        (dCongSucc (dCongPair (.axRefl _) (dCongPair hRL hRR)))
        (dCongSucc (dCongPair (.axRefl _) (dCongPair
          (dCongSucc (dCongPair (.axRefl _) (dCongPair hL hRL)))
          (dCongSucc (dCongPair (.axRefl _) (dCongPair hL hRR))))))))))

/-- Object-level `axZero` evaluation inside `T`. -/
public def dAxZero (ct : Term) (ht : Deriv (.eq (.app isTermComb ct) .zero)) :
    Deriv (.eq (.app axComb (.pair (numeral 11) ct))
      (codeFormEqTerm (codeTermAppTerm codeFunZeroTerm ct) codeTermZeroTerm)) :=
  dEqTrans4 (dAxBlock1 11 (by decide) (by decide) ct) (dAbstract2 _ rfl (numeral 4) ct)
    (dSwitch7_4 _ _ _ _ _ _ _) (dGuard0 ht)

/-- Object-level `axSucc` evaluation inside `T`. -/
public def dAxSucc (ct : Term) (ht : Deriv (.eq (.app isTermComb ct) .zero)) :
    Deriv (.eq (.app axComb (.pair (numeral 12) ct))
      (codeFormEqTerm (codeTermAppTerm codeFunSuccTerm ct) (codeTermSuccTerm ct))) :=
  dEqTrans4 (dAxBlock1 12 (by decide) (by decide) ct) (dAbstract2 _ rfl (numeral 5) ct)
    (dSwitch7_5 _ _ _ _ _ _ _) (dGuard0 ht)

/-- Object-level `axComp` evaluation inside `T`. -/
public def dAxComp (cf cg ct : Term) (hf : Deriv (.eq (.app isFunComb cf) .zero))
    (hg : Deriv (.eq (.app isFunComb cg) .zero)) (ht : Deriv (.eq (.app isTermComb ct) .zero)) :
    Deriv (.eq (.app axComb (.pair (numeral 13) (.pair cf (.pair cg ct))))
      (codeFormEqTerm (codeTermAppTerm (codeFunCompTerm cf cg) ct)
        (codeTermAppTerm cf (codeTermAppTerm cg ct)))) := by
  let p := Term.pair cf (.pair cg ct)
  have hL : Deriv (.eq (.app .left p) cf) := .axLeftPair cf _
  have hRL : Deriv (.eq (.app .left (.app .right p)) cg) :=
    dEqTrans (dCongApp .left (.axRightPair cf _)) (.axLeftPair cg ct)
  have hRR : Deriv (.eq (.app .right (.app .right p)) ct) :=
    dEqTrans (dCongApp .right (.axRightPair cf _)) (.axRightPair cg ct)
  exact dEqTrans4 (dAxBlock1 13 (by decide) (by decide) p) (dAbstract2 _ rfl (numeral 6) p)
    (dSwitch7_6 _ _ _ _ _ _ _)
    (dEqTrans (dGuard0 (dAnd3 (dEqTrans (dCongApp isFunComb hL) hf)
      (dEqTrans (dCongApp isFunComb hRL) hg) (dEqTrans (dCongApp isTermComb hRR) ht)))
      (dCongSucc (dCongPair (.axRefl _) (dCongPair
        (dCongSucc (dCongPair (.axRefl _) (dCongPair
          (dCongSucc (dCongPair (.axRefl _) (dCongPair hL hRL))) hRR)))
        (dCongSucc (dCongPair (.axRefl _) (dCongPair hL
          (dCongSucc (dCongPair (.axRefl _) (dCongPair hRL hRR))))))))))

/-- Object-level `axPair` evaluation inside `T`. -/
public def dAxPair (cf cg ct : Term) (hf : Deriv (.eq (.app isFunComb cf) .zero))
    (hg : Deriv (.eq (.app isFunComb cg) .zero)) (ht : Deriv (.eq (.app isTermComb ct) .zero)) :
    Deriv (.eq (.app axComb (.pair (numeral 14) (.pair cf (.pair cg ct))))
      (codeFormEqTerm (codeTermAppTerm (codeFunPairTerm cf cg) ct)
        (codeTermPairTerm (codeTermAppTerm cf ct) (codeTermAppTerm cg ct)))) := by
  let p := Term.pair cf (.pair cg ct)
  have hL : Deriv (.eq (.app .left p) cf) := .axLeftPair cf _
  have hRL : Deriv (.eq (.app .left (.app .right p)) cg) :=
    dEqTrans (dCongApp .left (.axRightPair cf _)) (.axLeftPair cg ct)
  have hRR : Deriv (.eq (.app .right (.app .right p)) ct) :=
    dEqTrans (dCongApp .right (.axRightPair cf _)) (.axRightPair cg ct)
  exact dEqTrans4 (dAxBlock2 14 (by decide) (by decide) p) (dAbstract2 _ rfl (numeral 0) p)
    (dSwitch7_0 _ _ _ _ _ _ _)
    (dEqTrans (dGuard0 (dAnd3 (dEqTrans (dCongApp isFunComb hL) hf)
      (dEqTrans (dCongApp isFunComb hRL) hg) (dEqTrans (dCongApp isTermComb hRR) ht)))
      (dCongSucc (dCongPair (.axRefl _) (dCongPair
        (dCongSucc (dCongPair (.axRefl _) (dCongPair
          (dCongSucc (dCongPair (.axRefl _) (dCongPair hL hRL))) hRR)))
        (dCongSucc (dCongPair (.axRefl _) (dCongPair
          (dCongSucc (dCongPair (.axRefl _) (dCongPair hL hRR)))
          (dCongSucc (dCongPair (.axRefl _) (dCongPair hRL hRR))))))))))

/-- Object-level `axPrecZero` evaluation inside `T`. -/
public def dAxPrecZero (cf cg ct : Term) (hf : Deriv (.eq (.app isFunComb cf) .zero))
    (hg : Deriv (.eq (.app isFunComb cg) .zero)) (ht : Deriv (.eq (.app isTermComb ct) .zero)) :
    Deriv (.eq (.app axComb (.pair (numeral 15) (.pair cf (.pair cg ct))))
      (codeFormEqTerm (codeTermAppTerm (codeFunPrecTerm cf cg)
        (codeTermPairTerm ct codeTermZeroTerm)) (codeTermAppTerm cf ct))) := by
  let p := Term.pair cf (.pair cg ct)
  have hL : Deriv (.eq (.app .left p) cf) := .axLeftPair cf _
  have hRL : Deriv (.eq (.app .left (.app .right p)) cg) :=
    dEqTrans (dCongApp .left (.axRightPair cf _)) (.axLeftPair cg ct)
  have hRR : Deriv (.eq (.app .right (.app .right p)) ct) :=
    dEqTrans (dCongApp .right (.axRightPair cf _)) (.axRightPair cg ct)
  exact dEqTrans4 (dAxBlock2 15 (by decide) (by decide) p) (dAbstract2 _ rfl (numeral 1) p)
    (dSwitch7_1 _ _ _ _ _ _ _)
    (dEqTrans (dGuard0 (dAnd3 (dEqTrans (dCongApp isFunComb hL) hf)
      (dEqTrans (dCongApp isFunComb hRL) hg) (dEqTrans (dCongApp isTermComb hRR) ht)))
      (dCongSucc (dCongPair (.axRefl _) (dCongPair
        (dCongSucc (dCongPair (.axRefl _) (dCongPair
          (dCongSucc (dCongPair (.axRefl _) (dCongPair hL hRL)))
          (dCongSucc (dCongPair (.axRefl _) (dCongPair hRR (.axRefl _)))))))
        (dCongSucc (dCongPair (.axRefl _) (dCongPair hL hRR)))))))

/-- Object-level `axPrecSucc` evaluation inside `T`. -/
public def dAxPrecSucc (cf cg ca cn : Term) (hf : Deriv (.eq (.app isFunComb cf) .zero))
    (hg : Deriv (.eq (.app isFunComb cg) .zero)) (ha : Deriv (.eq (.app isTermComb ca) .zero))
    (hn : Deriv (.eq (.app isTermComb cn) .zero)) :
    Deriv (.eq (.app axComb (.pair (numeral 16) (.pair (.pair cf cg) (.pair ca cn))))
      (codeFormEqTerm (codeTermAppTerm (codeFunPrecTerm cf cg)
          (codeTermPairTerm ca (codeTermSuccTerm cn)))
        (codeTermAppTerm cg (codeTermPairTerm ca (codeTermPairTerm cn
          (codeTermAppTerm (codeFunPrecTerm cf cg) (codeTermPairTerm ca cn))))))) := by
  let p := Term.pair (.pair cf cg) (.pair ca cn)
  have hLL : Deriv (.eq (.app .left (.app .left p)) cf) :=
    dEqTrans (dCongApp .left (.axLeftPair _ _)) (.axLeftPair cf cg)
  have hLR : Deriv (.eq (.app .right (.app .left p)) cg) :=
    dEqTrans (dCongApp .right (.axLeftPair _ _)) (.axRightPair cf cg)
  have hRL : Deriv (.eq (.app .left (.app .right p)) ca) :=
    dEqTrans (dCongApp .left (.axRightPair _ _)) (.axLeftPair ca cn)
  have hRR : Deriv (.eq (.app .right (.app .right p)) cn) :=
    dEqTrans (dCongApp .right (.axRightPair _ _)) (.axRightPair ca cn)
  have hPr : Deriv (.eq (codeFunPrecTerm (.app .left (.app .left p)) (.app .right (.app .left p)))
      (codeFunPrecTerm cf cg)) :=
    dCongSucc (dCongPair (.axRefl _) (dCongPair hLL hLR))
  exact dEqTrans4 (dAxBlock2 16 (by decide) (by decide) p) (dAbstract2 _ rfl (numeral 2) p)
    (dSwitch7_2 _ _ _ _ _ _ _)
    (dEqTrans (dGuard0 (dAnd4 (dEqTrans (dCongApp isFunComb hLL) hf)
      (dEqTrans (dCongApp isFunComb hLR) hg) (dEqTrans (dCongApp isTermComb hRL) ha)
      (dEqTrans (dCongApp isTermComb hRR) hn)))
      (dCongSucc (dCongPair (.axRefl _) (dCongPair
        (dCongSucc (dCongPair (.axRefl _) (dCongPair hPr
          (dCongSucc (dCongPair (.axRefl _) (dCongPair hRL
            (dCongSucc (dCongPair (.axRefl _) hRR))))))))
        (dCongSucc (dCongPair (.axRefl _) (dCongPair hLR
          (dCongSucc (dCongPair (.axRefl _) (dCongPair hRL
            (dCongSucc (dCongPair (.axRefl _) (dCongPair hRR
              (dCongSucc (dCongPair (.axRefl _) (dCongPair hPr
                (dCongSucc (dCongPair (.axRefl _) (dCongPair hRL hRR)))))))))))))))))))

/-- Object-level `axLeftZero` evaluation inside `T`. -/
public def dAxLeftZero :
    Deriv (.eq (.app axComb (.pair (numeral 17) .zero))
      (codeFormEqTerm (codeTermAppTerm codeFunLeftTerm codeTermZeroTerm) codeTermZeroTerm)) :=
  dEqTrans3 (dAxBlock2 17 (by decide) (by decide) .zero) (dAbstract2 _ rfl (numeral 3) .zero)
    (dSwitch7_3 _ _ _ _ _ _ _)

/-- Object-level `axRightZero` evaluation inside `T`. -/
public def dAxRightZero :
    Deriv (.eq (.app axComb (.pair (numeral 18) .zero))
      (codeFormEqTerm (codeTermAppTerm codeFunRightTerm codeTermZeroTerm) codeTermZeroTerm)) :=
  dEqTrans3 (dAxBlock2 18 (by decide) (by decide) .zero) (dAbstract2 _ rfl (numeral 4) .zero)
    (dSwitch7_4 _ _ _ _ _ _ _)

/-- Object-level `axLeftSuccZero` evaluation inside `T`. -/
public def dAxLeftSuccZero (ck : Term) (hk : Deriv (.eq (.app isTermComb ck) .zero)) :
    Deriv (.eq (.app axComb (.pair (numeral 19) ck))
      (codeFormImpTerm (codeFormEqTerm (codeTermAppTerm codeFunLeftTerm ck) codeTermZeroTerm)
        (codeFormEqTerm (codeTermAppTerm codeFunLeftTerm (codeTermSuccTerm ck))
          (codeTermSuccTerm (codeTermAppTerm codeFunRightTerm ck))))) :=
  dEqTrans4 (dAxBlock2 19 (by decide) (by decide) ck) (dAbstract2 _ rfl (numeral 5) ck)
    (dSwitch7_5 _ _ _ _ _ _ _) (dGuard0 hk)

/-- Object-level `axLeftSuccSucc` evaluation inside `T`. -/
public def dAxLeftSuccSucc (ck ca : Term) (hk : Deriv (.eq (.app isTermComb ck) .zero))
    (ha : Deriv (.eq (.app isTermComb ca) .zero)) :
    Deriv (.eq (.app axComb (.pair (numeral 20) (.pair ck ca)))
      (codeFormImpTerm (codeFormEqTerm (codeTermAppTerm codeFunLeftTerm ck) (codeTermSuccTerm ca))
        (codeFormEqTerm (codeTermAppTerm codeFunLeftTerm (codeTermSuccTerm ck)) ca))) := by
  have h1 := dEqTrans (dCongApp isTermComb (.axLeftPair ck ca)) hk
  have h2 := dEqTrans (dCongApp isTermComb (.axRightPair ck ca)) ha
  exact dEqTrans4 (dAxBlock2 20 (by decide) (by decide) (.pair ck ca))
    (dAbstract2 _ rfl (numeral 6) (.pair ck ca))
    (dSwitch7_6 _ _ _ _ _ _ _)
    (dEqTrans (dGuard0 (dAnd2 h1 h2))
      (dCongSucc (dCongPair (.axRefl _) (dCongPair
        (dCongSucc (dCongPair (.axRefl _) (dCongPair
          (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axRefl _) (.axLeftPair ck ca))))
          (dCongSucc (dCongPair (.axRefl _) (.axRightPair ck ca))))))
        (dCongSucc (dCongPair (.axRefl _) (dCongPair
          (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axRefl _)
            (dCongSucc (dCongPair (.axRefl _) (.axLeftPair ck ca))))))
          (.axRightPair ck ca))))))))

/-- Object-level `axRightSuccZero` evaluation inside `T`. -/
public def dAxRightSuccZero (ck : Term) (hk : Deriv (.eq (.app isTermComb ck) .zero)) :
    Deriv (.eq (.app axComb (.pair (numeral 21) ck))
      (codeFormImpTerm (codeFormEqTerm (codeTermAppTerm codeFunLeftTerm ck) codeTermZeroTerm)
        (codeFormEqTerm (codeTermAppTerm codeFunRightTerm (codeTermSuccTerm ck))
          codeTermZeroTerm))) :=
  dEqTrans4 (dAxBlock3 21 (by decide) (by decide) ck) (dAbstract2 _ rfl (numeral 0) ck)
    (dSwitch7_0 _ _ _ _ _ _ _) (dGuard0 hk)

/-- Object-level `axRightSuccSucc` evaluation inside `T`. -/
public def dAxRightSuccSucc (ck ca : Term) (hk : Deriv (.eq (.app isTermComb ck) .zero))
    (ha : Deriv (.eq (.app isTermComb ca) .zero)) :
    Deriv (.eq (.app axComb (.pair (numeral 22) (.pair ck ca)))
      (codeFormImpTerm (codeFormEqTerm (codeTermAppTerm codeFunLeftTerm ck) (codeTermSuccTerm ca))
        (codeFormEqTerm (codeTermAppTerm codeFunRightTerm (codeTermSuccTerm ck))
          (codeTermSuccTerm (codeTermAppTerm codeFunRightTerm ck))))) := by
  have h1 := dEqTrans (dCongApp isTermComb (.axLeftPair ck ca)) hk
  have h2 := dEqTrans (dCongApp isTermComb (.axRightPair ck ca)) ha
  exact dEqTrans4 (dAxBlock3 22 (by decide) (by decide) (.pair ck ca))
    (dAbstract2 _ rfl (numeral 1) (.pair ck ca))
    (dSwitch7_1 _ _ _ _ _ _ _)
    (dEqTrans (dGuard0 (dAnd2 h1 h2))
      (dCongSucc (dCongPair (.axRefl _) (dCongPair
        (dCongSucc (dCongPair (.axRefl _) (dCongPair
          (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axRefl _) (.axLeftPair ck ca))))
          (dCongSucc (dCongPair (.axRefl _) (.axRightPair ck ca))))))
        (dCongSucc (dCongPair (.axRefl _) (dCongPair
          (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axRefl _)
            (dCongSucc (dCongPair (.axRefl _) (.axLeftPair ck ca))))))
          (dCongSucc (dCongPair (.axRefl _)
            (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axRefl _) (.axLeftPair ck ca)))))))))))))

/-- Object-level `axPairZeroZero` evaluation inside `T`. -/
public def dAxPairZeroZero :
    Deriv (.eq (.app axComb (.pair (numeral 23) .zero))
      (codeFormEqTerm (codeTermPairTerm codeTermZeroTerm codeTermZeroTerm) codeTermZeroTerm)) :=
  dEqTrans3 (dAxBlock3 23 (by decide) (by decide) .zero) (dAbstract2 _ rfl (numeral 2) .zero)
    (dSwitch7_2 _ _ _ _ _ _ _)

/-- Object-level `axPairSuccZero` evaluation inside `T`. -/
public def dAxPairSuccZero (ca : Term) (ha : Deriv (.eq (.app isTermComb ca) .zero)) :
    Deriv (.eq (.app axComb (.pair (numeral 24) ca))
      (codeFormEqTerm (codeTermPairTerm (codeTermSuccTerm ca) codeTermZeroTerm)
        (codeTermSuccTerm (codeTermPairTerm codeTermZeroTerm ca)))) :=
  dEqTrans4 (dAxBlock3 24 (by decide) (by decide) ca) (dAbstract2 _ rfl (numeral 3) ca)
    (dSwitch7_3 _ _ _ _ _ _ _) (dGuard0 ha)

/-- Object-level `axPairSucc` evaluation inside `T`. -/
public def dAxPairSucc (ca cb : Term) (ha : Deriv (.eq (.app isTermComb ca) .zero))
    (hb : Deriv (.eq (.app isTermComb cb) .zero)) :
    Deriv (.eq (.app axComb (.pair (numeral 25) (.pair ca cb)))
      (codeFormEqTerm (codeTermPairTerm ca (codeTermSuccTerm cb))
        (codeTermSuccTerm (codeTermPairTerm (codeTermSuccTerm ca) cb)))) := by
  have h1 := dEqTrans (dCongApp isTermComb (.axLeftPair ca cb)) ha
  have h2 := dEqTrans (dCongApp isTermComb (.axRightPair ca cb)) hb
  exact dEqTrans4 (dAxBlock3 25 (by decide) (by decide) (.pair ca cb))
    (dAbstract2 _ rfl (numeral 4) (.pair ca cb))
    (dSwitch7_4 _ _ _ _ _ _ _)
    (dEqTrans (dGuard0 (dAnd2 h1 h2))
      (dCongSucc (dCongPair (.axRefl _) (dCongPair
        (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axLeftPair ca cb)
          (dCongSucc (dCongPair (.axRefl _) (.axRightPair ca cb))))))
        (dCongSucc (dCongPair (.axRefl _)
          (dCongSucc (dCongPair (.axRefl _) (dCongPair
            (dCongSucc (dCongPair (.axRefl _) (.axLeftPair ca cb)))
            (.axRightPair ca cb))))))))))

/-- Object-level `axLeftPair` evaluation inside `T`. -/
public def dAxLeftPair (ca cb : Term) (ha : Deriv (.eq (.app isTermComb ca) .zero))
    (hb : Deriv (.eq (.app isTermComb cb) .zero)) :
    Deriv (.eq (.app axComb (.pair (numeral 26) (.pair ca cb)))
      (codeFormEqTerm (codeTermAppTerm codeFunLeftTerm (codeTermPairTerm ca cb)) ca)) := by
  have h1 := dEqTrans (dCongApp isTermComb (.axLeftPair ca cb)) ha
  have h2 := dEqTrans (dCongApp isTermComb (.axRightPair ca cb)) hb
  exact dEqTrans4 (dAxBlock3 26 (by decide) (by decide) (.pair ca cb))
    (dAbstract2 _ rfl (numeral 5) (.pair ca cb))
    (dSwitch7_5 _ _ _ _ _ _ _)
    (dEqTrans (dGuard0 (dAnd2 h1 h2))
      (dCongSucc (dCongPair (.axRefl _) (dCongPair
        (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axRefl _)
          (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axLeftPair ca cb)
            (.axRightPair ca cb)))))))
        (.axLeftPair ca cb)))))

/-- Object-level `axRightPair` evaluation inside `T`. -/
public def dAxRightPair (ca cb : Term) (ha : Deriv (.eq (.app isTermComb ca) .zero))
    (hb : Deriv (.eq (.app isTermComb cb) .zero)) :
    Deriv (.eq (.app axComb (.pair (numeral 27) (.pair ca cb)))
      (codeFormEqTerm (codeTermAppTerm codeFunRightTerm (codeTermPairTerm ca cb)) cb)) := by
  have h1 := dEqTrans (dCongApp isTermComb (.axLeftPair ca cb)) ha
  have h2 := dEqTrans (dCongApp isTermComb (.axRightPair ca cb)) hb
  exact dEqTrans4 (dAxBlock3 27 (by decide) (by decide) (.pair ca cb))
    (dAbstract2 _ rfl (numeral 6) (.pair ca cb))
    (dSwitch7_6 _ _ _ _ _ _ _)
    (dEqTrans (dGuard0 (dAnd2 h1 h2))
      (dCongSucc (dCongPair (.axRefl _) (dCongPair
        (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axRefl _)
          (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axLeftPair ca cb)
            (.axRightPair ca cb)))))))
        (.axRightPair ca cb)))))

/-! ### Section 3: Meta-Level Soundness & Completeness of `axComb` -/

/-- Exact meta-level evaluation helper for the remaining 5 axioms (`axK`, `axS`, `axContra`,
`axSuccNeZero`, `axSuccInj`) and all 28 axioms combined. -/
@[expose]
public def axSpecOf : {A : Formula} → Deriv A → Option Nat
  | _, .axK A B => some (cantorPair 0 (cantorPair (codeFormula A) (codeFormula B)))
  | _, .axS A B C =>
    some (cantorPair 1 (cantorPair (codeFormula A) (cantorPair (codeFormula B) (codeFormula C))))
  | _, .axContra A B => some (cantorPair 2 (cantorPair (codeFormula A) (codeFormula B)))
  | _, .axRefl t => some (cantorPair 3 (codeTerm t))
  | _, .axSymm t u => some (cantorPair 4 (cantorPair (codeTerm t) (codeTerm u)))
  | _, .axTrans t u w =>
    some (cantorPair 5 (cantorPair (codeTerm t) (cantorPair (codeTerm u) (codeTerm w))))
  | _, .axCongSucc t u => some (cantorPair 6 (cantorPair (codeTerm t) (codeTerm u)))
  | _, .axCongPair t₁ u₁ t₂ u₂ =>
    some (cantorPair 7 (cantorPair (cantorPair (codeTerm t₁) (codeTerm u₁))
      (cantorPair (codeTerm t₂) (codeTerm u₂))))
  | _, .axCongApp f t u =>
    some (cantorPair 8 (cantorPair (codeFun f) (cantorPair (codeTerm t) (codeTerm u))))
  | _, .axSuccNeZero t => some (cantorPair 9 (codeTerm t))
  | _, .axSuccInj t u => some (cantorPair 10 (cantorPair (codeTerm t) (codeTerm u)))
  | _, .axZero t => some (cantorPair 11 (codeTerm t))
  | _, .axSucc t => some (cantorPair 12 (codeTerm t))
  | _, .axComp f g t =>
    some (cantorPair 13 (cantorPair (codeFun f) (cantorPair (codeFun g) (codeTerm t))))
  | _, .axPair f g t =>
    some (cantorPair 14 (cantorPair (codeFun f) (cantorPair (codeFun g) (codeTerm t))))
  | _, .axPrecZero f g t =>
    some (cantorPair 15 (cantorPair (codeFun f) (cantorPair (codeFun g) (codeTerm t))))
  | _, .axPrecSucc f g a n =>
    some (cantorPair 16 (cantorPair (cantorPair (codeFun f) (codeFun g))
      (cantorPair (codeTerm a) (codeTerm n))))
  | _, .axLeftZero => some (cantorPair 17 0)
  | _, .axRightZero => some (cantorPair 18 0)
  | _, .axLeftSuccZero k => some (cantorPair 19 (codeTerm k))
  | _, .axLeftSuccSucc k a => some (cantorPair 20 (cantorPair (codeTerm k) (codeTerm a)))
  | _, .axRightSuccZero k => some (cantorPair 21 (codeTerm k))
  | _, .axRightSuccSucc k a => some (cantorPair 22 (cantorPair (codeTerm k) (codeTerm a)))
  | _, .axPairZeroZero => some (cantorPair 23 0)
  | _, .axPairSuccZero a => some (cantorPair 24 (codeTerm a))
  | _, .axPairSucc a b => some (cantorPair 25 (cantorPair (codeTerm a) (codeTerm b)))
  | _, .axLeftPair a b => some (cantorPair 26 (cantorPair (codeTerm a) (codeTerm b)))
  | _, .axRightPair a b => some (cantorPair 27 (cantorPair (codeTerm a) (codeTerm b)))
  | _, .mp _ _ => none
  | _, .subst _ _ _ => none
  | _, .ind _ _ _ => none

private theorem evalFun_andComb_eq_zero (a b : Nat) :
    evalFun andComb (cantorPair a b) = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hL := (dAndLeft (numeral a) (numeral b)).sound (fun _ ↦ 0)
    have hR := (dAndRight (numeral a) (numeral b)).sound (fun _ ↦ 0)
    simp only [evalForm_imp, evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_numeral,
      evalTerm_zero] at hL hR
    exact ⟨hL h, hR h⟩
  · rintro ⟨rfl, rfl⟩
    have hI := (dAndIntro .zero .zero).sound (fun _ ↦ 0)
    simp only [evalForm_imp, evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_zero] at hI
    exact hI trivial trivial

private theorem eval_axComb0_eq (off a : Nat) :
    evalFun axComb0 (cantorPair off a) =
      let a1 := cantorLeft a; let a2 := cantorRight a
      let a21 := cantorLeft a2; let a22 := cantorRight a2
      if off = 0 then
        if evalFun isFormulaComb a1 = 0 ∧ evalFun isFormulaComb a2 = 0 then
          tagCode 4 (cantorPair a1 (tagCode 4 (cantorPair a2 a1))) else 0
      else if off = 1 then
        if evalFun isFormulaComb a1 = 0 ∧
            (evalFun isFormulaComb a21 = 0 ∧ evalFun isFormulaComb a22 = 0)
        then tagCode 4 (cantorPair
          (tagCode 4 (cantorPair a1 (tagCode 4 (cantorPair a21 a22))))
          (tagCode 4 (cantorPair (tagCode 4 (cantorPair a1 a21))
            (tagCode 4 (cantorPair a1 a22))))) else 0
      else if off = 2 then
        if evalFun isFormulaComb a1 = 0 ∧ evalFun isFormulaComb a2 = 0 then
          tagCode 4 (cantorPair (tagCode 4 (cantorPair (tagCode 3 a2) (tagCode 3 a1)))
            (tagCode 4 (cantorPair a1 a2))) else 0
      else if off = 3 then
        if evalFun isTermComb a = 0 then tagCode 2 (cantorPair a a) else 0
      else if off = 4 then
        if evalFun isTermComb a1 = 0 ∧ evalFun isTermComb a2 = 0 then
          tagCode 4 (cantorPair (tagCode 2 (cantorPair a1 a2))
            (tagCode 2 (cantorPair a2 a1))) else 0
      else if off = 5 then
        if evalFun isTermComb a1 = 0 ∧
            (evalFun isTermComb a21 = 0 ∧ evalFun isTermComb a22 = 0) then
          tagCode 4 (cantorPair (tagCode 2 (cantorPair a1 a21))
            (tagCode 4 (cantorPair (tagCode 2 (cantorPair a21 a22))
              (tagCode 2 (cantorPair a1 a22))))) else 0
      else if off = 6 then
        if evalFun isTermComb a1 = 0 ∧ evalFun isTermComb a2 = 0 then
          tagCode 4 (cantorPair (tagCode 2 (cantorPair a1 a2))
            (tagCode 2 (cantorPair (tagCode 2 a1) (tagCode 2 a2)))) else 0
      else 0 := by
  have h := (dAbstract2 _ rfl (numeral off) (numeral a) :
    Deriv (.eq (.app axComb0 (.pair (numeral off) (numeral a))) _)).sound (fun _ ↦ 0)
  simp only [evalForm_eq, switch7, guard0, and2T, and3T, codeFormImpTerm_subst2,
    evalTerm_codeFormImpTerm, codeFormNegTerm_subst2, evalTerm_codeFormNegTerm,
      codeFormEqTerm_subst2, evalTerm_codeFormEqTerm, codeTermSuccTerm_subst2,
        evalTerm_codeTermSuccTerm, Term.subst2_zero, Term.subst2_var0, Term.subst2_var1,
          Term.subst2_pair, Term.subst2_app, eval_numeral_subst2, evalTerm_app, evalTerm_pair,
            evalTerm_zero, evalTerm_numeral, evalFun_ifZeroComb, evalFun_eq0Comb, evalFun_left,
              evalFun_right, evalFun_andComb_eq_zero] at h
  change evalFun axComb0 (cantorPair off a) = _ at h
  rw [h]
  simp only [tagCode_eq]
  have heq : ∀ n : Nat, ((off - n) + (n - off) = 0) ↔ off = n := fun n ↦ by omega
  simp only [heq]

private theorem eval_axComb1_eq (off a : Nat) :
    evalFun axComb1 (cantorPair off a) =
      let a1 := cantorLeft a; let a2 := cantorRight a
      let a11 := cantorLeft a1; let a12 := cantorRight a1
      let a21 := cantorLeft a2; let a22 := cantorRight a2
      if off = 0 then
        if (evalFun isTermComb a11 = 0 ∧ evalFun isTermComb a12 = 0) ∧
            (evalFun isTermComb a21 = 0 ∧ evalFun isTermComb a22 = 0) then
          tagCode 4 (cantorPair (tagCode 2 (cantorPair a11 a12))
            (tagCode 4 (cantorPair (tagCode 2 (cantorPair a21 a22))
              (tagCode 2 (cantorPair (tagCode 3 (cantorPair a11 a21))
                (tagCode 3 (cantorPair a12 a22))))))) else 0
      else if off = 1 then
        if evalFun isFunComb a1 = 0 ∧
            (evalFun isTermComb a21 = 0 ∧ evalFun isTermComb a22 = 0) then
          tagCode 4 (cantorPair (tagCode 2 (cantorPair a21 a22))
            (tagCode 2 (cantorPair (tagCode 4 (cantorPair a1 a21))
              (tagCode 4 (cantorPair a1 a22))))) else 0
      else if off = 2 then
        if evalFun isTermComb a = 0 then
          tagCode 3 (tagCode 2 (cantorPair (tagCode 2 a) (tagCode 0 0))) else 0
      else if off = 3 then
        if evalFun isTermComb a1 = 0 ∧ evalFun isTermComb a2 = 0 then
          tagCode 4 (cantorPair (tagCode 2 (cantorPair (tagCode 2 a1) (tagCode 2 a2)))
            (tagCode 2 (cantorPair a1 a2))) else 0
      else if off = 4 then
        if evalFun isTermComb a = 0 then
          tagCode 2 (cantorPair (tagCode 4 (cantorPair (tagCode 0 0) a)) (tagCode 0 0)) else 0
      else if off = 5 then
        if evalFun isTermComb a = 0 then
          tagCode 2 (cantorPair (tagCode 4 (cantorPair (tagCode 1 0) a)) (tagCode 2 a)) else 0
      else if off = 6 then
        if evalFun isFunComb a1 = 0 ∧
            (evalFun isFunComb a21 = 0 ∧ evalFun isTermComb a22 = 0) then
          tagCode 2 (cantorPair (tagCode 4 (cantorPair (tagCode 5 (cantorPair a1 a21)) a22))
            (tagCode 4 (cantorPair a1 (tagCode 4 (cantorPair a21 a22))))) else 0
      else 0 := by
  have h := (dAbstract2 _ rfl (numeral off) (numeral a) :
    Deriv (.eq (.app axComb1 (.pair (numeral off) (numeral a))) _)).sound (fun _ ↦ 0)
  simp only [evalForm_eq, switch7, guard0, and2T, and3T, and4T, codeFormImpTerm_subst2,
    evalTerm_codeFormImpTerm, codeFormNegTerm_subst2, evalTerm_codeFormNegTerm,
      codeFormEqTerm_subst2, evalTerm_codeFormEqTerm, codeTermSuccTerm_subst2,
        evalTerm_codeTermSuccTerm, codeTermPairTerm_subst2, evalTerm_codeTermPairTerm,
          codeTermAppTerm_subst2, evalTerm_codeTermAppTerm, codeTermZeroTerm_subst2,
            evalTerm_codeTermZeroTerm, codeFunZeroTerm_subst2, evalTerm_codeFunZeroTerm,
              codeFunSuccTerm_subst2, evalTerm_codeFunSuccTerm, codeFunCompTerm_subst2,
                evalTerm_codeFunCompTerm, Term.subst2_zero, Term.subst2_var0, Term.subst2_var1,
                  Term.subst2_pair, Term.subst2_app, eval_numeral_subst2, evalTerm_app,
                    evalTerm_pair, evalTerm_zero, evalTerm_numeral, evalFun_ifZeroComb,
                      evalFun_eq0Comb, evalFun_left, evalFun_right, evalFun_andComb_eq_zero] at h
  change evalFun axComb1 (cantorPair off a) = _ at h
  rw [h]
  simp only [tagCode_eq]
  have heq : ∀ n : Nat, ((off - n) + (n - off) = 0) ↔ off = n := fun n ↦ by omega
  simp only [heq]

private theorem eval_axComb2_eq (off a : Nat) :
    evalFun axComb2 (cantorPair off a) =
      let a1 := cantorLeft a; let a2 := cantorRight a
      let a11 := cantorLeft a1; let a12 := cantorRight a1
      let a21 := cantorLeft a2; let a22 := cantorRight a2
      if off = 0 then
        if evalFun isFunComb a1 = 0 ∧
            (evalFun isFunComb a21 = 0 ∧ evalFun isTermComb a22 = 0) then
          tagCode 2 (cantorPair (tagCode 4 (cantorPair (tagCode 4 (cantorPair a1 a21)) a22))
            (tagCode 3 (cantorPair (tagCode 4 (cantorPair a1 a22))
              (tagCode 4 (cantorPair a21 a22))))) else 0
      else if off = 1 then
        if evalFun isFunComb a1 = 0 ∧
            (evalFun isFunComb a21 = 0 ∧ evalFun isTermComb a22 = 0) then
          tagCode 2 (cantorPair (tagCode 4 (cantorPair (tagCode 6 (cantorPair a1 a21))
            (tagCode 3 (cantorPair a22 (tagCode 0 0))))) (tagCode 4 (cantorPair a1 a22))) else 0
      else if off = 2 then
        if (evalFun isFunComb a11 = 0 ∧ evalFun isFunComb a12 = 0) ∧
            (evalFun isTermComb a21 = 0 ∧ evalFun isTermComb a22 = 0) then
          tagCode 2 (cantorPair
            (tagCode 4 (cantorPair (tagCode 6 (cantorPair a11 a12))
              (tagCode 3 (cantorPair a21 (tagCode 2 a22)))))
            (tagCode 4 (cantorPair a12 (tagCode 3 (cantorPair a21 (tagCode 3 (cantorPair a22
              (tagCode 4 (cantorPair (tagCode 6 (cantorPair a11 a12))
                (tagCode 3 (cantorPair a21 a22))))))))))) else 0
      else if off = 3 then
        tagCode 2 (cantorPair (tagCode 4 (cantorPair (tagCode 2 0) (tagCode 0 0))) (tagCode 0 0))
      else if off = 4 then
        tagCode 2 (cantorPair (tagCode 4 (cantorPair (tagCode 3 0) (tagCode 0 0))) (tagCode 0 0))
      else if off = 5 then
        if evalFun isTermComb a = 0 then
          tagCode 4 (cantorPair (tagCode 2 (cantorPair (tagCode 4 (cantorPair (tagCode 2 0) a))
            (tagCode 0 0))) (tagCode 2 (cantorPair
              (tagCode 4 (cantorPair (tagCode 2 0) (tagCode 2 a)))
              (tagCode 2 (tagCode 4 (cantorPair (tagCode 3 0) a)))))) else 0
      else if off = 6 then
        if evalFun isTermComb a1 = 0 ∧ evalFun isTermComb a2 = 0 then
          tagCode 4 (cantorPair (tagCode 2 (cantorPair (tagCode 4 (cantorPair (tagCode 2 0) a1))
            (tagCode 2 a2))) (tagCode 2 (cantorPair
              (tagCode 4 (cantorPair (tagCode 2 0) (tagCode 2 a1))) a2))) else 0
      else 0 := by
  have h := (dAbstract2 _ rfl (numeral off) (numeral a) :
    Deriv (.eq (.app axComb2 (.pair (numeral off) (numeral a))) _)).sound (fun _ ↦ 0)
  simp only [evalForm_eq, switch7, guard0, and2T, and3T, and4T, codeFormImpTerm_subst2,
    evalTerm_codeFormImpTerm, codeFormEqTerm_subst2, evalTerm_codeFormEqTerm,
      codeTermSuccTerm_subst2, evalTerm_codeTermSuccTerm, codeTermPairTerm_subst2,
        evalTerm_codeTermPairTerm, codeTermAppTerm_subst2, evalTerm_codeTermAppTerm,
          codeTermZeroTerm_subst2, evalTerm_codeTermZeroTerm, codeFunPairTerm_subst2,
            evalTerm_codeFunPairTerm, codeFunPrecTerm_subst2, evalTerm_codeFunPrecTerm,
              codeFunLeftTerm_subst2, evalTerm_codeFunLeftTerm, codeFunRightTerm_subst2,
                evalTerm_codeFunRightTerm, Term.subst2_zero, Term.subst2_var0, Term.subst2_var1,
                  Term.subst2_pair, Term.subst2_app, eval_numeral_subst2, evalTerm_app,
                    evalTerm_pair, evalTerm_zero, evalTerm_numeral, evalFun_ifZeroComb,
                      evalFun_eq0Comb, evalFun_left, evalFun_right, evalFun_andComb_eq_zero] at h
  change evalFun axComb2 (cantorPair off a) = _ at h
  rw [h]
  simp only [tagCode_eq]
  have heq : ∀ n : Nat, ((off - n) + (n - off) = 0) ↔ off = n := fun n ↦ by omega
  simp only [heq]

private theorem eval_axComb3_eq (off a : Nat) :
    evalFun axComb3 (cantorPair off a) =
      let a1 := cantorLeft a; let a2 := cantorRight a
      if off = 0 then
        if evalFun isTermComb a = 0 then
          tagCode 4 (cantorPair (tagCode 2 (cantorPair (tagCode 4 (cantorPair (tagCode 2 0) a))
            (tagCode 0 0))) (tagCode 2 (cantorPair
              (tagCode 4 (cantorPair (tagCode 3 0) (tagCode 2 a))) (tagCode 0 0)))) else 0
      else if off = 1 then
        if evalFun isTermComb a1 = 0 ∧ evalFun isTermComb a2 = 0 then
          tagCode 4 (cantorPair (tagCode 2 (cantorPair (tagCode 4 (cantorPair (tagCode 2 0) a1))
            (tagCode 2 a2))) (tagCode 2 (cantorPair
              (tagCode 4 (cantorPair (tagCode 3 0) (tagCode 2 a1)))
              (tagCode 2 (tagCode 4 (cantorPair (tagCode 3 0) a1)))))) else 0
      else if off = 2 then
        tagCode 2 (cantorPair (tagCode 3 (cantorPair (tagCode 0 0) (tagCode 0 0))) (tagCode 0 0))
      else if off = 3 then
        if evalFun isTermComb a = 0 then
          tagCode 2 (cantorPair (tagCode 3 (cantorPair (tagCode 2 a) (tagCode 0 0)))
            (tagCode 2 (tagCode 3 (cantorPair (tagCode 0 0) a)))) else 0
      else if off = 4 then
        if evalFun isTermComb a1 = 0 ∧ evalFun isTermComb a2 = 0 then
          tagCode 2 (cantorPair (tagCode 3 (cantorPair a1 (tagCode 2 a2)))
            (tagCode 2 (tagCode 3 (cantorPair (tagCode 2 a1) a2)))) else 0
      else if off = 5 then
        if evalFun isTermComb a1 = 0 ∧ evalFun isTermComb a2 = 0 then
          tagCode 2 (cantorPair (tagCode 4 (cantorPair (tagCode 2 0)
            (tagCode 3 (cantorPair a1 a2)))) a1) else 0
      else if off = 6 then
        if evalFun isTermComb a1 = 0 ∧ evalFun isTermComb a2 = 0 then
          tagCode 2 (cantorPair (tagCode 4 (cantorPair (tagCode 3 0)
            (tagCode 3 (cantorPair a1 a2)))) a2) else 0
      else 0 := by
  have h := (dAbstract2 _ rfl (numeral off) (numeral a) :
    Deriv (.eq (.app axComb3 (.pair (numeral off) (numeral a))) _)).sound (fun _ ↦ 0)
  simp only [evalForm_eq, switch7, guard0, and2T, codeFormImpTerm_subst2, evalTerm_codeFormImpTerm,
    codeFormEqTerm_subst2, evalTerm_codeFormEqTerm, codeTermSuccTerm_subst2,
      evalTerm_codeTermSuccTerm, codeTermPairTerm_subst2, evalTerm_codeTermPairTerm,
        codeTermAppTerm_subst2, evalTerm_codeTermAppTerm, codeTermZeroTerm_subst2,
          evalTerm_codeTermZeroTerm, codeFunLeftTerm_subst2, evalTerm_codeFunLeftTerm,
            codeFunRightTerm_subst2, evalTerm_codeFunRightTerm, Term.subst2_zero, Term.subst2_var0,
              Term.subst2_var1, Term.subst2_pair, Term.subst2_app, eval_numeral_subst2,
                evalTerm_app, evalTerm_pair, evalTerm_zero, evalTerm_numeral, evalFun_ifZeroComb,
                  evalFun_eq0Comb, evalFun_left, evalFun_right, evalFun_andComb_eq_zero] at h
  change evalFun axComb3 (cantorPair off a) = _ at h
  rw [h]
  simp only [tagCode_eq]
  have heq : ∀ n : Nat, ((off - n) + (n - off) = 0) ↔ off = n := fun n ↦ by omega
  simp only [heq]

private theorem eval_axComb_eq (tag a : Nat) :
    evalFun axComb (cantorPair tag a) =
      if tag ≤ 6 then evalFun axComb0 (cantorPair tag a)
      else if tag ≤ 13 then evalFun axComb1 (cantorPair (tag - 7) a)
      else if tag ≤ 20 then evalFun axComb2 (cantorPair (tag - 14) a)
      else if tag ≤ 27 then evalFun axComb3 (cantorPair (tag - 21) a)
      else 0 := by
  have h := (dAbstract2 _ rfl (numeral tag) (numeral a) :
    Deriv (.eq (.app axComb (.pair (numeral tag) (numeral a))) _)).sound (fun _ ↦ 0)
  simp only [evalForm_eq, Term.subst2_zero, Term.subst2_var0, Term.subst2_var1, Term.subst2_pair,
    Term.subst2_app, eval_numeral_subst2, evalTerm_app, evalTerm_pair, evalTerm_zero,
      evalTerm_numeral, evalFun_ifZeroComb, evalFun_subComb] at h
  change evalFun axComb (cantorPair tag a) = _ at h
  rw [h]
  have hle : ∀ n : Nat, (tag - n = 0) ↔ tag ≤ n := fun n ↦ by omega
  simp only [hle]

/-- Completeness of `axComb` for every axiom constructor of `Deriv`. -/
public theorem evalFun_axComb_axSpecOf {A : Formula} (d : Deriv A) (spec : Nat)
    (hspec : axSpecOf d = some spec) : evalFun axComb spec = codeFormula A := by
  cases d <;> simp only [axSpecOf, Option.some.injEq, reduceCtorEq] at hspec <;>
    subst hspec <;>
    simp [eval_axComb_eq, eval_axComb0_eq, eval_axComb1_eq, eval_axComb2_eq,
      eval_axComb3_eq, cantorLeft_cantorPair, cantorRight_cantorPair,
      evalFun_isFormulaComb_codeFormula, evalFun_isTermComb_codeTerm, evalFun_isFunComb_codeFun,
      codeFormula_eq, codeFormula_neg, codeFormula_imp, codeTerm_zero, codeTerm_succ,
      codeTerm_pair, codeTerm_app, codeFun_zero, codeFun_succ, codeFun_left, codeFun_right,
      codeFun_pair, codeFun_comp, codeFun_prec]

private theorem ite_ne_zero_of_else_zero {p : Prop} [Decidable p] {x : Nat}
    (h : (if p then x else 0) ≠ 0) : p ∧ x ≠ 0 := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h; exact ⟨hp, h⟩
  · simp only [hp, ↓reduceIte] at h; exact absurd rfl h

/-- Meta-level soundness of `axComb`: every nonzero output is the code of a `T`-theorem. -/
public theorem axComb_sound (spec : Nat) (hNe : evalFun axComb spec ≠ 0) :
    ∃ A : Formula, evalFun axComb spec = codeFormula A ∧ Thm A := by
  have hPair : cantorPair (cantorLeft spec) (cantorRight spec) = spec :=
    cantorPair_cantorLeft_cantorRight spec
  rw [← hPair] at hNe ⊢
  generalize cantorLeft spec = tag at hNe ⊢
  generalize cantorRight spec = a at hNe ⊢
  rw [eval_axComb_eq] at hNe ⊢
  match tag with
  | 0 =>
    simp only [Nat.reduceLeDiff, ↓reduceIte, eval_axComb0_eq] at hNe ⊢
    have ⟨hc, _⟩ := ite_ne_zero_of_else_zero hNe
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have ⟨A, hA⟩ := (evalFun_isFormulaComb_eq_zero_iff (cantorLeft a)).1 (by omega)
    have ⟨B, hB⟩ := (evalFun_isFormulaComb_eq_zero_iff (cantorRight a)).1 (by omega)
    exact ⟨.imp A (.imp B A), by simp only [codeFormula_imp, hA, hB], ⟨.axK A B⟩⟩
  | 1 =>
    simp only [Nat.reduceLeDiff, ↓reduceIte, eval_axComb0_eq, Nat.reduceEqDiff] at hNe ⊢
    have ⟨hc, _⟩ := ite_ne_zero_of_else_zero hNe
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have ⟨A, hA⟩ := (evalFun_isFormulaComb_eq_zero_iff (cantorLeft a)).1 (by omega)
    have ⟨B, hB⟩ := (evalFun_isFormulaComb_eq_zero_iff (cantorLeft (cantorRight a))).1 (by omega)
    have ⟨C, hC⟩ := (evalFun_isFormulaComb_eq_zero_iff (cantorRight (cantorRight a))).1 (by omega)
    exact ⟨.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C)),
      by simp only [codeFormula_imp, hA, hB, hC], ⟨.axS A B C⟩⟩
  | 2 =>
    simp only [Nat.reduceLeDiff, ↓reduceIte, eval_axComb0_eq, Nat.reduceEqDiff] at hNe ⊢
    have ⟨hc, _⟩ := ite_ne_zero_of_else_zero hNe
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have ⟨A, hA⟩ := (evalFun_isFormulaComb_eq_zero_iff (cantorLeft a)).1 (by omega)
    have ⟨B, hB⟩ := (evalFun_isFormulaComb_eq_zero_iff (cantorRight a)).1 (by omega)
    exact ⟨.imp (.imp (.neg B) (.neg A)) (.imp A B),
      by simp only [codeFormula_imp, codeFormula_neg, hA, hB], ⟨.axContra A B⟩⟩
  | 3 =>
    simp only [Nat.reduceLeDiff, ↓reduceIte, eval_axComb0_eq, Nat.reduceEqDiff] at hNe ⊢
    have ⟨hc, _⟩ := ite_ne_zero_of_else_zero hNe
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have ⟨t, ht⟩ := (evalFun_isTermComb_eq_zero_iff a).1 hc
    exact ⟨.eq t t, by simp only [codeFormula_eq, ht], ⟨.axRefl t⟩⟩
  | 4 =>
    simp only [Nat.reduceLeDiff, ↓reduceIte, eval_axComb0_eq, Nat.reduceEqDiff] at hNe ⊢
    have ⟨hc, _⟩ := ite_ne_zero_of_else_zero hNe
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have ⟨t, ht⟩ := (evalFun_isTermComb_eq_zero_iff (cantorLeft a)).1 (by omega)
    have ⟨u, hu⟩ := (evalFun_isTermComb_eq_zero_iff (cantorRight a)).1 (by omega)
    exact ⟨.imp (.eq t u) (.eq u t), by simp only [codeFormula_imp, codeFormula_eq, ht, hu],
      ⟨.axSymm t u⟩⟩
  | 5 =>
    simp only [Nat.reduceLeDiff, ↓reduceIte, eval_axComb0_eq, Nat.reduceEqDiff] at hNe ⊢
    have ⟨hc, _⟩ := ite_ne_zero_of_else_zero hNe
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have ⟨t, ht⟩ := (evalFun_isTermComb_eq_zero_iff (cantorLeft a)).1 (by omega)
    have ⟨u, hu⟩ := (evalFun_isTermComb_eq_zero_iff (cantorLeft (cantorRight a))).1 (by omega)
    have ⟨w, hw⟩ := (evalFun_isTermComb_eq_zero_iff (cantorRight (cantorRight a))).1 (by omega)
    exact ⟨.imp (.eq t u) (.imp (.eq u w) (.eq t w)),
      by simp only [codeFormula_imp, codeFormula_eq, ht, hu, hw], ⟨.axTrans t u w⟩⟩
  | 6 =>
    simp only [Nat.le_refl, ↓reduceIte, eval_axComb0_eq, Nat.reduceEqDiff] at hNe ⊢
    have ⟨hc, _⟩ := ite_ne_zero_of_else_zero hNe
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have ⟨t, ht⟩ := (evalFun_isTermComb_eq_zero_iff (cantorLeft a)).1 (by omega)
    have ⟨u, hu⟩ := (evalFun_isTermComb_eq_zero_iff (cantorRight a)).1 (by omega)
    exact ⟨.imp (.eq t u) (.eq (.succ t) (.succ u)),
      by simp only [codeFormula_imp, codeFormula_eq, codeTerm_succ, ht, hu], ⟨.axCongSucc t u⟩⟩
  | 7 =>
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.sub_self, eval_axComb1_eq] at hNe ⊢
    have ⟨hc, _⟩ := ite_ne_zero_of_else_zero hNe
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have ⟨t₁, ht₁⟩ := (evalFun_isTermComb_eq_zero_iff (cantorLeft (cantorLeft a))).1 (by omega)
    have ⟨u₁, hu₁⟩ := (evalFun_isTermComb_eq_zero_iff (cantorRight (cantorLeft a))).1 (by omega)
    have ⟨t₂, ht₂⟩ := (evalFun_isTermComb_eq_zero_iff (cantorLeft (cantorRight a))).1 (by omega)
    have ⟨u₂, hu₂⟩ := (evalFun_isTermComb_eq_zero_iff (cantorRight (cantorRight a))).1 (by omega)
    exact ⟨.imp (.eq t₁ u₁) (.imp (.eq t₂ u₂) (.eq (.pair t₁ t₂) (.pair u₁ u₂))),
      by simp only [codeFormula_imp, codeFormula_eq, codeTerm_pair, ht₁, hu₁, ht₂, hu₂],
      ⟨.axCongPair t₁ u₁ t₂ u₂⟩⟩
  | 8 =>
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub, eval_axComb1_eq, Nat.reduceEqDiff]
      at hNe ⊢
    have ⟨hc, _⟩ := ite_ne_zero_of_else_zero hNe
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have ⟨f, hf⟩ := (evalFun_isFunComb_eq_zero_iff (cantorLeft a)).1 (by omega)
    have ⟨t, ht⟩ := (evalFun_isTermComb_eq_zero_iff (cantorLeft (cantorRight a))).1 (by omega)
    have ⟨u, hu⟩ := (evalFun_isTermComb_eq_zero_iff (cantorRight (cantorRight a))).1 (by omega)
    exact ⟨.imp (.eq t u) (.eq (.app f t) (.app f u)),
      by simp only [codeFormula_imp, codeFormula_eq, codeTerm_app, hf, ht, hu],
      ⟨.axCongApp f t u⟩⟩
  | 9 =>
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub, eval_axComb1_eq, Nat.reduceEqDiff]
      at hNe ⊢
    have ⟨hc, _⟩ := ite_ne_zero_of_else_zero hNe
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have ⟨t, ht⟩ := (evalFun_isTermComb_eq_zero_iff a).1 hc
    exact ⟨.neg (.eq (.succ t) .zero),
      by simp only [codeFormula_neg, codeFormula_eq, codeTerm_succ, codeTerm_zero, ht],
      ⟨.axSuccNeZero t⟩⟩
  | 10 =>
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub, eval_axComb1_eq, Nat.reduceEqDiff]
      at hNe ⊢
    have ⟨hc, _⟩ := ite_ne_zero_of_else_zero hNe
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have ⟨t, ht⟩ := (evalFun_isTermComb_eq_zero_iff (cantorLeft a)).1 (by omega)
    have ⟨u, hu⟩ := (evalFun_isTermComb_eq_zero_iff (cantorRight a)).1 (by omega)
    exact ⟨.imp (.eq (.succ t) (.succ u)) (.eq t u),
      by simp only [codeFormula_imp, codeFormula_eq, codeTerm_succ, ht, hu], ⟨.axSuccInj t u⟩⟩
  | 11 =>
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub, eval_axComb1_eq, Nat.reduceEqDiff]
      at hNe ⊢
    have ⟨hc, _⟩ := ite_ne_zero_of_else_zero hNe
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have ⟨t, ht⟩ := (evalFun_isTermComb_eq_zero_iff a).1 hc
    exact ⟨.eq (.app .zero t) .zero,
      by simp only [codeFormula_eq, codeTerm_app, codeFun_zero, codeTerm_zero, ht], ⟨.axZero t⟩⟩
  | 12 =>
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub, eval_axComb1_eq, Nat.reduceEqDiff]
      at hNe ⊢
    have ⟨hc, _⟩ := ite_ne_zero_of_else_zero hNe
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have ⟨t, ht⟩ := (evalFun_isTermComb_eq_zero_iff a).1 hc
    exact ⟨.eq (.app .succ t) (.succ t),
      by simp only [codeFormula_eq, codeTerm_app, codeFun_succ, codeTerm_succ, ht], ⟨.axSucc t⟩⟩
  | 13 =>
    simp only [Nat.reduceLeDiff, Nat.le_refl, ↓reduceIte, Nat.reduceSub, eval_axComb1_eq,
      Nat.reduceEqDiff] at hNe ⊢
    have ⟨hc, _⟩ := ite_ne_zero_of_else_zero hNe
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have ⟨f, hf⟩ := (evalFun_isFunComb_eq_zero_iff (cantorLeft a)).1 (by omega)
    have ⟨g, hg⟩ := (evalFun_isFunComb_eq_zero_iff (cantorLeft (cantorRight a))).1 (by omega)
    have ⟨t, ht⟩ := (evalFun_isTermComb_eq_zero_iff (cantorRight (cantorRight a))).1 (by omega)
    exact ⟨.eq (.app (.comp f g) t) (.app f (.app g t)),
      by simp only [codeFormula_eq, codeTerm_app, codeFun_comp, hf, hg, ht], ⟨.axComp f g t⟩⟩
  | 14 =>
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.sub_self, eval_axComb2_eq] at hNe ⊢
    have ⟨hc, _⟩ := ite_ne_zero_of_else_zero hNe
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have ⟨f, hf⟩ := (evalFun_isFunComb_eq_zero_iff (cantorLeft a)).1 (by omega)
    have ⟨g, hg⟩ := (evalFun_isFunComb_eq_zero_iff (cantorLeft (cantorRight a))).1 (by omega)
    have ⟨t, ht⟩ := (evalFun_isTermComb_eq_zero_iff (cantorRight (cantorRight a))).1 (by omega)
    exact ⟨.eq (.app (.pair f g) t) (.pair (.app f t) (.app g t)),
      by simp only [codeFormula_eq, codeTerm_app, codeTerm_pair, codeFun_pair, hf, hg, ht],
      ⟨.axPair f g t⟩⟩
  | 15 =>
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub, eval_axComb2_eq, Nat.reduceEqDiff]
      at hNe ⊢
    have ⟨hc, _⟩ := ite_ne_zero_of_else_zero hNe
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have ⟨f, hf⟩ := (evalFun_isFunComb_eq_zero_iff (cantorLeft a)).1 (by omega)
    have ⟨g, hg⟩ := (evalFun_isFunComb_eq_zero_iff (cantorLeft (cantorRight a))).1 (by omega)
    have ⟨t, ht⟩ := (evalFun_isTermComb_eq_zero_iff (cantorRight (cantorRight a))).1 (by omega)
    exact ⟨.eq (.app (.prec f g) (.pair t .zero)) (.app f t),
      by simp only [codeFormula_eq, codeTerm_app, codeTerm_pair, codeTerm_zero, codeFun_prec,
        hf, hg, ht], ⟨.axPrecZero f g t⟩⟩
  | 16 =>
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub, eval_axComb2_eq, Nat.reduceEqDiff]
      at hNe ⊢
    have ⟨hc, _⟩ := ite_ne_zero_of_else_zero hNe
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have ⟨f, hf⟩ := (evalFun_isFunComb_eq_zero_iff (cantorLeft (cantorLeft a))).1 (by omega)
    have ⟨g, hg⟩ := (evalFun_isFunComb_eq_zero_iff (cantorRight (cantorLeft a))).1 (by omega)
    have ⟨a', ha'⟩ := (evalFun_isTermComb_eq_zero_iff (cantorLeft (cantorRight a))).1 (by omega)
    have ⟨n', hn'⟩ := (evalFun_isTermComb_eq_zero_iff (cantorRight (cantorRight a))).1 (by omega)
    exact ⟨.eq (.app (.prec f g) (.pair a' (.succ n')))
        (.app g (.pair a' (.pair n' (.app (.prec f g) (.pair a' n'))))),
      by simp only [codeFormula_eq, codeTerm_app, codeTerm_pair, codeTerm_succ, codeFun_prec,
        hf, hg, ha', hn'], ⟨.axPrecSucc f g a' n'⟩⟩
  | 17 =>
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub, eval_axComb2_eq, Nat.reduceEqDiff]
      at hNe ⊢
    exact ⟨.eq (.app .left .zero) .zero,
      by simp only [codeFormula_eq, codeTerm_app, codeFun_left, codeTerm_zero], ⟨.axLeftZero⟩⟩
  | 18 =>
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub, eval_axComb2_eq, Nat.reduceEqDiff]
      at hNe ⊢
    exact ⟨.eq (.app .right .zero) .zero,
      by simp only [codeFormula_eq, codeTerm_app, codeFun_right, codeTerm_zero], ⟨.axRightZero⟩⟩
  | 19 =>
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub, eval_axComb2_eq, Nat.reduceEqDiff]
      at hNe ⊢
    have ⟨hc, _⟩ := ite_ne_zero_of_else_zero hNe
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have ⟨k, hk⟩ := (evalFun_isTermComb_eq_zero_iff a).1 hc
    exact ⟨.imp (.eq (.app .left k) .zero) (.eq (.app .left (.succ k)) (.succ (.app .right k))),
      by simp only [codeFormula_imp, codeFormula_eq, codeTerm_app, codeTerm_succ, codeTerm_zero,
        codeFun_left, codeFun_right, hk], ⟨.axLeftSuccZero k⟩⟩
  | 20 =>
    simp only [Nat.reduceLeDiff, Nat.le_refl, ↓reduceIte, Nat.reduceSub, eval_axComb2_eq,
      Nat.reduceEqDiff] at hNe ⊢
    have ⟨hc, _⟩ := ite_ne_zero_of_else_zero hNe
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have ⟨k, hk⟩ := (evalFun_isTermComb_eq_zero_iff (cantorLeft a)).1 (by omega)
    have ⟨a', ha'⟩ := (evalFun_isTermComb_eq_zero_iff (cantorRight a)).1 (by omega)
    exact ⟨.imp (.eq (.app .left k) (.succ a')) (.eq (.app .left (.succ k)) a'),
      by simp only [codeFormula_imp, codeFormula_eq, codeTerm_app, codeTerm_succ, codeFun_left,
        hk, ha'], ⟨.axLeftSuccSucc k a'⟩⟩
  | 21 =>
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.sub_self, eval_axComb3_eq] at hNe ⊢
    have ⟨hc, _⟩ := ite_ne_zero_of_else_zero hNe
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have ⟨k, hk⟩ := (evalFun_isTermComb_eq_zero_iff a).1 hc
    exact ⟨.imp (.eq (.app .left k) .zero) (.eq (.app .right (.succ k)) .zero),
      by simp only [codeFormula_imp, codeFormula_eq, codeTerm_app, codeTerm_succ, codeTerm_zero,
        codeFun_left, codeFun_right, hk], ⟨.axRightSuccZero k⟩⟩
  | 22 =>
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub, eval_axComb3_eq, Nat.reduceEqDiff]
      at hNe ⊢
    have ⟨hc, _⟩ := ite_ne_zero_of_else_zero hNe
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have ⟨k, hk⟩ := (evalFun_isTermComb_eq_zero_iff (cantorLeft a)).1 (by omega)
    have ⟨a', ha'⟩ := (evalFun_isTermComb_eq_zero_iff (cantorRight a)).1 (by omega)
    exact ⟨.imp (.eq (.app .left k) (.succ a'))
        (.eq (.app .right (.succ k)) (.succ (.app .right k))),
      by simp only [codeFormula_imp, codeFormula_eq, codeTerm_app, codeTerm_succ, codeFun_left,
        codeFun_right, hk, ha'], ⟨.axRightSuccSucc k a'⟩⟩
  | 23 =>
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub, eval_axComb3_eq, Nat.reduceEqDiff]
      at hNe ⊢
    exact ⟨.eq (.pair .zero .zero) .zero,
      by simp only [codeFormula_eq, codeTerm_pair, codeTerm_zero], ⟨.axPairZeroZero⟩⟩
  | 24 =>
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub, eval_axComb3_eq, Nat.reduceEqDiff]
      at hNe ⊢
    have ⟨hc, _⟩ := ite_ne_zero_of_else_zero hNe
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have ⟨a', ha'⟩ := (evalFun_isTermComb_eq_zero_iff a).1 hc
    exact ⟨.eq (.pair (.succ a') .zero) (.succ (.pair .zero a')),
      by simp only [codeFormula_eq, codeTerm_pair, codeTerm_succ, codeTerm_zero, ha'],
      ⟨.axPairSuccZero a'⟩⟩
  | 25 =>
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub, eval_axComb3_eq, Nat.reduceEqDiff]
      at hNe ⊢
    have ⟨hc, _⟩ := ite_ne_zero_of_else_zero hNe
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have ⟨a', ha'⟩ := (evalFun_isTermComb_eq_zero_iff (cantorLeft a)).1 (by omega)
    have ⟨b', hb'⟩ := (evalFun_isTermComb_eq_zero_iff (cantorRight a)).1 (by omega)
    exact ⟨.eq (.pair a' (.succ b')) (.succ (.pair (.succ a') b')),
      by simp only [codeFormula_eq, codeTerm_pair, codeTerm_succ, ha', hb'],
      ⟨.axPairSucc a' b'⟩⟩
  | 26 =>
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub, eval_axComb3_eq, Nat.reduceEqDiff]
      at hNe ⊢
    have ⟨hc, _⟩ := ite_ne_zero_of_else_zero hNe
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have ⟨a', ha'⟩ := (evalFun_isTermComb_eq_zero_iff (cantorLeft a)).1 (by omega)
    have ⟨b', hb'⟩ := (evalFun_isTermComb_eq_zero_iff (cantorRight a)).1 (by omega)
    exact ⟨.eq (.app .left (.pair a' b')) a',
      by simp only [codeFormula_eq, codeTerm_app, codeTerm_pair, codeFun_left, ha', hb'],
      ⟨.axLeftPair a' b'⟩⟩
  | 27 =>
    simp only [Nat.reduceLeDiff, Nat.le_refl, ↓reduceIte, Nat.reduceSub, eval_axComb3_eq,
      Nat.reduceEqDiff] at hNe ⊢
    have ⟨hc, _⟩ := ite_ne_zero_of_else_zero hNe
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have ⟨a', ha'⟩ := (evalFun_isTermComb_eq_zero_iff (cantorLeft a)).1 (by omega)
    have ⟨b', hb'⟩ := (evalFun_isTermComb_eq_zero_iff (cantorRight a)).1 (by omega)
    exact ⟨.eq (.app .right (.pair a' b')) b',
      by simp only [codeFormula_eq, codeTerm_app, codeTerm_pair, codeFun_right, ha', hb'],
      ⟨.axRightPair a' b'⟩⟩
  | n + 28 =>
    have h6 : ¬ n + 28 ≤ 6 := by omega
    have h13 : ¬ n + 28 ≤ 13 := by omega
    have h20 : ¬ n + 28 ≤ 20 := by omega
    have h27 : ¬ n + 28 ≤ 27 := by omega
    simp only [h6, h13, h20, h27, ↓reduceIte] at hNe
    exact absurd rfl hNe

end Papers.arxiv_2606_12462
