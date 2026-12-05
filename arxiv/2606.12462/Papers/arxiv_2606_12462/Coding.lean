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

public import Papers.arxiv_2606_12462.ListAppend

/-!
# Object-Level AST Code Terms and Numeral Coding/Decoding in PRA

Constructs object-level AST code terms matching `codeFun`, `codeTerm`, and `codeFormula`,
conditional dispatch helpers inside Guard's Basic Recursive Arithmetic `T`, and the object-level
numeral coding combinator `numComb` (`num`) together with its recognizer `isNumComb` and inverse
decoder `unnumComb`.

## Main definitions

- `tagTerm`, `codeFun*Term`, `codeTerm*Term`, `codeForm*Term`
- `numComb`, `isNumComb`, `unnumComb`

## Main results

- `dNumZero`, `dNumSucc`, `evalFun_numComb`, `dNumNumeral`, `dLeNum`
- `dIsNumNum`, `dUnnumNum`, `dNumUnnum`
-/

public section

namespace Papers.arxiv_2606_12462

/-! ### Section 1: Conditional Dispatch Helpers and AST Code Terms -/

/-- `x = y` implies `ifZeroComb ⟨⟨a, b⟩, eq0Comb ⟨x, y⟩⟩ = a` in `T`. -/
public def dIfEqTrue {x y : Term} (h : Deriv (.eq x y)) (a b : Term) :
    Deriv (.eq (.app ifZeroComb (.pair (.pair a b) (.app eq0Comb (.pair x y)))) a) :=
  dEqTrans (dCongApp ifZeroComb (dCongPair (.axRefl _) (.mp (dEq0True x y) h))) (dIfZeroZero a b)

/-- `x ≠ y` implies `ifZeroComb ⟨⟨a, b⟩, eq0Comb ⟨x, y⟩⟩ = b` in `T`. -/
public def dIfEqFalse {x y : Term} (h : Deriv (.neg (.eq x y))) (a b : Term) :
    Deriv (.eq (.app ifZeroComb (.pair (.pair a b) (.app eq0Comb (.pair x y)))) b) :=
  .mp (dIfZeroNeZero a b (.app eq0Comb (.pair x y)))
    (DerivCtx.negIntro (.mp (.ofDeriv (dEq0False x y)) .hyp0) (.ofDeriv h)).toDeriv

/-- Contextual version of `dIfEqTrue`. -/
public def DerivCtx.ifEqTrue {Γ : List Formula} {x y : Term} (h : DerivCtx Γ (.eq x y))
    (a b : Term) :
    DerivCtx Γ (.eq (.app ifZeroComb (.pair (.pair a b) (.app eq0Comb (.pair x y)))) a) :=
  DerivCtx.eqTrans
    (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) (.mp (.ofDeriv (dEq0True x y)) h)))
    (.ofDeriv (dIfZeroZero a b))

/-- Contextual version of `dIfEqFalse`. -/
public def DerivCtx.ifEqFalse {Γ : List Formula} {x y : Term} (h : DerivCtx Γ (.neg (.eq x y)))
    (a b : Term) :
    DerivCtx Γ (.eq (.app ifZeroComb (.pair (.pair a b) (.app eq0Comb (.pair x y)))) b) :=
  .mp (.ofDeriv (dIfZeroNeZero a b (.app eq0Comb (.pair x y))))
    (DerivCtx.negIntro (.mp (.ofDeriv (dEq0False x y)) .hyp0) h.shift)

/-- For numerals `a ≤ b`, `T ⊢ subComb ⟨k_a, k_b⟩ = O`. -/
public def dLeNumeral {a b : Nat} (h : a ≤ b) :
    Deriv (.eq (.app subComb (.pair (numeral a) (numeral b))) .zero) := by
  have hSub : evalFun subComb (cantorPair a b) = 0 := by
    rw [evalFun_subComb]; omega
  have hEval := evalFun_numeral subComb (cantorPair a b)
  rw [hSub] at hEval
  exact dEqTrans (dCongApp subComb (dPairNumeral a b)) hEval

/-- For numerals `b < a`, `T ⊢ subComb ⟨k_a, k_b⟩ ≠ O`. -/
public def dNotLeNumeral {a b : Nat} (h : b < a) :
    Deriv (.neg (.eq (.app subComb (.pair (numeral a) (numeral b))) .zero)) := by
  have hNe : a - b ≠ 0 := by omega
  have hEval := evalFun_numeral subComb (cantorPair a b)
  rw [evalFun_subComb] at hEval
  have hEq : Deriv (.eq (.app subComb (.pair (numeral a) (numeral b))) (numeral (a - b))) :=
    dEqTrans (dCongApp subComb (dPairNumeral a b)) hEval
  exact (DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv hEq)) .hyp0)
    (.ofDeriv (dNumeralNe hNe))).toDeriv

/-- Tagged code term `tagTerm tag body = s ⟨k_tag, body⟩` matching `tagCode`. -/
@[expose]
public def tagTerm (tag : Nat) (body : Term) : Term :=
  .succ (.pair (numeral tag) body)

/-- `tagTerm tag (numeral body) = numeral (tagCode tag body)` in `T`. -/
public def dTagTermNumeral (tag body : Nat) :
    Deriv (.eq (tagTerm tag (numeral body)) (numeral (tagCode tag body))) := by
  rw [tagCode_eq]
  exact dCongSucc (dPairNumeral tag body)

/-- `headComb (tagTerm tag body) = k_tag` in `T`. -/
public def dHeadTagTerm (tag : Nat) (body : Term) :
    Deriv (.eq (.app headComb (tagTerm tag body)) (numeral tag)) :=
  dHeadCons (numeral tag) body

/-- `tailComb (tagTerm tag body) = body` in `T`. -/
public def dTailTagTerm (tag : Nat) (body : Term) :
    Deriv (.eq (.app tailComb (tagTerm tag body)) body) :=
  dTailCons (numeral tag) body

/-- `s b ≤ tagTerm tag b` in `T`. -/
public def dSuccLeTagTerm (tag : Nat) (b : Term) :
    Deriv (.eq (.app subComb (.pair (.succ b) (tagTerm tag b))) .zero) := by
  have h1 : Deriv (.eq (.app subComb (.pair b (.app addComb (.pair (numeral tag) b)))) .zero) :=
    dEqTrans (dCongApp subComb (dCongPair (.axRefl b) (dAddComm (numeral tag) b)))
      (dSubLeAdd b (numeral tag))
  have h2 : Deriv (.eq (.app subComb (.pair b (.pair (numeral tag) b))) .zero) :=
    .mp (.mp (dLeTrans b _ _) h1) (dAddLePair (numeral tag) b)
  exact dEqTrans (dSuccSubSucc b (.pair (numeral tag) b)) h2

/-- `s (a + b) ≤ tagTerm tag ⟨a, b⟩` in `T`. -/
public def dSuccAddLeTagPair (tag : Nat) (a b : Term) :
    Deriv (.eq (.app subComb (.pair (.succ (.app addComb (.pair a b)))
      (tagTerm tag (.pair a b)))) .zero) := by
  have h1 : Deriv (.eq (.app subComb (.pair (.app addComb (.pair a b)) (.pair a b))) .zero) :=
    dAddLePair a b
  have h2 : Deriv (.eq (.app subComb (.pair (.pair a b)
      (.pair (numeral tag) (.pair a b)))) .zero) := by
    have hA : Deriv (.eq (.app subComb (.pair (.pair a b)
        (.app addComb (.pair (numeral tag) (.pair a b))))) .zero) :=
      dEqTrans (dCongApp subComb (dCongPair (.axRefl _) (dAddComm (numeral tag) (.pair a b))))
        (dSubLeAdd (.pair a b) (numeral tag))
    exact .mp (.mp (dLeTrans (.pair a b) _ _) hA) (dAddLePair (numeral tag) (.pair a b))
  exact dEqTrans (dSuccSubSucc _ _) (.mp (.mp (dLeTrans _ (.pair a b) _) h1) h2)

/-- Object-level code term for `Fun.zero`. -/
@[expose] public def codeFunZeroTerm : Term := tagTerm 0 .zero
/-- Object-level code term for `Fun.succ`. -/
@[expose] public def codeFunSuccTerm : Term := tagTerm 1 .zero
/-- Object-level code term for `Fun.left`. -/
@[expose] public def codeFunLeftTerm : Term := tagTerm 2 .zero
/-- Object-level code term for `Fun.right`. -/
@[expose] public def codeFunRightTerm : Term := tagTerm 3 .zero
/-- Object-level code term for `Fun.pair`. -/
@[expose] public def codeFunPairTerm (cf cg : Term) : Term := tagTerm 4 (.pair cf cg)
/-- Object-level code term for `Fun.comp`. -/
@[expose] public def codeFunCompTerm (cf cg : Term) : Term := tagTerm 5 (.pair cf cg)
/-- Object-level code term for `Fun.prec`. -/
@[expose] public def codeFunPrecTerm (cf cg : Term) : Term := tagTerm 6 (.pair cf cg)

/-- Object-level code term for `Term.zero`. -/
@[expose] public def codeTermZeroTerm : Term := tagTerm 0 .zero
/-- Object-level code term for `Term.var`. -/
@[expose] public def codeTermVarTerm (v : Term) : Term := tagTerm 1 v
/-- Object-level code term for `Term.succ`. -/
@[expose] public def codeTermSuccTerm (ct : Term) : Term := tagTerm 2 ct
/-- Object-level code term for `Term.pair`. -/
@[expose] public def codeTermPairTerm (c₁ c₂ : Term) : Term := tagTerm 3 (.pair c₁ c₂)
/-- Object-level code term for `Term.app`. -/
@[expose] public def codeTermAppTerm (cf ct : Term) : Term := tagTerm 4 (.pair cf ct)

/-- Object-level code term for `Formula.eq`. -/
@[expose] public def codeFormEqTerm (c₁ c₂ : Term) : Term := tagTerm 2 (.pair c₁ c₂)
/-- Object-level code term for `Formula.neg`. -/
@[expose] public def codeFormNegTerm (cA : Term) : Term := tagTerm 3 cA
/-- Object-level code term for `Formula.imp`. -/
@[expose] public def codeFormImpTerm (cA cB : Term) : Term := tagTerm 4 (.pair cA cB)

@[simp] public theorem tagTerm_subst (k : Nat) (x : Term) (v : Nat) (u : Term) :
    (tagTerm k x).subst v u = tagTerm k (x.subst v u) := by
  simp only [tagTerm, Term.subst_succ, Term.subst_pair, Term.subst_numeral]
@[simp] public theorem tagTerm_subst2 (k : Nat) (x u₀ u₁ : Term) :
    (tagTerm k x).subst2 u₀ u₁ = tagTerm k (x.subst2 u₀ u₁) := by
  simp only [tagTerm, Term.subst2_succ, Term.subst2_pair, numeral_subst2_eq]
@[simp] public theorem tagTerm_subst3 (k : Nat) (x u₀ u₁ u₂ : Term) :
    (tagTerm k x).subst3 u₀ u₁ u₂ = tagTerm k (x.subst3 u₀ u₁ u₂) := by
  simp only [tagTerm, Term.subst3_succ, Term.subst3_pair, numeral_subst3_eq]
@[simp] public theorem tagTerm_onlyVar0 (k : Nat) (x : Term) :
    (tagTerm k x).onlyVar0 = x.onlyVar0 := by
  simp only [tagTerm, Term.onlyVar0_succ, Term.onlyVar0_pair, numeral_onlyVar0_eq, Bool.true_and]
@[simp] public theorem tagTerm_varsLt (m k : Nat) (x : Term) :
    (tagTerm k x).varsLt m = x.varsLt m := by
  simp only [tagTerm, Term.varsLt_succ, Term.varsLt_pair, numeral_varsLt_eq, Bool.true_and]
@[simp] public theorem evalTerm_tagTerm (ρ : Nat → Nat) (k : Nat) (x : Term) :
    evalTerm ρ (tagTerm k x) = cantorPair k (evalTerm ρ x) + 1 := by
  simp only [tagTerm, evalTerm_succ, evalTerm_pair, evalTerm_numeral]

@[simp] public theorem codeFunZeroTerm_subst (v : Nat) (u : Term) :
    codeFunZeroTerm.subst v u = codeFunZeroTerm := tagTerm_subst 0 .zero v u
@[simp] public theorem codeFunZeroTerm_subst2 (u₀ u₁ : Term) :
    codeFunZeroTerm.subst2 u₀ u₁ = codeFunZeroTerm := tagTerm_subst2 0 .zero u₀ u₁
@[simp] public theorem codeFunZeroTerm_subst3 (u₀ u₁ u₂ : Term) :
    codeFunZeroTerm.subst3 u₀ u₁ u₂ = codeFunZeroTerm := tagTerm_subst3 0 .zero u₀ u₁ u₂
@[simp] public theorem codeFunZeroTerm_onlyVar0 : codeFunZeroTerm.onlyVar0 = true :=
  tagTerm_onlyVar0 0 .zero
@[simp] public theorem codeFunZeroTerm_varsLt (m : Nat) : codeFunZeroTerm.varsLt m = true :=
  tagTerm_varsLt m 0 .zero
@[simp] public theorem codeFunSuccTerm_subst (v : Nat) (u : Term) :
    codeFunSuccTerm.subst v u = codeFunSuccTerm := tagTerm_subst 1 .zero v u
@[simp] public theorem codeFunSuccTerm_subst2 (u₀ u₁ : Term) :
    codeFunSuccTerm.subst2 u₀ u₁ = codeFunSuccTerm := tagTerm_subst2 1 .zero u₀ u₁
@[simp] public theorem codeFunSuccTerm_subst3 (u₀ u₁ u₂ : Term) :
    codeFunSuccTerm.subst3 u₀ u₁ u₂ = codeFunSuccTerm := tagTerm_subst3 1 .zero u₀ u₁ u₂
@[simp] public theorem codeFunSuccTerm_onlyVar0 : codeFunSuccTerm.onlyVar0 = true :=
  tagTerm_onlyVar0 1 .zero
@[simp] public theorem codeFunSuccTerm_varsLt (m : Nat) : codeFunSuccTerm.varsLt m = true :=
  tagTerm_varsLt m 1 .zero
@[simp] public theorem codeFunLeftTerm_subst (v : Nat) (u : Term) :
    codeFunLeftTerm.subst v u = codeFunLeftTerm := tagTerm_subst 2 .zero v u
@[simp] public theorem codeFunLeftTerm_subst2 (u₀ u₁ : Term) :
    codeFunLeftTerm.subst2 u₀ u₁ = codeFunLeftTerm := tagTerm_subst2 2 .zero u₀ u₁
@[simp] public theorem codeFunLeftTerm_subst3 (u₀ u₁ u₂ : Term) :
    codeFunLeftTerm.subst3 u₀ u₁ u₂ = codeFunLeftTerm := tagTerm_subst3 2 .zero u₀ u₁ u₂
@[simp] public theorem codeFunLeftTerm_onlyVar0 : codeFunLeftTerm.onlyVar0 = true :=
  tagTerm_onlyVar0 2 .zero
@[simp] public theorem codeFunLeftTerm_varsLt (m : Nat) : codeFunLeftTerm.varsLt m = true :=
  tagTerm_varsLt m 2 .zero
@[simp] public theorem codeFunRightTerm_subst (v : Nat) (u : Term) :
    codeFunRightTerm.subst v u = codeFunRightTerm := tagTerm_subst 3 .zero v u
@[simp] public theorem codeFunRightTerm_subst2 (u₀ u₁ : Term) :
    codeFunRightTerm.subst2 u₀ u₁ = codeFunRightTerm := tagTerm_subst2 3 .zero u₀ u₁
@[simp] public theorem codeFunRightTerm_subst3 (u₀ u₁ u₂ : Term) :
    codeFunRightTerm.subst3 u₀ u₁ u₂ = codeFunRightTerm := tagTerm_subst3 3 .zero u₀ u₁ u₂
@[simp] public theorem codeFunRightTerm_onlyVar0 : codeFunRightTerm.onlyVar0 = true :=
  tagTerm_onlyVar0 3 .zero
@[simp] public theorem codeFunRightTerm_varsLt (m : Nat) : codeFunRightTerm.varsLt m = true :=
  tagTerm_varsLt m 3 .zero
@[simp] public theorem codeFunPairTerm_subst (cf cg : Term) (v : Nat) (u : Term) :
    (codeFunPairTerm cf cg).subst v u = codeFunPairTerm (cf.subst v u) (cg.subst v u) :=
  tagTerm_subst 4 (.pair cf cg) v u
@[simp] public theorem codeFunPairTerm_subst2 (cf cg u₀ u₁ : Term) :
    (codeFunPairTerm cf cg).subst2 u₀ u₁ = codeFunPairTerm (cf.subst2 u₀ u₁) (cg.subst2 u₀ u₁) :=
  tagTerm_subst2 4 (.pair cf cg) u₀ u₁
@[simp] public theorem codeFunPairTerm_subst3 (cf cg u₀ u₁ u₂ : Term) :
    (codeFunPairTerm cf cg).subst3 u₀ u₁ u₂ =
      codeFunPairTerm (cf.subst3 u₀ u₁ u₂) (cg.subst3 u₀ u₁ u₂) :=
  tagTerm_subst3 4 (.pair cf cg) u₀ u₁ u₂
@[simp] public theorem codeFunPairTerm_onlyVar0 (cf cg : Term) :
    (codeFunPairTerm cf cg).onlyVar0 = (cf.onlyVar0 && cg.onlyVar0) :=
  tagTerm_onlyVar0 4 (.pair cf cg)
@[simp] public theorem codeFunPairTerm_varsLt (m : Nat) (cf cg : Term) :
    (codeFunPairTerm cf cg).varsLt m = (cf.varsLt m && cg.varsLt m) :=
  tagTerm_varsLt m 4 (.pair cf cg)
@[simp] public theorem codeFunCompTerm_subst (cf cg : Term) (v : Nat) (u : Term) :
    (codeFunCompTerm cf cg).subst v u = codeFunCompTerm (cf.subst v u) (cg.subst v u) :=
  tagTerm_subst 5 (.pair cf cg) v u
@[simp] public theorem codeFunCompTerm_subst2 (cf cg u₀ u₁ : Term) :
    (codeFunCompTerm cf cg).subst2 u₀ u₁ = codeFunCompTerm (cf.subst2 u₀ u₁) (cg.subst2 u₀ u₁) :=
  tagTerm_subst2 5 (.pair cf cg) u₀ u₁
@[simp] public theorem codeFunCompTerm_subst3 (cf cg u₀ u₁ u₂ : Term) :
    (codeFunCompTerm cf cg).subst3 u₀ u₁ u₂ =
      codeFunCompTerm (cf.subst3 u₀ u₁ u₂) (cg.subst3 u₀ u₁ u₂) :=
  tagTerm_subst3 5 (.pair cf cg) u₀ u₁ u₂
@[simp] public theorem codeFunCompTerm_onlyVar0 (cf cg : Term) :
    (codeFunCompTerm cf cg).onlyVar0 = (cf.onlyVar0 && cg.onlyVar0) :=
  tagTerm_onlyVar0 5 (.pair cf cg)
@[simp] public theorem codeFunCompTerm_varsLt (m : Nat) (cf cg : Term) :
    (codeFunCompTerm cf cg).varsLt m = (cf.varsLt m && cg.varsLt m) :=
  tagTerm_varsLt m 5 (.pair cf cg)
@[simp] public theorem codeFunPrecTerm_subst (cf cg : Term) (v : Nat) (u : Term) :
    (codeFunPrecTerm cf cg).subst v u = codeFunPrecTerm (cf.subst v u) (cg.subst v u) :=
  tagTerm_subst 6 (.pair cf cg) v u
@[simp] public theorem codeFunPrecTerm_subst2 (cf cg u₀ u₁ : Term) :
    (codeFunPrecTerm cf cg).subst2 u₀ u₁ = codeFunPrecTerm (cf.subst2 u₀ u₁) (cg.subst2 u₀ u₁) :=
  tagTerm_subst2 6 (.pair cf cg) u₀ u₁
@[simp] public theorem codeFunPrecTerm_subst3 (cf cg u₀ u₁ u₂ : Term) :
    (codeFunPrecTerm cf cg).subst3 u₀ u₁ u₂ =
      codeFunPrecTerm (cf.subst3 u₀ u₁ u₂) (cg.subst3 u₀ u₁ u₂) :=
  tagTerm_subst3 6 (.pair cf cg) u₀ u₁ u₂
@[simp] public theorem codeFunPrecTerm_onlyVar0 (cf cg : Term) :
    (codeFunPrecTerm cf cg).onlyVar0 = (cf.onlyVar0 && cg.onlyVar0) :=
  tagTerm_onlyVar0 6 (.pair cf cg)
@[simp] public theorem codeFunPrecTerm_varsLt (m : Nat) (cf cg : Term) :
    (codeFunPrecTerm cf cg).varsLt m = (cf.varsLt m && cg.varsLt m) :=
  tagTerm_varsLt m 6 (.pair cf cg)

@[simp] public theorem codeTermZeroTerm_subst (v : Nat) (u : Term) :
    codeTermZeroTerm.subst v u = codeTermZeroTerm := tagTerm_subst 0 .zero v u
@[simp] public theorem codeTermZeroTerm_subst2 (u₀ u₁ : Term) :
    codeTermZeroTerm.subst2 u₀ u₁ = codeTermZeroTerm := tagTerm_subst2 0 .zero u₀ u₁
@[simp] public theorem codeTermZeroTerm_subst3 (u₀ u₁ u₂ : Term) :
    codeTermZeroTerm.subst3 u₀ u₁ u₂ = codeTermZeroTerm := tagTerm_subst3 0 .zero u₀ u₁ u₂
@[simp] public theorem codeTermZeroTerm_onlyVar0 : codeTermZeroTerm.onlyVar0 = true :=
  tagTerm_onlyVar0 0 .zero
@[simp] public theorem codeTermZeroTerm_varsLt (m : Nat) : codeTermZeroTerm.varsLt m = true :=
  tagTerm_varsLt m 0 .zero
@[simp] public theorem codeTermVarTerm_subst (x : Term) (v : Nat) (u : Term) :
    (codeTermVarTerm x).subst v u = codeTermVarTerm (x.subst v u) := tagTerm_subst 1 x v u
@[simp] public theorem codeTermVarTerm_subst2 (x u₀ u₁ : Term) :
    (codeTermVarTerm x).subst2 u₀ u₁ = codeTermVarTerm (x.subst2 u₀ u₁) := tagTerm_subst2 1 x u₀ u₁
@[simp] public theorem codeTermVarTerm_subst3 (x u₀ u₁ u₂ : Term) :
    (codeTermVarTerm x).subst3 u₀ u₁ u₂ = codeTermVarTerm (x.subst3 u₀ u₁ u₂) :=
  tagTerm_subst3 1 x u₀ u₁ u₂
@[simp] public theorem codeTermVarTerm_onlyVar0 (x : Term) :
    (codeTermVarTerm x).onlyVar0 = x.onlyVar0 := tagTerm_onlyVar0 1 x
@[simp] public theorem codeTermVarTerm_varsLt (m : Nat) (x : Term) :
    (codeTermVarTerm x).varsLt m = x.varsLt m := tagTerm_varsLt m 1 x
@[simp] public theorem codeTermSuccTerm_subst (ct : Term) (v : Nat) (u : Term) :
    (codeTermSuccTerm ct).subst v u = codeTermSuccTerm (ct.subst v u) := tagTerm_subst 2 ct v u
@[simp] public theorem codeTermSuccTerm_subst2 (ct u₀ u₁ : Term) :
    (codeTermSuccTerm ct).subst2 u₀ u₁ = codeTermSuccTerm (ct.subst2 u₀ u₁) :=
  tagTerm_subst2 2 ct u₀ u₁
@[simp] public theorem codeTermSuccTerm_subst3 (ct u₀ u₁ u₂ : Term) :
    (codeTermSuccTerm ct).subst3 u₀ u₁ u₂ = codeTermSuccTerm (ct.subst3 u₀ u₁ u₂) :=
  tagTerm_subst3 2 ct u₀ u₁ u₂
@[simp] public theorem codeTermSuccTerm_onlyVar0 (ct : Term) :
    (codeTermSuccTerm ct).onlyVar0 = ct.onlyVar0 := tagTerm_onlyVar0 2 ct
@[simp] public theorem codeTermSuccTerm_varsLt (m : Nat) (ct : Term) :
    (codeTermSuccTerm ct).varsLt m = ct.varsLt m := tagTerm_varsLt m 2 ct
@[simp] public theorem codeTermPairTerm_subst (c₁ c₂ : Term) (v : Nat) (u : Term) :
    (codeTermPairTerm c₁ c₂).subst v u = codeTermPairTerm (c₁.subst v u) (c₂.subst v u) :=
  tagTerm_subst 3 (.pair c₁ c₂) v u
@[simp] public theorem codeTermPairTerm_subst2 (c₁ c₂ u₀ u₁ : Term) :
    (codeTermPairTerm c₁ c₂).subst2 u₀ u₁ = codeTermPairTerm (c₁.subst2 u₀ u₁) (c₂.subst2 u₀ u₁) :=
  tagTerm_subst2 3 (.pair c₁ c₂) u₀ u₁
@[simp] public theorem codeTermPairTerm_subst3 (c₁ c₂ u₀ u₁ u₂ : Term) :
    (codeTermPairTerm c₁ c₂).subst3 u₀ u₁ u₂ =
      codeTermPairTerm (c₁.subst3 u₀ u₁ u₂) (c₂.subst3 u₀ u₁ u₂) :=
  tagTerm_subst3 3 (.pair c₁ c₂) u₀ u₁ u₂
@[simp] public theorem codeTermPairTerm_onlyVar0 (c₁ c₂ : Term) :
    (codeTermPairTerm c₁ c₂).onlyVar0 = (c₁.onlyVar0 && c₂.onlyVar0) :=
  tagTerm_onlyVar0 3 (.pair c₁ c₂)
@[simp] public theorem codeTermPairTerm_varsLt (m : Nat) (c₁ c₂ : Term) :
    (codeTermPairTerm c₁ c₂).varsLt m = (c₁.varsLt m && c₂.varsLt m) :=
  tagTerm_varsLt m 3 (.pair c₁ c₂)
@[simp] public theorem codeTermAppTerm_subst (cf ct : Term) (v : Nat) (u : Term) :
    (codeTermAppTerm cf ct).subst v u = codeTermAppTerm (cf.subst v u) (ct.subst v u) :=
  tagTerm_subst 4 (.pair cf ct) v u
@[simp] public theorem codeTermAppTerm_subst2 (cf ct u₀ u₁ : Term) :
    (codeTermAppTerm cf ct).subst2 u₀ u₁ = codeTermAppTerm (cf.subst2 u₀ u₁) (ct.subst2 u₀ u₁) :=
  tagTerm_subst2 4 (.pair cf ct) u₀ u₁
@[simp] public theorem codeTermAppTerm_subst3 (cf ct u₀ u₁ u₂ : Term) :
    (codeTermAppTerm cf ct).subst3 u₀ u₁ u₂ =
      codeTermAppTerm (cf.subst3 u₀ u₁ u₂) (ct.subst3 u₀ u₁ u₂) :=
  tagTerm_subst3 4 (.pair cf ct) u₀ u₁ u₂
@[simp] public theorem codeTermAppTerm_onlyVar0 (cf ct : Term) :
    (codeTermAppTerm cf ct).onlyVar0 = (cf.onlyVar0 && ct.onlyVar0) :=
  tagTerm_onlyVar0 4 (.pair cf ct)
@[simp] public theorem codeTermAppTerm_varsLt (m : Nat) (cf ct : Term) :
    (codeTermAppTerm cf ct).varsLt m = (cf.varsLt m && ct.varsLt m) :=
  tagTerm_varsLt m 4 (.pair cf ct)

@[simp] public theorem codeFormEqTerm_subst (c₁ c₂ : Term) (v : Nat) (u : Term) :
    (codeFormEqTerm c₁ c₂).subst v u = codeFormEqTerm (c₁.subst v u) (c₂.subst v u) :=
  tagTerm_subst 2 (.pair c₁ c₂) v u
@[simp] public theorem codeFormEqTerm_subst2 (c₁ c₂ u₀ u₁ : Term) :
    (codeFormEqTerm c₁ c₂).subst2 u₀ u₁ = codeFormEqTerm (c₁.subst2 u₀ u₁) (c₂.subst2 u₀ u₁) :=
  tagTerm_subst2 2 (.pair c₁ c₂) u₀ u₁
@[simp] public theorem codeFormEqTerm_subst3 (c₁ c₂ u₀ u₁ u₂ : Term) :
    (codeFormEqTerm c₁ c₂).subst3 u₀ u₁ u₂ =
      codeFormEqTerm (c₁.subst3 u₀ u₁ u₂) (c₂.subst3 u₀ u₁ u₂) :=
  tagTerm_subst3 2 (.pair c₁ c₂) u₀ u₁ u₂
@[simp] public theorem codeFormEqTerm_onlyVar0 (c₁ c₂ : Term) :
    (codeFormEqTerm c₁ c₂).onlyVar0 = (c₁.onlyVar0 && c₂.onlyVar0) :=
  tagTerm_onlyVar0 2 (.pair c₁ c₂)
@[simp] public theorem codeFormEqTerm_varsLt (m : Nat) (c₁ c₂ : Term) :
    (codeFormEqTerm c₁ c₂).varsLt m = (c₁.varsLt m && c₂.varsLt m) :=
  tagTerm_varsLt m 2 (.pair c₁ c₂)
@[simp] public theorem codeFormNegTerm_subst (cA : Term) (v : Nat) (u : Term) :
    (codeFormNegTerm cA).subst v u = codeFormNegTerm (cA.subst v u) := tagTerm_subst 3 cA v u
@[simp] public theorem codeFormNegTerm_subst2 (cA u₀ u₁ : Term) :
    (codeFormNegTerm cA).subst2 u₀ u₁ = codeFormNegTerm (cA.subst2 u₀ u₁) :=
  tagTerm_subst2 3 cA u₀ u₁
@[simp] public theorem codeFormNegTerm_subst3 (cA u₀ u₁ u₂ : Term) :
    (codeFormNegTerm cA).subst3 u₀ u₁ u₂ = codeFormNegTerm (cA.subst3 u₀ u₁ u₂) :=
  tagTerm_subst3 3 cA u₀ u₁ u₂
@[simp] public theorem codeFormNegTerm_onlyVar0 (cA : Term) :
    (codeFormNegTerm cA).onlyVar0 = cA.onlyVar0 := tagTerm_onlyVar0 3 cA
@[simp] public theorem codeFormNegTerm_varsLt (m : Nat) (cA : Term) :
    (codeFormNegTerm cA).varsLt m = cA.varsLt m := tagTerm_varsLt m 3 cA
@[simp] public theorem codeFormImpTerm_subst (cA cB : Term) (v : Nat) (u : Term) :
    (codeFormImpTerm cA cB).subst v u = codeFormImpTerm (cA.subst v u) (cB.subst v u) :=
  tagTerm_subst 4 (.pair cA cB) v u
@[simp] public theorem codeFormImpTerm_subst2 (cA cB u₀ u₁ : Term) :
    (codeFormImpTerm cA cB).subst2 u₀ u₁ = codeFormImpTerm (cA.subst2 u₀ u₁) (cB.subst2 u₀ u₁) :=
  tagTerm_subst2 4 (.pair cA cB) u₀ u₁
@[simp] public theorem codeFormImpTerm_subst3 (cA cB u₀ u₁ u₂ : Term) :
    (codeFormImpTerm cA cB).subst3 u₀ u₁ u₂ =
      codeFormImpTerm (cA.subst3 u₀ u₁ u₂) (cB.subst3 u₀ u₁ u₂) :=
  tagTerm_subst3 4 (.pair cA cB) u₀ u₁ u₂
@[simp] public theorem codeFormImpTerm_onlyVar0 (cA cB : Term) :
    (codeFormImpTerm cA cB).onlyVar0 = (cA.onlyVar0 && cB.onlyVar0) :=
  tagTerm_onlyVar0 4 (.pair cA cB)
@[simp] public theorem codeFormImpTerm_varsLt (m : Nat) (cA cB : Term) :
    (codeFormImpTerm cA cB).varsLt m = (cA.varsLt m && cB.varsLt m) :=
  tagTerm_varsLt m 4 (.pair cA cB)

@[simp] public theorem evalTerm_codeFunZeroTerm (ρ : Nat → Nat) :
    evalTerm ρ codeFunZeroTerm = cantorPair 0 0 + 1 := by
  simp only [codeFunZeroTerm, evalTerm_tagTerm, evalTerm_zero]
@[simp] public theorem evalTerm_codeFunSuccTerm (ρ : Nat → Nat) :
    evalTerm ρ codeFunSuccTerm = cantorPair 1 0 + 1 := by
  simp only [codeFunSuccTerm, evalTerm_tagTerm, evalTerm_zero]
@[simp] public theorem evalTerm_codeFunLeftTerm (ρ : Nat → Nat) :
    evalTerm ρ codeFunLeftTerm = cantorPair 2 0 + 1 := by
  simp only [codeFunLeftTerm, evalTerm_tagTerm, evalTerm_zero]
@[simp] public theorem evalTerm_codeFunRightTerm (ρ : Nat → Nat) :
    evalTerm ρ codeFunRightTerm = cantorPair 3 0 + 1 := by
  simp only [codeFunRightTerm, evalTerm_tagTerm, evalTerm_zero]
@[simp] public theorem evalTerm_codeFunPairTerm (ρ : Nat → Nat) (cf cg : Term) :
    evalTerm ρ (codeFunPairTerm cf cg) =
      cantorPair 4 (cantorPair (evalTerm ρ cf) (evalTerm ρ cg)) + 1 := by
  simp only [codeFunPairTerm, evalTerm_tagTerm, evalTerm_pair]
@[simp] public theorem evalTerm_codeFunCompTerm (ρ : Nat → Nat) (cf cg : Term) :
    evalTerm ρ (codeFunCompTerm cf cg) =
      cantorPair 5 (cantorPair (evalTerm ρ cf) (evalTerm ρ cg)) + 1 := by
  simp only [codeFunCompTerm, evalTerm_tagTerm, evalTerm_pair]
@[simp] public theorem evalTerm_codeFunPrecTerm (ρ : Nat → Nat) (cf cg : Term) :
    evalTerm ρ (codeFunPrecTerm cf cg) =
      cantorPair 6 (cantorPair (evalTerm ρ cf) (evalTerm ρ cg)) + 1 := by
  simp only [codeFunPrecTerm, evalTerm_tagTerm, evalTerm_pair]
@[simp] public theorem evalTerm_codeTermZeroTerm (ρ : Nat → Nat) :
    evalTerm ρ codeTermZeroTerm = cantorPair 0 0 + 1 := by
  simp only [codeTermZeroTerm, evalTerm_tagTerm, evalTerm_zero]
@[simp] public theorem evalTerm_codeTermVarTerm (ρ : Nat → Nat) (x : Term) :
    evalTerm ρ (codeTermVarTerm x) = cantorPair 1 (evalTerm ρ x) + 1 := evalTerm_tagTerm ρ 1 x
@[simp] public theorem evalTerm_codeTermSuccTerm (ρ : Nat → Nat) (ct : Term) :
    evalTerm ρ (codeTermSuccTerm ct) = cantorPair 2 (evalTerm ρ ct) + 1 := evalTerm_tagTerm ρ 2 ct
@[simp] public theorem evalTerm_codeTermPairTerm (ρ : Nat → Nat) (c₁ c₂ : Term) :
    evalTerm ρ (codeTermPairTerm c₁ c₂) =
      cantorPair 3 (cantorPair (evalTerm ρ c₁) (evalTerm ρ c₂)) + 1 := by
  simp only [codeTermPairTerm, evalTerm_tagTerm, evalTerm_pair]
@[simp] public theorem evalTerm_codeTermAppTerm (ρ : Nat → Nat) (cf ct : Term) :
    evalTerm ρ (codeTermAppTerm cf ct) =
      cantorPair 4 (cantorPair (evalTerm ρ cf) (evalTerm ρ ct)) + 1 := by
  simp only [codeTermAppTerm, evalTerm_tagTerm, evalTerm_pair]
@[simp] public theorem evalTerm_codeFormEqTerm (ρ : Nat → Nat) (c₁ c₂ : Term) :
    evalTerm ρ (codeFormEqTerm c₁ c₂) =
      cantorPair 2 (cantorPair (evalTerm ρ c₁) (evalTerm ρ c₂)) + 1 := by
  simp only [codeFormEqTerm, evalTerm_tagTerm, evalTerm_pair]
@[simp] public theorem evalTerm_codeFormNegTerm (ρ : Nat → Nat) (cA : Term) :
    evalTerm ρ (codeFormNegTerm cA) = cantorPair 3 (evalTerm ρ cA) + 1 := evalTerm_tagTerm ρ 3 cA
@[simp] public theorem evalTerm_codeFormImpTerm (ρ : Nat → Nat) (cA cB : Term) :
    evalTerm ρ (codeFormImpTerm cA cB) =
      cantorPair 4 (cantorPair (evalTerm ρ cA) (evalTerm ρ cB)) + 1 := by
  simp only [codeFormImpTerm, evalTerm_tagTerm, evalTerm_pair]

/-! ### Section 2: Numeral Coding `numComb`, Recognizer `isNumComb`, and Decoder `unnumComb` -/

/-- Object-level numeral coding combinator `numComb` (`num`): maps `n ↦ codeTerm (numeral n)`. -/
public def numComb : Fun :=
  abstract (.app (.prec (abstract codeTermZeroTerm) (abstract3 (codeTermSuccTerm (.var 2))))
    (.pair .zero (.var 0)))

/-- `numComb · O = codeTermZeroTerm` in `T`. -/
public def dNumZero : Deriv (.eq (.app numComb .zero) codeTermZeroTerm) :=
  dEqTrans3 (dAbstract _ rfl .zero)
    (.axPrecZero (abstract codeTermZeroTerm) _ .zero)
    (dAbstract _ rfl .zero)

/-- `numComb · (s x) = codeTermSuccTerm (numComb · x)` in `T`. -/
public def dNumSucc (x : Term) :
    Deriv (.eq (.app numComb (.succ x)) (codeTermSuccTerm (.app numComb x))) :=
  dEqTrans4 (dAbstract _ rfl (.succ x))
    (.axPrecSucc (abstract codeTermZeroTerm) _ .zero x)
    (dAbstract3 _ rfl .zero x _)
    (dCongSucc (dCongPair (.axRefl (numeral 2)) (dEqSymm (dAbstract _ rfl x))))

/-- Meta-level exact evaluation of `numComb`: `evalFun numComb n = codeTerm (numeral n)`. -/
@[simp]
public theorem evalFun_numComb (n : Nat) : evalFun numComb n = codeTerm (numeral n) := by
  induction n with
  | zero =>
    have h := dNumZero.sound (fun _ ↦ 0)
    simp only [evalForm_eq, evalTerm_app, evalTerm_zero, evalTerm_codeTermZeroTerm] at h
    simpa only [numeral_zero, codeTerm_zero, tagCode_eq] using h
  | succ n ih =>
    have h := (dNumSucc (numeral n)).sound (fun _ ↦ 0)
    simp only [evalForm_eq, evalTerm_app, evalTerm_succ, evalTerm_numeral, codeTermSuccTerm,
      tagTerm, evalTerm_pair] at h
    rw [numeral_succ, codeTerm_succ, tagCode_eq, h, ih]

/-- `T ⊢ numComb · k_n = k_{codeTerm (numeral n)}`. -/
public def dNumNumeral (n : Nat) :
    Deriv (.eq (.app numComb (numeral n)) (numeral (codeTerm (numeral n)))) := by
  have h := evalFun_numeral numComb n
  rw [evalFun_numComb] at h
  exact h

/-- Growth lower bound `x ≤ numComb · x` inside `T`. -/
public def dLeNum (x : Term) :
    Deriv (.eq (.app subComb (.pair x (.app numComb x))) .zero) := by
  let A : Formula := .eq (.app subComb (.pair (.var 0) (.app numComb (.var 0)))) .zero
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · exact dZeroSub _
    · have hStep : DerivCtx [A]
          (.eq (.app subComb (.pair (.succ (.var 0)) (codeTermSuccTerm (.app numComb (.var 0)))))
            .zero) :=
        .mp (.mp (.ofDeriv (dLeTrans (.succ (.var 0)) (.succ (.app numComb (.var 0))) _))
          (DerivCtx.eqTrans (.ofDeriv (dSuccSubSucc (.var 0) (.app numComb (.var 0)))) .hyp0))
          (.ofDeriv (dSuccLeTagTerm 2 (.app numComb (.var 0))))
      exact DerivCtx.eqTrans
        (DerivCtx.congApp subComb
          (DerivCtx.congPair (.eqRefl (.succ (.var 0))) (.ofDeriv (dNumSucc (.var 0))))) hStep
  exact hInd.subst 0 x

/-- One-step numeral stripper on state `⟨c, acc⟩`: peels one `codeTermSuccTerm` wrapper. -/
public def stripStepComb : Fun :=
  abstract2 (.app ifZeroComb (.pair
    (.pair (.pair (.var 0) (.var 1))
      (.app ifZeroComb (.pair
        (.pair (.pair (.app tailComb (.var 0)) (.succ (.var 1))) (.pair (.var 0) (.var 1)))
        (.app eq0Comb (.pair (.app headComb (.var 0)) (numeral 2))))))
    (.var 0)))

/-- `stripStepComb ⟨codeTermSuccTerm c, acc⟩ = ⟨c, s acc⟩` in `T`. -/
public def dStripStepSucc (c acc : Term) :
    Deriv (.eq (.app stripStepComb (.pair (codeTermSuccTerm c) acc)) (.pair c (.succ acc))) :=
  dEqTrans4 (dAbstract2 _ rfl (codeTermSuccTerm c) acc)
    (dIfZeroSucc _ _ _)
    (dIfEqTrue (dHeadTagTerm 2 c) _ _)
    (dCongPair (dTailTagTerm 2 c) (.axRefl (.succ acc)))

/-- `stripStepComb ⟨codeTermZeroTerm, acc⟩ = ⟨codeTermZeroTerm, acc⟩` in `T`. -/
public def dStripStepZero (acc : Term) :
    Deriv (.eq (.app stripStepComb (.pair codeTermZeroTerm acc))
      (.pair codeTermZeroTerm acc)) :=
  dEqTrans3 (dAbstract2 _ rfl codeTermZeroTerm acc)
    (dIfZeroSucc _ _ _)
    (dIfEqFalse (DerivCtx.negIntro
      (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv (dHeadTagTerm 0 .zero))) .hyp0)
      (.ofDeriv (dNumeralNe (by decide : (0 : Nat) ≠ 2)))).toDeriv _ _)

/-- `stripStepComb` leaves `⟨O, acc⟩` fixed. -/
public def dStripStepFixed (c acc : Term) :
    Deriv (.imp (.eq c .zero) (.eq (.app stripStepComb (.pair c acc)) (.pair c acc))) :=
  (DerivCtx.eqTrans3 (.ofDeriv (dAbstract2 _ rfl c acc))
    (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
    (.ofDeriv (dIfZeroZero _ _))).deduct.toDeriv

/-- Recognizer for encoded numerals: `isNumComb c = O` iff `c` is `numComb · n` for some `n`. -/
public def isNumComb : Fun :=
  abstract (.app eq0Comb (.pair
    (.app .left (.app (iterComb stripStepComb) (.pair (.pair (.var 0) .zero) (.var 0))))
    codeTermZeroTerm))

/-- Inverse numeral decoder `unnumComb`: recovers `n` from `numComb · n`. -/
public def unnumComb : Fun :=
  abstract (.app .right (.app (iterComb stripStepComb) (.pair (.pair (.var 0) .zero) (.var 0))))

/-- After `c` steps of `stripStepComb` from `⟨c, acc⟩`, the state is a fixed point. -/
public def dStripIterDone (c acc : Term) :
    Deriv (.eq (.app stripStepComb (.app (iterComb stripStepComb) (.pair (.pair c acc) c)))
      (.app (iterComb stripStepComb) (.pair (.pair c acc) c))) := by
  let cV := Term.var 1
  let accV := Term.var 2
  let nV := Term.var 0
  let st (t : Term) : Term := .app (iterComb stripStepComb) (.pair (.pair cV accV) t)
  let cur (t : Term) : Term := .app .left (st t)
  let fixed (t : Term) : Formula := .eq (.app stripStepComb (st t)) (st t)
  let A : Formula :=
    .disj (fixed nV) (.eq (.app subComb (.pair (cur nV) (.app subComb (.pair cV nV)))) .zero)
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · have h0 : Deriv (.eq (cur .zero) cV) :=
        dEqTrans (dCongApp .left (dIterZero stripStepComb _)) (.axLeftPair cV accV)
      have hLe : Deriv (.eq (.app subComb (.pair (cur .zero) (.app subComb (.pair cV .zero))))
          .zero) :=
        dEqTrans (dCongApp subComb (dCongPair h0 (dSubZero cV))) (dSubSelf cV)
      exact (DerivCtx.ofDeriv hLe).deduct.toDeriv
    · refine DerivCtx.byCases (P := fixed nV) ?_ ?_
      · let Γ1 : List Formula := [fixed nV, A]
        have hEq : DerivCtx Γ1 (.eq (st (.succ nV)) (st nV)) :=
          DerivCtx.eqTrans (.ofDeriv (dIterSucc stripStepComb _ nV)) .hyp0
        have hFixS : DerivCtx Γ1 (fixed (.succ nV)) :=
          DerivCtx.eqTrans3 (DerivCtx.congApp stripStepComb hEq) .hyp0 (DerivCtx.eqSymm hEq)
        exact (DerivCtx.exFalso _ .hyp0 hFixS.shift).deduct
      · let Γ2 : List Formula := [.neg (fixed nV), A]
        have hLe : DerivCtx Γ2
            (.eq (.app subComb (.pair (cur nV) (.app subComb (.pair cV nV)))) .zero) :=
          .mp .hyp1 .hyp0
        have hSplit : Deriv (.eq (st nV) (.pair (cur nV) (.app .right (st nV)))) :=
          dEqSymm (dPairLeftRight (st nV))
        have hCurNe0 : DerivCtx Γ2 (.neg (.eq (cur nV) .zero)) :=
          DerivCtx.negIntro
            (DerivCtx.eqTrans4
              (DerivCtx.congApp stripStepComb
                (DerivCtx.eqTrans (.ofDeriv hSplit) (DerivCtx.congPair .hyp0 (.eqRefl _))))
              (.mp (.ofDeriv (dStripStepFixed .zero _)) (.eqRefl .zero))
              (DerivCtx.congPair (DerivCtx.eqSymm .hyp0) (.eqRefl _))
              (DerivCtx.eqSymm (.ofDeriv hSplit)))
            .hyp1
        let p : Term := .app pred2Comb (.pair .zero (cur nV))
        have hCurS : DerivCtx Γ2 (.eq (cur nV) (.succ p)) :=
          .mp (.ofDeriv (dZeroOrSucc (cur nV))) hCurNe0
        have hCurCons : DerivCtx Γ2
            (.eq (cur nV) (consTerm (.app .left p) (.app .right p))) :=
          DerivCtx.eqTrans hCurS
            (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight p))))
        have hTag2 : DerivCtx Γ2 (.eq (.app .left p) (numeral 2)) := by
          let Γc : List Formula := [.neg (.eq (.app .left p) (numeral 2))] ++ Γ2
          have hHdNe : DerivCtx Γc (.neg (.eq (.app headComb (cur nV)) (numeral 2))) :=
            DerivCtx.negIntro
              (DerivCtx.eqTrans3 (DerivCtx.eqSymm (.ofDeriv (dHeadCons _ _)))
                (DerivCtx.congApp headComb (DerivCtx.eqSymm hCurCons.shift.shift)) .hyp0)
              .hyp1
          have hFixC : DerivCtx Γc (fixed nV) :=
            DerivCtx.eqTrans4
              (DerivCtx.congApp stripStepComb (.ofDeriv hSplit))
              (.ofDeriv (dAbstract2 _ rfl (cur nV) (.app .right (st nV))))
              (DerivCtx.eqTrans
                (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hCurS.shift))
                (.ofDeriv (dIfZeroSucc _ _ p)))
              (DerivCtx.eqTrans (DerivCtx.ifEqFalse hHdNe _ _)
                (DerivCtx.eqSymm (.ofDeriv hSplit)))
          exact DerivCtx.byContra hFixC .hyp1
        have hCurTag2 : DerivCtx Γ2 (.eq (cur nV) (codeTermSuccTerm (.app .right p))) :=
          DerivCtx.eqTrans hCurCons (DerivCtx.congSucc (DerivCtx.congPair hTag2 (.eqRefl _)))
        have hNextCur : DerivCtx Γ2 (.eq (cur (.succ nV)) (.app .right p)) :=
          DerivCtx.eqTrans4
            (DerivCtx.congApp .left (.ofDeriv (dIterSucc stripStepComb _ nV)))
            (DerivCtx.congApp .left (DerivCtx.congApp stripStepComb
              (DerivCtx.eqTrans (.ofDeriv hSplit) (DerivCtx.congPair hCurTag2 (.eqRefl _)))))
            (DerivCtx.congApp .left (.ofDeriv (dStripStepSucc _ _)))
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
            (.app subComb (.pair cV nV)))) .zero) :=
          DerivCtx.eqTrans
            (DerivCtx.congApp subComb (DerivCtx.congPair (DerivCtx.eqSymm hCurS) (.eqRefl _)))
            hLe
        have hDNe0 : DerivCtx Γ2 (.neg (.eq (.app subComb (.pair cV nV)) .zero)) :=
          DerivCtx.negIntro
            (DerivCtx.eqTrans3 (DerivCtx.eqSymm (.ofDeriv (dSubZero (.succ p))))
              (DerivCtx.congApp subComb
                (DerivCtx.congPair (.eqRefl _) (DerivCtx.eqSymm .hyp0)))
              hSpLe.shift)
            (.succNeZero p)
        have hDEq : DerivCtx Γ2 (.eq (.app subComb (.pair cV nV))
            (.succ (.app predComb (.app subComb (.pair cV nV))))) :=
          .mp (.ofDeriv (dZeroOrSuccPred _)) hDNe0
        have hPLePred : DerivCtx Γ2
            (.eq (.app subComb (.pair p (.app subComb (.pair cV (.succ nV))))) .zero) :=
          DerivCtx.eqTrans
            (DerivCtx.congApp subComb
              (DerivCtx.congPair (.eqRefl p) (.ofDeriv (dSubSucc cV nV))))
            (DerivCtx.eqTrans3
              (DerivCtx.eqSymm (.ofDeriv (dSuccSubSucc p _)))
              (DerivCtx.congApp subComb
                (DerivCtx.congPair (.eqRefl _) (DerivCtx.eqSymm hDEq)))
              hSpLe)
        have hRes : DerivCtx Γ2
            (.eq (.app subComb (.pair (cur (.succ nV)) (.app subComb (.pair cV (.succ nV)))))
              .zero) :=
          DerivCtx.eqTrans
            (DerivCtx.congApp subComb (DerivCtx.congPair hNextCur (.eqRefl _)))
            (.mp (.mp (.ofDeriv (dLeTrans _ p _)) (.ofDeriv hRpLeP)) hPLePred)
        exact hRes.shift.deduct
  have hInst := hInd.subst3 c c acc
  let sEnd : Term := .app (iterComb stripStepComb) (.pair (.pair c acc) c)
  refine (DerivCtx.byCases (P := .eq (.app stripStepComb sEnd) sEnd) ?_ ?_).toDeriv
  · exact .hyp0
  · let Γ : List Formula := [.neg (.eq (.app stripStepComb sEnd) sEnd)]
    have hLe0 : DerivCtx Γ (.eq (.app subComb (.pair (.app .left sEnd)
        (.app subComb (.pair c c)))) .zero) :=
      .mp (.ofDeriv hInst) .hyp0
    have hCur0 : DerivCtx Γ (.eq (.app .left sEnd) .zero) :=
      DerivCtx.eqTrans3 (DerivCtx.eqSymm (.ofDeriv (dSubZero _)))
        (DerivCtx.congApp subComb
          (DerivCtx.congPair (.eqRefl _) (DerivCtx.eqSymm (.ofDeriv (dSubSelf c)))))
        hLe0
    have hSplit : Deriv (.eq sEnd (.pair (.app .left sEnd) (.app .right sEnd))) :=
      dEqSymm (dPairLeftRight sEnd)
    exact DerivCtx.eqTrans4
      (DerivCtx.congApp stripStepComb
        (DerivCtx.eqTrans (.ofDeriv hSplit) (DerivCtx.congPair hCur0 (.eqRefl _))))
      (.mp (.ofDeriv (dStripStepFixed .zero _)) (.eqRefl .zero))
      (DerivCtx.congPair (DerivCtx.eqSymm hCur0) (.eqRefl _))
      (DerivCtx.eqSymm (.ofDeriv hSplit))

/-- Running `stripStepComb` for `c + m` steps equals `c` steps. -/
public def dStripIterExtra (c acc m : Term) :
    Deriv (.eq (.app (iterComb stripStepComb) (.pair (.pair c acc) (.app addComb (.pair c m))))
      (.app (iterComb stripStepComb) (.pair (.pair c acc) c))) :=
  dEqTrans (dIterAdd stripStepComb _ c m)
    (.mp (dIterFixed stripStepComb _ m) (dStripIterDone c acc))

/-- Accumulator-shift invariant for `stripStepComb`. -/
public def dStripIterShift (c acc n : Term) :
    Deriv (.eq (.app (iterComb stripStepComb) (.pair (.pair c acc) n))
      (.pair (.app .left (.app (iterComb stripStepComb) (.pair (.pair c .zero) n)))
        (.app addComb (.pair acc
          (.app .right (.app (iterComb stripStepComb) (.pair (.pair c .zero) n))))))) := by
  let cV := Term.var 1
  let accV := Term.var 2
  let nV := Term.var 0
  let sA (t : Term) : Term := .app (iterComb stripStepComb) (.pair (.pair cV accV) t)
  let s0 (t : Term) : Term := .app (iterComb stripStepComb) (.pair (.pair cV .zero) t)
  let A : Formula :=
    .eq (sA nV) (.pair (.app .left (s0 nV)) (.app addComb (.pair accV (.app .right (s0 nV)))))
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · have hL0 : Deriv (.eq (.app .left (s0 .zero)) cV) :=
        dEqTrans (dCongApp .left (dIterZero stripStepComb _)) (.axLeftPair cV .zero)
      have hR0 : Deriv (.eq (.app .right (s0 .zero)) .zero) :=
        dEqTrans (dCongApp .right (dIterZero stripStepComb _)) (.axRightPair cV .zero)
      exact dEqTrans (dIterZero stripStepComb _)
        (dCongPair (dEqSymm hL0)
          (dEqTrans (dEqSymm (dAddZero accV))
            (dCongApp addComb (dCongPair (.axRefl accV) (dEqSymm hR0)))))
    · have h0Split : Deriv (.eq (s0 nV) (.pair (.app .left (s0 nV)) (.app .right (s0 nV)))) :=
        dEqSymm (dPairLeftRight (s0 nV))
      refine DerivCtx.casesZeroSucc (.app .left (s0 nV)) ?_ ?_
      · let Γ1 : List Formula := [.eq (.app .left (s0 nV)) .zero, A]
        have hS0 : DerivCtx Γ1 (.eq (s0 (.succ nV)) (.pair .zero (.app .right (s0 nV)))) :=
          DerivCtx.eqTrans3 (.ofDeriv (dIterSucc stripStepComb _ nV))
            (DerivCtx.congApp stripStepComb
              (DerivCtx.eqTrans (.ofDeriv h0Split) (DerivCtx.congPair .hyp0 (.eqRefl _))))
            (.mp (.ofDeriv (dStripStepFixed .zero _)) (.eqRefl .zero))
        have hSA : DerivCtx Γ1
            (.eq (sA (.succ nV))
              (.pair .zero (.app addComb (.pair accV (.app .right (s0 nV)))))) :=
          DerivCtx.eqTrans3 (.ofDeriv (dIterSucc stripStepComb _ nV))
            (DerivCtx.congApp stripStepComb
              (DerivCtx.eqTrans .hyp1 (DerivCtx.congPair .hyp0 (.eqRefl _))))
            (.mp (.ofDeriv (dStripStepFixed .zero _)) (.eqRefl .zero))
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
        refine DerivCtx.byCases (P := .eq (.app .left p) (numeral 2)) ?_ ?_
        · let Γ2a : List Formula :=
            [.eq (.app .left p) (numeral 2), .eq (.app .left (s0 nV)) (.succ p), A]
          have hTag2 : DerivCtx Γ2a
              (.eq (.app .left (s0 nV)) (codeTermSuccTerm (.app .right p))) :=
            DerivCtx.eqTrans hCons.shift (DerivCtx.congSucc (DerivCtx.congPair .hyp0 (.eqRefl _)))
          have hS0 : DerivCtx Γ2a
              (.eq (s0 (.succ nV)) (.pair (.app .right p) (.succ (.app .right (s0 nV))))) :=
            DerivCtx.eqTrans3 (.ofDeriv (dIterSucc stripStepComb _ nV))
              (DerivCtx.congApp stripStepComb
                (DerivCtx.eqTrans (.ofDeriv h0Split) (DerivCtx.congPair hTag2 (.eqRefl _))))
              (.ofDeriv (dStripStepSucc _ _))
          have hSA : DerivCtx Γ2a
              (.eq (sA (.succ nV))
                (.pair (.app .right p)
                  (.succ (.app addComb (.pair accV (.app .right (s0 nV))))))) :=
            DerivCtx.eqTrans3 (.ofDeriv (dIterSucc stripStepComb _ nV))
              (DerivCtx.congApp stripStepComb
                (DerivCtx.eqTrans .hyp2 (DerivCtx.congPair hTag2 (.eqRefl _))))
              (.ofDeriv (dStripStepSucc _ _))
          have hL0 : DerivCtx Γ2a (.eq (.app .left (s0 (.succ nV))) (.app .right p)) :=
            DerivCtx.eqTrans (DerivCtx.congApp .left hS0) (.ofDeriv (.axLeftPair _ _))
          have hR0 : DerivCtx Γ2a
              (.eq (.app .right (s0 (.succ nV))) (.succ (.app .right (s0 nV)))) :=
            DerivCtx.eqTrans (DerivCtx.congApp .right hS0) (.ofDeriv (.axRightPair _ _))
          exact DerivCtx.eqTrans hSA
            (DerivCtx.congPair (DerivCtx.eqSymm hL0)
              (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv (dAddSucc accV _)))
                (DerivCtx.congApp addComb
                  (DerivCtx.congPair (.eqRefl accV) (DerivCtx.eqSymm hR0)))))
        · let Γ2b : List Formula :=
            [.neg (.eq (.app .left p) (numeral 2)), .eq (.app .left (s0 nV)) (.succ p), A]
          have hHdNe : DerivCtx Γ2b
              (.neg (.eq (.app headComb (.app .left (s0 nV))) (numeral 2))) :=
            DerivCtx.negIntro
              (DerivCtx.eqTrans3 (DerivCtx.eqSymm (.ofDeriv (dHeadCons _ _)))
                (DerivCtx.congApp headComb (DerivCtx.eqSymm hCons.shift.shift)) .hyp0)
              .hyp1
          have hS0 : DerivCtx Γ2b
              (.eq (s0 (.succ nV)) (.pair (.app .left (s0 nV)) (.app .right (s0 nV)))) :=
            DerivCtx.eqTrans4 (.ofDeriv (dIterSucc stripStepComb _ nV))
              (DerivCtx.congApp stripStepComb (.ofDeriv h0Split))
              (.ofDeriv (dAbstract2 _ rfl (.app .left (s0 nV)) (.app .right (s0 nV))))
              (DerivCtx.eqTrans
                (DerivCtx.eqTrans
                  (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp1))
                  (.ofDeriv (dIfZeroSucc _ _ p)))
                (DerivCtx.ifEqFalse hHdNe _ _))
          have hSA : DerivCtx Γ2b
              (.eq (sA (.succ nV))
                (.pair (.app .left (s0 nV))
                  (.app addComb (.pair accV (.app .right (s0 nV)))))) :=
            DerivCtx.eqTrans4 (.ofDeriv (dIterSucc stripStepComb _ nV))
              (DerivCtx.congApp stripStepComb .hyp2)
              (.ofDeriv (dAbstract2 _ rfl (.app .left (s0 nV)) _))
              (DerivCtx.eqTrans
                (DerivCtx.eqTrans
                  (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp1))
                  (.ofDeriv (dIfZeroSucc _ _ p)))
                (DerivCtx.ifEqFalse hHdNe _ _))
          have hL0 : DerivCtx Γ2b (.eq (.app .left (s0 (.succ nV))) (.app .left (s0 nV))) :=
            DerivCtx.eqTrans (DerivCtx.congApp .left hS0) (.ofDeriv (.axLeftPair _ _))
          have hR0 : DerivCtx Γ2b (.eq (.app .right (s0 (.succ nV))) (.app .right (s0 nV))) :=
            DerivCtx.eqTrans (DerivCtx.congApp .right hS0) (.ofDeriv (.axRightPair _ _))
          exact DerivCtx.eqTrans hSA
            (DerivCtx.congPair (DerivCtx.eqSymm hL0)
              (DerivCtx.congApp addComb
                (DerivCtx.congPair (.eqRefl accV) (DerivCtx.eqSymm hR0))))
  exact hInd.subst3 n c acc

/-- `isNumComb · codeTermZeroTerm = O` in `T`. -/
public def dIsNumZero : Deriv (.eq (.app isNumComb codeTermZeroTerm) .zero) := by
  have hIter : Deriv (.eq (.app (iterComb stripStepComb)
      (.pair (.pair codeTermZeroTerm .zero) codeTermZeroTerm))
      (.pair codeTermZeroTerm .zero)) :=
    .mp (dIterFixed stripStepComb (.pair codeTermZeroTerm .zero) codeTermZeroTerm)
      (dStripStepZero .zero)
  exact dEqTrans3 (dAbstract _ rfl codeTermZeroTerm)
    (dCongApp eq0Comb (dCongPair
      (dEqTrans (dCongApp .left hIter) (.axLeftPair codeTermZeroTerm .zero))
      (.axRefl codeTermZeroTerm)))
    (.mp (dEq0True codeTermZeroTerm codeTermZeroTerm) (.axRefl codeTermZeroTerm))

/-- `unnumComb · codeTermZeroTerm = O` in `T`. -/
public def dUnnumZero : Deriv (.eq (.app unnumComb codeTermZeroTerm) .zero) := by
  have hIter : Deriv (.eq (.app (iterComb stripStepComb)
      (.pair (.pair codeTermZeroTerm .zero) codeTermZeroTerm))
      (.pair codeTermZeroTerm .zero)) :=
    .mp (dIterFixed stripStepComb (.pair codeTermZeroTerm .zero) codeTermZeroTerm)
      (dStripStepZero .zero)
  exact dEqTrans3 (dAbstract _ rfl codeTermZeroTerm)
    (dCongApp .right hIter) (.axRightPair codeTermZeroTerm .zero)

private def dStripStepExpand (c : Term) :
    Deriv (.eq (.app (iterComb stripStepComb)
        (.pair (.pair (codeTermSuccTerm c) .zero) (codeTermSuccTerm c)))
      (.pair (.app .left (.app (iterComb stripStepComb) (.pair (.pair c .zero) c)))
        (.succ (.app .right (.app (iterComb stripStepComb) (.pair (.pair c .zero) c)))))) := by
  have hcLe : Deriv (.eq (.app subComb (.pair c (.pair (numeral 2) c))) .zero) := by
    have h1 : Deriv (.eq (.app subComb (.pair c (.app addComb (.pair (numeral 2) c)))) .zero) :=
      dEqTrans (dCongApp subComb (dCongPair (.axRefl c) (dAddComm (numeral 2) c)))
        (dSubLeAdd c (numeral 2))
    exact .mp (.mp (dLeTrans c _ _) h1) (dAddLePair (numeral 2) c)
  have hPairEq : Deriv (.eq (.app addComb (.pair c (.app subComb (.pair (.pair (numeral 2) c) c))))
      (.pair (numeral 2) c)) :=
    .mp (dLeAddSub c (.pair (numeral 2) c)) hcLe
  have hStep : Deriv (.eq (.app (iterComb stripStepComb)
      (.pair (.pair (codeTermSuccTerm c) .zero) (codeTermSuccTerm c)))
      (.app (iterComb stripStepComb) (.pair (.pair c (.succ .zero)) c))) :=
    dEqTrans3
      (dIterSuccLeft stripStepComb _ (.pair (numeral 2) c))
      (dCongApp (iterComb stripStepComb) (dCongPair (dStripStepSucc c .zero) (dEqSymm hPairEq)))
      (dStripIterExtra c (.succ .zero) _)
  exact dEqTrans3 hStep (dStripIterShift c (.succ .zero) c)
    (dCongPair (.axRefl _) (dEqTrans (dSuccAdd .zero _) (dCongSucc (dZeroAdd _))))

/-- `isNumComb · (codeTermSuccTerm c) = isNumComb · c` in `T`. -/
public def dIsNumSucc (c : Term) :
    Deriv (.eq (.app isNumComb (codeTermSuccTerm c)) (.app isNumComb c)) :=
  dEqTrans3 (dAbstract _ rfl (codeTermSuccTerm c))
    (dCongApp eq0Comb (dCongPair
      (dEqTrans (dCongApp .left (dStripStepExpand c)) (.axLeftPair _ _))
      (.axRefl codeTermZeroTerm)))
    (dEqSymm (dAbstract _ rfl c))

/-- `unnumComb · (codeTermSuccTerm c) = s (unnumComb · c)` in `T`. -/
public def dUnnumSucc (c : Term) :
    Deriv (.eq (.app unnumComb (codeTermSuccTerm c)) (.succ (.app unnumComb c))) :=
  dEqTrans3 (dAbstract _ rfl (codeTermSuccTerm c))
    (dEqTrans (dCongApp .right (dStripStepExpand c)) (.axRightPair _ _))
    (dCongSucc (dEqSymm (dAbstract _ rfl c)))

/-- Every `numComb · x` is recognized by `isNumComb`: `isNumComb (numComb · x) = O` in `T`. -/
public def dIsNumNum (x : Term) :
    Deriv (.eq (.app isNumComb (.app numComb x)) .zero) := by
  let A : Formula := .eq (.app isNumComb (.app numComb (.var 0))) .zero
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · exact dEqTrans (dCongApp isNumComb dNumZero) dIsNumZero
    · exact DerivCtx.eqTrans3
        (DerivCtx.congApp isNumComb (.ofDeriv (dNumSucc (.var 0))))
        (.ofDeriv (dIsNumSucc (.app numComb (.var 0)))) .hyp0
  exact hInd.subst 0 x

/-- Left inverse: `unnumComb (numComb · x) = x` in `T`. -/
public def dUnnumNum (x : Term) :
    Deriv (.eq (.app unnumComb (.app numComb x)) x) := by
  let A : Formula := .eq (.app unnumComb (.app numComb (.var 0))) (.var 0)
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · exact dEqTrans (dCongApp unnumComb dNumZero) dUnnumZero
    · exact DerivCtx.eqTrans3
        (DerivCtx.congApp unnumComb (.ofDeriv (dNumSucc (.var 0))))
        (.ofDeriv (dUnnumSucc (.app numComb (.var 0))))
        (DerivCtx.congSucc .hyp0)
  exact hInd.subst 0 x

private def wrapSuccComb : Fun := abstract (codeTermSuccTerm (.var 0))

private def dWrapSucc (t : Term) : Deriv (.eq (.app wrapSuccComb t) (codeTermSuccTerm t)) :=
  dAbstract _ rfl t

private def dIterWrapZero (x : Term) :
    Deriv (.eq (.app (iterComb wrapSuccComb) (.pair codeTermZeroTerm x)) (.app numComb x)) := by
  let A : Formula :=
    .eq (.app (iterComb wrapSuccComb) (.pair codeTermZeroTerm (.var 0))) (.app numComb (.var 0))
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · exact dEqTrans (dIterZero wrapSuccComb codeTermZeroTerm) (dEqSymm dNumZero)
    · exact DerivCtx.eqTrans4
        (.ofDeriv (dIterSucc wrapSuccComb codeTermZeroTerm (.var 0)))
        (.ofDeriv (dWrapSucc _))
        (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl (numeral 2)) .hyp0))
        (DerivCtx.eqSymm (.ofDeriv (dNumSucc (.var 0))))
  exact hInd.subst 0 x

/-- Right inverse on recognized numerals: `isNumComb · c = O ⊃ numComb (unnumComb · c) = c`
in `T`. -/
public def dNumUnnum (c : Term) :
    Deriv (.imp (.eq (.app isNumComb c) .zero)
      (.eq (.app numComb (.app unnumComb c)) c)) := by
  let cV := Term.var 1
  let nV := Term.var 0
  let st (t : Term) : Term := .app (iterComb stripStepComb) (.pair (.pair cV .zero) t)
  let A : Formula :=
    .eq (.app (iterComb wrapSuccComb) (.pair (.app .left (st nV)) (.app .right (st nV)))) cV
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · exact dEqTrans3
        (dCongApp (iterComb wrapSuccComb) (dCongPair
          (dEqTrans (dCongApp .left (dIterZero stripStepComb _)) (.axLeftPair cV .zero))
          (dEqTrans (dCongApp .right (dIterZero stripStepComb _)) (.axRightPair cV .zero))))
        (dIterZero wrapSuccComb cV) (.axRefl cV)
    · have hSplit : Deriv (.eq (st nV) (.pair (.app .left (st nV)) (.app .right (st nV)))) :=
        dEqSymm (dPairLeftRight (st nV))
      refine DerivCtx.casesZeroSucc (.app .left (st nV)) ?_ ?_
      · let Γ1 : List Formula := [.eq (.app .left (st nV)) .zero, A]
        have hEq : DerivCtx Γ1 (.eq (st (.succ nV)) (st nV)) :=
          DerivCtx.eqTrans4 (.ofDeriv (dIterSucc stripStepComb _ nV))
            (DerivCtx.congApp stripStepComb
              (DerivCtx.eqTrans (.ofDeriv hSplit) (DerivCtx.congPair .hyp0 (.eqRefl _))))
            (.mp (.ofDeriv (dStripStepFixed .zero _)) (.eqRefl .zero))
            (DerivCtx.eqTrans (DerivCtx.congPair (DerivCtx.eqSymm .hyp0) (.eqRefl _))
              (DerivCtx.eqSymm (.ofDeriv hSplit)))
        exact DerivCtx.eqTrans
          (DerivCtx.congApp (iterComb wrapSuccComb)
            (DerivCtx.congPair (DerivCtx.congApp .left hEq) (DerivCtx.congApp .right hEq)))
          .hyp1
      · let p : Term := .app pred2Comb (.pair .zero (.app .left (st nV)))
        let Γ2 : List Formula := [.eq (.app .left (st nV)) (.succ p), A]
        have hCons : DerivCtx Γ2
            (.eq (.app .left (st nV)) (consTerm (.app .left p) (.app .right p))) :=
          DerivCtx.eqTrans .hyp0
            (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight p))))
        refine DerivCtx.byCases (P := .eq (.app .left p) (numeral 2)) ?_ ?_
        · let Γ2a : List Formula :=
            [.eq (.app .left p) (numeral 2), .eq (.app .left (st nV)) (.succ p), A]
          have hTag2 : DerivCtx Γ2a
              (.eq (.app .left (st nV)) (codeTermSuccTerm (.app .right p))) :=
            DerivCtx.eqTrans hCons.shift (DerivCtx.congSucc (DerivCtx.congPair .hyp0 (.eqRefl _)))
          have hSt : DerivCtx Γ2a
              (.eq (st (.succ nV)) (.pair (.app .right p) (.succ (.app .right (st nV))))) :=
            DerivCtx.eqTrans3 (.ofDeriv (dIterSucc stripStepComb _ nV))
              (DerivCtx.congApp stripStepComb
                (DerivCtx.eqTrans (.ofDeriv hSplit) (DerivCtx.congPair hTag2 (.eqRefl _))))
              (.ofDeriv (dStripStepSucc _ _))
          exact DerivCtx.eqTrans4
            (DerivCtx.congApp (iterComb wrapSuccComb) (DerivCtx.congPair
              (DerivCtx.eqTrans (DerivCtx.congApp .left hSt) (.ofDeriv (.axLeftPair _ _)))
              (DerivCtx.eqTrans (DerivCtx.congApp .right hSt) (.ofDeriv (.axRightPair _ _)))))
            (.ofDeriv (dIterSuccLeft wrapSuccComb (.app .right p) (.app .right (st nV))))
            (DerivCtx.congApp (iterComb wrapSuccComb) (DerivCtx.congPair
              (DerivCtx.eqTrans (.ofDeriv (dWrapSucc (.app .right p))) (DerivCtx.eqSymm hTag2))
              (.eqRefl _)))
            .hyp2
        · let Γ2b : List Formula :=
            [.neg (.eq (.app .left p) (numeral 2)), .eq (.app .left (st nV)) (.succ p), A]
          have hHdNe : DerivCtx Γ2b
              (.neg (.eq (.app headComb (.app .left (st nV))) (numeral 2))) :=
            DerivCtx.negIntro
              (DerivCtx.eqTrans3 (DerivCtx.eqSymm (.ofDeriv (dHeadCons _ _)))
                (DerivCtx.congApp headComb (DerivCtx.eqSymm hCons.shift.shift)) .hyp0)
              .hyp1
          have hEq : DerivCtx Γ2b (.eq (st (.succ nV)) (st nV)) :=
            DerivCtx.eqTrans4 (.ofDeriv (dIterSucc stripStepComb _ nV))
              (DerivCtx.congApp stripStepComb (.ofDeriv hSplit))
              (.ofDeriv (dAbstract2 _ rfl (.app .left (st nV)) (.app .right (st nV))))
              (DerivCtx.eqTrans3
                (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp1))
                (.ofDeriv (dIfZeroSucc _ _ p))
                (DerivCtx.eqTrans (DerivCtx.ifEqFalse hHdNe _ _)
                  (DerivCtx.eqSymm (.ofDeriv hSplit))))
          exact DerivCtx.eqTrans
            (DerivCtx.congApp (iterComb wrapSuccComb)
              (DerivCtx.congPair (DerivCtx.congApp .left hEq) (DerivCtx.congApp .right hEq)))
            .hyp2
  have hInv := hInd.subst2 c c
  let Γ : List Formula := [.eq (.app isNumComb c) .zero]
  have hCurZero : DerivCtx Γ
      (.eq (.app .left (.app (iterComb stripStepComb) (.pair (.pair c .zero) c)))
        codeTermZeroTerm) :=
    .mp (.ofDeriv (dEq0False _ codeTermZeroTerm))
      (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv (dAbstract _ rfl c))) .hyp0)
  have hUnnumUnf : Deriv (.eq (.app unnumComb c)
      (.app .right (.app (iterComb stripStepComb) (.pair (.pair c .zero) c)))) :=
    dAbstract _ rfl c
  exact (DerivCtx.eqTrans4
    (DerivCtx.congApp numComb (.ofDeriv hUnnumUnf))
    (DerivCtx.eqSymm (.ofDeriv (dIterWrapZero _)))
    (DerivCtx.congApp (iterComb wrapSuccComb)
      (DerivCtx.congPair (DerivCtx.eqSymm hCurZero) (.eqRefl _)))
    (.ofDeriv hInv)).deduct.toDeriv

end Papers.arxiv_2606_12462
