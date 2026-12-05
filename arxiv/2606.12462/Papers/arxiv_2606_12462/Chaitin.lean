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

public import Papers.arxiv_2606_12462.UniversalEval

/-!
# Internalised Chaitin First Incompleteness Theorem `(C)`

This module formalizes Section 3 and Section 7.4 of `arXiv:2606.12462`:
- `kolmGtCodeTerm L r` encoding `K(r) > L` (`¬ (ckUnivComb · ⟨⟨num L, num r⟩, x₁⟩ = O)`).
- Witness read-back combinator `outComb` (`\mathbf{out} ∈ Fun_1`).
- Diagonal program `gStar` (`g_{\Lstar}`), computable threshold `LStar` (`\Lstar`) and
  `NStar := 3 ^ (LStar + 1)` with symbolically verified length bound `progLen pStar ≤ LStar`
  (`pStar < NStar`).
- Honest object-level proof-transformer `GComb : Fun` (`G ∈ Fun_1`) built by bracket abstraction.
- **Internalised Chaitin Theorem `(C)`** (`chaitin_internal_deriv`, `chaitin_internal`), with NO
  consistency premise, plus its numeral specialization (`chaitin_internal_numeral`), computational
  proof-transformer form (`chaitin_proof_transformer`), and Kikuchi's form (`chaitin_kikuchi`).
-/

namespace Papers.arxiv_2606_12462

public section

/-! ### Section 1: Encoding `K(r) > L`, Read-Back `\mathbf{out}`, and Diagonal Program `gStar` -/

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

private theorem numeral_varsLt (k n : Nat) : (numeral n).varsLt k = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- Object-level code of the formula `K(r) > L`, i.e.
`¬ (ckUnivComb · ⟨⟨num L, num r⟩, x₁⟩ = O)`. -/
@[expose]
public def kolmGtCodeTerm (L r : Term) : Term :=
  codeFormNegTerm (codeFormEqTerm
    (codeTermAppTerm (numeral (codeFun ckUnivComb))
      (codeTermPairTerm (codeTermPairTerm (.app numComb L) (.app numComb r))
        (codeTermVarTerm (numeral 1))))
    codeTermZeroTerm)

/-- Object-level code of `ckUnivComb · ⟨⟨num L, num r⟩, u⟩ = O` (the inner equality after
substituting `x₁ := u`). -/
@[expose]
public def kolmEqSubstCodeTerm (L r u : Term) : Term :=
  codeFormEqTerm
    (codeTermAppTerm (numeral (codeFun ckUnivComb))
      (codeTermPairTerm (codeTermPairTerm (.app numComb L) (.app numComb r)) u))
    codeTermZeroTerm

/-- `kolmGtCodeTerm (k_L) (k_r) = k_{codeFormula (kolmGtFormula L r)}` inside `T`. -/
public def dKolmGtCodeNumeral (L r : Nat) :
    Deriv (.eq (kolmGtCodeTerm (numeral L) (numeral r))
      (numeral (codeFormula (kolmGtFormula L r)))) := by
  have hL := dNumNumeral L
  have hR := dNumNumeral r
  have hP1 : Deriv (.eq (codeTermPairTerm (.app numComb (numeral L)) (.app numComb (numeral r)))
      (numeral (codeTerm (.pair (numeral L) (numeral r))))) := by
    rw [codeTerm_pair]
    exact dEqTrans3
      (dCongSucc (dCongPair (.axRefl _) (dCongPair hL hR)))
      (dCongSucc (dCongPair (.axRefl _) (dPairNumeral _ _)))
      (dTagTermNumeral 3 _)
  have hVar1 : Deriv (.eq (codeTermVarTerm (numeral 1)) (numeral (codeTerm (.var 1)))) := by
    rw [codeTerm_var]; exact dTagTermNumeral 1 1
  have hP2 : Deriv (.eq (codeTermPairTerm
      (codeTermPairTerm (.app numComb (numeral L)) (.app numComb (numeral r)))
      (codeTermVarTerm (numeral 1)))
      (numeral (codeTerm (.pair (.pair (numeral L) (numeral r)) (.var 1))))) := by
    rw [codeTerm_pair]
    exact dEqTrans3
      (dCongSucc (dCongPair (.axRefl _) (dCongPair hP1 hVar1)))
      (dCongSucc (dCongPair (.axRefl _) (dPairNumeral _ _)))
      (dTagTermNumeral 3 _)
  have hApp : Deriv (.eq (codeTermAppTerm (numeral (codeFun ckUnivComb))
      (codeTermPairTerm (codeTermPairTerm (.app numComb (numeral L)) (.app numComb (numeral r)))
        (codeTermVarTerm (numeral 1))))
      (numeral (codeTerm (.app ckUnivComb (.pair (.pair (numeral L) (numeral r)) (.var 1)))))) := by
    rw [codeTerm_app]
    exact dEqTrans3
      (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axRefl _) hP2)))
      (dCongSucc (dCongPair (.axRefl _) (dPairNumeral _ _)))
      (dTagTermNumeral 4 _)
  have hZ : Deriv (.eq codeTermZeroTerm (numeral (codeTerm .zero))) := by
    rw [codeTerm_zero]; exact dTagTermNumeral 0 0
  have hEq : Deriv (.eq (codeFormEqTerm
      (codeTermAppTerm (numeral (codeFun ckUnivComb))
        (codeTermPairTerm (codeTermPairTerm (.app numComb (numeral L)) (.app numComb (numeral r)))
          (codeTermVarTerm (numeral 1))))
      codeTermZeroTerm)
      (numeral (codeFormula (.eq (.app ckUnivComb (.pair (.pair (numeral L) (numeral r)) (.var 1)))
        .zero)))) := by
    rw [codeFormula_eq]
    exact dEqTrans3
      (dCongSucc (dCongPair (.axRefl _) (dCongPair hApp hZ)))
      (dCongSucc (dCongPair (.axRefl _) (dPairNumeral _ _)))
      (dTagTermNumeral 2 _)
  rw [codeFormula_kolmGtFormula]
  exact dEqTrans (dCongSucc (dCongPair (.axRefl _) hEq)) (dTagTermNumeral 3 _)

/-- Extract the encoded numeral slot `cR` from a formula code `c`. -/
private def extractCRTerm (c : Term) : Term :=
  let eqC := Term.app tailComb c
  let appC := Term.app .left (.app tailComb eqC)
  let pairOut := Term.app .right (.app tailComb appC)
  let pairIn := Term.app .left (.app tailComb pairOut)
  Term.app .right (.app tailComb pairIn)

/-- Witness read-back combinator `\mathbf{out} ∈ Fun_1` (`arXiv:2606.12462`, Section 7.4):
extracts the witness number `r` from a proof code `w` of `K(r) > L`. -/
public def outComb : Fun :=
  abstract (.app unnumComb (extractCRTerm (.app thComb (.var 0))))

private def dExtractCRKolm (L r : Term) :
    Deriv (.eq (extractCRTerm (kolmGtCodeTerm L r)) (.app numComb r)) := by
  have h1 := dTailTagTerm 3 (codeFormEqTerm
    (codeTermAppTerm (numeral (codeFun ckUnivComb))
      (codeTermPairTerm (codeTermPairTerm (.app numComb L) (.app numComb r))
        (codeTermVarTerm (numeral 1))))
    codeTermZeroTerm)
  have h2 := dEqTrans (dCongApp .left (dEqTrans (dCongApp tailComb h1) (dTailTagTerm 2 _)))
    (.axLeftPair _ _)
  have h3 := dEqTrans (dCongApp .right (dEqTrans (dCongApp tailComb h2) (dTailTagTerm 4 _)))
    (.axRightPair _ _)
  have h4 := dEqTrans (dCongApp .left (dEqTrans (dCongApp tailComb h3) (dTailTagTerm 3 _)))
    (.axLeftPair _ _)
  exact dEqTrans (dCongApp .right (dEqTrans (dCongApp tailComb h4) (dTailTagTerm 3 _)))
    (.axRightPair _ _)

/-- Exact read-back in `T`: `thComb w = kolmGtCodeTerm L r ⊃ outComb w = r`. -/
public def dOutOfKolmCode (L r w : Term) :
    Deriv (.imp (.eq (.app thComb w) (kolmGtCodeTerm L r)) (.eq (.app outComb w) r)) := by
  have hAbs : Deriv (.eq (.app outComb w) (.app unnumComb (extractCRTerm (.app thComb w)))) :=
    dAbstract _ rfl w
  have hCongCR : DerivCtx [.eq (.app thComb w) (kolmGtCodeTerm L r)]
      (.eq (extractCRTerm (.app thComb w)) (extractCRTerm (kolmGtCodeTerm L r))) :=
    DerivCtx.congApp .right (DerivCtx.congApp tailComb
      (DerivCtx.congApp .left (DerivCtx.congApp tailComb
        (DerivCtx.congApp .right (DerivCtx.congApp tailComb
          (DerivCtx.congApp .left (DerivCtx.congApp tailComb
            (DerivCtx.congApp tailComb .hyp0))))))))
  exact (DerivCtx.eqTrans4 (.ofDeriv hAbs) (DerivCtx.congApp unnumComb hCongCR)
    (DerivCtx.congApp unnumComb (.ofDeriv (dExtractCRKolm L r)))
    (.ofDeriv (dUnnumNum r))).deduct.toDeriv

private def gTemplateBody : Term :=
  let L := Term.var 0
  let w := Term.var 1
  let c := Term.app thComb w
  let cR := extractCRTerm c
  let r := Term.app unnumComb cR
  let cond := Term.app andComb (.pair (.app isNumComb cR)
    (.app eq0Comb (.pair c (kolmGtCodeTerm L r))))
  Term.app ifZeroComb (.pair (.pair (.succ r) .zero) cond)

/-- Parameterized diagonal search body `gTemplateComb ⟨L, w⟩`: returns `s r` if `w` proves
`K(r) > L` (with `r = outComb w`), and `O` otherwise. -/
public def gTemplateComb : Fun := abstract2 gTemplateBody

/-- Computable Chaitin threshold `\Lstar` (`arXiv:2606.12462`, §§3 & 7.4):
`LStar = 2 ^ (2 * (astSize gTemplateComb + astSize idComb + 2) + 12)`. -/
public def LStar : Nat :=
  2 ^ (2 * (astSize gTemplateComb + astSize idComb + 2) + 12)

/-- Number of short programs `N = 3 ^ (LStar + 1)` (`arXiv:2606.12462`, §7.1). -/
@[expose]
public def NStar : Nat := 3 ^ (LStar + 1)

/-- Chaitin's short diagonal program `g_{\Lstar} ∈ Fun_1` (`arXiv:2606.12462`, §7.4):
uses logarithmic-size `constBinComb LStar` so its AST size is `O(log LStar) ≪ LStar`. -/
public def gStar : Fun :=
  .comp gTemplateComb (.pair (constBinComb LStar) idComb)

/-- Ternary program code `pStar = encodeProg gStar` of `g_{\Lstar}`. -/
@[expose]
public def pStar : Nat := encodeProg gStar

private theorem log2_two_pow (k : Nat) : Nat.log2 (2 ^ k) = k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.log2_def]
    have hge : 2 ≤ 2 ^ (k + 1) := by
      have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [Nat.pow_succ]; omega
    simp only [hge, ↓reduceIte, hdiv, ih]

private theorem linear_le_two_pow {k : Nat} (hk : 12 ≤ k) : 41 * k + 40 ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ n ih =>
    by_cases h12 : 12 ≤ n
    · have ih' := ih h12
      have hpow : 41 ≤ 2 ^ n := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) h12
        omega
      rw [Nat.pow_succ]; omega
    · have hn : n = 11 := by omega
      subst hn; decide

/-- Symbolic length bound: `progLen pStar ≤ LStar` (checked without unfolding `LStar`). -/
public theorem progLen_pStar_le_LStar : progLen pStar ≤ LStar := by
  have h1 : progLen pStar ≤ 2 * astSize gStar := progLen_encodeProg_le gStar
  have hSize : astSize gStar =
      (astSize gTemplateComb + astSize idComb + 2) + astSize (constBinComb LStar) := by
    simp only [gStar, astSize_comp, astSize_pair]; omega
  have hBin := astSize_constBinComb_le LStar
  let B := astSize gTemplateComb + astSize idComb + 2
  let K := 2 * B + 12
  have hL : LStar = 2 ^ K := rfl
  have hLog : Nat.log2 LStar = K := by rw [hL, log2_two_pow]
  have hExp : 41 * K + 40 ≤ 2 ^ K := linear_le_two_pow (by omega)
  omega

/-- Strict program-set membership: `pStar < NStar` (`pStar < 3 ^ (LStar + 1)`). -/
public theorem pStar_lt_NStar : pStar < NStar :=
  (progLen_le_iff pStar LStar).1 progLen_pStar_le_LStar

private def dGStarUnfold (w : Term) :
    Deriv (.eq (.app gStar w)
      (let c := Term.app thComb w
       let cR := extractCRTerm c
       let r := Term.app unnumComb cR
       let cond := Term.app andComb (.pair (.app isNumComb cR)
         (.app eq0Comb (.pair c (kolmGtCodeTerm (numeral LStar) r))))
       Term.app ifZeroComb (.pair (.pair (.succ r) .zero) cond))) := by
  have hVars : gTemplateBody.varsLt 2 = true := by
    simp only [gTemplateBody, extractCRTerm, kolmGtCodeTerm, codeFormNegTerm_varsLt,
      codeFormEqTerm_varsLt, codeTermAppTerm_varsLt, codeTermPairTerm_varsLt,
        codeTermVarTerm_varsLt, codeTermZeroTerm_varsLt, Term.varsLt_zero, Term.varsLt_var,
          Term.varsLt_succ, Term.varsLt_pair, Term.varsLt_app, numeral_varsLt]; rfl
  have h2 := dAbstract2 gTemplateBody hVars (numeral LStar) w
  change Deriv (.eq (.app gTemplateComb (.pair (numeral LStar) w)) _) at h2
  simp only [gTemplateBody, extractCRTerm, kolmGtCodeTerm, codeFormNegTerm_subst2,
    codeFormEqTerm_subst2, codeTermAppTerm_subst2, codeTermPairTerm_subst2, codeTermVarTerm_subst2,
      codeTermZeroTerm_subst2, Term.subst2_zero, Term.subst2_var0, Term.subst2_var1,
        Term.subst2_succ, Term.subst2_pair, Term.subst2_app, eval_numeral_subst2] at h2
  exact dEqTrans3 (.axComp gTemplateComb _ w)
    (dCongApp gTemplateComb (dEqTrans (.axPair (constBinComb LStar) idComb w)
      (dCongPair (dConstBinComb LStar w) (dIdComb w)))) h2

/-- Forward property of `gStar` in `T`:
if `thComb w = kolmGtCodeTerm (k_{LStar}) (outComb w)`, then `gStar · w = s (outComb w)`. -/
public def dGStarHit (w : Term) :
    Deriv (.imp (.eq (.app thComb w) (kolmGtCodeTerm (numeral LStar) (.app outComb w)))
      (.eq (.app gStar w) (.succ (.app outComb w)))) := by
  let c := Term.app thComb w
  let cR := extractCRTerm c
  let r := Term.app unnumComb cR
  let Γ : List Formula := [.eq c (kolmGtCodeTerm (numeral LStar) (.app outComb w))]
  have hOutEq : Deriv (.eq (.app outComb w) r) := dAbstract _ rfl w
  have hCR : DerivCtx Γ (.eq cR (.app numComb (.app outComb w))) :=
    DerivCtx.eqTrans
      (DerivCtx.congApp .right (DerivCtx.congApp tailComb
        (DerivCtx.congApp .left (DerivCtx.congApp tailComb
          (DerivCtx.congApp .right (DerivCtx.congApp tailComb
            (DerivCtx.congApp .left (DerivCtx.congApp tailComb
              (DerivCtx.congApp tailComb .hyp0)))))))))
      (.ofDeriv (dExtractCRKolm (numeral LStar) (.app outComb w)))
  have hIsNum : DerivCtx Γ (.eq (.app isNumComb cR) .zero) :=
    DerivCtx.eqTrans (DerivCtx.congApp isNumComb hCR) (.ofDeriv (dIsNumNum (.app outComb w)))
  have hEqC : DerivCtx Γ (.eq c (kolmGtCodeTerm (numeral LStar) r)) :=
    DerivCtx.eqTrans .hyp0 (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _)
      (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _) (DerivCtx.congPair
        (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _) (DerivCtx.congPair (.eqRefl _)
          (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _) (DerivCtx.congPair
            (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _) (DerivCtx.congPair (.eqRefl _)
              (DerivCtx.congApp numComb (.ofDeriv hOutEq))))) (.eqRefl _))))))) (.eqRefl _))))))
  have hCond : DerivCtx Γ (.eq (.app andComb (.pair (.app isNumComb cR)
      (.app eq0Comb (.pair c (kolmGtCodeTerm (numeral LStar) r))))) .zero) :=
    .mp (.mp (.ofDeriv (dAndIntro _ _)) hIsNum) (.mp (.ofDeriv (dEq0True _ _)) hEqC)
  exact (DerivCtx.eqTrans4 (.ofDeriv (dGStarUnfold w))
    (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hCond))
    (.ofDeriv (dIfZeroZero _ _))
    (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv hOutEq)))).deduct.toDeriv

/-- Reverse soundness of `gStar` in `T`: if `gStar · w ≠ O`, then
`thComb w = kolmGtCodeTerm (k_{LStar}) (outComb w)` AND `gStar · w = s (outComb w)`. -/
public def dGStarSound (w : Term) :
    Deriv (.imp (.neg (.eq (.app gStar w) .zero))
      (.conj (.eq (.app thComb w) (kolmGtCodeTerm (numeral LStar) (.app outComb w)))
        (.eq (.app gStar w) (.succ (.app outComb w))))) := by
  let c := Term.app thComb w
  let cR := extractCRTerm c
  let r := Term.app unnumComb cR
  let cond := Term.app andComb (.pair (.app isNumComb cR)
    (.app eq0Comb (.pair c (kolmGtCodeTerm (numeral LStar) r))))
  let Γ : List Formula := [.neg (.eq (.app gStar w) .zero)]
  have hOutEq : Deriv (.eq (.app outComb w) r) := dAbstract _ rfl w
  have hCond0 : DerivCtx Γ (.eq cond .zero) := by
    refine DerivCtx.byCases (P := .eq cond .zero) .hyp0 ?_
    exact DerivCtx.exFalso _ .hyp1
      (DerivCtx.eqTrans (.ofDeriv (dGStarUnfold w))
        (.mp (.ofDeriv (dIfZeroNeZero _ _ _)) .hyp0))
  have hEqR : DerivCtx Γ (.eq c (kolmGtCodeTerm (numeral LStar) r)) :=
    .mp (.ofDeriv (dEq0False _ _)) (.mp (.ofDeriv (dAndRight _ _)) hCond0)
  have hEqOut : DerivCtx Γ (.eq c (kolmGtCodeTerm (numeral LStar) (.app outComb w))) :=
    DerivCtx.eqTrans hEqR (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _)
      (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _) (DerivCtx.congPair
        (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _) (DerivCtx.congPair (.eqRefl _)
          (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _) (DerivCtx.congPair
            (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _) (DerivCtx.congPair (.eqRefl _)
              (DerivCtx.congApp numComb (DerivCtx.eqSymm (.ofDeriv hOutEq))))))
            (.eqRefl _))))))) (.eqRefl _))))))
  have hVal : DerivCtx Γ (.eq (.app gStar w) (.succ (.app outComb w))) :=
    .mp (.ofDeriv (dGStarHit w)) hEqOut
  exact (DerivCtx.conjIntro hEqOut hVal).deduct.toDeriv

/-! ### Section 2: Dynamic Substitution of `x₁ := u` into `kolmGtCodeTerm L r` -/

private def dDoubleEqAdd (t : Term) :
    Deriv (.eq (.app doubleComb t) (.app addComb (.pair t t))) := by
  let Q : Formula := .eq (.app doubleComb (.var 0)) (.app addComb (.pair (.var 0) (.var 0)))
  have hInd : Deriv Q := by
    refine dInd 0 ?_ ?_
    · exact dEqTrans dDoubleZero (dEqSymm (dAddZero .zero))
    · exact DerivCtx.eqTrans4 (.ofDeriv (dDoubleSucc (.var 0)))
        (DerivCtx.congSucc (DerivCtx.congSucc .hyp0))
        (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dSuccAdd (.var 0) (.var 0)))))
        (DerivCtx.eqSymm (.ofDeriv (dAddSucc (.succ (.var 0)) (.var 0))))
  exact hInd.subst 0 t

private def dDoubleMono {a b : Term} (h : Deriv (.eq (.app subComb (.pair a b)) .zero)) :
    Deriv (.eq (.app subComb (.pair (.app doubleComb a) (.app doubleComb b))) .zero) :=
  dEqTrans (dCongApp subComb (dCongPair (dDoubleEqAdd a) (dDoubleEqAdd b)))
    (.mp (.mp (dLeTrans _ (.app addComb (.pair b a)) _) (.mp (dLeAddRight a b a) h))
      (.mp (dLeAddLeft b a b) h))

private def dDoubleAdd (a b : Term) :
    Deriv (.eq (.app doubleComb (.app addComb (.pair a b)))
      (.app addComb (.pair (.app doubleComb a) (.app doubleComb b)))) := by
  let bV := Term.var 0
  let aV := Term.var 1
  let Q : Formula :=
    .eq (.app doubleComb (.app addComb (.pair aV bV)))
      (.app addComb (.pair (.app doubleComb aV) (.app doubleComb bV)))
  have hInd : Deriv Q := by
    refine dInd 0 ?_ ?_
    · exact dEqTrans4 (dCongApp doubleComb (dAddZero aV))
        (dEqSymm (dAddZero (.app doubleComb aV)))
        (dCongApp addComb (dCongPair (.axRefl _) (dEqSymm dDoubleZero))) (.axRefl _)
    · exact DerivCtx.eqTrans4
        (DerivCtx.congApp doubleComb (.ofDeriv (dAddSucc aV bV)))
        (DerivCtx.eqTrans (.ofDeriv (dDoubleSucc _)) (DerivCtx.congSucc (DerivCtx.congSucc .hyp0)))
        (DerivCtx.eqTrans (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dAddSucc _ _))))
          (DerivCtx.eqSymm (.ofDeriv (dAddSucc _ _))))
        (DerivCtx.congApp addComb (DerivCtx.congPair (.eqRefl _)
          (DerivCtx.eqSymm (.ofDeriv (dDoubleSucc bV)))))
  exact hInd.subst2 b a

private def dStepBoundPair (k : Nat) {t₁ t₂ a b : Term}
    (h1 : Deriv (.eq (.app subComb (.pair t₁ (.app doubleComb a))) .zero))
    (h2 : Deriv (.eq (.app subComb (.pair t₂ (.app doubleComb b))) .zero)) :
    Deriv (.eq (.app subComb (.pair (.succ (.succ (.app addComb (.pair t₁ t₂))))
      (.app doubleComb (tagTerm k (.pair a b))))) .zero) := by
  have hSum : Deriv (.eq (.app subComb (.pair (.app addComb (.pair t₁ t₂))
      (.app addComb (.pair (.app doubleComb a) (.app doubleComb b))))) .zero) :=
    .mp (.mp (dLeTrans _ (.app addComb (.pair (.app doubleComb a) t₂)) _)
      (.mp (dLeAddRight _ _ _) h1)) (.mp (dLeAddLeft _ _ _) h2)
  have hSucc2 : Deriv (.eq (.app subComb (.pair (.succ (.succ (.app addComb (.pair t₁ t₂))))
      (.app doubleComb (.succ (.app addComb (.pair a b)))))) .zero) :=
    dEqTrans3
      (dCongApp subComb (dCongPair (.axRefl _)
        (dEqTrans (dDoubleSucc _) (dCongSucc (dCongSucc (dDoubleAdd a b))))))
      (dSuccSubSucc _ _) (dEqTrans (dSuccSubSucc _ _) hSum)
  exact .mp (.mp (dLeTrans _ _ _) hSucc2) (dDoubleMono (dSuccAddLeTagPair k a b))

private def dStepBoundTag (k : Nat) {t a : Term}
    (h : Deriv (.eq (.app subComb (.pair t (.app doubleComb a))) .zero)) :
    Deriv (.eq (.app subComb (.pair (.succ (.succ t)) (.app doubleComb (tagTerm k a)))) .zero) := by
  have hSucc2 : Deriv (.eq (.app subComb (.pair (.succ (.succ t))
      (.app doubleComb (.succ a)))) .zero) :=
    dEqTrans3 (dCongApp subComb (dCongPair (.axRefl _) (dDoubleSucc a)))
      (dSuccSubSucc _ _) (dEqTrans (dSuccSubSucc _ _) h)
  exact .mp (.mp (dLeTrans _ _ _) hSucc2) (dDoubleMono (dSuccLeTagTerm k a))

/-- Dynamic object-level substitution of `x₁ := u` into `kolmGtCodeTerm L r` inside `T`. -/
public def dSubstFormKolmGt (L r u : Term) :
    Deriv (.eq (.app substFormComb (.pair (kolmGtCodeTerm L r) (.pair (numeral 1) u)))
      (codeFormNegTerm (kolmEqSubstCodeTerm L r u))) := by
  let cf := numeral (codeFun ckUnivComb)
  let tL := Term.succ (.app doubleComb L)
  let tR := Term.succ (.app doubleComb r)
  have hRunL := dSubstRunNum L (numeral 1) u
  have hRunR := dSubstRunNum r (numeral 1) u
  have hRunP1 := dSubstRunPair (.app numComb L) (.app numComb L) tL
    (.app numComb r) (.app numComb r) tR (numeral 1) u hRunL hRunR
  have hRunVar := dSubstRunVarEq (numeral 1) u
  have hRunP2 := dSubstRunPair _ _ _ _ _ _ (numeral 1) u hRunP1 hRunVar
  have hRunApp := dSubstRunApp cf _ _ _ (numeral 1) u hRunP2
  have hRunZero := dSubstRunZero (numeral 1) u
  have hRunEq := dSubstRunEq _ _ _ _ _ _ (numeral 1) u hRunApp hRunZero
  have hRunNeg := dSubstRunNeg _ _ _ (numeral 1) u hRunEq
  -- Step bounds:
  have hbL := dSuccDoubleLeDoubleNum L
  have hbR := dSuccDoubleLeDoubleNum r
  have hbP1 := dStepBoundPair 3 hbL hbR
  have hbVar1 : Deriv (.eq (.app subComb (.pair (.succ .zero)
      (.app doubleComb (codeTermVarTerm (numeral 1))))) .zero) :=
    dEqTrans3 (dCongApp subComb (dCongPair (.axRefl _) (dDoubleSucc _)))
      (dSuccSubSucc .zero (.succ _)) (dZeroSub _)
  have hbP2 := dStepBoundPair 3 hbP1 hbVar1
  have hbApp : Deriv (.eq (.app subComb (.pair
      (.succ (.succ (.succ (.succ (.app addComb (.pair
        (.succ (.succ (.app addComb (.pair tL tR)))) (.succ .zero)))))))
      (.app doubleComb (codeTermAppTerm cf
        (codeTermPairTerm (codeTermPairTerm (.app numComb L) (.app numComb r))
          (codeTermVarTerm (numeral 1))))))) .zero) := by
    have h0 : Deriv (.eq (.app subComb (.pair .zero (.app doubleComb cf))) .zero) := dZeroSub _
    have hPairB := dStepBoundPair 4 h0 hbP2
    exact dEqTrans (dCongApp subComb (dCongPair
      (dCongSucc (dCongSucc (dEqSymm (dZeroAdd _)))) (.axRefl _))) hPairB
  have hbZero : Deriv (.eq (.app subComb (.pair (.succ .zero)
      (.app doubleComb codeTermZeroTerm))) .zero) :=
    dEqTrans3 (dCongApp subComb (dCongPair (.axRefl _) (dDoubleSucc _)))
      (dSuccSubSucc .zero (.succ _)) (dZeroSub _)
  have hbEq := dStepBoundPair 2 hbApp hbZero
  have hbNeg := dStepBoundTag 3 hbEq
  exact dSubstFormOfRun (kolmGtCodeTerm L r) (numeral 1) u
    (codeFormNegTerm (kolmEqSubstCodeTerm L r u)) _ hbNeg hRunNeg

/-! ### Section 3: Object Proof-Transformer `GComb` and Internalised Chaitin Theorem `(C)` -/

/-- Proof-building combinator for ex-falso: given `⟨⟨dPos, dNeg⟩, ⟨cA, cF⟩⟩` where `dPos` proves
`cA` and `dNeg` proves `¬ cA`, builds a proof of `cF`. -/
public def mkExFalsoComb : Fun :=
  let dPos := Term.app .left (.var 0)
  let dNeg := Term.app .right (.var 0)
  let cA := Term.app .left (.var 1)
  let cF := Term.app .right (.var 1)
  let nA := codeFormNegTerm cA
  let nF := codeFormNegTerm cF
  let axK := Term.app mkAxComb (.pair .zero (.pair nA nF))
  let d1 := Term.app mkMPComb (.pair (.pair dNeg axK) (.pair nA (codeFormImpTerm nF nA)))
  let axC := Term.app mkAxComb (.pair (numeral 2) (.pair cA cF))
  let d2 := Term.app mkMPComb (.pair (.pair d1 axC)
    (.pair (codeFormImpTerm nF nA) (codeFormImpTerm cA cF)))
  abstract2 (.app mkMPComb (.pair (.pair dPos d2) (.pair cA cF)))

/-- Soundness of `mkExFalsoComb` in `T`. -/
public def dThMkExFalso (dPos dNeg cA cF : Term)
    (hNe : Deriv (.neg (.eq cA .zero)))
    (hA : Deriv (.eq (.app isFormulaComb cA) .zero))
    (hF : Deriv (.eq (.app isFormulaComb cF) .zero)) :
    Deriv (.imp (.eq (.app thComb dPos) cA)
      (.imp (.eq (.app thComb dNeg) (codeFormNegTerm cA))
        (.eq (.app thComb (.app mkExFalsoComb (.pair (.pair dPos dNeg) (.pair cA cF)))) cF))) := by
  let nA := codeFormNegTerm cA
  let nF := codeFormNegTerm cF
  let axK := Term.app mkAxComb (.pair .zero (.pair nA nF))
  let d1 := Term.app mkMPComb (.pair (.pair dNeg axK) (.pair nA (codeFormImpTerm nF nA)))
  let axC := Term.app mkAxComb (.pair (numeral 2) (.pair cA cF))
  let d2 := Term.app mkMPComb (.pair (.pair d1 axC)
    (.pair (codeFormImpTerm nF nA) (codeFormImpTerm cA cF)))
  have hAbs : Deriv (.eq (.app mkExFalsoComb (.pair (.pair dPos dNeg) (.pair cA cF)))
      (.app mkMPComb (.pair (.pair dPos d2) (.pair cA cF)))) := by
    have h := dAbstract2 (.app mkMPComb (.pair (.pair (.app .left (.var 0))
      (.app mkMPComb (.pair (.pair
        (.app mkMPComb (.pair (.pair (.app .right (.var 0))
          (.app mkAxComb (.pair .zero (.pair (codeFormNegTerm (.app .left (.var 1)))
            (codeFormNegTerm (.app .right (.var 1)))))))
          (.pair (codeFormNegTerm (.app .left (.var 1)))
            (codeFormImpTerm (codeFormNegTerm (.app .right (.var 1)))
              (codeFormNegTerm (.app .left (.var 1)))))))
        (.app mkAxComb (.pair (numeral 2) (.pair (.app .left (.var 1)) (.app .right (.var 1))))))
        (.pair (codeFormImpTerm (codeFormNegTerm (.app .right (.var 1)))
            (codeFormNegTerm (.app .left (.var 1))))
          (codeFormImpTerm (.app .left (.var 1)) (.app .right (.var 1)))))))
      (.pair (.app .left (.var 1)) (.app .right (.var 1))))) rfl (.pair dPos dNeg) (.pair cA cF)
    change Deriv (.eq (.app mkExFalsoComb (.pair (.pair dPos dNeg) (.pair cA cF))) _) at h
    simp only [codeFormNegTerm_subst2, codeFormImpTerm_subst2, Term.subst2_zero, Term.subst2_var0,
      Term.subst2_var1, Term.subst2_pair, Term.subst2_app, eval_numeral_subst2] at h
    have hP := Deriv.axLeftPair dPos dNeg
    have hN := Deriv.axRightPair dPos dNeg
    have hCA := Deriv.axLeftPair cA cF
    have hCF := Deriv.axRightPair cA cF
    have hNA := dCongSucc (dCongPair (.axRefl (numeral 3)) hCA)
    have hNF := dCongSucc (dCongPair (.axRefl (numeral 3)) hCF)
    have hImpN := dCongSucc (dCongPair (.axRefl (numeral 4)) (dCongPair hNF hNA))
    have hImpAF := dCongSucc (dCongPair (.axRefl (numeral 4)) (dCongPair hCA hCF))
    exact dEqTrans h (dCongApp mkMPComb (dCongPair
      (dCongPair hP (dCongApp mkMPComb (dCongPair
        (dCongPair (dCongApp mkMPComb (dCongPair
          (dCongPair hN (dCongApp mkAxComb (dCongPair (.axRefl .zero) (dCongPair hNA hNF))))
          (dCongPair hNA hImpN)))
          (dCongApp mkAxComb (dCongPair (.axRefl (numeral 2)) (dCongPair hCA hCF))))
        (dCongPair hImpN hImpAF))))
      (dCongPair hCA hCF)))
  have hAxK : Deriv (.eq (.app thComb axK) (codeFormImpTerm nA (codeFormImpTerm nF nA))) := by
    have hAx := dAxK nA nF (.mp (dIsFormNeg cA) hA) (.mp (dIsFormNeg cF) hF)
    exact dEqTrans (.mp (dThMkAx _) (DerivCtx.negIntro
      (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv hAx)) .hyp0) (.succNeZero _)).toDeriv) hAx
  have hAxC : Deriv (.eq (.app thComb axC)
      (codeFormImpTerm (codeFormImpTerm nF nA) (codeFormImpTerm cA cF))) := by
    have hAx := dAxContra cA cF hA hF
    exact dEqTrans (.mp (dThMkAx _) (DerivCtx.negIntro
      (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv hAx)) .hyp0) (.succNeZero _)).toDeriv) hAx
  let Γ : List Formula := [.eq (.app thComb dNeg) nA, .eq (.app thComb dPos) cA]
  have hd1 : DerivCtx Γ (.eq (.app thComb d1) (codeFormImpTerm nF nA)) :=
    .mp (.mp (.mp (.ofDeriv (dThMkMP dNeg axK nA _)) (.succNeZero _)) .hyp0) (.ofDeriv hAxK)
  have hd2 : DerivCtx Γ (.eq (.app thComb d2) (codeFormImpTerm cA cF)) :=
    .mp (.mp (.mp (.ofDeriv (dThMkMP d1 axC (codeFormImpTerm nF nA) _)) (.succNeZero _)) hd1)
      (.ofDeriv hAxC)
  exact (DerivCtx.eqTrans (DerivCtx.congApp thComb (.ofDeriv hAbs))
    (.mp (.mp (.mp (.ofDeriv (dThMkMP dPos d2 cA cF))
      (.ofDeriv hNe)) .hyp1) hd2)).deduct.deduct.toDeriv

private def GCombBody : Term :=
  let w := Term.var 0
  let w0 := Term.app (firstNonZeroComb gStar) w
  let r0 := Term.app outComb w0
  let fuel := Term.app addComb (.pair (.app (fuelMuComb gStar) w0)
    (.succ (.app (fuelComb gStar) w0)))
  let cL := Term.app numComb (numeral LStar)
  let cR := Term.app numComb r0
  let cFuel := Term.app numComb fuel
  let cf := numeral (codeFun ckUnivComb)
  let pLR := Term.pair (numeral LStar) r0
  let arg := Term.pair pLR fuel
  let tLR := codeTermPairTerm cL cR
  let tArg := codeTermPairTerm tLR cFuel
  let tMid := codeTermPairTerm (.app numComb pLR) cFuel
  let tNumArg := Term.app numComb arg
  -- Negative proof: substitute `x₁ := num fuel` into `w0`
  let dNeg := Term.app mkSubstComb (.pair w0
    (.pair (kolmGtCodeTerm (numeral LStar) r0) (.pair (numeral 1) cFuel)))
  -- Positive proof: bridge `tArg = num arg`, apply `ckUnivComb`, chain with `D_{ckUnivComb}`
  let dP1 := Term.app pairNumBuilder pLR
  let dBridge1 := Term.app mkCongPairComb (.pair (.pair dP1 (.app mkReflComb cFuel))
    (.pair (.pair tLR (.app numComb pLR)) (.pair cFuel cFuel)))
  let dP2 := Term.app pairNumBuilder arg
  let dBridge := Term.app mkTransComb (.pair (.pair dBridge1 dP2) (.pair tArg (.pair tMid tNumArg)))
  let dAppCong := Term.app mkCongAppComb (.pair dBridge (.pair cf (.pair tArg tNumArg)))
  let dSigma := Term.app (derivBuilder ckUnivComb) arg
  let dPos := Term.app mkTransComb (.pair (.pair dAppCong dSigma)
    (.pair (codeTermAppTerm cf tArg) (.pair (codeTermAppTerm cf tNumArg) codeTermZeroTerm)))
  let cEq := kolmEqSubstCodeTerm (numeral LStar) r0 cFuel
  Term.app mkExFalsoComb (.pair (.pair dPos dNeg) (.pair cEq (numeral (codeFormula falseFormula))))

/-- Honest object-level Chaitin proof-transformer `G ∈ Fun_1` (`arXiv:2606.12462`, §3 & §7.4):
built by bracket abstraction, mapping any proof code `w` of `K(out(w)) > LStar` to a proof code
of `O = s O`. -/
public def GComb : Fun := abstract GCombBody

/-- Internalised Chaitin first incompleteness theorem `(C)` (`arXiv:2606.12462`, §7.4 eq. (C)):
for EVERY term `w`, with NO consistency premise,
`T ⊢ (thComb w = code (K(out(w)) > LStar)) ⊃ (thComb (GComb · w) = code (O = s O))`. -/
public def chaitin_internal_deriv (w : Term) :
    Deriv (.imp (.eq (.app thComb w) (kolmGtCodeTerm (numeral LStar) (.app outComb w)))
      (.eq (.app thComb (.app GComb w)) (numeral (codeFormula falseFormula)))) := by
  let w0 := Term.app (firstNonZeroComb gStar) w
  let r0 := Term.app outComb w0
  let fuel := Term.app addComb (.pair (.app (fuelMuComb gStar) w0)
    (.succ (.app (fuelComb gStar) w0)))
  let cL := Term.app numComb (numeral LStar)
  let cR := Term.app numComb r0
  let cFuel := Term.app numComb fuel
  let cf := numeral (codeFun ckUnivComb)
  let pLR := Term.pair (numeral LStar) r0
  let arg := Term.pair pLR fuel
  let tLR := codeTermPairTerm cL cR
  let tArg := codeTermPairTerm tLR cFuel
  let tMid := codeTermPairTerm (.app numComb pLR) cFuel
  let tNumArg := Term.app numComb arg
  let dNeg := Term.app mkSubstComb (.pair w0
    (.pair (kolmGtCodeTerm (numeral LStar) r0) (.pair (numeral 1) cFuel)))
  let dP1 := Term.app pairNumBuilder pLR
  let dBridge1 := Term.app mkCongPairComb (.pair (.pair dP1 (.app mkReflComb cFuel))
    (.pair (.pair tLR (.app numComb pLR)) (.pair cFuel cFuel)))
  let dP2 := Term.app pairNumBuilder arg
  let dBridge := Term.app mkTransComb (.pair (.pair dBridge1 dP2) (.pair tArg (.pair tMid tNumArg)))
  let dAppCong := Term.app mkCongAppComb (.pair dBridge (.pair cf (.pair tArg tNumArg)))
  let dSigma := Term.app (derivBuilder ckUnivComb) arg
  let dPos := Term.app mkTransComb (.pair (.pair dAppCong dSigma)
    (.pair (codeTermAppTerm cf tArg) (.pair (codeTermAppTerm cf tNumArg) codeTermZeroTerm)))
  let cEq := kolmEqSubstCodeTerm (numeral LStar) r0 cFuel
  have hOnly : GCombBody.onlyVar0 = true := by
    simp only [GCombBody, kolmGtCodeTerm, kolmEqSubstCodeTerm, codeFormNegTerm_onlyVar0,
      codeFormEqTerm_onlyVar0, codeTermAppTerm_onlyVar0, codeTermPairTerm_onlyVar0,
        codeTermVarTerm_onlyVar0, codeTermZeroTerm_onlyVar0, Term.onlyVar0_var, Term.onlyVar0_succ,
          Term.onlyVar0_pair, Term.onlyVar0_app, numeral_onlyVar0]; rfl
  have hAbs : Deriv (.eq (.app GComb w)
      (.app mkExFalsoComb (.pair (.pair dPos dNeg)
        (.pair cEq (numeral (codeFormula falseFormula)))))) := by
    have h := dAbstract GCombBody hOnly w
    simpa only [GComb, GCombBody, w0, r0, fuel, cL, cR, cFuel, cf, pLR, arg, tLR, tArg, tMid,
      tNumArg, dNeg, dP1, dBridge1, dP2, dBridge, dAppCong, dSigma, dPos, cEq, kolmGtCodeTerm,
        kolmEqSubstCodeTerm, codeFormNegTerm_subst, codeFormEqTerm_subst, codeTermAppTerm_subst,
          codeTermPairTerm_subst, codeTermVarTerm_subst, codeTermZeroTerm_subst, tagTerm_subst,
            Term.subst_zero, Term.subst_var, Term.subst_succ, Term.subst_pair, Term.subst_app,
              ↓reduceIte, eval_numeral_subst] using h
  -- Well-formedness proofs (all unconditional!)
  have hIsF := dIsFunCode ckUnivComb
  have hIsL := dIsTermNum (numeral LStar)
  have hIsR := dIsTermNum r0
  have hIsFuel := dIsTermNum fuel
  have hIsPLR := dIsTermNum pLR
  have hIsTLR := Deriv.mp (Deriv.mp (dIsTermPair cL cR) hIsL) hIsR
  have hIsTArg := Deriv.mp (Deriv.mp (dIsTermPair tLR cFuel) hIsTLR) hIsFuel
  have hIsTMid := Deriv.mp (Deriv.mp (dIsTermPair _ cFuel) hIsPLR) hIsFuel
  have hIsTNumArg := dIsTermNum arg
  have hIsApp1 := Deriv.mp (Deriv.mp (dIsTermApp cf tArg) hIsF) hIsTArg
  have hIsApp2 := Deriv.mp (Deriv.mp (dIsTermApp cf tNumArg) hIsF) hIsTNumArg
  have hIsCEq := Deriv.mp (Deriv.mp (dIsFormEq _ _) hIsApp1) dIsTermZero
  have hIsFalse : Deriv (.eq (.app isFormulaComb (numeral (codeFormula falseFormula))) .zero) :=
    dEqTrans (evalFun_numeral isFormulaComb (codeFormula falseFormula))
      (by rw [evalFun_isFormulaComb_codeFormula falseFormula]; exact .axRefl .zero)
  -- Assume `thComb w = kolmGtCodeTerm (numeral LStar) (outComb w)`
  let Γ : List Formula := [.eq (.app thComb w) (kolmGtCodeTerm (numeral LStar) (.app outComb w))]
  have hgW : DerivCtx Γ (.eq (.app gStar w) (.succ (.app outComb w))) :=
    .mp (.ofDeriv (dGStarHit w)) .hyp0
  have hgWNe : DerivCtx Γ (.neg (.eq (.app gStar w) .zero)) :=
    DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm hgW.shift) .hyp0) (.succNeZero _)
  have hgW0Ne : DerivCtx Γ (.neg (.eq (.app gStar w0) .zero)) :=
    .mp (.ofDeriv (dFirstNonZeroHit gStar w)) hgWNe
  have hSound0 := DerivCtx.mp (.ofDeriv (dGStarSound w0)) hgW0Ne
  have hThW0 : DerivCtx Γ (.eq (.app thComb w0) (kolmGtCodeTerm (numeral LStar) r0)) :=
    DerivCtx.conjLeft hSound0
  have hgW0 : DerivCtx Γ (.eq (.app gStar w0) (.succ r0)) := DerivCtx.conjRight hSound0
  -- 1. Negative leg: `thComb dNeg = codeFormNegTerm cEq`
  have hdNeg : DerivCtx Γ (.eq (.app thComb dNeg) (codeFormNegTerm cEq)) :=
    DerivCtx.eqTrans
      (.mp (.mp (.mp (.ofDeriv
        (dThMkSubst w0 (kolmGtCodeTerm (numeral LStar) r0) (numeral 1) cFuel))
        (.succNeZero _)) hThW0) (.ofDeriv hIsFuel))
      (.ofDeriv (dSubstFormKolmGt (numeral LStar) r0 cFuel))
  -- 2. Positive leg: `evalUComb ⟨pStar, fuel⟩ = s r0`, hence `ckUnivComb arg = O`, hence `thComb
  -- dPos = cEq`
  have hEvalU : DerivCtx Γ (.eq (.app evalUComb (.pair (numeral pStar) fuel)) (.succ r0)) :=
    DerivCtx.eqTrans (.mp (.ofDeriv (dEvalUFirstHitComplete gStar w)) hgWNe) hgW0
  have hpLtPow : Deriv (.eq (.app subComb (.pair (.succ (numeral pStar))
      (.app pow3Comb (.succ (numeral LStar))))) .zero) :=
    dEqTrans (dCongApp subComb (dCongPair (.axRefl _) (dPow3Numeral (LStar + 1))))
      (dLeNumeral pStar_lt_NStar)
  have hCK0 : DerivCtx Γ (.eq (.app ckUnivComb arg) .zero) :=
    .mp (.mp (.ofDeriv (dCKUnivIntro (numeral LStar) (numeral pStar) r0 fuel))
      (.ofDeriv hpLtPow)) hEvalU
  have hdSigma : DerivCtx Γ (.eq (.app thComb dSigma)
      (codeFormEqTerm (codeTermAppTerm cf tNumArg) codeTermZeroTerm)) :=
    .mp (.ofDeriv (dSigma1Complete ckUnivComb arg)) hCK0
  have hdBridge1 : Deriv (.eq (.app thComb dBridge1) (codeFormEqTerm tArg tMid)) :=
    .mp (.mp (dThMkCongPair dP1 (.app mkReflComb cFuel) tLR (.app numComb pLR) cFuel cFuel
      hIsTLR hIsPLR hIsFuel hIsFuel) (dPairNumBuilder (numeral LStar) r0)) (dThMkRefl cFuel hIsFuel)
  have hdBridge : Deriv (.eq (.app thComb dBridge) (codeFormEqTerm tArg tNumArg)) :=
    .mp (.mp (dThMkTrans dBridge1 dP2 tArg tMid tNumArg hIsTArg hIsTMid hIsTNumArg) hdBridge1)
      (dPairNumBuilder pLR fuel)
  have hdAppCong : Deriv (.eq (.app thComb dAppCong)
      (codeFormEqTerm (codeTermAppTerm cf tArg) (codeTermAppTerm cf tNumArg))) :=
    .mp (dThMkCongApp dBridge cf tArg tNumArg hIsF hIsTArg hIsTNumArg) hdBridge
  have hdPos : DerivCtx Γ (.eq (.app thComb dPos) cEq) :=
    .mp (.mp (.ofDeriv (dThMkTrans dAppCong dSigma _ _ _ hIsApp1 hIsApp2 dIsTermZero))
      (.ofDeriv hdAppCong)) hdSigma
  -- 3. Combine positive and negative legs via `mkExFalsoComb`
  exact (DerivCtx.eqTrans (DerivCtx.congApp thComb (.ofDeriv hAbs))
    (.mp (.mp (.ofDeriv (dThMkExFalso dPos dNeg cEq (numeral (codeFormula falseFormula))
      (.axSuccNeZero _) hIsCEq hIsFalse)) hdPos) hdNeg)).deduct.toDeriv

/-- Internalised Chaitin theorem `(C)` as a `Thm` judgement (`arXiv:2606.12462`, §7.4 eq. (C)). -/
public theorem chaitin_internal (w : Term) :
    Thm (.imp (.eq (.app thComb w) (kolmGtCodeTerm (numeral LStar) (.app outComb w)))
      (.eq (.app thComb (.app GComb w)) (numeral (codeFormula falseFormula)))) :=
  ⟨chaitin_internal_deriv w⟩

/-- Numeral specialization of `(C)` for Step 5 of the sorites descent (`arXiv:2606.12462`, §8.2):
`T ⊢ (thComb w = code (K(r) > LStar)) ⊃ (thComb (GComb · w) = code (O = s O))`. -/
public def chaitin_internal_numeral (r : Nat) (w : Term) :
    Deriv (.imp (.eq (.app thComb w) (numeral (codeFormula (kolmGtFormula LStar r))))
      (.eq (.app thComb (.app GComb w)) (numeral (codeFormula falseFormula)))) := by
  let Γ : List Formula := [.eq (.app thComb w) (numeral (codeFormula (kolmGtFormula LStar r)))]
  have hEqCode : DerivCtx Γ (.eq (.app thComb w) (kolmGtCodeTerm (numeral LStar) (numeral r))) :=
    DerivCtx.eqTrans .hyp0 (DerivCtx.eqSymm (.ofDeriv (dKolmGtCodeNumeral LStar r)))
  have hOut : DerivCtx Γ (.eq (.app outComb w) (numeral r)) :=
    .mp (.ofDeriv (dOutOfKolmCode (numeral LStar) (numeral r) w)) hEqCode
  have hAnt : DerivCtx Γ (.eq (.app thComb w) (kolmGtCodeTerm (numeral LStar) (.app outComb w))) :=
    DerivCtx.eqTrans hEqCode (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _)
      (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _) (DerivCtx.congPair
        (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _) (DerivCtx.congPair (.eqRefl _)
          (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _) (DerivCtx.congPair
            (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _) (DerivCtx.congPair (.eqRefl _)
              (DerivCtx.congApp numComb (DerivCtx.eqSymm hOut))))) (.eqRefl _)))))))
                (.eqRefl _))))))
  exact (DerivCtx.mp (.ofDeriv (chaitin_internal_deriv w)) hAnt).deduct.toDeriv

/-- Computational proof-transformer reading of Chaitin's theorem (`arXiv:2606.12462`, Section 3):
`th(x) = code(K(r) > LStar) → th(G(x)) = code(O = s O)`. -/
public theorem chaitin_proof_transformer (r x : Nat)
    (h : evalFun thComb x = codeFormula (kolmGtFormula LStar r)) :
    evalFun thComb (evalFun GComb x) = codeFormula falseFormula := by
  have hs := (chaitin_internal_numeral r (numeral x)).sound (fun _ ↦ 0)
  simp only [evalForm_imp, evalForm_eq, evalTerm_app, evalTerm_numeral] at hs
  exact hs h

/-- Kikuchi's form of Chaitin's first incompleteness theorem (`arXiv:2606.12462`, Remark 7.1):
if `T` proves `Con_T`, then `T` does not prove `K(r) > LStar` for any `r` (in fact `T` is
consistent in the standard model, so `K(r) > LStar` is unconditionally unprovable in `T`). -/
public theorem chaitin_unprovable (r : Nat) : ¬ Thm (kolmGtFormula LStar r) := by
  rintro ⟨d⟩
  have h1 : evalFun thComb (compileDeriv d) = codeFormula (kolmGtFormula LStar r) :=
    evalFun_thComb_compileDeriv d
  have h2 : evalFun thComb (evalFun GComb (compileDeriv d)) = codeFormula falseFormula :=
    chaitin_proof_transformer r (compileDeriv d) h1
  exact T_consistent (thComb_sound (evalFun GComb (compileDeriv d)) falseFormula h2)

/-- Direct internalised Kikuchi corollary from `Con_T` (`arXiv:2606.12462`, Remark 7.1):
given `dCon : Deriv conFormula` and `d : Deriv (kolmGtFormula LStar r)`, yields `Deriv falseFormula`
purely inside `T`. -/
public def chaitin_refute_of_con (dCon : Deriv conFormula) (r : Nat)
    (d : Deriv (kolmGtFormula LStar r)) : Deriv falseFormula := by
  have hConInst : Deriv (.neg (.eq (.app thComb (.app GComb (numeral (compileDeriv d))))
      (numeral (codeFormula falseFormula)))) := by
    have h := dCon.subst 0 (.app GComb (numeral (compileDeriv d)))
    simpa only [conFormula_subst] using h
  exact (DerivCtx.exFalso falseFormula (.ofDeriv hConInst)
    (.ofDeriv (.mp (chaitin_internal_numeral r (numeral (compileDeriv d))) (dThDeriv d)))).toDeriv

end

end Papers.arxiv_2606_12462
