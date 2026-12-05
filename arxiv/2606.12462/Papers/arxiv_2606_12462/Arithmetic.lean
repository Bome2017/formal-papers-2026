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

public import Papers.arxiv_2606_12462.Deduction

/-!
# PRA Arithmetic Combinators, Numeral Completeness, Iteration, and List Membership

Builds primitive recursive arithmetic combinators and their provable laws inside Guard's Basic
Recursive Arithmetic `T` (`arXiv:2606.12462`, Sections 6–7).

## Main definitions

- `predComb`, `addComb`, `subComb`, `ifZeroComb`, `eq0Comb`, `mulComb`, `doubleComb`,
  `pow3Comb`, `constBinComb`, `div3Comb`, `mod3Comb`, `iterComb`, `headComb`, `tailComb`,
  `memComb`

## Main results

- `dLeAddSub`, `dLeAntisymm`, `dLeTrans`, `dEq0True`, `dEq0False`, `dAddLePair`
- `evalFun_numeral`, `dNumeralNe`, `astSize_constBinComb_le`
- `dIterAdd`, `dIterFixed`, `dMemHead`, `dMemTail`, `evalFun_memComb_eq_zero_iff`
-/

public section

namespace Papers.arxiv_2606_12462

/-! ### Section 3: Core Arithmetic Combinators and `T`-Laws -/

/-- Unary predecessor combinator `pred : Fun` (`0 ↦ 0`, `n + 1 ↦ n`). -/
public def predComb : Fun := abstract (.app pred2Comb (.pair .zero (.var 0)))

/-- `predComb · O = O` in `T`. -/
public def dPredZero : Deriv (.eq (.app predComb .zero) .zero) :=
  dEqTrans (dAbstract _ rfl .zero) (dPred2Zero .zero)

/-- `predComb · s(t) = t` in `T`. -/
public def dPredSucc (t : Term) : Deriv (.eq (.app predComb (.succ t)) t) :=
  dEqTrans (dAbstract _ rfl (.succ t)) (dPred2Succ .zero t)

/-- Evaluation of `predComb` is `Nat.pred`. -/
@[simp]
public theorem evalFun_predComb (n : Nat) : evalFun predComb n = n - 1 := by
  cases n with
  | zero => simpa only [evalForm_eq, evalTerm_app, evalTerm_zero] using dPredZero.sound (fun _ ↦ 0)
  | succ k =>
    simpa only [evalForm_eq, evalTerm_app, evalTerm_succ, evalTerm_numeral,
      Nat.add_sub_cancel] using (dPredSucc (numeral k)).sound (fun _ ↦ 0)

/-- Zero-or-successor lemma using `predComb`: `t ≠ O ⊃ t = s(predComb · t)`. -/
public def dZeroOrSuccPred (t : Term) :
    Deriv (.imp (.neg (.eq t .zero)) (.eq t (.succ (.app predComb t)))) :=
  (DerivCtx.eqTrans (.mp (.ofDeriv (dZeroOrSucc t)) .hyp0)
    (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dAbstract _ rfl t))))).deduct.toDeriv

/-- Binary addition combinator `addComb · ⟨x, y⟩ = x + y`. -/
public def addComb : Fun := .prec idComb (.comp .succ (.comp .right .right))

/-- `addComb ⟨x, O⟩ = x` in `T`. -/
public def dAddZero (x : Term) : Deriv (.eq (.app addComb (.pair x .zero)) x) :=
  dEqTrans (.axPrecZero idComb _ x) (dIdComb x)

/-- `addComb ⟨x, s(y)⟩ = s(addComb ⟨x, y⟩)` in `T`. -/
public def dAddSucc (x y : Term) :
    Deriv (.eq (.app addComb (.pair x (.succ y))) (.succ (.app addComb (.pair x y)))) :=
  dEqTrans3 (.axPrecSucc idComb _ x y)
    (dEqTrans (.axComp .succ _ _) (.axSucc _))
    (dCongSucc (dEqTrans (.axComp .right .right _)
      (dEqTrans (dCongApp .right (.axRightPair x _)) (.axRightPair y _))))

/-- `addComb ⟨O, y⟩ = y` in `T`. -/
public def dZeroAdd (y : Term) : Deriv (.eq (.app addComb (.pair .zero y)) y) := by
  let A : Formula := .eq (.app addComb (.pair .zero (.var 0))) (.var 0)
  have hInd : Deriv A :=
    dInd 0 (dAddZero .zero)
      (DerivCtx.eqTrans (.ofDeriv (dAddSucc .zero (.var 0))) (DerivCtx.congSucc .hyp0))
  exact hInd.substEq 0 y (by rfl)

/-- `addComb ⟨s(x), y⟩ = s(addComb ⟨x, y⟩)` in `T`. -/
public def dSuccAdd (x y : Term) :
    Deriv (.eq (.app addComb (.pair (.succ x) y)) (.succ (.app addComb (.pair x y)))) := by
  let A : Formula :=
    .eq (.app addComb (.pair (.succ (.var 1)) (.var 0)))
      (.succ (.app addComb (.pair (.var 1) (.var 0))))
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · exact dEqTrans (dAddZero (.succ (.var 1))) (dCongSucc (dEqSymm (dAddZero (.var 1))))
    · exact DerivCtx.eqTrans3 (.ofDeriv (dAddSucc (.succ (.var 1)) (.var 0)))
        (DerivCtx.congSucc .hyp0)
        (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dAddSucc (.var 1) (.var 0)))))
  exact hInd.subst2 y x

/-- Addition associativity in `T`. -/
public def dAddAssoc (x y z : Term) :
    Deriv (.eq (.app addComb (.pair (.app addComb (.pair x y)) z))
      (.app addComb (.pair x (.app addComb (.pair y z))))) := by
  let A : Formula :=
    .eq (.app addComb (.pair (.app addComb (.pair (.var 1) (.var 2))) (.var 0)))
      (.app addComb (.pair (.var 1) (.app addComb (.pair (.var 2) (.var 0)))))
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · exact dEqTrans (dAddZero _) (dCongApp addComb (dCongPair (.axRefl _) (dEqSymm (dAddZero _))))
    · exact DerivCtx.eqTrans3 (.ofDeriv (dAddSucc _ (.var 0)))
        (DerivCtx.congSucc .hyp0)
        (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv (dAddSucc (.var 1) _)))
          (DerivCtx.congApp addComb (DerivCtx.congPair (.eqRefl _)
            (DerivCtx.eqSymm (.ofDeriv (dAddSucc (.var 2) (.var 0)))))))
  exact hInd.subst3 z x y

/-- Addition commutativity in `T`. -/
public def dAddComm (x y : Term) :
    Deriv (.eq (.app addComb (.pair x y)) (.app addComb (.pair y x))) := by
  let A : Formula :=
    .eq (.app addComb (.pair (.var 1) (.var 0))) (.app addComb (.pair (.var 0) (.var 1)))
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · exact dEqTrans (dAddZero (.var 1)) (dEqSymm (dZeroAdd (.var 1)))
    · exact DerivCtx.eqTrans3 (.ofDeriv (dAddSucc (.var 1) (.var 0)))
        (DerivCtx.congSucc .hyp0)
        (DerivCtx.eqSymm (.ofDeriv (dSuccAdd (.var 0) (.var 1))))
  exact hInd.subst2 y x

/-- If `x + y = O` then `y = O`, proved inside `T`. -/
public def dAddEqZeroRight (x y : Term) :
    Deriv (.imp (.eq (.app addComb (.pair x y)) .zero) (.eq y .zero)) := by
  refine (DerivCtx.casesZeroSucc y .hyp0 ?_).deduct.toDeriv
  · let Γ : List Formula :=
      [.eq y (.succ (.app pred2Comb (.pair .zero y))), .eq (.app addComb (.pair x y)) .zero]
    have hEq : DerivCtx Γ
        (.eq (.app addComb (.pair x (.succ (.app pred2Comb (.pair .zero y))))) .zero) :=
      DerivCtx.eqTrans
        (DerivCtx.congApp addComb (DerivCtx.congPair (.eqRefl x) (DerivCtx.eqSymm .hyp0))) .hyp1
    have hS : DerivCtx Γ
        (.eq (.succ (.app addComb (.pair x (.app pred2Comb (.pair .zero y))))) .zero) :=
      DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv (dAddSucc x _))) hEq
    exact DerivCtx.exFalso _ (.succNeZero _) hS

/-- If `x + y = O` then `x = O`, proved inside `T`. -/
public def dAddEqZeroLeft (x y : Term) :
    Deriv (.imp (.eq (.app addComb (.pair x y)) .zero) (.eq x .zero)) :=
  (DerivCtx.mp (.ofDeriv (dAddEqZeroRight y x))
    (DerivCtx.eqTrans (.ofDeriv (dAddComm y x)) .hyp0)).deduct.toDeriv

/-- Evaluation of `addComb` is `Nat.add`. -/
@[simp]
public theorem evalFun_addComb (a b : Nat) : evalFun addComb (cantorPair a b) = a + b := by
  induction b with
  | zero =>
    simpa only [evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_numeral, evalTerm_zero,
      Nat.add_zero] using (dAddZero (numeral a)).sound (fun _ ↦ 0)
  | succ b ih =>
    have h := (dAddSucc (numeral a) (numeral b)).sound (fun _ ↦ 0)
    simp only [evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_numeral, evalTerm_succ] at h
    omega

/-- Truncated subtraction combinator `subComb · ⟨x, y⟩ = x - y`. -/
public def subComb : Fun := .prec idComb (.comp predComb (.comp .right .right))

/-- `subComb ⟨x, O⟩ = x` in `T`. -/
public def dSubZero (x : Term) : Deriv (.eq (.app subComb (.pair x .zero)) x) :=
  dEqTrans (.axPrecZero idComb _ x) (dIdComb x)

/-- `subComb ⟨x, s(y)⟩ = pred(subComb ⟨x, y⟩)` in `T`. -/
public def dSubSucc (x y : Term) :
    Deriv (.eq (.app subComb (.pair x (.succ y))) (.app predComb (.app subComb (.pair x y)))) :=
  dEqTrans3 (.axPrecSucc idComb _ x y)
    (.axComp predComb _ _)
    (dCongApp predComb (dEqTrans (.axComp .right .right _)
      (dEqTrans (dCongApp .right (.axRightPair x _)) (.axRightPair y _))))

/-- `subComb ⟨O, y⟩ = O` in `T`. -/
public def dZeroSub (y : Term) : Deriv (.eq (.app subComb (.pair .zero y)) .zero) := by
  let A : Formula := .eq (.app subComb (.pair .zero (.var 0))) .zero
  have hInd : Deriv A :=
    dInd 0 (dSubZero .zero)
      (DerivCtx.eqTrans3 (.ofDeriv (dSubSucc .zero (.var 0)))
        (DerivCtx.congApp predComb .hyp0) (.ofDeriv dPredZero))
  exact hInd.substEq 0 y (by rfl)

/-- `subComb ⟨s(x), s(y)⟩ = subComb ⟨x, y⟩` in `T`. -/
public def dSuccSubSucc (x y : Term) :
    Deriv (.eq (.app subComb (.pair (.succ x) (.succ y))) (.app subComb (.pair x y))) := by
  let A : Formula :=
    .eq (.app subComb (.pair (.succ (.var 1)) (.succ (.var 0))))
      (.app subComb (.pair (.var 1) (.var 0)))
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · exact dEqTrans3 (dSubSucc (.succ (.var 1)) .zero)
        (dCongApp predComb (dSubZero (.succ (.var 1))))
        (dEqTrans (dPredSucc (.var 1)) (dEqSymm (dSubZero (.var 1))))
    · exact DerivCtx.eqTrans3 (.ofDeriv (dSubSucc (.succ (.var 1)) (.succ (.var 0))))
        (DerivCtx.congApp predComb .hyp0)
        (DerivCtx.eqSymm (.ofDeriv (dSubSucc (.var 1) (.var 0))))
  exact hInd.subst2 y x

/-- `subComb ⟨x, x⟩ = O` in `T`. -/
public def dSubSelf (x : Term) : Deriv (.eq (.app subComb (.pair x x)) .zero) := by
  let A : Formula := .eq (.app subComb (.pair (.var 0) (.var 0))) .zero
  have hInd : Deriv A :=
    dInd 0 (dSubZero .zero)
      (DerivCtx.eqTrans (.ofDeriv (dSuccSubSucc (.var 0) (.var 0))) .hyp0)
  exact hInd.substEq 0 x (by rfl)

/-- `(x + z) - x = z` inside `T`. -/
public def dSubAddCancel (x z : Term) :
    Deriv (.eq (.app subComb (.pair (.app addComb (.pair x z)) x)) z) := by
  let A : Formula :=
    .eq (.app subComb (.pair (.app addComb (.pair (.var 0) (.var 1))) (.var 0))) (.var 1)
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · exact dEqTrans (dSubZero _) (dZeroAdd (.var 1))
    · exact DerivCtx.eqTrans3
        (DerivCtx.congApp subComb (DerivCtx.congPair (.ofDeriv (dSuccAdd (.var 0) (.var 1)))
          (.eqRefl _)))
        (.ofDeriv (dSuccSubSucc (.app addComb (.pair (.var 0) (.var 1))) (.var 0)))
        .hyp0
  exact hInd.subst2 x z

/-- `x - (x + z) = O` inside `T`. -/
public def dSubLeAdd (x z : Term) :
    Deriv (.eq (.app subComb (.pair x (.app addComb (.pair x z)))) .zero) := by
  let A : Formula :=
    .eq (.app subComb (.pair (.var 0) (.app addComb (.pair (.var 0) (.var 1))))) .zero
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · exact dZeroSub _
    · exact DerivCtx.eqTrans3
        (DerivCtx.congApp subComb (DerivCtx.congPair (.eqRefl _)
          (.ofDeriv (dSuccAdd (.var 0) (.var 1)))))
        (.ofDeriv (dSuccSubSucc (.var 0) (.app addComb (.pair (.var 0) (.var 1)))))
        .hyp0
  exact hInd.subst2 x z

/-- Symmetric order trichotomy in `T`:
`(x - y = O ⊃ x + (y - x) = y) ∧ (x - y ≠ O ⊃ y + (x - y) = x)`. -/
public def dSubTrichotomy (x y : Term) :
    Deriv (Formula.conj
      (.imp (.eq (.app subComb (.pair x y)) .zero)
        (.eq (.app addComb (.pair x (.app subComb (.pair y x)))) y))
      (.imp (.neg (.eq (.app subComb (.pair x y)) .zero))
        (.eq (.app addComb (.pair y (.app subComb (.pair x y)))) x))) := by
  let xV := Term.var 1
  let yV := Term.var 0
  let A : Formula :=
    Formula.conj
      (.imp (.eq (.app subComb (.pair xV yV)) .zero)
        (.eq (.app addComb (.pair xV (.app subComb (.pair yV xV)))) yV))
      (.imp (.neg (.eq (.app subComb (.pair xV yV)) .zero))
        (.eq (.app addComb (.pair yV (.app subComb (.pair xV yV)))) xV))
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · refine (DerivCtx.conjIntro ?_ ?_).toDeriv
      · have hx0 : DerivCtx [.eq (.app subComb (.pair xV .zero)) .zero] (.eq xV .zero) :=
          DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv (dSubZero xV))) .hyp0
        exact (DerivCtx.eqTrans
          (DerivCtx.congApp addComb (DerivCtx.congPair hx0 (.ofDeriv (dZeroSub xV))))
          (.ofDeriv (dAddZero .zero))).deduct
      · exact (DerivCtx.eqTrans
          (DerivCtx.congApp addComb (DerivCtx.congPair (.eqRefl .zero) (.ofDeriv (dSubZero xV))))
          (.ofDeriv (dZeroAdd xV))).deduct
    · -- Step `yV → s yV` with `xV` fixed:
      let ih1 : DerivCtx [A] (.imp (.eq (.app subComb (.pair xV yV)) .zero)
          (.eq (.app addComb (.pair xV (.app subComb (.pair yV xV)))) yV)) :=
        DerivCtx.conjLeft .hyp0
      let ih2 : DerivCtx [A] (.imp (.neg (.eq (.app subComb (.pair xV yV)) .zero))
          (.eq (.app addComb (.pair yV (.app subComb (.pair xV yV)))) xV)) :=
        DerivCtx.conjRight .hyp0
      refine DerivCtx.byCases (P := .eq (.app subComb (.pair xV yV)) .zero) ?_ ?_
      · let Γ1 := [.eq (.app subComb (.pair xV yV)) .zero, A]
        have hY : DerivCtx Γ1 (.eq (.app addComb (.pair xV (.app subComb (.pair yV xV)))) yV) :=
          .mp ih1.shift .hyp0
        have hSubSY : DerivCtx Γ1 (.eq (.app subComb (.pair xV (.succ yV))) .zero) :=
          DerivCtx.eqTrans3 (.ofDeriv (dSubSucc xV yV))
            (DerivCtx.congApp predComb .hyp0) (.ofDeriv dPredZero)
        have hSY : DerivCtx Γ1 (.eq (.succ yV)
            (.app addComb (.pair xV (.succ (.app subComb (.pair yV xV)))))) :=
          DerivCtx.eqTrans (DerivCtx.congSucc (DerivCtx.eqSymm hY))
            (DerivCtx.eqSymm (.ofDeriv (dAddSucc xV (.app subComb (.pair yV xV)))))
        have hSubSYX : DerivCtx Γ1 (.eq (.app subComb (.pair (.succ yV) xV))
            (.succ (.app subComb (.pair yV xV)))) :=
          DerivCtx.eqTrans
            (DerivCtx.congApp subComb (DerivCtx.congPair hSY (.eqRefl xV)))
            (.ofDeriv (dSubAddCancel xV (.succ (.app subComb (.pair yV xV)))))
        have hRes1 : DerivCtx Γ1 (.eq (.app addComb (.pair xV (.app subComb (.pair (.succ yV) xV))))
            (.succ yV)) :=
          DerivCtx.eqTrans
            (DerivCtx.congApp addComb (DerivCtx.congPair (.eqRefl xV) hSubSYX))
            (DerivCtx.eqSymm hSY)
        exact DerivCtx.conjIntro
          hRes1.shift.deduct
          (DerivCtx.exFalso _ .hyp0 hSubSY.shift).deduct
      · let Γ2 := [.neg (.eq (.app subComb (.pair xV yV)) .zero), A]
        have hX : DerivCtx Γ2 (.eq (.app addComb (.pair yV (.app subComb (.pair xV yV)))) xV) :=
          .mp ih2.shift .hyp0
        have hPredEq : DerivCtx Γ2
            (.eq (.app subComb (.pair xV yV)) (.succ (.app subComb (.pair xV (.succ yV))))) :=
          DerivCtx.eqTrans (.mp (.ofDeriv (dZeroOrSuccPred (.app subComb (.pair xV yV)))) .hyp0)
            (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dSubSucc xV yV))))
        have hX2 : DerivCtx Γ2
            (.eq (.app addComb (.pair (.succ yV) (.app subComb (.pair xV (.succ yV))))) xV) :=
          DerivCtx.eqTrans4
            (.ofDeriv (dSuccAdd yV (.app subComb (.pair xV (.succ yV)))))
            (DerivCtx.eqSymm (.ofDeriv (dAddSucc yV (.app subComb (.pair xV (.succ yV))))))
            (DerivCtx.congApp addComb (DerivCtx.congPair (.eqRefl yV) (DerivCtx.eqSymm hPredEq)))
            hX
        refine DerivCtx.conjIntro ?_ hX2.shift.deduct
        · let Γ2a := .eq (.app subComb (.pair xV (.succ yV))) .zero :: Γ2
          have hEqSY : DerivCtx Γ2a (.eq (.succ yV) xV) :=
            DerivCtx.eqTrans3 (DerivCtx.eqSymm (.ofDeriv (dAddZero (.succ yV))))
              (DerivCtx.congApp addComb (DerivCtx.congPair (.eqRefl _) (DerivCtx.eqSymm .hyp0)))
              hX2.shift
          have hSub0 : DerivCtx Γ2a (.eq (.app subComb (.pair (.succ yV) xV)) .zero) :=
            DerivCtx.eqTrans
              (DerivCtx.congApp subComb (DerivCtx.congPair hEqSY (.eqRefl xV)))
              (.ofDeriv (dSubSelf xV))
          exact (DerivCtx.eqTrans3
            (DerivCtx.congApp addComb (DerivCtx.congPair (.eqRefl xV) hSub0))
            (.ofDeriv (dAddZero xV)) (DerivCtx.eqSymm hEqSY)).deduct
  exact hInd.subst2 y x

/-- `x - y = O ⊃ x + (y - x) = y` in `T`. -/
public def dLeAddSub (x y : Term) :
    Deriv (.imp (.eq (.app subComb (.pair x y)) .zero)
      (.eq (.app addComb (.pair x (.app subComb (.pair y x)))) y)) :=
  (DerivCtx.conjLeft (.ofDeriv (dSubTrichotomy x y))).toDeriv

/-- `x - y ≠ O ⊃ y + (x - y) = x` in `T`. -/
public def dGtAddSub (x y : Term) :
    Deriv (.imp (.neg (.eq (.app subComb (.pair x y)) .zero))
      (.eq (.app addComb (.pair y (.app subComb (.pair x y)))) x)) :=
  (DerivCtx.conjRight (.ofDeriv (dSubTrichotomy x y))).toDeriv

/-- Strict inequality from negated `≤`: `x - y ≠ O ⊃ s y ≤ x` in `T`. -/
public def dGtOfNotLe (x y : Term) :
    Deriv (.imp (.neg (.eq (.app subComb (.pair x y)) .zero))
      (.eq (.app subComb (.pair (.succ y) x)) .zero)) := by
  let Γ : List Formula := [.neg (.eq (.app subComb (.pair x y)) .zero)]
  let d : Term := .app predComb (.app subComb (.pair x y))
  have hSubS : DerivCtx Γ (.eq (.app subComb (.pair x y)) (.succ d)) :=
    .mp (.ofDeriv (dZeroOrSuccPred (.app subComb (.pair x y)))) .hyp0
  have hX : DerivCtx Γ (.eq x (.app addComb (.pair (.succ y) d))) :=
    DerivCtx.eqTrans4
      (DerivCtx.eqSymm (.mp (.ofDeriv (dGtAddSub x y)) .hyp0))
      (DerivCtx.congApp addComb (DerivCtx.congPair (.eqRefl y) hSubS))
      (.ofDeriv (dAddSucc y d))
      (DerivCtx.eqSymm (.ofDeriv (dSuccAdd y d)))
  exact (DerivCtx.eqTrans
    (DerivCtx.congApp subComb (DerivCtx.congPair (.eqRefl (.succ y)) hX))
    (.ofDeriv (dSubLeAdd (.succ y) d))).deduct.toDeriv

/-- Antisymmetry of `≤` (`x - y = O ⊃ y - x = O ⊃ x = y`) in `T`. -/
public def dLeAntisymm (x y : Term) :
    Deriv (.imp (.eq (.app subComb (.pair x y)) .zero)
      (.imp (.eq (.app subComb (.pair y x)) .zero) (.eq x y))) := by
  refine ((DerivCtx.eqTrans3
    (DerivCtx.eqSymm (.ofDeriv (dAddZero x)))
    (DerivCtx.congApp addComb (DerivCtx.congPair (.eqRefl x) (DerivCtx.eqSymm .hyp0)))
    (.mp (.ofDeriv (dLeAddSub x y)) .hyp1)).deduct).deduct.toDeriv

/-- Transitivity of `≤` (`x - y = O ⊃ y - z = O ⊃ x - z = O`) in `T`. -/
public def dLeTrans (x y z : Term) :
    Deriv (.imp (.eq (.app subComb (.pair x y)) .zero)
      (.imp (.eq (.app subComb (.pair y z)) .zero)
        (.eq (.app subComb (.pair x z)) .zero))) := by
  let Γ : List Formula :=
    [.eq (.app subComb (.pair y z)) .zero, .eq (.app subComb (.pair x y)) .zero]
  have hY : DerivCtx Γ (.eq (.app addComb (.pair x (.app subComb (.pair y x)))) y) :=
    .mp (.ofDeriv (dLeAddSub x y)) .hyp1
  have hZ : DerivCtx Γ (.eq (.app addComb (.pair y (.app subComb (.pair z y)))) z) :=
    .mp (.ofDeriv (dLeAddSub y z)) .hyp0
  have hZ2 : DerivCtx Γ (.eq z
      (.app addComb (.pair x (.app addComb (.pair (.app subComb (.pair y x))
        (.app subComb (.pair z y))))))) :=
    DerivCtx.eqTrans3 (DerivCtx.eqSymm hZ)
      (DerivCtx.congApp addComb (DerivCtx.congPair (DerivCtx.eqSymm hY) (.eqRefl _)))
      (.ofDeriv (dAddAssoc x _ _))
  exact (DerivCtx.eqTrans
    (DerivCtx.congApp subComb (DerivCtx.congPair (.eqRefl x) hZ2))
    (.ofDeriv (dSubLeAdd x _))).deduct.deduct.toDeriv

/-- `x ≤ y ⊃ x ≤ s y` inside `T`. -/
public def dLeSuccRight (x y : Term) :
    Deriv (.imp (.eq (.app subComb (.pair x y)) .zero)
      (.eq (.app subComb (.pair x (.succ y))) .zero)) :=
  (DerivCtx.eqTrans3 (.ofDeriv (dSubSucc x y))
    (DerivCtx.congApp predComb .hyp0) (.ofDeriv dPredZero)).deduct.toDeriv

/-- `s x ≤ y ⊃ x ≤ y` inside `T`. -/
public def dLeOfLt (x y : Term) :
    Deriv (.imp (.eq (.app subComb (.pair (.succ x) y)) .zero)
      (.eq (.app subComb (.pair x y)) .zero)) := by
  have h1 : Deriv (.eq (.app subComb (.pair x (.succ x))) .zero) :=
    .mp (dLeSuccRight x x) (dSubSelf x)
  exact (DerivCtx.mp (DerivCtx.mp (.ofDeriv (dLeTrans x (.succ x) y)) (.ofDeriv h1))
    .hyp0).deduct.toDeriv

/-- `x ≤ y ⊃ (x + z) ≤ (y + z)` in `T`. -/
public def dLeAddRight (x y z : Term) :
    Deriv (.imp (.eq (.app subComb (.pair x y)) .zero)
      (.eq (.app subComb (.pair (.app addComb (.pair x z)) (.app addComb (.pair y z)))) .zero))
        := by
  let Γ : List Formula := [.eq (.app subComb (.pair x y)) .zero]
  have hY : DerivCtx Γ (.eq (.app addComb (.pair x (.app subComb (.pair y x)))) y) :=
    .mp (.ofDeriv (dLeAddSub x y)) .hyp0
  have hYZ : DerivCtx Γ (.eq (.app addComb (.pair y z))
      (.app addComb (.pair (.app addComb (.pair x z)) (.app subComb (.pair y x))))) :=
    DerivCtx.eqTrans4
      (DerivCtx.congApp addComb (DerivCtx.congPair (DerivCtx.eqSymm hY) (.eqRefl z)))
      (.ofDeriv (dAddAssoc x _ z))
      (DerivCtx.congApp addComb (DerivCtx.congPair (.eqRefl x) (.ofDeriv (dAddComm _ z))))
      (DerivCtx.eqSymm (.ofDeriv (dAddAssoc x z _)))
  exact (DerivCtx.eqTrans
    (DerivCtx.congApp subComb (DerivCtx.congPair (.eqRefl _) hYZ))
    (.ofDeriv (dSubLeAdd _ _))).deduct.toDeriv

/-- `y ≤ z ⊃ (x + y) ≤ (x + z)` in `T`. -/
public def dLeAddLeft (x y z : Term) :
    Deriv (.imp (.eq (.app subComb (.pair y z)) .zero)
      (.eq (.app subComb (.pair (.app addComb (.pair x y)) (.app addComb (.pair x z)))) .zero)) :=
  (DerivCtx.eqTrans
    (DerivCtx.congApp subComb
      (DerivCtx.congPair (.ofDeriv (dAddComm x y)) (.ofDeriv (dAddComm x z))))
    (.mp (.ofDeriv (dLeAddRight y z x)) .hyp0)).deduct.toDeriv

/-- Evaluation of `subComb` is `Nat.sub`. -/
@[simp]
public theorem evalFun_subComb (a b : Nat) : evalFun subComb (cantorPair a b) = a - b := by
  induction b with
  | zero =>
    simpa only [evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_numeral, evalTerm_zero,
      Nat.sub_zero] using (dSubZero (numeral a)).sound (fun _ ↦ 0)
  | succ b ih =>
    have h := (dSubSucc (numeral a) (numeral b)).sound (fun _ ↦ 0)
    simp only [evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_numeral, evalTerm_succ,
      evalFun_predComb] at h
    omega

/-- Conditional combinator `ifZeroComb · ⟨⟨a, b⟩, c⟩ = if c = 0 then a else b`. -/
public def ifZeroComb : Fun := .prec .left (.comp .right .left)

/-- `ifZeroComb ⟨⟨a, b⟩, O⟩ = a` in `T`. -/
public def dIfZeroZero (a b : Term) :
    Deriv (.eq (.app ifZeroComb (.pair (.pair a b) .zero)) a) :=
  dEqTrans (.axPrecZero .left (.comp .right .left) (.pair a b)) (.axLeftPair a b)

/-- `ifZeroComb ⟨⟨a, b⟩, s c⟩ = b` in `T`. -/
public def dIfZeroSucc (a b c : Term) :
    Deriv (.eq (.app ifZeroComb (.pair (.pair a b) (.succ c))) b) :=
  dEqTrans4 (.axPrecSucc .left (.comp .right .left) (.pair a b) c)
    (.axComp .right .left _)
    (dCongApp .right (.axLeftPair (.pair a b) _))
    (.axRightPair a b)

/-- `c ≠ O ⊃ ifZeroComb ⟨⟨a, b⟩, c⟩ = b` in `T`. -/
public def dIfZeroNeZero (a b c : Term) :
    Deriv (.imp (.neg (.eq c .zero)) (.eq (.app ifZeroComb (.pair (.pair a b) c)) b)) :=
  (DerivCtx.eqTrans
    (DerivCtx.congApp ifZeroComb
      (DerivCtx.congPair (.eqRefl _) (.mp (.ofDeriv (dZeroOrSucc c)) .hyp0)))
    (.ofDeriv (dIfZeroSucc a b _))).deduct.toDeriv

/-- Evaluation of `ifZeroComb`. -/
@[simp]
public theorem evalFun_ifZeroComb (a b c : Nat) :
    evalFun ifZeroComb (cantorPair (cantorPair a b) c) = if c = 0 then a else b := by
  cases c with
  | zero =>
    simpa only [evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_numeral, evalTerm_zero,
      ↓reduceIte] using (dIfZeroZero (numeral a) (numeral b)).sound (fun _ ↦ 0)
  | succ k =>
    simpa only [evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_numeral, evalTerm_succ,
      Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte] using
      (dIfZeroSucc (numeral a) (numeral b) (numeral k)).sound (fun _ ↦ 0)

/-- Equality-test combinator `eq0Comb ⟨x, y⟩ = (x - y) + (y - x)` (`O` iff `x = y`). -/
public def eq0Comb : Fun :=
  abstract2 (.app addComb (.pair (.app subComb (.pair (.var 0) (.var 1)))
    (.app subComb (.pair (.var 1) (.var 0)))))

/-- `x = y ⊃ eq0Comb ⟨x, y⟩ = O` in `T`. -/
public def dEq0True (x y : Term) :
    Deriv (.imp (.eq x y) (.eq (.app eq0Comb (.pair x y)) .zero)) := by
  refine (DerivCtx.eqTrans4 (.ofDeriv (dAbstract2 _ rfl x y))
    (DerivCtx.congApp addComb (DerivCtx.congPair
      (DerivCtx.eqTrans (DerivCtx.congApp subComb (DerivCtx.congPair .hyp0 (.eqRefl y)))
        (.ofDeriv (dSubSelf y)))
      (DerivCtx.eqTrans (DerivCtx.congApp subComb (DerivCtx.congPair (.eqRefl y) .hyp0))
        (.ofDeriv (dSubSelf y)))))
    (.ofDeriv (dAddZero .zero)) (.eqRefl .zero)).deduct.toDeriv

/-- `eq0Comb ⟨x, y⟩ = O ⊃ x = y` in `T`. -/
public def dEq0False (x y : Term) :
    Deriv (.imp (.eq (.app eq0Comb (.pair x y)) .zero) (.eq x y)) := by
  have hUnf : DerivCtx [.eq (.app eq0Comb (.pair x y)) .zero]
      (.eq (.app addComb (.pair (.app subComb (.pair x y)) (.app subComb (.pair y x)))) .zero) :=
    DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv (dAbstract2 _ rfl x y))) .hyp0
  have h1 := DerivCtx.mp (.ofDeriv (dAddEqZeroLeft _ _)) hUnf
  have h2 := DerivCtx.mp (.ofDeriv (dAddEqZeroRight _ _)) hUnf
  exact (DerivCtx.mp (.mp (.ofDeriv (dLeAntisymm x y)) h1) h2).deduct.toDeriv

/-- Evaluation of `eq0Comb`. -/
@[simp]
public theorem evalFun_eq0Comb (a b : Nat) :
    evalFun eq0Comb (cantorPair a b) = (a - b) + (b - a) := by
  have h := (dAbstract2 (.app addComb (.pair (.app subComb (.pair (.var 0) (.var 1)))
    (.app subComb (.pair (.var 1) (.var 0))))) rfl (numeral a) (numeral b)).sound (fun _ ↦ 0)
  simpa only [eq0Comb, evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_numeral, Term.subst2_app,
    Term.subst2_pair, Term.subst2_var0, Term.subst2_var1, evalFun_addComb, evalFun_subComb] using h

/-- `left k + right k ≤ k` inside `T`. -/
public def dLeftAddRightLe (k : Term) :
    Deriv (.eq (.app subComb (.pair (.app addComb (.pair (.app .left k) (.app .right k))) k))
      .zero) := by
  let A : Formula :=
    .eq (.app subComb (.pair (.app addComb (.pair (.app .left (.var 0)) (.app .right (.var 0))))
      (.var 0))) .zero
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · exact dEqTrans
        (dCongApp subComb (dCongPair
          (dEqTrans (dCongPair .axLeftZero .axRightZero |> dCongApp addComb) (dAddZero .zero))
          (.axRefl .zero)))
        (dSubZero .zero)
    · refine DerivCtx.casesZeroSucc (.app .left (.var 0)) ?_ ?_
      · let Γ1 := [.eq (.app .left (.var 0)) .zero, A]
        have hL : DerivCtx Γ1 (.eq (.app .left (.succ (.var 0))) (.succ (.app .right (.var 0)))) :=
          .mp (.ofDeriv (.axLeftSuccZero (.var 0))) .hyp0
        have hR : DerivCtx Γ1 (.eq (.app .right (.succ (.var 0))) .zero) :=
          .mp (.ofDeriv (.axRightSuccZero (.var 0))) .hyp0
        have hSum : DerivCtx Γ1
            (.eq (.app addComb (.pair (.app .left (.succ (.var 0))) (.app .right (.succ (.var 0)))))
              (.succ (.app addComb (.pair (.app .left (.var 0)) (.app .right (.var 0)))))) :=
          DerivCtx.eqTrans4 (DerivCtx.congApp addComb (DerivCtx.congPair hL hR))
            (.ofDeriv (dAddZero _))
            (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dZeroAdd _))))
            (DerivCtx.congSucc (DerivCtx.congApp addComb
              (DerivCtx.congPair (DerivCtx.eqSymm .hyp0) (.eqRefl _))))
        exact DerivCtx.eqTrans3
          (DerivCtx.congApp subComb (DerivCtx.congPair hSum (.eqRefl _)))
          (.ofDeriv (dSuccSubSucc _ (.var 0))) .hyp1
      · let a : Term := .app pred2Comb (.pair .zero (.app .left (.var 0)))
        let Γ2 := [.eq (.app .left (.var 0)) (.succ a), A]
        have hL : DerivCtx Γ2 (.eq (.app .left (.succ (.var 0))) a) :=
          .mp (.ofDeriv (.axLeftSuccSucc (.var 0) a)) .hyp0
        have hR : DerivCtx Γ2 (.eq (.app .right (.succ (.var 0))) (.succ (.app .right (.var 0)))) :=
          .mp (.ofDeriv (.axRightSuccSucc (.var 0) a)) .hyp0
        have hSum : DerivCtx Γ2
            (.eq (.app addComb (.pair (.app .left (.succ (.var 0))) (.app .right (.succ (.var 0)))))
              (.app addComb (.pair (.app .left (.var 0)) (.app .right (.var 0))))) :=
          DerivCtx.eqTrans4 (DerivCtx.congApp addComb (DerivCtx.congPair hL hR))
            (.ofDeriv (dAddSucc a _))
            (DerivCtx.eqSymm (.ofDeriv (dSuccAdd a _)))
            (DerivCtx.congApp addComb (DerivCtx.congPair (DerivCtx.eqSymm .hyp0) (.eqRefl _)))
        exact DerivCtx.eqTrans
          (DerivCtx.congApp subComb (DerivCtx.congPair hSum (.eqRefl _)))
          (.mp (.ofDeriv (dLeSuccRight _ (.var 0))) .hyp1)
  exact hInd.substEq 0 k (by rfl)

/-- `x + y ≤ ⟨x, y⟩` inside `T`. -/
public def dAddLePair (x y : Term) :
    Deriv (.eq (.app subComb (.pair (.app addComb (.pair x y)) (.pair x y))) .zero) :=
  dEqTrans
    (dCongApp subComb (dCongPair
      (dCongApp addComb (dCongPair (dEqSymm (.axLeftPair x y)) (dEqSymm (.axRightPair x y))))
      (.axRefl _)))
    (dLeftAddRightLe (.pair x y))

/-- Doubling combinator `doubleComb · x = 2 * x` (compact size for `O(log n)` numerals). -/
public def doubleComb : Fun :=
  .comp (.prec .zero (.comp .succ (.comp .succ (.comp .right .right)))) (.pair .zero idComb)

/-- `doubleComb · O = O` in `T`. -/
public def dDoubleZero : Deriv (.eq (.app doubleComb .zero) .zero) :=
  dEqTrans4 (.axComp _ _ .zero)
    (dCongApp _ (dEqTrans (.axPair .zero idComb .zero) (dCongPair (.axZero .zero) (dIdComb .zero))))
    (.axPrecZero _ _ .zero) (.axZero .zero)

/-- `doubleComb · s(x) = s(s(doubleComb · x))` in `T`. -/
public def dDoubleSucc (x : Term) :
    Deriv (.eq (.app doubleComb (.succ x)) (.succ (.succ (.app doubleComb x)))) := by
  let core : Fun := .prec .zero (.comp .succ (.comp .succ (.comp .right .right)))
  have hUnf (t : Term) : Deriv (.eq (.app doubleComb t) (.app core (.pair .zero t))) :=
    dEqTrans (.axComp _ _ t)
      (dCongApp core (dEqTrans (.axPair .zero idComb t) (dCongPair (.axZero t) (dIdComb t))))
  have hStep : Deriv (.eq (.app core (.pair .zero (.succ x)))
      (.succ (.succ (.app core (.pair .zero x))))) :=
    dEqTrans4 (.axPrecSucc _ _ .zero x)
      (dEqTrans (.axComp .succ _ _) (.axSucc _))
      (dCongSucc (dEqTrans (.axComp .succ _ _) (.axSucc _)))
      (dCongSucc (dCongSucc (dEqTrans (.axComp .right .right _)
        (dEqTrans (dCongApp .right (.axRightPair .zero _)) (.axRightPair x _)))))
  exact dEqTrans3 (hUnf (.succ x)) hStep (dCongSucc (dCongSucc (dEqSymm (hUnf x))))

/-- Evaluation of `doubleComb` is `2 * n`. -/
@[simp]
public theorem evalFun_doubleComb (n : Nat) : evalFun doubleComb n = 2 * n := by
  induction n with
  | zero => simpa only [evalForm_eq, evalTerm_app,
    evalTerm_zero] using dDoubleZero.sound (fun _ ↦ 0)
  | succ n ih =>
    have h := (dDoubleSucc (numeral n)).sound (fun _ ↦ 0)
    simp only [evalForm_eq, evalTerm_app, evalTerm_succ, evalTerm_numeral] at h
    omega

/-- Compact `O(log₂ n)` constant combinator outputting `n` on every input, built by binary
recursion using `doubleComb` and `Fun.succ`. -/
public def constBinComb (n : Nat) : Fun :=
  if n = 0 then .zero
  else if n % 2 = 0 then .comp doubleComb (constBinComb (n / 2))
  else .comp .succ (.comp doubleComb (constBinComb (n / 2)))

private def dDoubleNumeral : (m : Nat) → Deriv (.eq (.app doubleComb (numeral m)) (numeral (2 * m)))
  | 0 => dDoubleZero
  | m + 1 =>
    have hEq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    hEq ▸ dEqTrans (dDoubleSucc (numeral m)) (dCongSucc (dCongSucc (dDoubleNumeral m)))

/-- `constBinComb n · x = numeral n` inside `T`. -/
public def dConstBinComb (n : Nat) (x : Term) :
    Deriv (.eq (.app (constBinComb n) x) (numeral n)) :=
  if h0 : n = 0 then by
    subst h0
    unfold constBinComb
    simp only [↓reduceIte, numeral_zero]
    exact .axZero x
  else
    have hDiv : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by omega)
    let hHalf := dConstBinComb (n / 2) x
    if hev : n % 2 = 0 then by
      unfold constBinComb
      simp only [h0, hev, ↓reduceIte]
      have hEq : 2 * (n / 2) = n := by omega
      have hD := dDoubleNumeral (n / 2)
      rw [hEq] at hD
      exact dEqTrans3 (.axComp doubleComb _ x) (dCongApp doubleComb hHalf) hD
    else by
      unfold constBinComb
      simp only [h0, hev, ↓reduceIte]
      have hEq : 2 * (n / 2) + 1 = n := by omega
      have hD := dCongSucc (dDoubleNumeral (n / 2))
      rw [← numeral_succ, hEq] at hD
      exact dEqTrans4 (.axComp .succ _ x) (.axSucc _)
        (dCongSucc (.axComp doubleComb _ x))
        (dEqTrans (dCongSucc (dCongApp doubleComb hHalf)) hD)
termination_by n

/-- Evaluation of `constBinComb n` is constantly `n`. -/
@[simp]
public theorem evalFun_constBinComb (n x : Nat) : evalFun (constBinComb n) x = n := by
  have h := (dConstBinComb n (numeral x)).sound (fun _ ↦ 0)
  simpa only [evalForm_eq, evalTerm_app, evalTerm_numeral] using h

/-- Exact `astSize` of `doubleComb`. -/
public theorem astSize_doubleComb : astSize doubleComb = 15 := by
  simp only [doubleComb, astSize_idComb, astSize_comp, astSize_prec, astSize_pair, astSize_zero,
    astSize_succ, astSize_right]

/-- Logarithmic size bound `astSize (constBinComb n) ≤ 20 * (Nat.log2 n + 1)`. -/
public theorem astSize_constBinComb_le (n : Nat) :
    astSize (constBinComb n) ≤ 20 * (Nat.log2 n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold constBinComb
    by_cases h0 : n = 0
    · subst h0
      simp only [↓reduceIte, astSize_zero]
      omega
    · simp only [h0, ↓reduceIte]
      have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by omega)
      have ih' := ih (n / 2) hlt
      by_cases h1 : n = 1
      · subst h1
        have hcb0 : astSize (constBinComb 0) = 1 := by
          unfold constBinComb
          simp only [↓reduceIte, astSize_zero]
        have hdiv : (1 : Nat) / 2 = 0 := rfl
        have hmod : (1 : Nat) % 2 = 1 := rfl
        simp only [hmod, Nat.one_ne_zero, ↓reduceIte, astSize_comp, astSize_succ,
          astSize_doubleComb, hdiv, hcb0]
        omega
      · have hge2 : 2 ≤ n := by omega
        have hlog : Nat.log2 n = Nat.log2 (n / 2) + 1 := by
          rw [Nat.log2_def]
          simp only [hge2, ↓reduceIte]
        rw [hlog]
        by_cases hev : n % 2 = 0
        · simp only [hev, ↓reduceIte, astSize_comp, astSize_doubleComb]
          omega
        · simp only [hev, ↓reduceIte, astSize_comp, astSize_succ, astSize_doubleComb]
          omega

/-- Binary multiplication combinator `mulComb ⟨x, y⟩ = x * y`. -/
public def mulComb : Fun :=
  .prec .zero (abstract3 (.app addComb (.pair (.var 2) (.var 0))))

/-- `mulComb ⟨x, O⟩ = O` in `T`. -/
public def dMulZero (x : Term) : Deriv (.eq (.app mulComb (.pair x .zero)) .zero) :=
  dEqTrans (.axPrecZero .zero _ x) (.axZero x)

/-- `mulComb ⟨x, s y⟩ = mulComb ⟨x, y⟩ + x` in `T`. -/
public def dMulSucc (x y : Term) :
    Deriv (.eq (.app mulComb (.pair x (.succ y)))
      (.app addComb (.pair (.app mulComb (.pair x y)) x))) :=
  dEqTrans (.axPrecSucc .zero _ x y) (dAbstract3 _ rfl x y (.app mulComb (.pair x y)))

/-- Evaluation of `mulComb` is `Nat.mul`. -/
@[simp]
public theorem evalFun_mulComb (a b : Nat) : evalFun mulComb (cantorPair a b) = a * b := by
  induction b with
  | zero =>
    simpa only [evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_numeral, evalTerm_zero,
      Nat.mul_zero] using (dMulZero (numeral a)).sound (fun _ ↦ 0)
  | succ b ih =>
    have h := (dMulSucc (numeral a) (numeral b)).sound (fun _ ↦ 0)
    simp only [evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_numeral, evalTerm_succ,
      evalFun_addComb] at h
    rw [h, ih, Nat.mul_succ]

/-- Unary triple combinator `tripleComb · x = 3 * x`. -/
public def tripleComb : Fun :=
  abstract (.app addComb (.pair (.var 0) (.app addComb (.pair (.var 0) (.var 0)))))

/-- `tripleComb · x = x + (x + x)` in `T`. -/
public def dTriple (x : Term) :
    Deriv (.eq (.app tripleComb x) (.app addComb (.pair x (.app addComb (.pair x x))))) :=
  dAbstract _ rfl x

/-- Base-3 exponential combinator `pow3Comb · n = 3 ^ n`. -/
public def pow3Comb : Fun :=
  .comp (.prec (.comp .succ .zero) (.comp tripleComb (.comp .right .right))) (.pair .zero idComb)

/-- `pow3Comb · O = s O` in `T`. -/
public def dPow3Zero : Deriv (.eq (.app pow3Comb .zero) (.succ .zero)) :=
  dEqTrans4 (.axComp _ _ .zero)
    (dCongApp _ (dEqTrans (.axPair .zero idComb .zero) (dCongPair (.axZero .zero) (dIdComb .zero))))
    (.axPrecZero _ _ .zero)
    (dEqTrans3 (.axComp .succ .zero .zero) (.axSucc _) (dCongSucc (.axZero .zero)))

/-- `pow3Comb · s n = tripleComb (pow3Comb · n)` in `T`. -/
public def dPow3Succ (n : Term) :
    Deriv (.eq (.app pow3Comb (.succ n)) (.app tripleComb (.app pow3Comb n))) := by
  let core : Fun := .prec (.comp .succ .zero) (.comp tripleComb (.comp .right .right))
  have hUnf (t : Term) : Deriv (.eq (.app pow3Comb t) (.app core (.pair .zero t))) :=
    dEqTrans (.axComp _ _ t)
      (dCongApp core (dEqTrans (.axPair .zero idComb t) (dCongPair (.axZero t) (dIdComb t))))
  have hStep : Deriv (.eq (.app core (.pair .zero (.succ n)))
      (.app tripleComb (.app core (.pair .zero n)))) :=
    dEqTrans3 (.axPrecSucc _ _ .zero n)
      (.axComp tripleComb _ _)
      (dCongApp tripleComb (dEqTrans (.axComp .right .right _)
        (dEqTrans (dCongApp .right (.axRightPair .zero _)) (.axRightPair n _))))
  exact dEqTrans3 (hUnf (.succ n)) hStep (dCongApp tripleComb (dEqSymm (hUnf n)))

/-- Evaluation of `pow3Comb` is `3 ^ n`. -/
@[simp]
public theorem evalFun_pow3Comb (n : Nat) : evalFun pow3Comb n = 3 ^ n := by
  induction n with
  | zero =>
    simpa only [evalForm_eq, evalTerm_app, evalTerm_zero, evalTerm_succ, Nat.pow_zero] using
      dPow3Zero.sound (fun _ ↦ 0)
  | succ n ih =>
    have h := (dPow3Succ (numeral n)).sound (fun _ ↦ 0)
    have h3 := (dTriple (numeral (3 ^ n))).sound (fun _ ↦ 0)
    simp only [evalForm_eq, evalTerm_app, evalTerm_succ, evalTerm_numeral, evalTerm_pair,
      evalFun_addComb] at h h3
    rw [h, ih, h3, Nat.pow_succ]
    omega

/-- One-step `(q, r)` increment modulo 3: `(q, 2) ↦ (q + 1, 0)`, else `(q, r + 1)`. -/
public def divMod3StepComb : Fun :=
  abstract (.app ifZeroComb (.pair
    (.pair (.pair (.succ (.app .left (.var 0))) .zero)
      (.pair (.app .left (.var 0)) (.succ (.app .right (.var 0)))))
    (.app eq0Comb (.pair (.app .right (.var 0)) (numeral 2)))))

/-- Combined `(n / 3, n % 3)` combinator defined by primitive recursion. -/
public def divMod3Comb : Fun :=
  .comp (.prec .zero (.comp divMod3StepComb (.comp .right .right))) (.pair .zero idComb)

/-- Quotient by 3 combinator `div3Comb · n = n / 3`. -/
public def div3Comb : Fun := .comp .left divMod3Comb

/-- Remainder modulo 3 combinator `mod3Comb · n = n % 3`. -/
public def mod3Comb : Fun := .comp .right divMod3Comb

/-- `divMod3Comb · O = ⟨O, O⟩` in `T`. -/
public def dDivMod3Zero : Deriv (.eq (.app divMod3Comb .zero) (.pair .zero .zero)) :=
  dEqTrans4 (.axComp _ _ .zero)
    (dCongApp _ (dEqTrans (.axPair .zero idComb .zero) (dCongPair (.axZero .zero) (dIdComb .zero))))
    (.axPrecZero _ _ .zero)
    (dEqTrans (.axZero .zero) (dEqSymm .axPairZeroZero))

/-- `divMod3Comb · s n = divMod3StepComb (divMod3Comb · n)` in `T`. -/
public def dDivMod3Succ (n : Term) :
    Deriv (.eq (.app divMod3Comb (.succ n)) (.app divMod3StepComb (.app divMod3Comb n))) := by
  let core : Fun := .prec .zero (.comp divMod3StepComb (.comp .right .right))
  have hUnf (t : Term) : Deriv (.eq (.app divMod3Comb t) (.app core (.pair .zero t))) :=
    dEqTrans (.axComp _ _ t)
      (dCongApp core (dEqTrans (.axPair .zero idComb t) (dCongPair (.axZero t) (dIdComb t))))
  have hStep : Deriv (.eq (.app core (.pair .zero (.succ n)))
      (.app divMod3StepComb (.app core (.pair .zero n)))) :=
    dEqTrans3 (.axPrecSucc _ _ .zero n)
      (.axComp divMod3StepComb _ _)
      (dCongApp divMod3StepComb (dEqTrans (.axComp .right .right _)
        (dEqTrans (dCongApp .right (.axRightPair .zero _)) (.axRightPair n _))))
  exact dEqTrans3 (hUnf (.succ n)) hStep (dCongApp divMod3StepComb (dEqSymm (hUnf n)))

/-- Evaluation of `divMod3Comb` equals `⟨n / 3, n % 3⟩`. -/
@[simp]
public theorem evalFun_divMod3Comb (n : Nat) :
    evalFun divMod3Comb n = cantorPair (n / 3) (n % 3) := by
  induction n with
  | zero =>
    simpa only [evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_zero] using
      dDivMod3Zero.sound (fun _ ↦ 0)
  | succ n ih =>
    have h := (dDivMod3Succ (numeral n)).sound (fun _ ↦ 0)
    have hs := (dAbstract (.app ifZeroComb (.pair
      (.pair (.pair (.succ (.app .left (.var 0))) .zero)
        (.pair (.app .left (.var 0)) (.succ (.app .right (.var 0)))))
      (.app eq0Comb (.pair (.app .right (.var 0)) (numeral 2))))) rfl
      (numeral (cantorPair (n / 3) (n % 3)))).sound (fun _ ↦ 0)
    simp only [evalForm_eq, evalTerm_app, evalTerm_succ, evalTerm_numeral] at h
    simp only [evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_succ,
      evalTerm_zero, Term.subst_numeral, evalTerm_numeral, Term.subst_app, Term.subst_pair,
      Term.subst_succ, Term.subst_zero, Term.subst_var, ↓reduceIte, evalFun_left, evalFun_right,
      cantorLeft_cantorPair, cantorRight_cantorPair, evalFun_eq0Comb, evalFun_ifZeroComb] at hs
    rw [h, ih]
    change evalFun divMod3StepComb (cantorPair (n / 3) (n % 3)) = _
    unfold divMod3StepComb
    rw [hs]
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod with hm | hm | hm
    · simp only [hm]
      split
      · omega
      · congr 1 <;> omega
    · simp only [hm]
      split
      · omega
      · congr 1 <;> omega
    · simp only [hm]
      split
      · congr 1 <;> omega
      · rename_i hne; exact absurd trivial hne

/-- Evaluation of `div3Comb` is `n / 3`. -/
@[simp]
public theorem evalFun_div3Comb (n : Nat) : evalFun div3Comb n = n / 3 := by
  simp only [div3Comb, evalFun_comp, evalFun_left, evalFun_divMod3Comb, cantorLeft_cantorPair]

/-- Evaluation of `mod3Comb` is `n % 3`. -/
@[simp]
public theorem evalFun_mod3Comb (n : Nat) : evalFun mod3Comb n = n % 3 := by
  simp only [mod3Comb, evalFun_comp, evalFun_right, evalFun_divMod3Comb, cantorRight_cantorPair]

/-! ### Section 4: Numeral Completeness for All Combinators `Fun` -/

private def dPairNumeralAux : (d a b : Nat) → a + b = d →
    Deriv (.eq (.pair (numeral a) (numeral b)) (numeral (cantorPair a b)))
  | 0, 0, 0, _ => by
    rw [cantorPair_zero_zero, numeral_zero]
    exact .axPairZeroZero
  | 0, _ + 1, _, h => by omega
  | 0, _, _ + 1, h => by omega
  | d + 1, a, 0, h => by
    have ha : a = d + 1 := by omega
    subst ha
    rw [cantorPair_succ_zero, numeral_succ, numeral_succ]
    exact dEqTrans (.axPairSuccZero (numeral d)) (dCongSucc (dPairNumeralAux d 0 d (by omega)))
  | d + 1, a, b + 1, h => by
    rw [cantorPair_succ_right, numeral_succ, numeral_succ]
    exact dEqTrans (.axPairSucc (numeral a) (numeral b))
      (dCongSucc (dPairNumeralAux (d + 1) (a + 1) b (by omega)))
termination_by d _ b => (d, b)

/-- Cantor pairing evaluates on numerals inside `T`. -/
public def dPairNumeral (a b : Nat) :
    Deriv (.eq (.pair (numeral a) (numeral b)) (numeral (cantorPair a b))) :=
  dPairNumeralAux (a + b) a b rfl

/-- Left projection evaluates on numerals inside `T`. -/
public def dLeftNumeral (n : Nat) :
    Deriv (.eq (.app .left (numeral n)) (numeral (cantorLeft n))) := by
  have hn : cantorPair (cantorLeft n) (cantorRight n) = n := cantorPair_cantorLeft_cantorRight n
  have h1 := dPairNumeral (cantorLeft n) (cantorRight n)
  rw [hn] at h1
  exact dEqTrans (dCongApp .left (dEqSymm h1))
    (.axLeftPair (numeral (cantorLeft n)) (numeral (cantorRight n)))

/-- Right projection evaluates on numerals inside `T`. -/
public def dRightNumeral (n : Nat) :
    Deriv (.eq (.app .right (numeral n)) (numeral (cantorRight n))) := by
  have hn : cantorPair (cantorLeft n) (cantorRight n) = n := cantorPair_cantorLeft_cantorRight n
  have h1 := dPairNumeral (cantorLeft n) (cantorRight n)
  rw [hn] at h1
  exact dEqTrans (dCongApp .right (dEqSymm h1))
    (.axRightPair (numeral (cantorLeft n)) (numeral (cantorRight n)))

private def evalFun_numeral_prec (f g : Fun)
    (ihf : ∀ n, Deriv (.eq (.app f (numeral n)) (numeral (evalFun f n))))
    (ihg : ∀ n, Deriv (.eq (.app g (numeral n)) (numeral (evalFun g n))))
    (a : Nat) : (m : Nat) →
    Deriv (.eq (.app (.prec f g) (.pair (numeral a) (numeral m)))
      (numeral (evalFun (.prec f g) (cantorPair a m))))
  | 0 => by
    rw [evalFun_prec_zero]
    exact dEqTrans (.axPrecZero f g (numeral a)) (ihf a)
  | m + 1 => by
    rw [evalFun_prec_succ]
    let ihm := evalFun_numeral_prec f g ihf ihg a m
    exact dEqTrans4 (.axPrecSucc f g (numeral a) (numeral m))
      (dCongApp g (dCongPair (.axRefl _) (dCongPair (.axRefl _) ihm)))
      (dCongApp g (dEqTrans (dCongPair (.axRefl _) (dPairNumeral m _)) (dPairNumeral a _)))
      (ihg _)

/-- Numeral completeness for every combinator `f : Fun` and input `n : Nat`:
`T ⊢ f · k_n = k_{evalFun f n}`. -/
public def evalFun_numeral : (f : Fun) → (n : Nat) →
    Deriv (.eq (.app f (numeral n)) (numeral (evalFun f n)))
  | .zero, n => by rw [evalFun_zero]; exact .axZero (numeral n)
  | .succ, n => by rw [evalFun_succ, numeral_succ]; exact .axSucc (numeral n)
  | .left, n => by rw [evalFun_left]; exact dLeftNumeral n
  | .right, n => by rw [evalFun_right]; exact dRightNumeral n
  | .pair f g, n => by
    rw [evalFun_pair]
    exact dEqTrans3 (.axPair f g (numeral n))
      (dCongPair (evalFun_numeral f n) (evalFun_numeral g n))
      (dPairNumeral (evalFun f n) (evalFun g n))
  | .comp f g, n => by
    rw [evalFun_comp]
    exact dEqTrans3 (.axComp f g (numeral n))
      (dCongApp f (evalFun_numeral g n)) (evalFun_numeral f (evalFun g n))
  | .prec f g, n => by
    have hn : cantorPair (cantorLeft n) (cantorRight n) = n := cantorPair_cantorLeft_cantorRight n
    have h1 := dPairNumeral (cantorLeft n) (cantorRight n)
    rw [hn] at h1
    have h2 := evalFun_numeral_prec f g (evalFun_numeral f) (evalFun_numeral g)
      (cantorLeft n) (cantorRight n)
    rw [hn] at h2
    exact dEqTrans (dCongApp (.prec f g) (dEqSymm h1)) h2

/-- Distinct numerals are provably unequal in `T`. -/
public def dNumeralNe : {a b : Nat} → a ≠ b → Deriv (.neg (.eq (numeral a) (numeral b)))
  | 0, 0, h => absurd rfl h
  | 0, b + 1, _ => (DerivCtx.zeroNeSucc (numeral b)).toDeriv
  | a + 1, 0, _ => .axSuccNeZero (numeral a)
  | a + 1, b + 1, h =>
    have hab : a ≠ b := fun heq ↦ h (congrArg Nat.succ heq)
    (DerivCtx.negIntro (DerivCtx.succInj .hyp0) (.ofDeriv (dNumeralNe hab))).toDeriv

/-! ### Section 5: Generic Iteration, List Operations, and Membership -/

/-- Generic `n`-step iteration combinator `iterComb step · ⟨s, n⟩ = step^n(s)`. -/
public def iterComb (step : Fun) : Fun :=
  .prec idComb (.comp step (.comp .right .right))

/-- `iterComb step ⟨s, O⟩ = s` in `T`. -/
public def dIterZero (step : Fun) (s : Term) :
    Deriv (.eq (.app (iterComb step) (.pair s .zero)) s) :=
  dEqTrans (.axPrecZero idComb _ s) (dIdComb s)

/-- `iterComb step ⟨s, s n⟩ = step (iterComb step ⟨s, n⟩)` in `T`. -/
public def dIterSucc (step : Fun) (s n : Term) :
    Deriv (.eq (.app (iterComb step) (.pair s (.succ n)))
      (.app step (.app (iterComb step) (.pair s n)))) :=
  dEqTrans3 (.axPrecSucc idComb _ s n)
    (.axComp step _ _)
    (dCongApp step (dEqTrans (.axComp .right .right _)
      (dEqTrans (dCongApp .right (.axRightPair s _)) (.axRightPair n _))))

/-- Iteration additivity `step^{m + n}(s) = step^n(step^m(s))` in `T`. -/
public def dIterAdd (step : Fun) (s m n : Term) :
    Deriv (.eq (.app (iterComb step) (.pair s (.app addComb (.pair m n))))
      (.app (iterComb step) (.pair (.app (iterComb step) (.pair s m)) n))) := by
  let A : Formula :=
    .eq (.app (iterComb step) (.pair (.var 1) (.app addComb (.pair (.var 2) (.var 0)))))
      (.app (iterComb step) (.pair (.app (iterComb step) (.pair (.var 1) (.var 2))) (.var 0)))
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · exact dEqTrans
        (dCongApp (iterComb step) (dCongPair (.axRefl _) (dAddZero (.var 2))))
        (dEqSymm (dIterZero step _))
    · exact DerivCtx.eqTrans4
        (DerivCtx.congApp (iterComb step) (DerivCtx.congPair (.eqRefl _)
          (.ofDeriv (dAddSucc (.var 2) (.var 0)))))
        (.ofDeriv (dIterSucc step _ _))
        (DerivCtx.congApp step .hyp0)
        (DerivCtx.eqSymm (.ofDeriv (dIterSucc step _ (.var 0))))
  exact hInd.subst3 n s m

/-- One-step shift `step^{n + 1}(s) = step^n(step(s))` in `T`. -/
public def dIterSuccLeft (step : Fun) (s n : Term) :
    Deriv (.eq (.app (iterComb step) (.pair s (.succ n)))
      (.app (iterComb step) (.pair (.app step s) n))) :=
  dEqTrans4
    (dCongApp (iterComb step) (dCongPair (.axRefl s)
      (dEqTrans (dCongSucc (dEqSymm (dZeroAdd n))) (dEqSymm (dSuccAdd .zero n)))))
    (dIterAdd step s (.succ .zero) n)
    (dCongApp (iterComb step) (dCongPair
      (dEqTrans (dIterSucc step s .zero) (dCongApp step (dIterZero step s))) (.axRefl n)))
    (.axRefl _)

/-- Fixed-point preservation `step(s) = s ⊃ step^n(s) = s` in `T`. -/
public def dIterFixed (step : Fun) (s n : Term) :
    Deriv (.imp (.eq (.app step s) s) (.eq (.app (iterComb step) (.pair s n)) s)) := by
  let A : Formula :=
    .imp (.eq (.app step (.var 1)) (.var 1))
      (.eq (.app (iterComb step) (.pair (.var 1) (.var 0))) (.var 1))
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · exact (DerivCtx.ofDeriv (dIterZero step (.var 1))).deduct.toDeriv
    · refine (DerivCtx.eqTrans3 (.ofDeriv (dIterSucc step (.var 1) (.var 0)))
        (DerivCtx.congApp step (.mp .hyp1 .hyp0)) .hyp0).deduct
  exact hInd.subst2 n s

/-- Meta-level `n`-fold iteration on `Nat`. -/
public def natIter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => f (natIter f n x)

@[simp] public theorem natIter_zero (f : Nat → Nat) (x : Nat) : natIter f 0 x = x := by rfl
@[simp] public theorem natIter_succ (f : Nat → Nat) (n x : Nat) :
    natIter f (n + 1) x = f (natIter f n x) := by rfl

/-- Left-step identity `natIter f (n + 1) x = natIter f n (f x)`. -/
public theorem natIter_succ_left (f : Nat → Nat) (n x : Nat) :
    natIter f (n + 1) x = natIter f n (f x) := by
  induction n with
  | zero => simp only [natIter_succ, natIter_zero]
  | succ n ih => rw [natIter_succ, ih, natIter_succ]

/-- Evaluation of `iterComb` equals `natIter`. -/
public theorem evalFun_iterComb (step : Fun) (s n : Nat) :
    evalFun (iterComb step) (cantorPair s n) = natIter (evalFun step) n s := by
  induction n with
  | zero =>
    simpa only [evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_numeral, evalTerm_zero,
      natIter_zero] using (dIterZero step (numeral s)).sound (fun _ ↦ 0)
  | succ n ih =>
    have h := (dIterSucc step (numeral s) (numeral n)).sound (fun _ ↦ 0)
    simp only [evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_numeral, evalTerm_succ] at h
    rw [h, ih, natIter_succ]

/-- Cons term `consTerm h t = s ⟨h, t⟩` matching `consCode`. -/
@[expose]
public def consTerm (h t : Term) : Term := .succ (.pair h t)

@[simp] public theorem consTerm_subst (h t : Term) (v : Nat) (u : Term) :
    (consTerm h t).subst v u = consTerm (h.subst v u) (t.subst v u) := rfl
@[simp] public theorem consTerm_subst2 (h t u₀ u₁ : Term) :
    (consTerm h t).subst2 u₀ u₁ = consTerm (h.subst2 u₀ u₁) (t.subst2 u₀ u₁) := rfl
@[simp] public theorem consTerm_subst3 (h t u₀ u₁ u₂ : Term) :
    (consTerm h t).subst3 u₀ u₁ u₂ = consTerm (h.subst3 u₀ u₁ u₂) (t.subst3 u₀ u₁ u₂) := rfl
@[simp] public theorem consTerm_onlyVar0 (h t : Term) :
    (consTerm h t).onlyVar0 = (h.onlyVar0 && t.onlyVar0) := rfl
@[simp] public theorem consTerm_varsLt (k : Nat) (h t : Term) :
    (consTerm h t).varsLt k = (h.varsLt k && t.varsLt k) := rfl
@[simp] public theorem evalTerm_consTerm (ρ : Nat → Nat) (h t : Term) :
    evalTerm ρ (consTerm h t) = cantorPair (evalTerm ρ h) (evalTerm ρ t) + 1 := by
  simp only [consTerm, evalTerm_succ, evalTerm_pair]

/-- Head combinator `headComb · (cons h t) = h`. -/
public def headComb : Fun := .comp .left predComb

/-- Tail combinator `tailComb · (cons h t) = t`. -/
public def tailComb : Fun := .comp .right predComb

/-- `headComb · (consTerm h t) = h` in `T`. -/
public def dHeadCons (h t : Term) : Deriv (.eq (.app headComb (consTerm h t)) h) :=
  dEqTrans3 (.axComp .left predComb (consTerm h t))
    (dCongApp .left (dPredSucc (.pair h t))) (.axLeftPair h t)

/-- `tailComb · (consTerm h t) = t` in `T`. -/
public def dTailCons (h t : Term) : Deriv (.eq (.app tailComb (consTerm h t)) t) :=
  dEqTrans3 (.axComp .right predComb (consTerm h t))
    (dCongApp .right (dPredSucc (.pair h t))) (.axRightPair h t)

/-- Evaluation of `headComb` on `0`. -/
@[simp]
public theorem evalFun_headComb_zero : evalFun headComb 0 = 0 := by
  simp only [headComb, evalFun_comp, evalFun_left, evalFun_predComb, Nat.zero_sub, cantorLeft_zero]

/-- Evaluation of `tailComb` on `0`. -/
@[simp]
public theorem evalFun_tailComb_zero : evalFun tailComb 0 = 0 := by
  simp only [tailComb, evalFun_comp, evalFun_right, evalFun_predComb, Nat.zero_sub,
    cantorRight_zero]

/-- Evaluation of `headComb` on `consCode`. -/
@[simp]
public theorem evalFun_headComb_cons (h t : Nat) : evalFun headComb (consCode h t) = h := by
  simp only [headComb, consCode_eq, evalFun_comp, evalFun_left, evalFun_predComb,
    Nat.add_sub_cancel, cantorLeft_cantorPair]

/-- Evaluation of `tailComb` on `consCode`. -/
@[simp]
public theorem evalFun_tailComb_cons (h t : Nat) : evalFun tailComb (consCode h t) = t := by
  simp only [tailComb, consCode_eq, evalFun_comp, evalFun_right, evalFun_predComb,
    Nat.add_sub_cancel, cantorRight_cantorPair]

/-- One step of list membership scanning state `⟨x, ⟨l, found⟩⟩` (`found = 0` means found). -/
public def memStepComb : Fun :=
  abstract3 (.app ifZeroComb (.pair
    (.pair (.pair (.var 0) (.pair .zero (.var 2)))
      (.pair (.var 0) (.pair (.app tailComb (.var 1))
        (.app ifZeroComb (.pair (.pair .zero (.var 2))
          (.app eq0Comb (.pair (.app headComb (.var 1)) (.var 0))))))))
    (.var 1)))

/-- List membership combinator `memComb ⟨x, l⟩ = 0` iff `x` occurs in encoded list `l`. -/
public def memComb : Fun :=
  abstract2 (.app .right (.app .right
    (.app (iterComb memStepComb) (.pair (.pair (.var 0) (.pair (.var 1) (.succ .zero))) (.var 1)))))

/-- `memStepComb` keeps empty list `l = O` fixed. -/
public def dMemStepNil (x f : Term) :
    Deriv (.eq (.app memStepComb (.pair x (.pair .zero f))) (.pair x (.pair .zero f))) :=
  dEqTrans (dAbstract3 _ rfl x .zero f) (dIfZeroZero _ _)

/-- `memStepComb` advances one cons cell `consTerm h t`. -/
public def dMemStepCons (x h t f : Term) :
    Deriv (.eq (.app memStepComb (.pair x (.pair (consTerm h t) f)))
      (.pair x (.pair t (.app ifZeroComb (.pair (.pair .zero f)
        (.app eq0Comb (.pair h x))))))) :=
  dEqTrans4 (dAbstract3 _ rfl x (consTerm h t) f)
    (dIfZeroSucc _ _ _)
    (dCongPair (.axRefl x) (dCongPair (dTailCons h t)
      (dCongApp ifZeroComb (dCongPair (.axRefl _)
        (dCongApp eq0Comb (dCongPair (dHeadCons h t) (.axRefl x)))))))
    (.axRefl _)

/-- If `memStep` reaches `found = O`, it stays at `found = O` forever. -/
public def dMemStepFound (x l : Term) :
    Deriv (.eq (.app .right (.app .right (.app memStepComb (.pair x (.pair l .zero))))) .zero) := by
  refine (DerivCtx.casesZeroSucc l ?_ ?_).toDeriv
  · exact DerivCtx.eqTrans4
      (DerivCtx.congApp .right (DerivCtx.congApp .right (DerivCtx.congApp memStepComb
        (DerivCtx.congPair (.eqRefl x) (DerivCtx.congPair .hyp0 (.eqRefl .zero))))))
      (DerivCtx.congApp .right (DerivCtx.congApp .right (.ofDeriv (dMemStepNil x .zero))))
      (DerivCtx.congApp .right (.ofDeriv (.axRightPair x _)))
      (.ofDeriv (.axRightPair .zero .zero))
  · let p : Term := .app pred2Comb (.pair .zero l)
    let Γ2 : List Formula := [.eq l (.succ p)]
    have hL : DerivCtx Γ2 (.eq l (consTerm (.app .left p) (.app .right p))) :=
      DerivCtx.eqTrans .hyp0 (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight p))))
    have hIf : DerivCtx Γ2 (.eq (.app ifZeroComb (.pair (.pair .zero .zero)
        (.app eq0Comb (.pair (.app .left p) x)))) .zero) :=
      DerivCtx.casesZeroSucc (.app eq0Comb (.pair (.app .left p) x))
        (DerivCtx.eqTrans (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
          (.ofDeriv (dIfZeroZero .zero .zero)))
        (DerivCtx.eqTrans (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
          (.ofDeriv (dIfZeroSucc .zero .zero _)))
    exact DerivCtx.eqTrans4
      (DerivCtx.congApp .right (DerivCtx.congApp .right (DerivCtx.congApp memStepComb
        (DerivCtx.congPair (.eqRefl x) (DerivCtx.congPair hL (.eqRefl .zero))))))
      (DerivCtx.congApp .right (DerivCtx.congApp .right (.ofDeriv (dMemStepCons x _ _ .zero))))
      (DerivCtx.congApp .right (.ofDeriv (.axRightPair x _)))
      (DerivCtx.eqTrans (.ofDeriv (.axRightPair _ _)) hIf)

/-- After `l` steps of `memStepComb` from any `⟨x, ⟨l, f⟩⟩`, the remaining list is empty (`O`). -/
public def dMemIterEmpty (x l f : Term) :
    Deriv (.eq (.app .left (.app .right
      (.app (iterComb memStepComb) (.pair (.pair x (.pair l f)) l)))) .zero) := by
  let xV := Term.var 1
  let fV := Term.var 2
  let nV := Term.var 0
  let lV := Term.var 3
  let st (t : Term) : Term :=
    .app (iterComb memStepComb) (.pair (.pair xV (.pair lV fV)) t)
  let lst (t : Term) : Term := .app .left (.app .right (st t))
  let A : Formula := .eq (.app subComb (.pair (lst nV) (.app subComb (.pair lV nV)))) .zero
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · have h0 : Deriv (.eq (lst .zero) lV) :=
        dEqTrans3 (dCongApp .left (dCongApp .right (dIterZero memStepComb _)))
          (dCongApp .left (.axRightPair xV _)) (.axLeftPair lV fV)
      exact dEqTrans (dCongApp subComb (dCongPair h0 (dSubZero lV))) (dSubSelf lV)
    · have hStepSt : Deriv (.eq (st (.succ nV)) (.app memStepComb (st nV))) :=
        dIterSucc memStepComb _ nV
      have hCurEq : Deriv (.eq (st nV)
          (.pair (.app .left (st nV)) (.pair (lst nV) (.app .right (.app .right (st nV)))))) :=
        dEqTrans (dEqSymm (dPairLeftRight (st nV)))
          (dCongPair (.axRefl _) (dEqSymm (dPairLeftRight (.app .right (st nV)))))
      refine DerivCtx.casesZeroSucc (lst nV) ?_ ?_
      · let Γ1 := [.eq (lst nV) .zero, A]
        have hNextL : DerivCtx Γ1 (.eq (lst (.succ nV)) .zero) :=
          DerivCtx.eqTrans4
            (DerivCtx.congApp .left (DerivCtx.congApp .right
              (DerivCtx.eqTrans (.ofDeriv hStepSt)
                (DerivCtx.congApp memStepComb
                  (DerivCtx.eqTrans (.ofDeriv hCurEq)
                    (DerivCtx.congPair (.eqRefl _) (DerivCtx.congPair .hyp0 (.eqRefl _))))))))
            (DerivCtx.congApp .left (DerivCtx.congApp .right (.ofDeriv (dMemStepNil _ _))))
            (DerivCtx.congApp .left (.ofDeriv (.axRightPair _ _)))
            (.ofDeriv (.axLeftPair .zero _))
        exact DerivCtx.eqTrans
          (DerivCtx.congApp subComb (DerivCtx.congPair hNextL (.eqRefl _)))
          (.ofDeriv (dZeroSub _))
      · let p : Term := .app pred2Comb (.pair .zero (lst nV))
        let Γ2 := [.eq (lst nV) (.succ p), A]
        have hCons : DerivCtx Γ2 (.eq (lst nV) (consTerm (.app .left p) (.app .right p))) :=
          DerivCtx.eqTrans .hyp0 (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dPairLeftRight p))))
        have hNextL : DerivCtx Γ2 (.eq (lst (.succ nV)) (.app .right p)) :=
          DerivCtx.eqTrans4
            (DerivCtx.congApp .left (DerivCtx.congApp .right
              (DerivCtx.eqTrans (.ofDeriv hStepSt)
                (DerivCtx.congApp memStepComb
                  (DerivCtx.eqTrans (.ofDeriv hCurEq)
                    (DerivCtx.congPair (.eqRefl _) (DerivCtx.congPair hCons (.eqRefl _))))))))
            (DerivCtx.congApp .left (DerivCtx.congApp .right (.ofDeriv (dMemStepCons _ _ _ _))))
            (DerivCtx.congApp .left (.ofDeriv (.axRightPair _ _)))
            (.ofDeriv (.axLeftPair _ _))
        have hRpLeP : Deriv (.eq (.app subComb (.pair (.app .right p) p)) .zero) := by
          have h1 : Deriv (.eq (.app subComb (.pair (.app .right p)
              (.app addComb (.pair (.app .left p) (.app .right p))))) .zero) :=
            dEqTrans (dCongApp subComb
              (dCongPair (.axRefl _) (dAddComm (.app .left p) (.app .right p))))
              (dSubLeAdd (.app .right p) (.app .left p))
          exact .mp (.mp (dLeTrans _ _ p) h1) (dLeftAddRightLe p)
        have hSpLe : DerivCtx Γ2 (.eq (.app subComb (.pair (.succ p) (.app subComb (.pair lV nV))))
            .zero) :=
          DerivCtx.eqTrans
            (DerivCtx.congApp subComb (DerivCtx.congPair (DerivCtx.eqSymm .hyp0) (.eqRefl _))) .hyp1
        have hDNe0 : DerivCtx Γ2 (.neg (.eq (.app subComb (.pair lV nV)) .zero)) :=
          DerivCtx.negIntro
            (DerivCtx.eqTrans3 (DerivCtx.eqSymm (.ofDeriv (dSubZero (.succ p))))
              (DerivCtx.congApp subComb (DerivCtx.congPair (.eqRefl _) (DerivCtx.eqSymm .hyp0)))
              hSpLe.shift)
            (.succNeZero p)
        have hDEq : DerivCtx Γ2 (.eq (.app subComb (.pair lV nV))
            (.succ (.app predComb (.app subComb (.pair lV nV))))) :=
          .mp (.ofDeriv (dZeroOrSuccPred _)) hDNe0
        have hPLePred : DerivCtx Γ2
            (.eq (.app subComb (.pair p (.app subComb (.pair lV (.succ nV))))) .zero) :=
          DerivCtx.eqTrans
            (DerivCtx.congApp subComb (DerivCtx.congPair (.eqRefl p)
              (.ofDeriv (dSubSucc lV nV))))
            (DerivCtx.eqTrans3
              (DerivCtx.eqSymm (.ofDeriv
                (dSuccSubSucc p (.app predComb (.app subComb (.pair lV nV))))))
              (DerivCtx.congApp subComb (DerivCtx.congPair (.eqRefl _) (DerivCtx.eqSymm hDEq)))
              hSpLe)
        exact DerivCtx.eqTrans
          (DerivCtx.congApp subComb (DerivCtx.congPair hNextL (.eqRefl _)))
          (.mp (.mp (.ofDeriv (dLeTrans _ p _)) (.ofDeriv hRpLeP)) hPLePred)
  let w := max 4 (max x.maxVar (max l.maxVar f.maxVar))
  have hSub := (((((hInd.subst 3 (.var w)).subst 2 (.var (w + 1))).subst 1 (.var (w + 2))).subst 0
    (.var w)).subst (w + 2) x).subst (w + 1) f
  have hInst : Deriv (.eq (.app subComb (.pair
      (.app .left (.app .right (.app (iterComb memStepComb) (.pair (.pair x (.pair l f)) l))))
      (.app subComb (.pair l l)))) .zero) := by
    refine hSub.substEq w l ?_
    have hwne : w ≠ 0 ∧ w ≠ 1 ∧ w ≠ 2 ∧ w ≠ w + 1 ∧ w ≠ w + 2 ∧ w + 1 ≠ 0 ∧ w + 1 ≠ 1 ∧
        w + 1 ≠ w + 2 ∧ w + 2 ≠ 0 := by omega
    have hR1 : max x.maxVar (max l.maxVar f.maxVar) ≤ w := Nat.le_max_right ..
    have hx0 : x.maxVar ≤ w := Nat.le_trans (Nat.le_max_left ..) hR1
    have hx1 : x.maxVar ≤ w + 1 := Nat.le_succ_of_le hx0
    have hR2 : max l.maxVar f.maxVar ≤ w := Nat.le_trans (Nat.le_max_right ..) hR1
    have hf0 : f.maxVar ≤ w := Nat.le_trans (Nat.le_max_right ..) hR2
    have h0123 : (1 : Nat) ≠ 3 ∧ (2 : Nat) ≠ 3 ∧ (0 : Nat) ≠ 3 ∧ (0 : Nat) ≠ 2 ∧
        (1 : Nat) ≠ 2 ∧ (0 : Nat) ≠ 1 := by omega
    simp only [A, st, lst, xV, fV, nV, lV, Formula.subst_eq, Term.subst_app, Term.subst_pair,
      Term.subst_zero, Term.subst_var, ↓reduceIte, hwne, h0123,
      Term.subst_of_maxVar_le hx0, Term.subst_of_maxVar_le hx1, Term.subst_of_maxVar_le hf0]
  exact dEqTrans (dEqSymm (dSubZero _))
    (dEqTrans (dCongApp subComb (dCongPair (.axRefl _) (dEqSymm (dSubSelf l)))) hInst)

/-- Running `memStepComb` for `l + m` steps yields the same state as `l` steps. -/
public def dMemIterExtra (x l f m : Term) :
    Deriv (.eq (.app (iterComb memStepComb)
      (.pair (.pair x (.pair l f)) (.app addComb (.pair l m))))
      (.app (iterComb memStepComb) (.pair (.pair x (.pair l f)) l))) := by
  let sEnd : Term := .app (iterComb memStepComb) (.pair (.pair x (.pair l f)) l)
  have hSplit : Deriv (.eq sEnd
      (.pair (.app .left sEnd) (.pair (.app .left (.app .right sEnd))
        (.app .right (.app .right sEnd))))) :=
    dEqTrans (dEqSymm (dPairLeftRight sEnd))
      (dCongPair (.axRefl _) (dEqSymm (dPairLeftRight (.app .right sEnd))))
  have hFix : Deriv (.eq (.app memStepComb sEnd) sEnd) :=
    dEqTrans4
      (dCongApp memStepComb (dEqTrans hSplit
        (dCongPair (.axRefl _) (dCongPair (dMemIterEmpty x l f) (.axRefl _)))))
      (dMemStepNil (.app .left sEnd) (.app .right (.app .right sEnd)))
      (dCongPair (.axRefl _) (dCongPair (dEqSymm (dMemIterEmpty x l f)) (.axRefl _)))
      (dEqSymm hSplit)
  exact dEqTrans (dIterAdd memStepComb _ l m) (.mp (dIterFixed memStepComb sEnd m) hFix)

/-- Once the found flag is `O`, `iterComb memStepComb` preserves `found = O`. -/
public def dMemIterFoundZero (x l n : Term) :
    Deriv (.eq (.app .right (.app .right
      (.app (iterComb memStepComb) (.pair (.pair x (.pair l .zero)) n)))) .zero) := by
  let xV := Term.var 1
  let lV := Term.var 2
  let nV := Term.var 0
  let st (t : Term) : Term := .app (iterComb memStepComb) (.pair (.pair xV (.pair lV .zero)) t)
  let A : Formula := .eq (.app .right (.app .right (st nV))) .zero
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · exact dEqTrans3 (dCongApp .right (dCongApp .right (dIterZero memStepComb _)))
        (dCongApp .right (.axRightPair xV _)) (.axRightPair lV .zero)
    · have hSplit : Deriv (.eq (st nV)
          (.pair (.app .left (st nV)) (.pair (.app .left (.app .right (st nV)))
            (.app .right (.app .right (st nV)))))) :=
        dEqTrans (dEqSymm (dPairLeftRight (st nV)))
          (dCongPair (.axRefl _) (dEqSymm (dPairLeftRight (.app .right (st nV)))))
      exact DerivCtx.eqTrans3
        (DerivCtx.congApp .right (DerivCtx.congApp .right
          (.ofDeriv (dIterSucc memStepComb _ nV))))
        (DerivCtx.congApp .right (DerivCtx.congApp .right (DerivCtx.congApp memStepComb
          (DerivCtx.eqTrans (.ofDeriv hSplit)
            (DerivCtx.congPair (.eqRefl _) (DerivCtx.congPair (.eqRefl _) .hyp0))))))
        (.ofDeriv (dMemStepFound _ _))
  exact hInd.subst3 n x l

/-- Membership of the head element: `memComb ⟨x, cons h t⟩ = O` whenever `h = x`. -/
public def dMemHead (x h t : Term) :
    Deriv (.imp (.eq h x) (.eq (.app memComb (.pair x (consTerm h t))) .zero)) := by
  let Γ : List Formula := [.eq h x]
  have hEq0 : DerivCtx Γ (.eq (.app eq0Comb (.pair h x)) .zero) :=
    .mp (.ofDeriv (dEq0True h x)) .hyp0
  have hIf : DerivCtx Γ (.eq (.app ifZeroComb (.pair (.pair .zero (.succ .zero))
      (.app eq0Comb (.pair h x)))) .zero) :=
    DerivCtx.eqTrans (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) hEq0))
      (.ofDeriv (dIfZeroZero .zero (.succ .zero)))
  exact (DerivCtx.eqTrans4 (.ofDeriv (dAbstract2 _ rfl x (consTerm h t)))
    (DerivCtx.congApp .right (DerivCtx.congApp .right
      (.ofDeriv (dIterSuccLeft memStepComb _ (.pair h t)))))
    (DerivCtx.congApp .right (DerivCtx.congApp .right
      (DerivCtx.congApp (iterComb memStepComb) (DerivCtx.congPair
        (DerivCtx.eqTrans (.ofDeriv (dMemStepCons x h t (.succ .zero)))
          (DerivCtx.congPair (.eqRefl x) (DerivCtx.congPair (.eqRefl t) hIf)))
        (.eqRefl (.pair h t))))))
    (.ofDeriv (dMemIterFoundZero x t (.pair h t)))).deduct.toDeriv

/-- `memComb ⟨x, O⟩ = s O` in `T`. -/
public def dMemNil (x : Term) :
    Deriv (.eq (.app memComb (.pair x .zero)) (.succ .zero)) :=
  dEqTrans4 (dAbstract2 _ rfl x .zero)
    (dCongApp .right (dCongApp .right (dIterZero memStepComb _)))
    (dCongApp .right (.axRightPair x (.pair .zero (.succ .zero))))
    (.axRightPair .zero (.succ .zero))

/-- Head-mismatch reduction for `memComb`:
`h ≠ x ⊃ memComb ⟨x, cons h t⟩ = memComb ⟨x, t⟩` in `T`. -/
public def dMemConsNe (x h t : Term) :
    Deriv (.imp (.neg (.eq h x))
      (.eq (.app memComb (.pair x (consTerm h t))) (.app memComb (.pair x t)))) := by
  let Γ : List Formula := [.neg (.eq h x)]
  have hEqNe : DerivCtx Γ (.neg (.eq (.app eq0Comb (.pair h x)) .zero)) :=
    DerivCtx.negIntro (.mp (.ofDeriv (dEq0False h x)) .hyp0) .hyp1
  have hIf : DerivCtx Γ (.eq (.app ifZeroComb (.pair (.pair .zero (.succ .zero))
      (.app eq0Comb (.pair h x)))) (.succ .zero)) :=
    .mp (.ofDeriv (dIfZeroNeZero .zero (.succ .zero) _)) hEqNe
  have htLe : Deriv (.eq (.app subComb (.pair t (.pair h t))) .zero) := by
    have h1 : Deriv (.eq (.app subComb (.pair t (.app addComb (.pair h t)))) .zero) :=
      dEqTrans (dCongApp subComb (dCongPair (.axRefl t) (dAddComm h t))) (dSubLeAdd t h)
    exact .mp (.mp (dLeTrans t (.app addComb (.pair h t)) (.pair h t)) h1) (dAddLePair h t)
  have hPairEq : Deriv (.eq (.app addComb (.pair t (.app subComb (.pair (.pair h t) t))))
      (.pair h t)) :=
    .mp (dLeAddSub t (.pair h t)) htLe
  have hStep1 : DerivCtx Γ (.eq (.app memComb (.pair x (consTerm h t)))
      (.app .right (.app .right (.app (iterComb memStepComb)
        (.pair (.pair x (.pair t (.succ .zero))) (.pair h t)))))) :=
    DerivCtx.eqTrans3 (.ofDeriv (dAbstract2 _ rfl x (consTerm h t)))
      (DerivCtx.congApp .right (DerivCtx.congApp .right
        (.ofDeriv (dIterSuccLeft memStepComb _ (.pair h t)))))
      (DerivCtx.congApp .right (DerivCtx.congApp .right
        (DerivCtx.congApp (iterComb memStepComb) (DerivCtx.congPair
          (DerivCtx.eqTrans (.ofDeriv (dMemStepCons x h t (.succ .zero)))
            (DerivCtx.congPair (.eqRefl x) (DerivCtx.congPair (.eqRefl t) hIf)))
          (.eqRefl (.pair h t))))))
  have hStep2 : Deriv (.eq (.app .right (.app .right (.app (iterComb memStepComb)
      (.pair (.pair x (.pair t (.succ .zero))) (.pair h t)))))
      (.app memComb (.pair x t))) :=
    dEqTrans3
      (dCongApp .right (dCongApp .right (dCongApp (iterComb memStepComb)
        (dCongPair (.axRefl _) (dEqSymm hPairEq)))))
      (dCongApp .right (dCongApp .right (dMemIterExtra x t (.succ .zero) _)))
      (dEqSymm (dAbstract2 _ rfl x t))
  exact (DerivCtx.eqTrans hStep1 (.ofDeriv hStep2)).deduct.toDeriv

/-- Membership monotonicity under cons: `memComb ⟨x, t⟩ = O ⊃ memComb ⟨x, cons h t⟩ = O`. -/
public def dMemTail (x h t : Term) :
    Deriv (.imp (.eq (.app memComb (.pair x t)) .zero)
      (.eq (.app memComb (.pair x (consTerm h t))) .zero)) := by
  refine (DerivCtx.byCases (P := .eq h x) ?_ ?_).deduct.toDeriv
  · exact .mp (.ofDeriv (dMemHead x h t)) .hyp0
  · let Γ : List Formula := [.neg (.eq h x), .eq (.app memComb (.pair x t)) .zero]
    have hEqNe : DerivCtx Γ (.neg (.eq (.app eq0Comb (.pair h x)) .zero)) :=
      DerivCtx.negIntro (.mp (.ofDeriv (dEq0False h x)) .hyp0) .hyp1
    have hIf : DerivCtx Γ (.eq (.app ifZeroComb (.pair (.pair .zero (.succ .zero))
        (.app eq0Comb (.pair h x)))) (.succ .zero)) :=
      .mp (.ofDeriv (dIfZeroNeZero .zero (.succ .zero) _)) hEqNe
    have htLe : Deriv (.eq (.app subComb (.pair t (.pair h t))) .zero) := by
      have h1 : Deriv (.eq (.app subComb (.pair t (.app addComb (.pair h t)))) .zero) :=
        dEqTrans (dCongApp subComb (dCongPair (.axRefl t) (dAddComm h t))) (dSubLeAdd t h)
      exact .mp (.mp (dLeTrans t (.app addComb (.pair h t)) (.pair h t)) h1) (dAddLePair h t)
    have hPairEq : Deriv (.eq (.app addComb (.pair t (.app subComb (.pair (.pair h t) t))))
        (.pair h t)) :=
      .mp (dLeAddSub t (.pair h t)) htLe
    have hStep1 : DerivCtx Γ (.eq (.app memComb (.pair x (consTerm h t)))
        (.app .right (.app .right (.app (iterComb memStepComb)
          (.pair (.pair x (.pair t (.succ .zero))) (.pair h t)))))) :=
      DerivCtx.eqTrans3 (.ofDeriv (dAbstract2 _ rfl x (consTerm h t)))
        (DerivCtx.congApp .right (DerivCtx.congApp .right
          (.ofDeriv (dIterSuccLeft memStepComb _ (.pair h t)))))
        (DerivCtx.congApp .right (DerivCtx.congApp .right
          (DerivCtx.congApp (iterComb memStepComb) (DerivCtx.congPair
            (DerivCtx.eqTrans (.ofDeriv (dMemStepCons x h t (.succ .zero)))
              (DerivCtx.congPair (.eqRefl x) (DerivCtx.congPair (.eqRefl t) hIf)))
            (.eqRefl (.pair h t))))))
    have hStep2 : Deriv (.eq (.app .right (.app .right (.app (iterComb memStepComb)
        (.pair (.pair x (.pair t (.succ .zero))) (.pair h t)))))
        (.app memComb (.pair x t))) :=
      dEqTrans3
        (dCongApp .right (dCongApp .right (dCongApp (iterComb memStepComb)
          (dCongPair (.axRefl _) (dEqSymm hPairEq)))))
        (dCongApp .right (dCongApp .right (dMemIterExtra x t (.succ .zero) _)))
        (dEqSymm (dAbstract2 _ rfl x t))
    exact DerivCtx.eqTrans3 hStep1 (.ofDeriv hStep2) .hyp1

/-- Meta-level exact characterization of `memComb` on encoded lists. -/
public theorem evalFun_memComb_eq_zero_iff (x : Nat) (l : List Nat) :
    evalFun memComb (cantorPair x (encodeList l)) = 0 ↔ x ∈ l := by
  have hIterAux : ∀ (n : Nat) (xs : List Nat) (f : Nat),
      xs.length ≤ n →
      (cantorRight (cantorRight (natIter (evalFun memStepComb) n
        (cantorPair x (cantorPair (encodeList xs) f)))) = 0 ↔ (x ∈ xs ∨ f = 0)) := by
    intro n
    induction n with
    | zero =>
      intro xs f hlen
      have hxs : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hxs
      simp only [natIter_zero, cantorRight_cantorPair, List.not_mem_nil, false_or]
    | succ n ih =>
      intro xs f hlen
      rw [natIter_succ_left]
      cases xs with
      | nil =>
        have hnil := (dMemStepNil (numeral x) (numeral f)).sound (fun _ ↦ 0)
        simp only [evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_zero,
          evalTerm_numeral] at hnil
        rw [encodeList_nil, hnil]
        simpa only [encodeList_nil] using ih [] f (Nat.zero_le _)
      | cons h t =>
        have hstep :=
          (dMemStepCons (numeral x) (numeral h) (numeral (encodeList t)) (numeral f)).sound
            (fun _ ↦ 0)
        simp only [evalForm_eq, evalTerm_app, evalTerm_pair, consTerm, evalTerm_succ,
          evalTerm_zero, evalTerm_numeral, evalFun_eq0Comb, evalFun_ifZeroComb] at hstep
        rw [encodeList_cons, consCode_eq, hstep]
        have hlen' : t.length ≤ n := by simp only [List.length_cons] at hlen; omega
        rw [ih t _ hlen']
        simp only [List.mem_cons]
        by_cases hxh : x = h
        · subst hxh
          simp only [Nat.sub_self, Nat.add_zero, ↓reduceIte, or_true, true_or]
        · have hne : (h - x) + (x - h) ≠ 0 := by omega
          simp only [hne, ↓reduceIte, hxh, false_or]
  have hLenLe : l.length ≤ encodeList l := by
    induction l with
    | nil => simp only [List.length_nil, encodeList_nil, Nat.le_refl]
    | cons h t ih =>
      simp only [List.length_cons, encodeList_cons, consCode_eq]
      have hr := right_le_cantorPair h (encodeList t)
      omega
  have hUnf := (dAbstract2 (.app .right (.app .right (.app (iterComb memStepComb)
    (.pair (.pair (.var 0) (.pair (.var 1) (.succ .zero))) (.var 1))))) rfl
    (numeral x) (numeral (encodeList l))).sound (fun _ ↦ 0)
  simp only [evalForm_eq, evalTerm_app, evalTerm_pair, evalTerm_succ, evalTerm_zero,
    evalTerm_numeral, Term.subst2_app, Term.subst2_pair, Term.subst2_succ, Term.subst2_zero,
    Term.subst2_var0, Term.subst2_var1, evalFun_right, evalFun_iterComb] at hUnf
  change evalFun memComb (cantorPair x (encodeList l)) = 0 ↔ x ∈ l
  rw [show evalFun memComb (cantorPair x (encodeList l)) =
    cantorRight (cantorRight (natIter (evalFun memStepComb) (encodeList l)
      (cantorPair x (cantorPair (encodeList l) 1)))) from hUnf]
  rw [hIterAux (encodeList l) l 1 hLenLe]
  simp only [Nat.one_ne_zero, or_false]

end Papers.arxiv_2606_12462
