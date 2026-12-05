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

public import Papers.arxiv_2606_12462.Verifier

/-!
# Internalized Computation Evaluation: Theorem 12 and `Σ₁`-Completeness

This module proves Theorem 12 (`arXiv:2606.12462`, Section 6): for every combinator `f : Fun`,
there is an object combinator `derivBuilder f : Fun` (`D_f ∈ Fun_1`) such that for every term `x`,
`T ⊢ thComb (derivBuilder f · x) = code (f · num(x) = num(f · x))`.

As an immediate corollary, we obtain `dSigma1Complete` (Step 4 of the sorites descent):
`T ⊢ (f · x = O) ⊃ thComb (derivBuilder f · x) = code (f · num(x) = O)`.
-/

namespace Papers.arxiv_2606_12462

public section

/-! ### Section 1: Internal Proof-Building Helpers for Equality Reasoning -/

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

/-- `isFunComb (numeral (codeFun f)) = O` inside `T`. -/
public def dIsFunCode (f : Fun) : Deriv (.eq (.app isFunComb (numeral (codeFun f))) .zero) :=
  dEqTrans (evalFun_numeral isFunComb (codeFun f))
    (by rw [evalFun_isFunComb_codeFun f]; exact .axRefl .zero)

private def dCodeFunZero : Deriv (.eq (numeral (codeFun .zero)) codeFunZeroTerm) := by
  rw [codeFun_zero]
  exact dEqSymm (dTagTermNumeral 0 0)

private def dCodeFunSucc : Deriv (.eq (numeral (codeFun .succ)) codeFunSuccTerm) := by
  rw [codeFun_succ]
  exact dEqSymm (dTagTermNumeral 1 0)

private def dCodeFunLeft : Deriv (.eq (numeral (codeFun .left)) codeFunLeftTerm) := by
  rw [codeFun_left]
  exact dEqSymm (dTagTermNumeral 2 0)

private def dCodeFunRight : Deriv (.eq (numeral (codeFun .right)) codeFunRightTerm) := by
  rw [codeFun_right]
  exact dEqSymm (dTagTermNumeral 3 0)

private def dCodeFunPair (f g : Fun) :
    Deriv (.eq (numeral (codeFun (.pair f g)))
      (codeFunPairTerm (numeral (codeFun f)) (numeral (codeFun g)))) := by
  rw [codeFun_pair]
  exact dEqTrans (dEqSymm (dTagTermNumeral 4 (cantorPair (codeFun f) (codeFun g))))
    (dCongSucc (dCongPair (.axRefl _) (dEqSymm (dPairNumeral (codeFun f) (codeFun g)))))

private def dCodeFunComp (f g : Fun) :
    Deriv (.eq (numeral (codeFun (.comp f g)))
      (codeFunCompTerm (numeral (codeFun f)) (numeral (codeFun g)))) := by
  rw [codeFun_comp]
  exact dEqTrans (dEqSymm (dTagTermNumeral 5 (cantorPair (codeFun f) (codeFun g))))
    (dCongSucc (dCongPair (.axRefl _) (dEqSymm (dPairNumeral (codeFun f) (codeFun g)))))

private def dCodeFunPrec (f g : Fun) :
    Deriv (.eq (numeral (codeFun (.prec f g)))
      (codeFunPrecTerm (numeral (codeFun f)) (numeral (codeFun g)))) := by
  rw [codeFun_prec]
  exact dEqTrans (dEqSymm (dTagTermNumeral 6 (cantorPair (codeFun f) (codeFun g))))
    (dCongSucc (dCongPair (.axRefl _) (dEqSymm (dPairNumeral (codeFun f) (codeFun g)))))

private def dThMkAxSucc {spec res : Term} (hAx : Deriv (.eq (.app axComb spec) (.succ res))) :
    Deriv (.eq (.app thComb (.app mkAxComb spec)) (.succ res)) :=
  dEqTrans (.mp (dThMkAx spec) (DerivCtx.negIntro
      (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv hAx)) .hyp0) (.succNeZero res)).toDeriv)
    hAx

/-- Proof-building combinator for `t = t`. -/
public def mkReflComb : Fun :=
  abstract (.app mkAxComb (.pair (numeral 3) (.var 0)))

/-- Proof-building combinator for symmetry: `⟨d, ⟨ca, cb⟩⟩ ↦ (cb = ca)`. -/
public def mkSymmComb : Fun :=
  let d := Term.var 0
  let ca := Term.app .left (.var 1)
  let cb := Term.app .right (.var 1)
  abstract2 (.app mkMPComb (.pair (.pair d (.app mkAxComb (.pair (numeral 4) (.pair ca cb))))
    (.pair (codeFormEqTerm ca cb) (codeFormEqTerm cb ca))))

/-- Proof-building combinator for transitivity: `⟨⟨d₁, d₂⟩, ⟨ca, ⟨cb, cc⟩⟩⟩ ↦ (ca = cc)`. -/
public def mkTransComb : Fun :=
  let d₁ := Term.app .left (.var 0)
  let d₂ := Term.app .right (.var 0)
  let ca := Term.app .left (.var 1)
  let cb := Term.app .left (.app .right (.var 1))
  let cc := Term.app .right (.app .right (.var 1))
  let ax := Term.app mkAxComb (.pair (numeral 5) (.pair ca (.pair cb cc)))
  let step1 := Term.app mkMPComb (.pair (.pair d₁ ax)
    (.pair (codeFormEqTerm ca cb) (codeFormImpTerm (codeFormEqTerm cb cc) (codeFormEqTerm ca cc))))
  abstract2 (.app mkMPComb (.pair (.pair d₂ step1)
    (.pair (codeFormEqTerm cb cc) (codeFormEqTerm ca cc))))

/-- Proof-building combinator for successor congruence: `⟨d, ⟨ca, cb⟩⟩ ↦ (s ca = s cb)`. -/
public def mkCongSuccComb : Fun :=
  let d := Term.var 0
  let ca := Term.app .left (.var 1)
  let cb := Term.app .right (.var 1)
  abstract2 (.app mkMPComb (.pair (.pair d (.app mkAxComb (.pair (numeral 6) (.pair ca cb))))
    (.pair (codeFormEqTerm ca cb)
      (codeFormEqTerm (codeTermSuccTerm ca) (codeTermSuccTerm cb)))))

/-- Proof-building combinator for pair congruence: `⟨⟨d₁, d₂⟩, ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩⟩`. -/
public def mkCongPairComb : Fun :=
  let d₁ := Term.app .left (.var 0)
  let d₂ := Term.app .right (.var 0)
  let a₁ := Term.app .left (.app .left (.var 1))
  let b₁ := Term.app .right (.app .left (.var 1))
  let a₂ := Term.app .left (.app .right (.var 1))
  let b₂ := Term.app .right (.app .right (.var 1))
  let ax := Term.app mkAxComb (.pair (numeral 7) (.pair (.pair a₁ b₁) (.pair a₂ b₂)))
  let eqP := codeFormEqTerm (codeTermPairTerm a₁ a₂) (codeTermPairTerm b₁ b₂)
  let step1 := Term.app mkMPComb (.pair (.pair d₁ ax)
    (.pair (codeFormEqTerm a₁ b₁) (codeFormImpTerm (codeFormEqTerm a₂ b₂) eqP)))
  abstract2 (.app mkMPComb (.pair (.pair d₂ step1) (.pair (codeFormEqTerm a₂ b₂) eqP)))

/-- Proof-building combinator for application congruence: `⟨d, ⟨cf, ⟨ca, cb⟩⟩⟩`. -/
public def mkCongAppComb : Fun :=
  let d := Term.var 0
  let cf := Term.app .left (.var 1)
  let ca := Term.app .left (.app .right (.var 1))
  let cb := Term.app .right (.app .right (.var 1))
  let ax := Term.app mkAxComb (.pair (numeral 8) (.pair cf (.pair ca cb)))
  abstract2 (.app mkMPComb (.pair (.pair d ax)
    (.pair (codeFormEqTerm ca cb)
      (codeFormEqTerm (codeTermAppTerm cf ca) (codeTermAppTerm cf cb)))))

/-- Soundness of `mkReflComb` in `T`. -/
public def dThMkRefl (ct : Term) (ht : Deriv (.eq (.app isTermComb ct) .zero)) :
    Deriv (.eq (.app thComb (.app mkReflComb ct)) (codeFormEqTerm ct ct)) := by
  have hAbs : Deriv (.eq (.app mkReflComb ct) (.app mkAxComb (.pair (numeral 3) ct))) := by
    have h := dAbstract (.app mkAxComb (.pair (numeral 3) (.var 0))) rfl ct
    simpa only [mkReflComb, Term.subst_zero, Term.subst_var, Term.subst_succ, Term.subst_pair,
      Term.subst_app, ↓reduceIte, eval_numeral_subst] using h
  exact dEqTrans (dCongApp thComb hAbs) (dThMkAxSucc (dAxRefl ct ht))

/-- Soundness of `mkSymmComb` in `T`. -/
public def dThMkSymm (d ca cb : Term)
    (ha : Deriv (.eq (.app isTermComb ca) .zero))
    (hb : Deriv (.eq (.app isTermComb cb) .zero)) :
    Deriv (.imp (.eq (.app thComb d) (codeFormEqTerm ca cb))
      (.eq (.app thComb (.app mkSymmComb (.pair d (.pair ca cb)))) (codeFormEqTerm cb ca))) := by
  have hAbs : Deriv (.eq (.app mkSymmComb (.pair d (.pair ca cb)))
      (.app mkMPComb (.pair (.pair d (.app mkAxComb (.pair (numeral 4) (.pair ca cb))))
        (.pair (codeFormEqTerm ca cb) (codeFormEqTerm cb ca))))) := by
    have h := dAbstract2 (.app mkMPComb (.pair (.pair (.var 0)
      (.app mkAxComb (.pair (numeral 4) (.pair (.app .left (.var 1)) (.app .right (.var 1))))))
      (.pair (codeFormEqTerm (.app .left (.var 1)) (.app .right (.var 1)))
        (codeFormEqTerm (.app .right (.var 1)) (.app .left (.var 1)))))) rfl d (.pair ca cb)
    change Deriv (.eq (.app mkSymmComb (.pair d (.pair ca cb))) _) at h
    simp only [codeFormEqTerm_subst2, Term.subst2_var0, Term.subst2_var1, Term.subst2_pair,
      Term.subst2_app, eval_numeral_subst2] at h
    have hL := Deriv.axLeftPair ca cb
    have hR := Deriv.axRightPair ca cb
    exact dEqTrans h (dCongApp mkMPComb (dCongPair
      (dCongPair (.axRefl d) (dCongApp mkAxComb (dCongPair (.axRefl _) (dCongPair hL hR))))
      (dCongPair (dCongSucc (dCongPair (.axRefl _) (dCongPair hL hR)))
        (dCongSucc (dCongPair (.axRefl _) (dCongPair hR hL))))))
  have hAx := dThMkAxSucc (dAxSymm ca cb ha hb)
  exact (DerivCtx.eqTrans (DerivCtx.congApp thComb (.ofDeriv hAbs))
    (.mp (.mp (.mp (.ofDeriv (dThMkMP d _ (codeFormEqTerm ca cb) (codeFormEqTerm cb ca)))
      (.succNeZero _)) .hyp0) (.ofDeriv hAx))).deduct.toDeriv

/-- Soundness of `mkTransComb` in `T`. -/
public def dThMkTrans (d₁ d₂ ca cb cc : Term)
    (ha : Deriv (.eq (.app isTermComb ca) .zero))
    (hb : Deriv (.eq (.app isTermComb cb) .zero))
    (hc : Deriv (.eq (.app isTermComb cc) .zero)) :
    Deriv (.imp (.eq (.app thComb d₁) (codeFormEqTerm ca cb))
      (.imp (.eq (.app thComb d₂) (codeFormEqTerm cb cc))
        (.eq (.app thComb (.app mkTransComb (.pair (.pair d₁ d₂) (.pair ca (.pair cb cc)))))
          (codeFormEqTerm ca cc)))) := by
  let ax := Term.app mkAxComb (.pair (numeral 5) (.pair ca (.pair cb cc)))
  let step1 := Term.app mkMPComb (.pair (.pair d₁ ax)
    (.pair (codeFormEqTerm ca cb) (codeFormImpTerm (codeFormEqTerm cb cc) (codeFormEqTerm ca cc))))
  have hAbs : Deriv (.eq (.app mkTransComb (.pair (.pair d₁ d₂) (.pair ca (.pair cb cc))))
      (.app mkMPComb (.pair (.pair d₂ step1)
        (.pair (codeFormEqTerm cb cc) (codeFormEqTerm ca cc))))) := by
    have h := dAbstract2 (.app mkMPComb (.pair (.pair (.app .right (.var 0))
      (.app mkMPComb (.pair (.pair (.app .left (.var 0))
        (.app mkAxComb (.pair (numeral 5) (.pair (.app .left (.var 1))
          (.pair (.app .left (.app .right (.var 1))) (.app .right (.app .right (.var 1))))))))
        (.pair (codeFormEqTerm (.app .left (.var 1)) (.app .left (.app .right (.var 1))))
          (codeFormImpTerm (codeFormEqTerm (.app .left (.app .right (.var 1)))
            (.app .right (.app .right (.var 1))))
            (codeFormEqTerm (.app .left (.var 1)) (.app .right (.app .right (.var 1)))))))))
      (.pair (codeFormEqTerm (.app .left (.app .right (.var 1)))
        (.app .right (.app .right (.var 1))))
        (codeFormEqTerm (.app .left (.var 1)) (.app .right (.app .right (.var 1))))))) rfl
      (.pair d₁ d₂) (.pair ca (.pair cb cc))
    change Deriv (.eq (.app mkTransComb (.pair (.pair d₁ d₂) (.pair ca (.pair cb cc)))) _) at h
    simp only [codeFormEqTerm_subst2, codeFormImpTerm_subst2, Term.subst2_var0, Term.subst2_var1,
      Term.subst2_pair, Term.subst2_app, eval_numeral_subst2] at h
    have hd1 := Deriv.axLeftPair d₁ d₂
    have hd2 := Deriv.axRightPair d₁ d₂
    have hA := Deriv.axLeftPair ca (.pair cb cc)
    have hR := Deriv.axRightPair ca (.pair cb cc)
    have hB := dEqTrans (dCongApp .left hR) (.axLeftPair cb cc)
    have hC := dEqTrans (dCongApp .right hR) (.axRightPair cb cc)
    have hAB := dCongSucc (dCongPair (.axRefl (numeral 2)) (dCongPair hA hB))
    have hBC := dCongSucc (dCongPair (.axRefl (numeral 2)) (dCongPair hB hC))
    have hAC := dCongSucc (dCongPair (.axRefl (numeral 2)) (dCongPair hA hC))
    exact dEqTrans h (dCongApp mkMPComb (dCongPair
      (dCongPair hd2 (dCongApp mkMPComb (dCongPair
        (dCongPair hd1 (dCongApp mkAxComb (dCongPair (.axRefl (numeral 5))
          (dCongPair hA (dCongPair hB hC)))))
        (dCongPair hAB (dCongSucc (dCongPair (.axRefl (numeral 4)) (dCongPair hBC hAC)))))))
      (dCongPair hBC hAC)))
  have hAx := dThMkAxSucc (dAxTrans ca cb cc ha hb hc)
  let Γ : List Formula :=
    [.eq (.app thComb d₂) (codeFormEqTerm cb cc), .eq (.app thComb d₁) (codeFormEqTerm ca cb)]
  have hS1 : DerivCtx Γ (.eq (.app thComb step1)
      (codeFormImpTerm (codeFormEqTerm cb cc) (codeFormEqTerm ca cc))) :=
    .mp (.mp (.mp (.ofDeriv (dThMkMP d₁ ax (codeFormEqTerm ca cb) _)) (.succNeZero _)) .hyp1)
      (.ofDeriv hAx)
  exact (DerivCtx.eqTrans (DerivCtx.congApp thComb (.ofDeriv hAbs))
    (.mp (.mp (.mp (.ofDeriv (dThMkMP d₂ step1 (codeFormEqTerm cb cc) (codeFormEqTerm ca cc)))
      (.succNeZero _)) .hyp0) hS1)).deduct.deduct.toDeriv

/-- Soundness of `mkCongSuccComb` in `T`. -/
public def dThMkCongSucc (d ca cb : Term)
    (ha : Deriv (.eq (.app isTermComb ca) .zero))
    (hb : Deriv (.eq (.app isTermComb cb) .zero)) :
    Deriv (.imp (.eq (.app thComb d) (codeFormEqTerm ca cb))
      (.eq (.app thComb (.app mkCongSuccComb (.pair d (.pair ca cb))))
        (codeFormEqTerm (codeTermSuccTerm ca) (codeTermSuccTerm cb)))) := by
  have hAbs : Deriv (.eq (.app mkCongSuccComb (.pair d (.pair ca cb)))
      (.app mkMPComb (.pair (.pair d (.app mkAxComb (.pair (numeral 6) (.pair ca cb))))
        (.pair (codeFormEqTerm ca cb)
          (codeFormEqTerm (codeTermSuccTerm ca) (codeTermSuccTerm cb)))))) := by
    have h := dAbstract2 (.app mkMPComb (.pair (.pair (.var 0)
      (.app mkAxComb (.pair (numeral 6) (.pair (.app .left (.var 1)) (.app .right (.var 1))))))
      (.pair (codeFormEqTerm (.app .left (.var 1)) (.app .right (.var 1)))
        (codeFormEqTerm (codeTermSuccTerm (.app .left (.var 1)))
          (codeTermSuccTerm (.app .right (.var 1))))))) rfl d (.pair ca cb)
    change Deriv (.eq (.app mkCongSuccComb (.pair d (.pair ca cb))) _) at h
    simp only [codeFormEqTerm_subst2, codeTermSuccTerm_subst2, Term.subst2_var0, Term.subst2_var1,
      Term.subst2_pair, Term.subst2_app, eval_numeral_subst2] at h
    have hL := Deriv.axLeftPair ca cb
    have hR := Deriv.axRightPair ca cb
    exact dEqTrans h (dCongApp mkMPComb (dCongPair
      (dCongPair (.axRefl d) (dCongApp mkAxComb (dCongPair (.axRefl _) (dCongPair hL hR))))
      (dCongPair (dCongSucc (dCongPair (.axRefl _) (dCongPair hL hR)))
        (dCongSucc (dCongPair (.axRefl _) (dCongPair
          (dCongSucc (dCongPair (.axRefl _) hL)) (dCongSucc (dCongPair (.axRefl _) hR))))))))
  have hAx := dThMkAxSucc (dAxCongSucc ca cb ha hb)
  exact (DerivCtx.eqTrans (DerivCtx.congApp thComb (.ofDeriv hAbs))
    (.mp (.mp (.mp (.ofDeriv (dThMkMP d _ (codeFormEqTerm ca cb) _))
      (.succNeZero _)) .hyp0) (.ofDeriv hAx))).deduct.toDeriv

/-- Soundness of `mkCongPairComb` in `T`. -/
public def dThMkCongPair (d₁ d₂ a₁ b₁ a₂ b₂ : Term)
    (ha₁ : Deriv (.eq (.app isTermComb a₁) .zero))
    (hb₁ : Deriv (.eq (.app isTermComb b₁) .zero))
    (ha₂ : Deriv (.eq (.app isTermComb a₂) .zero))
    (hb₂ : Deriv (.eq (.app isTermComb b₂) .zero)) :
    Deriv (.imp (.eq (.app thComb d₁) (codeFormEqTerm a₁ b₁))
      (.imp (.eq (.app thComb d₂) (codeFormEqTerm a₂ b₂))
        (.eq (.app thComb (.app mkCongPairComb
            (.pair (.pair d₁ d₂) (.pair (.pair a₁ b₁) (.pair a₂ b₂)))))
          (codeFormEqTerm (codeTermPairTerm a₁ a₂) (codeTermPairTerm b₁ b₂))))) := by
  let ax := Term.app mkAxComb (.pair (numeral 7) (.pair (.pair a₁ b₁) (.pair a₂ b₂)))
  let eqP := codeFormEqTerm (codeTermPairTerm a₁ a₂) (codeTermPairTerm b₁ b₂)
  let step1 := Term.app mkMPComb (.pair (.pair d₁ ax)
    (.pair (codeFormEqTerm a₁ b₁) (codeFormImpTerm (codeFormEqTerm a₂ b₂) eqP)))
  have hAbs : Deriv (.eq (.app mkCongPairComb
      (.pair (.pair d₁ d₂) (.pair (.pair a₁ b₁) (.pair a₂ b₂))))
      (.app mkMPComb (.pair (.pair d₂ step1) (.pair (codeFormEqTerm a₂ b₂) eqP)))) := by
    have h := dAbstract2 (.app mkMPComb (.pair (.pair (.app .right (.var 0))
      (.app mkMPComb (.pair (.pair (.app .left (.var 0))
        (.app mkAxComb (.pair (numeral 7) (.pair
          (.pair (.app .left (.app .left (.var 1))) (.app .right (.app .left (.var 1))))
          (.pair (.app .left (.app .right (.var 1))) (.app .right (.app .right (.var 1))))))))
        (.pair (codeFormEqTerm (.app .left (.app .left (.var 1)))
          (.app .right (.app .left (.var 1))))
          (codeFormImpTerm
            (codeFormEqTerm (.app .left (.app .right (.var 1)))
              (.app .right (.app .right (.var 1))))
            (codeFormEqTerm
              (codeTermPairTerm (.app .left (.app .left (.var 1)))
                (.app .left (.app .right (.var 1))))
              (codeTermPairTerm (.app .right (.app .left (.var 1)))
                (.app .right (.app .right (.var 1))))))))))
      (.pair (codeFormEqTerm (.app .left (.app .right (.var 1)))
        (.app .right (.app .right (.var 1))))
        (codeFormEqTerm
          (codeTermPairTerm (.app .left (.app .left (.var 1))) (.app .left (.app .right (.var 1))))
          (codeTermPairTerm (.app .right (.app .left (.var 1)))
            (.app .right (.app .right (.var 1)))))))) rfl
      (.pair d₁ d₂) (.pair (.pair a₁ b₁) (.pair a₂ b₂))
    change Deriv (.eq (.app mkCongPairComb
      (.pair (.pair d₁ d₂) (.pair (.pair a₁ b₁) (.pair a₂ b₂)))) _) at h
    simp only [codeFormEqTerm_subst2, codeFormImpTerm_subst2, codeTermPairTerm_subst2,
      Term.subst2_var0, Term.subst2_var1, Term.subst2_pair, Term.subst2_app,
        eval_numeral_subst2] at h
    have hd1 := Deriv.axLeftPair d₁ d₂
    have hd2 := Deriv.axRightPair d₁ d₂
    have hL := Deriv.axLeftPair (.pair a₁ b₁) (.pair a₂ b₂)
    have hR := Deriv.axRightPair (.pair a₁ b₁) (.pair a₂ b₂)
    have hA1 := dEqTrans (dCongApp .left hL) (.axLeftPair a₁ b₁)
    have hB1 := dEqTrans (dCongApp .right hL) (.axRightPair a₁ b₁)
    have hA2 := dEqTrans (dCongApp .left hR) (.axLeftPair a₂ b₂)
    have hB2 := dEqTrans (dCongApp .right hR) (.axRightPair a₂ b₂)
    have hE1 := dCongSucc (dCongPair (.axRefl (numeral 2)) (dCongPair hA1 hB1))
    have hE2 := dCongSucc (dCongPair (.axRefl (numeral 2)) (dCongPair hA2 hB2))
    have hEP := dCongSucc (dCongPair (.axRefl (numeral 2)) (dCongPair
      (dCongSucc (dCongPair (.axRefl (numeral 3)) (dCongPair hA1 hA2)))
      (dCongSucc (dCongPair (.axRefl (numeral 3)) (dCongPair hB1 hB2)))))
    exact dEqTrans h (dCongApp mkMPComb (dCongPair
      (dCongPair hd2 (dCongApp mkMPComb (dCongPair
        (dCongPair hd1 (dCongApp mkAxComb (dCongPair (.axRefl (numeral 7))
          (dCongPair (dCongPair hA1 hB1) (dCongPair hA2 hB2)))))
        (dCongPair hE1 (dCongSucc (dCongPair (.axRefl (numeral 4)) (dCongPair hE2 hEP)))))))
      (dCongPair hE2 hEP)))
  have hAx := dThMkAxSucc (dAxCongPair a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂)
  let Γ : List Formula :=
    [.eq (.app thComb d₂) (codeFormEqTerm a₂ b₂), .eq (.app thComb d₁) (codeFormEqTerm a₁ b₁)]
  have hS1 : DerivCtx Γ (.eq (.app thComb step1) (codeFormImpTerm (codeFormEqTerm a₂ b₂) eqP)) :=
    .mp (.mp (.mp (.ofDeriv (dThMkMP d₁ ax (codeFormEqTerm a₁ b₁) _)) (.succNeZero _)) .hyp1)
      (.ofDeriv hAx)
  exact (DerivCtx.eqTrans (DerivCtx.congApp thComb (.ofDeriv hAbs))
    (.mp (.mp (.mp (.ofDeriv (dThMkMP d₂ step1 (codeFormEqTerm a₂ b₂) eqP))
      (.succNeZero _)) .hyp0) hS1)).deduct.deduct.toDeriv

/-- Soundness of `mkCongAppComb` in `T`. -/
public def dThMkCongApp (d cf ca cb : Term)
    (hf : Deriv (.eq (.app isFunComb cf) .zero))
    (ha : Deriv (.eq (.app isTermComb ca) .zero))
    (hb : Deriv (.eq (.app isTermComb cb) .zero)) :
    Deriv (.imp (.eq (.app thComb d) (codeFormEqTerm ca cb))
      (.eq (.app thComb (.app mkCongAppComb (.pair d (.pair cf (.pair ca cb)))))
        (codeFormEqTerm (codeTermAppTerm cf ca) (codeTermAppTerm cf cb)))) := by
  let ax := Term.app mkAxComb (.pair (numeral 8) (.pair cf (.pair ca cb)))
  have hAbs : Deriv (.eq (.app mkCongAppComb (.pair d (.pair cf (.pair ca cb))))
      (.app mkMPComb (.pair (.pair d ax)
        (.pair (codeFormEqTerm ca cb)
          (codeFormEqTerm (codeTermAppTerm cf ca) (codeTermAppTerm cf cb)))))) := by
    have h := dAbstract2 (.app mkMPComb (.pair (.pair (.var 0)
      (.app mkAxComb (.pair (numeral 8) (.pair (.app .left (.var 1))
        (.pair (.app .left (.app .right (.var 1))) (.app .right (.app .right (.var 1))))))))
      (.pair (codeFormEqTerm (.app .left (.app .right (.var 1)))
        (.app .right (.app .right (.var 1))))
        (codeFormEqTerm (codeTermAppTerm (.app .left (.var 1)) (.app .left (.app .right (.var 1))))
          (codeTermAppTerm (.app .left (.var 1)) (.app .right (.app .right (.var 1)))))))) rfl
      d (.pair cf (.pair ca cb))
    change Deriv (.eq (.app mkCongAppComb (.pair d (.pair cf (.pair ca cb)))) _) at h
    simp only [codeFormEqTerm_subst2, codeTermAppTerm_subst2, Term.subst2_var0, Term.subst2_var1,
      Term.subst2_pair, Term.subst2_app, eval_numeral_subst2] at h
    have hF := Deriv.axLeftPair cf (.pair ca cb)
    have hR := Deriv.axRightPair cf (.pair ca cb)
    have hA := dEqTrans (dCongApp .left hR) (.axLeftPair ca cb)
    have hB := dEqTrans (dCongApp .right hR) (.axRightPair ca cb)
    exact dEqTrans h (dCongApp mkMPComb (dCongPair
      (dCongPair (.axRefl d) (dCongApp mkAxComb (dCongPair (.axRefl (numeral 8))
        (dCongPair hF (dCongPair hA hB)))))
      (dCongPair (dCongSucc (dCongPair (.axRefl (numeral 2)) (dCongPair hA hB)))
        (dCongSucc (dCongPair (.axRefl (numeral 2)) (dCongPair
          (dCongSucc (dCongPair (.axRefl (numeral 4)) (dCongPair hF hA)))
          (dCongSucc (dCongPair (.axRefl (numeral 4)) (dCongPair hF hB)))))))))
  have hAx := dThMkAxSucc (dAxCongApp cf ca cb hf ha hb)
  exact (DerivCtx.eqTrans (DerivCtx.congApp thComb (.ofDeriv hAbs))
    (.mp (.mp (.mp (.ofDeriv (dThMkMP d ax (codeFormEqTerm ca cb) _))
      (.succNeZero _)) .hyp0) (.ofDeriv hAx))).deduct.toDeriv

/-! ### Section 2: Simultaneous Builder for `left`, `right`, and `pair` on Numerals -/

private def plrBaseTerm : Term :=
  .pair (.app mkAxComb (.pair (numeral 17) .zero))
    (.pair (.app mkAxComb (.pair (numeral 18) .zero))
      (.app mkAxComb (.pair (numeral 23) .zero)))

private def plrStepBody : Term :=
  -- `.var 0` is dummy `a`, `.var 1` is `k`, `.var 2` is `ih = ⟨dL, ⟨dR, dP⟩⟩`
  let k := Term.var 1
  let dL := Term.app .left (.var 2)
  let dR := Term.app .left (.app .right (.var 2))
  let dP := Term.app .right (.app .right (.var 2))
  let l := Term.app .left k
  let r := Term.app .right k
  let a := Term.app predComb l
  let nk := Term.app numComb k
  let nr := Term.app numComb r
  let na := Term.app numComb a
  let snk := codeTermSuccTerm nk
  let snr := codeTermSuccTerm nr
  let sna := codeTermSuccTerm na
  let appL (t : Term) := codeTermAppTerm codeFunLeftTerm t
  let appR (t : Term) := codeTermAppTerm codeFunRightTerm t
  -- Branch `l = O`: `left (s k) = s r`, `right (s k) = O`, `pair (s r) O = s k`
  let ax19 := Term.app mkAxComb (.pair (numeral 19) nk)
  let dL0_1 := Term.app mkMPComb (.pair (.pair dL ax19)
    (.pair (codeFormEqTerm (appL nk) codeTermZeroTerm)
      (codeFormEqTerm (appL snk) (codeTermSuccTerm (appR nk)))))
  let dL0_2 := Term.app mkCongSuccComb (.pair dR (.pair (appR nk) nr))
  let dL0 := Term.app mkTransComb (.pair (.pair dL0_1 dL0_2)
    (.pair (appL snk) (.pair (codeTermSuccTerm (appR nk)) snr)))
  let ax21 := Term.app mkAxComb (.pair (numeral 21) nk)
  let dR0 := Term.app mkMPComb (.pair (.pair dL ax21)
    (.pair (codeFormEqTerm (appL nk) codeTermZeroTerm)
      (codeFormEqTerm (appR snk) codeTermZeroTerm)))
  let ax24 := Term.app mkAxComb (.pair (numeral 24) nr)
  let dP0_2 := Term.app mkCongSuccComb (.pair dP (.pair (codeTermPairTerm codeTermZeroTerm nr) nk))
  let dP0 := Term.app mkTransComb (.pair (.pair ax24 dP0_2)
    (.pair (codeTermPairTerm snr codeTermZeroTerm)
      (.pair (codeTermSuccTerm (codeTermPairTerm codeTermZeroTerm nr)) snk)))
  -- Branch `l = s a`: `left (s k) = a`, `right (s k) = s r`, `pair a (s r) = s k`
  let ax20 := Term.app mkAxComb (.pair (numeral 20) (.pair nk na))
  let dLS := Term.app mkMPComb (.pair (.pair dL ax20)
    (.pair (codeFormEqTerm (appL nk) sna) (codeFormEqTerm (appL snk) na)))
  let ax22 := Term.app mkAxComb (.pair (numeral 22) (.pair nk na))
  let dRS_1 := Term.app mkMPComb (.pair (.pair dL ax22)
    (.pair (codeFormEqTerm (appL nk) sna)
      (codeFormEqTerm (appR snk) (codeTermSuccTerm (appR nk)))))
  let dRS_2 := Term.app mkCongSuccComb (.pair dR (.pair (appR nk) nr))
  let dRS := Term.app mkTransComb (.pair (.pair dRS_1 dRS_2)
    (.pair (appR snk) (.pair (codeTermSuccTerm (appR nk)) snr)))
  let ax25 := Term.app mkAxComb (.pair (numeral 25) (.pair na nr))
  let dPS_2 := Term.app mkCongSuccComb (.pair dP (.pair (codeTermPairTerm sna nr) nk))
  let dPS := Term.app mkTransComb (.pair (.pair ax25 dPS_2)
    (.pair (codeTermPairTerm na snr)
      (.pair (codeTermSuccTerm (codeTermPairTerm sna nr)) snk)))
  Term.app ifZeroComb (.pair (.pair (.pair dL0 (.pair dR0 dP0)) (.pair dLS (.pair dRS dPS))) l)

/-- Simultaneous proof builder on `k`: returns `⟨dL, ⟨dR, dP⟩⟩` proving
`left (num k) = num (left k)`, `right (num k) = num (right k)`, and
`pair (num (left k)) (num (right k)) = num k`. -/
public def plrBuilder : Fun :=
  .comp (.prec (abstract plrBaseTerm) (abstract3 plrStepBody)) (.pair .zero idComb)

private def dPlrZero :
    Deriv (.eq (.app plrBuilder .zero) plrBaseTerm) := by
  have h1 : Deriv (.eq (.app (.prec (abstract plrBaseTerm) (abstract3 plrStepBody))
      (.pair .zero .zero)) (.app (abstract plrBaseTerm) .zero)) :=
    .axPrecZero (abstract plrBaseTerm) (abstract3 plrStepBody) .zero
  have h2 : Deriv (.eq (.app (abstract plrBaseTerm) .zero) plrBaseTerm) := by
    have h := dAbstract plrBaseTerm rfl .zero
    simpa only [plrBaseTerm, Term.subst_zero, Term.subst_var, Term.subst_succ, Term.subst_pair,
      Term.subst_app, ↓reduceIte, eval_numeral_subst] using h
  exact dEqTrans4 (.axComp _ _ .zero)
    (dCongApp _ (dEqTrans (.axPair .zero idComb .zero)
      (dCongPair (.axZero .zero) (dIdComb .zero))))
    h1 h2

private def dPlrSucc (k : Term) :
    Deriv (.eq (.app plrBuilder (.succ k))
      (.app (abstract3 plrStepBody) (.pair .zero (.pair k (.app plrBuilder k))))) := by
  have hPair : ∀ t : Term, Deriv (.eq (.app (.pair .zero idComb) t) (.pair .zero t)) := fun t ↦
    dEqTrans (.axPair .zero idComb t) (dCongPair (.axZero t) (dIdComb t))
  exact dEqTrans4 (.axComp _ _ (.succ k))
    (dCongApp _ (hPair (.succ k)))
    (.axPrecSucc (abstract plrBaseTerm) (abstract3 plrStepBody) .zero k)
    (dCongApp (abstract3 plrStepBody) (dCongPair (.axRefl .zero) (dCongPair (.axRefl k)
      (dEqSymm (dEqTrans (.axComp _ _ k) (dCongApp _ (hPair k)))))))

private def dPlrCorrect (k : Term) :
    Deriv (.eq (.app thComb (.app .left (.app plrBuilder k)))
        (codeFormEqTerm (codeTermAppTerm codeFunLeftTerm (.app numComb k))
          (.app numComb (.app .left k)))) ×
    Deriv (.eq (.app thComb (.app .left (.app .right (.app plrBuilder k))))
        (codeFormEqTerm (codeTermAppTerm codeFunRightTerm (.app numComb k))
          (.app numComb (.app .right k)))) ×
    Deriv (.eq (.app thComb (.app .right (.app .right (.app plrBuilder k))))
        (codeFormEqTerm (codeTermPairTerm (.app numComb (.app .left k))
          (.app numComb (.app .right k))) (.app numComb k))) := by
  -- Prove the conjunction of all 3 equations simultaneously by `dInd` on `x₀`.
  let kV := Term.var 0
  let pL (t : Term) : Formula :=
    .eq (.app thComb (.app .left (.app plrBuilder t)))
      (codeFormEqTerm (codeTermAppTerm codeFunLeftTerm (.app numComb t))
        (.app numComb (.app .left t)))
  let pR (t : Term) : Formula :=
    .eq (.app thComb (.app .left (.app .right (.app plrBuilder t))))
      (codeFormEqTerm (codeTermAppTerm codeFunRightTerm (.app numComb t))
        (.app numComb (.app .right t)))
  let pP (t : Term) : Formula :=
    .eq (.app thComb (.app .right (.app .right (.app plrBuilder t))))
      (codeFormEqTerm (codeTermPairTerm (.app numComb (.app .left t))
        (.app numComb (.app .right t))) (.app numComb t))
  let F (t : Term) : Formula := .conj (pL t) (.conj (pR t) (pP t))
  have hInd : Deriv (F kV) := by
    refine dInd 0 ?_ ?_
    · -- Base case `k = O`
      have h0L : Deriv (pL .zero) :=
        dEqTrans3
          (dCongApp thComb (dEqTrans (dCongApp .left dPlrZero) (.axLeftPair _ _)))
          (dThMkAxSucc dAxLeftZero)
          (dCongSucc (dCongPair (.axRefl _) (dCongPair
            (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axRefl _) (dEqSymm dNumZero))))
            (dEqTrans (dEqSymm dNumZero) (dCongApp numComb (dEqSymm .axLeftZero))))))
      have h0R : Deriv (pR .zero) :=
        dEqTrans3
          (dCongApp thComb (dEqTrans3 (dCongApp .left (dCongApp .right dPlrZero))
            (dCongApp .left (.axRightPair _ _)) (.axLeftPair _ _)))
          (dThMkAxSucc dAxRightZero)
          (dCongSucc (dCongPair (.axRefl _) (dCongPair
            (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axRefl _) (dEqSymm dNumZero))))
            (dEqTrans (dEqSymm dNumZero) (dCongApp numComb (dEqSymm .axRightZero))))))
      have h0P : Deriv (pP .zero) :=
        dEqTrans3
          (dCongApp thComb (dEqTrans3 (dCongApp .right (dCongApp .right dPlrZero))
            (dCongApp .right (.axRightPair _ _)) (.axRightPair _ _)))
          (dThMkAxSucc dAxPairZeroZero)
          (dCongSucc (dCongPair (.axRefl _) (dCongPair
            (dCongSucc (dCongPair (.axRefl _) (dCongPair
              (dEqTrans (dEqSymm dNumZero) (dCongApp numComb (dEqSymm .axLeftZero)))
              (dEqTrans (dEqSymm dNumZero) (dCongApp numComb (dEqSymm .axRightZero))))))
            (dEqSymm dNumZero))))
      exact (DerivCtx.conjIntro (.ofDeriv h0L)
        (DerivCtx.conjIntro (.ofDeriv h0R) (.ofDeriv h0P))).toDeriv
    · -- Inductive step `k → s k`
      let Γ : List Formula := [F kV]
      have ihL : DerivCtx Γ (pL kV) := DerivCtx.conjLeft .hyp0
      have ihR : DerivCtx Γ (pR kV) := DerivCtx.conjLeft (DerivCtx.conjRight .hyp0)
      have ihP : DerivCtx Γ (pP kV) := DerivCtx.conjRight (DerivCtx.conjRight .hyp0)
      let dL := Term.app .left (.app plrBuilder kV)
      let dR := Term.app .left (.app .right (.app plrBuilder kV))
      let dP := Term.app .right (.app .right (.app plrBuilder kV))
      let l := Term.app .left kV
      let r := Term.app .right kV
      let a := Term.app predComb l
      let nk := Term.app numComb kV
      let nr := Term.app numComb r
      let na := Term.app numComb a
      let snk := codeTermSuccTerm nk
      let snr := codeTermSuccTerm nr
      let sna := codeTermSuccTerm na
      let appL (t : Term) := codeTermAppTerm codeFunLeftTerm t
      let appR (t : Term) := codeTermAppTerm codeFunRightTerm t
      have hIsNK : Deriv (.eq (.app isTermComb nk) .zero) := dIsTermNum kV
      have hIsNR : Deriv (.eq (.app isTermComb nr) .zero) := dIsTermNum r
      have hIsNA : Deriv (.eq (.app isTermComb na) .zero) := dIsTermNum a
      have hIsSNK : Deriv (.eq (.app isTermComb snk) .zero) := .mp (dIsTermSucc nk) hIsNK
      have hIsSNR : Deriv (.eq (.app isTermComb snr) .zero) := .mp (dIsTermSucc nr) hIsNR
      have hIsSNA : Deriv (.eq (.app isTermComb sna) .zero) := .mp (dIsTermSucc na) hIsNA
      have hIsAppL_snk : Deriv (.eq (.app isTermComb (appL snk)) .zero) :=
        .mp (.mp (dIsTermApp codeFunLeftTerm snk) dIsFunLeft) hIsSNK
      have hIsAppR_nk : Deriv (.eq (.app isTermComb (appR nk)) .zero) :=
        .mp (.mp (dIsTermApp codeFunRightTerm nk) dIsFunRight) hIsNK
      have hIsAppR_snk : Deriv (.eq (.app isTermComb (appR snk)) .zero) :=
        .mp (.mp (dIsTermApp codeFunRightTerm snk) dIsFunRight) hIsSNK
      have hIsSAppR : Deriv (.eq (.app isTermComb (codeTermSuccTerm (appR nk))) .zero) :=
        .mp (dIsTermSucc _) hIsAppR_nk
      have hUnfStep : Deriv (.eq (.app plrBuilder (.succ kV))
          (plrStepBody.subst3 .zero kV (.app plrBuilder kV))) :=
        dEqTrans (dPlrSucc kV) (dAbstract3 plrStepBody rfl .zero kV (.app plrBuilder kV))
      simp only [plrStepBody, codeFormEqTerm_subst3, codeTermAppTerm_subst3,
        codeTermPairTerm_subst3, codeTermSuccTerm_subst3, codeTermZeroTerm_subst3,
          codeFunLeftTerm_subst3, codeFunRightTerm_subst3, Term.subst3_var1, Term.subst3_var2,
            Term.subst3_pair, Term.subst3_app, eval_numeral_subst3] at hUnfStep
      refine DerivCtx.casesZeroSucc l (Q := F (.succ kV)) ?_ ?_
      · -- Case `left k = O`
        let Γ0 : List Formula := [.eq l .zero, F kV]
        have hLeftS : DerivCtx Γ0 (.eq (.app .left (.succ kV)) (.succ r)) :=
          .mp (.ofDeriv (.axLeftSuccZero kV)) .hyp0
        have hRightS : DerivCtx Γ0 (.eq (.app .right (.succ kV)) .zero) :=
          .mp (.ofDeriv (.axRightSuccZero kV)) .hyp0
        have hPlr0 : DerivCtx Γ0 (.eq (.app plrBuilder (.succ kV))
            (.pair
              (.app mkTransComb (.pair
                (.pair (.app mkMPComb (.pair (.pair dL (.app mkAxComb (.pair (numeral 19) nk)))
                  (.pair (codeFormEqTerm (appL nk) codeTermZeroTerm)
                    (codeFormEqTerm (appL snk) (codeTermSuccTerm (appR nk))))))
                  (.app mkCongSuccComb (.pair dR (.pair (appR nk) nr))))
                (.pair (appL snk) (.pair (codeTermSuccTerm (appR nk)) snr))))
              (.pair
                (.app mkMPComb (.pair (.pair dL (.app mkAxComb (.pair (numeral 21) nk)))
                  (.pair (codeFormEqTerm (appL nk) codeTermZeroTerm)
                    (codeFormEqTerm (appR snk) codeTermZeroTerm))))
                (.app mkTransComb (.pair
                  (.pair (.app mkAxComb (.pair (numeral 24) nr))
                    (.app mkCongSuccComb
                      (.pair dP (.pair (codeTermPairTerm codeTermZeroTerm nr) nk))))
                  (.pair (codeTermPairTerm snr codeTermZeroTerm)
                    (.pair (codeTermSuccTerm (codeTermPairTerm codeTermZeroTerm nr)) snk))))))) :=
          DerivCtx.eqTrans3 (.ofDeriv hUnfStep)
            (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
            (.ofDeriv (dIfZeroZero _ _))
        have hdL0 : DerivCtx Γ0 (.eq (.app thComb dL) (codeFormEqTerm (appL nk) codeTermZeroTerm))
          :=
          DerivCtx.eqTrans ihL.shift (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _)
            (DerivCtx.congPair (.eqRefl _)
              (DerivCtx.eqTrans (DerivCtx.congApp numComb .hyp0) (.ofDeriv dNumZero)))))
        have hdP0 : DerivCtx Γ0
            (.eq (.app thComb dP) (codeFormEqTerm (codeTermPairTerm codeTermZeroTerm nr) nk)) :=
          DerivCtx.eqTrans ihP.shift (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _)
            (DerivCtx.congPair (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _)
              (DerivCtx.congPair
                (DerivCtx.eqTrans (DerivCtx.congApp numComb .hyp0) (.ofDeriv dNumZero))
                (.eqRefl _)))) (.eqRefl _))))
        have hNewL : DerivCtx Γ0 (pL (.succ kV)) := by
          have h1 := DerivCtx.mp (DerivCtx.mp (DerivCtx.mp
            (.ofDeriv (dThMkMP dL _ (codeFormEqTerm (appL nk) codeTermZeroTerm)
              (codeFormEqTerm (appL snk) (codeTermSuccTerm (appR nk)))))
            (.succNeZero _)) hdL0) (.ofDeriv (dThMkAxSucc (dAxLeftSuccZero nk hIsNK)))
          have h2 : DerivCtx Γ0 _ :=
            DerivCtx.mp (.ofDeriv (dThMkCongSucc dR (appR nk) nr hIsAppR_nk hIsNR)) ihR.shift
          have hT := DerivCtx.mp (DerivCtx.mp
            (.ofDeriv (dThMkTrans _ _ (appL snk) (codeTermSuccTerm (appR nk)) snr
              hIsAppL_snk hIsSAppR hIsSNR)) h1) h2
          exact DerivCtx.eqTrans3
            (DerivCtx.congApp thComb (DerivCtx.eqTrans (DerivCtx.congApp .left hPlr0)
              (.ofDeriv (.axLeftPair _ _))))
            hT
            (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _) (DerivCtx.congPair
              (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _)
                (DerivCtx.congPair (.eqRefl _) (DerivCtx.eqSymm (.ofDeriv (dNumSucc kV))))))
              (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv (dNumSucc r)))
                (DerivCtx.congApp numComb (DerivCtx.eqSymm hLeftS))))))
        have hNewR : DerivCtx Γ0 (pR (.succ kV)) := by
          have h1 := DerivCtx.mp (DerivCtx.mp (DerivCtx.mp
            (.ofDeriv (dThMkMP dL _ (codeFormEqTerm (appL nk) codeTermZeroTerm)
              (codeFormEqTerm (appR snk) codeTermZeroTerm)))
            (.succNeZero _)) hdL0) (.ofDeriv (dThMkAxSucc (dAxRightSuccZero nk hIsNK)))
          exact DerivCtx.eqTrans3
            (DerivCtx.congApp thComb (DerivCtx.eqTrans3
              (DerivCtx.congApp .left (DerivCtx.congApp .right hPlr0))
              (DerivCtx.congApp .left (.ofDeriv (.axRightPair _ _)))
              (.ofDeriv (.axLeftPair _ _))))
            h1
            (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _) (DerivCtx.congPair
              (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _)
                (DerivCtx.congPair (.eqRefl _) (DerivCtx.eqSymm (.ofDeriv (dNumSucc kV))))))
              (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv dNumZero))
                (DerivCtx.congApp numComb (DerivCtx.eqSymm hRightS))))))
        have hNewP : DerivCtx Γ0 (pP (.succ kV)) := by
          have hIsP1 := Deriv.mp (Deriv.mp (dIsTermPair snr codeTermZeroTerm) hIsSNR) dIsTermZero
          have hIsP2 := Deriv.mp (Deriv.mp (dIsTermPair codeTermZeroTerm nr) dIsTermZero) hIsNR
          have hIsSP2 := Deriv.mp (dIsTermSucc _) hIsP2
          have h2 := DerivCtx.mp (.ofDeriv (dThMkCongSucc dP _ nk hIsP2 hIsNK)) hdP0
          have hT := DerivCtx.mp (DerivCtx.mp
            (.ofDeriv (dThMkTrans _ _ _ _ snk hIsP1 hIsSP2 hIsSNK))
            (.ofDeriv (dThMkAxSucc (dAxPairSuccZero nr hIsNR)))) h2
          exact DerivCtx.eqTrans3
            (DerivCtx.congApp thComb (DerivCtx.eqTrans3
              (DerivCtx.congApp .right (DerivCtx.congApp .right hPlr0))
              (DerivCtx.congApp .right (.ofDeriv (.axRightPair _ _)))
              (.ofDeriv (.axRightPair _ _))))
            hT
            (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _) (DerivCtx.congPair
              (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _) (DerivCtx.congPair
                (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv (dNumSucc r)))
                  (DerivCtx.congApp numComb (DerivCtx.eqSymm hLeftS)))
                (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv dNumZero))
                  (DerivCtx.congApp numComb (DerivCtx.eqSymm hRightS))))))
              (DerivCtx.eqSymm (.ofDeriv (dNumSucc kV))))))
        exact DerivCtx.conjIntro hNewL (DerivCtx.conjIntro hNewR hNewP)
      · -- Case `left k = s a2`
        let a2 := Term.app pred2Comb (.pair .zero l)
        let ΓS : List Formula := [.eq l (.succ a2), F kV]
        have haEq : DerivCtx ΓS (.eq a a2) :=
          DerivCtx.eqTrans (DerivCtx.congApp predComb .hyp0) (.ofDeriv (dPredSucc a2))
        have hLSuccA : DerivCtx ΓS (.eq l (.succ a)) :=
          DerivCtx.eqTrans .hyp0 (DerivCtx.congSucc (DerivCtx.eqSymm haEq))
        have hLeftS : DerivCtx ΓS (.eq (.app .left (.succ kV)) a) :=
          .mp (.ofDeriv (.axLeftSuccSucc kV a)) hLSuccA
        have hRightS : DerivCtx ΓS (.eq (.app .right (.succ kV)) (.succ r)) :=
          .mp (.ofDeriv (.axRightSuccSucc kV a)) hLSuccA
        have hPlrS : DerivCtx ΓS (.eq (.app plrBuilder (.succ kV))
            (.pair
              (.app mkMPComb (.pair (.pair dL (.app mkAxComb (.pair (numeral 20) (.pair nk na))))
                (.pair (codeFormEqTerm (appL nk) sna) (codeFormEqTerm (appL snk) na))))
              (.pair
                (.app mkTransComb (.pair
                  (.pair (.app mkMPComb (.pair
                    (.pair dL (.app mkAxComb (.pair (numeral 22) (.pair nk na))))
                    (.pair (codeFormEqTerm (appL nk) sna)
                      (codeFormEqTerm (appR snk) (codeTermSuccTerm (appR nk))))))
                    (.app mkCongSuccComb (.pair dR (.pair (appR nk) nr))))
                  (.pair (appR snk) (.pair (codeTermSuccTerm (appR nk)) snr))))
                (.app mkTransComb (.pair
                  (.pair (.app mkAxComb (.pair (numeral 25) (.pair na nr)))
                    (.app mkCongSuccComb (.pair dP (.pair (codeTermPairTerm sna nr) nk))))
                  (.pair (codeTermPairTerm na snr)
                    (.pair (codeTermSuccTerm (codeTermPairTerm sna nr)) snk))))))) :=
          DerivCtx.eqTrans3 (.ofDeriv hUnfStep)
            (DerivCtx.congApp ifZeroComb (DerivCtx.congPair (.eqRefl _) .hyp0))
            (.ofDeriv (dIfZeroSucc _ _ _))
        have hdLS : DerivCtx ΓS (.eq (.app thComb dL) (codeFormEqTerm (appL nk) sna)) :=
          DerivCtx.eqTrans ihL.shift (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _)
            (DerivCtx.congPair (.eqRefl _)
              (DerivCtx.eqTrans (DerivCtx.congApp numComb hLSuccA) (.ofDeriv (dNumSucc a))))))
        have hdPS : DerivCtx ΓS
            (.eq (.app thComb dP) (codeFormEqTerm (codeTermPairTerm sna nr) nk)) :=
          DerivCtx.eqTrans ihP.shift (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _)
            (DerivCtx.congPair (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _)
              (DerivCtx.congPair
                (DerivCtx.eqTrans (DerivCtx.congApp numComb hLSuccA) (.ofDeriv (dNumSucc a)))
                (.eqRefl _)))) (.eqRefl _))))
        have hNewL : DerivCtx ΓS (pL (.succ kV)) := by
          have h1 := DerivCtx.mp (DerivCtx.mp (DerivCtx.mp
            (.ofDeriv (dThMkMP dL _ (codeFormEqTerm (appL nk) sna) (codeFormEqTerm (appL snk) na)))
            (.succNeZero _)) hdLS) (.ofDeriv (dThMkAxSucc (dAxLeftSuccSucc nk na hIsNK hIsNA)))
          exact DerivCtx.eqTrans3
            (DerivCtx.congApp thComb (DerivCtx.eqTrans (DerivCtx.congApp .left hPlrS)
              (.ofDeriv (.axLeftPair _ _))))
            h1
            (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _) (DerivCtx.congPair
              (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _)
                (DerivCtx.congPair (.eqRefl _) (DerivCtx.eqSymm (.ofDeriv (dNumSucc kV))))))
              (DerivCtx.congApp numComb (DerivCtx.eqSymm hLeftS)))))
        have hNewR : DerivCtx ΓS (pR (.succ kV)) := by
          have h1 := DerivCtx.mp (DerivCtx.mp (DerivCtx.mp
            (.ofDeriv (dThMkMP dL _ (codeFormEqTerm (appL nk) sna)
              (codeFormEqTerm (appR snk) (codeTermSuccTerm (appR nk)))))
            (.succNeZero _)) hdLS) (.ofDeriv (dThMkAxSucc (dAxRightSuccSucc nk na hIsNK hIsNA)))
          have h2 : DerivCtx ΓS _ :=
            DerivCtx.mp (.ofDeriv (dThMkCongSucc dR (appR nk) nr hIsAppR_nk hIsNR)) ihR.shift
          have hT := DerivCtx.mp (DerivCtx.mp
            (.ofDeriv (dThMkTrans _ _ (appR snk) (codeTermSuccTerm (appR nk)) snr
              hIsAppR_snk hIsSAppR hIsSNR)) h1) h2
          exact DerivCtx.eqTrans3
            (DerivCtx.congApp thComb (DerivCtx.eqTrans3
              (DerivCtx.congApp .left (DerivCtx.congApp .right hPlrS))
              (DerivCtx.congApp .left (.ofDeriv (.axRightPair _ _)))
              (.ofDeriv (.axLeftPair _ _))))
            hT
            (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _) (DerivCtx.congPair
              (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _)
                (DerivCtx.congPair (.eqRefl _) (DerivCtx.eqSymm (.ofDeriv (dNumSucc kV))))))
              (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv (dNumSucc r)))
                (DerivCtx.congApp numComb (DerivCtx.eqSymm hRightS))))))
        have hNewP : DerivCtx ΓS (pP (.succ kV)) := by
          have hIsP1 := Deriv.mp (Deriv.mp (dIsTermPair na snr) hIsNA) hIsSNR
          have hIsP2 := Deriv.mp (Deriv.mp (dIsTermPair sna nr) hIsSNA) hIsNR
          have hIsSP2 := Deriv.mp (dIsTermSucc _) hIsP2
          have h2 := DerivCtx.mp (.ofDeriv (dThMkCongSucc dP _ nk hIsP2 hIsNK)) hdPS
          have hT := DerivCtx.mp (DerivCtx.mp
            (.ofDeriv (dThMkTrans _ _ _ _ snk hIsP1 hIsSP2 hIsSNK))
            (.ofDeriv (dThMkAxSucc (dAxPairSucc na nr hIsNA hIsNR)))) h2
          exact DerivCtx.eqTrans3
            (DerivCtx.congApp thComb (DerivCtx.eqTrans3
              (DerivCtx.congApp .right (DerivCtx.congApp .right hPlrS))
              (DerivCtx.congApp .right (.ofDeriv (.axRightPair _ _)))
              (.ofDeriv (.axRightPair _ _))))
            hT
            (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _) (DerivCtx.congPair
              (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _) (DerivCtx.congPair
                (DerivCtx.congApp numComb (DerivCtx.eqSymm hLeftS))
                (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv (dNumSucc r)))
                  (DerivCtx.congApp numComb (DerivCtx.eqSymm hRightS))))))
              (DerivCtx.eqSymm (.ofDeriv (dNumSucc kV))))))
        exact DerivCtx.conjIntro hNewL (DerivCtx.conjIntro hNewR hNewP)
  have hInst := hInd.subst 0 k
  exact (
    (DerivCtx.conjLeft (.ofDeriv hInst)).toDeriv,
    (DerivCtx.conjLeft (DerivCtx.conjRight (.ofDeriv hInst))).toDeriv,
    (DerivCtx.conjRight (DerivCtx.conjRight (.ofDeriv hInst))).toDeriv)

/-- Proof builder for pairing numerals: `pair (num a) (num b) = num (pair a b)`. -/
public def pairNumBuilder : Fun :=
  .comp .right (.comp .right plrBuilder)

/-- `T ⊢ thComb (pairNumBuilder · ⟨a, b⟩) = code (pair (num a) (num b) = num (pair a b))`. -/
public def dPairNumBuilder (a b : Term) :
    Deriv (.eq (.app thComb (.app pairNumBuilder (.pair a b)))
      (codeFormEqTerm (codeTermPairTerm (.app numComb a) (.app numComb b))
        (.app numComb (.pair a b)))) :=
  dEqTrans3
    (dCongApp thComb (dEqTrans (.axComp .right _ (.pair a b))
      (dCongApp .right (.axComp .right plrBuilder (.pair a b)))))
    (dPlrCorrect (.pair a b)).2.2
    (dCongSucc (dCongPair (.axRefl _) (dCongPair
      (dCongSucc (dCongPair (.axRefl _) (dCongPair
        (dCongApp numComb (.axLeftPair a b))
        (dCongApp numComb (.axRightPair a b)))))
      (.axRefl _))))

/-! ### Section 3: Theorem 12 (`derivBuilder` / `D_f`) and `Σ₁`-Completeness -/

private def compBuilder (f g df dg : Fun) : Fun :=
  let x := Term.var 0
  let nx := Term.app numComb x
  let cf := numeral (codeFun f)
  let cg := numeral (codeFun g)
  let t1 := codeTermAppTerm (codeFunCompTerm cf cg) nx
  let t2 := codeTermAppTerm cf (codeTermAppTerm cg nx)
  let t3 := codeTermAppTerm cf (.app numComb (.app g x))
  let t4 := Term.app numComb (.app f (.app g x))
  let d1 := Term.app mkAxComb (.pair (numeral 13) (.pair cf (.pair cg nx)))
  let d2 := Term.app mkCongAppComb (.pair (.app dg x) (.pair cf (.pair (codeTermAppTerm cg nx)
    (.app numComb (.app g x)))))
  let d3 := Term.app df (.app g x)
  let d12 := Term.app mkTransComb (.pair (.pair d1 d2) (.pair t1 (.pair t2 t3)))
  abstract (.app mkTransComb (.pair (.pair d12 d3) (.pair t1 (.pair t3 t4))))

private def pairBuilder (f g df dg : Fun) : Fun :=
  let x := Term.var 0
  let nx := Term.app numComb x
  let cf := numeral (codeFun f)
  let cg := numeral (codeFun g)
  let fx := Term.app f x
  let gx := Term.app g x
  let t1 := codeTermAppTerm (codeFunPairTerm cf cg) nx
  let t2 := codeTermPairTerm (codeTermAppTerm cf nx) (codeTermAppTerm cg nx)
  let t3 := codeTermPairTerm (.app numComb fx) (.app numComb gx)
  let t4 := Term.app numComb (.pair fx gx)
  let d1 := Term.app mkAxComb (.pair (numeral 14) (.pair cf (.pair cg nx)))
  let d2 := Term.app mkCongPairComb (.pair (.pair (.app df x) (.app dg x))
    (.pair (.pair (codeTermAppTerm cf nx) (.app numComb fx))
      (.pair (codeTermAppTerm cg nx) (.app numComb gx))))
  let d3 := Term.app pairNumBuilder (.pair fx gx)
  let d12 := Term.app mkTransComb (.pair (.pair d1 d2) (.pair t1 (.pair t2 t3)))
  abstract (.app mkTransComb (.pair (.pair d12 d3) (.pair t1 (.pair t3 t4))))

private def precRecBuilder (f g df dg : Fun) : Fun :=
  let cf := numeral (codeFun f)
  let cg := numeral (codeFun g)
  let cp := codeFunPrecTerm cf cg
  -- Base (`n = O`, argument `a = .var 0`)
  let a0 := Term.var 0
  let na0 := Term.app numComb a0
  let b1 := Term.app mkAxComb (.pair (numeral 15) (.pair cf (.pair cg na0)))
  let b2 := Term.app df a0
  let baseBody := Term.app mkTransComb (.pair (.pair b1 b2)
    (.pair (codeTermAppTerm cp (codeTermPairTerm na0 codeTermZeroTerm))
      (.pair (codeTermAppTerm cf na0) (.app numComb (.app f a0)))))
  -- Step (`a = .var 0`, `n = .var 1`, `ih = .var 2`)
  let a := Term.var 0
  let n := Term.var 1
  let ih := Term.var 2
  let r := Term.app (.prec f g) (.pair a n)
  let na := Term.app numComb a
  let nn := Term.app numComb n
  let nr := Term.app numComb r
  let snn := codeTermSuccTerm nn
  let recApp := codeTermAppTerm cp (codeTermPairTerm na nn)
  let inner0 := codeTermPairTerm nn recApp
  let inner1 := codeTermPairTerm nn nr
  let inner2 := Term.app numComb (.pair n r)
  let outer0 := codeTermPairTerm na inner0
  let outer1 := codeTermPairTerm na inner2
  let outer2 := Term.app numComb (.pair a (.pair n r))
  let sAx := Term.app mkAxComb (.pair (numeral 16) (.pair (.pair cf cg) (.pair na nn)))
  let sIn1 := Term.app mkCongPairComb (.pair (.pair (.app mkReflComb nn) ih)
    (.pair (.pair nn nn) (.pair recApp nr)))
  let sIn2 := Term.app pairNumBuilder (.pair n r)
  let sIn := Term.app mkTransComb (.pair (.pair sIn1 sIn2) (.pair inner0 (.pair inner1 inner2)))
  let sOut1 := Term.app mkCongPairComb (.pair (.pair (.app mkReflComb na) sIn)
    (.pair (.pair na na) (.pair inner0 inner2)))
  let sOut2 := Term.app pairNumBuilder (.pair a (.pair n r))
  let sOut := Term.app mkTransComb (.pair (.pair sOut1 sOut2) (.pair outer0 (.pair outer1 outer2)))
  let sApp := Term.app mkCongAppComb (.pair sOut (.pair cg (.pair outer0 outer2)))
  let sDg := Term.app dg (.pair a (.pair n r))
  let sG := Term.app mkTransComb (.pair (.pair sApp sDg)
    (.pair (codeTermAppTerm cg outer0)
      (.pair (codeTermAppTerm cg outer2) (.app numComb (.app g (.pair a (.pair n r)))))))
  let stepBody := Term.app mkTransComb (.pair (.pair sAx sG)
    (.pair (codeTermAppTerm cp (codeTermPairTerm na snn))
      (.pair (codeTermAppTerm cg outer0) (.app numComb (.app g (.pair a (.pair n r)))))))
  .prec (abstract baseBody) (abstract3 stepBody)

private def precBuilder (f g df dg : Fun) : Fun :=
  let x := Term.var 0
  let a := Term.app .left x
  let n := Term.app .right x
  let cf := numeral (codeFun f)
  let cg := numeral (codeFun g)
  let cp := codeFunPrecTerm cf cg
  let nx := Term.app numComb x
  let pAN := codeTermPairTerm (.app numComb a) (.app numComb n)
  let dSym := Term.app mkSymmComb (.pair (.app pairNumBuilder x) (.pair pAN nx))
  let d1 := Term.app mkCongAppComb (.pair dSym (.pair cp (.pair nx pAN)))
  let d2 := Term.app (precRecBuilder f g df dg) (.pair a n)
  abstract (.app mkTransComb (.pair (.pair d1 d2)
    (.pair (codeTermAppTerm cp nx)
      (.pair (codeTermAppTerm cp pAN) (.app numComb (.app (.prec f g) (.pair a n)))))))

/-- Theorem 12 combinator `D_f ∈ Fun_1` (structural recursion on `f : Fun`): maps any input `x`
to a proof code of `f · num(x) = num(f · x)`. -/
public def derivBuilder : Fun → Fun
  | .zero => abstract (.app mkAxComb (.pair (numeral 11) (.app numComb (.var 0))))
  | .succ => abstract (.app mkAxComb (.pair (numeral 12) (.app numComb (.var 0))))
  | .left => .comp .left plrBuilder
  | .right => .comp .left (.comp .right plrBuilder)
  | .comp f g => compBuilder f g (derivBuilder f) (derivBuilder g)
  | .pair f g => pairBuilder f g (derivBuilder f) (derivBuilder g)
  | .prec f g => precBuilder f g (derivBuilder f) (derivBuilder g)

private theorem onlyVar0_codeTermApp_num (c : Nat) (t : Term) (ht : t.onlyVar0 = true) :
    (codeTermAppTerm (numeral c) t).onlyVar0 = true := by
  simp only [codeTermAppTerm_onlyVar0, numeral_onlyVar0, ht]; rfl

/-- Theorem 12 (Coquand / Guard): for every combinator `f : Fun` and term `x`,
`T ⊢ thComb (derivBuilder f · x) = code (f · num(x) = num(f · x))`. -/
public def dTheorem12 : (f : Fun) → (x : Term) →
    Deriv (.eq (.app thComb (.app (derivBuilder f) x))
      (codeFormEqTerm (codeTermAppTerm (numeral (codeFun f)) (.app numComb x))
        (.app numComb (.app f x))))
  | .zero, x => by
    have hAbs : Deriv (.eq (.app (derivBuilder .zero) x)
        (.app mkAxComb (.pair (numeral 11) (.app numComb x)))) := by
      have h := dAbstract (.app mkAxComb (.pair (numeral 11) (.app numComb (.var 0)))) rfl x
      simpa only [derivBuilder, Term.subst_zero, Term.subst_var, Term.subst_succ, Term.subst_pair,
        Term.subst_app, ↓reduceIte, eval_numeral_subst] using h
    exact dEqTrans3 (dCongApp thComb hAbs)
      (dThMkAxSucc (dAxZero (.app numComb x) (dIsTermNum x)))
      (dCongSucc (dCongPair (.axRefl _) (dCongPair
        (dCongSucc (dCongPair (.axRefl _) (dCongPair (dEqSymm dCodeFunZero) (.axRefl _))))
        (dEqTrans (dEqSymm dNumZero) (dCongApp numComb (dEqSymm (.axZero x)))))))
  | .succ, x => by
    have hAbs : Deriv (.eq (.app (derivBuilder .succ) x)
        (.app mkAxComb (.pair (numeral 12) (.app numComb x)))) := by
      have h := dAbstract (.app mkAxComb (.pair (numeral 12) (.app numComb (.var 0)))) rfl x
      simpa only [derivBuilder, Term.subst_zero, Term.subst_var, Term.subst_succ, Term.subst_pair,
        Term.subst_app, ↓reduceIte, eval_numeral_subst] using h
    exact dEqTrans3 (dCongApp thComb hAbs)
      (dThMkAxSucc (dAxSucc (.app numComb x) (dIsTermNum x)))
      (dCongSucc (dCongPair (.axRefl _) (dCongPair
        (dCongSucc (dCongPair (.axRefl _) (dCongPair (dEqSymm dCodeFunSucc) (.axRefl _))))
        (dEqTrans (dEqSymm (dNumSucc x)) (dCongApp numComb (dEqSymm (.axSucc x)))))))
  | .left, x =>
    dEqTrans3 (dCongApp thComb (.axComp .left plrBuilder x))
      (dPlrCorrect x).1
      (dCongSucc (dCongPair (.axRefl _) (dCongPair
        (dCongSucc (dCongPair (.axRefl _) (dCongPair (dEqSymm dCodeFunLeft) (.axRefl _))))
        (.axRefl _))))
  | .right, x =>
    dEqTrans3
      (dCongApp thComb (dEqTrans (.axComp .left (.comp .right plrBuilder) x)
        (dCongApp .left (.axComp .right plrBuilder x))))
      (dPlrCorrect x).2.1
      (dCongSucc (dCongPair (.axRefl _) (dCongPair
        (dCongSucc (dCongPair (.axRefl _) (dCongPair (dEqSymm dCodeFunRight) (.axRefl _))))
        (.axRefl _))))
  | .comp f g, x => by
    have ihf := dTheorem12 f
    have ihg := dTheorem12 g
    let cf := numeral (codeFun f)
    let cg := numeral (codeFun g)
    let nx := Term.app numComb x
    let t1 := codeTermAppTerm (codeFunCompTerm cf cg) nx
    let t2 := codeTermAppTerm cf (codeTermAppTerm cg nx)
    let t3 := codeTermAppTerm cf (.app numComb (.app g x))
    let t4 := Term.app numComb (.app f (.app g x))
    let d1 := Term.app mkAxComb (.pair (numeral 13) (.pair cf (.pair cg nx)))
    let d2 := Term.app mkCongAppComb (.pair (.app (derivBuilder g) x)
      (.pair cf (.pair (codeTermAppTerm cg nx) (.app numComb (.app g x)))))
    let d3 := Term.app (derivBuilder f) (.app g x)
    let d12 := Term.app mkTransComb (.pair (.pair d1 d2) (.pair t1 (.pair t2 t3)))
    have hOnly : (Term.app mkTransComb (.pair (.pair
        (.app mkTransComb (.pair (.pair
          (.app mkAxComb (.pair (numeral 13) (.pair cf (.pair cg (.app numComb (.var 0))))))
          (.app mkCongAppComb (.pair (.app (derivBuilder g) (.var 0))
            (.pair cf (.pair (codeTermAppTerm cg (.app numComb (.var 0)))
              (.app numComb (.app g (.var 0))))))))
          (.pair (codeTermAppTerm (codeFunCompTerm cf cg) (.app numComb (.var 0)))
            (.pair (codeTermAppTerm cf (codeTermAppTerm cg (.app numComb (.var 0))))
              (codeTermAppTerm cf (.app numComb (.app g (.var 0))))))))
        (.app (derivBuilder f) (.app g (.var 0))))
        (.pair (codeTermAppTerm (codeFunCompTerm cf cg) (.app numComb (.var 0)))
          (.pair (codeTermAppTerm cf (.app numComb (.app g (.var 0))))
            (.app numComb (.app f (.app g (.var 0)))))))).onlyVar0 = true := by
      simp only [cf, cg, codeTermAppTerm_onlyVar0, codeFunCompTerm_onlyVar0, Term.onlyVar0_var,
        Term.onlyVar0_pair, Term.onlyVar0_app, numeral_onlyVar0]; rfl
    have hAbs : Deriv (.eq (.app (derivBuilder (.comp f g)) x)
        (.app mkTransComb (.pair (.pair d12 d3) (.pair t1 (.pair t3 t4))))) := by
      have h := dAbstract _ hOnly x
      simpa only [derivBuilder, compBuilder, cf, cg, d12, d1, d2, d3, t1, t2, t3, t4, nx,
        codeTermAppTerm_subst, codeFunCompTerm_subst, tagTerm_subst, Term.subst_zero,
          Term.subst_var, Term.subst_succ, Term.subst_pair, Term.subst_app, ↓reduceIte,
            eval_numeral_subst]
        using h
    have hIsF := dIsFunCode f
    have hIsG := dIsFunCode g
    have hIsComp := Deriv.mp (Deriv.mp (dIsFunComp cf cg) hIsF) hIsG
    have hIsNX := dIsTermNum x
    have hIsNGX := dIsTermNum (.app g x)
    have hIsT1 := Deriv.mp (Deriv.mp (dIsTermApp _ nx) hIsComp) hIsNX
    have hIsCgX := Deriv.mp (Deriv.mp (dIsTermApp cg nx) hIsG) hIsNX
    have hIsT2 := Deriv.mp (Deriv.mp (dIsTermApp cf _) hIsF) hIsCgX
    have hIsT3 := Deriv.mp (Deriv.mp (dIsTermApp cf _) hIsF) hIsNGX
    have hIsT4 := dIsTermNum (.app f (.app g x))
    have hd1 := dThMkAxSucc (dAxComp cf cg nx hIsF hIsG hIsNX)
    have hd2 := Deriv.mp (dThMkCongApp _ cf _ _ hIsF hIsCgX hIsNGX) (ihg x)
    have hd12 := Deriv.mp (Deriv.mp (dThMkTrans d1 d2 t1 t2 t3 hIsT1 hIsT2 hIsT3) hd1) hd2
    have hd123 := Deriv.mp (Deriv.mp (dThMkTrans d12 d3 t1 t3 t4 hIsT1 hIsT3 hIsT4) hd12)
      (ihf (.app g x))
    exact dEqTrans3 (dCongApp thComb hAbs) hd123
      (dCongSucc (dCongPair (.axRefl _) (dCongPair
        (dCongSucc (dCongPair (.axRefl _) (dCongPair (dEqSymm (dCodeFunComp f g)) (.axRefl _))))
        (dCongApp numComb (dEqSymm (.axComp f g x))))))
  | .pair f g, x => by
    have ihf := dTheorem12 f
    have ihg := dTheorem12 g
    let cf := numeral (codeFun f)
    let cg := numeral (codeFun g)
    let nx := Term.app numComb x
    let fx := Term.app f x
    let gx := Term.app g x
    let t1 := codeTermAppTerm (codeFunPairTerm cf cg) nx
    let t2 := codeTermPairTerm (codeTermAppTerm cf nx) (codeTermAppTerm cg nx)
    let t3 := codeTermPairTerm (.app numComb fx) (.app numComb gx)
    let t4 := Term.app numComb (.pair fx gx)
    let d1 := Term.app mkAxComb (.pair (numeral 14) (.pair cf (.pair cg nx)))
    let d2 := Term.app mkCongPairComb (.pair (.pair (.app (derivBuilder f) x)
      (.app (derivBuilder g) x)) (.pair (.pair (codeTermAppTerm cf nx) (.app numComb fx))
      (.pair (codeTermAppTerm cg nx) (.app numComb gx))))
    let d3 := Term.app pairNumBuilder (.pair fx gx)
    let d12 := Term.app mkTransComb (.pair (.pair d1 d2) (.pair t1 (.pair t2 t3)))
    have hOnly : (Term.app mkTransComb (.pair (.pair
        (.app mkTransComb (.pair (.pair
          (.app mkAxComb (.pair (numeral 14) (.pair cf (.pair cg (.app numComb (.var 0))))))
          (.app mkCongPairComb (.pair (.pair (.app (derivBuilder f) (.var 0))
            (.app (derivBuilder g) (.var 0)))
            (.pair (.pair (codeTermAppTerm cf (.app numComb (.var 0)))
              (.app numComb (.app f (.var 0))))
              (.pair (codeTermAppTerm cg (.app numComb (.var 0)))
                (.app numComb (.app g (.var 0))))))))
          (.pair (codeTermAppTerm (codeFunPairTerm cf cg) (.app numComb (.var 0)))
            (.pair (codeTermPairTerm (codeTermAppTerm cf (.app numComb (.var 0)))
              (codeTermAppTerm cg (.app numComb (.var 0))))
              (codeTermPairTerm (.app numComb (.app f (.var 0)))
                (.app numComb (.app g (.var 0))))))))
        (.app pairNumBuilder (.pair (.app f (.var 0)) (.app g (.var 0)))))
        (.pair (codeTermAppTerm (codeFunPairTerm cf cg) (.app numComb (.var 0)))
          (.pair (codeTermPairTerm (.app numComb (.app f (.var 0)))
            (.app numComb (.app g (.var 0))))
            (.app numComb (.pair (.app f (.var 0)) (.app g (.var 0)))))))).onlyVar0 = true := by
      simp only [cf, cg, codeTermAppTerm_onlyVar0, codeTermPairTerm_onlyVar0,
        codeFunPairTerm_onlyVar0, Term.onlyVar0_var, Term.onlyVar0_pair, Term.onlyVar0_app,
          numeral_onlyVar0]; rfl
    have hAbs : Deriv (.eq (.app (derivBuilder (.pair f g)) x)
        (.app mkTransComb (.pair (.pair d12 d3) (.pair t1 (.pair t3 t4))))) := by
      have h := dAbstract _ hOnly x
      simpa only [derivBuilder, pairBuilder, cf, cg, d12, d1, d2, d3, t1, t2, t3, t4, nx, fx, gx,
        codeTermAppTerm_subst, codeTermPairTerm_subst, codeFunPairTerm_subst, tagTerm_subst,
          Term.subst_zero, Term.subst_var, Term.subst_succ, Term.subst_pair, Term.subst_app,
            ↓reduceIte, eval_numeral_subst] using h
    have hIsF := dIsFunCode f
    have hIsG := dIsFunCode g
    have hIsPairF := Deriv.mp (Deriv.mp (dIsFunPair cf cg) hIsF) hIsG
    have hIsNX := dIsTermNum x
    have hIsNF := dIsTermNum fx
    have hIsNG := dIsTermNum gx
    have hIsAppF := Deriv.mp (Deriv.mp (dIsTermApp cf nx) hIsF) hIsNX
    have hIsAppG := Deriv.mp (Deriv.mp (dIsTermApp cg nx) hIsG) hIsNX
    have hIsT1 := Deriv.mp (Deriv.mp (dIsTermApp _ nx) hIsPairF) hIsNX
    have hIsT2 := Deriv.mp (Deriv.mp (dIsTermPair _ _) hIsAppF) hIsAppG
    have hIsT3 := Deriv.mp (Deriv.mp (dIsTermPair _ _) hIsNF) hIsNG
    have hIsT4 := dIsTermNum (.pair fx gx)
    have hd1 := dThMkAxSucc (dAxPair cf cg nx hIsF hIsG hIsNX)
    have hd2 := Deriv.mp (Deriv.mp (dThMkCongPair _ _ _ _ _ _ hIsAppF hIsNF hIsAppG hIsNG)
      (ihf x)) (ihg x)
    have hd12 := Deriv.mp (Deriv.mp (dThMkTrans d1 d2 t1 t2 t3 hIsT1 hIsT2 hIsT3) hd1) hd2
    have hd123 := Deriv.mp (Deriv.mp (dThMkTrans d12 d3 t1 t3 t4 hIsT1 hIsT3 hIsT4) hd12)
      (dPairNumBuilder fx gx)
    exact dEqTrans3 (dCongApp thComb hAbs) hd123
      (dCongSucc (dCongPair (.axRefl _) (dCongPair
        (dCongSucc (dCongPair (.axRefl _) (dCongPair (dEqSymm (dCodeFunPair f g)) (.axRefl _))))
        (dCongApp numComb (dEqSymm (.axPair f g x))))))
  | .prec f g, x => by
    have ihf := dTheorem12 f
    have ihg := dTheorem12 g
    let cf := numeral (codeFun f)
    let cg := numeral (codeFun g)
    let cp := codeFunPrecTerm cf cg
    have hIsF := dIsFunCode f
    have hIsG := dIsFunCode g
    have hIsP := Deriv.mp (Deriv.mp (dIsFunPrec cf cg) hIsF) hIsG
    -- Step A: prove `precRecBuilder` works for all `⟨a, n⟩` by induction on `n = x₀` with `a = x₁`.
    let precRec := precRecBuilder f g (derivBuilder f) (derivBuilder g)
    have hPrecRec : ∀ a n : Term,
        Deriv (.eq (.app thComb (.app precRec (.pair a n)))
          (codeFormEqTerm (codeTermAppTerm cp (codeTermPairTerm (.app numComb a) (.app numComb n)))
            (.app numComb (.app (.prec f g) (.pair a n))))) := by
      let nV := Term.var 0
      let aV := Term.var 1
      let Q : Formula :=
        .eq (.app thComb (.app precRec (.pair aV nV)))
          (codeFormEqTerm
            (codeTermAppTerm cp (codeTermPairTerm (.app numComb aV) (.app numComb nV)))
            (.app numComb (.app (.prec f g) (.pair aV nV))))
      have hCpSub : ∀ v u, cp.subst v u = cp := fun v u ↦ by
        simp only [cp, cf, cg, codeFunPrecTerm_subst, eval_numeral_subst]
      have hCpSub2 : ∀ u₀ u₁, cp.subst2 u₀ u₁ = cp := fun u₀ u₁ ↦ by
        simp only [cp, cf, cg, codeFunPrecTerm_subst2, eval_numeral_subst2]
      have hInd : Deriv Q := by
        refine dInd 0 ?_ ?_
        · -- Base `n = O`
          simp only [Q, Formula.subst_eq, codeFormEqTerm_subst, codeTermAppTerm_subst,
            codeTermPairTerm_subst, Term.subst_pair, Term.subst_app, hCpSub]
          have hOnlyBase : (Term.app mkTransComb (.pair (.pair
              (.app mkAxComb (.pair (numeral 15) (.pair cf (.pair cg (.app numComb (.var 0))))))
              (.app (derivBuilder f) (.var 0)))
              (.pair (codeTermAppTerm cp
                (codeTermPairTerm (.app numComb (.var 0)) codeTermZeroTerm))
                (.pair (codeTermAppTerm cf (.app numComb (.var 0)))
                  (.app numComb (.app f (.var 0))))))).onlyVar0 = true := by
            simp only [cp, cf, cg, codeFunPrecTerm_onlyVar0, codeTermAppTerm_onlyVar0,
              codeTermPairTerm_onlyVar0, codeTermZeroTerm_onlyVar0, Term.onlyVar0_var,
                Term.onlyVar0_pair, Term.onlyVar0_app, numeral_onlyVar0]; rfl
          have hStep0 : Deriv (.eq (.app precRec (.pair aV .zero))
              (.app mkTransComb (.pair (.pair
                (.app mkAxComb (.pair (numeral 15) (.pair cf (.pair cg (.app numComb aV)))))
                (.app (derivBuilder f) aV))
                (.pair (codeTermAppTerm cp (codeTermPairTerm (.app numComb aV) codeTermZeroTerm))
                  (.pair (codeTermAppTerm cf (.app numComb aV))
                    (.app numComb (.app f aV))))))) := by
            have h : Deriv (.eq (.app precRec (.pair aV .zero)) _) :=
              dEqTrans (.axPrecZero _ _ aV) (dAbstract _ hOnlyBase aV)
            simpa only [precRec, precRecBuilder, cp, cf, cg, codeFunPrecTerm_subst,
              codeTermAppTerm_subst, codeTermPairTerm_subst, codeTermZeroTerm_subst, tagTerm_subst,
                Term.subst_zero, Term.subst_var, Term.subst_succ, Term.subst_pair, Term.subst_app,
                  ↓reduceIte, eval_numeral_subst] using h
          have hIsNA := dIsTermNum aV
          have hIsP0 := Deriv.mp (Deriv.mp (dIsTermPair _ _) hIsNA) dIsTermZero
          have hIsT1 := Deriv.mp (Deriv.mp (dIsTermApp cp _) hIsP) hIsP0
          have hIsT2 := Deriv.mp (Deriv.mp (dIsTermApp cf _) hIsF) hIsNA
          have hIsT3 := dIsTermNum (.app f aV)
          have hb1 := dThMkAxSucc (dAxPrecZero cf cg (.app numComb aV) hIsF hIsG hIsNA)
          have hbT := Deriv.mp (Deriv.mp (dThMkTrans _ _ _ _ _ hIsT1 hIsT2 hIsT3) hb1) (ihf aV)
          exact dEqTrans3 (dCongApp thComb hStep0) hbT
            (dCongSucc (dCongPair (.axRefl _) (dCongPair
              (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axRefl _)
                (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axRefl _) (dEqSymm dNumZero)))))))
              (dCongApp numComb (dEqSymm (.axPrecZero f g aV))))))
        · -- Step `n → s n`
          simp only [Q, Formula.subst_eq, codeFormEqTerm_subst, codeTermAppTerm_subst,
            codeTermPairTerm_subst, Term.subst_pair, Term.subst_app, hCpSub]
          let r := Term.app (.prec f g) (.pair aV nV)
          let ih := Term.app precRec (.pair aV nV)
          let na := Term.app numComb aV
          let nn := Term.app numComb nV
          let nr := Term.app numComb r
          let snn := codeTermSuccTerm nn
          let recApp := codeTermAppTerm cp (codeTermPairTerm na nn)
          let inner0 := codeTermPairTerm nn recApp
          let inner1 := codeTermPairTerm nn nr
          let inner2 := Term.app numComb (.pair nV r)
          let outer0 := codeTermPairTerm na inner0
          let outer1 := codeTermPairTerm na inner2
          let outer2 := Term.app numComb (.pair aV (.pair nV r))
          let sAx := Term.app mkAxComb (.pair (numeral 16) (.pair (.pair cf cg) (.pair na nn)))
          let sIn1 := Term.app mkCongPairComb (.pair (.pair (.app mkReflComb nn) ih)
            (.pair (.pair nn nn) (.pair recApp nr)))
          let sIn2 := Term.app pairNumBuilder (.pair nV r)
          let sIn := Term.app mkTransComb
            (.pair (.pair sIn1 sIn2) (.pair inner0 (.pair inner1 inner2)))
          let sOut1 := Term.app mkCongPairComb (.pair (.pair (.app mkReflComb na) sIn)
            (.pair (.pair na na) (.pair inner0 inner2)))
          let sOut2 := Term.app pairNumBuilder (.pair aV (.pair nV r))
          let sOut := Term.app mkTransComb
            (.pair (.pair sOut1 sOut2) (.pair outer0 (.pair outer1 outer2)))
          let sApp := Term.app mkCongAppComb (.pair sOut (.pair cg (.pair outer0 outer2)))
          let sDg := Term.app (derivBuilder g) (.pair aV (.pair nV r))
          let sG := Term.app mkTransComb (.pair (.pair sApp sDg)
            (.pair (codeTermAppTerm cg outer0)
              (.pair (codeTermAppTerm cg outer2) (.app numComb (.app g (.pair aV (.pair nV r)))))))
          have hVars :
              (let v0 := Term.var 0
               let v1 := Term.var 1
               let nv0 := Term.app numComb v0
               let nv1 := Term.app numComb v1
               let pr := Term.app (.prec f g) (.pair v0 v1)
               let npr := Term.app numComb pr
               let n1pr := Term.app numComb (.pair v1 pr)
               let n01pr := Term.app numComb (.pair v0 (.pair v1 pr))
               let ng01pr := Term.app numComb (.app g (.pair v0 (.pair v1 pr)))
               let cpApp := codeTermAppTerm cp (codeTermPairTerm nv0 nv1)
               let i0 := codeTermPairTerm nv1 cpApp
               let i1 := codeTermPairTerm nv1 npr
               let o0 := codeTermPairTerm nv0 i0
               let o1 := codeTermPairTerm nv0 n1pr
               Term.app mkTransComb (.pair (.pair
                 (.app mkAxComb (.pair (numeral 16) (.pair (.pair cf cg) (.pair nv0 nv1))))
                 (.app mkTransComb (.pair (.pair
                   (.app mkCongAppComb (.pair
                     (.app mkTransComb (.pair (.pair
                       (.app mkCongPairComb (.pair (.pair (.app mkReflComb nv0)
                         (.app mkTransComb (.pair (.pair
                           (.app mkCongPairComb (.pair (.pair (.app mkReflComb nv1) (.var 2))
                             (.pair (.pair nv1 nv1) (.pair cpApp npr))))
                           (.app pairNumBuilder (.pair v1 pr)))
                           (.pair i0 (.pair i1 n1pr)))))
                         (.pair (.pair nv0 nv0) (.pair i0 n1pr))))
                       (.app pairNumBuilder (.pair v0 (.pair v1 pr))))
                       (.pair o0 (.pair o1 n01pr))))
                     (.pair cg (.pair o0 n01pr))))
                   (.app (derivBuilder g) (.pair v0 (.pair v1 pr))))
                   (.pair (codeTermAppTerm cg o0) (.pair (codeTermAppTerm cg n01pr) ng01pr)))))
                 (.pair (codeTermAppTerm cp (codeTermPairTerm nv0 (codeTermSuccTerm nv1)))
                   (.pair (codeTermAppTerm cg o0) ng01pr)))).varsLt 3 = true := by
            simp only [cp, cf, cg, codeFunPrecTerm_varsLt, codeTermAppTerm_varsLt,
              codeTermPairTerm_varsLt, codeTermSuccTerm_varsLt, Term.varsLt_var, Term.varsLt_pair,
                Term.varsLt_app, numeral_varsLt]; rfl
          have hStepS : Deriv (.eq (.app precRec (.pair aV (.succ nV)))
              (.app mkTransComb (.pair (.pair sAx sG)
                (.pair (codeTermAppTerm cp (codeTermPairTerm na snn))
                  (.pair (codeTermAppTerm cg outer0)
                    (.app numComb (.app g (.pair aV (.pair nV r))))))))) := by
            have h := dEqTrans (.axPrecSucc _ _ aV nV) (dAbstract3 _ hVars aV nV ih)
            simpa only [precRec, precRecBuilder, cp, cf, cg, sAx, sG, sApp, sOut, sOut1, sOut2, sIn,
              sIn1, sIn2, sDg, outer0, outer1, outer2, inner0, inner1, inner2, recApp, snn, na, nn,
                nr, r, ih, aV, nV, codeFunPrecTerm_subst3, codeTermAppTerm_subst3,
                  codeTermPairTerm_subst3, codeTermSuccTerm_subst3, tagTerm_subst3,
                    Term.subst3_zero, Term.subst3_var0, Term.subst3_var1, Term.subst3_var2,
                      Term.subst3_var_ge3, Term.subst3_succ, Term.subst3_pair, Term.subst3_app,
                        ↓reduceIte, eval_numeral_subst3] using h
          have hIsNA := dIsTermNum aV
          have hIsNN := dIsTermNum nV
          have hIsNR := dIsTermNum r
          have hIsSNN := Deriv.mp (dIsTermSucc nn) hIsNN
          have hIsRecApp := Deriv.mp (Deriv.mp (dIsTermApp cp _) hIsP)
            (Deriv.mp (Deriv.mp (dIsTermPair na nn) hIsNA) hIsNN)
          have hIsIn0 := Deriv.mp (Deriv.mp (dIsTermPair nn recApp) hIsNN) hIsRecApp
          have hIsIn1 := Deriv.mp (Deriv.mp (dIsTermPair nn nr) hIsNN) hIsNR
          have hIsIn2 := dIsTermNum (.pair nV r)
          have hIsOut0 := Deriv.mp (Deriv.mp (dIsTermPair na inner0) hIsNA) hIsIn0
          have hIsOut1 := Deriv.mp (Deriv.mp (dIsTermPair na inner2) hIsNA) hIsIn2
          have hIsOut2 := dIsTermNum (.pair aV (.pair nV r))
          have hIsAppG0 := Deriv.mp (Deriv.mp (dIsTermApp cg outer0) hIsG) hIsOut0
          have hIsAppG2 := Deriv.mp (Deriv.mp (dIsTermApp cg outer2) hIsG) hIsOut2
          have hIsLhs := Deriv.mp (Deriv.mp (dIsTermApp cp _) hIsP)
            (Deriv.mp (Deriv.mp (dIsTermPair na snn) hIsNA) hIsSNN)
          have hIsRhs := dIsTermNum (.app g (.pair aV (.pair nV r)))
          let Γ : List Formula := [Q]
          have hsIn1 : DerivCtx Γ (.eq (.app thComb sIn1) (codeFormEqTerm inner0 inner1)) :=
            .mp (.mp (.ofDeriv (dThMkCongPair _ ih nn nn recApp nr hIsNN hIsNN hIsRecApp hIsNR))
              (.ofDeriv (dThMkRefl nn hIsNN))) .hyp0
          have hsIn : DerivCtx Γ (.eq (.app thComb sIn) (codeFormEqTerm inner0 inner2)) :=
            .mp (.mp (.ofDeriv (dThMkTrans sIn1 sIn2 inner0 inner1 inner2 hIsIn0 hIsIn1 hIsIn2))
              hsIn1) (.ofDeriv (dPairNumBuilder nV r))
          have hsOut1 : DerivCtx Γ (.eq (.app thComb sOut1) (codeFormEqTerm outer0 outer1)) :=
            .mp (.mp (.ofDeriv (dThMkCongPair _ sIn na na inner0 inner2 hIsNA hIsNA hIsIn0 hIsIn2))
              (.ofDeriv (dThMkRefl na hIsNA))) hsIn
          have hsOut : DerivCtx Γ (.eq (.app thComb sOut) (codeFormEqTerm outer0 outer2)) :=
            .mp (.mp (.ofDeriv (dThMkTrans sOut1 sOut2 outer0 outer1 outer2
              hIsOut0 hIsOut1 hIsOut2)) hsOut1) (.ofDeriv (dPairNumBuilder aV (.pair nV r)))
          have hsApp : DerivCtx Γ (.eq (.app thComb sApp)
              (codeFormEqTerm (codeTermAppTerm cg outer0) (codeTermAppTerm cg outer2))) :=
            .mp (.ofDeriv (dThMkCongApp sOut cg outer0 outer2 hIsG hIsOut0 hIsOut2)) hsOut
          have hsG : DerivCtx Γ (.eq (.app thComb sG)
              (codeFormEqTerm (codeTermAppTerm cg outer0)
                (.app numComb (.app g (.pair aV (.pair nV r)))))) :=
            .mp (.mp (.ofDeriv (dThMkTrans sApp sDg _ _ _ hIsAppG0 hIsAppG2 hIsRhs)) hsApp)
              (.ofDeriv (ihg (.pair aV (.pair nV r))))
          have hsTot : DerivCtx Γ (.eq (.app thComb (.app precRec (.pair aV (.succ nV))))
              (codeFormEqTerm (codeTermAppTerm cp (codeTermPairTerm na snn))
                (.app numComb (.app g (.pair aV (.pair nV r)))))) :=
            DerivCtx.eqTrans (DerivCtx.congApp thComb (.ofDeriv hStepS))
              (.mp (.mp (.ofDeriv (dThMkTrans sAx sG _ _ _ hIsLhs hIsAppG0 hIsRhs))
                (.ofDeriv (dThMkAxSucc (dAxPrecSucc cf cg na nn hIsF hIsG hIsNA hIsNN)))) hsG)
          exact DerivCtx.eqTrans hsTot (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _)
            (DerivCtx.congPair
              (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _) (DerivCtx.congPair (.eqRefl _)
                (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _)
                  (DerivCtx.congPair (.eqRefl _) (DerivCtx.eqSymm (.ofDeriv (dNumSucc nV)))))))))
              (DerivCtx.congApp numComb (DerivCtx.eqSymm (.ofDeriv (.axPrecSucc f g aV nV)))))))
      intro a n
      have hInst := hInd.subst2 n a
      simpa only [Q, aV, nV, Formula.subst2_eq, Formula.subst2_neg, Formula.subst2_imp,
        codeFormEqTerm_subst2, codeTermAppTerm_subst2, codeTermPairTerm_subst2, tagTerm_subst2,
          Term.subst2_zero, Term.subst2_var0, Term.subst2_var1, Term.subst2_var_ge2,
            Term.subst2_succ, Term.subst2_pair, Term.subst2_app, ↓reduceIte, eval_numeral_subst2,
              hCpSub2] using hInst
    -- Step B: wrap `precRec` with `mkSymmComb (pairNumBuilder x)` to turn `pair (num a) (num n)`
    -- into `num x`.
    let a := Term.app .left x
    let n := Term.app .right x
    let nx := Term.app numComb x
    let pAN := codeTermPairTerm (.app numComb a) (.app numComb n)
    let dSym := Term.app mkSymmComb (.pair (.app pairNumBuilder x) (.pair pAN nx))
    let d1 := Term.app mkCongAppComb (.pair dSym (.pair cp (.pair nx pAN)))
    let d2 := Term.app precRec (.pair a n)
    have hOnly : (Term.app mkTransComb (.pair (.pair
        (.app mkCongAppComb (.pair
          (.app mkSymmComb (.pair (.app pairNumBuilder (.var 0))
            (.pair (codeTermPairTerm (.app numComb (.app .left (.var 0)))
              (.app numComb (.app .right (.var 0)))) (.app numComb (.var 0)))))
          (.pair cp (.pair (.app numComb (.var 0))
            (codeTermPairTerm (.app numComb (.app .left (.var 0)))
              (.app numComb (.app .right (.var 0))))))))
        (.app precRec (.pair (.app .left (.var 0)) (.app .right (.var 0)))))
        (.pair (codeTermAppTerm cp (.app numComb (.var 0)))
          (.pair (codeTermAppTerm cp (codeTermPairTerm (.app numComb (.app .left (.var 0)))
            (.app numComb (.app .right (.var 0)))))
            (.app numComb (.app (.prec f g) (.pair (.app .left (.var 0))
              (.app .right (.var 0))))))))).onlyVar0 = true := by
      simp only [cp, cf, cg, codeFunPrecTerm_onlyVar0, codeTermAppTerm_onlyVar0,
        codeTermPairTerm_onlyVar0, Term.onlyVar0_var, Term.onlyVar0_pair, Term.onlyVar0_app,
          numeral_onlyVar0]; rfl
    have hAbs : Deriv (.eq (.app (derivBuilder (.prec f g)) x)
        (.app mkTransComb (.pair (.pair d1 d2)
          (.pair (codeTermAppTerm cp nx)
            (.pair (codeTermAppTerm cp pAN) (.app numComb (.app (.prec f g) (.pair a n)))))))) := by
      have h := dAbstract _ hOnly x
      simpa only [derivBuilder, precBuilder, precRec, cp, cf, cg, d1, d2, dSym, nx, pAN, a, n,
        codeFunPrecTerm_subst, codeTermAppTerm_subst, codeTermPairTerm_subst, tagTerm_subst,
          Term.subst_zero, Term.subst_var, Term.subst_succ, Term.subst_pair, Term.subst_app,
            ↓reduceIte, eval_numeral_subst] using h
    have hIsNX := dIsTermNum x
    have hIsPAN := Deriv.mp (Deriv.mp (dIsTermPair _ _) (dIsTermNum a)) (dIsTermNum n)
    have hIsT1 := Deriv.mp (Deriv.mp (dIsTermApp cp nx) hIsP) hIsNX
    have hIsT2 := Deriv.mp (Deriv.mp (dIsTermApp cp pAN) hIsP) hIsPAN
    have hIsT3 := dIsTermNum (.app (.prec f g) (.pair a n))
    have hPairX : Deriv (.eq (.app thComb (.app pairNumBuilder x)) (codeFormEqTerm pAN nx)) :=
      dEqTrans (dCongApp thComb (dEqTrans (.axComp .right _ x)
        (dCongApp .right (.axComp .right plrBuilder x)))) (dPlrCorrect x).2.2
    have hdSym := Deriv.mp (dThMkSymm _ pAN nx hIsPAN hIsNX) hPairX
    have hd1 := Deriv.mp (dThMkCongApp dSym cp nx pAN hIsP hIsNX hIsPAN) hdSym
    have hd12 := Deriv.mp (Deriv.mp (dThMkTrans d1 d2 _ _ _ hIsT1 hIsT2 hIsT3) hd1) (hPrecRec a n)
    exact dEqTrans3 (dCongApp thComb hAbs) hd12
      (dCongSucc (dCongPair (.axRefl _) (dCongPair
        (dCongSucc (dCongPair (.axRefl _) (dCongPair (dEqSymm (dCodeFunPrec f g)) (.axRefl _))))
        (dCongApp numComb (dCongApp (.prec f g) (dPairLeftRight x))))))

/-- `Σ₁`-completeness for primitive recursive predicates in `T` (Step 4 of the sorites descent):
`T ⊢ (f · x = O) ⊃ thComb (derivBuilder f · x) = code (f · num(x) = O)`. -/
public def dSigma1Complete (f : Fun) (x : Term) :
    Deriv (.imp (.eq (.app f x) .zero)
      (.eq (.app thComb (.app (derivBuilder f) x))
        (codeFormEqTerm (codeTermAppTerm (numeral (codeFun f)) (.app numComb x))
          codeTermZeroTerm))) :=
  (DerivCtx.eqTrans (.ofDeriv (dTheorem12 f x))
    (DerivCtx.congSucc (DerivCtx.congPair (.eqRefl _) (DerivCtx.congPair (.eqRefl _)
      (DerivCtx.eqTrans (DerivCtx.congApp numComb .hyp0) (.ofDeriv dNumZero)))))).deduct.toDeriv

end

end Papers.arxiv_2606_12462
